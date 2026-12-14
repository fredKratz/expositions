import OMAStatements.S_arxiv_2010_11112

-- uses note #500246
-- Disproof of Machacek Conjecture 4.6 via G_5(6): gamma(G_5(6)) <= 22 < 23 <= indDom(G_5(6)).
-- Uses the 22-vertex dominating set D22 and 47-orbit symmetry reduction from note #500246,
-- verified by a 991-lane pure-SWAR PDHG branch-and-bound certificate checker with
-- exact degree-7 hash injectivity and bounded-memory chunk splitting.

namespace Soundness56

open OMA.S_arxiv_2010_11112




/-! ## Section 0: Raw `Nat` Bridge Lemmas & Decidability -/

lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
lemma nat_land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma nat_lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma nat_shiftLeft_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
lemma nat_shiftRight_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl

lemma nat_beq_eq_true (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  iff_of_eq Nat.beq_eq

lemma testBit_shiftLeft_one_sub_one (n k : ℕ) :
    (Nat.sub (Nat.shiftLeft 1 n) 1).testBit k = decide (k < n) := by
  rw [nat_sub_eq, nat_shiftLeft_eq, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

instance instDecidableAdj56 : DecidableRel (adj 5 6) := fun u v =>
  inferInstanceAs (Decidable (∑ i : Fin 5, max (u i) (v i) = 6 + 1))

/-! ## Section 1: Vertex Representation, `gamma 5 6 ≤ 22`, and Linear Hash `linHash` -/

def toVec (t : ℕ × ℕ × ℕ × ℕ × ℕ) : Fin 5 → ℕ :=
  let (a, b, c, d, e) := t
  ![a, b, c, d, e]

def adj5 (u v : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (a1, b1, c1, d1, e1) := u
  let (a2, b2, c2, d2, e2) := v
  Nat.beq
    (Nat.add (Nat.add (Nat.add (Nat.add (max a1 a2) (max b1 b2)) (max c1 c2)) (max d1 d2))
      (max e1 e2))
    7

lemma sum_fin5 (f : Fin 5 → ℕ) :
    (∑ i : Fin 5, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [Fin.sum_univ_five]

lemma toVec_mem_verts (t : ℕ × ℕ × ℕ × ℕ × ℕ)
    (ht : t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = 6) :
    toVec t ∈ verts 5 6 := by
  rcases t with ⟨a, b, c, d, e⟩
  dsimp at ht
  simp only [verts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, toVec,
    sum_fin5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨fun i => ?_, ht⟩
  fin_cases i <;> dsimp <;> omega

lemma adj5_iff (u v : ℕ × ℕ × ℕ × ℕ × ℕ) :
    adj5 u v = true ↔ adj 5 6 (toVec u) (toVec v) := by
  rcases u with ⟨a1, b1, c1, d1, e1⟩
  rcases v with ⟨a2, b2, c2, d2, e2⟩
  simp [adj5, adj, toVec, sum_fin5]

lemma eq_toVec_of_mem_verts {v : Fin 5 → ℕ} (hv : v ∈ verts 5 6) :
    v = toVec (v 0, v 1, v 2, v 3, v 4) ∧
    v 0 + v 1 + v 2 + v 3 + v 4 = 6 := by
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i <;> rfl
  · simp only [verts, Finset.mem_filter, sum_fin5] at hv
    exact hv.2

lemma adj_symm {u v : Fin 5 → ℕ} (h : adj 5 6 u v) : adj 5 6 v u := by
  unfold adj at *
  convert h using 1
  apply Finset.sum_congr rfl; intro i _; exact max_comm _ _

def allVerts56 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.range 7).flatMap fun a =>
  (List.range (7 - a)).flatMap fun b =>
  (List.range (7 - a - b)).flatMap fun c =>
  (List.range (7 - a - b - c)).map fun d =>
    (a, b, c, d, 6 - a - b - c - d)

lemma mem_allVerts56 {a b c d e : ℕ} (hs : a + b + c + d + e = 6) :
    (a, b, c, d, e) ∈ allVerts56 := by
  simp only [allVerts56, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨a, by omega, b, by omega, c, by omega, d, by omega, ?_⟩
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
  dsimp; omega

lemma sum_of_mem_allVerts56 {t : ℕ × ℕ × ℕ × ℕ × ℕ} (ht : t ∈ allVerts56) :
    t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = 6 := by
  simp only [allVerts56, List.mem_flatMap, List.mem_map, List.mem_range] at ht
  rcases ht with ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩
  dsimp; omega

def checkDomList (D : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  D.all (fun t => t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 == 6) &&
  allVerts56.all (fun v => D.any (fun u => u == v || adj5 u v))

lemma isDominating_of_checkDomList (D : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (hd : checkDomList D = true) :
    IsDominating 5 6 (D.map toVec).toFinset := by
  simp only [checkDomList, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    List.any_eq_true, Bool.or_eq_true] at hd
  obtain ⟨hmem, hcov⟩ := hd
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [List.mem_toFinset, List.mem_map] at hx
    rcases hx with ⟨t, ht, rfl⟩
    exact toVec_mem_verts t (hmem t ht)
  · intro v hv
    obtain ⟨hv_eq, hv_sum⟩ := eq_toVec_of_mem_verts hv
    obtain ⟨u, hu, hu_cov⟩ := hcov _ (mem_allVerts56 hv_sum)
    rcases hu_cov with heq | hadj
    · left; rw [hv_eq, ← heq]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩)
    · right
      refine ⟨toVec u, List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩), ?_⟩
      rw [hv_eq]; exact (adj5_iff u _).mp hadj

def D22 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(5,0,0,1,0), (1,0,0,5,0), (0,5,0,1,0), (0,0,5,1,0), (0,0,0,1,5),
   (1,4,0,0,1), (1,1,4,0,0), (1,0,1,0,4), (3,2,1,0,0), (3,1,0,0,2),
   (3,0,2,0,1), (3,0,0,2,1), (0,3,2,0,1), (0,2,1,3,0), (0,2,1,0,3),
   (0,1,3,0,2), (0,1,0,3,2), (0,0,2,3,1), (1,3,0,1,1), (1,1,3,1,0),
   (1,0,1,1,3), (2,1,1,2,0)]

theorem D22_ok : checkDomList D22 = true := by decide +kernel

theorem gamma_5_6_le_22 : gamma 5 6 ≤ 22 := by
  have hdom : IsDominating 5 6 (D22.map toVec).toFinset :=
    isDominating_of_checkDomList D22 D22_ok
  have hcard : (D22.map toVec).toFinset.card ≤ 22 := by
    calc (D22.map toVec).toFinset.card ≤ (D22.map toVec).length := List.toFinset_card_le _
    _ = 22 := rfl
  exact le_trans (Nat.sInf_le ⟨(D22.map toVec).toFinset, hdom, rfl⟩) hcard

/-- General linear hash `linHash c0 c1 c2 c3 e = c0*e0 + c1*e1 + c2*e2 + c3*e3`. -/
def coeffVec (c0 c1 c2 c3 : ℕ) : Fin 5 → ℕ := ![c0, c1, c2, c3, 0]

def linHash (c0 c1 c2 c3 : ℕ) (e : Fin 5 → ℕ) : ℕ :=
  c0 * e 0 + c1 * e 1 + c2 * e 2 + c3 * e 3

def linHash5 (c0 c1 c2 c3 : ℕ) (t : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let (a, b, c, d, _) := t
  c0 * a + c1 * b + c2 * c + c3 * d

lemma linHash_toVec (c0 c1 c2 c3 : ℕ) (t : ℕ × ℕ × ℕ × ℕ × ℕ) :
    linHash c0 c1 c2 c3 (toVec t) = linHash5 c0 c1 c2 c3 t := by
  rcases t with ⟨a, b, c, d, e⟩; rfl

lemma linHash_eq_sum (c0 c1 c2 c3 : ℕ) (e : Fin 5 → ℕ) :
    linHash c0 c1 c2 c3 e = ∑ i : Fin 5, coeffVec c0 c1 c2 c3 i * e i := by
  simp [linHash, coeffVec, sum_fin5]

def checkLinHashInj (c0 c1 c2 c3 : ℕ) : Bool :=
  allVerts56.all fun u => allVerts56.all fun v =>
    !Nat.beq (linHash5 c0 c1 c2 c3 u) (linHash5 c0 c1 c2 c3 v) || (u == v)

lemma linHash_injOn_of_check {c0 c1 c2 c3 : ℕ}
    (hchk : checkLinHashInj c0 c1 c2 c3 = true) :
    Set.InjOn (linHash c0 c1 c2 c3) (verts 5 6 : Set (Fin 5 → ℕ)) := by
  intro u hu v hv heq
  have hu' := eq_toVec_of_mem_verts hu
  have hv' := eq_toVec_of_mem_verts hv
  simp only [checkLinHashInj, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq] at hchk
  have hres := hchk _ (mem_allVerts56 hu'.2) _ (mem_allVerts56 hv'.2)
  rcases hres with hne | hteq
  · exfalso
    have hbeq : Nat.beq (linHash5 c0 c1 c2 c3 (u 0, u 1, u 2, u 3, u 4))
        (linHash5 c0 c1 c2 c3 (v 0, v 1, v 2, v 3, v 4)) = true := by
      rw [nat_beq_eq_true, ← linHash_toVec, ← linHash_toVec, ← hu'.1, ← hv'.1]
      exact heq
    rw [hbeq] at hne
    exact Bool.noConfusion hne
  · rw [hu'.1, hv'.1, hteq]

/-- Verified injectivity for both B2 embeddings: `(1, 8, 61, 216)` (`N = 1297`) and `(6, 16, 139, 172)` (`N = 1033`). -/
theorem linHash_1297_injOn : Set.InjOn (linHash 1 8 61 216) (verts 5 6 : Set (Fin 5 → ℕ)) :=
  linHash_injOn_of_check (by decide +kernel)

theorem linHash_1297_lt {e : Fin 5 → ℕ} (he : e ∈ verts 5 6) :
    linHash 1 8 61 216 e < 1297 := by
  have hs := (eq_toVec_of_mem_verts he).2
  unfold linHash; omega

theorem linHash_1033_injOn : Set.InjOn (linHash 6 16 139 172) (verts 5 6 : Set (Fin 5 → ℕ)) :=
  linHash_injOn_of_check (by decide +kernel)

theorem linHash_1033_lt {e : Fin 5 → ℕ} (he : e ∈ verts 5 6) :
    linHash 6 16 139 172 e < 1033 := by
  have hs := (eq_toVec_of_mem_verts he).2
  unfold linHash; omega

lemma sum_fin5_eq_one {f : Fin 5 → ℕ} (hf : ∑ i : Fin 5, f i = 1) :
    ∃ a : Fin 5, f a = 1 ∧ ∀ i : Fin 5, i ≠ a → f i = 0 := by
  rw [sum_fin5] at hf
  have hcases :
      (f 0 = 1 ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0) ∨
      (f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0) ∨
      (f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 1 ∧ f 3 = 0 ∧ f 4 = 0) ∨
      (f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 1 ∧ f 4 = 0) ∨
      (f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 1) := by omega
  rcases hcases with ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ |
    ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩
  · exact ⟨0, h0, fun i hi => by fin_cases i <;> simp_all⟩
  · exact ⟨1, h1, fun i hi => by fin_cases i <;> simp_all⟩
  · exact ⟨2, h2, fun i hi => by fin_cases i <;> simp_all⟩
  · exact ⟨3, h3, fun i hi => by fin_cases i <;> simp_all⟩
  · exact ⟨4, h4, fun i hi => by fin_cases i <;> simp_all⟩

/-- Every adjacent pair `(u, v)` in `verts 5 6` differs by a single coordinate swap `u + e_a = v + e_b` (`a ≠ b`). -/
lemma adj_exists_swap {u v : Fin 5 → ℕ} (hu : u ∈ verts 5 6) (hv : v ∈ verts 5 6)
    (hadj : adj 5 6 u v) :
    ∃ a b : Fin 5, a ≠ b ∧
      ∀ i : Fin 5, u i + (if i = a then 1 else 0) = v i + (if i = b then 1 else 0) := by
  have hu_s : ∑ i : Fin 5, u i = 6 := by simp only [verts, Finset.mem_filter] at hu; exact hu.2
  have hv_s : ∑ i : Fin 5, v i = 6 := by simp only [verts, Finset.mem_filter] at hv; exact hv.2
  let m : Fin 5 → ℕ := fun i => max (u i) (v i)
  have hm_s : ∑ i : Fin 5, m i = 7 := hadj
  let d : Fin 5 → ℕ := fun i => m i - u i
  let e : Fin 5 → ℕ := fun i => m i - v i
  have hdu : ∑ i : Fin 5, d i + ∑ i : Fin 5, u i = ∑ i : Fin 5, m i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact Nat.sub_add_cancel (le_max_left (u i) (v i))
  have hev : ∑ i : Fin 5, e i + ∑ i : Fin 5, v i = ∑ i : Fin 5, m i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact Nat.sub_add_cancel (le_max_right (u i) (v i))
  obtain ⟨a, ha1, ha0⟩ := sum_fin5_eq_one (by omega : ∑ i : Fin 5, d i = 1)
  obtain ⟨b, hb1, hb0⟩ := sum_fin5_eq_one (by omega : ∑ i : Fin 5, e i = 1)
  have hab : a ≠ b := by
    intro h
    subst h
    have hma1 : u a + 1 = m a := by
      have := Nat.sub_add_cancel (le_max_left (u a) (v a))
      dsimp [d] at ha1; omega
    have hma2 : v a + 1 = m a := by
      have := Nat.sub_add_cancel (le_max_right (u a) (v a))
      dsimp [e] at hb1; omega
    rcases max_choice (u a) (v a) with hmax | hmax
    · dsimp [m] at hma1; omega
    · dsimp [m] at hma2; omega
  refine ⟨a, b, hab, fun i => ?_⟩
  have h1 : u i + d i = m i := Nat.add_sub_of_le (le_max_left (u i) (v i))
  have h2 : v i + e i = m i := Nat.add_sub_of_le (le_max_right (u i) (v i))
  have hdi : d i = if i = a then 1 else 0 := by
    by_cases h : i = a
    · subst h; simp [ha1]
    · simp [h, ha0 i h]
  have hei : e i = if i = b then 1 else 0 := by
    by_cases h : i = b
    · subst h; simp [hb1]
    · simp [h, hb0 i h]
  omega

lemma linHash_swap {c0 c1 c2 c3 : ℕ} {u v : Fin 5 → ℕ} {a b : Fin 5}
    (hswap : ∀ i : Fin 5, u i + (if i = a then 1 else 0) = v i + (if i = b then 1 else 0)) :
    linHash c0 c1 c2 c3 u + coeffVec c0 c1 c2 c3 a =
    linHash c0 c1 c2 c3 v + coeffVec c0 c1 c2 c3 b := by
  let c := coeffVec c0 c1 c2 c3
  have h1 : ∑ i : Fin 5, c i * (u i + (if i = a then 1 else 0)) =
      ∑ i : Fin 5, c i * u i + c a := by
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : ∑ i : Fin 5, c i * (v i + (if i = b then 1 else 0)) =
      ∑ i : Fin 5, c i * v i + c b := by
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have heq : ∑ i : Fin 5, c i * (u i + (if i = a then 1 else 0)) =
      ∑ i : Fin 5, c i * (v i + (if i = b then 1 else 0)) := by
    apply Finset.sum_congr rfl; intro i _; rw [hswap i]
  rw [linHash_eq_sum, linHash_eq_sum]
  change ∑ i : Fin 5, c i * u i + c a = ∑ i : Fin 5, c i * v i + c b
  omega

/-! ## Section 2: General `W`-Bit SWAR Lane Algebra, `matvecFact`, and `matvecMul` -/

/-- Value of `W`-bit lane `j` (bits `[W*j, W*j + W - 1]`) of `x`. -/
def lane (W x j : ℕ) : ℕ := (x / 2 ^ (W * j)) % 2 ^ W

lemma two_pow_pos (k : ℕ) : 0 < 2 ^ k := pow_pos (by decide) k

lemma lane_lt (W x j : ℕ) : lane W x j < 2 ^ W := Nat.mod_lt _ (two_pow_pos W)

lemma lane_zero (W j : ℕ) : lane W 0 j = 0 := by simp [lane]

lemma lane_zero_of_lt {W x j : ℕ} (hx : x < 2 ^ (W * j)) : lane W x j = 0 := by
  simp [lane, Nat.div_eq_of_lt hx]

lemma lane_succ (W x j : ℕ) : lane W x (j + 1) = lane W (x / 2 ^ W) j := by
  simp only [lane, mul_add, mul_one, pow_add, mul_comm (2 ^ (W * j)) (2 ^ W),
    Nat.div_div_eq_div_mul]

lemma lane_add_of_no_carry {W x y : ℕ} (hnc : ∀ j, lane W x j + lane W y j < 2 ^ W) :
    ∀ j, lane W (x + y) j = lane W x j + lane W y j := by
  intro j
  induction j generalizing x y with
  | zero =>
    have h0 := hnc 0
    simp only [lane, mul_zero, pow_zero, Nat.div_one] at h0 ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
  | succ j ih =>
    have h0 := hnc 0
    simp only [lane, mul_zero, pow_zero, Nat.div_one] at h0
    have hdiv : (x + y) / 2 ^ W = x / 2 ^ W + y / 2 ^ W := by
      have hx : x = 2 ^ W * (x / 2 ^ W) + x % 2 ^ W := (Nat.div_add_mod x (2 ^ W)).symm
      have hy : y = 2 ^ W * (y / 2 ^ W) + y % 2 ^ W := (Nat.div_add_mod y (2 ^ W)).symm
      have hxy : x + y = (x % 2 ^ W + y % 2 ^ W) + 2 ^ W * (x / 2 ^ W + y / 2 ^ W) := by
        rw [mul_add]; omega
      rw [hxy, Nat.add_mul_div_left _ _ (two_pow_pos W), Nat.div_eq_of_lt h0, zero_add]
    rw [lane_succ, lane_succ, lane_succ, hdiv]
    apply ih
    intro k
    simpa only [← lane_succ] using hnc (k + 1)

lemma le_of_forall_lane_le {W : ℕ} (hW : 1 ≤ W) :
    ∀ b a, (∀ j, lane W b j ≤ lane W a j) → b ≤ a := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a hle
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hBgt1 : 1 < 2 ^ W := one_lt_pow₀ (by decide : 1 < 2) (by omega)
      have hlt : b / 2 ^ W < b := Nat.div_lt_self (Nat.pos_of_ne_zero hb0) hBgt1
      have hdiv : b / 2 ^ W ≤ a / 2 ^ W :=
        ih (b / 2 ^ W) hlt (a / 2 ^ W) (fun k => by simpa only [← lane_succ] using hle (k + 1))
      have hmod : b % 2 ^ W ≤ a % 2 ^ W := by
        simpa [lane] using hle 0
      have hb_eq : b = 2 ^ W * (b / 2 ^ W) + b % 2 ^ W := (Nat.div_add_mod b (2 ^ W)).symm
      have ha_eq : a = 2 ^ W * (a / 2 ^ W) + a % 2 ^ W := (Nat.div_add_mod a (2 ^ W)).symm
      have hmul : 2 ^ W * (b / 2 ^ W) ≤ 2 ^ W * (a / 2 ^ W) := Nat.mul_le_mul_left _ hdiv
      omega

lemma sub_decomp_of_div_mod_le {B a b : ℕ} (hdiv : b / B ≤ a / B) (hmod : b % B ≤ a % B) :
    a - b = B * (a / B - b / B) + (a % B - b % B) := by
  have ha : a = B * (a / B) + a % B := (Nat.div_add_mod a B).symm
  have hb : b = B * (b / B) + b % B := (Nat.div_add_mod b B).symm
  have hm : B * (a / B - b / B) + B * (b / B) = B * (a / B) := by
    rw [← mul_add, Nat.sub_add_cancel hdiv]
  omega

lemma lane_sub_of_no_borrow {W : ℕ} (hW : 1 ≤ W) {a b : ℕ}
    (hnb : ∀ j, lane W b j ≤ lane W a j) :
    ∀ j, lane W (a - b) j = lane W a j - lane W b j := by
  intro j
  induction j generalizing a b with
  | zero =>
    have hdiv : b / 2 ^ W ≤ a / 2 ^ W :=
      le_of_forall_lane_le hW (b / 2 ^ W) (a / 2 ^ W)
        (fun k => by simpa only [← lane_succ] using hnb (k + 1))
    have hmod : b % 2 ^ W ≤ a % 2 ^ W := by simpa [lane] using hnb 0
    have hsub := sub_decomp_of_div_mod_le hdiv hmod
    simp only [lane, mul_zero, pow_zero, Nat.div_one]
    rw [hsub, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (two_pow_pos W)))]
  | succ j ih =>
    have hdiv_le : b / 2 ^ W ≤ a / 2 ^ W :=
      le_of_forall_lane_le hW (b / 2 ^ W) (a / 2 ^ W)
        (fun k => by simpa only [← lane_succ] using hnb (k + 1))
    have hmod : b % 2 ^ W ≤ a % 2 ^ W := by simpa [lane] using hnb 0
    have hsub := sub_decomp_of_div_mod_le hdiv_le hmod
    have hdiv_eq : (a - b) / 2 ^ W = a / 2 ^ W - b / 2 ^ W := by
      rw [hsub, Nat.mul_add_div (two_pow_pos W),
          Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (two_pow_pos W))), add_zero]
    rw [lane_succ, lane_succ, lane_succ, hdiv_eq]
    apply ih
    intro k; simpa only [← lane_succ] using hnb (k + 1)

lemma lane_shiftLeft (W x d j : ℕ) :
    lane W (Nat.shiftLeft x (W * d)) j = if d ≤ j then lane W x (j - d) else 0 := by
  rw [nat_shiftLeft_eq, Nat.shiftLeft_eq, lane]
  by_cases hdj : d ≤ j
  · rw [if_pos hdj]
    have hpow : 2 ^ (W * j) = 2 ^ (W * d) * 2 ^ (W * (j - d)) := by
      rw [← pow_add, ← mul_add, Nat.add_sub_of_le hdj]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (two_pow_pos _)]
    rfl
  · rw [if_neg hdj]
    have hlt : j < d := Nat.lt_of_not_ge hdj
    have hpow : 2 ^ (W * d) = 2 ^ (W * j) * 2 ^ (W * (d - j)) := by
      rw [← pow_add, ← mul_add, Nat.add_sub_of_le (le_of_lt hlt)]
    have h1 : 1 ≤ d - j := by omega
    have hpow2 : 2 ^ (W * (d - j)) = 2 ^ W * 2 ^ (W * (d - j - 1)) := by
      rw [← pow_add, ← mul_one_add, Nat.add_sub_of_le h1]
    rw [hpow, ← mul_assoc, mul_comm x (2 ^ (W * j)), mul_assoc,
        Nat.mul_div_cancel_left _ (two_pow_pos _), hpow2, mul_left_comm, Nat.mul_mod_right]

lemma lane_shiftRight (W x d j : ℕ) :
    lane W (Nat.shiftRight x (W * d)) j = lane W x (j + d) := by
  rw [nat_shiftRight_eq, Nat.shiftRight_eq_div_pow, lane, lane, Nat.div_div_eq_div_mul,
      ← pow_add, ← mul_add, add_comm]

lemma lane_mul_const {W x c : ℕ} (h : ∀ j, lane W x j * c < 2 ^ W) :
    ∀ j, lane W (x * c) j = lane W x j * c := by
  induction c with
  | zero => intro j; simp [lane_zero]
  | succ c ih =>
    intro j
    have hprev : ∀ k, lane W x k * c < 2 ^ W := fun k =>
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ c)) (h k)
    have hnc : ∀ k, lane W (x * c) k + lane W x k < 2 ^ W := by
      intro k; rw [ih hprev k]
      have hk := h k; rw [mul_add, mul_one] at hk; exact hk
    rw [mul_add, mul_one, lane_add_of_no_carry hnc j, ih hprev j]
    ring

lemma mod_laneMod_congr_sum_lanes (W : ℕ) (hW : 2 ≤ W) (n : ℕ) :
    ∀ x, x < 2 ^ (W * n) → x % (2 ^ W - 1) = (∑ j ∈ Finset.range n, lane W x j) % (2 ^ W - 1) := by
  induction n with
  | zero =>
    intro x hx
    simp only [mul_zero, pow_zero, Nat.lt_one_iff] at hx
    subst hx; simp
  | succ n ih =>
    intro x hx
    have hgt2 : 2 < 2 ^ W := by
      calc 2 = 2 ^ 1 := rfl
      _ < 2 ^ W := Nat.pow_lt_pow_right (by decide) (by omega)
    have hq_lt : x / 2 ^ W < 2 ^ (W * n) := by
      rw [Nat.div_lt_iff_lt_mul (two_pow_pos W)]
      simpa [mul_add, mul_one, pow_add] using hx
    have hmodB : 2 ^ W % (2 ^ W - 1) = 1 := by
      have hsub : 2 ^ W = (2 ^ W - 1) + 1 := by omega
      conv_lhs => arg 1; rw [hsub]
      rw [Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    have hsplit : x = 2 ^ W * (x / 2 ^ W) + x % 2 ^ W := (Nat.div_add_mod x (2 ^ W)).symm
    calc x % (2 ^ W - 1)
        = (2 ^ W * (x / 2 ^ W) + x % 2 ^ W) % (2 ^ W - 1) := by rw [← hsplit]
      _ = ((2 ^ W % (2 ^ W - 1)) * ((x / 2 ^ W) % (2 ^ W - 1)) + x % 2 ^ W) % (2 ^ W - 1) := by
            rw [Nat.add_mod, Nat.mul_mod, ← Nat.add_mod]
      _ = ((x / 2 ^ W) % (2 ^ W - 1) + lane W x 0) % (2 ^ W - 1) := by
            rw [hmodB, one_mul]; simp [lane]
      _ = ((∑ j ∈ Finset.range n, lane W (x / 2 ^ W) j) % (2 ^ W - 1) + lane W x 0) % (2 ^ W - 1) := by
            rw [ih (x / 2 ^ W) hq_lt]
      _ = ((∑ j ∈ Finset.range n, lane W x (j + 1)) + lane W x 0) % (2 ^ W - 1) := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 2; apply Finset.sum_congr rfl; intro j _; rw [lane_succ]
      _ = (∑ j ∈ Finset.range (n + 1), lane W x j) % (2 ^ W - 1) := by
            rw [Finset.sum_range_succ']

lemma mod_laneMod_le_sum_lanes {W N x : ℕ} (hW : 2 ≤ W) (hx : x < 2 ^ (W * N)) :
    x % (2 ^ W - 1) ≤ ∑ j ∈ Finset.range N, lane W x j := by
  rw [mod_laneMod_congr_sum_lanes W hW N x hx]
  exact Nat.mod_le _ _

lemma testBit_lane (W x j b : ℕ) (hb : b < W) :
    (lane W x j).testBit b = x.testBit (W * j + b) := by
  rw [lane, Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and,
      Nat.testBit_div_two_pow, add_comm]

lemma geom_sum_two_pow (W n : ℕ) :
    (∑ j ∈ Finset.range n, 2 ^ (W * j)) * (2 ^ W - 1) = 2 ^ (W * n) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have hmul : 2 ^ (W * n) * (2 ^ W - 1) = 2 ^ (W * (n + 1)) - 2 ^ (W * n) := by
      rw [Nat.mul_sub, mul_one, ← pow_add, show W * n + W = W * (n + 1) by ring]
    have h1 : 1 ≤ 2 ^ (W * n) := Nat.one_le_pow _ _ (by decide)
    have h2 : 2 ^ (W * n) ≤ 2 ^ (W * (n + 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left W (Nat.le_succ n))
    omega

lemma lane_sum_range_pow (W n j : ℕ) (hW : 1 ≤ W) :
    lane W (∑ i ∈ Finset.range n, 2 ^ (W * i)) j = if j < n then 1 else 0 := by
  have hBgt1 : 1 < 2 ^ W := one_lt_pow₀ (by decide : 1 < 2) (by omega)
  induction n generalizing j with
  | zero => simp [lane_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hterm : ∀ k, lane W (2 ^ (W * n)) k = if k = n then 1 else 0 := by
      intro k
      have hsh : 2 ^ (W * n) = Nat.shiftLeft 1 (W * n) := by
        rw [nat_shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
      rw [hsh, lane_shiftLeft]
      by_cases hkn : k = n
      · subst hkn; simp [lane, Nat.mod_eq_of_lt hBgt1]
      · by_cases hnk : n ≤ k
        · rw [if_pos hnk, if_neg hkn]
          have hpos : 1 ≤ W * (k - n) := by
            have : 1 ≤ k - n := by omega
            calc 1 = 1 * 1 := rfl
            _ ≤ W * (k - n) := Nat.mul_le_mul hW this
          exact lane_zero_of_lt (one_lt_pow₀ (by decide : 1 < 2) (by omega))
        · rw [if_neg hnk, if_neg hkn]
    have hnc : ∀ k, lane W (∑ i ∈ Finset.range n, 2 ^ (W * i)) k + lane W (2 ^ (W * n)) k < 2 ^ W := by
      intro k; rw [ih k, hterm k]; split_ifs <;> omega
    rw [lane_add_of_no_carry hnc j, ih j, hterm j]
    by_cases hlt : j < n
    · rw [if_pos hlt, if_neg (by omega), if_pos (by omega)]
    · by_cases heq : j = n
      · rw [if_neg hlt, if_pos heq, if_pos (by omega)]
      · rw [if_neg hlt, if_neg heq, if_neg (by omega)]

lemma hiBits_testBit {W N j : ℕ} (hW : 1 ≤ W) (hj : j < N) :
    (Nat.shiftLeft (Nat.div (Nat.sub (Nat.shiftLeft 1 (W * N)) 1) (2 ^ W - 1)) (W - 1)).testBit
      (W * j + (W - 1)) = true := by
  have hBgt1 : 1 < 2 ^ W := one_lt_pow₀ (by decide : 1 < 2) (by omega)
  have hones : Nat.div (Nat.sub (Nat.shiftLeft 1 (W * N)) 1) (2 ^ W - 1) =
      ∑ i ∈ Finset.range N, 2 ^ (W * i) := by
    rw [nat_div_eq, nat_sub_eq, nat_shiftLeft_eq, Nat.shiftLeft_eq, one_mul,
        ← geom_sum_two_pow W N, Nat.mul_div_cancel _ (by omega)]
  rw [hones, nat_shiftLeft_eq, Nat.shiftLeft_eq, Nat.testBit_mul_two_pow]
  have hge : W - 1 ≤ W * j + (W - 1) := Nat.le_add_left _ _
  have hsub : W * j + (W - 1) - (W - 1) = W * j + 0 := by omega
  rw [decide_eq_true hge, Bool.true_and, hsub, ← testBit_lane W _ j 0 (by omega),
      lane_sum_range_pow W N j hW, if_pos hj]
  rfl

/-- `onesOf W c0 c1 c2 c3 S` places a `1` in bit 0 of lane `linHash c0 c1 c2 c3 e` for each `e ∈ S`. -/
def onesOf (W c0 c1 c2 c3 : ℕ) (S : Finset (Fin 5 → ℕ)) : ℕ :=
  ∑ e ∈ S, 2 ^ (W * linHash c0 c1 c2 c3 e)

lemma lane_onesOf_mul {W c0 c1 c2 c3 : ℕ}
    (hinj : Set.InjOn (linHash c0 c1 c2 c3) (verts 5 6 : Set (Fin 5 → ℕ)))
    {S : Finset (Fin 5 → ℕ)} (hS : S ⊆ verts 5 6) {c : ℕ} (hc : c < 2 ^ W) :
    ∀ j, lane W (onesOf W c0 c1 c2 c3 S * c) j =
         if ∃ e ∈ S, linHash c0 c1 c2 c3 e = j then c else 0 := by
  induction S using Finset.induction_on with
  | empty => intro j; simp [onesOf, lane_zero]
  | @insert a s ha ih =>
    have haV : a ∈ verts 5 6 := hS (Finset.mem_insert_self a s)
    have hsV : s ⊆ verts 5 6 := fun x hx => hS (Finset.mem_insert_of_mem hx)
    have ihs := ih hsV
    have hsingle : ∀ j, lane W (c * 2 ^ (W * linHash c0 c1 c2 c3 a)) j =
        if linHash c0 c1 c2 c3 a = j then c else 0 := by
      intro j
      have hsh : c * 2 ^ (W * linHash c0 c1 c2 c3 a) =
          Nat.shiftLeft c (W * linHash c0 c1 c2 c3 a) := by
        rw [nat_shiftLeft_eq, Nat.shiftLeft_eq]
      rw [hsh, lane_shiftLeft]
      by_cases hja : linHash c0 c1 c2 c3 a = j
      · subst hja; simp [lane, Nat.mod_eq_of_lt hc]
      · by_cases hle : linHash c0 c1 c2 c3 a ≤ j
        · rw [if_pos hle, if_neg hja]
          have hpow_ge : 2 ^ W ≤ 2 ^ (W * (j - linHash c0 c1 c2 c3 a)) :=
            Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right W (by omega))
          exact lane_zero_of_lt (lt_of_lt_of_le hc hpow_ge)
        · rw [if_neg hle, if_neg hja]
    have hdisj : ∀ j, lane W (c * 2 ^ (W * linHash c0 c1 c2 c3 a)) j +
        lane W (onesOf W c0 c1 c2 c3 s * c) j < 2 ^ W := by
      intro j
      rw [hsingle j, ihs j]
      by_cases hja : linHash c0 c1 c2 c3 a = j
      · rw [if_pos hja]
        have hnot : ¬ ∃ e ∈ s, linHash c0 c1 c2 c3 e = j := by
          rintro ⟨e, hes, hej⟩
          exact ha (hinj haV (hsV hes) (hja.trans hej.symm) ▸ hes)
        rw [if_neg hnot]; omega
      · rw [if_neg hja]; split_ifs <;> omega
    intro j
    have heq : onesOf W c0 c1 c2 c3 (insert a s) * c =
        c * 2 ^ (W * linHash c0 c1 c2 c3 a) + onesOf W c0 c1 c2 c3 s * c := by
      rw [onesOf, Finset.sum_insert ha, add_mul, mul_comm (2 ^ (W * linHash c0 c1 c2 c3 a)) c]; rfl
    rw [heq, lane_add_of_no_carry hdisj j, hsingle j, ihs j]
    by_cases hja : linHash c0 c1 c2 c3 a = j
    · rw [if_pos hja]
      have hnot : ¬ ∃ e ∈ s, linHash c0 c1 c2 c3 e = j := by
        rintro ⟨e, hes, hej⟩
        exact ha (hinj haV (hsV hes) (hja.trans hej.symm) ▸ hes)
      rw [if_neg hnot, if_pos ⟨a, Finset.mem_insert_self a s, hja⟩, add_zero]
    · rw [if_neg hja, zero_add]
      by_cases hex : ∃ e ∈ s, linHash c0 c1 c2 c3 e = j
      · rcases hex with ⟨e, hes, hej⟩
        rw [if_pos ⟨e, hes, hej⟩, if_pos ⟨e, Finset.mem_insert_of_mem hes, hej⟩]
      · rw [if_neg hex]
        have hnot2 : ¬ ∃ e ∈ insert a s, linHash c0 c1 c2 c3 e = j := by
          rintro ⟨e, he, hej⟩
          rcases Finset.mem_insert.mp he with rfl | hes
          · exact hja hej
          · exact hex ⟨e, hes, hej⟩
        rw [if_neg hnot2]

lemma onesOf_mul_lt {W N c0 c1 c2 c3 : ℕ} (hW : 1 ≤ W)
    (hinj : Set.InjOn (linHash c0 c1 c2 c3) (verts 5 6 : Set (Fin 5 → ℕ)))
    (hltN : ∀ e ∈ verts 5 6, linHash c0 c1 c2 c3 e < N)
    {S : Finset (Fin 5 → ℕ)} (hS : S ⊆ verts 5 6) {c : ℕ} (hc : c < 2 ^ W) :
    onesOf W c0 c1 c2 c3 S * c < 2 ^ (W * N) := by
  have hBgt1 : 1 < 2 ^ W := one_lt_pow₀ (by decide : 1 < 2) (by omega)
  have hzero : ∀ j ≥ N, lane W (onesOf W c0 c1 c2 c3 S * c) j = 0 := by
    intro j hj
    rw [lane_onesOf_mul hinj hS hc j, if_neg]
    rintro ⟨e, heS, hej⟩
    have := hltN e (hS heS)
    omega
  by_contra hge
  push Not at hge
  have hdiv_pos : 0 < (onesOf W c0 c1 c2 c3 S * c) / 2 ^ (W * N) :=
    Nat.div_pos hge (two_pow_pos _)
  have hdigit : ∀ q : ℕ, 0 < q → ∃ k, lane W q k ≠ 0 := by
    intro q
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro hq
      by_cases hqB : q < 2 ^ W
      · exact ⟨0, by simp [lane, Nat.mod_eq_of_lt hqB]; omega⟩
      · push Not at hqB
        have hdiv : 0 < q / 2 ^ W := Nat.div_pos hqB (two_pow_pos W)
        have hlt : q / 2 ^ W < q := Nat.div_lt_self hq hBgt1
        obtain ⟨k, hk⟩ := ih (q / 2 ^ W) hlt hdiv
        exact ⟨k + 1, by rwa [lane_succ]⟩
  obtain ⟨k, hk⟩ := hdigit _ hdiv_pos
  have : lane W (onesOf W c0 c1 c2 c3 S * c) (N + k) ≠ 0 := by
    simpa [lane, mul_add, pow_add, Nat.div_div_eq_div_mul] using hk
  exact this (hzero (N + k) (Nat.le_add_right _ _))

lemma lane_of_land_mask {W R N c0 c1 c2 c3 : ℕ} (hW : 1 ≤ W) (hRW : R ≤ W)
    (hinj : Set.InjOn (linHash c0 c1 c2 c3) (verts 5 6 : Set (Fin 5 → ℕ)))
    (hltN : ∀ e ∈ verts 5 6, linHash c0 c1 c2 c3 e < N)
    {S : Finset (Fin 5 → ℕ)} (hS : S ⊆ verts 5 6)
    {y : ℕ} (hland : Nat.land y (onesOf W c0 c1 c2 c3 S * (2 ^ R - 1)) = y) :
    (y < 2 ^ (W * N)) ∧
    (∀ j, lane W y j < 2 ^ R) ∧
    (∀ j, lane W y j ≠ 0 → ∃ e ∈ S, linHash c0 c1 c2 c3 e = j) := by
  have hmask_lt : 2 ^ R - 1 < 2 ^ W := by
    have hpow : 2 ^ R ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hRW
    have hpos : 0 < 2 ^ R := two_pow_pos R
    omega
  have hland' : y &&& (onesOf W c0 c1 c2 c3 S * (2 ^ R - 1)) = y := hland
  have hle_M : y ≤ onesOf W c0 c1 c2 c3 S * (2 ^ R - 1) := by
    rw [← hland']; exact Nat.and_le_right
  have hy_lt : y < 2 ^ (W * N) := lt_of_le_of_lt hle_M (onesOf_mul_lt hW hinj hltN hS hmask_lt)
  have hlane_bit : ∀ j b, b < W → (lane W y j).testBit b = true →
      (lane W (onesOf W c0 c1 c2 c3 S * (2 ^ R - 1)) j).testBit b = true := by
    intro j b hb htb
    rw [testBit_lane W _ _ _ hb] at htb ⊢
    have h1 := congrArg (fun z => z.testBit (W * j + b)) hland'
    rw [Nat.testBit_and, htb, Bool.true_and] at h1
    exact h1
  refine ⟨hy_lt, ?_, ?_⟩
  · intro j
    have heq_mod : lane W y j = lane W y j % 2 ^ R := by
      apply Nat.eq_of_testBit_eq
      intro b
      rw [Nat.testBit_mod_two_pow]
      by_cases hbR : b < R
      · rw [decide_eq_true hbR, Bool.true_and]
      · rw [decide_eq_false hbR, Bool.false_and]
        by_cases hbW : b < W
        · cases htb : (lane W y j).testBit b
          · rfl
          · exfalso
            have hm := hlane_bit j b hbW htb
            rw [lane_onesOf_mul hinj hS hmask_lt j] at hm
            split_ifs at hm
            · rw [Nat.testBit_two_pow_sub_one, decide_eq_false hbR] at hm
              exact Bool.noConfusion hm
            · simp at hm
        · rw [Nat.testBit_eq_false_of_lt]
          exact lt_of_lt_of_le (lane_lt W y j) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [heq_mod]
    exact Nat.mod_lt _ (two_pow_pos R)
  · intro j hne
    by_contra hnot
    apply hne
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.zero_testBit]
    by_cases hbW : b < W
    · cases htb : (lane W y j).testBit b
      · rfl
      · exfalso
        have hm := hlane_bit j b hbW htb
        rw [lane_onesOf_mul hinj hS hmask_lt j, if_neg hnot] at hm
        simp at hm
    · rw [Nat.testBit_eq_false_of_lt]
      exact lt_of_lt_of_le (lane_lt W y j) (Nat.pow_le_pow_right (by decide) (by omega))

/-- Masking `z` by `onesOf A * (2^(W-1) - 1)` preserves lane `h v` whenever `lane z (h v) < 2^(W-1)`. -/
lemma lane_land_valMask {W c0 c1 c2 c3 : ℕ}
    (hinj : Set.InjOn (linHash c0 c1 c2 c3) (verts 5 6 : Set (Fin 5 → ℕ)))
    {A : Finset (Fin 5 → ℕ)} (hA : A ⊆ verts 5 6)
    {z : ℕ} (hz : ∀ j, lane W z j < 2 ^ (W - 1)) :
    ∀ j, lane W (Nat.land z (onesOf W c0 c1 c2 c3 A * (2 ^ (W - 1) - 1))) j =
         if ∃ v ∈ A, linHash c0 c1 c2 c3 v = j then lane W z j else 0 := by
  have hvm_lt : 2 ^ (W - 1) - 1 < 2 ^ W := by
    have hpow : 2 ^ (W - 1) ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) (Nat.sub_le W 1)
    have hpos : 0 < 2 ^ (W - 1) := two_pow_pos _
    omega
  intro j
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hbW : b < W
  · rw [testBit_lane W _ _ _ hbW, nat_land_eq, Nat.testBit_and, ← testBit_lane W z j b hbW,
        ← testBit_lane W (onesOf W c0 c1 c2 c3 A * (2 ^ (W - 1) - 1)) j b hbW,
        lane_onesOf_mul hinj hA hvm_lt j]
    split_ifs with hex
    · by_cases hb1 : b < W - 1
      · rw [Nat.testBit_two_pow_sub_one, decide_eq_true hb1, Bool.and_true]
      · have hb_eq : b = W - 1 := by omega
        subst hb_eq
        have hzf : (lane W z j).testBit (W - 1) = false := by
          rw [Nat.testBit_eq_false_of_lt]; exact hz j
        rw [hzf, Bool.false_and]
    · simp
  · have h1 : (lane W (Nat.land z (onesOf W c0 c1 c2 c3 A * (2 ^ (W - 1) - 1))) j).testBit b = false := by
      rw [Nat.testBit_eq_false_of_lt]
      exact lt_of_lt_of_le (lane_lt W _ _) (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : (if ∃ v ∈ A, linHash c0 c1 c2 c3 v = j then lane W z j else 0).testBit b = false := by
      split_ifs
      · rw [Nat.testBit_eq_false_of_lt]
        exact lt_of_lt_of_le (lane_lt W _ _) (Nat.pow_le_pow_right (by decide) (by omega))
      · simp
    rw [h1, h2]

/-! ### Factored `matvecFact` & Single-Multiplication `matvecMul` Soundness -/

/-- General factored `matvec`: `P_bwd(P_fwd(w)) - 4 * w` (works for ANY linear hash `(c0,c1,c2,c3,0)` and ANY lane width `W`). -/
def matvecFact (W c0 c1 c2 c3 w : ℕ) : ℕ :=
  let d :=
    Nat.add
      (Nat.add
        (Nat.add
          (Nat.add w (Nat.shiftLeft w (W * c0)))
          (Nat.shiftLeft w (W * c1)))
        (Nat.shiftLeft w (W * c2)))
      (Nat.shiftLeft w (W * c3))
  let dt :=
    Nat.add
      (Nat.add
        (Nat.add
          (Nat.add d (Nat.shiftRight d (W * c0)))
          (Nat.shiftRight d (W * c1)))
        (Nat.shiftRight d (W * c2)))
      (Nat.shiftRight d (W * c3))
  Nat.sub dt (Nat.shiftLeft w 2)

/-- General single-multiply kernel `MATVEC_KER = K_fwd * K_bwd - 4 * B^cmax` for `matvecMul`. -/
def matvecKer (W c0 c1 c2 c3 : ℕ) : ℕ :=
  let cmax := max (max c0 c1) (max c2 c3)
  let kFwd :=
    Nat.add
      (Nat.add
        (Nat.add
          (Nat.add 1 (Nat.shiftLeft 1 (W * c0)))
          (Nat.shiftLeft 1 (W * c1)))
        (Nat.shiftLeft 1 (W * c2)))
      (Nat.shiftLeft 1 (W * c3))
  let kBwd :=
    Nat.add
      (Nat.add
        (Nat.add
          (Nat.add (Nat.shiftLeft 1 (W * cmax)) (Nat.shiftLeft 1 (W * (cmax - c0))))
          (Nat.shiftLeft 1 (W * (cmax - c1))))
        (Nat.shiftLeft 1 (W * (cmax - c2))))
      (Nat.shiftLeft 1 (W * (cmax - c3)))
  Nat.sub (Nat.mul kFwd kBwd) (Nat.shiftLeft 4 (W * cmax))

/-- 2-op single-multiplication `matvec` (`(w * KER) >>> (W * cmax)` — ZERO `shiftLeft` on `w`!). -/
def matvecMul (W c0 c1 c2 c3 w : ℕ) : ℕ :=
  let cmax := max (max c0 c1) (max c2 c3)
  Nat.shiftRight (Nat.mul w (matvecKer W c0 c1 c2 c3)) (W * cmax)

lemma matvecFact_lane_of_small {W R c0 c1 c2 c3 y : ℕ}
    (hW : 2 ≤ W) (hWR : 25 * (2 ^ R - 1) < 2 ^ (W - 1))
    (hsmall : ∀ j, lane W y j < 2 ^ R) :
    (∀ j, lane W (matvecFact W c0 c1 c2 c3 y) j =
      (∑ b : Fin 5, ∑ a : Fin 5,
        if coeffVec c0 c1 c2 c3 a ≤ j + coeffVec c0 c1 c2 c3 b
        then lane W y (j + coeffVec c0 c1 c2 c3 b - coeffVec c0 c1 c2 c3 a)
        else 0) - 4 * lane W y j) ∧
    (∀ j, lane W (matvecFact W c0 c1 c2 c3 y) j < 2 ^ (W - 1)) := by
  have hB2 : 2 ^ W = 2 * 2 ^ (W - 1) := by
    have : W = (W - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  have hR_le : ∀ j, lane W y j ≤ 2 ^ R - 1 := fun j => Nat.le_sub_one_of_lt (hsmall j)
  let s1 := y + Nat.shiftLeft y (W * c0)
  let s2 := s1 + Nat.shiftLeft y (W * c1)
  let s3 := s2 + Nat.shiftLeft y (W * c2)
  let d  := s3 + Nat.shiftLeft y (W * c3)
  have h1 : ∀ j, lane W s1 j = lane W y j + (if c0 ≤ j then lane W y (j - c0) else 0) := by
    intro j
    rw [lane_add_of_no_carry (fun k => by
      rw [lane_shiftLeft]; have := hR_le k; have := hR_le (k - c0); split_ifs <;> omega),
      lane_shiftLeft]
  have h2 : ∀ j, lane W s2 j =
      lane W y j + (if c0 ≤ j then lane W y (j - c0) else 0) +
      (if c1 ≤ j then lane W y (j - c1) else 0) := by
    intro j
    rw [lane_add_of_no_carry (fun k => by
      rw [h1 k, lane_shiftLeft]
      have := hR_le k; have := hR_le (k - c0); have := hR_le (k - c1); split_ifs <;> omega),
      h1 j, lane_shiftLeft]
  have h3 : ∀ j, lane W s3 j =
      lane W y j + (if c0 ≤ j then lane W y (j - c0) else 0) +
      (if c1 ≤ j then lane W y (j - c1) else 0) +
      (if c2 ≤ j then lane W y (j - c2) else 0) := by
    intro j
    rw [lane_add_of_no_carry (fun k => by
      rw [h2 k, lane_shiftLeft]
      have := hR_le k; have := hR_le (k - c0); have := hR_le (k - c1); have := hR_le (k - c2)
      split_ifs <;> omega), h2 j, lane_shiftLeft]
  have hd : ∀ j, lane W d j =
      ∑ a : Fin 5, if coeffVec c0 c1 c2 c3 a ≤ j then lane W y (j - coeffVec c0 c1 c2 c3 a) else 0 := by
    intro j
    rw [lane_add_of_no_carry (fun k => by
      rw [h3 k, lane_shiftLeft]
      have := hR_le k; have := hR_le (k - c0); have := hR_le (k - c1)
      have := hR_le (k - c2); have := hR_le (k - c3); split_ifs <;> omega),
      h3 j, lane_shiftLeft, sum_fin5]
    simp only [coeffVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Nat.zero_le, ite_true, Nat.sub_zero]
    ac_rfl
  have hd_le : ∀ j, lane W d j ≤ 5 * (2 ^ R - 1) := by
    intro j; rw [hd j, sum_fin5]
    have := hR_le (j - coeffVec c0 c1 c2 c3 0)
    have := hR_le (j - coeffVec c0 c1 c2 c3 1)
    have := hR_le (j - coeffVec c0 c1 c2 c3 2)
    have := hR_le (j - coeffVec c0 c1 c2 c3 3)
    have := hR_le (j - coeffVec c0 c1 c2 c3 4)
    split_ifs <;> omega
  let t1 := d + Nat.shiftRight d (W * c0)
  let t2 := t1 + Nat.shiftRight d (W * c1)
  let t3 := t2 + Nat.shiftRight d (W * c2)
  let dt := t3 + Nat.shiftRight d (W * c3)
  have ht1 : ∀ j, lane W t1 j = lane W d j + lane W d (j + c0) := by
    intro j
    rw [lane_add_of_no_carry (fun k => by
      rw [lane_shiftRight]; have := hd_le k; have := hd_le (k + c0); omega), lane_shiftRight]
  have ht2 : ∀ j, lane W t2 j = lane W d j + lane W d (j + c0) + lane W d (j + c1) := by
    intro j
    rw [lane_add_of_no_carry (fun k => by
      rw [ht1 k, lane_shiftRight]
      have := hd_le k; have := hd_le (k + c0); have := hd_le (k + c1); omega),
      ht1 j, lane_shiftRight]
  have ht3 : ∀ j, lane W t3 j =
      lane W d j + lane W d (j + c0) + lane W d (j + c1) + lane W d (j + c2) := by
    intro j
    rw [lane_add_of_no_carry (fun k => by
      rw [ht2 k, lane_shiftRight]
      have := hd_le k; have := hd_le (k + c0); have := hd_le (k + c1); have := hd_le (k + c2)
      omega), ht2 j, lane_shiftRight]
  have hdt : ∀ j, lane W dt j =
      ∑ b : Fin 5, ∑ a : Fin 5,
        if coeffVec c0 c1 c2 c3 a ≤ j + coeffVec c0 c1 c2 c3 b
        then lane W y (j + coeffVec c0 c1 c2 c3 b - coeffVec c0 c1 c2 c3 a) else 0 := by
    intro j
    rw [lane_add_of_no_carry (fun k => by
      rw [ht3 k, lane_shiftRight]
      have := hd_le k; have := hd_le (k + c0); have := hd_le (k + c1)
      have := hd_le (k + c2); have := hd_le (k + c3); omega),
      ht3 j, lane_shiftRight]
    have hsum : ∑ b : Fin 5, lane W d (j + coeffVec c0 c1 c2 c3 b) =
        lane W d j + lane W d (j + c0) + lane W d (j + c1) + lane W d (j + c2) + lane W d (j + c3) := by
      rw [sum_fin5]; simp [coeffVec]; omega
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro b _; exact hd (j + coeffVec c0 c1 c2 c3 b)
  have hdt_lt : ∀ j, lane W dt j < 2 ^ (W - 1) := by
    intro j
    have : lane W dt j = ∑ b : Fin 5, lane W d (j + coeffVec c0 c1 c2 c3 b) := by
      rw [hdt j]; apply Finset.sum_congr rfl; intro b _; exact (hd _).symm
    rw [this, sum_fin5]
    have := hd_le (j + coeffVec c0 c1 c2 c3 0)
    have := hd_le (j + coeffVec c0 c1 c2 c3 1)
    have := hd_le (j + coeffVec c0 c1 c2 c3 2)
    have := hd_le (j + coeffVec c0 c1 c2 c3 3)
    have := hd_le (j + coeffVec c0 c1 c2 c3 4)
    omega
  have h4y : ∀ j, lane W (Nat.shiftLeft y 2) j = 4 * lane W y j := by
    intro j
    rw [nat_shiftLeft_eq, Nat.shiftLeft_eq]
    have h4 : 2 ^ 2 = 4 := rfl
    rw [h4, lane_mul_const (fun k => by have := hR_le k; omega), mul_comm]
  have hnb : ∀ j, lane W (Nat.shiftLeft y 2) j ≤ lane W dt j := by
    intro j
    rw [h4y j, hdt j]
    have hdiag : ∀ b : Fin 5, lane W y j ≤
        ∑ a : Fin 5, if coeffVec c0 c1 c2 c3 a ≤ j + coeffVec c0 c1 c2 c3 b
          then lane W y (j + coeffVec c0 c1 c2 c3 b - coeffVec c0 c1 c2 c3 a) else 0 := by
      intro b
      let f : Fin 5 → ℕ := fun a =>
        if coeffVec c0 c1 c2 c3 a ≤ j + coeffVec c0 c1 c2 c3 b
        then lane W y (j + coeffVec c0 c1 c2 c3 b - coeffVec c0 c1 c2 c3 a) else 0
      calc lane W y j
          = f b := by dsimp [f]; rw [if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel]
        _ ≤ ∑ a : Fin 5, f a := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    have h5 : ∑ _b : Fin 5, lane W y j ≤
        ∑ b : Fin 5, ∑ a : Fin 5,
          if coeffVec c0 c1 c2 c3 a ≤ j + coeffVec c0 c1 c2 c3 b
          then lane W y (j + coeffVec c0 c1 c2 c3 b - coeffVec c0 c1 c2 c3 a) else 0 :=
      Finset.sum_le_sum (fun b _ => hdiag b)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h5
    omega
  have hmv_eq : matvecFact W c0 c1 c2 c3 y = dt - Nat.shiftLeft y 2 := rfl
  refine ⟨fun j => ?_, fun j => ?_⟩
  · rw [hmv_eq, lane_sub_of_no_borrow (by omega) hnb j, hdt j, h4y j]
  · rw [hmv_eq, lane_sub_of_no_borrow (by omega) hnb j]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (hdt_lt j)

lemma nb_sum_le_matvecFact_lane {W R c0 c1 c2 c3 : ℕ}
    (hW : 2 ≤ W) (hWR : 25 * (2 ^ R - 1) < 2 ^ (W - 1))
    {U : Finset (Fin 5 → ℕ)} (hU : U ⊆ verts 5 6)
    {v : Fin 5 → ℕ} (hv : v ∈ verts 5 6) {y : ℕ} (hsmall : ∀ j, lane W y j < 2 ^ R) :
    ∑ u ∈ U.filter (fun u => u = v ∨ adj 5 6 u v), lane W y (linHash c0 c1 c2 c3 u) ≤
    lane W (matvecFact W c0 c1 c2 c3 y) (linHash c0 c1 c2 c3 v) := by
  let h := linHash c0 c1 c2 c3
  let c := coeffVec c0 c1 c2 c3
  let j := h v
  rw [(matvecFact_lane_of_small (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) hW hWR hsmall).1 j]
  let term : Fin 5 × Fin 5 → ℕ := fun p =>
    if c p.1 ≤ j + c p.2 then lane W y (j + c p.2 - c p.1) else 0
  have hsplit : (∑ b : Fin 5, ∑ a : Fin 5, term (a, b)) =
      (∑ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 = p.2), term p) +
      (∑ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 ≠ p.2), term p) := by
    rw [← Fintype.sum_prod_type_right]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 5 × Fin 5))
      (fun p => p.1 = p.2) term).symm
  have hdiag : ∑ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 = p.2), term p =
      5 * lane W y j := by
    have hdiag_eq : (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 = p.2) =
        Finset.univ.image (fun a : Fin 5 => (a, a)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [hdiag_eq, Finset.sum_image (fun a _ b _ hab => (Prod.mk.inj hab).1)]
    have : ∀ a : Fin 5, term (a, a) = lane W y j := fun a => by
      dsimp [term]; rw [if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel]
    simp [this]
  let S := U.filter (fun u => u = v ∨ adj 5 6 u v)
  let S_eq := S.filter (fun u => u = v)
  let S_ne := S.filter (fun u => u ≠ v)
  have hS_split : ∑ u ∈ S, lane W y (h u) =
      ∑ u ∈ S_eq, lane W y (h u) + ∑ u ∈ S_ne, lane W y (h u) :=
    (Finset.sum_filter_add_sum_filter_not S (fun u => u = v) _).symm
  have hSeq_le : ∑ u ∈ S_eq, lane W y (h u) ≤ lane W y j := by
    have hsub : S_eq ⊆ {v} := by
      intro u hu; exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hu).2
    calc ∑ u ∈ S_eq, lane W y (h u)
        ≤ ∑ u ∈ ({v} : Finset (Fin 5 → ℕ)), lane W y (h u) := Finset.sum_le_sum_of_subset hsub
      _ = lane W y j := by simp [j]
  have hSne_adj : ∀ u ∈ S_ne, ∃ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 ≠ p.2),
      (∀ i : Fin 5, u i + (if i = p.1 then 1 else 0) = v i + (if i = p.2 then 1 else 0)) := by
    intro u hu
    have huS := (Finset.mem_filter.mp hu).1
    have hune := (Finset.mem_filter.mp hu).2
    have huU := (Finset.mem_filter.mp huS).1
    have hadj : adj 5 6 u v := (Finset.mem_filter.mp huS).2.resolve_left hune
    obtain ⟨a, b, hab, hswap⟩ := adj_exists_swap (hU huU) hv hadj
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, hswap⟩
  have hSne_le : ∑ u ∈ S_ne, lane W y (h u) ≤
      ∑ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 ≠ p.2), term p := by
    classical
    let pick : (Fin 5 → ℕ) → Fin 5 × Fin 5 := fun u =>
      if hu : u ∈ S_ne then Classical.choose (hSne_adj u hu) else (0, 0)
    have hpick_mem : S_ne.image pick ⊆
        (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 ≠ p.2) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
      simp only [pick, dif_pos hu]
      exact (Classical.choose_spec (hSne_adj u hu)).1
    have hpick_inj : Set.InjOn pick (S_ne : Set (Fin 5 → ℕ)) := by
      intro u1 hu1 u2 hu2 heq
      have hu1' : u1 ∈ S_ne := hu1
      have hu2' : u2 ∈ S_ne := hu2
      simp only [pick, dif_pos hu1', dif_pos hu2'] at heq
      have hs1 := (Classical.choose_spec (hSne_adj u1 hu1')).2
      have hs2 := (Classical.choose_spec (hSne_adj u2 hu2')).2
      rw [heq] at hs1
      ext i
      have h1 := hs1 i
      have h2 := hs2 i
      omega
    have hpick_val : ∀ u ∈ S_ne, lane W y (h u) = term (pick u) := by
      intro u hu
      simp only [pick, dif_pos hu]
      have hswap := (Classical.choose_spec (hSne_adj u hu)).2
      have hlin := linHash_swap (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) hswap
      dsimp only [term, h, c, j]
      rw [if_pos (by omega)]
      have heq_idx : linHash c0 c1 c2 c3 u =
          linHash c0 c1 c2 c3 v + coeffVec c0 c1 c2 c3 (Classical.choose (hSne_adj u hu)).2 -
          coeffVec c0 c1 c2 c3 (Classical.choose (hSne_adj u hu)).1 := by omega
      rw [heq_idx]
    calc ∑ u ∈ S_ne, lane W y (h u)
        = ∑ u ∈ S_ne, term (pick u) := Finset.sum_congr rfl hpick_val
      _ = ∑ p ∈ S_ne.image pick, term p := (Finset.sum_image hpick_inj).symm
      _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 ≠ p.2), term p :=
            Finset.sum_le_sum_of_subset hpick_mem
  have hmain : (∑ b : Fin 5, ∑ a : Fin 5,
      if c a ≤ j + c b then lane W y (j + c b - c a) else 0) =
      5 * lane W y j + ∑ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 ≠ p.2), term p := by
    rw [← hdiag]; exact hsplit
  change ∑ u ∈ S, lane W y (h u) ≤ _
  rw [hS_split, hmain]
  omega

/-- Auxiliary: if every `W`-bit lane of `y` is `< 2^R` with `16 * (2^R - 1) < 2^W`, then `16 * (y % 2^(W*d)) < 2^(W*d)`. -/
lemma rem_bound_of_small {W R : ℕ} (h16 : 16 * (2 ^ R - 1) < 2 ^ W) (d : ℕ) :
    ∀ y, (∀ j, lane W y j < 2 ^ R) → 16 * (y % 2 ^ (W * d)) < 2 ^ (W * d) := by
  induction d with
  | zero => intro y _; simp [Nat.mod_one]
  | succ d ih =>
    intro y hsmall
    have hsplit : y % 2 ^ (W * (d + 1)) = 2 ^ W * ((y / 2 ^ W) % 2 ^ (W * d)) + y % 2 ^ W := by
      rw [mul_add, mul_one, pow_add, mul_comm (2 ^ (W * d)) (2 ^ W), Nat.mod_mul, add_comm]
    have hq := ih (y / 2 ^ W) (fun k => by simpa only [← lane_succ] using hsmall (k + 1))
    have h0 : y % 2 ^ W ≤ 2 ^ R - 1 := Nat.le_sub_one_of_lt (by simpa [lane] using hsmall 0)
    have hpow : 2 ^ (W * (d + 1)) = 2 ^ W * 2 ^ (W * d) := by
      rw [mul_add, mul_one, pow_add, mul_comm]
    rw [hsplit, hpow, mul_add, ← mul_assoc, mul_comm 16 (2 ^ W), mul_assoc]
    have hmul : 2 ^ W * (16 * ((y / 2 ^ W) % 2 ^ (W * d))) ≤ 2 ^ W * (2 ^ (W * d) - 1) :=
      Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt hq)
    have hsub : 2 ^ W * (2 ^ (W * d) - 1) = 2 ^ W * 2 ^ (W * d) - 2 ^ W := by
      rw [Nat.mul_sub, mul_one]
    have hge : 2 ^ W ≤ 2 ^ W * 2 ^ (W * d) := Nat.le_mul_of_pos_right _ (two_pow_pos _)
    omega

/-- Single-multiplication `matvecMul` is BIT-FOR-BIT EQUAL to `matvecFact` whenever `y` has lanes `< 2^R`! -/
theorem matvecMul_eq_matvecFact_of_small {W R c0 c1 c2 c3 y : ℕ}
    (h16 : 16 * (2 ^ R - 1) < 2 ^ W)
    (hsmall : ∀ j, lane W y j < 2 ^ R) :
    matvecMul W c0 c1 c2 c3 y = matvecFact W c0 c1 c2 c3 y := by
  let cmax := max (max c0 c1) (max c2 c3)
  let c := coeffVec c0 c1 c2 c3
  have hc_le : ∀ i : Fin 5, c i ≤ cmax := fun i => by
    fin_cases i <;> simp [c, coeffVec, cmax]
  let d :=
    y + y * 2 ^ (W * c0) + y * 2 ^ (W * c1) + y * 2 ^ (W * c2) + y * 2 ^ (W * c3)
  have hd_eq : d = y * (1 + 2 ^ (W * c0) + 2 ^ (W * c1) + 2 ^ (W * c2) + 2 ^ (W * c3)) := by
    dsimp [d]; ring
  have hkFwd :
      Nat.add (Nat.add (Nat.add (Nat.add 1 (Nat.shiftLeft 1 (W * c0))) (Nat.shiftLeft 1 (W * c1)))
        (Nat.shiftLeft 1 (W * c2))) (Nat.shiftLeft 1 (W * c3)) =
      1 + 2 ^ (W * c0) + 2 ^ (W * c1) + 2 ^ (W * c2) + 2 ^ (W * c3) := by
    simp [Nat.shiftLeft_eq]
  have hkBwd :
      Nat.add (Nat.add (Nat.add (Nat.add (Nat.shiftLeft 1 (W * cmax))
        (Nat.shiftLeft 1 (W * (cmax - c0)))) (Nat.shiftLeft 1 (W * (cmax - c1))))
        (Nat.shiftLeft 1 (W * (cmax - c2)))) (Nat.shiftLeft 1 (W * (cmax - c3))) =
      2 ^ (W * cmax) + 2 ^ (W * (cmax - c0)) + 2 ^ (W * (cmax - c1)) +
        2 ^ (W * (cmax - c2)) + 2 ^ (W * (cmax - c3)) := by
    simp [Nat.shiftLeft_eq]
  have hsum_b : ∀ b : Fin 5,
      ∃ Rb : ℕ,
        d * 2 ^ (W * (cmax - c b)) = (d / 2 ^ (W * c b)) * 2 ^ (W * cmax) + Rb ∧
        16 * Rb < (Finset.univ.filter (fun a : Fin 5 => c a < c b)).card * 2 ^ (W * cmax) + 1 := by
    intro b
    have hd_sum : d = ∑ a : Fin 5, y * 2 ^ (W * c a) := by
      rw [sum_fin5]; simp [d, c, coeffVec]; omega
    let r_a : Fin 5 → ℕ := fun a =>
      if c a < c b then (y % 2 ^ (W * (c b - c a))) * 2 ^ (W * c a) else 0
    let q_a : Fin 5 → ℕ := fun a =>
      if c a < c b then y / 2 ^ (W * (c b - c a)) else y * 2 ^ (W * (c a - c b))
    have hda : ∀ a : Fin 5, q_a a * 2 ^ (W * c b) + r_a a = y * 2 ^ (W * c a) := by
      intro a
      by_cases hlt : c a < c b
      · simp only [q_a, r_a, if_pos hlt]
        have hp : 2 ^ (W * c b) = 2 ^ (W * (c b - c a)) * 2 ^ (W * c a) := by
          rw [← pow_add, ← mul_add, Nat.sub_add_cancel (le_of_lt hlt)]
        rw [hp, ← mul_assoc, ← add_mul, mul_comm (y / _), Nat.div_add_mod]
      · simp only [q_a, r_a, if_neg hlt, add_zero]
        rw [mul_assoc, ← pow_add, ← mul_add, Nat.sub_add_cancel (Nat.le_of_not_lt hlt)]
    have hr_bound : ∀ a : Fin 5,
        16 * (r_a a * 2 ^ (W * (cmax - c b))) ≤
          (if c a < c b then 1 else 0) * (2 ^ (W * cmax) - 1) := by
      intro a
      by_cases hlt : c a < c b
      · simp only [r_a, if_pos hlt, one_mul]
        have h1 : c a + (cmax - c b) = cmax - (c b - c a) := by have := hc_le b; omega
        have h2 : c b - c a + (cmax - (c b - c a)) = cmax := by have := hc_le b; omega
        rw [mul_assoc, ← pow_add, ← mul_add, h1, ← mul_assoc]
        have hlt1 := rem_bound_of_small h16 (c b - c a) y hsmall
        have hlt2 : 16 * (y % 2 ^ (W * (c b - c a))) * 2 ^ (W * (cmax - (c b - c a))) <
            2 ^ (W * cmax) := by
          calc _ < 2 ^ (W * (c b - c a)) * 2 ^ (W * (cmax - (c b - c a))) :=
                Nat.mul_lt_mul_of_pos_right hlt1 (two_pow_pos _)
            _ = 2 ^ (W * cmax) := by rw [← pow_add, ← mul_add, h2]
        exact Nat.le_sub_one_of_lt hlt2
      · simp [r_a, if_neg hlt]
    have hsum_r_lt : ∑ a : Fin 5, r_a a < 2 ^ (W * c b) := by
      have h16sum : 16 * ((∑ a : Fin 5, r_a a) * 2 ^ (W * (cmax - c b))) ≤
          5 * (2 ^ (W * cmax) - 1) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        calc ∑ a : Fin 5, 16 * (r_a a * 2 ^ (W * (cmax - c b)))
            ≤ ∑ a : Fin 5, (if c a < c b then 1 else 0) * (2 ^ (W * cmax) - 1) :=
              Finset.sum_le_sum (fun a _ => hr_bound a)
          _ ≤ ∑ _a : Fin 5, (2 ^ (W * cmax) - 1) := by
              apply Finset.sum_le_sum; intro a _; split_ifs <;> omega
          _ = 5 * (2 ^ (W * cmax) - 1) := by simp
      have hpow : 2 ^ (W * c b) * 2 ^ (W * (cmax - c b)) = 2 ^ (W * cmax) := by
        rw [← pow_add, ← mul_add, Nat.add_sub_of_le (hc_le b)]
      by_contra hge; push Not at hge
      have : 16 * 2 ^ (W * cmax) ≤ 16 * ((∑ a : Fin 5, r_a a) * 2 ^ (W * (cmax - c b))) := by
        rw [← hpow]
        exact Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right _ hge)
      have hpos : 0 < 2 ^ (W * cmax) := two_pow_pos _
      omega
    have hd_decomp : d = (∑ a : Fin 5, q_a a) * 2 ^ (W * c b) + ∑ a : Fin 5, r_a a := by
      rw [hd_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _; exact (hda a).symm
    have hdiv_d : d / 2 ^ (W * c b) = ∑ a : Fin 5, q_a a := by
      rw [hd_decomp, mul_comm (∑ a : Fin 5, q_a a), Nat.mul_add_div (two_pow_pos _),
          Nat.div_eq_of_lt hsum_r_lt, add_zero]
    refine ⟨(∑ a : Fin 5, r_a a) * 2 ^ (W * (cmax - c b)), ?_, ?_⟩
    · conv_lhs => rw [hd_decomp]
      rw [add_mul, mul_assoc, ← pow_add, ← mul_add, Nat.add_sub_of_le (hc_le b), hdiv_d]
    · rw [Finset.sum_mul, Finset.mul_sum]
      have hle := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hr_bound a)
      have hcard_eq : ∑ a : Fin 5, (if c a < c b then 1 else 0) * (2 ^ (W * cmax) - 1) =
          (Finset.univ.filter (fun a : Fin 5 => c a < c b)).card * (2 ^ (W * cmax) - 1) := by
        rw [← Finset.sum_mul, ← Finset.sum_filter]
        simp
      rw [hcard_eq] at hle
      have hmul_le : (Finset.univ.filter (fun a : Fin 5 => c a < c b)).card * (2 ^ (W * cmax) - 1) ≤
          (Finset.univ.filter (fun a : Fin 5 => c a < c b)).card * 2 ^ (W * cmax) :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      omega
  choose R_b hRb_eq hRb_lt using hsum_b
  have hcards : ∑ b : Fin 5, (Finset.univ.filter (fun a : Fin 5 => c a < c b)).card ≤ 10 := by
    have h2 : 2 * ∑ b : Fin 5, (Finset.univ.filter (fun a : Fin 5 => c a < c b)).card ≤ 20 := by
      have hpair : ∑ b : Fin 5, (Finset.univ.filter (fun a : Fin 5 => c a < c b)).card =
          ((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => c p.1 < c p.2)).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type_right]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      have hswap_card :
          ((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => c p.1 < c p.2)).card =
          ((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => c p.2 < c p.1)).card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
        · intro p1 _ p2 _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
        · intro p hp
          refine ⟨(p.2, p.1), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      have hdisj : Disjoint
          ((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => c p.1 < c p.2))
          ((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => c p.2 < c p.1)) := by
        rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
      have hsub : ((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => c p.1 < c p.2)) ∪
          ((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => c p.2 < c p.1)) ⊆
          (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 ≠ p.2) := by
        intro p hp
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        intro heq; rw [heq] at hp; omega
      have hoff : ((Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 ≠ p.2)).card = 20 := by
        decide
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hoff, ← hswap_card] at hle
      omega
    omega
  have hR_tot_lt : ∑ b : Fin 5, R_b b < 2 ^ (W * cmax) := by
    have h16R : 16 * ∑ b : Fin 5, R_b b ≤ 10 * 2 ^ (W * cmax) + 5 := by
      rw [Finset.mul_sum]
      calc ∑ b : Fin 5, 16 * R_b b
          ≤ ∑ b : Fin 5, ((Finset.univ.filter (fun a : Fin 5 => c a < c b)).card * 2 ^ (W * cmax)) := by
            apply Finset.sum_le_sum; intro b _; have := hRb_lt b; omega
        _ = (∑ b : Fin 5, (Finset.univ.filter (fun a : Fin 5 => c a < c b)).card) * 2 ^ (W * cmax) := by
            rw [Finset.sum_mul]
        _ ≤ 10 * 2 ^ (W * cmax) := Nat.mul_le_mul_right _ hcards
        _ ≤ 10 * 2 ^ (W * cmax) + 5 := Nat.le_add_right _ _
    have hpos : 1 ≤ 2 ^ (W * cmax) := Nat.one_le_pow _ _ (by decide)
    omega
  have hdt_sum :
      d * (2 ^ (W * cmax) + 2 ^ (W * (cmax - c0)) + 2 ^ (W * (cmax - c1)) +
           2 ^ (W * (cmax - c2)) + 2 ^ (W * (cmax - c3))) =
      (d + d / 2 ^ (W * c0) + d / 2 ^ (W * c1) + d / 2 ^ (W * c2) + d / 2 ^ (W * c3)) *
        2 ^ (W * cmax) + ∑ b : Fin 5, R_b b := by
    have hL : d * (2 ^ (W * cmax) + 2 ^ (W * (cmax - c0)) + 2 ^ (W * (cmax - c1)) +
        2 ^ (W * (cmax - c2)) + 2 ^ (W * (cmax - c3))) =
        ∑ b : Fin 5, d * 2 ^ (W * (cmax - c b)) := by
      rw [sum_fin5]; simp [c, coeffVec]; ring
    have hR : ∑ b : Fin 5, d / 2 ^ (W * c b) =
        d + d / 2 ^ (W * c0) + d / 2 ^ (W * c1) + d / 2 ^ (W * c2) + d / 2 ^ (W * c3) := by
      rw [sum_fin5]; simp [c, coeffVec]; omega
    rw [hL, ← hR, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _; exact hRb_eq b
  have hdt_ge4 : 4 * y ≤
      d + d / 2 ^ (W * c0) + d / 2 ^ (W * c1) + d / 2 ^ (W * c2) + d / 2 ^ (W * c3) := by
    have h0 : y ≤ d / 2 ^ (W * c0) := by
      rw [Nat.le_div_iff_mul_le (two_pow_pos _)]; dsimp [d]; omega
    have h1 : y ≤ d / 2 ^ (W * c1) := by
      rw [Nat.le_div_iff_mul_le (two_pow_pos _)]; dsimp [d]; omega
    have h2 : y ≤ d / 2 ^ (W * c2) := by
      rw [Nat.le_div_iff_mul_le (two_pow_pos _)]; dsimp [d]; omega
    have h3 : y ≤ d / 2 ^ (W * c3) := by
      rw [Nat.le_div_iff_mul_le (two_pow_pos _)]; dsimp [d]; omega
    dsimp [d] at *; omega
  unfold matvecMul matvecKer matvecFact
  change (y * ((Nat.add (Nat.add (Nat.add (Nat.add 1 (Nat.shiftLeft 1 (W * c0))) (Nat.shiftLeft 1 (W * c1)))
    (Nat.shiftLeft 1 (W * c2))) (Nat.shiftLeft 1 (W * c3))) *
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.shiftLeft 1 (W * cmax)) (Nat.shiftLeft 1 (W * (cmax - c0))))
      (Nat.shiftLeft 1 (W * (cmax - c1)))) (Nat.shiftLeft 1 (W * (cmax - c2))))
      (Nat.shiftLeft 1 (W * (cmax - c3)))) -
    Nat.shiftLeft 4 (W * cmax))) >>> (W * cmax) = _
  rw [hkFwd, hkBwd, nat_shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_sub, ← mul_assoc, ← hd_eq, hdt_sum]
  have hsub_mul :
      ((d + d / 2 ^ (W * c0) + d / 2 ^ (W * c1) + d / 2 ^ (W * c2) + d / 2 ^ (W * c3)) *
        2 ^ (W * cmax) + ∑ b : Fin 5, R_b b) - y * (4 * 2 ^ (W * cmax)) =
      ((d + d / 2 ^ (W * c0) + d / 2 ^ (W * c1) + d / 2 ^ (W * c2) + d / 2 ^ (W * c3)) - 4 * y) *
        2 ^ (W * cmax) + ∑ b : Fin 5, R_b b := by
    have h4 : y * (4 * 2 ^ (W * cmax)) = (4 * y) * 2 ^ (W * cmax) := by ring
    rw [h4, Nat.sub_mul]
    have hle : (4 * y) * 2 ^ (W * cmax) ≤
        (d + d / 2 ^ (W * c0) + d / 2 ^ (W * c1) + d / 2 ^ (W * c2) + d / 2 ^ (W * c3)) *
        2 ^ (W * cmax) := Nat.mul_le_mul_right _ hdt_ge4
    omega
  rw [hsub_mul, Nat.shiftRight_eq_div_pow, mul_comm _ (2 ^ (W * cmax)),
      Nat.mul_add_div (two_pow_pos _), Nat.div_eq_of_lt hR_tot_lt, add_zero]
  simp only [d, nat_add_eq, nat_sub_eq, nat_shiftLeft_eq, nat_shiftRight_eq,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h4 : y * 2 ^ 2 = 4 * y := by ring
  rw [h4]

/-! ## Section 3: Exact Soundness of `checkDualWithMy`, `checkDualExact`, `checkDualSafe` & B&B -/

/-- Precomputed-constant dual checker (zero runtime overhead inside PDHG loop!). -/
def checkDualWithMy (laneMod halfLane hiBits onesA k y my : ℕ) : Bool :=
  let sy := Nat.mod y laneMod
  match Nat.beq sy 0 with
  | true => false
  | false =>
    let cap := Nat.div (Nat.sub sy 1) k
    match Nat.ble halfLane cap with
    | true => false
    | false =>
      let bias := Nat.mul onesA (Nat.sub (Nat.sub halfLane 1) cap)
      Nat.beq (Nat.land (Nat.add my bias) hiBits) 0

/-- Self-contained 100% overflow-safe dual certificate checker (using `matvecFact`). -/
def checkDualExact (W R c0 c1 c2 c3 laneMod halfLane hiBits onesU onesA k y : ℕ) : Bool :=
  let smallMask1 := Nat.sub (Nat.shiftLeft 1 R) 1
  match Nat.beq (Nat.land y (Nat.mul onesU smallMask1)) y with
  | false => false
  | true =>
    let maskA := Nat.mul onesA (Nat.sub halfLane 1)
    let my := Nat.land (matvecFact W c0 c1 c2 c3 y) maskA
    checkDualWithMy laneMod halfLane hiBits onesA k y my

/-- Self-contained 100% overflow-safe dual certificate checker (using 2-op `matvecMul`!). -/
def checkDualExactMul (W R c0 c1 c2 c3 laneMod halfLane hiBits onesU onesA k y : ℕ) : Bool :=
  let smallMask1 := Nat.sub (Nat.shiftLeft 1 R) 1
  match Nat.beq (Nat.land y (Nat.mul onesU smallMask1)) y with
  | false => false
  | true =>
    let maskA := Nat.mul onesA (Nat.sub halfLane 1)
    let my := Nat.land (matvecMul W c0 c1 c2 c3 y) maskA
    checkDualWithMy laneMod halfLane hiBits onesA k y my

/-- Multi-shift fallback `checkDualSafe` (handles `ya'` with lanes `≥ 2^R` by shifting per lane right by 0/2/4/5 bits). -/
def checkDualSafe (W R c0 c1 c2 c3 laneMod halfLane hiBits onesU onesA k y : ℕ) : Bool :=
  match checkDualExact W R c0 c1 c2 c3 laneMod halfLane hiBits onesU onesA k y with
  | true => true
  | false =>
    let m := Nat.mul onesU (Nat.sub (Nat.shiftLeft 1 R) 1)
    match checkDualExact W R c0 c1 c2 c3 laneMod halfLane hiBits onesU onesA k
        (Nat.land (Nat.shiftRight y 2) m) with
    | true => true
    | false =>
      match checkDualExact W R c0 c1 c2 c3 laneMod halfLane hiBits onesU onesA k
          (Nat.land (Nat.shiftRight y 4) m) with
      | true => true
      | false =>
        checkDualExact W R c0 c1 c2 c3 laneMod halfLane hiBits onesU onesA k
          (Nat.land (Nat.shiftRight y 5) m)

/-- Core no-solution predicate for a B&B subproblem `(U, A, k)`. -/
def NoSol (U A : Finset (Fin 5 → ℕ)) (k : ℕ) : Prop :=
  ∀ S : Finset (Fin 5 → ℕ), S ⊆ A → IsIndep 5 6 S →
    (∀ u ∈ U, ∃ v ∈ S, u = v ∨ adj 5 6 u v) → k < S.card

/-- Master soundness theorem for `checkDualWithMy` (parameterized by `(W, R, N, c0, c1, c2, c3)`). -/
theorem checkDualWithMy_sound
    {W R N c0 c1 c2 c3 laneMod halfLane hiBits : ℕ}
    (hW : 2 ≤ W) (hRW : R ≤ W) (hWR : 25 * (2 ^ R - 1) < 2 ^ (W - 1))
    (hlaneMod : laneMod = 2 ^ W - 1)
    (hhalf : halfLane = 2 ^ (W - 1))
    (hhi : hiBits = Nat.shiftLeft (Nat.div (Nat.sub (Nat.shiftLeft 1 (W * N)) 1) (2 ^ W - 1)) (W - 1))
    (hinj : Set.InjOn (linHash c0 c1 c2 c3) (verts 5 6 : Set (Fin 5 → ℕ)))
    (hltN : ∀ e ∈ verts 5 6, linHash c0 c1 c2 c3 e < N)
    {U A : Finset (Fin 5 → ℕ)} (hU : U ⊆ verts 5 6) (hA : A ⊆ verts 5 6)
    {k y : ℕ}
    (hsupp : Nat.land y (onesOf W c0 c1 c2 c3 U * (2 ^ R - 1)) = y)
    (hchk : checkDualWithMy laneMod halfLane hiBits (onesOf W c0 c1 c2 c3 A) k y
      (Nat.land (matvecFact W c0 c1 c2 c3 y) (onesOf W c0 c1 c2 c3 A * (2 ^ (W - 1) - 1))) = true) :
    NoSol U A k := by
  subst hlaneMod hhalf hhi
  have hW1 : 1 ≤ W := by omega
  have hB2 : 2 ^ W = 2 * 2 ^ (W - 1) := by
    have : W = (W - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  obtain ⟨hy_lt, hsmall, hsupp_lane⟩ := lane_of_land_mask hW1 hRW hinj hltN hU hsupp
  have hmv_lt := (matvecFact_lane_of_small (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) hW hWR hsmall).2
  dsimp only [checkDualWithMy] at hchk
  set sy := Nat.mod y (2 ^ W - 1)
  cases hsy0 : Nat.beq sy 0
  · rw [hsy0] at hchk; dsimp only at hchk
    have hsy_pos : 0 < sy := by
      by_contra h0
      have hsy_eq : sy = 0 := by omega
      rw [hsy_eq] at hsy0
      exact Bool.noConfusion hsy0
    set cap := Nat.div (Nat.sub sy 1) k
    cases hcap_ge : Nat.ble (2 ^ (W - 1)) cap
    · rw [hcap_ge] at hchk; dsimp only at hchk
      have hcap_lt : cap < 2 ^ (W - 1) := by
        by_contra hge; push Not at hge
        have : Nat.ble (2 ^ (W - 1)) cap = true := Nat.ble_eq.mpr hge
        rw [this] at hcap_ge; exact Bool.noConfusion hcap_ge
      set my := Nat.land (matvecFact W c0 c1 c2 c3 y) (onesOf W c0 c1 c2 c3 A * (2 ^ (W - 1) - 1))
      set bias := Nat.mul (onesOf W c0 c1 c2 c3 A) (Nat.sub (Nat.sub (2 ^ (W - 1)) 1) cap)
      have hzero_hi :
          Nat.land (Nat.add my bias)
            (Nat.shiftLeft (Nat.div (Nat.sub (Nat.shiftLeft 1 (W * N)) 1) (2 ^ W - 1)) (W - 1)) = 0 :=
        (nat_beq_eq_true _ _).mp hchk
      have hboundA : ∀ v ∈ A, lane W (matvecFact W c0 c1 c2 c3 y) (linHash c0 c1 c2 c3 v) ≤ cap := by
        intro v hvA
        have hbias_c_lt : 2 ^ (W - 1) - 1 - cap < 2 ^ W := by omega
        have hlane_my := lane_land_valMask hinj hA hmv_lt
        have hlane_bias := lane_onesOf_mul hinj hA hbias_c_lt
        have hnc : ∀ j, lane W my j + lane W bias j < 2 ^ W := by
          intro j
          rw [hlane_my j, show bias = onesOf W c0 c1 c2 c3 A * (2 ^ (W - 1) - 1 - cap) from rfl,
              hlane_bias j]
          split_ifs
          · have := hmv_lt j; omega
          · omega
        have hsum_lane :
            lane W (my + bias) (linHash c0 c1 c2 c3 v) =
            lane W (matvecFact W c0 c1 c2 c3 y) (linHash c0 c1 c2 c3 v) + (2 ^ (W - 1) - 1 - cap) := by
          rw [lane_add_of_no_carry hnc (linHash c0 c1 c2 c3 v),
              hlane_my (linHash c0 c1 c2 c3 v),
              show bias = onesOf W c0 c1 c2 c3 A * (2 ^ (W - 1) - 1 - cap) from rfl,
              hlane_bias (linHash c0 c1 c2 c3 v),
              if_pos ⟨v, hvA, rfl⟩, if_pos ⟨v, hvA, rfl⟩]
        have hbit : (lane W (my + bias) (linHash c0 c1 c2 c3 v)).testBit (W - 1) = false := by
          rw [testBit_lane W _ _ _ (by omega)]
          have h0 := congrArg (fun z => z.testBit (W * linHash c0 c1 c2 c3 v + (W - 1))) hzero_hi
          rw [nat_land_eq, nat_add_eq, Nat.testBit_and, Nat.zero_testBit,
              hiBits_testBit hW1 (hltN v (hA hvA)), Bool.and_true] at h0
          exact h0
        have hlt_half : lane W (my + bias) (linHash c0 c1 c2 c3 v) < 2 ^ (W - 1) := by
          by_contra hge_half
          push Not at hge_half
          have hltB : lane W (my + bias) (linHash c0 c1 c2 c3 v) < 2 ^ W := lane_lt W _ _
          have hdiv1 : lane W (my + bias) (linHash c0 c1 c2 c3 v) / 2 ^ (W - 1) = 1 := by
            have h1 : 1 ≤ lane W (my + bias) (linHash c0 c1 c2 c3 v) / 2 ^ (W - 1) :=
              Nat.div_pos hge_half (two_pow_pos _)
            have h2 : lane W (my + bias) (linHash c0 c1 c2 c3 v) / 2 ^ (W - 1) < 2 := by
              rw [Nat.div_lt_iff_lt_mul (two_pow_pos _)]; omega
            omega
          have ht : (lane W (my + bias) (linHash c0 c1 c2 c3 v)).testBit (W - 1) = true := by
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv1]; rfl
          rw [ht] at hbit; exact Bool.noConfusion hbit
        omega
      intro S hSA _hSind hSdom
      by_contra hle_k
      push Not at hle_k
      have hsy_le_range : sy ≤ ∑ j ∈ Finset.range N, lane W y j :=
        mod_laneMod_le_sum_lanes hW hy_lt
      have hrange_eq_U : ∑ j ∈ Finset.range N, lane W y j =
          ∑ u ∈ U, lane W y (linHash c0 c1 c2 c3 u) := by
        have himg_sub : U.image (linHash c0 c1 c2 c3) ⊆ Finset.range N := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨u, huU, rfl⟩
          exact Finset.mem_range.mpr (hltN u (hU huU))
        have hzero_out : ∀ j ∈ Finset.range N, j ∉ U.image (linHash c0 c1 c2 c3) → lane W y j = 0 := by
          intro j _ hjnot
          by_contra hne
          obtain ⟨u, huU, rfl⟩ := hsupp_lane j hne
          exact hjnot (Finset.mem_image.mpr ⟨u, huU, rfl⟩)
        rw [← Finset.sum_subset himg_sub hzero_out, Finset.sum_image]
        intro a ha b hb hab
        exact hinj (hU ha) (hU hb) hab
      have hdouble : ∑ u ∈ U, lane W y (linHash c0 c1 c2 c3 u) ≤
          ∑ v ∈ S, ∑ u ∈ U.filter (fun u => u = v ∨ adj 5 6 u v), lane W y (linHash c0 c1 c2 c3 u) := by
        have hstep1 : ∑ u ∈ U, lane W y (linHash c0 c1 c2 c3 u) ≤
            ∑ u ∈ U, ∑ v ∈ S,
              if (u = v ∨ adj 5 6 u v) then lane W y (linHash c0 c1 c2 c3 u) else 0 := by
          apply Finset.sum_le_sum
          intro u huU
          obtain ⟨v, hvS, huv⟩ := hSdom u huU
          calc lane W y (linHash c0 c1 c2 c3 u)
              = (if (u = v ∨ adj 5 6 u v) then lane W y (linHash c0 c1 c2 c3 u) else 0) := by
                rw [if_pos huv]
            _ ≤ ∑ v' ∈ S, if (u = v' ∨ adj 5 6 u v') then lane W y (linHash c0 c1 c2 c3 u) else 0 :=
                  Finset.single_le_sum
                    (f := fun v' => if (u = v' ∨ adj 5 6 u v') then lane W y (linHash c0 c1 c2 c3 u) else 0)
                    (fun _ _ => Nat.zero_le _) hvS
        refine le_trans hstep1 ?_
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro v _
        rw [Finset.sum_filter]
      have hsum_S : ∑ v ∈ S, ∑ u ∈ U.filter (fun u => u = v ∨ adj 5 6 u v),
          lane W y (linHash c0 c1 c2 c3 u) ≤ S.card * cap := by
        calc ∑ v ∈ S, ∑ u ∈ U.filter (fun u => u = v ∨ adj 5 6 u v), lane W y (linHash c0 c1 c2 c3 u)
            ≤ ∑ _v ∈ S, cap := by
              apply Finset.sum_le_sum
              intro v hvS
              exact le_trans (nb_sum_le_matvecFact_lane hW hWR hU (hA (hSA hvS)) hsmall)
                (hboundA v (hSA hvS))
          _ = S.card * cap := by simp
      have hcap_mul : k * cap ≤ sy - 1 := by
        rw [mul_comm]; exact Nat.div_mul_le_self (sy - 1) k
      have hS_mul : S.card * cap ≤ k * cap := Nat.mul_le_mul_right cap hle_k
      omega
    · rw [hcap_ge] at hchk; exact Bool.noConfusion hchk
  · rw [hsy0] at hchk; exact Bool.noConfusion hchk

theorem checkDualExact_sound
    {W R N c0 c1 c2 c3 laneMod halfLane hiBits : ℕ}
    (hW : 2 ≤ W) (hRW : R ≤ W) (hWR : 25 * (2 ^ R - 1) < 2 ^ (W - 1))
    (hlaneMod : laneMod = 2 ^ W - 1)
    (hhalf : halfLane = 2 ^ (W - 1))
    (hhi : hiBits = Nat.shiftLeft (Nat.div (Nat.sub (Nat.shiftLeft 1 (W * N)) 1) (2 ^ W - 1)) (W - 1))
    (hinj : Set.InjOn (linHash c0 c1 c2 c3) (verts 5 6 : Set (Fin 5 → ℕ)))
    (hltN : ∀ e ∈ verts 5 6, linHash c0 c1 c2 c3 e < N)
    {U A : Finset (Fin 5 → ℕ)} (hU : U ⊆ verts 5 6) (hA : A ⊆ verts 5 6)
    {k y : ℕ}
    (hchk : checkDualExact W R c0 c1 c2 c3 laneMod halfLane hiBits
      (onesOf W c0 c1 c2 c3 U) (onesOf W c0 c1 c2 c3 A) k y = true) :
    NoSol U A k := by
  dsimp only [checkDualExact] at hchk
  have hsm : Nat.sub (Nat.shiftLeft 1 R) 1 = 2 ^ R - 1 := by
    rw [nat_sub_eq, nat_shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
  cases hs : Nat.beq (Nat.land y (Nat.mul (onesOf W c0 c1 c2 c3 U) (Nat.sub (Nat.shiftLeft 1 R) 1))) y
  · rw [hs] at hchk; exact Bool.noConfusion hchk
  · rw [hs] at hchk; dsimp only at hchk
    have hsupp : Nat.land y (onesOf W c0 c1 c2 c3 U * (2 ^ R - 1)) = y := by
      rw [← hsm]; exact (nat_beq_eq_true _ _).mp hs
    rw [hhalf] at hchk
    exact checkDualWithMy_sound hW hRW hWR hlaneMod rfl hhi hinj hltN hU hA hsupp hchk

theorem checkDualExactMul_sound
    {W R N c0 c1 c2 c3 laneMod halfLane hiBits : ℕ}
    (hW : 2 ≤ W) (hRW : R ≤ W) (hWR : 25 * (2 ^ R - 1) < 2 ^ (W - 1))
    (hlaneMod : laneMod = 2 ^ W - 1)
    (hhalf : halfLane = 2 ^ (W - 1))
    (hhi : hiBits = Nat.shiftLeft (Nat.div (Nat.sub (Nat.shiftLeft 1 (W * N)) 1) (2 ^ W - 1)) (W - 1))
    (hinj : Set.InjOn (linHash c0 c1 c2 c3) (verts 5 6 : Set (Fin 5 → ℕ)))
    (hltN : ∀ e ∈ verts 5 6, linHash c0 c1 c2 c3 e < N)
    {U A : Finset (Fin 5 → ℕ)} (hU : U ⊆ verts 5 6) (hA : A ⊆ verts 5 6)
    {k y : ℕ}
    (hchk : checkDualExactMul W R c0 c1 c2 c3 laneMod halfLane hiBits
      (onesOf W c0 c1 c2 c3 U) (onesOf W c0 c1 c2 c3 A) k y = true) :
    NoSol U A k := by
  have hB2 : 2 ^ W = 2 * 2 ^ (W - 1) := by
    have : W = (W - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  have h16 : 16 * (2 ^ R - 1) < 2 ^ W := by omega
  dsimp only [checkDualExactMul] at hchk
  have hsm : Nat.sub (Nat.shiftLeft 1 R) 1 = 2 ^ R - 1 := by
    rw [nat_sub_eq, nat_shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
  cases hs : Nat.beq (Nat.land y (Nat.mul (onesOf W c0 c1 c2 c3 U) (Nat.sub (Nat.shiftLeft 1 R) 1))) y
  · rw [hs] at hchk; exact Bool.noConfusion hchk
  · rw [hs] at hchk; dsimp only at hchk
    have hsupp : Nat.land y (onesOf W c0 c1 c2 c3 U * (2 ^ R - 1)) = y := by
      rw [← hsm]; exact (nat_beq_eq_true _ _).mp hs
    have hsmall := (lane_of_land_mask (by omega) hRW hinj hltN hU hsupp).2.1
    rw [matvecMul_eq_matvecFact_of_small h16 hsmall, hhalf] at hchk
    exact checkDualWithMy_sound hW hRW hWR hlaneMod rfl hhi hinj hltN hU hA hsupp hchk

theorem checkDualSafe_sound
    {W R N c0 c1 c2 c3 laneMod halfLane hiBits : ℕ}
    (hW : 2 ≤ W) (hRW : R ≤ W) (hWR : 25 * (2 ^ R - 1) < 2 ^ (W - 1))
    (hlaneMod : laneMod = 2 ^ W - 1)
    (hhalf : halfLane = 2 ^ (W - 1))
    (hhi : hiBits = Nat.shiftLeft (Nat.div (Nat.sub (Nat.shiftLeft 1 (W * N)) 1) (2 ^ W - 1)) (W - 1))
    (hinj : Set.InjOn (linHash c0 c1 c2 c3) (verts 5 6 : Set (Fin 5 → ℕ)))
    (hltN : ∀ e ∈ verts 5 6, linHash c0 c1 c2 c3 e < N)
    {U A : Finset (Fin 5 → ℕ)} (hU : U ⊆ verts 5 6) (hA : A ⊆ verts 5 6)
    {k y : ℕ}
    (hchk : checkDualSafe W R c0 c1 c2 c3 laneMod halfLane hiBits
      (onesOf W c0 c1 c2 c3 U) (onesOf W c0 c1 c2 c3 A) k y = true) :
    NoSol U A k := by
  unfold checkDualSafe at hchk
  cases h0 : checkDualExact W R c0 c1 c2 c3 laneMod halfLane hiBits
      (onesOf W c0 c1 c2 c3 U) (onesOf W c0 c1 c2 c3 A) k y
  · rw [h0] at hchk; dsimp only at hchk
    cases h2 : checkDualExact W R c0 c1 c2 c3 laneMod halfLane hiBits
        (onesOf W c0 c1 c2 c3 U) (onesOf W c0 c1 c2 c3 A) k
        (Nat.land (Nat.shiftRight y 2) (Nat.mul (onesOf W c0 c1 c2 c3 U) (Nat.sub (Nat.shiftLeft 1 R) 1)))
    · rw [h2] at hchk; dsimp only at hchk
      cases h4 : checkDualExact W R c0 c1 c2 c3 laneMod halfLane hiBits
          (onesOf W c0 c1 c2 c3 U) (onesOf W c0 c1 c2 c3 A) k
          (Nat.land (Nat.shiftRight y 4) (Nat.mul (onesOf W c0 c1 c2 c3 U) (Nat.sub (Nat.shiftLeft 1 R) 1)))
      · rw [h4] at hchk; dsimp only at hchk
        exact checkDualExact_sound hW hRW hWR hlaneMod hhalf hhi hinj hltN hU hA hchk
      · exact checkDualExact_sound hW hRW hWR hlaneMod hhalf hhi hinj hltN hU hA h4
    · exact checkDualExact_sound hW hRW hWR hlaneMod hhalf hhi hinj hltN hU hA h2
  · exact checkDualExact_sound hW hRW hWR hlaneMod hhalf hhi hinj hltN hU hA h0

/-! ### Bitmask-to-Finset Algebra & B&B Branching Soundness -/

lemma onesOf_inter {W c0 c1 c2 c3 : ℕ} (hW : 1 ≤ W)
    (hinj : Set.InjOn (linHash c0 c1 c2 c3) (verts 5 6 : Set (Fin 5 → ℕ)))
    {S T : Finset (Fin 5 → ℕ)} (hS : S ⊆ verts 5 6) (hT : T ⊆ verts 5 6) :
    Nat.land (onesOf W c0 c1 c2 c3 S) (onesOf W c0 c1 c2 c3 T) =
    onesOf W c0 c1 c2 c3 (S ∩ T) := by
  have h1lt : 1 < 2 ^ W := one_lt_pow₀ (by decide : 1 < 2) (by omega)
  have hST : S ∩ T ⊆ verts 5 6 := fun x hx => hS (Finset.mem_inter.mp hx).1
  have hbit : ∀ (X : Finset (Fin 5 → ℕ)), X ⊆ verts 5 6 → ∀ t : ℕ,
      (onesOf W c0 c1 c2 c3 X).testBit t =
      (decide (t % W = 0) && decide (∃ e ∈ X, linHash c0 c1 c2 c3 e = t / W)) := by
    intro X hX t
    have ht : t = W * (t / W) + t % W := (Nat.div_add_mod t W).symm
    have hmod_lt : t % W < W := Nat.mod_lt t (by omega)
    conv_lhs => rw [ht]
    rw [← testBit_lane W _ (t / W) (t % W) hmod_lt]
    have hl := lane_onesOf_mul hinj hX h1lt (t / W)
    rw [mul_one] at hl
    rw [hl]
    by_cases hm : t % W = 0
    · rw [hm, decide_eq_true rfl, Bool.true_and]
      split_ifs with hex
      · rw [decide_eq_true hex]; rfl
      · rw [decide_eq_false hex]; rfl
    · rw [decide_eq_false hm, Bool.false_and]
      split_ifs
      · rw [Nat.testBit_eq_false_of_lt]
        exact one_lt_pow₀ (by decide : 1 < 2) (by omega)
      · exact Nat.zero_testBit _
  apply Nat.eq_of_testBit_eq
  intro t
  rw [nat_land_eq, Nat.testBit_and, hbit S hS t, hbit T hT t, hbit (S ∩ T) hST t]
  by_cases hm : t % W = 0
  · rw [decide_eq_true hm, Bool.true_and, Bool.true_and, Bool.true_and]
    by_cases h1 : ∃ e ∈ S, linHash c0 c1 c2 c3 e = t / W
    · by_cases h2 : ∃ e ∈ T, linHash c0 c1 c2 c3 e = t / W
      · rcases h1 with ⟨e1, he1S, he1⟩
        rcases h2 with ⟨e2, he2T, he2⟩
        have heq : e1 = e2 := hinj (hS he1S) (hT he2T) (he1.trans he2.symm)
        subst heq
        rw [decide_eq_true ⟨e1, he1S, he1⟩, decide_eq_true ⟨e1, he2T, he1⟩,
            decide_eq_true ⟨e1, Finset.mem_inter.mpr ⟨he1S, he2T⟩, he1⟩]
        rfl
      · have h3 : ¬ ∃ e ∈ S ∩ T, linHash c0 c1 c2 c3 e = t / W := by
          rintro ⟨e, he, h⟩; exact h2 ⟨e, (Finset.mem_inter.mp he).2, h⟩
        rw [decide_eq_false h2, decide_eq_false h3, Bool.and_false]
    · have h3 : ¬ ∃ e ∈ S ∩ T, linHash c0 c1 c2 c3 e = t / W := by
        rintro ⟨e, he, h⟩; exact h1 ⟨e, (Finset.mem_inter.mp he).1, h⟩
      rw [decide_eq_false h1, decide_eq_false h3, Bool.false_and]
  · rw [decide_eq_false hm, Bool.false_and, Bool.false_and, Bool.false_and]

lemma onesOf_sdiff {W c0 c1 c2 c3 : ℕ} (hW : 1 ≤ W)
    (hinj : Set.InjOn (linHash c0 c1 c2 c3) (verts 5 6 : Set (Fin 5 → ℕ)))
    {S T : Finset (Fin 5 → ℕ)} (hS : S ⊆ verts 5 6) (hT : T ⊆ verts 5 6) :
    Nat.sub (onesOf W c0 c1 c2 c3 S)
      (Nat.land (onesOf W c0 c1 c2 c3 S) (onesOf W c0 c1 c2 c3 T)) =
    onesOf W c0 c1 c2 c3 (S \ T) := by
  rw [onesOf_inter hW hinj hS hT, nat_sub_eq]
  have hadd : onesOf W c0 c1 c2 c3 (S \ T) + onesOf W c0 c1 c2 c3 (S ∩ T) =
      onesOf W c0 c1 c2 c3 S := by
    unfold onesOf
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  omega

lemma nonempty_of_onesOf_ne_zero {W c0 c1 c2 c3 : ℕ} {S : Finset (Fin 5 → ℕ)}
    (hne : onesOf W c0 c1 c2 c3 S ≠ 0) : S.Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  subst hempty; exact hne rfl

def closedNb (v : Fin 5 → ℕ) : Finset (Fin 5 → ℕ) :=
  (verts 5 6).filter (fun u => u = v ∨ adj 5 6 u v)

/-- Base case: if `k = 0` and `U` is nonempty, no solution exists. -/
lemma noSol_zero {U A : Finset (Fin 5 → ℕ)} (hU : U.Nonempty) : NoSol U A 0 := by
  intro S _ _ hdom
  rcases hU with ⟨u, hu⟩
  obtain ⟨v, hvS, _⟩ := hdom u hu
  exact Finset.card_pos.mpr ⟨v, hvS⟩

/-- Branching with sequential exclusion of already-explored candidates. -/
lemma noSol_branch_list {U A : Finset (Fin 5 → ℕ)} (hU : U ⊆ verts 5 6) {k : ℕ} {u : Fin 5 → ℕ}
    (hu : u ∈ U) :
    ∀ (cands : List (Fin 5 → ℕ)),
      (∀ v ∈ A, (u = v ∨ adj 5 6 u v) → v ∈ cands) →
      (∀ (i : ℕ) (hi : i < cands.length),
        let v := cands[i]
        let A_rem := A \ (cands.take i).toFinset
        NoSol (U \ closedNb v) (A_rem \ closedNb v) k) →
      NoSol U A (k + 1) := by
  intro cands hcov hrec S hSA hSind hSdom
  obtain ⟨v, hvS, huv⟩ := hSdom u hu
  have hvA : v ∈ A := hSA hvS
  have hex : ∃ i, ∃ hi : i < cands.length, cands[i] ∈ S := by
    obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp (hcov v hvA huv)
    exact ⟨i, hi, hci ▸ hvS⟩
  let i0 := Nat.find hex
  have hi0_spec := Nat.find_spec hex
  rcases hi0_spec with ⟨hi0_lt, hv0S⟩
  set v0 := cands[i0]
  have hv0_min : ∀ j < i0, ∀ hj : j < cands.length, cands[j] ∉ S := by
    intro j hj hjlt hmem
    exact Nat.find_min hex hj ⟨hjlt, hmem⟩
  let S' := S.erase v0
  have hS'_sub : S' ⊆ (A \ (cands.take i0).toFinset) \ closedNb v0 := by
    intro w hw
    have hw_ne : w ≠ v0 := (Finset.mem_erase.mp hw).1
    have hwS : w ∈ S := (Finset.mem_erase.mp hw).2
    have hwA : w ∈ A := hSA hwS
    rw [Finset.mem_sdiff, Finset.mem_sdiff]
    refine ⟨⟨hwA, ?_⟩, ?_⟩
    · rw [List.mem_toFinset]
      intro hw_take
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hw_take
      have hj_i0 : j < i0 := by simp [List.length_take] at hj_lt; omega
      have hj_len : j < cands.length := lt_trans hj_i0 hi0_lt
      have hget : (cands.take i0)[j] = cands[j] := List.getElem_take
      rw [hget] at hj_eq
      exact hv0_min j hj_i0 hj_len (hj_eq ▸ hwS)
    · simp only [closedNb, Finset.mem_filter, not_and, not_or]
      intro _
      exact ⟨hw_ne, hSind w hwS v0 hv0S⟩
  have hS'_ind : IsIndep 5 6 S' := fun x hx y hy =>
    hSind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
  have hS'_dom : ∀ x ∈ U \ closedNb v0, ∃ w ∈ S', x = w ∨ adj 5 6 x w := by
    intro x hx
    have hxU := (Finset.mem_sdiff.mp hx).1
    have hxNot := (Finset.mem_sdiff.mp hx).2
    obtain ⟨w, hwS, hxw⟩ := hSdom x hxU
    have hw_ne : w ≠ v0 := by
      rintro rfl
      exact hxNot (Finset.mem_filter.mpr ⟨hU hxU, hxw⟩)
    exact ⟨w, Finset.mem_erase.mpr ⟨hw_ne, hwS⟩, hxw⟩
  have hcard_S' : k < S'.card := hrec i0 hi0_lt S' hS'_sub hS'_ind hS'_dom
  have hcard_eq : S'.card + 1 = S.card := Finset.card_erase_add_one hv0S
  omega

/-! ## Section 4: `S_5` Automorphism Invariance & Fast 47-Corner-Orbit Reduction -/

/-- Corner `i` is `6 e_i`. -/
def corner (i : Fin 5) : Fin 5 → ℕ :=
  fun r => if r = i then 6 else 0

/-- Vertex `5 e_i + e_j` in the closed neighborhood of corner `i`. -/
def cornerNb (i j : Fin 5) : Fin 5 → ℕ :=
  fun r => (if r = i then 5 else 0) + (if r = j then 1 else 0)

lemma corner_mem_verts (i : Fin 5) : corner i ∈ verts 5 6 := by
  simp only [verts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, corner, sum_fin5]
  refine ⟨fun r => ?_, ?_⟩
  · split_ifs <;> omega
  · fin_cases i <;> decide

lemma cornerNb_mem_verts (i j : Fin 5) : cornerNb i j ∈ verts 5 6 := by
  simp only [verts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, cornerNb, sum_fin5]
  refine ⟨fun r => ?_, ?_⟩
  · split_ifs <;> omega
  · fin_cases i <;> fin_cases j <;> decide

lemma cornerNb_eq_or_adj (i : Fin 5) {v : Fin 5 → ℕ} (hv : v ∈ verts 5 6)
    (hcov : corner i = v ∨ adj 5 6 v (corner i)) :
    ∃ j : Fin 5, v = cornerNb i j := by
  rcases hcov with rfl | hadj
  · refine ⟨i, ?_⟩
    ext r; simp only [corner, cornerNb]; split_ifs <;> omega
  · obtain ⟨a, b, hab, hswap⟩ := adj_exists_swap hv (corner_mem_verts i) hadj
    have hv_sum := (eq_toVec_of_mem_verts hv).2
    have hvi_le : v i ≤ 6 := by
      fin_cases i <;> dsimp <;> omega
    have hai : a = i := by
      by_contra hne
      have hi := hswap i
      simp only [corner, if_neg (Ne.symm hne)] at hi
      have hbi : b ≠ i := by intro h; subst h; simp at hi; omega
      have hvi6 : v i = 6 := by simp [Ne.symm hbi] at hi; omega
      have hvb : v b = 0 := by
        fin_cases i <;> fin_cases b <;> dsimp at hbi hvi6 ⊢ <;> omega
      have hb := hswap b
      simp only [corner, if_neg hbi, if_neg hab.symm, hvb] at hb
      simp at hb
    subst hai
    refine ⟨b, ?_⟩
    ext r
    have hr := hswap r
    simp only [corner, cornerNb] at hr ⊢
    by_cases hri : r = a
    · subst hri; simp [hab] at hr ⊢; omega
    · by_cases hrb : r = b
      · subst hrb; simp [hri] at hr ⊢; omega
      · simp [hri, hrb] at hr ⊢; omega

lemma cornerNb_inj_corner {i1 i2 j1 j2 : Fin 5} (heq : cornerNb i1 j1 = cornerNb i2 j2) :
    i1 = i2 := by
  by_contra hne
  have h1 := congrFun heq i1
  simp only [cornerNb, if_neg hne] at h1
  split_ifs at h1 <;> omega

/-- Coordinate permutation action of `S_5` on exponent vectors `Fin 5 → ℕ`. -/
def permVec (σ : Equiv.Perm (Fin 5)) (e : Fin 5 → ℕ) : Fin 5 → ℕ :=
  fun r => e (σ.symm r)

lemma permVec_mem_verts (σ : Equiv.Perm (Fin 5)) {e : Fin 5 → ℕ} (he : e ∈ verts 5 6) :
    permVec σ e ∈ verts 5 6 := by
  simp only [verts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, permVec] at he ⊢
  refine ⟨fun r => he.1 (σ.symm r), ?_⟩
  rw [Equiv.sum_comp σ.symm e]
  exact he.2

lemma permVec_adj (σ : Equiv.Perm (Fin 5)) {u v : Fin 5 → ℕ} :
    adj 5 6 (permVec σ u) (permVec σ v) ↔ adj 5 6 u v := by
  simp only [adj, permVec]
  rw [Equiv.sum_comp σ.symm (fun r => max (u r) (v r))]

lemma permVec_inj (σ : Equiv.Perm (Fin 5)) : Function.Injective (permVec σ) := by
  intro u v h
  ext r
  have := congrFun h (σ r)
  simpa [permVec] using this

lemma permVec_cornerNb (σ : Equiv.Perm (Fin 5)) (i j : Fin 5) :
    permVec σ (cornerNb i j) = cornerNb (σ i) (σ j) := by
  ext r
  simp only [permVec, cornerNb]
  have h1 : (σ.symm r = i) ↔ (r = σ i) := Equiv.symm_apply_eq σ
  have h2 : (σ.symm r = j) ↔ (r = σ j) := Equiv.symm_apply_eq σ
  simp only [h1, h2]

lemma permVec_isDominating (σ : Equiv.Perm (Fin 5)) {D : Finset (Fin 5 → ℕ)}
    (hD : IsDominating 5 6 D) :
    IsDominating 5 6 (D.image (permVec σ)) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, huD, rfl⟩
    exact permVec_mem_verts σ (hD.1 huD)
  · intro v hv
    have hv' : permVec σ.symm v ∈ verts 5 6 := permVec_mem_verts σ.symm hv
    have hback : permVec σ (permVec σ.symm v) = v := by ext r; simp [permVec]
    rcases hD.2 _ hv' with hin | ⟨u, huD, hadj⟩
    · left; rw [← hback]; exact Finset.mem_image.mpr ⟨_, hin, rfl⟩
    · right
      refine ⟨permVec σ u, Finset.mem_image.mpr ⟨u, huD, rfl⟩, ?_⟩
      rw [← hback, permVec_adj]
      exact hadj

lemma permVec_isIndep (σ : Equiv.Perm (Fin 5)) {D : Finset (Fin 5 → ℕ)}
    (hD : IsIndep 5 6 D) :
    IsIndep 5 6 (D.image (permVec σ)) := by
  intro x hx y hy hadj
  rcases Finset.mem_image.mp hx with ⟨u, huD, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨v, hvD, rfl⟩
  exact hD u huD v hvD ((permVec_adj σ).mp hadj)

/-- The 47 canonical `S_5`-conjugacy class representatives of `Fin 5 → Fin 5` (matching B2's `run_47_orbits.cpp`). -/
def orbitReps47 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0,0,0,0,0), (0,0,0,0,1), (0,0,0,0,4), (0,0,0,1,1), (0,0,0,1,2),
   (0,0,0,1,3), (0,0,0,1,4), (0,0,0,3,3), (0,0,0,3,4), (0,0,0,4,3),
   (0,0,1,1,1), (0,0,1,1,2), (0,0,1,1,4), (0,0,1,2,2), (0,0,1,2,3),
   (0,0,1,2,4), (0,0,1,3,3), (0,0,1,3,4), (0,0,1,4,3), (0,0,2,2,4),
   (0,0,2,3,4), (0,0,2,4,3), (0,0,3,2,2), (0,0,3,4,2), (0,1,2,3,4),
   (0,1,2,4,3), (0,1,3,2,2), (0,1,3,4,2), (0,2,1,1,1), (0,2,1,1,2),
   (0,2,1,1,3), (0,2,1,4,3), (0,2,3,1,1), (0,2,3,4,1), (1,0,0,0,0),
   (1,0,0,0,1), (1,0,0,0,2), (1,0,0,1,2), (1,0,0,2,2), (1,0,0,2,3),
   (1,0,0,4,3), (1,0,3,4,2), (1,2,0,0,0), (1,2,0,0,1), (1,2,0,0,3),
   (1,2,3,0,0), (1,2,3,4,0)]

def at5 (t : ℕ × ℕ × ℕ × ℕ × ℕ) (i : ℕ) : ℕ :=
  match i with
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2.1
  | 3 => t.2.2.2.1
  | _ => t.2.2.2.2

def toFun5 (t : ℕ × ℕ × ℕ × ℕ × ℕ) (i : Fin 5) : Fin 5 :=
  ⟨at5 t i.val % 5, Nat.mod_lt _ (by decide)⟩

def pow5 (i : ℕ) : ℕ :=
  match i with
  | 0 => 1
  | 1 => 5
  | 2 => 25
  | 3 => 125
  | _ => 625

lemma pow5_eq (i : Fin 5) : pow5 i.val = 5 ^ i.val := by
  fin_cases i <;> rfl

/-- All 120 permutations of `{0,1,2,3,4}` generated via pure `Nat` tuples (fast kernel reduction). -/
def perms5 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  let r5 := [0, 1, 2, 3, 4]
  r5.flatMap fun a =>
  (r5.filter (fun x => !Nat.beq x a)).flatMap fun b =>
  (r5.filter (fun x => !Nat.beq x a && !Nat.beq x b)).flatMap fun c =>
  (r5.filter (fun x => !Nat.beq x a && !Nat.beq x b && !Nat.beq x c)).flatMap fun d =>
  (r5.filter (fun x => !Nat.beq x a && !Nat.beq x b && !Nat.beq x c && !Nat.beq x d)).map fun e =>
    (a, b, c, d, e)

/-- Base-5 code of the conjugate `τ ∘ r ∘ τ⁻¹` without needing to invert `τ`! -/
def conjCode (p r : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let (t0, t1, t2, t3, t4) := p
  let (r0, r1, r2, r3, r4) := r
  Nat.add (Nat.mul (at5 p r0) (pow5 t0))
    (Nat.add (Nat.mul (at5 p r1) (pow5 t1))
      (Nat.add (Nat.mul (at5 p r2) (pow5 t2))
        (Nat.add (Nat.mul (at5 p r3) (pow5 t3))
          (Nat.mul (at5 p r4) (pow5 t4)))))

/-- Single 3125-bit mask of all conjugates `{τ ∘ r ∘ τ⁻¹ | r ∈ orbitReps47, τ ∈ S_5}` (only 5,640 `Nat.lor` ops!). -/
def orbitMask : ℕ :=
  orbitReps47.foldl (fun acc r =>
    perms5.foldl (fun acc2 p => Nat.lor acc2 (Nat.shiftLeft 1 (conjCode p r))) acc) 0

theorem orbitMask_eq : orbitMask = Nat.sub (Nat.shiftLeft 1 3125) 1 := by decide +kernel

def isValidPerm5 (p : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (a, b, c, d, e) := p
  Nat.ble a 4 && Nat.ble b 4 && Nat.ble c 4 && Nat.ble d 4 && Nat.ble e 4 &&
  !Nat.beq a b && !Nat.beq a c && !Nat.beq a d && !Nat.beq a e &&
  !Nat.beq b c && !Nat.beq b d && !Nat.beq b e &&
  !Nat.beq c d && !Nat.beq c e && !Nat.beq d e

def isValidRep5 (r : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (a, b, c, d, e) := r
  Nat.ble a 4 && Nat.ble b 4 && Nat.ble c 4 && Nat.ble d 4 && Nat.ble e 4

theorem perms5_valid : perms5.all isValidPerm5 = true := by decide +kernel
theorem orbitReps47_valid : orbitReps47.all isValidRep5 = true := by decide +kernel

lemma foldl_lor_testBit {α : Type*} (g : α → ℕ) (l : List α) (k : ℕ) :
    ∀ init : ℕ,
      (l.foldl (fun acc x => Nat.lor acc (Nat.shiftLeft 1 (g x))) init).testBit k = true →
      init.testBit k = true ∨ ∃ x ∈ l, g x = k := by
  induction l with
  | nil => intro init h; exact Or.inl h
  | cons a t ih =>
    intro init h
    simp only [List.foldl_cons] at h
    rcases ih _ h with hinit | ⟨x, hxt, hgx⟩
    · rw [nat_lor_eq, Nat.testBit_or, Bool.or_eq_true] at hinit
      rcases hinit with h0 | h1
      · exact Or.inl h0
      · rw [nat_shiftLeft_eq, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
            decide_eq_true_eq] at h1
        exact Or.inr ⟨a, List.mem_cons_self, h1⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem _ hxt, hgx⟩

lemma base5_inj {f g : Fin 5 → Fin 5}
    (h : ∑ i : Fin 5, (f i).val * 5 ^ i.val = ∑ i : Fin 5, (g i).val * 5 ^ i.val) :
    f = g := by
  rw [sum_fin5, sum_fin5] at h
  have hf0 := (f 0).isLt; have hf1 := (f 1).isLt; have hf2 := (f 2).isLt
  have hf3 := (f 3).isLt; have hf4 := (f 4).isLt
  have hg0 := (g 0).isLt; have hg1 := (g 1).isLt; have hg2 := (g 2).isLt
  have hg3 := (g 3).isLt; have hg4 := (g 4).isLt
  ext i
  fin_cases i <;> dsimp at * <;> omega

lemma perm_of_valid {p : ℕ × ℕ × ℕ × ℕ × ℕ} (hp : isValidPerm5 p = true) :
    ∃ τ : Equiv.Perm (Fin 5), ∀ i : Fin 5, (τ i).val = at5 p i.val := by
  rcases p with ⟨a, b, c, d, e⟩
  simp only [isValidPerm5, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hab⟩, hac⟩, had⟩, hae⟩, hbc⟩, hbd⟩, hbe⟩, hcd⟩, hce⟩, hde⟩ := hp
  have hne : ∀ x y, Nat.beq x y = false → x ≠ y := fun x y h heq => by
    subst heq; simp at h
  have hab' := hne _ _ hab; have hac' := hne _ _ hac; have had' := hne _ _ had
  have hae' := hne _ _ hae; have hbc' := hne _ _ hbc; have hbd' := hne _ _ hbd
  have hbe' := hne _ _ hbe; have hcd' := hne _ _ hcd; have hce' := hne _ _ hce
  have hde' := hne _ _ hde
  let fn : Fin 5 → Fin 5 := toFun5 (a, b, c, d, e)
  have hfn_val : ∀ i : Fin 5, (fn i).val = at5 (a, b, c, d, e) i.val := by
    intro i
    fin_cases i <;> (simp only [fn, toFun5, at5]; exact Nat.mod_eq_of_lt (by omega))
  have hinj : Function.Injective fn := by
    intro i j hij
    have hval := congrArg Fin.val hij
    rw [hfn_val i, hfn_val j] at hval
    fin_cases i <;> fin_cases j <;> simp_all [at5]
  exact ⟨Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hinj), hfn_val⟩

theorem exists_orbitRep47 (f : Fin 5 → Fin 5) :
    ∃ r ∈ orbitReps47, ∃ σ : Equiv.Perm (Fin 5), ∀ i : Fin 5, σ (f i) = toFun5 r (σ i) := by
  let codeF : ℕ := ∑ i : Fin 5, (f i).val * 5 ^ i.val
  have hcode_lt : codeF < 3125 := by
    dsimp [codeF]; rw [sum_fin5]
    have h0 : (5 : ℕ) ^ (0 : Fin 5).val = 1 := rfl
    have h1 : (5 : ℕ) ^ (1 : Fin 5).val = 5 := rfl
    have h2 : (5 : ℕ) ^ (2 : Fin 5).val = 25 := rfl
    have h3 : (5 : ℕ) ^ (3 : Fin 5).val = 125 := rfl
    have h4 : (5 : ℕ) ^ (4 : Fin 5).val = 625 := rfl
    rw [h0, h1, h2, h3, h4]
    have := (f 0).isLt; have := (f 1).isLt; have := (f 2).isLt
    have := (f 3).isLt; have := (f 4).isLt
    omega
  have htb : orbitMask.testBit codeF = true := by
    rw [orbitMask_eq, testBit_shiftLeft_one_sub_one, decide_eq_true hcode_lt]
  have hfold_outer : ∀ (rs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (init : ℕ),
      (rs.foldl (fun acc r =>
        perms5.foldl (fun acc2 p => Nat.lor acc2 (Nat.shiftLeft 1 (conjCode p r))) acc) init).testBit codeF = true →
      init.testBit codeF = true ∨ ∃ r ∈ rs, ∃ p ∈ perms5, conjCode p r = codeF := by
    intro rs
    induction rs with
    | nil => intro init h; exact Or.inl h
    | cons r t ih =>
      intro init h
      simp only [List.foldl_cons] at h
      rcases ih _ h with hinner | ⟨r', hr', p, hp, hcode⟩
      · rcases foldl_lor_testBit (fun p => conjCode p r) perms5 codeF init hinner with h0 | ⟨p, hp, hcode⟩
        · exact Or.inl h0
        · exact Or.inr ⟨r, List.mem_cons_self, p, hp, hcode⟩
      · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', p, hp, hcode⟩
  rcases hfold_outer orbitReps47 0 htb with h0 | ⟨r, hr, p, hp, hcode⟩
  · simp at h0
  · have hpv : isValidPerm5 p = true := (List.all_eq_true.mp perms5_valid) p hp
    have hrv : isValidRep5 r = true := (List.all_eq_true.mp orbitReps47_valid) r hr
    obtain ⟨τ, hτ⟩ := perm_of_valid hpv
    have hr_lt : ∀ i : Fin 5, at5 r i.val < 5 := by
      rcases r with ⟨r0, r1, r2, r3, r4⟩
      simp only [isValidRep5, Bool.and_eq_true, Nat.ble_eq] at hrv
      intro i; fin_cases i <;> simp [at5] <;> omega
    have htoFun_val : ∀ i : Fin 5, (toFun5 r i).val = at5 r i.val := fun i =>
      Nat.mod_eq_of_lt (hr_lt i)
    let g : Fin 5 → Fin 5 := fun x => τ (toFun5 r (τ.symm x))
    have hcode_g : ∑ i : Fin 5, (g i).val * 5 ^ i.val = conjCode p r := by
      rw [← Equiv.sum_comp τ (fun i : Fin 5 => (g i).val * 5 ^ i.val)]
      have hterm : ∀ j : Fin 5, (g (τ j)).val * 5 ^ (τ j).val =
          at5 p (at5 r j.val) * pow5 (at5 p j.val) := by
        intro j
        have hgj : g (τ j) = τ (toFun5 r j) := by simp [g]
        rw [hgj, hτ (toFun5 r j), htoFun_val j, ← pow5_eq (τ j), hτ j]
      simp only [hterm, sum_fin5]
      rcases p with ⟨t0, t1, t2, t3, t4⟩
      rcases r with ⟨r0, r1, r2, r3, r4⟩
      simp [conjCode, at5]
      omega
    have hfg : g = f := base5_inj (hcode_g.trans hcode)
    refine ⟨r, hr, τ.symm, fun i => ?_⟩
    have hi := congrFun hfg i
    dsimp [g] at hi
    rw [← hi, Equiv.symm_apply_apply]

/-- The 5 forced corner centers for orbit representative `r`. -/
def cornerSet (r : Fin 5 → Fin 5) : Finset (Fin 5 → ℕ) :=
  Finset.univ.image (fun i : Fin 5 => cornerNb i (r i))

lemma cornerSet_card (r : Fin 5 → Fin 5) : (cornerSet r).card = 5 := by
  rw [cornerSet, Finset.card_image_of_injective _ (fun _ _ h => cornerNb_inj_corner h)]
  decide

/-- Remaining uncovered / allowed vertex set after fixing `cornerSet r`. -/
def orbitRem (r : Fin 5 → Fin 5) : Finset (Fin 5 → ℕ) :=
  (verts 5 6).filter (fun v => ∀ i : Fin 5, v ≠ cornerNb i (r i) ∧ ¬ adj 5 6 v (cornerNb i (r i)))

/-- Any finite loopless graph has a maximal independent set, which is an independent dominating set. -/
lemma exists_indep_dom_aux (V : Finset (Fin 5 → ℕ)) (hloop : ∀ v ∈ V, ¬ adj 5 6 v v) :
    ∀ k (D : Finset (Fin 5 → ℕ)),
      D ⊆ V → IsIndep 5 6 D → (V \ D).card ≤ k →
      ∃ D' : Finset (Fin 5 → ℕ), D' ⊆ V ∧ (∀ v ∈ V, v ∈ D' ∨ ∃ u ∈ D', adj 5 6 u v) ∧ IsIndep 5 6 D' := by
  intro k
  induction k with
  | zero =>
    intro D hDsub hDind hcard
    have hrem : V \ D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨D, hDsub, fun v hv => Or.inl ?_, hDind⟩
    by_contra hvnot
    have : v ∈ V \ D := Finset.mem_sdiff.mpr ⟨hv, hvnot⟩
    rw [hrem] at this; exact Finset.notMem_empty v this
  | succ k ih =>
    intro D hDsub hDind hcard
    by_cases hdom : ∀ v ∈ V, v ∈ D ∨ ∃ u ∈ D, adj 5 6 u v
    · exact ⟨D, hDsub, hdom, hDind⟩
    · push Not at hdom
      rcases hdom with ⟨v, hvV, hvNotD, hvNoAdj⟩
      have hIns_ind : IsIndep 5 6 (insert v D) := by
        intro x hx y hy hadj
        rcases Finset.mem_insert.mp hx with rfl | hxD <;> rcases Finset.mem_insert.mp hy with rfl | hyD
        · exact hloop _ hvV hadj
        · exact hvNoAdj y hyD (adj_symm hadj)
        · exact hvNoAdj x hxD hadj
        · exact hDind x hxD y hyD hadj
      have hvRem : v ∈ V \ D := Finset.mem_sdiff.mpr ⟨hvV, hvNotD⟩
      have hsdiff_eq : V \ insert v D = (V \ D).erase v := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
      have hcard' : (V \ insert v D).card ≤ k := by
        rw [hsdiff_eq, Finset.card_erase_of_mem hvRem]
        have hpos : 0 < (V \ D).card := Finset.card_pos.mpr ⟨v, hvRem⟩
        omega
      exact ih (insert v D) (Finset.insert_subset hvV hDsub) hIns_ind hcard'

lemma exists_indep_dom :
    ∃ D : Finset (Fin 5 → ℕ), IsDominating 5 6 D ∧ IsIndep 5 6 D := by
  have hloop : ∀ v ∈ verts 5 6, ¬ adj 5 6 v v := by
    intro v hv hadj
    unfold adj at hadj
    have hv_s := (eq_toVec_of_mem_verts hv).2
    simp only [max_self, sum_fin5] at hadj; omega
  obtain ⟨D, hDsub, hDcov, hDind⟩ :=
    exists_indep_dom_aux (verts 5 6) hloop (verts 5 6 \ ∅).card ∅
      (Finset.empty_subset _) (fun _ h => by simp at h) le_rfl
  exact ⟨D, ⟨hDsub, hDcov⟩, hDind⟩

/-- Master orbit-reduction theorem: if none of the 47 corner-orbit subproblems has an
    independent dominating extension of size `≤ 17`, then `23 ≤ indDom 5 6`. -/
theorem indDom_5_6_ge_23_of_orbits47
    (h47 : ∀ r ∈ orbitReps47, NoSol (orbitRem (toFun5 r)) (orbitRem (toFun5 r)) 17) :
    23 ≤ indDom 5 6 := by
  have hno22 : ∀ D : Finset (Fin 5 → ℕ), IsDominating 5 6 D → IsIndep 5 6 D → 23 ≤ D.card := by
    intro D hdom hind
    have hex_f : ∀ i : Fin 5, ∃ j : Fin 5, cornerNb i j ∈ D := by
      intro i
      rcases hdom.2 (corner i) (corner_mem_verts i) with hin | ⟨u, huD, hadj⟩
      · exact ⟨i, by convert hin using 1; ext r; simp [corner, cornerNb]; split_ifs <;> omega⟩
      · obtain ⟨j, rfl⟩ := cornerNb_eq_or_adj i (hdom.1 huD) (Or.inr hadj)
        exact ⟨j, huD⟩
    choose f hf using hex_f
    obtain ⟨r, hr, σ, hσ⟩ := exists_orbitRep47 f
    let D' := D.image (permVec σ)
    have hD'_dom : IsDominating 5 6 D' := permVec_isDominating σ hdom
    have hD'_ind : IsIndep 5 6 D' := permVec_isIndep σ hind
    have hD'_card : D'.card = D.card := Finset.card_image_of_injective D (permVec_inj σ)
    have hC_sub : cornerSet (toFun5 r) ⊆ D' := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      refine Finset.mem_image.mpr ⟨cornerNb (σ.symm j) (f (σ.symm j)), hf (σ.symm j), ?_⟩
      rw [permVec_cornerNb, Equiv.apply_symm_apply, hσ (σ.symm j), Equiv.apply_symm_apply]
    let S := D' \ cornerSet (toFun5 r)
    have hS_sub : S ⊆ orbitRem (toFun5 r) := by
      intro v hv
      have hvD' := (Finset.mem_sdiff.mp hv).1
      have hvNotC := (Finset.mem_sdiff.mp hv).2
      rw [orbitRem, Finset.mem_filter]
      refine ⟨hD'_dom.1 hvD', fun i => ⟨?_, ?_⟩⟩
      · intro heq
        exact hvNotC (heq ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      · exact hD'_ind v hvD' (cornerNb i (toFun5 r i))
          (hC_sub (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    have hS_ind : IsIndep 5 6 S := fun x hx y hy =>
      hD'_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
    have hS_dom : ∀ u ∈ orbitRem (toFun5 r), ∃ v ∈ S, u = v ∨ adj 5 6 u v := by
      intro u hu
      have huV := (Finset.mem_filter.mp hu).1
      have huNot := (Finset.mem_filter.mp hu).2
      rcases hD'_dom.2 u huV with hin | ⟨v, hvD', hadj⟩
      · refine ⟨u, Finset.mem_sdiff.mpr ⟨hin, ?_⟩, Or.inl rfl⟩
        intro huC
        rcases Finset.mem_image.mp huC with ⟨i, _, hi_eq⟩
        exact (huNot i).1 hi_eq.symm
      · refine ⟨v, Finset.mem_sdiff.mpr ⟨hvD', ?_⟩, Or.inr (adj_symm hadj)⟩
        intro hvC
        rcases Finset.mem_image.mp hvC with ⟨i, _, hi_eq⟩
        exact (huNot i).2 (hi_eq ▸ adj_symm hadj)
    have hS_gt : 17 < S.card := h47 r hr S hS_sub hS_ind hS_dom
    have hcard_split : S.card + (cornerSet (toFun5 r)).card = D'.card :=
      Finset.card_sdiff_add_card_eq_card hC_sub
    have hC_card : (cornerSet (toFun5 r)).card = 5 := cornerSet_card (toFun5 r)
    omega
  obtain ⟨D0, hD0_dom, hD0_ind⟩ := exists_indep_dom
  have hne : {k | ∃ D : Finset (Fin 5 → ℕ), IsDominating 5 6 D ∧ IsIndep 5 6 D ∧ D.card = k}.Nonempty :=
    ⟨D0.card, D0, hD0_dom, hD0_ind, rfl⟩
  exact le_csInf hne (fun k ⟨D, hdom, hind, hcard⟩ => hcard ▸ hno22 D hdom hind)

/-- Final disproof bridge: once all 47 orbit subproblems are refuted, Conjecture 4.6 is disproved! -/
theorem disproof_of_orbits47
    (h47 : ∀ r ∈ orbitReps47, NoSol (orbitRem (toFun5 r)) (orbitRem (toFun5 r)) 17) :
    ¬ (∀ n d : ℕ, 1 ≤ n → indDom n d = gamma n d) := by
  intro hconj
  have heq := hconj 5 6 (by decide)
  have hle := gamma_5_6_le_22
  have hge := indDom_5_6_ge_23_of_orbits47 h47
  omega





def MATVEC_KER : Nat := 0x1000000000000000000000000000000000000000000001000000000000000000010000000000000000000000000000000000000000000010000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000100000000000000000000000000000100000000000000000001000000000000000000000000000000000000000000001000000000000000000000000000000000000000000001000000000000000000010000000000000000000000000000010000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000100000000000000000000000000000000000000000000100000000000000000001000000000000000000000000000000000000000000001

def PACKED_V : Nat := 0x3000d008a081480280140098083080600840488411020212044008006c02982132026022c125904b0816482d00580c30506420c22192434086180ca01a2036006008802d021a2034024812910520824484900900ca05144228225124a40941828a05220a6014040816110c209044a0904106422884890982108022c04900990140020052018411090210132096482c841924328064068829121221144928a0510c225045108b01102120b2486484892512822432494494492c12440496094812c82600481410602440426092c141821a04a40a28161022104b20a4416483010450098014c02d006100d001006001a011410280140098083004202440808006c02982130116092c20580c30506110c301802200b40868049025208240328145044a0c14040816104820c84200801480610442026412c841901a20a44228861102120b2424486491012050418084c10d022104500803000d008a005002600840036014c04580c30044016804900ca020400a4030809901a204240a0803000d0028006c0110029006000






/-! ## Section 5: 991-Lane SWAR Constants, Degree-7 Hash Injectivity & Exact Bit Algebra -/

def LANE_MOD : ℕ := 1048575
def HALF_LANE : ℕ := 524288
def VAL_MASK_1 : ℕ := 524287
def R14_MASK_1 : ℕ := 16383
def ALL_BITS : ℕ := Nat.sub (Nat.shiftLeft 1 19820) 1
def ONES_LANE : ℕ := Nat.div ALL_BITS LANE_MOD
def HI_BITS : ℕ := Nat.shiftLeft ONES_LANE 19
def MASK_SH5 : ℕ := Nat.mul ONES_LANE 16383
def MASK_SH3 : ℕ := Nat.mul ONES_LANE 65535
def MASK_SH2 : ℕ := Nat.mul ONES_LANE 131071

lemma MATVEC_KER_eq : MATVEC_KER = matvecKer 20 9 28 152 165 := by decide +kernel

def matvecMul991 (w : ℕ) : ℕ :=
  Nat.shiftRight (Nat.mul MATVEC_KER w) 3300

lemma matvecMul991_eq (w : ℕ) : matvecMul991 w = matvecMul 20 9 28 152 165 w := by
  unfold matvecMul991 matvecMul
  rw [MATVEC_KER_eq, nat_mul_eq, nat_mul_eq, Nat.mul_comm]
  rfl

def h991 (e : Fin 5 → ℕ) : ℕ := linHash 9 28 152 165 e

def ones991 (S : Finset (Fin 5 → ℕ)) : ℕ := onesOf 20 9 28 152 165 S

/-! ### Fast Bitmask Injectivity Checker (Degree 6 & Degree 7) -/

def checkHashUniqueGo (f : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | seen, t :: ts =>
    let b := Nat.shiftLeft 1 (f t)
    match Nat.beq (Nat.land seen b) 0 with
    | true => checkHashUniqueGo f (Nat.lor seen b) ts
    | false => false

lemma checkHashUniqueGo_spec (f : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) :
    ∀ (l : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (seen : ℕ),
      checkHashUniqueGo f seen l = true →
      (∀ x ∈ l, seen.testBit (f x) = false) ∧ l.Pairwise (fun x y => f x ≠ f y)
  | [], _, _ => ⟨fun _ h => by simp at h, List.Pairwise.nil⟩
  | t :: ts, seen, h => by
    unfold checkHashUniqueGo at h
    dsimp only at h
    cases h0 : Nat.beq (Nat.land seen (Nat.shiftLeft 1 (f t))) 0
    · rw [h0] at h; exact Bool.noConfusion h
    · rw [h0] at h; dsimp only at h
      have hland0 : Nat.land seen (Nat.shiftLeft 1 (f t)) = 0 := (nat_beq_eq_true _ _).mp h0
      have ht_false : seen.testBit (f t) = false := by
        have hbit := congrArg (fun z => z.testBit (f t)) hland0
        rw [nat_land_eq, Nat.testBit_and, nat_shiftLeft_eq, Nat.shiftLeft_eq, one_mul,
            Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, Nat.zero_testBit] at hbit
        exact hbit
      obtain ⟨hrest_false, hrest_pw⟩ := checkHashUniqueGo_spec f ts (Nat.lor seen (Nat.shiftLeft 1 (f t))) h
      refine ⟨?_, List.Pairwise.cons ?_ hrest_pw⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxts
        · exact ht_false
        · have hx0 := hrest_false x hxts
          rw [nat_lor_eq, Nat.testBit_or, Bool.or_eq_false_iff] at hx0
          exact hx0.1
      · intro y hy heq
        have hy0 := hrest_false y hy
        rw [← heq, nat_lor_eq, Nat.testBit_or, nat_shiftLeft_eq, Nat.shiftLeft_eq, one_mul,
            Nat.testBit_two_pow, decide_eq_true rfl, Bool.or_true] at hy0
        exact Bool.noConfusion hy0

lemma inj_of_pairwise_ne {α : Type*} {f : α → ℕ} {l : List α}
    (hpw : l.Pairwise (fun x y => f x ≠ f y)) :
    ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y := by
  induction l with
  | nil => intro x hx; exact nomatch hx
  | cons a t ih =>
    rw [List.pairwise_cons] at hpw
    intro x hx y hy hxy
    rcases List.mem_cons.mp hx with rfl | hxt <;> rcases List.mem_cons.mp hy with rfl | hyt
    · rfl
    · exact absurd hxy (hpw.1 y hyt)
    · exact absurd hxy.symm (hpw.1 x hxt)
    · exact ih hpw.2 x hxt y hyt hxy

def allVerts57 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.range 8).flatMap fun a =>
  (List.range (8 - a)).flatMap fun b =>
  (List.range (8 - a - b)).flatMap fun c =>
  (List.range (8 - a - b - c)).map fun d =>
    (a, b, c, d, 7 - a - b - c - d)

lemma mem_allVerts57 {a b c d e : ℕ} (hs : a + b + c + d + e = 7) :
    (a, b, c, d, e) ∈ allVerts57 := by
  simp only [allVerts57, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨a, by omega, b, by omega, c, by omega, d, by omega, ?_⟩
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
  dsimp; omega

theorem linHash_991_check : checkHashUniqueGo (linHash5 9 28 152 165) 0 allVerts56 = true := by
  decide +kernel

theorem linHash7_991_check : checkHashUniqueGo (linHash5 9 28 152 165) 0 allVerts57 = true := by
  decide +kernel

theorem linHash_991_injOn : Set.InjOn h991 (verts 5 6 : Set (Fin 5 → ℕ)) := by
  have hpw := (checkHashUniqueGo_spec (linHash5 9 28 152 165) allVerts56 0 linHash_991_check).2
  intro u hu v hv heq
  have hu' := eq_toVec_of_mem_verts hu
  have hv' := eq_toVec_of_mem_verts hv
  have hteq : (u 0, u 1, u 2, u 3, u 4) = (v 0, v 1, v 2, v 3, v 4) := by
    apply inj_of_pairwise_ne hpw _ (mem_allVerts56 hu'.2) _ (mem_allVerts56 hv'.2)
    rw [← linHash_toVec, ← linHash_toVec, ← hu'.1, ← hv'.1]
    exact heq
  rw [hu'.1, hv'.1, hteq]

theorem linHash_991_lt {e : Fin 5 → ℕ} (he : e ∈ verts 5 6) : h991 e < 991 := by
  have hs := (eq_toVec_of_mem_verts he).2
  unfold h991 linHash; omega

theorem linHash7_991_inj {u v : Fin 5 → ℕ}
    (hu : ∑ i : Fin 5, u i = 7) (hv : ∑ i : Fin 5, v i = 7)
    (heq : h991 u = h991 v) : u = v := by
  have hpw := (checkHashUniqueGo_spec (linHash5 9 28 152 165) allVerts57 0 linHash7_991_check).2
  rw [sum_fin5] at hu hv
  have hu_vec : u = toVec (u 0, u 1, u 2, u 3, u 4) := by ext i; fin_cases i <;> rfl
  have hv_vec : v = toVec (v 0, v 1, v 2, v 3, v 4) := by ext i; fin_cases i <;> rfl
  have hteq : (u 0, u 1, u 2, u 3, u 4) = (v 0, v 1, v 2, v 3, v 4) := by
    apply inj_of_pairwise_ne hpw _ (mem_allVerts57 hu) _ (mem_allVerts57 hv)
    rw [← linHash_toVec, ← linHash_toVec, ← hu_vec, ← hv_vec]
    exact heq
  rw [hu_vec, hv_vec, hteq]

/-! ### Exact `ones991` & `matvecMul991` Algebra -/

lemma lane_ones991_mul {S : Finset (Fin 5 → ℕ)} (hS : S ⊆ verts 5 6) {c : ℕ} (hc : c < 2 ^ 20)
    (j : ℕ) :
    lane 20 (ones991 S * c) j = if ∃ e ∈ S, h991 e = j then c else 0 :=
  lane_onesOf_mul linHash_991_injOn hS hc j

lemma lane_ones991 {S : Finset (Fin 5 → ℕ)} (hS : S ⊆ verts 5 6) (j : ℕ) :
    lane 20 (ones991 S) j = if ∃ e ∈ S, h991 e = j then 1 else 0 := by
  have h := lane_ones991_mul hS (c := 1) (by decide) j
  rwa [mul_one] at h

lemma ones991_lt {S : Finset (Fin 5 → ℕ)} (hS : S ⊆ verts 5 6) :
    ones991 S < 2 ^ (20 * 991) := by
  have h := onesOf_mul_lt (W := 20) (N := 991) (by decide) linHash_991_injOn
    (fun e he => linHash_991_lt he) hS (c := 1) (by decide : 1 < 2 ^ 20)
  rwa [mul_one] at h

lemma ones991_inj {S T : Finset (Fin 5 → ℕ)} (hS : S ⊆ verts 5 6) (hT : T ⊆ verts 5 6)
    (heq : ones991 S = ones991 T) : S = T := by
  ext v
  constructor
  · intro hvS
    have hl := congrArg (fun x => lane 20 x (h991 v)) heq
    rw [lane_ones991 hS, lane_ones991 hT, if_pos ⟨v, hvS, rfl⟩] at hl
    split_ifs at hl with hex
    · rcases hex with ⟨u, huT, huv⟩
      exact (linHash_991_injOn (hT huT) (hS hvS) huv) ▸ huT
  · intro hvT
    have hl := congrArg (fun x => lane 20 x (h991 v)) heq.symm
    rw [lane_ones991 hT, lane_ones991 hS, if_pos ⟨v, hvT, rfl⟩] at hl
    split_ifs at hl with hex
    · rcases hex with ⟨u, huS, huv⟩
      exact (linHash_991_injOn (hS huS) (hT hvT) huv) ▸ huS

lemma ones991_card_mod {S : Finset (Fin 5 → ℕ)} (hS : S ⊆ verts 5 6) :
    Nat.mod (ones991 S) LANE_MOD = S.card := by
  have hlt := ones991_lt hS
  have hmod := mod_laneMod_congr_sum_lanes 20 (by decide) 991 (ones991 S) hlt
  have hsum : ∑ j ∈ Finset.range 991, lane 20 (ones991 S) j = S.card := by
    have himg : S.image h991 ⊆ Finset.range 991 := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨u, hu, rfl⟩
      exact Finset.mem_range.mpr (linHash_991_lt (hS hu))
    have hzero : ∀ j ∈ Finset.range 991, j ∉ S.image h991 → lane 20 (ones991 S) j = 0 := by
      intro j _ hnot
      rw [lane_ones991 hS, if_neg]
      rintro ⟨u, hu, rfl⟩
      exact hnot (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
    rw [← Finset.sum_subset himg hzero, Finset.sum_image (fun a ha b hb h => linHash_991_injOn (hS ha) (hS hb) h)]
    have h1 : ∀ u ∈ S, lane 20 (ones991 S) (h991 u) = 1 := fun u hu => by
      rw [lane_ones991 hS, if_pos ⟨u, hu, rfl⟩]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hcard_lt : S.card < LANE_MOD := by
    have hle1 : S.card ≤ (verts 5 6).card := Finset.card_le_card hS
    have hle2 : (verts 5 6).card ≤ (Fintype.piFinset (fun _ : Fin 5 => Finset.range 7)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hpi : (Fintype.piFinset (fun _ : Fin 5 => Finset.range 7)).card = 7 ^ 5 := by
      simp [Fintype.card_piFinset]
    change S.card < 1048575
    omega
  change ones991 S % (2 ^ 20 - 1) = S.card
  rw [hmod, hsum]
  exact Nat.mod_eq_of_lt (show S.card < 2 ^ 20 - 1 from hcard_lt)

lemma testBit_ones991 {S : Finset (Fin 5 → ℕ)} (hS : S ⊆ verts 5 6) (t : ℕ) :
    (ones991 S).testBit t = (decide (t % 20 = 0) && decide (∃ e ∈ S, h991 e = t / 20)) := by
  have ht : t = 20 * (t / 20) + t % 20 := (Nat.div_add_mod t 20).symm
  have hmod_lt : t % 20 < 20 := Nat.mod_lt t (by decide)
  conv_lhs => rw [ht]
  rw [← testBit_lane 20 _ (t / 20) (t % 20) hmod_lt, lane_ones991 hS]
  by_cases hm : t % 20 = 0
  · rw [hm, decide_eq_true rfl, Bool.true_and]
    split_ifs with hex
    · rw [decide_eq_true hex]; rfl
    · rw [decide_eq_false hex]; rfl
  · rw [decide_eq_false hm, Bool.false_and]
    split_ifs
    · rw [Nat.testBit_eq_false_of_lt]; exact one_lt_pow₀ (by decide : 1 < 2) (by omega)
    · exact Nat.zero_testBit _

lemma ones991_lor {S T : Finset (Fin 5 → ℕ)} (hS : S ⊆ verts 5 6) (hT : T ⊆ verts 5 6) :
    Nat.lor (ones991 S) (ones991 T) = ones991 (S ∪ T) := by
  have hST : S ∪ T ⊆ verts 5 6 := Finset.union_subset hS hT
  apply Nat.eq_of_testBit_eq
  intro t
  rw [nat_lor_eq, Nat.testBit_or, testBit_ones991 hS, testBit_ones991 hT, testBit_ones991 hST]
  by_cases hm : t % 20 = 0
  · rw [decide_eq_true hm, Bool.true_and, Bool.true_and, Bool.true_and]
    by_cases h1 : ∃ e ∈ S, h991 e = t / 20
    · rcases h1 with ⟨e, heS, he⟩
      rw [decide_eq_true ⟨e, heS, he⟩, Bool.true_or,
          decide_eq_true ⟨e, Finset.mem_union_left T heS, he⟩]
    · by_cases h2 : ∃ e ∈ T, h991 e = t / 20
      · rcases h2 with ⟨e, heT, he⟩
        rw [decide_eq_false h1, decide_eq_true ⟨e, heT, he⟩, Bool.false_or,
            decide_eq_true ⟨e, Finset.mem_union_right S heT, he⟩]
      · have h3 : ¬ ∃ e ∈ S ∪ T, h991 e = t / 20 := by
          rintro ⟨e, he, h⟩
          rcases Finset.mem_union.mp he with heS | heT
          · exact h1 ⟨e, heS, h⟩
          · exact h2 ⟨e, heT, h⟩
        rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3, Bool.false_or]
  · rw [decide_eq_false hm, Bool.false_and, Bool.false_and, Bool.false_and, Bool.false_or]

lemma ones991_sdiff_subset {S T : Finset (Fin 5 → ℕ)} (hT : T ⊆ S) :
    Nat.sub (ones991 S) (ones991 T) = ones991 (S \ T) := by
  rw [nat_sub_eq]
  have hadd : ones991 (S \ T) + ones991 T = ones991 S := by
    unfold ones991 onesOf
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hT]
  omega

lemma ones991_singleton (v : Fin 5 → ℕ) :
    ones991 {v} = Nat.shiftLeft 1 (Nat.mul (h991 v) 20) := by
  simp [ones991, onesOf, h991, Nat.shiftLeft_eq, mul_comm]

lemma adj_of_swap {u v : Fin 5 → ℕ} (hu : u ∈ verts 5 6) (hv : v ∈ verts 5 6)
    {a b : Fin 5} (hab : a ≠ b)
    (hswap : ∀ i : Fin 5, u i + (if i = a then 1 else 0) = v i + (if i = b then 1 else 0)) :
    u ≠ v ∧ adj 5 6 u v := by
  have hu_s : ∑ i : Fin 5, u i = 6 := by simp only [verts, Finset.mem_filter] at hu; exact hu.2
  have hne : u ≠ v := by
    intro h; subst h
    have ha := hswap a
    simp [hab] at ha
  refine ⟨hne, ?_⟩
  unfold adj
  have hmax : ∀ i : Fin 5, max (u i) (v i) = u i + (if i = a then 1 else 0) := by
    intro i
    have hi := hswap i
    by_cases hia : i = a
    · subst hia; simp [hab] at hi ⊢; omega
    · by_cases hib : i = b
      · subst hib; simp [hia] at hi ⊢; omega
      · simp [hia, hib] at hi ⊢; omega
  calc ∑ i : Fin 5, max (u i) (v i)
      = ∑ i : Fin 5, (u i + (if i = a then 1 else 0)) := Finset.sum_congr rfl (fun i _ => hmax i)
    _ = ∑ i : Fin 5, u i + ∑ i : Fin 5, (if i = a then 1 else 0) := Finset.sum_add_distrib
    _ = 6 + 1 := by rw [hu_s]; simp

/-- Exact neighbor-count identity for `matvecMul991 (ones991 S)` via degree-7 hash injectivity. -/
theorem lane_matvecMul_ones991 {S : Finset (Fin 5 → ℕ)} (hS : S ⊆ verts 5 6)
    {v : Fin 5 → ℕ} (hv : v ∈ verts 5 6) :
    lane 20 (matvecMul991 (ones991 S)) (h991 v) =
    (S.filter (fun u => u = v ∨ adj 5 6 u v)).card := by
  have hsmall : ∀ j, lane 20 (ones991 S) j < 2 ^ 1 := fun j => by
    rw [lane_ones991 hS j]; split_ifs <;> decide
  rw [matvecMul991_eq, matvecMul_eq_matvecFact_of_small (R := 1) (by decide) hsmall]
  rw [(matvecFact_lane_of_small (W := 20) (R := 1) (c0 := 9) (c1 := 28) (c2 := 152) (c3 := 165)
        (by decide) (by decide) hsmall).1 (h991 v)]
  let c := coeffVec 9 28 152 165
  let j := h991 v
  let term : Fin 5 × Fin 5 → ℕ := fun p =>
    if c p.1 ≤ j + c p.2 then lane 20 (ones991 S) (j + c p.2 - c p.1) else 0
  have hsplit : (∑ b : Fin 5, ∑ a : Fin 5, term (a, b)) =
      (∑ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 = p.2), term p) +
      (∑ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 ≠ p.2), term p) := by
    rw [← Fintype.sum_prod_type_right]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 5 × Fin 5))
      (fun p => p.1 = p.2) term).symm
  have hdiag : ∑ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 = p.2), term p =
      5 * lane 20 (ones991 S) j := by
    have hdiag_eq : (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 = p.2) =
        Finset.univ.image (fun a : Fin 5 => (a, a)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [hdiag_eq, Finset.sum_image (fun a _ b _ hab => (Prod.mk.inj hab).1)]
    have : ∀ a : Fin 5, term (a, a) = lane 20 (ones991 S) j := fun a => by
      dsimp [term]; rw [if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel]
    simp [this]
  let Sn := S.filter (fun u => u = v ∨ adj 5 6 u v)
  let Seq := Sn.filter (fun u => u = v)
  let Sne := Sn.filter (fun u => u ≠ v)
  have hSn_card : Sn.card = Seq.card + Sne.card :=
    (Finset.card_filter_add_card_filter_not (s := Sn) (fun u => u = v)).symm
  have hSeq_card : Seq.card = lane 20 (ones991 S) j := by
    rw [lane_ones991 hS j]
    by_cases hvS : v ∈ S
    · have hEq : Seq = {v} := by
        ext u; simp only [Seq, Sn, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro h; exact h.2
        · rintro rfl; exact ⟨⟨hvS, Or.inl rfl⟩, rfl⟩
      rw [hEq, Finset.card_singleton, if_pos ⟨v, hvS, rfl⟩]
    · have hEq : Seq = ∅ := by
        ext u; simp only [Seq, Sn, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨huS, _⟩, rfl⟩; exact hvS huS
      have hnot : ¬ ∃ e ∈ S, h991 e = j := by
        rintro ⟨e, heS, hej⟩
        exact hvS (linHash_991_injOn (hS heS) hv hej ▸ heS)
      rw [hEq, Finset.card_empty, if_neg hnot]
  let Poff := (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 ≠ p.2)
  let P1 := Poff.filter (fun p => term p = 1)
  have hPoff_sum : ∑ p ∈ Poff, term p = P1.card := by
    have h01 : ∀ p ∈ Poff, term p = 0 ∨ term p = 1 := by
      intro p _
      dsimp [term]
      split_ifs
      · rw [lane_ones991 hS]; split_ifs <;> simp
      · left; rfl
    rw [← Finset.sum_filter_add_sum_filter_not Poff (fun p => term p = 1) term]
    have hz : ∑ p ∈ Poff.filter (fun p => ¬ term p = 1), term p = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpOff, hne1⟩
      rcases h01 p hpOff with h0 | h1
      · exact h0
      · exact absurd h1 hne1
    have ho : ∑ p ∈ P1, term p = P1.card := by
      rw [Finset.sum_congr rfl (fun p hp => (Finset.mem_filter.mp hp).2), Finset.sum_const,
          smul_eq_mul, mul_one]
    rw [hz, add_zero, ho]
  have hterm1_iff : ∀ p ∈ Poff, term p = 1 ↔
      ∃ u ∈ Sne, ∀ i : Fin 5, u i + (if i = p.1 then 1 else 0) = v i + (if i = p.2 then 1 else 0) := by
    intro p hpOff
    have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hpOff).2
    constructor
    · intro ht1
      dsimp [term] at ht1
      split_ifs at ht1 with hle
      · rw [lane_ones991 hS] at ht1
        split_ifs at ht1 with hex
        · rcases hex with ⟨u, huS, heq⟩
          let u7 : Fin 5 → ℕ := fun i => u i + (if i = p.1 then 1 else 0)
          let v7 : Fin 5 → ℕ := fun i => v i + (if i = p.2 then 1 else 0)
          have hu_s : ∑ i : Fin 5, u i = 6 := by
            have := hS huS; simp only [verts, Finset.mem_filter] at this; exact this.2
          have hv_s : ∑ i : Fin 5, v i = 6 := by
            simp only [verts, Finset.mem_filter] at hv; exact hv.2
          have hu7_s : ∑ i : Fin 5, u7 i = 7 := by
            dsimp [u7]; rw [Finset.sum_add_distrib, hu_s]; simp
          have hv7_s : ∑ i : Fin 5, v7 i = 7 := by
            dsimp [v7]; rw [Finset.sum_add_distrib, hv_s]; simp
          have hh7 : h991 u7 = h991 v7 := by
            have h1 : h991 u7 = h991 u + c p.1 := by
              unfold h991; rw [linHash_eq_sum, linHash_eq_sum]
              dsimp [u7, c]
              simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
                Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            have h2 : h991 v7 = h991 v + c p.2 := by
              unfold h991; rw [linHash_eq_sum, linHash_eq_sum]
              dsimp [v7, c]
              simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
                Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            rw [h1, h2]; dsimp [j] at heq hle; omega
          have huv7 := linHash7_991_inj hu7_s hv7_s hh7
          have hswap : ∀ i : Fin 5, u i + (if i = p.1 then 1 else 0) = v i + (if i = p.2 then 1 else 0) :=
            fun i => congrFun huv7 i
          obtain ⟨hune, hadj⟩ := adj_of_swap (hS huS) hv hpne hswap
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨huS, Or.inr hadj⟩, hune⟩, hswap⟩
    · rintro ⟨u, huSne, hswap⟩
      have huS : u ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp huSne).1).1
      have hlin := linHash_swap (c0 := 9) (c1 := 28) (c2 := 152) (c3 := 165) hswap
      dsimp [term, c, j]
      rw [if_pos (by change h991 u + coeffVec 9 28 152 165 p.1 = h991 v + coeffVec 9 28 152 165 p.2 at hlin; omega)]
      rw [lane_ones991 hS, if_pos]
      refine ⟨u, huS, ?_⟩
      change h991 u + coeffVec 9 28 152 165 p.1 = h991 v + coeffVec 9 28 152 165 p.2 at hlin
      omega
  have hcard_eq : P1.card = Sne.card := by
    classical
    have hex_u : ∀ p ∈ P1, ∃ u ∈ Sne, ∀ i : Fin 5,
        u i + (if i = p.1 then 1 else 0) = v i + (if i = p.2 then 1 else 0) :=
      fun p hp => (hterm1_iff p (Finset.mem_filter.mp hp).1).mp (Finset.mem_filter.mp hp).2
    refine Finset.card_bij (fun p hp => Classical.choose (hex_u p hp)) ?_ ?_ ?_
    · intro p hp; exact (Classical.choose_spec (hex_u p hp)).1
    · intro p1 hp1 p2 hp2 heq
      have hs1 := (Classical.choose_spec (hex_u p1 hp1)).2
      have hs2 := (Classical.choose_spec (hex_u p2 hp2)).2
      rw [heq] at hs1
      have hp1ne : p1.1 ≠ p1.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
      have hp2ne : p2.1 ≠ p2.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2
      have h1 : p1.1 = p2.1 := by
        by_contra hne
        have ha := hs1 p1.1; have hb := hs2 p1.1
        simp only [ite_true, if_neg hp1ne, if_neg hne] at ha hb
        split_ifs at hb <;> omega
      have h2 : p1.2 = p2.2 := by
        by_contra hne
        have ha := hs1 p1.2; have hb := hs2 p1.2
        simp only [if_neg hp1ne.symm, ite_true, if_neg hne] at ha hb
        split_ifs at hb <;> omega
      exact Prod.ext h1 h2
    · intro u huSne
      have huSn := (Finset.mem_filter.mp huSne).1
      have hune := (Finset.mem_filter.mp huSne).2
      have huS := (Finset.mem_filter.mp huSn).1
      have hadj : adj 5 6 u v := (Finset.mem_filter.mp huSn).2.resolve_left hune
      obtain ⟨a, b, hab, hswap⟩ := adj_exists_swap (hS huS) hv hadj
      have hpOff : (a, b) ∈ Poff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      have hp1 : (a, b) ∈ P1 :=
        Finset.mem_filter.mpr ⟨hpOff, (hterm1_iff (a, b) hpOff).mpr ⟨u, huSne, hswap⟩⟩
      refine ⟨(a, b), hp1, ?_⟩
      have hspec := (Classical.choose_spec (hex_u (a, b) hp1)).2
      ext i
      have h1 := hspec i
      dsimp only at h1
      have h2 := hswap i
      omega
  have hmain : (∑ b : Fin 5, ∑ a : Fin 5, term (a, b)) = 5 * lane 20 (ones991 S) j + Sne.card := by
    rw [hsplit, hdiag, hPoff_sum, hcard_eq]
  change (∑ b : Fin 5, ∑ a : Fin 5, term (a, b)) - 4 * lane 20 (ones991 S) j = Sn.card
  rw [hmain, hSn_card, hSeq_card]
  omega

lemma matvecMul_ones991_lt {S : Finset (Fin 5 → ℕ)} (hS : S ⊆ verts 5 6) (j : ℕ) :
    lane 20 (matvecMul991 (ones991 S)) j < HALF_LANE := by
  have hsmall : ∀ k, lane 20 (ones991 S) k < 2 ^ 1 := fun k => by
    rw [lane_ones991 hS k]; split_ifs <;> decide
  rw [matvecMul991_eq, matvecMul_eq_matvecFact_of_small (R := 1) (by decide) hsmall]
  exact (matvecFact_lane_of_small (W := 20) (R := 1) (c0 := 9) (c1 := 28) (c2 := 152) (c3 := 165)
    (by decide) (by decide) hsmall).2 j

lemma ones991_inter_closedNb {S : Finset (Fin 5 → ℕ)} (hS : S ⊆ verts 5 6)
    {a : Fin 5 → ℕ} (ha : a ∈ verts 5 6) :
    Nat.land (ones991 S) (matvecMul991 (ones991 {a})) = ones991 (S ∩ closedNb a) := by
  have haS : ({a} : Finset (Fin 5 → ℕ)) ⊆ verts 5 6 := Finset.singleton_subset_iff.mpr ha
  have hSC : S ∩ closedNb a ⊆ verts 5 6 := fun x hx => hS (Finset.mem_inter.mp hx).1
  apply Nat.eq_of_testBit_eq
  intro t
  rw [nat_land_eq, Nat.testBit_and, testBit_ones991 hS, testBit_ones991 hSC]
  by_cases hm : t % 20 = 0
  · rw [decide_eq_true hm, Bool.true_and, Bool.true_and]
    by_cases h1 : ∃ e ∈ S, h991 e = t / 20
    · rcases h1 with ⟨e, heS, he⟩
      rw [decide_eq_true ⟨e, heS, he⟩, Bool.true_and]
      have ht : t = 20 * h991 e + 0 := by omega
      have htb : (matvecMul991 (ones991 {a})).testBit t =
          (lane 20 (matvecMul991 (ones991 {a})) (h991 e)).testBit 0 := by
        conv_lhs => rw [ht]
        rw [← testBit_lane 20 _ (h991 e) 0 (by decide)]
      rw [htb, lane_matvecMul_ones991 haS (hS heS)]
      by_cases heC : e ∈ closedNb a
      · have hcov : a = e ∨ adj 5 6 a e := by
          rcases (Finset.mem_filter.mp heC).2 with rfl | hadj
          · exact Or.inl rfl
          · exact Or.inr (adj_symm hadj)
        have hfilt : ({a} : Finset (Fin 5 → ℕ)).filter (fun u => u = e ∨ adj 5 6 u e) = {a} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · exact fun h => h.1
          · rintro rfl; exact ⟨rfl, hcov⟩
        rw [hfilt, Finset.card_singleton, decide_eq_true ⟨e, Finset.mem_inter.mpr ⟨heS, heC⟩, he⟩]
        rfl
      · have hncov : ¬ (a = e ∨ adj 5 6 a e) := by
          intro hc; apply heC; rw [closedNb, Finset.mem_filter]
          refine ⟨hS heS, ?_⟩
          rcases hc with rfl | hadj
          · exact Or.inl rfl
          · exact Or.inr (adj_symm hadj)
        have hfilt : ({a} : Finset (Fin 5 → ℕ)).filter (fun u => u = e ∨ adj 5 6 u e) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨rfl, hc⟩; exact hncov hc
        have hnot2 : ¬ ∃ u ∈ S ∩ closedNb a, h991 u = t / 20 := by
          rintro ⟨u, hu, hueq⟩
          have huS := (Finset.mem_inter.mp hu).1
          have hEq : u = e := linHash_991_injOn (hS huS) (hS heS) (hueq.trans he.symm)
          exact heC (hEq ▸ (Finset.mem_inter.mp hu).2)
        rw [hfilt, Finset.card_empty, decide_eq_false hnot2]
        rfl
    · have hnot2 : ¬ ∃ u ∈ S ∩ closedNb a, h991 u = t / 20 := by
        rintro ⟨u, hu, hueq⟩; exact h1 ⟨u, (Finset.mem_inter.mp hu).1, hueq⟩
      rw [decide_eq_false h1, decide_eq_false hnot2, Bool.false_and]
  · rw [decide_eq_false hm, Bool.false_and, Bool.false_and, Bool.false_and]

/-! ### Generic SWAR Threshold Lemmas (`swar_pos_mask` and `swar_le_one_mask`) -/

lemma hiBits991_testBit (t : ℕ) :
    HI_BITS.testBit t = (decide (t % 20 = 19) && decide (t / 20 < 991)) := by
  have hones : ONES_LANE = ∑ i ∈ Finset.range 991, 2 ^ (20 * i) := by
    unfold ONES_LANE ALL_BITS LANE_MOD
    rw [nat_div_eq, nat_sub_eq, nat_shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
    have h19820 : (19820 : ℕ) = 20 * 991 := rfl
    have hmod : (1048575 : ℕ) = 2 ^ 20 - 1 := rfl
    rw [h19820, hmod, ← geom_sum_two_pow 20 991, Nat.mul_div_cancel _ (by decide)]
  unfold HI_BITS
  rw [hones, nat_shiftLeft_eq, Nat.shiftLeft_eq, Nat.testBit_mul_two_pow]
  by_cases ht19 : 19 ≤ t
  · rw [decide_eq_true ht19, Bool.true_and]
    have hq : (t - 19) = 20 * ((t - 19) / 20) + (t - 19) % 20 := (Nat.div_add_mod _ 20).symm
    conv_lhs => rw [hq]
    rw [← testBit_lane 20 _ ((t - 19) / 20) ((t - 19) % 20) (Nat.mod_lt _ (by decide)),
        lane_sum_range_pow 20 991 _ (by decide)]
    by_cases hm : t % 20 = 19
    · have hm0 : (t - 19) % 20 = 0 := by omega
      have hdiv : (t - 19) / 20 = t / 20 := by omega
      rw [hm, decide_eq_true rfl, Bool.true_and, hm0, hdiv]
      split_ifs with hlt
      · rw [decide_eq_true hlt]; rfl
      · rw [decide_eq_false hlt]; rfl
    · have hm0 : (t - 19) % 20 ≠ 0 := by omega
      rw [decide_eq_false hm, Bool.false_and]
      split_ifs
      · rw [Nat.testBit_eq_false_of_lt]; exact one_lt_pow₀ (by decide : 1 < 2) (by omega)
      · exact Nat.zero_testBit _
  · have hm : t % 20 ≠ 19 := by omega
    rw [decide_eq_false ht19, decide_eq_false hm, Bool.false_and, Bool.false_and]

lemma testBit_19_of_lt_2_20 (x : ℕ) (hx : x < 2 ^ 20) :
    x.testBit 19 = decide (HALF_LANE ≤ x) := by
  by_cases hge : HALF_LANE ≤ x
  · rw [decide_eq_true hge, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hdiv : x / 2 ^ 19 = 1 := by
      have h1 : 1 ≤ x / 2 ^ 19 := Nat.div_pos hge (by decide)
      have h2 : x / 2 ^ 19 < 2 := by rw [Nat.div_lt_iff_lt_mul (by decide)]; omega
      omega
    rw [hdiv]; rfl
  · rw [decide_eq_false hge, Nat.testBit_eq_false_of_lt]
    unfold HALF_LANE at hge; omega

/-- Core SWAR positivity extractor: `((z + ones991 X * (2^19 - 1)) &&& HI_BITS) >>> 19 = ones991 {v ∈ X | 0 < lane z (h v)}`. -/
lemma swar_pos_mask {X : Finset (Fin 5 → ℕ)} (hX : X ⊆ verts 5 6) {z : ℕ}
    (hz_lt : ∀ j, lane 20 z j < HALF_LANE)
    (hz_supp : ∀ j, (¬ ∃ v ∈ X, h991 v = j) → lane 20 z j = 0) :
    Nat.shiftRight (Nat.land (Nat.add z (Nat.mul (ones991 X) VAL_MASK_1)) HI_BITS) 19 =
    ones991 (X.filter (fun v => 0 < lane 20 z (h991 v))) := by
  have hXf : X.filter (fun v => 0 < lane 20 z (h991 v)) ⊆ verts 5 6 :=
    fun v hv => hX (Finset.mem_filter.mp hv).1
  have hnc : ∀ j, lane 20 z j + lane 20 (ones991 X * VAL_MASK_1) j < 2 ^ 20 := by
    intro j
    rw [lane_ones991_mul hX (c := VAL_MASK_1) (by decide)]
    have := hz_lt j
    unfold HALF_LANE VAL_MASK_1 at *; split_ifs <;> omega
  apply Nat.eq_of_testBit_eq
  intro t
  rw [nat_shiftRight_eq, Nat.testBit_shiftRight, nat_land_eq, Nat.testBit_and,
      hiBits991_testBit, testBit_ones991 hXf]
  by_cases hm : t % 20 = 0
  · have hm19 : (19 + t) % 20 = 19 := by omega
    have hdiv : (19 + t) / 20 = t / 20 := by omega
    rw [decide_eq_true hm, decide_eq_true hm19, hdiv, Bool.true_and, Bool.true_and]
    by_cases hlt : t / 20 < 991
    · rw [decide_eq_true hlt, Bool.and_true]
      have hidx : 19 + t = 20 * (t / 20) + 19 := by omega
      rw [hidx, ← testBit_lane 20 _ (t / 20) 19 (by decide), nat_add_eq, nat_mul_eq,
          lane_add_of_no_carry hnc (t / 20),
          lane_ones991_mul hX (c := VAL_MASK_1) (by decide) (t / 20),
          testBit_19_of_lt_2_20 _ (by have := hnc (t / 20); rw [lane_ones991_mul hX (c := VAL_MASK_1) (by decide) (t / 20)] at this; exact this)]
      by_cases hex : ∃ v ∈ X, h991 v = t / 20
      · rcases hex with ⟨v, hvX, hvj⟩
        rw [if_pos ⟨v, hvX, hvj⟩]
        by_cases hpos : 0 < lane 20 z (h991 v)
        · rw [decide_eq_true (by unfold HALF_LANE VAL_MASK_1; rw [← hvj]; omega),
              decide_eq_true ⟨v, Finset.mem_filter.mpr ⟨hvX, hpos⟩, hvj⟩]
        · have hnot : ¬ ∃ u ∈ X.filter (fun u => 0 < lane 20 z (h991 u)), h991 u = t / 20 := by
            rintro ⟨u, hu, hueq⟩
            have huX := (Finset.mem_filter.mp hu).1
            have hEq : u = v := linHash_991_injOn (hX huX) (hX hvX) (hueq.trans hvj.symm)
            exact hpos (hEq ▸ (Finset.mem_filter.mp hu).2)
          rw [decide_eq_false (by unfold HALF_LANE VAL_MASK_1; rw [← hvj]; omega),
              decide_eq_false hnot]
      · have hnot : ¬ ∃ u ∈ X.filter (fun u => 0 < lane 20 z (h991 u)), h991 u = t / 20 := by
          rintro ⟨u, hu, hueq⟩; exact hex ⟨u, (Finset.mem_filter.mp hu).1, hueq⟩
        rw [if_neg hex, hz_supp (t / 20) hex, add_zero, decide_eq_false (by decide),
            decide_eq_false hnot]
    · have hnot : ¬ ∃ u ∈ X.filter (fun u => 0 < lane 20 z (h991 u)), h991 u = t / 20 := by
        rintro ⟨u, hu, hueq⟩
        have := linHash_991_lt (hXf hu); omega
      rw [decide_eq_false hlt, Bool.and_false, decide_eq_false hnot]
  · have hm19 : (19 + t) % 20 ≠ 19 := by omega
    rw [decide_eq_false hm, decide_eq_false hm19, Bool.false_and, Bool.false_and, Bool.and_false]

/-- Core SWAR unit-degree extractor: `((ones991 X * (2^19 + 1) - z) &&& HI_BITS) >>> 19 = ones991 {v ∈ X | lane z (h v) ≤ 1}`. -/
lemma swar_le_one_mask {X : Finset (Fin 5 → ℕ)} (hX : X ⊆ verts 5 6) {z : ℕ}
    (hz_pos : ∀ v ∈ X, 1 ≤ lane 20 z (h991 v) ∧ lane 20 z (h991 v) ≤ HALF_LANE)
    (hz_supp : ∀ j, (¬ ∃ v ∈ X, h991 v = j) → lane 20 z j = 0) :
    Nat.shiftRight (Nat.land (Nat.sub (Nat.mul (ones991 X) (Nat.add HALF_LANE 1)) z) HI_BITS) 19 =
    ones991 (X.filter (fun v => lane 20 z (h991 v) ≤ 1)) := by
  have hXf : X.filter (fun v => lane 20 z (h991 v) ≤ 1) ⊆ verts 5 6 :=
    fun v hv => hX (Finset.mem_filter.mp hv).1
  have hnb : ∀ j, lane 20 z j ≤ lane 20 (ones991 X * (HALF_LANE + 1)) j := by
    intro j
    rw [lane_ones991_mul hX (c := HALF_LANE + 1) (by decide)]
    by_cases hex : ∃ v ∈ X, h991 v = j
    · rcases hex with ⟨v, hvX, rfl⟩
      rw [if_pos ⟨v, hvX, rfl⟩]; have := (hz_pos v hvX).2; omega
    · rw [if_neg hex, hz_supp j hex]
  apply Nat.eq_of_testBit_eq
  intro t
  rw [nat_shiftRight_eq, Nat.testBit_shiftRight, nat_land_eq, Nat.testBit_and,
      hiBits991_testBit, testBit_ones991 hXf]
  by_cases hm : t % 20 = 0
  · have hm19 : (19 + t) % 20 = 19 := by omega
    have hdiv : (19 + t) / 20 = t / 20 := by omega
    rw [decide_eq_true hm, decide_eq_true hm19, hdiv, Bool.true_and, Bool.true_and]
    by_cases hlt : t / 20 < 991
    · rw [decide_eq_true hlt, Bool.and_true]
      have hidx : 19 + t = 20 * (t / 20) + 19 := by omega
      rw [hidx, ← testBit_lane 20 _ (t / 20) 19 (by decide), nat_sub_eq, nat_mul_eq, nat_add_eq,
          lane_sub_of_no_borrow (by decide) hnb (t / 20),
          lane_ones991_mul hX (c := HALF_LANE + 1) (by decide) (t / 20),
          testBit_19_of_lt_2_20 _ (by
            have hlt1 : (if ∃ e ∈ X, h991 e = t / 20 then HALF_LANE + 1 else 0) < 2 ^ 20 := by
              unfold HALF_LANE; split_ifs <;> decide
            omega)]
      by_cases hex : ∃ v ∈ X, h991 v = t / 20
      · rcases hex with ⟨v, hvX, hvj⟩
        rw [if_pos ⟨v, hvX, hvj⟩]
        have hvp := hz_pos v hvX
        by_cases hle1 : lane 20 z (h991 v) ≤ 1
        · rw [decide_eq_true (by rw [← hvj]; omega),
              decide_eq_true ⟨v, Finset.mem_filter.mpr ⟨hvX, hle1⟩, hvj⟩]
        · have hnot : ¬ ∃ u ∈ X.filter (fun u => lane 20 z (h991 u) ≤ 1), h991 u = t / 20 := by
            rintro ⟨u, hu, hueq⟩
            have huX := (Finset.mem_filter.mp hu).1
            have hEq : u = v := linHash_991_injOn (hX huX) (hX hvX) (hueq.trans hvj.symm)
            exact hle1 (hEq ▸ (Finset.mem_filter.mp hu).2)
          rw [decide_eq_false (by rw [← hvj]; omega), decide_eq_false hnot]
      · have hnot : ¬ ∃ u ∈ X.filter (fun u => lane 20 z (h991 u) ≤ 1), h991 u = t / 20 := by
          rintro ⟨u, hu, hueq⟩; exact hex ⟨u, (Finset.mem_filter.mp hu).1, hueq⟩
        rw [if_neg hex, hz_supp (t / 20) hex, Nat.sub_zero, decide_eq_false (by decide),
            decide_eq_false hnot]
    · have hnot : ¬ ∃ u ∈ X.filter (fun u => lane 20 z (h991 u) ≤ 1), h991 u = t / 20 := by
        rintro ⟨u, hu, hueq⟩; have := linHash_991_lt (hXf hu); omega
      rw [decide_eq_false hlt, Bool.and_false, decide_eq_false hnot]
  · have hm19 : (19 + t) % 20 ≠ 19 := by omega
    rw [decide_eq_false hm, decide_eq_false hm19, Bool.false_and, Bool.false_and, Bool.and_false]

/-! ### Vertex Unpacking, Permutations, `StabGroup`, and Orbit Root Initialization -/

def unpackV (a : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let v := Nat.shiftRight PACKED_V (Nat.mul a 15)
  (Nat.land v 7,
   Nat.land (Nat.shiftRight v 3) 7,
   Nat.land (Nat.shiftRight v 6) 7,
   Nat.land (Nat.shiftRight v 9) 7,
   Nat.land (Nat.shiftRight v 12) 7)

def checkPackedV : Bool :=
  (List.range 210).all fun a =>
    let t := unpackV a
    Nat.beq (t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) 6

theorem packedV_valid : checkPackedV = true := by decide +kernel

lemma unpackV_mem_verts {a : ℕ} (ha : a < 210) : toVec (unpackV a) ∈ verts 5 6 := by
  have h := List.all_eq_true.mp packedV_valid a (List.mem_range.mpr ha)
  exact toVec_mem_verts (unpackV a) ((nat_beq_eq_true _ _).mp h)

def cOf (i : ℕ) : ℕ :=
  match i with
  | 0 => 9
  | 1 => 28
  | 2 => 152
  | 3 => 165
  | _ => 0

def permHash (p v : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  Nat.add (Nat.mul (cOf p.1) v.1)
    (Nat.add (Nat.mul (cOf p.2.1) v.2.1)
      (Nat.add (Nat.mul (cOf p.2.2.1) v.2.2.1)
        (Nat.add (Nat.mul (cOf p.2.2.2.1) v.2.2.2.1)
          (Nat.mul (cOf p.2.2.2.2) v.2.2.2.2))))

lemma cOf_eq_coeffVec (i : Fin 5) : cOf i.val = coeffVec 9 28 152 165 i := by
  fin_cases i <;> rfl

lemma permHash_eq {p : ℕ × ℕ × ℕ × ℕ × ℕ} {σ : Equiv.Perm (Fin 5)}
    (hσ : ∀ i : Fin 5, (σ i).val = at5 p i.val) (v : ℕ × ℕ × ℕ × ℕ × ℕ) :
    permHash p v = h991 (permVec σ (toVec v)) := by
  unfold h991
  rw [linHash_eq_sum, ← Equiv.sum_comp σ]
  have hterm : ∀ i : Fin 5,
      coeffVec 9 28 152 165 (σ i) * permVec σ (toVec v) (σ i) =
      cOf (at5 p i.val) * toVec v i := by
    intro i
    rw [← cOf_eq_coeffVec (σ i), hσ i]
    simp [permVec]
  simp only [hterm, sum_fin5]
  rcases p with ⟨p0, p1, p2, p3, p4⟩
  rcases v with ⟨v0, v1, v2, v3, v4⟩
  simp [permHash, at5, toVec]
  omega

/-- Subgroup invariant linking computational `stab` list to an `S_5` automorphism subgroup `G`. -/
def StabGroup (stab : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (U A : Finset (Fin 5 → ℕ)) : Prop :=
  ∃ G : Subgroup (Equiv.Perm (Fin 5)),
    (∀ σ ∈ G, U.image (permVec σ) = U ∧ A.image (permVec σ) = A) ∧
    (∀ p ∈ stab, isValidPerm5 p = true ∧ ∃ σ ∈ G, ∀ i : Fin 5, (σ i).val = at5 p i.val) ∧
    (∀ σ ∈ G, ∃ p ∈ stab, ∀ i : Fin 5, (σ i).val = at5 p i.val)

lemma permVec_mul (σ τ : Equiv.Perm (Fin 5)) (e : Fin 5 → ℕ) :
    permVec (σ * τ) e = permVec σ (permVec τ e) := by
  ext r; rfl

lemma permVec_one (e : Fin 5 → ℕ) : permVec (1 : Equiv.Perm (Fin 5)) e = e := by
  ext r; rfl

lemma permVec_inv_apply (σ : Equiv.Perm (Fin 5)) (e : Fin 5 → ℕ) :
    permVec σ⁻¹ (permVec σ e) = e := by
  rw [← permVec_mul, inv_mul_cancel, permVec_one]

lemma permVec_apply_inv (σ : Equiv.Perm (Fin 5)) (e : Fin 5 → ℕ) :
    permVec σ (permVec σ⁻¹ e) = e := by
  rw [← permVec_mul, mul_inv_cancel, permVec_one]

lemma mem_image_permVec_iff (σ : Equiv.Perm (Fin 5)) {S : Finset (Fin 5 → ℕ)}
    (hS : S.image (permVec σ) = S) (x : Fin 5 → ℕ) :
    permVec σ x ∈ S ↔ x ∈ S := by
  constructor
  · intro hx
    rw [← hS] at hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, hyx⟩
    exact (permVec_inj σ hyx) ▸ hy
  · intro hx
    rw [← hS]
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

lemma image_permVec_closedNb (σ : Equiv.Perm (Fin 5)) (v : Fin 5 → ℕ) :
    (closedNb v).image (permVec σ) = closedNb (permVec σ v) := by
  ext x
  simp only [Finset.mem_image, closedNb, Finset.mem_filter]
  constructor
  · rintro ⟨u, ⟨huV, huv⟩, rfl⟩
    refine ⟨permVec_mem_verts σ huV, ?_⟩
    rcases huv with rfl | hadj
    · exact Or.inl rfl
    · exact Or.inr ((permVec_adj σ).mpr hadj)
  · rintro ⟨hxV, hxv⟩
    refine ⟨permVec σ⁻¹ x, ⟨permVec_mem_verts σ⁻¹ hxV, ?_⟩, permVec_apply_inv σ x⟩
    rcases hxv with rfl | hadj
    · exact Or.inl (permVec_inv_apply σ v)
    · exact Or.inr ((permVec_adj σ).mp (by rwa [permVec_apply_inv]))

lemma image_permVec_sdiff (σ : Equiv.Perm (Fin 5)) (S T : Finset (Fin 5 → ℕ)) :
    (S \ T).image (permVec σ) = S.image (permVec σ) \ T.image (permVec σ) :=
  Finset.image_sdiff S T (permVec_inj σ)

lemma closedNb_card_permVec (σ : Equiv.Perm (Fin 5)) {S : Finset (Fin 5 → ℕ)}
    (hS : S.image (permVec σ) = S) (u : Fin 5 → ℕ) :
    (S.filter (fun x => x = permVec σ u ∨ adj 5 6 x (permVec σ u))).card =
    (S.filter (fun x => x = u ∨ adj 5 6 x u)).card := by
  refine Finset.card_bij (fun x _ => permVec σ⁻¹ x) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxS, hxu⟩
    have hx' : permVec σ⁻¹ x ∈ S := by
      have h1 := mem_image_permVec_iff σ hS (permVec σ⁻¹ x)
      rw [permVec_apply_inv] at h1
      exact h1.mp hxS
    refine Finset.mem_filter.mpr ⟨hx', ?_⟩
    rcases hxu with rfl | hadj
    · exact Or.inl (permVec_inv_apply σ u)
    · exact Or.inr ((permVec_adj σ).mp (by rwa [permVec_apply_inv]))
  · intro x1 _ x2 _ h; exact permVec_inj σ⁻¹ h
  · intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyS, hyu⟩
    refine ⟨permVec σ y, Finset.mem_filter.mpr ⟨(mem_image_permVec_iff σ hS y).mpr hyS, ?_⟩,
      permVec_inv_apply σ y⟩
    rcases hyu with rfl | hadj
    · exact Or.inl rfl
    · exact Or.inr ((permVec_adj σ).mpr hadj)

/-! ### Completeness of `perms5` and Orbit Root Initialization -/

def repCode (r : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  Nat.add r.1
    (Nat.add (Nat.mul r.2.1 5)
      (Nat.add (Nat.mul r.2.2.1 25)
        (Nat.add (Nat.mul r.2.2.2.1 125)
          (Nat.mul r.2.2.2.2 625))))

def stabOfRep (r : ℕ × ℕ × ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  perms5.filter (fun p => Nat.beq (conjCode p r) (repCode r))

def permCode (p : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := repCode p

theorem perms5_unique_code : checkHashUniqueGo permCode 0 perms5 = true := by decide +kernel

theorem perms5_len : perms5.length = 120 := by decide +kernel

lemma perms5_complete (σ : Equiv.Perm (Fin 5)) :
    ∃ p ∈ perms5, ∀ i : Fin 5, (σ i).val = at5 p i.val := by
  have hpw := (checkHashUniqueGo_spec permCode perms5 0 perms5_unique_code).2
  let toPerm : (ℕ × ℕ × ℕ × ℕ × ℕ) → Equiv.Perm (Fin 5) := fun p =>
    if hp : isValidPerm5 p = true then Classical.choose (perm_of_valid hp) else 1
  have htoPerm_spec : ∀ p ∈ perms5, ∀ i : Fin 5, (toPerm p i).val = at5 p i.val := by
    intro p hp
    have hpv : isValidPerm5 p = true := (List.all_eq_true.mp perms5_valid) p hp
    simp only [toPerm, dif_pos hpv]
    exact Classical.choose_spec (perm_of_valid hpv)
  have hnodup_p : perms5.Nodup :=
    List.Pairwise.imp (fun {x y} h heq => h (congrArg permCode heq)) hpw
  have hnodup : (perms5.map toPerm).Nodup := by
    rw [List.nodup_map_iff_inj_on hnodup_p]
    intro p1 hp1 p2 hp2 heq
    apply inj_of_pairwise_ne hpw p1 hp1 p2 hp2
    have hval : ∀ i : Fin 5, at5 p1 i.val = at5 p2 i.val := fun i => by
      rw [← htoPerm_spec p1 hp1 i, ← htoPerm_spec p2 hp2 i, heq]
    rcases p1 with ⟨a1, b1, c1, d1, e1⟩
    rcases p2 with ⟨a2, b2, c2, d2, e2⟩
    have h0 : a1 = a2 := hval 0
    have h1 : b1 = b2 := hval 1
    have h2 : c1 = c2 := hval 2
    have h3 : d1 = d2 := hval 3
    have h4 : e1 = e2 := hval 4
    subst h0; subst h1; subst h2; subst h3; subst h4; rfl
  have hcard : (perms5.map toPerm).toFinset.card = Fintype.card (Equiv.Perm (Fin 5)) := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map, perms5_len,
        Fintype.card_perm, Fintype.card_fin]
    decide
  have huniv : (perms5.map toPerm).toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  have hmem : σ ∈ (perms5.map toPerm).toFinset := huniv ▸ Finset.mem_univ σ
  rw [List.mem_toFinset, List.mem_map] at hmem
  rcases hmem with ⟨p, hp, rfl⟩
  exact ⟨p, hp, htoPerm_spec p hp⟩

def cornerNb5 (i j : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  ((if Nat.beq 0 i then 5 else 0) + (if Nat.beq 0 j then 1 else 0),
   (if Nat.beq 1 i then 5 else 0) + (if Nat.beq 1 j then 1 else 0),
   (if Nat.beq 2 i then 5 else 0) + (if Nat.beq 2 j then 1 else 0),
   (if Nat.beq 3 i then 5 else 0) + (if Nat.beq 3 j then 1 else 0),
   (if Nat.beq 4 i then 5 else 0) + (if Nat.beq 4 j then 1 else 0))

lemma toVec_cornerNb5 (i j : Fin 5) :
    toVec (cornerNb5 i.val j.val) = cornerNb i j := by
  ext r; fin_cases i <;> fin_cases j <;> fin_cases r <;> rfl

def allOnesV : ℕ :=
  allVerts56.foldl
    (fun acc t => Nat.lor acc (Nat.shiftLeft 1 (Nat.mul (linHash5 9 28 152 165 t) 20))) 0

lemma foldl_lor_ones991 (l : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (hl : ∀ t ∈ l, toVec t ∈ verts 5 6) :
    ∀ (S : Finset (Fin 5 → ℕ)), S ⊆ verts 5 6 →
      l.foldl
        (fun acc t => Nat.lor acc (Nat.shiftLeft 1 (Nat.mul (linHash5 9 28 152 165 t) 20)))
        (ones991 S) =
      ones991 (S ∪ (l.map toVec).toFinset) := by
  induction l with
  | nil => intro S _; simp
  | cons a ts ih =>
    intro S hS
    have haV : toVec a ∈ verts 5 6 := hl a List.mem_cons_self
    have hts : ∀ t ∈ ts, toVec t ∈ verts 5 6 := fun t ht => hl t (List.mem_cons_of_mem a ht)
    simp only [List.foldl_cons]
    have hstep : Nat.lor (ones991 S) (Nat.shiftLeft 1 (Nat.mul (linHash5 9 28 152 165 a) 20)) =
        ones991 (S ∪ {toVec a}) := by
      rw [← linHash_toVec, show linHash 9 28 152 165 (toVec a) = h991 (toVec a) from rfl,
          ← ones991_singleton, ones991_lor hS (Finset.singleton_subset_iff.mpr haV)]
    rw [hstep, ih hts (S ∪ {toVec a}) (Finset.union_subset hS (Finset.singleton_subset_iff.mpr haV))]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset, List.mem_map,
      List.mem_cons]
    constructor
    · rintro ((hxS | rfl) | ⟨t, ht, rfl⟩)
      · exact Or.inl hxS
      · exact Or.inr ⟨a, Or.inl rfl, rfl⟩
      · exact Or.inr ⟨t, Or.inr ht, rfl⟩
    · rintro (hxS | ⟨t, (rfl | ht), rfl⟩)
      · exact Or.inl (Or.inl hxS)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨t, ht, rfl⟩

lemma allOnesV_eq : allOnesV = ones991 (verts 5 6) := by
  have hl : ∀ t ∈ allVerts56, toVec t ∈ verts 5 6 := fun t ht =>
    toVec_mem_verts t (sum_of_mem_allVerts56 ht)
  have h := foldl_lor_ones991 allVerts56 hl ∅ (Finset.empty_subset _)
  have hempty : ones991 ∅ = 0 := by simp [ones991, onesOf]
  rw [hempty, Finset.empty_union] at h
  have hset : (allVerts56.map toVec).toFinset = verts 5 6 := by
    ext v
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact hl t ht
    · intro hv
      obtain ⟨hveq, hvsum⟩ := eq_toVec_of_mem_verts hv
      exact ⟨(v 0, v 1, v 2, v 3, v 4), mem_allVerts56 hvsum, hveq.symm⟩
  exact h.trans (congrArg ones991 hset)

def orbitOnesU0 (r : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let cMask :=
    Nat.lor (matvecMul991 (Nat.shiftLeft 1 (Nat.mul (linHash5 9 28 152 165 (cornerNb5 0 r.1)) 20)))
    (Nat.lor (matvecMul991 (Nat.shiftLeft 1 (Nat.mul (linHash5 9 28 152 165 (cornerNb5 1 r.2.1)) 20)))
    (Nat.lor (matvecMul991 (Nat.shiftLeft 1 (Nat.mul (linHash5 9 28 152 165 (cornerNb5 2 r.2.2.1)) 20)))
    (Nat.lor (matvecMul991 (Nat.shiftLeft 1 (Nat.mul (linHash5 9 28 152 165 (cornerNb5 3 r.2.2.2.1)) 20)))
             (matvecMul991 (Nat.shiftLeft 1 (Nat.mul (linHash5 9 28 152 165 (cornerNb5 4 r.2.2.2.2)) 20))))))
  Nat.sub allOnesV (Nat.land allOnesV cMask)

lemma nat_land_lor_distrib (a b c : ℕ) :
    Nat.land a (Nat.lor b c) = Nat.lor (Nat.land a b) (Nat.land a c) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [nat_land_eq, nat_lor_eq, Nat.testBit_and, Nat.testBit_or, Bool.and_or_distrib_left]

lemma orbitOnesU0_eq {r : ℕ × ℕ × ℕ × ℕ × ℕ} (hr : isValidRep5 r = true) :
    orbitOnesU0 r = ones991 (orbitRem (toFun5 r)) := by
  have hr_lt : ∀ i : Fin 5, at5 r i.val < 5 := by
    rcases r with ⟨r0, r1, r2, r3, r4⟩
    simp only [isValidRep5, Bool.and_eq_true, Nat.ble_eq] at hr
    intro i; fin_cases i <;> simp [at5] <;> omega
  have hri : ∀ i : Fin 5, (toFun5 r i).val = at5 r i.val := fun i =>
    Nat.mod_eq_of_lt (hr_lt i)
  have hterm : ∀ i : Fin 5,
      Nat.land allOnesV
        (matvecMul991 (Nat.shiftLeft 1 (Nat.mul (linHash5 9 28 152 165 (cornerNb5 i.val (at5 r i.val))) 20))) =
      ones991 (closedNb (cornerNb i (toFun5 r i))) := by
    intro i
    rw [allOnesV_eq, ← hri i, ← linHash_toVec, toVec_cornerNb5,
        show linHash 9 28 152 165 (cornerNb i (toFun5 r i)) = h991 (cornerNb i (toFun5 r i)) from rfl,
        ← ones991_singleton, ones991_inter_closedNb (subset_refl _) (cornerNb_mem_verts i (toFun5 r i))]
    congr 1
    exact Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  have hsub : ∀ i : Fin 5, closedNb (cornerNb i (toFun5 r i)) ⊆ verts 5 6 := fun _ =>
    Finset.filter_subset _ _
  unfold orbitOnesU0
  dsimp only
  rw [nat_land_lor_distrib, nat_land_lor_distrib, nat_land_lor_distrib, nat_land_lor_distrib]
  have h0 : Nat.land allOnesV (matvecMul991 (Nat.shiftLeft 1 (Nat.mul (linHash5 9 28 152 165 (cornerNb5 0 r.1)) 20))) =
      ones991 (closedNb (cornerNb 0 (toFun5 r 0))) := hterm 0
  have h1 : Nat.land allOnesV (matvecMul991 (Nat.shiftLeft 1 (Nat.mul (linHash5 9 28 152 165 (cornerNb5 1 r.2.1)) 20))) =
      ones991 (closedNb (cornerNb 1 (toFun5 r 1))) := hterm 1
  have h2 : Nat.land allOnesV (matvecMul991 (Nat.shiftLeft 1 (Nat.mul (linHash5 9 28 152 165 (cornerNb5 2 r.2.2.1)) 20))) =
      ones991 (closedNb (cornerNb 2 (toFun5 r 2))) := hterm 2
  have h3 : Nat.land allOnesV (matvecMul991 (Nat.shiftLeft 1 (Nat.mul (linHash5 9 28 152 165 (cornerNb5 3 r.2.2.2.1)) 20))) =
      ones991 (closedNb (cornerNb 3 (toFun5 r 3))) := hterm 3
  have h4 : Nat.land allOnesV (matvecMul991 (Nat.shiftLeft 1 (Nat.mul (linHash5 9 28 152 165 (cornerNb5 4 r.2.2.2.2)) 20))) =
      ones991 (closedNb (cornerNb 4 (toFun5 r 4))) := hterm 4
  rw [h0, h1, h2, h3, h4]
  rw [ones991_lor (hsub 3) (hsub 4),
      ones991_lor (hsub 2) (Finset.union_subset (hsub 3) (hsub 4)),
      ones991_lor (hsub 1) (Finset.union_subset (hsub 2) (Finset.union_subset (hsub 3) (hsub 4))),
      ones991_lor (hsub 0) (Finset.union_subset (hsub 1) (Finset.union_subset (hsub 2) (Finset.union_subset (hsub 3) (hsub 4))))]
  rw [allOnesV_eq,
      ones991_sdiff_subset (Finset.union_subset (hsub 0) (Finset.union_subset (hsub 1) (Finset.union_subset (hsub 2) (Finset.union_subset (hsub 3) (hsub 4)))))]
  congr 1
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_union, closedNb, orbitRem, Finset.mem_filter,
    not_or, not_and]
  constructor
  · rintro ⟨hvV, hnot⟩
    refine ⟨hvV, fun i => ?_⟩
    fin_cases i
    · have := hnot.1 hvV; tauto
    · have := hnot.2.1 hvV; tauto
    · have := hnot.2.2.1 hvV; tauto
    · have := hnot.2.2.2.1 hvV; tauto
    · have := hnot.2.2.2.2 hvV; tauto
  · rintro ⟨hvV, hall⟩
    refine ⟨hvV, ?_, ?_, ?_, ?_, ?_⟩
    · intro _; have := hall 0; tauto
    · intro _; have := hall 1; tauto
    · intro _; have := hall 2; tauto
    · intro _; have := hall 3; tauto
    · intro _; have := hall 4; tauto

lemma stabOfRep_spec {r : ℕ × ℕ × ℕ × ℕ × ℕ} (hr : isValidRep5 r = true) :
    StabGroup (stabOfRep r) (orbitRem (toFun5 r)) (orbitRem (toFun5 r)) := by
  have hr_lt : ∀ i : Fin 5, at5 r i.val < 5 := by
    rcases r with ⟨r0, r1, r2, r3, r4⟩
    simp only [isValidRep5, Bool.and_eq_true, Nat.ble_eq] at hr
    intro i; fin_cases i <;> simp [at5] <;> omega
  have hri : ∀ i : Fin 5, (toFun5 r i).val = at5 r i.val := fun i =>
    Nat.mod_eq_of_lt (hr_lt i)
  let G : Subgroup (Equiv.Perm (Fin 5)) :=
    { carrier := {σ | ∀ i : Fin 5, σ (toFun5 r i) = toFun5 r (σ i)}
      mul_mem' := fun {σ τ} hσ hτ i => by
        change (σ * τ) (toFun5 r i) = toFun5 r ((σ * τ) i)
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hτ i, hσ (τ i)]
      one_mem' := fun i => rfl
      inv_mem' := fun {σ} hσ i => by
        change σ⁻¹ (toFun5 r i) = toFun5 r (σ⁻¹ i)
        have h : σ (toFun5 r (σ⁻¹ i)) = toFun5 r (σ (σ⁻¹ i)) := hσ (σ⁻¹ i)
        rw [show σ (σ⁻¹ i) = i from Equiv.apply_symm_apply σ i] at h
        have h2 := congrArg (fun x => σ⁻¹ x) h
        rw [show σ⁻¹ (σ (toFun5 r (σ⁻¹ i))) = toFun5 r (σ⁻¹ i) from Equiv.symm_apply_apply σ _] at h2
        exact h2.symm }
  have hconj_iff : ∀ p ∈ perms5, ∀ σ : Equiv.Perm (Fin 5),
      (∀ i : Fin 5, (σ i).val = at5 p i.val) →
      (Nat.beq (conjCode p r) (repCode r) = true ↔ σ ∈ G) := by
    intro p _ σ hσ
    rw [nat_beq_eq_true]
    let g : Fin 5 → Fin 5 := fun x => σ (toFun5 r (σ.symm x))
    have hcode_g : ∑ i : Fin 5, (g i).val * 5 ^ i.val = conjCode p r := by
      rw [← Equiv.sum_comp σ (fun i : Fin 5 => (g i).val * 5 ^ i.val)]
      have hterm : ∀ j : Fin 5, (g (σ j)).val * 5 ^ (σ j).val =
          at5 p (at5 r j.val) * pow5 (at5 p j.val) := by
        intro j
        have hgj : g (σ j) = σ (toFun5 r j) := by simp [g]
        rw [hgj, hσ (toFun5 r j), hri j, ← pow5_eq (σ j), hσ j]
      simp only [hterm, sum_fin5]
      rcases p with ⟨t0, t1, t2, t3, t4⟩
      rcases r with ⟨r0, r1, r2, r3, r4⟩
      simp [conjCode, at5]
      omega
    have hcode_r : ∑ i : Fin 5, (toFun5 r i).val * 5 ^ i.val = repCode r := by
      rw [sum_fin5]
      have h0 := hri 0; have h1 := hri 1; have h2 := hri 2; have h3 := hri 3; have h4 := hri 4
      rcases r with ⟨r0, r1, r2, r3, r4⟩
      simp only [at5] at h0 h1 h2 h3 h4
      rw [h0, h1, h2, h3, h4]
      simp [repCode]
      omega
    constructor
    · intro hceq
      have hgf : g = toFun5 r := base5_inj (hcode_g.trans (hceq.trans hcode_r.symm))
      intro i
      have hi := congrFun hgf (σ i)
      simpa [g] using hi
    · intro hσG
      rw [← hcode_g, ← hcode_r]
      congr 1; funext x
      have hx := hσG (σ.symm x)
      simp [g, hx]
  have hinv : ∀ σ ∈ G, (orbitRem (toFun5 r)).image (permVec σ) = orbitRem (toFun5 r) := by
    intro σ hσ
    ext x
    simp only [Finset.mem_image, orbitRem, Finset.mem_filter]
    constructor
    · rintro ⟨u, ⟨huV, huNot⟩, rfl⟩
      refine ⟨permVec_mem_verts σ huV, fun i => ?_⟩
      have hci : cornerNb i (toFun5 r i) = permVec σ (cornerNb (σ.symm i) (toFun5 r (σ.symm i))) := by
        rw [permVec_cornerNb, Equiv.apply_symm_apply, hσ (σ.symm i), Equiv.apply_symm_apply]
      rw [hci]
      refine ⟨fun heq => (huNot (σ.symm i)).1 (permVec_inj σ heq),
              fun hadj => (huNot (σ.symm i)).2 ((permVec_adj σ).mp hadj)⟩
    · rintro ⟨hxV, hxNot⟩
      refine ⟨permVec σ⁻¹ x, ⟨permVec_mem_verts σ⁻¹ hxV, fun i => ?_⟩, permVec_apply_inv σ x⟩
      have hci : permVec σ (cornerNb i (toFun5 r i)) = cornerNb (σ i) (toFun5 r (σ i)) := by
        rw [permVec_cornerNb, hσ i]
      refine ⟨fun heq => (hxNot (σ i)).1 (by rw [← hci, ← heq, permVec_apply_inv]),
              fun hadj => ?_⟩
      have h1 := (permVec_adj σ).mpr hadj
      rw [permVec_apply_inv, hci] at h1
      exact (hxNot (σ i)).2 h1
  refine ⟨G, fun σ hσ => ⟨hinv σ hσ, hinv σ hσ⟩, ?_, ?_⟩
  · intro p hp
    rcases List.mem_filter.mp hp with ⟨hp5, hbeq⟩
    have hpv : isValidPerm5 p = true := (List.all_eq_true.mp perms5_valid) p hp5
    obtain ⟨σ, hσ⟩ := perm_of_valid hpv
    exact ⟨hpv, σ, (hconj_iff p hp5 σ hσ).mp hbeq, hσ⟩
  · intro σ hσ
    obtain ⟨p, hp5, hval⟩ := perms5_complete σ
    exact ⟨p, List.mem_filter.mpr ⟨hp5, (hconj_iff p hp5 σ hval).mpr hσ⟩, hval⟩






/-! ## Section 6: Fast Pure-SWAR Verifier Core & Complete Soundness Proofs -/

def swarSubPos (a b : ℕ) : ℕ :=
  let d := Nat.sub (Nat.lor a HI_BITS) b
  let hi := Nat.land d HI_BITS
  Nat.land d (Nat.sub hi (Nat.shiftRight hi 19))

def checkDualFast (onesA maskA smallMaskU k y : ℕ) : Bool :=
  match Nat.beq (Nat.land y smallMaskU) y with
  | false => false
  | true =>
    let sy := Nat.mod y LANE_MOD
    match Nat.beq sy 0 with
    | true => false
    | false =>
      let cap := Nat.div (Nat.sub sy 1) k
      match Nat.ble HALF_LANE cap with
      | true => false
      | false =>
        let my := Nat.land (matvecMul991 y) maskA
        let bias := Nat.mul onesA (Nat.sub VAL_MASK_1 cap)
        Nat.beq (Nat.land (Nat.add my bias) HI_BITS) 0

structure PropPruneOut where
  onesA' : ℕ
  degA : ℕ

def propPruneA (onesU onesA : ℕ) : PropPruneOut :=
  let maskA := Nat.mul VAL_MASK_1 onesA
  let degA0 := Nat.land (matvecMul991 onesU) maskA
  let onesA' := Nat.shiftRight (Nat.land (Nat.add degA0 maskA) HI_BITS) 19
  let degA := Nat.land degA0 (Nat.mul VAL_MASK_1 onesA')
  ⟨onesA', degA⟩

inductive PropCovRes
  | dead
  | fixed (degU : ℕ)
  | forced (isUnitU : ℕ)

def propCheckCov (onesU onesA' : ℕ) : PropCovRes :=
  let maskU := Nat.mul VAL_MASK_1 onesU
  let degU := Nat.land (matvecMul991 onesA') maskU
  let hasCovU := Nat.shiftRight (Nat.land (Nat.add degU maskU) HI_BITS) 19
  match Nat.beq hasCovU onesU with
  | false => .dead
  | true =>
    let isUnitU := Nat.shiftRight (Nat.land (Nat.sub (Nat.mul (Nat.add HALF_LANE 1) onesU) degU) HI_BITS) 19
    match Nat.beq isUnitU 0 with
    | true => .fixed degU
    | false => .forced isUnitU

inductive PropForceRes
  | dead
  | next (onesU' onesA'' k' : ℕ)

def propCommitForced (onesU onesA' k isUnitU : ℕ) : PropForceRes :=
  let maskA' := Nat.mul VAL_MASK_1 onesA'
  let fHit := Nat.land (matvecMul991 isUnitU) maskA'
  let F := Nat.shiftRight (Nat.land (Nat.add fHit maskA') HI_BITS) 19
  let fcnt := Nat.mod F LANE_MOD
  match Nat.ble fcnt k with
  | false => .dead
  | true =>
    let mvF := matvecMul991 F
    let degF := Nat.land mvF (Nat.mul VAL_MASK_1 F)
    match Nat.beq degF F with
    | false => .dead
    | true =>
      let maskU := Nat.mul VAL_MASK_1 onesU
      let covU := Nat.shiftRight (Nat.land (Nat.add (Nat.land mvF maskU) maskU) HI_BITS) 19
      let covA := Nat.shiftRight (Nat.land (Nat.add (Nat.land mvF maskA') maskA') HI_BITS) 19
      .next (Nat.sub onesU covU) (Nat.sub onesA' covA) (Nat.sub k fcnt)

structure PropOut where
  onesU : ℕ
  onesA : ℕ
  k : ℕ
  degU : ℕ
  degA : ℕ

def parallelPropSWAR : ℕ → ℕ → ℕ → ℕ → Option PropOut
  | 0, onesU, onesA, k =>
    let degU := Nat.land (matvecMul991 onesA) (Nat.mul VAL_MASK_1 onesU)
    let degA := Nat.land (matvecMul991 onesU) (Nat.mul VAL_MASK_1 onesA)
    some ⟨onesU, onesA, k, degU, degA⟩
  | fuel + 1, onesU, onesA, k =>
    match Nat.beq onesU 0 with
    | true => some ⟨0, onesA, k, 0, 0⟩
    | false =>
      match Nat.beq k 0 with
      | true => none
      | false =>
        let pr := propPruneA onesU onesA
        match propCheckCov onesU pr.onesA' with
        | .dead => none
        | .fixed degU => some ⟨onesU, pr.onesA', k, degU, pr.degA⟩
        | .forced isUnitU =>
          match propCommitForced onesU pr.onesA' k isUnitU with
          | .dead => none
          | .next u' a' k' => parallelPropSWAR fuel u' a' k'

structure SwarSetup where
  maskU : ℕ
  maskA : ℕ
  lowU : ℕ
  lowA : ℕ
  addYConst : ℕ
  targetASh2 : ℕ
  biasU : ℕ

structure PdhgOut where
  yt : ℕ
  yNew : ℕ
  xNew : ℕ

structure YXState where
  y : ℕ
  x : ℕ

def swarSetupFast (onesU onesA degU degA : ℕ) : SwarSetup :=
  let maskU := Nat.mul VAL_MASK_1 onesU
  let maskA := Nat.mul VAL_MASK_1 onesA
  let lowU_ones := Nat.shiftRight (Nat.land (Nat.sub (Nat.mul (Nat.add HALF_LANE 8) onesU) degU) HI_BITS) 19
  let lowU := Nat.mul VAL_MASK_1 lowU_ones
  let lowA_ones := Nat.shiftRight (Nat.land (Nat.sub (Nat.mul (Nat.add HALF_LANE 8) onesA) degA) HI_BITS) 19
  let lowA := Nat.mul VAL_MASK_1 lowA_ones
  let biasU := Nat.mul 4096 onesU
  let one5 := Nat.mul 64 onesU
  let addYConst := Nat.add one5 (Nat.land one5 lowU)
  let mvBiasU := Nat.shiftLeft degA 12
  let targetA := Nat.land (Nat.shiftRight (Nat.add mvBiasU (Nat.mul 2048 onesA)) 2) MASK_SH2
  let targetASh2 := Nat.add targetA (Nat.land targetA lowA)
  ⟨maskU, maskA, lowU, lowA, addYConst, targetASh2, biasU⟩

def pdhgStep (maskU maskA lowU lowA addYConst targetASh2 biasU y x : ℕ) : PdhgOut :=
  let mtx := Nat.land (matvecMul991 x) maskU
  let mtx5 := Nat.land (Nat.shiftRight mtx 5) MASK_SH5
  let yt := swarSubPos (Nat.add y addYConst) (Nat.add mtx5 (Nat.land mtx5 lowU))
  let ybB := Nat.sub (Nat.add (Nat.shiftLeft yt 1) biasU) y
  let mybB := Nat.land (matvecMul991 ybB) maskA
  let myb2 := Nat.land (Nat.shiftRight mybB 2) MASK_SH2
  let xt := swarSubPos (Nat.add x (Nat.add myb2 (Nat.land myb2 lowA))) targetASh2
  let yNew := Nat.land (Nat.shiftRight (swarSubPos (Nat.mul 15 yt) (Nat.mul 7 y)) 3) MASK_SH3
  let xNew := Nat.land (Nat.shiftRight (swarSubPos (Nat.mul 15 xt) (Nat.mul 7 x)) 3) MASK_SH3
  ⟨yt, yNew, xNew⟩

def swarWarmLoop (maskU maskA lowU lowA addYConst targetASh2 biasU : ℕ) : ℕ → ℕ → ℕ → YXState
  | 0, y, x => ⟨y, x⟩
  | rem + 1, y, x =>
    let o := pdhgStep maskU maskA lowU lowA addYConst targetASh2 biasU y x
    swarWarmLoop maskU maskA lowU lowA addYConst targetASh2 biasU rem o.yNew o.xNew

def branchWarm (onesU' onesA' degU degA depth y x : ℕ) : YXState :=
  let su := swarSetupFast onesU' onesA' degU degA
  match Nat.beq depth 0 with
  | true =>
    let u192 := Nat.mul 192 onesU'
    let a192 := Nat.mul 192 onesA'
    swarWarmLoop su.maskU su.maskA su.lowU su.lowA su.addYConst su.targetASh2 su.biasU
      64 (Nat.add u192 (Nat.land u192 su.lowU)) (Nat.add a192 (Nat.land a192 su.lowA))
  | false =>
    swarWarmLoop su.maskU su.maskA su.lowU su.lowA su.addYConst su.targetASh2 su.biasU
      4 (Nat.land y su.maskU) (Nat.land x su.maskA)

def pickYChk (smallMaskU ya' y2 : ℕ) : ℕ :=
  match Nat.beq (Nat.land y2 smallMaskU) y2 with
  | true => y2
  | false => Nat.land (Nat.shiftRight ya' 3) MASK_SH3

def decayYa (t' ya' y2 : ℕ) : ℕ :=
  match Nat.ble t' 96 with
  | true => Nat.sub ya' y2
  | false => Nat.sub ya' (Nat.land (Nat.shiftRight ya' 3) MASK_SH3)

def swarLeafLoopAux (step : ℕ → ℕ → PdhgOut) (chk : ℕ → Bool) (smallMaskU : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | rem + 1, t, y, x, ya =>
    let o := step y x
    let t' := Nat.add t 1
    let ya' := Nat.add ya o.yt
    match Nat.beq (Nat.land t' 7) 0 with
    | true =>
      let y2 := Nat.land (Nat.shiftRight ya' 2) MASK_SH2
      match chk (pickYChk smallMaskU ya' y2) with
      | true => true
      | false =>
        swarLeafLoopAux step chk smallMaskU rem t' o.yNew o.xNew (decayYa t' ya' y2)
    | false =>
      swarLeafLoopAux step chk smallMaskU rem t' o.yNew o.xNew ya'

def swarLeafLoop (onesA maskU maskA lowU lowA addYConst targetASh2 biasU smallMaskU k : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  swarLeafLoopAux
    (pdhgStep maskU maskA lowU lowA addYConst targetASh2 biasU)
    (checkDualFast onesA maskA smallMaskU k)
    smallMaskU

structure VState where
  onesU : ℕ
  onesA : ℕ
  k : ℕ
  depth : ℕ
  stab : List (ℕ × ℕ × ℕ × ℕ × ℕ)
  y : ℕ
  x : ℕ

def branchStepAfterProp (onesU' onesA' k' degU degA depth : ℕ)
    (stab : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (y x a : ℕ) : Option (VState × VState) :=
  match Nat.ble 210 a with
  | true => none
  | false =>
    let va := unpackV a
    let hv := linHash5 9 28 152 165 va
    let bitA := Nat.shiftLeft 1 (Nat.mul hv 20)
    match Nat.beq (Nat.land onesA' bitA) 0 with
    | true => none
    | false =>
      match Nat.beq k' 0 with
      | true => none
      | false =>
        let yx := branchWarm onesU' onesA' degU degA depth y x
        let nbA := matvecMul991 bitA
        let stabL := stab.filter (fun p => Nat.beq (permHash p va) hv)
        let stL : VState :=
          ⟨Nat.sub onesU' (Nat.land onesU' nbA), Nat.sub onesA' (Nat.land onesA' nbA),
           Nat.sub k' 1, Nat.add depth 1, stabL, yx.y, yx.x⟩
        let orbOnes := stab.foldl
          (fun acc p => Nat.lor acc (Nat.shiftLeft 1 (Nat.mul (permHash p va) 20))) bitA
        let stR : VState :=
          ⟨onesU', Nat.sub onesA' (Nat.land onesA' orbOnes),
           k', Nat.add depth 1, stab, yx.y, yx.x⟩
        some (stL, stR)

def branchStep (st : VState) (a : ℕ) : Option (VState × VState) :=
  match parallelPropSWAR 20 st.onesU st.onesA st.k with
  | none => none
  | some po =>
    branchStepAfterProp po.onesU po.onesA po.k po.degU po.degA st.depth st.stab st.y st.x a

def stepDir (st : VState) (step : ℕ × Bool) : Option VState :=
  match branchStep st step.1 with
  | none => none
  | some (stL, stR) => if step.2 then some stL else some stR

def followPath : List (ℕ × Bool) → VState → Option VState
  | [], st => some st
  | s :: ss, st =>
    match stepDir st s with
    | none => none
    | some st' => followPath ss st'

def verifyLeafSWAR (onesU' onesA' k' degU degA y x : ℕ) : Bool :=
  let su := swarSetupFast onesU' onesA' degU degA
  let smallMaskU := Nat.mul R14_MASK_1 onesU'
  swarLeafLoop onesA' su.maskU su.maskA su.lowU su.lowA su.addYConst su.targetASh2 su.biasU
    smallMaskU k' 160 0 (Nat.land y su.maskU) (Nat.land x su.maskA) 0

def verifyNode : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, _, _, _, _, _, _ => none
  | fuel + 1, onesU, onesA, k, depth, stab, y, x, cert =>
    let tag := Nat.land cert 255
    let rest := Nat.shiftRight cert 8
    match parallelPropSWAR 20 onesU onesA k with
    | none =>
      match Nat.beq tag 253 with
      | true => some rest
      | false => none
    | some po =>
      match Nat.beq tag 254 with
      | true =>
        match Nat.beq depth 0 with
        | true => none
        | false =>
          match verifyLeafSWAR po.onesU po.onesA po.k po.degU po.degA y x with
          | true => some rest
          | false => none
      | false =>
        match branchStepAfterProp po.onesU po.onesA po.k po.degU po.degA depth stab y x tag with
        | none => none
        | some (stL, stR) =>
          match verifyNode fuel stL.onesU stL.onesA stL.k stL.depth stL.stab stL.y stL.x rest with
          | none => none
          | some rest1 =>
            verifyNode fuel stR.onesU stR.onesA stR.k stR.depth stR.stab stR.y stR.x rest1

def orbitInitState (r : ℕ × ℕ × ℕ × ℕ × ℕ) : VState :=
  let u0 := orbitOnesU0 r
  ⟨u0, u0, 17, 0, stabOfRep r, 0, 0⟩

def checkSubtree (r : ℕ × ℕ × ℕ × ℕ × ℕ) (p : List (ℕ × Bool)) (cert : ℕ) : Bool :=
  match followPath p (orbitInitState r) with
  | none => false
  | some st =>
    match verifyNode 40 st.onesU st.onesA st.k st.depth st.stab st.y st.x cert with
    | some 0 => true
    | _ => false

/-! ### Complete Soundness Proofs -/

lemma checkDualFast_eq (onesU onesA k y : ℕ) :
    checkDualFast onesA (Nat.mul VAL_MASK_1 onesA) (Nat.mul R14_MASK_1 onesU) k y =
    checkDualExactMul 20 14 9 28 152 165 LANE_MOD HALF_LANE HI_BITS onesU onesA k y := by
  unfold checkDualFast checkDualExactMul checkDualWithMy
  dsimp only
  have h1 : Nat.sub (Nat.shiftLeft 1 14) 1 = R14_MASK_1 := rfl
  have h2 : Nat.sub HALF_LANE 1 = VAL_MASK_1 := rfl
  have hm1 : Nat.mul R14_MASK_1 onesU = Nat.mul onesU R14_MASK_1 := by
    rw [nat_mul_eq, nat_mul_eq, Nat.mul_comm]
  have hm2 : Nat.mul VAL_MASK_1 onesA = Nat.mul onesA VAL_MASK_1 := by
    rw [nat_mul_eq, nat_mul_eq, Nat.mul_comm]
  rw [h1, h2, hm1, hm2, matvecMul991_eq]

theorem checkDualFast_sound {U A : Finset (Fin 5 → ℕ)} (hU : U ⊆ verts 5 6) (hA : A ⊆ verts 5 6)
    {k y : ℕ}
    (hchk : checkDualFast (ones991 A) (Nat.mul VAL_MASK_1 (ones991 A))
      (Nat.mul R14_MASK_1 (ones991 U)) k y = true) :
    NoSol U A k := by
  rw [checkDualFast_eq] at hchk
  have hhi : HI_BITS =
      Nat.shiftLeft (Nat.div (Nat.sub (Nat.shiftLeft 1 (20 * 991)) 1) (2 ^ 20 - 1)) (20 - 1) := by
    have h1 : (20 * 991 : ℕ) = 19820 := rfl
    have h2 : (2 ^ 20 - 1 : ℕ) = LANE_MOD := rfl
    have h3 : (20 - 1 : ℕ) = 19 := rfl
    rw [h1, h2, h3]
    unfold HI_BITS ONES_LANE ALL_BITS
    exact Eq.refl _
  exact checkDualExactMul_sound (W := 20) (R := 14) (N := 991)
    (laneMod := LANE_MOD) (halfLane := HALF_LANE) (hiBits := HI_BITS)
    (by decide) (by decide) (by decide) (by decide) (by decide) hhi
    linHash_991_injOn (fun e he => linHash_991_lt he) hU hA hchk

lemma swarLeafLoopAux_sound (step : ℕ → ℕ → PdhgOut) (chk : ℕ → Bool) (smallMaskU : ℕ) :
    ∀ rem t y x ya,
      swarLeafLoopAux step chk smallMaskU rem t y x ya = true → ∃ yc, chk yc = true := by
  intro rem
  induction rem with
  | zero => intro t y x ya h; exact Bool.noConfusion h
  | succ rem ih =>
    intro t y x ya h
    rw [swarLeafLoopAux] at h
    dsimp only at h
    cases hmod : Nat.beq (Nat.land (Nat.add t 1) 7) 0
    · rw [hmod] at h; exact ih _ _ _ _ h
    · rw [hmod] at h; dsimp only at h
      cases hchk : chk (pickYChk smallMaskU (Nat.add ya (step y x).yt)
          (Nat.land (Nat.shiftRight (Nat.add ya (step y x).yt) 2) MASK_SH2))
      · rw [hchk] at h; exact ih _ _ _ _ h
      · exact ⟨_, hchk⟩

lemma verifyLeafSWAR_sound {U A : Finset (Fin 5 → ℕ)} (hU : U ⊆ verts 5 6) (hA : A ⊆ verts 5 6)
    {k degU degA y x : ℕ}
    (h : verifyLeafSWAR (ones991 U) (ones991 A) k degU degA y x = true) :
    NoSol U A k := by
  unfold verifyLeafSWAR swarLeafLoop at h
  dsimp only at h
  obtain ⟨yc, hyc⟩ := swarLeafLoopAux_sound _ _ _ 160 0 _ _ 0 h
  have hmaskA : (swarSetupFast (ones991 U) (ones991 A) degU degA).maskA =
      Nat.mul VAL_MASK_1 (ones991 A) := rfl
  rw [hmaskA] at hyc
  exact checkDualFast_sound hU hA hyc

lemma land_matvec_mask_spec {S X : Finset (Fin 5 → ℕ)} (hS : S ⊆ verts 5 6) (hX : X ⊆ verts 5 6) :
    let z := Nat.land (matvecMul991 (ones991 S)) (Nat.mul VAL_MASK_1 (ones991 X))
    (∀ j, lane 20 z j < HALF_LANE) ∧
    (∀ j, (¬ ∃ v ∈ X, h991 v = j) → lane 20 z j = 0) ∧
    (∀ v ∈ X, lane 20 z (h991 v) = (S.filter (fun u => u = v ∨ adj 5 6 u v)).card) := by
  have hlt := matvecMul_ones991_lt hS
  have hm : Nat.mul VAL_MASK_1 (ones991 X) = Nat.mul (ones991 X) VAL_MASK_1 := by
    rw [nat_mul_eq, nat_mul_eq, Nat.mul_comm]
  have hlane : ∀ j, lane 20 (Nat.land (matvecMul991 (ones991 S)) (Nat.mul VAL_MASK_1 (ones991 X))) j =
      if ∃ v ∈ X, h991 v = j then lane 20 (matvecMul991 (ones991 S)) j else 0 := fun j => by
    rw [hm]; exact lane_land_valMask (W := 20) linHash_991_injOn hX hlt j
  refine ⟨fun j => ?_, fun j hnot => ?_, fun v hvX => ?_⟩
  · rw [hlane j]; split_ifs
    · exact hlt j
    · decide
  · rw [hlane j, if_neg hnot]
  · rw [hlane (h991 v), if_pos ⟨v, hvX, rfl⟩, lane_matvecMul_ones991 hS (hX hvX)]

def filtPosNb (X S : Finset (Fin 5 → ℕ)) : Finset (Fin 5 → ℕ) :=
  X.filter (fun v => 0 < (S.filter (fun u => u = v ∨ adj 5 6 u v)).card)

def filtLeOneNb (X S : Finset (Fin 5 → ℕ)) : Finset (Fin 5 → ℕ) :=
  X.filter (fun v => (S.filter (fun u => u = v ∨ adj 5 6 u v)).card ≤ 1)

lemma filtPosNb_subset (X S : Finset (Fin 5 → ℕ)) : filtPosNb X S ⊆ X :=
  Finset.filter_subset _ _

lemma filtLeOneNb_subset (X S : Finset (Fin 5 → ℕ)) : filtLeOneNb X S ⊆ X :=
  Finset.filter_subset _ _

lemma image_permVec_filter_nb (σ : Equiv.Perm (Fin 5)) {X S : Finset (Fin 5 → ℕ)}
    (hX : X.image (permVec σ) = X) (hS : S.image (permVec σ) = S) (P : ℕ → Prop) [DecidablePred P] :
    (X.filter (fun v => P (S.filter (fun u => u = v ∨ adj 5 6 u v)).card)).image (permVec σ) =
    X.filter (fun v => P (S.filter (fun u => u = v ∨ adj 5 6 u v)).card) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hxX, hxP⟩, rfl⟩
    refine ⟨(mem_image_permVec_iff σ hX x).mpr hxX, ?_⟩
    rwa [closedNb_card_permVec σ hS x]
  · rintro ⟨hyX, hyP⟩
    have hxX : permVec σ⁻¹ y ∈ X := by
      have h1 := mem_image_permVec_iff σ hX (permVec σ⁻¹ y)
      rw [permVec_apply_inv] at h1
      exact h1.mp hyX
    refine ⟨permVec σ⁻¹ y, ⟨hxX, ?_⟩, permVec_apply_inv σ y⟩
    have hc := closedNb_card_permVec σ hS (permVec σ⁻¹ y)
    rw [permVec_apply_inv] at hc
    rwa [← hc]

lemma swar_pos_nb {S X : Finset (Fin 5 → ℕ)} (hS : S ⊆ verts 5 6) (hX : X ⊆ verts 5 6) :
    Nat.shiftRight (Nat.land (Nat.add
      (Nat.land (matvecMul991 (ones991 S)) (Nat.mul VAL_MASK_1 (ones991 X)))
      (Nat.mul VAL_MASK_1 (ones991 X))) HI_BITS) 19 =
    ones991 (filtPosNb X S) := by
  obtain ⟨hlt, hsupp, hval⟩ := land_matvec_mask_spec hS hX
  have hm : Nat.mul VAL_MASK_1 (ones991 X) = Nat.mul (ones991 X) VAL_MASK_1 := by
    rw [nat_mul_eq, nat_mul_eq, Nat.mul_comm]
  have h1 := swar_pos_mask hX hlt hsupp
  rw [← hm] at h1
  rw [h1]
  congr 1; ext v; simp only [filtPosNb, Finset.mem_filter]
  constructor <;> rintro ⟨hvX, hp⟩
  · exact ⟨hvX, by rwa [← hval v hvX]⟩
  · exact ⟨hvX, by rwa [hval v hvX]⟩

lemma propPruneA_spec {U A : Finset (Fin 5 → ℕ)} (hU : U ⊆ verts 5 6) (hA : A ⊆ verts 5 6)
    {stab : List (ℕ × ℕ × ℕ × ℕ × ℕ)} (hStab : StabGroup stab U A) :
    filtPosNb A U ⊆ verts 5 6 ∧
    (propPruneA (ones991 U) (ones991 A)).onesA' = ones991 (filtPosNb A U) ∧
    StabGroup stab U (filtPosNb A U) ∧
    (∀ k, NoSol U (filtPosNb A U) k → NoSol U A k) := by
  have hA'_sub : filtPosNb A U ⊆ verts 5 6 := (filtPosNb_subset A U).trans hA
  refine ⟨hA'_sub, ?_, ?_, ?_⟩
  · unfold propPruneA
    dsimp only
    exact swar_pos_nb hU hA
  · rcases hStab with ⟨G, hGinv, hGp, hGs⟩
    exact ⟨G, fun σ hσ => ⟨(hGinv σ hσ).1,
      image_permVec_filter_nb σ (hGinv σ hσ).2 (hGinv σ hσ).1 (fun n => 0 < n)⟩, hGp, hGs⟩
  · intro k hns S hSA hSind hSdom
    let S' := S ∩ filtPosNb A U
    have hS'_sub : S' ⊆ filtPosNb A U := Finset.inter_subset_right
    have hS'_ind : IsIndep 5 6 S' := fun x hx y hy =>
      hSind x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1
    have hS'_dom : ∀ u ∈ U, ∃ v ∈ S', u = v ∨ adj 5 6 u v := by
      intro u huU
      obtain ⟨v, hvS, huv⟩ := hSdom u huU
      have hvA' : v ∈ filtPosNb A U := Finset.mem_filter.mpr ⟨hSA hvS,
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huU, huv⟩⟩⟩
      exact ⟨v, Finset.mem_inter.mpr ⟨hvS, hvA'⟩, huv⟩
    exact lt_of_lt_of_le (hns S' hS'_sub hS'_ind hS'_dom) (Finset.card_le_card Finset.inter_subset_left)

lemma propCheckCov_spec {U A' : Finset (Fin 5 → ℕ)} (hU : U ⊆ verts 5 6) (hA' : A' ⊆ verts 5 6) :
    match propCheckCov (ones991 U) (ones991 A') with
    | .dead => ∀ k, NoSol U A' k
    | .fixed _ => True
    | .forced isUnitU => isUnitU = ones991 (filtLeOneNb U A') := by
  obtain ⟨hdegU_lt, hdegU_supp, hdegU_val⟩ := land_matvec_mask_spec hA' hU
  have hcovU0_sub : filtPosNb U A' ⊆ verts 5 6 := (filtPosNb_subset U A').trans hU
  have hhasCov := swar_pos_nb hA' hU
  unfold propCheckCov
  dsimp only
  rw [hhasCov]
  cases hcov : Nat.beq (ones991 (filtPosNb U A')) (ones991 U)
  · dsimp only
    intro k S hSA' _ hSdom
    exfalso
    have hne_set : filtPosNb U A' ≠ U := fun heq => by rw [heq] at hcov; simp at hcov
    have hex : ∃ u ∈ U, u ∉ filtPosNb U A' := by
      by_contra hall; push Not at hall
      exact hne_set (Finset.Subset.antisymm (filtPosNb_subset U A') hall)
    rcases hex with ⟨u, huU, hunot⟩
    obtain ⟨v, hvS, huv⟩ := hSdom u huU
    have hvcov : v = u ∨ adj 5 6 v u := by
      rcases huv with rfl | hadj
      · exact Or.inl rfl
      · exact Or.inr (adj_symm hadj)
    exact hunot (Finset.mem_filter.mpr ⟨huU,
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hSA' hvS, hvcov⟩⟩⟩)
  · dsimp only
    have hcov_eq : filtPosNb U A' = U := ones991_inj hcovU0_sub hU ((nat_beq_eq_true _ _).mp hcov)
    have hdegU_pos : ∀ u ∈ U,
        1 ≤ lane 20 (Nat.land (matvecMul991 (ones991 A')) (Nat.mul VAL_MASK_1 (ones991 U))) (h991 u) ∧
        lane 20 (Nat.land (matvecMul991 (ones991 A')) (Nat.mul VAL_MASK_1 (ones991 U))) (h991 u) ≤ HALF_LANE := by
      intro u huU
      have hpos := (Finset.mem_filter.mp (hcov_eq ▸ huU)).2
      rw [← hdegU_val u huU] at hpos
      exact ⟨hpos, le_of_lt (hdegU_lt (h991 u))⟩
    have hisUnit : Nat.shiftRight (Nat.land (Nat.sub (Nat.mul (Nat.add HALF_LANE 1) (ones991 U))
        (Nat.land (matvecMul991 (ones991 A')) (Nat.mul VAL_MASK_1 (ones991 U)))) HI_BITS) 19 =
        ones991 (filtLeOneNb U A') := by
      have hm : Nat.mul (Nat.add HALF_LANE 1) (ones991 U) = Nat.mul (ones991 U) (Nat.add HALF_LANE 1) := by
        rw [nat_mul_eq, nat_mul_eq, Nat.mul_comm]
      rw [hm, swar_le_one_mask hU hdegU_pos hdegU_supp]
      congr 1; ext u; simp only [filtLeOneNb, Finset.mem_filter]
      constructor <;> rintro ⟨huU, hle⟩
      · exact ⟨huU, by rwa [← hdegU_val u huU]⟩
      · exact ⟨huU, by rwa [hdegU_val u huU]⟩
    rw [hisUnit]
    cases Nat.beq (ones991 (filtLeOneNb U A')) 0 <;> trivial

lemma propCommitForced_spec {U A' : Finset (Fin 5 → ℕ)} (hU : U ⊆ verts 5 6) (hA' : A' ⊆ verts 5 6)
    {k : ℕ} {stab : List (ℕ × ℕ × ℕ × ℕ × ℕ)} (hStab : StabGroup stab U A') :
    match propCommitForced (ones991 U) (ones991 A') k (ones991 (filtLeOneNb U A')) with
    | .dead => NoSol U A' k
    | .next u' a' k' =>
      ∃ U'' A'' : Finset (Fin 5 → ℕ),
        U'' ⊆ verts 5 6 ∧ A'' ⊆ verts 5 6 ∧
        u' = ones991 U'' ∧ a' = ones991 A'' ∧
        StabGroup stab U'' A'' ∧
        (NoSol U'' A'' k' → NoSol U A' k) := by
  have hunitU_sub : filtLeOneNb U A' ⊆ verts 5 6 := (filtLeOneNb_subset U A').trans hU
  have hF_subA' : filtPosNb A' (filtLeOneNb U A') ⊆ A' := filtPosNb_subset _ _
  have hF_sub : filtPosNb A' (filtLeOneNb U A') ⊆ verts 5 6 := hF_subA'.trans hA'
  have hF_eq := swar_pos_nb hunitU_sub hA'
  have hF_forced : ∀ S : Finset (Fin 5 → ℕ), S ⊆ A' →
      (∀ u ∈ U, ∃ v ∈ S, u = v ∨ adj 5 6 u v) → filtPosNb A' (filtLeOneNb U A') ⊆ S := by
    intro S hSA' hSdom a haF
    have haA' := (Finset.mem_filter.mp haF).1
    obtain ⟨u, huFilt⟩ := Finset.card_pos.mp (Finset.mem_filter.mp haF).2
    have huUnit := (Finset.mem_filter.mp huFilt).1
    have hua := (Finset.mem_filter.mp huFilt).2
    have huU := (Finset.mem_filter.mp huUnit).1
    have hle1 := (Finset.mem_filter.mp huUnit).2
    obtain ⟨v, hvS, huv⟩ := hSdom u huU
    have ha_mem : a ∈ A'.filter (fun x => x = u ∨ adj 5 6 x u) := by
      refine Finset.mem_filter.mpr ⟨haA', ?_⟩
      rcases hua with rfl | hadj
      · exact Or.inl rfl
      · exact Or.inr (adj_symm hadj)
    have hv_mem : v ∈ A'.filter (fun x => x = u ∨ adj 5 6 x u) := by
      refine Finset.mem_filter.mpr ⟨hSA' hvS, ?_⟩
      rcases huv with rfl | hadj
      · exact Or.inl rfl
      · exact Or.inr (adj_symm hadj)
    have hav : a = v := Finset.card_le_one.mp hle1 a ha_mem v hv_mem
    exact hav ▸ hvS
  unfold propCommitForced
  dsimp only
  rw [hF_eq, ones991_card_mod hF_sub]
  cases hble : Nat.ble (filtPosNb A' (filtLeOneNb U A')).card k
  · dsimp only
    intro S hSA' _ hSdom
    have hcard_le := Finset.card_le_card (hF_forced S hSA' hSdom)
    have hgt : k < (filtPosNb A' (filtLeOneNb U A')).card := by
      by_contra hle; push Not at hle
      have := Nat.ble_eq.mpr hle
      rw [this] at hble; exact Bool.noConfusion hble
    omega
  · dsimp only
    have hF_le_k : (filtPosNb A' (filtLeOneNb U A')).card ≤ k := Nat.ble_eq.mp hble
    obtain ⟨_, hdegF_supp, hdegF_val⟩ := land_matvec_mask_spec hF_sub hF_sub
    cases hindF : Nat.beq
        (Nat.land (matvecMul991 (ones991 (filtPosNb A' (filtLeOneNb U A'))))
          (Nat.mul VAL_MASK_1 (ones991 (filtPosNb A' (filtLeOneNb U A')))))
        (ones991 (filtPosNb A' (filtLeOneNb U A')))
    · dsimp only
      intro S hSA' hSind hSdom
      exfalso
      have hFsubS := hF_forced S hSA' hSdom
      have hdegF_eq :
          Nat.land (matvecMul991 (ones991 (filtPosNb A' (filtLeOneNb U A'))))
            (Nat.mul VAL_MASK_1 (ones991 (filtPosNb A' (filtLeOneNb U A')))) =
          ones991 (filtPosNb A' (filtLeOneNb U A')) := by
        apply Nat.eq_of_testBit_eq
        intro t
        have ht : t = 20 * (t / 20) + t % 20 := (Nat.div_add_mod t 20).symm
        have hmlt : t % 20 < 20 := Nat.mod_lt t (by decide)
        conv_lhs => rw [ht]
        conv_rhs => rw [ht]
        rw [← testBit_lane 20 _ (t / 20) (t % 20) hmlt,
            ← testBit_lane 20 _ (t / 20) (t % 20) hmlt]
        congr 1
        rw [lane_ones991 hF_sub]
        by_cases hex : ∃ a ∈ filtPosNb A' (filtLeOneNb U A'), h991 a = t / 20
        · rcases hex with ⟨a, haF, ha_eq⟩
          rw [← ha_eq, if_pos ⟨a, haF, rfl⟩, hdegF_val a haF]
          have hfilt_eq : (filtPosNb A' (filtLeOneNb U A')).filter (fun u => u = a ∨ adj 5 6 u a) = {a} := by
            ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨huF, rfl | hadj⟩
              · rfl
              · exact absurd hadj (hSind u (hFsubS huF) a (hFsubS haF))
            · rintro rfl; exact ⟨haF, Or.inl rfl⟩
          rw [hfilt_eq, Finset.card_singleton]
        · rw [if_neg hex, hdegF_supp (t / 20) hex]
      rw [hdegF_eq] at hindF; simp at hindF
    · dsimp only
      have hcovU_eq := swar_pos_nb hF_sub hU
      have hcovA_eq := swar_pos_nb hF_sub hA'
      rw [hcovU_eq, hcovA_eq,
          ones991_sdiff_subset (filtPosNb_subset U _),
          ones991_sdiff_subset (filtPosNb_subset A' _)]
      refine ⟨U \ filtPosNb U (filtPosNb A' (filtLeOneNb U A')),
              A' \ filtPosNb A' (filtPosNb A' (filtLeOneNb U A')),
              Finset.sdiff_subset.trans hU,
              Finset.sdiff_subset.trans hA',
              rfl, rfl, ?_, ?_⟩
      · rcases hStab with ⟨G, hGinv, hGp, hGs⟩
        refine ⟨G, fun σ hσ => ?_, hGp, hGs⟩
        have hUinv := (hGinv σ hσ).1
        have hAinv := (hGinv σ hσ).2
        have hUnitInv : (filtLeOneNb U A').image (permVec σ) = filtLeOneNb U A' :=
          image_permVec_filter_nb σ hUinv hAinv (fun n => n ≤ 1)
        have hFinv : (filtPosNb A' (filtLeOneNb U A')).image (permVec σ) =
            filtPosNb A' (filtLeOneNb U A') :=
          image_permVec_filter_nb σ hAinv hUnitInv (fun n => 0 < n)
        have hCovUInv : (filtPosNb U (filtPosNb A' (filtLeOneNb U A'))).image (permVec σ) =
            filtPosNb U (filtPosNb A' (filtLeOneNb U A')) :=
          image_permVec_filter_nb σ hUinv hFinv (fun n => 0 < n)
        have hCovAInv : (filtPosNb A' (filtPosNb A' (filtLeOneNb U A'))).image (permVec σ) =
            filtPosNb A' (filtPosNb A' (filtLeOneNb U A')) :=
          image_permVec_filter_nb σ hAinv hFinv (fun n => 0 < n)
        rw [image_permVec_sdiff, image_permVec_sdiff, hUinv, hAinv, hCovUInv, hCovAInv]
        exact ⟨rfl, rfl⟩
      · intro hns S hSA' hSind hSdom
        have hFsubS := hF_forced S hSA' hSdom
        let S' := S \ filtPosNb A' (filtLeOneNb U A')
        have hS'_sub : S' ⊆ A' \ filtPosNb A' (filtPosNb A' (filtLeOneNb U A')) := by
          intro w hw
          have hwS := (Finset.mem_sdiff.mp hw).1
          have hwNotF := (Finset.mem_sdiff.mp hw).2
          refine Finset.mem_sdiff.mpr ⟨hSA' hwS, ?_⟩
          intro hwCov
          obtain ⟨a, haFilt⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hwCov).2
          have haF := (Finset.mem_filter.mp haFilt).1
          rcases (Finset.mem_filter.mp haFilt).2 with rfl | hadj
          · exact hwNotF haF
          · exact hSind a (hFsubS haF) w hwS hadj
        have hS'_ind : IsIndep 5 6 S' := fun x hx y hy =>
          hSind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
        have hS'_dom : ∀ u ∈ U \ filtPosNb U (filtPosNb A' (filtLeOneNb U A')),
            ∃ w ∈ S', u = w ∨ adj 5 6 u w := by
          intro u hu
          have huU := (Finset.mem_sdiff.mp hu).1
          have huNotC := (Finset.mem_sdiff.mp hu).2
          obtain ⟨w, hwS, huw⟩ := hSdom u huU
          have hwNotF : w ∉ filtPosNb A' (filtLeOneNb U A') := by
            intro hwF
            have hwu : w = u ∨ adj 5 6 w u := by
              rcases huw with rfl | hadj
              · exact Or.inl rfl
              · exact Or.inr (adj_symm hadj)
            exact huNotC (Finset.mem_filter.mpr ⟨huU,
              Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwF, hwu⟩⟩⟩)
          exact ⟨w, Finset.mem_sdiff.mpr ⟨hwS, hwNotF⟩, huw⟩
        have hlt := hns S' hS'_sub hS'_ind hS'_dom
        have hcard_eq : S'.card + (filtPosNb A' (filtLeOneNb U A')).card = S.card :=
          Finset.card_sdiff_add_card_eq_card hFsubS
        rw [nat_sub_eq] at hlt
        omega

theorem parallelPropSWAR_sound :
    ∀ fuel (U A : Finset (Fin 5 → ℕ)) (k : ℕ) (stab : List (ℕ × ℕ × ℕ × ℕ × ℕ)),
      U ⊆ verts 5 6 → A ⊆ verts 5 6 → StabGroup stab U A →
      match parallelPropSWAR fuel (ones991 U) (ones991 A) k with
      | none => NoSol U A k
      | some po =>
        ∃ U' A' : Finset (Fin 5 → ℕ),
          U' ⊆ verts 5 6 ∧ A' ⊆ verts 5 6 ∧
          po.onesU = ones991 U' ∧ po.onesA = ones991 A' ∧
          StabGroup stab U' A' ∧
          (NoSol U' A' po.k → NoSol U A k)
  | 0, U, A, k, stab, hU, hA, hStab =>
    ⟨U, A, hU, hA, rfl, rfl, hStab, id⟩
  | fuel + 1, U, A, k, stab, hU, hA, hStab => by
    rw [parallelPropSWAR]
    cases hU0 : Nat.beq (ones991 U) 0
    · dsimp -zeta only
      have hUne : U.Nonempty :=
        nonempty_of_onesOf_ne_zero (W := 20) (c0 := 9) (c1 := 28) (c2 := 152) (c3 := 165) (fun h => by
          unfold ones991 at hU0; rw [h] at hU0; exact Bool.noConfusion hU0)
      cases hk0 : Nat.beq k 0
      · dsimp -zeta only
        obtain ⟨hA'_sub, honesA', hStabA', hnsA'⟩ := propPruneA_spec hU hA hStab
        generalize hpr_def : propPruneA (ones991 U) (ones991 A) = pr
        rw [hpr_def] at honesA'
        dsimp only
        rw [honesA']
        have hcovSpec := propCheckCov_spec hU hA'_sub
        cases hcov : propCheckCov (ones991 U) (ones991 (filtPosNb A U))
        · rw [hcov] at hcovSpec; dsimp only at hcovSpec ⊢
          exact hnsA' k (hcovSpec k)
        · dsimp only
          exact ⟨U, filtPosNb A U, hU, hA'_sub, rfl, rfl, hStabA', hnsA' k⟩
        · rw [hcov] at hcovSpec; dsimp only at hcovSpec ⊢
          rename_i isUnitU
          rw [hcovSpec]
          have hforceSpec := propCommitForced_spec hU hA'_sub (k := k) hStabA'
          cases hf : propCommitForced (ones991 U) (ones991 (filtPosNb A U)) k (ones991 (filtLeOneNb U (filtPosNb A U)))
          · rw [hf] at hforceSpec; dsimp only at hforceSpec ⊢
            exact hnsA' k hforceSpec
          · rw [hf] at hforceSpec; dsimp only at hforceSpec ⊢
            rename_i u' a' k'
            rcases hforceSpec with ⟨U'', A'', hU''s, hA''s, hu'', ha'', hStab'', hns''⟩
            rw [hu'', ha'']
            have hrec := parallelPropSWAR_sound fuel U'' A'' k' stab hU''s hA''s hStab''
            cases hp : parallelPropSWAR fuel (ones991 U'') (ones991 A'') k'
            · rw [hp] at hrec; exact hnsA' k (hns'' hrec)
            · rw [hp] at hrec
              rcases hrec with ⟨U3, A3, hU3, hA3, hu3, ha3, hStab3, hns3⟩
              exact ⟨U3, A3, hU3, hA3, hu3, ha3, hStab3, fun h => hnsA' k (hns'' (hns3 h))⟩
      · dsimp -zeta only
        have hk_eq : k = 0 := (nat_beq_eq_true _ _).mp hk0
        subst hk_eq
        exact noSol_zero hUne
    · dsimp -zeta only
      have hU_eq : U = ∅ := by
        apply ones991_inj hU (Finset.empty_subset _)
        exact ((nat_beq_eq_true _ _).mp hU0).trans (by simp [ones991, onesOf])
      subst hU_eq
      exact ⟨∅, A, Finset.empty_subset _, hA, by simp [ones991, onesOf], rfl, hStab, id⟩

def StateNoSol (st : VState) : Prop :=
  ∀ U A : Finset (Fin 5 → ℕ),
    U ⊆ verts 5 6 → A ⊆ verts 5 6 →
    st.onesU = ones991 U → st.onesA = ones991 A →
    StabGroup st.stab U A → NoSol U A st.k

lemma foldl_lor_orb_ones991 {v : ℕ × ℕ × ℕ × ℕ × ℕ} (hv : toVec v ∈ verts 5 6)
    (G : Subgroup (Equiv.Perm (Fin 5)))
    (l : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (hl : ∀ p ∈ l, ∃ σ ∈ G, ∀ i : Fin 5, (σ i).val = at5 p i.val) :
    ∀ (S : Finset (Fin 5 → ℕ)), S ⊆ verts 5 6 →
      ∃ T : Finset (Fin 5 → ℕ),
        T ⊆ verts 5 6 ∧
        (∀ x, x ∈ T ↔ x ∈ S ∨ ∃ p ∈ l, ∃ σ ∈ G, (∀ i : Fin 5, (σ i).val = at5 p i.val) ∧ x = permVec σ (toVec v)) ∧
        l.foldl (fun acc p => Nat.lor acc (Nat.shiftLeft 1 (Nat.mul (permHash p v) 20))) (ones991 S) = ones991 T := by
  induction l with
  | nil =>
    intro S hS
    exact ⟨S, hS, fun x => by simp, rfl⟩
  | cons p ps ih =>
    intro S hS
    obtain ⟨σ, hσG, hσval⟩ := hl p List.mem_cons_self
    have hps : ∀ q ∈ ps, ∃ τ ∈ G, ∀ i : Fin 5, (τ i).val = at5 q i.val :=
      fun q hq => hl q (List.mem_cons_of_mem p hq)
    have hstep : Nat.lor (ones991 S) (Nat.shiftLeft 1 (Nat.mul (permHash p v) 20)) =
        ones991 (S ∪ {permVec σ (toVec v)}) := by
      rw [permHash_eq hσval v, ← ones991_singleton,
          ones991_lor hS (Finset.singleton_subset_iff.mpr (permVec_mem_verts σ hv))]
    simp only [List.foldl_cons]
    rw [hstep]
    obtain ⟨T, hTsub, hTmem, hTeq⟩ :=
      ih hps (S ∪ {permVec σ (toVec v)}) (Finset.union_subset hS (Finset.singleton_subset_iff.mpr (permVec_mem_verts σ hv)))
    refine ⟨T, hTsub, fun x => ?_, hTeq⟩
    rw [hTmem x, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ((hxS | rfl) | ⟨q, hqps, τ, hτG, hτval, rfl⟩)
      · exact Or.inl hxS
      · exact Or.inr ⟨p, List.mem_cons_self, σ, hσG, hσval, rfl⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem p hqps, τ, hτG, hτval, rfl⟩
    · rintro (hxS | ⟨q, hq, τ, hτG, hτval, rfl⟩)
      · exact Or.inl (Or.inl hxS)
      · rcases List.mem_cons.mp hq with rfl | hqps
        · have hστ : τ = σ := by
            ext i; exact (hτval i).trans (hσval i).symm
          subst hστ
          exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨q, hqps, τ, hτG, hτval, rfl⟩

lemma branchStepAfterProp_sound
    {U A : Finset (Fin 5 → ℕ)} (hU : U ⊆ verts 5 6) (hA : A ⊆ verts 5 6)
    {k degU degA depth y x a : ℕ} {stab : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hStab : StabGroup stab U A)
    {stL stR : VState}
    (hbr : branchStepAfterProp (ones991 U) (ones991 A) k degU degA depth stab y x a = some (stL, stR))
    (hL : StateNoSol stL) (hR : StateNoSol stR) :
    NoSol U A k := by
  unfold branchStepAfterProp at hbr
  cases ha210 : Nat.ble 210 a
  · rw [ha210] at hbr; dsimp -zeta only at hbr
    have ha_lt : a < 210 := by
      by_contra hge; push Not at hge
      have := Nat.ble_eq.mpr hge
      rw [this] at ha210; exact Bool.noConfusion ha210
    set va := unpackV a
    set v := toVec va
    have hvV : v ∈ verts 5 6 := unpackV_mem_verts ha_lt
    have hv_hash : linHash5 9 28 152 165 va = h991 v := (linHash_toVec 9 28 152 165 va).symm
    have hbitA : Nat.shiftLeft 1 (Nat.mul (linHash5 9 28 152 165 va) 20) = ones991 {v} := by
      rw [hv_hash, ones991_singleton]
    dsimp only at hbr
    cases hmemA : Nat.beq (Nat.land (ones991 A) (Nat.shiftLeft 1 (Nat.mul (linHash5 9 28 152 165 va) 20))) 0
    · rw [hmemA] at hbr; dsimp -zeta only at hbr
      cases hk0 : Nat.beq k 0
      · rw [hk0] at hbr; dsimp -zeta only at hbr
        have hk_pos : 1 ≤ k := by
          by_contra h0
          have hk_eq : k = 0 := by omega
          rw [hk_eq] at hk0; exact Bool.noConfusion hk0
        injection hbr with hpair
        have hstL_eq : stL = _ := (Prod.mk.inj hpair).1.symm
        have hstR_eq : stR = _ := (Prod.mk.inj hpair).2.symm
        rcases hStab with ⟨G, hGinv, hGp, hGs⟩
        have hU_nb : Nat.sub (ones991 U) (Nat.land (ones991 U) (matvecMul991 (ones991 {v}))) =
            ones991 (U \ closedNb v) := by
          rw [ones991_inter_closedNb hU hvV, ones991_sdiff_subset Finset.inter_subset_left]
          congr 1; ext w; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
        have hA_nb : Nat.sub (ones991 A) (Nat.land (ones991 A) (matvecMul991 (ones991 {v}))) =
            ones991 (A \ closedNb v) := by
          rw [ones991_inter_closedNb hA hvV, ones991_sdiff_subset Finset.inter_subset_left]
          congr 1; ext w; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
        let G_L : Subgroup (Equiv.Perm (Fin 5)) :=
          { carrier := {σ | σ ∈ G ∧ permVec σ v = v}
            mul_mem' := fun {σ τ} hσ hτ =>
              ⟨G.mul_mem hσ.1 hτ.1, by rw [permVec_mul, hτ.2, hσ.2]⟩
            one_mem' := ⟨G.one_mem, permVec_one v⟩
            inv_mem' := fun {σ} hσ =>
              ⟨G.inv_mem hσ.1, by conv_lhs => rw [← hσ.2]; exact permVec_inv_apply σ v⟩ }
        have hStabL : StabGroup (stab.filter (fun p => Nat.beq (permHash p va) (linHash5 9 28 152 165 va)))
            (U \ closedNb v) (A \ closedNb v) := by
          refine ⟨G_L, ?_, ?_, ?_⟩
          · intro σ hσ
            have hσG : σ ∈ G := hσ.1
            have hσv : permVec σ v = v := hσ.2
            rw [image_permVec_sdiff, image_permVec_sdiff, image_permVec_closedNb, hσv,
                (hGinv σ hσG).1, (hGinv σ hσG).2]
            exact ⟨rfl, rfl⟩
          · intro p hp
            rcases List.mem_filter.mp hp with ⟨hpS, hbeq⟩
            obtain ⟨hpv, σ, hσG, hσval⟩ := hGp p hpS
            have hheq : h991 (permVec σ v) = h991 v := by
              rw [← permHash_eq hσval va, ← hv_hash]
              exact (nat_beq_eq_true _ _).mp hbeq
            have hfix : permVec σ v = v := linHash_991_injOn (permVec_mem_verts σ hvV) hvV hheq
            exact ⟨hpv, σ, ⟨hσG, hfix⟩, hσval⟩
          · intro σ hσ
            obtain ⟨p, hpS, hσval⟩ := hGs σ hσ.1
            have hbeq : Nat.beq (permHash p va) (linHash5 9 28 152 165 va) = true := by
              rw [nat_beq_eq_true, permHash_eq hσval va, hv_hash, hσ.2]
            exact ⟨p, List.mem_filter.mpr ⟨hpS, hbeq⟩, hσval⟩
        have hNoSolL : NoSol (U \ closedNb v) (A \ closedNb v) (Nat.sub k 1) := by
          have h1 := hL (U \ closedNb v) (A \ closedNb v)
            (Finset.sdiff_subset.trans hU) (Finset.sdiff_subset.trans hA)
          rw [hstL_eq] at h1
          dsimp only at h1
          rw [hbitA, hU_nb, hA_nb] at h1
          exact h1 rfl rfl hStabL
        obtain ⟨orbV, horbV_sub, horbV_mem, horbV_eq⟩ :=
          foldl_lor_orb_ones991 hvV G stab (fun p hp => (hGp p hp).2) {v} (Finset.singleton_subset_iff.mpr hvV)
        have horbV_iff : ∀ x, x ∈ orbV ↔ ∃ σ ∈ G, x = permVec σ v := by
          intro x
          rw [horbV_mem x, Finset.mem_singleton]
          constructor
          · rintro (rfl | ⟨_, _, σ, hσG, _, rfl⟩)
            · exact ⟨1, G.one_mem, (permVec_one v).symm⟩
            · exact ⟨σ, hσG, rfl⟩
          · rintro ⟨σ, hσG, rfl⟩
            obtain ⟨p, hpS, hσval⟩ := hGs σ hσG
            exact Or.inr ⟨p, hpS, σ, hσG, hσval, rfl⟩
        have hStabR : StabGroup stab U (A \ orbV) := by
          refine ⟨G, ?_, hGp, hGs⟩
          intro σ hσ
          have horbInv : orbV.image (permVec σ) = orbV := by
            ext x
            simp only [Finset.mem_image, horbV_iff]
            constructor
            · rintro ⟨y, ⟨τ, hτG, rfl⟩, rfl⟩
              exact ⟨σ * τ, G.mul_mem hσ hτG, (permVec_mul σ τ v).symm⟩
            · rintro ⟨τ, hτG, rfl⟩
              refine ⟨permVec (σ⁻¹ * τ) v, ⟨σ⁻¹ * τ, G.mul_mem (G.inv_mem hσ) hτG, rfl⟩, ?_⟩
              rw [← permVec_mul, ← mul_assoc, mul_inv_cancel, one_mul]
          rw [image_permVec_sdiff, (hGinv σ hσ).1, (hGinv σ hσ).2, horbInv]
          exact ⟨rfl, rfl⟩
        have hA_orb : Nat.sub (ones991 A) (Nat.land (ones991 A) (ones991 orbV)) = ones991 (A \ orbV) :=
          onesOf_sdiff (W := 20) (by decide) linHash_991_injOn hA horbV_sub
        have hNoSolR : NoSol U (A \ orbV) k := by
          have h1 := hR U (A \ orbV) hU (Finset.sdiff_subset.trans hA)
          rw [hstR_eq] at h1
          dsimp only at h1
          rw [hbitA, horbV_eq, hA_orb] at h1
          exact h1 rfl rfl hStabR
        intro S hSA hSind hSdom
        by_cases hhit : ∃ w ∈ S, w ∈ orbV
        · rcases hhit with ⟨w, hwS, hwOrb⟩
          obtain ⟨σ, hσG, rfl⟩ := (horbV_iff w).mp hwOrb
          let S1 := S.image (permVec σ⁻¹)
          have hσinv : σ⁻¹ ∈ G := G.inv_mem hσG
          have hS1_sub : S1 ⊆ A := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨y, hyS, rfl⟩
            exact (mem_image_permVec_iff σ⁻¹ (hGinv σ⁻¹ hσinv).2 y).mpr (hSA hyS)
          have hS1_ind : IsIndep 5 6 S1 := permVec_isIndep σ⁻¹ hSind
          have hS1_dom : ∀ u ∈ U, ∃ y ∈ S1, u = y ∨ adj 5 6 u y := by
            intro u huU
            have hu' : permVec σ u ∈ U := (mem_image_permVec_iff σ (hGinv σ hσG).1 u).mpr huU
            obtain ⟨y, hyS, huy⟩ := hSdom (permVec σ u) hu'
            refine ⟨permVec σ⁻¹ y, Finset.mem_image.mpr ⟨y, hyS, rfl⟩, ?_⟩
            rcases huy with hEq | hadj
            · left; have := congrArg (permVec σ⁻¹) hEq; simpa [permVec_inv_apply] using this
            · right; have h1 := (permVec_adj σ⁻¹).mpr hadj; rwa [permVec_inv_apply] at h1
          have hvS1 : v ∈ S1 :=
            Finset.mem_image.mpr ⟨permVec σ v, hwS, permVec_inv_apply σ v⟩
          let S' := S1.erase v
          have hS'_sub : S' ⊆ A \ closedNb v := by
            intro x hx
            have hxne := (Finset.mem_erase.mp hx).1
            have hxS1 := (Finset.mem_erase.mp hx).2
            refine Finset.mem_sdiff.mpr ⟨hS1_sub hxS1, ?_⟩
            simp only [closedNb, Finset.mem_filter, not_and, not_or]
            intro _
            exact ⟨hxne, hS1_ind x hxS1 v hvS1⟩
          have hS'_ind : IsIndep 5 6 S' := fun x hx y hy =>
            hS1_ind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
          have hS'_dom : ∀ u ∈ U \ closedNb v, ∃ y ∈ S', u = y ∨ adj 5 6 u y := by
            intro u hu
            have huU := (Finset.mem_sdiff.mp hu).1
            have huNotC := (Finset.mem_sdiff.mp hu).2
            obtain ⟨y, hyS1, huy⟩ := hS1_dom u huU
            have hyne : y ≠ v := by
              rintro rfl
              exact huNotC (Finset.mem_filter.mpr ⟨hU huU, huy⟩)
            exact ⟨y, Finset.mem_erase.mpr ⟨hyne, hyS1⟩, huy⟩
          have hlt := hNoSolL S' hS'_sub hS'_ind hS'_dom
          have hcard1 : S'.card + 1 = S1.card := Finset.card_erase_add_one hvS1
          have hcard2 : S1.card = S.card := Finset.card_image_of_injective S (permVec_inj σ⁻¹)
          rw [nat_sub_eq] at hlt
          omega
        · push Not at hhit
          have hS_subR : S ⊆ A \ orbV := fun w hw => Finset.mem_sdiff.mpr ⟨hSA hw, hhit w hw⟩
          exact hNoSolR S hS_subR hSind hSdom
      · rw [hk0] at hbr; simp at hbr
    · rw [hmemA] at hbr; simp at hbr
  · rw [ha210] at hbr; simp at hbr

lemma branchStep_sound {st stL stR : VState} {a : ℕ}
    (hbr : branchStep st a = some (stL, stR))
    (hL : StateNoSol stL) (hR : StateNoSol stR) :
    StateNoSol st := by
  intro U A hU hA hu ha hStab
  unfold branchStep at hbr
  rw [hu, ha] at hbr
  have hp_sound := parallelPropSWAR_sound 20 U A st.k st.stab hU hA hStab
  cases hp : parallelPropSWAR 20 (ones991 U) (ones991 A) st.k
  · rw [hp] at hbr; simp at hbr
  · rw [hp] at hbr hp_sound
    rcases hp_sound with ⟨U', A', hU', hA', hu', ha', hStab', hns'⟩
    dsimp only at hbr
    rw [hu', ha'] at hbr
    exact hns' (branchStepAfterProp_sound hU' hA' hStab' hbr hL hR)

theorem verifyNode_sound :
    ∀ fuel onesU onesA k depth stab y x cert rem,
      verifyNode fuel onesU onesA k depth stab y x cert = some rem →
      StateNoSol ⟨onesU, onesA, k, depth, stab, y, x⟩
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [verifyNode] at h
  | fuel + 1, onesU, onesA, k, depth, stab, y, x, cert, rem, h => by
    intro U A hU hA hu ha hStab
    dsimp only at hu ha ⊢
    subst hu; subst ha
    rw [verifyNode] at h
    have hp_sound := parallelPropSWAR_sound 20 U A k stab hU hA hStab
    cases hp : parallelPropSWAR 20 (ones991 U) (ones991 A) k
    · rw [hp] at hp_sound; exact hp_sound
    · rw [hp] at h hp_sound
      rcases hp_sound with ⟨U', A', hU', hA', hu', ha', hStab', hns'⟩
      dsimp -zeta only at h
      rw [hu', ha'] at h
      cases h254 : Nat.beq (Nat.land cert 255) 254
      · rw [h254] at h; dsimp -zeta only at h
        cases hbr : branchStepAfterProp (ones991 U') (ones991 A') _ _ _ depth stab y x (Nat.land cert 255)
        · rw [hbr] at h; simp at h
        · rw [hbr] at h; dsimp -zeta only at h
          rename_i pLR
          rcases pLR with ⟨stL, stR⟩
          cases hLres : verifyNode fuel stL.onesU stL.onesA stL.k stL.depth stL.stab stL.y stL.x (Nat.shiftRight cert 8)
          · rw [hLres] at h; simp at h
          · rw [hLres] at h; dsimp -zeta only at h
            have hL := verifyNode_sound fuel _ _ _ _ _ _ _ _ _ hLres
            have hR := verifyNode_sound fuel _ _ _ _ _ _ _ _ _ h
            exact hns' (branchStepAfterProp_sound hU' hA' hStab' hbr hL hR)
      · rw [h254] at h; dsimp -zeta only at h
        cases hd0 : Nat.beq depth 0
        · rw [hd0] at h; dsimp -zeta only at h
          cases hleaf : verifyLeafSWAR (ones991 U') (ones991 A') _ _ _ y x
          · rw [hleaf] at h; simp at h
          · exact hns' (verifyLeafSWAR_sound hU' hA' hleaf)
        · rw [hd0] at h; simp at h

/-! ### Path-Splitting Combinators (Bounded-RAM Chunk Assembly) -/

def ValidAt (init : VState) (p : List (ℕ × Bool)) : Prop :=
  ∃ st, followPath p init = some st ∧ StateNoSol st

lemma followPath_append (p q : List (ℕ × Bool)) :
    ∀ st, followPath (p ++ q) st = (followPath p st).bind (followPath q) := by
  induction p with
  | nil => intro st; rfl
  | cons s ss ih =>
    intro st
    simp only [List.cons_append, followPath]
    cases stepDir st s with
    | none => rfl
    | some st' => exact ih st'

theorem validAt_of_checkSubtree {r : ℕ × ℕ × ℕ × ℕ × ℕ} {p : List (ℕ × Bool)} {cert : ℕ}
    (h : checkSubtree r p cert = true) :
    ValidAt (orbitInitState r) p := by
  unfold checkSubtree at h
  cases hf : followPath p (orbitInitState r)
  · rw [hf] at h; exact Bool.noConfusion h
  · rw [hf] at h; dsimp only at h
    rename_i st
    cases hv : verifyNode 40 st.onesU st.onesA st.k st.depth st.stab st.y st.x cert
    · rw [hv] at h; exact Bool.noConfusion h
    · exact ⟨st, hf, verifyNode_sound 40 _ _ _ _ _ _ _ _ _ hv⟩

theorem validAt_branch {init : VState} {p : List (ℕ × Bool)} {a : ℕ}
    (hL : ValidAt init (p ++ [(a, true)]))
    (hR : ValidAt init (p ++ [(a, false)])) :
    ValidAt init p := by
  rcases hL with ⟨stL, hfL, hnsL⟩
  rcases hR with ⟨stR, hfR, hnsR⟩
  rw [followPath_append] at hfL hfR
  cases hf : followPath p init
  · rw [hf] at hfL; simp at hfL
  · rw [hf] at hfL hfR
    rename_i st
    simp only [Option.bind_some, followPath, stepDir] at hfL hfR
    cases hbr : branchStep st a
    · rw [hbr] at hfL; simp at hfL
    · rw [hbr] at hfL hfR
      rename_i pLR
      rcases pLR with ⟨stL', stR'⟩
      dsimp only at hfL hfR
      injection hfL with hEqL
      injection hfR with hEqR
      subst hEqL; subst hEqR
      exact ⟨st, hf, branchStep_sound hbr hnsL hnsR⟩

theorem noSol_of_orbit_validAt {r : ℕ × ℕ × ℕ × ℕ × ℕ} (hr : isValidRep5 r = true)
    (h : ValidAt (orbitInitState r) []) :
    NoSol (orbitRem (toFun5 r)) (orbitRem (toFun5 r)) 17 := by
  rcases h with ⟨st, hf, hns⟩
  injection hf with hEq
  subst hEq
  have hsub : orbitRem (toFun5 r) ⊆ verts 5 6 := Finset.filter_subset _ _
  exact hns _ _ hsub hsub (orbitOnesU0_eq hr) (orbitOnesU0_eq hr) (stabOfRep_spec hr)



/-! ## Section 7: 47-Orbit Bounded-Memory Verified Certificates -/

private def chk_0_0 : PLift (checkSubtree (0,0,0,0,0) [] 0xfefefe6afea509fefe56fe7bfebbfe1ffe9cfe5dfefeb8fe4dfe56b2fefe03fe57fe4d2608fefe13fe08fefe4b17fefec1fe9bfe34fe9efe70fe24fe87fefe15cb2efefe46fe4efe4dfe4bfe64fefe91fe2f2209c4 = true) := ⟨by decide +kernel⟩
private theorem orb_0_ok : NoSol (orbitRem (toFun5 (0,0,0,0,0))) (orbitRem (toFun5 (0,0,0,0,0))) 17 :=
  noSol_of_orbit_validAt (r := (0,0,0,0,0)) (by decide) (validAt_of_checkSubtree chk_0_0.down)
private def chk_1_0 : PLift (checkSubtree (0,0,0,0,1) [(86, true), (32, true)] 0xfefe5afe4bfe4efe4dfe9bfe3efe75fec7fefebec4fe76fefec0feb7b1fefe5f23fefeb0feb1cbfefe6ffe9efe2ffefe9123fe7046 = true) := ⟨by decide +kernel⟩
private def chk_1_1 : PLift (checkSubtree (0,0,0,0,1) [(86, true), (32, false)] 0xfefe4efe2ffe15feb1fefe4bfe2afe4eaffefefe0aaffec4fe4226fefe91a6fefec464fefe2dfe4bfe4efe3efec4fe64fe81fefe2465fefe14230bfefe73fe0bfeb1fefefe6f0bfec7af98fefec4fe4efe2ffefe342efec6fefe2e41fefe3dfe0a179bfefefeb94efe4dfefe394bfeb7fefeb9fe9e26fefe4efe43feb3fefecb98fe650bfefe4bfe4efe2e94fefeb9fe2f2b5a = true) := ⟨by decide +kernel⟩
private def chk_1_2 : PLift (checkSubtree (0,0,0,0,1) [(86, false), (38, true), (8, true)] 0xfefeaffe1ffe4efe4dfe17fe63feadfefeaf2efefefe57af2ffefeaffe1ffe9bfe2bc6fefe9bfe91fe8dc9fefebefe14febffe61fe4dc4 = true) := ⟨by decide +kernel⟩
private def chk_1_3 : PLift (checkSubtree (0,0,0,0,1) [(86, false), (38, true), (8, false)] 0xfefe03feaffe2ffec2fe70fea8fefefe410398fefeb3cafefe0d6ffefe12fe2ec4fefeb5fe8dfe81c9fefe6ffe94fe2bfefe942efec414fefe0efe7bfe4dfeb3fe98fefe84c7fec4fefeb3fe4d78fefe46fe2efe2ffe73fe6ffefe3d4d1255fefe7bfe4dfe94fefe42feb3fe98feb7fea4feadfe41fefe7a46fe84fefe428003fefe03fe14fe422bfefe03fec7b95a = true) := ⟨by decide +kernel⟩
private def chk_1_4 : PLift (checkSubtree (0,0,0,0,1) [(86, false), (38, false), (11, true)] 0xfefe39fe57fefeb65afefe43c6fefe5ac7fefe12fefeb05acbfefe43fe5afe08c4fefec4fe5afec6fe82c0fefebffe3986fefe43fe4efe5afefe7591c9fefe43fe65fe62fe98fe8ffe7dfefe7bfe43fe984efefe7bc917fefe8efeaffeb0feb9fe44fea6fe17cafefe7bfecafec9fefe43c6fefebec4fefe43b6fefe70cbfefe2dc7fefe4bfec0362e = true) := ⟨by decide +kernel⟩
private def chk_1_5 : PLift (checkSubtree (0,0,0,0,1) [(86, false), (38, false), (11, false)] 0xfefe4cfefe7e4bfefe344efefec7fe43fe24fe40fecbfec6fefe3dcafefe32fe4efe460a55fefe43fefeca4bfefe114efefec1fe91c408fefeb5fe4efe70fefeb5fe3908c9fefe2afe03fec6fefe1255fefe1e8ffefe15fe03fe1e08fefe91c9fefe2bfe1efe4dfec7feca5afefe49fe4dfe81fefe2cfe79fe4d9e46fefefe08fe5515fe5afeabfea5febffefe81b7fefe7bb52e20 = true) := ⟨by decide +kernel⟩
private theorem orb_1_ok : NoSol (orbitRem (toFun5 (0,0,0,0,1))) (orbitRem (toFun5 (0,0,0,0,1))) 17 :=
  noSol_of_orbit_validAt (r := (0,0,0,0,1)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_1_0.down) (validAt_of_checkSubtree chk_1_1.down)) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_1_2.down) (validAt_of_checkSubtree chk_1_3.down)) (validAt_branch (validAt_of_checkSubtree chk_1_4.down) (validAt_of_checkSubtree chk_1_5.down))))
private def chk_2_0 : PLift (checkSubtree (0,0,0,0,4) [(42, true)] 0xfefebffe18fe69fec4fe55fe5dfefe43fe3efe324dfe76fefe0afe171dfefe47fe4e41fefefea443febe7dfefe43fe14fe13fefe0a1dfefe70cb99fefe69fe40fe1dfe4dfefe9bfe404efefe484b7bfefe2bfe2efe2ffec9fecafefe84fe9bc4fefe6909fefe99fe09fe97fec117fefe84fe2b5a20 = true) := ⟨by decide +kernel⟩
private def chk_2_1 : PLift (checkSubtree (0,0,0,0,4) [(42, false)] 0xfefe10fe08fe55fefe0b8ffefe62fec7fe08affefe09fe03fefe7440fe69fefe7e4bfefe1f55fefe1ffe4bfe6308fefe63fe0322fefe1ffeaccbfefeb3fe4bfe40cafefe12fe17fe3d1d11 = true) := ⟨by decide +kernel⟩
private theorem orb_2_ok : NoSol (orbitRem (toFun5 (0,0,0,0,4))) (orbitRem (toFun5 (0,0,0,0,4))) 17 :=
  noSol_of_orbit_validAt (r := (0,0,0,0,4)) (by decide) (validAt_branch (validAt_of_checkSubtree chk_2_0.down) (validAt_of_checkSubtree chk_2_1.down))
private def chk_3_0 : PLift (checkSubtree (0,0,0,1,1) [(43, true), (90, true)] 0xfefefe4b49fe40fe3efe84fe96fe73fe25fefe09fe60fe78fe48fe622ffefe2ffe96fe4bb0fefe09fe48fe4efeb044fefe2dfe15feca64 = true) := ⟨by decide +kernel⟩
private def chk_3_1 : PLift (checkSubtree (0,0,0,1,1) [(43, true), (90, false)] 0xfefec3fecbfec4fec7fe46fefe494efefec4fe4e0bfefebbfe8dc6fefe0efec2fe4dfefe295e55fefe4dfecbfec6fe44fec7fefe9bfe91c4fe86fefe14fec4fe815708fefe3efe81fe0bcafefe0efe8dfeb7fefe91fefe325e08c9fefec3fefeb5c9fecafebffecbfefe0857fefeaffe61c7fefefe87fe9408c4fefe08fe58febfc62f = true) := ⟨by decide +kernel⟩
private def chk_3_2 : PLift (checkSubtree (0,0,0,1,1) [(43, false), (85, true), (77, true)] 0xfefe17fe8ffe58fe5efe9efefe460afefe0efe27fe91fe78fe8143fefe0afecbabfefefe8017feca3dfefe8ffefe0a17c7 = true) := ⟨by decide +kernel⟩
private def chk_3_3 : PLift (checkSubtree (0,0,0,1,1) [(43, false), (85, true), (77, false), (177, true)] 0xfefe48fe82fe40fe46fefe7b4bfefe174efefe12fe78fe46b3 = true) := ⟨by decide +kernel⟩
private def chk_3_4 : PLift (checkSubtree (0,0,0,1,1) [(43, false), (85, true), (77, false), (177, false)] 0xfefe57fe0bfe58fe5efecafefe9dfe9ec7fefe70cbfe76fe72fefe2e3bfefe94c4fefec1fe90fe5d1ffefe42fe127efefe43fe46fe2ffebb92fefe46feb073fefe3dfe2ffe44fe6bfefe3efe5f174efefefe472ffe17fefe152e4bfefe12fe9dfe73feb0fe84fefefe2e4bacfefe5ffe125739fefe33fe03fecafe17fefe5ffe120bfefeb31ffefe0ab4fefe6ffe0afe82feb3c78ffefe4efe49fe82fe7bfefe5f8f9c = true) := ⟨by decide +kernel⟩
private def chk_3_5 : PLift (checkSubtree (0,0,0,1,1) [(43, false), (85, false), (8, true)] 0xfefe15fefe65fecbaffefe2ecafe4efefebfc7fefeca94fefefe81affec7fe6517fefeaf71fefec1fe65fe27fe44fe14fe84fefe2794c4fefebefe2785fefec5fecafec7fe57feacfefe12fe87c42ffefec4fe4dfefec7fecafe10affe39adfefe62fe91fe0bfefe4d8dfefeb7fead5ec9fefe5efeb2fe0afe57fe14fefebb39fefe434dfefe9b41c6fefe32fec4fecafe36fefeaf0bfefe63fe13feca2ffefec9fefebbaf5eab = true) := ⟨by decide +kernel⟩
private def chk_3_6 : PLift (checkSubtree (0,0,0,1,1) [(43, false), (85, false), (8, false)] 0xfefe4bfe4dfefe5ffe12cbfefefefe5f152efefe4d17fe73c4fefe2ffe2efec2fefe8d17c6fefe4bfe8dfe9efe4dfe4efefe91fe17adc9fefe03fe17fe44fe4dfefe17c7fefe17feb28dfe85fefeb6fe8ffeadcafefefe8f03fe36fea4fefe9910fe282ffefe2efe17fe4127fefe15fe98fe2ffefeb2fe4dfeca78b0fefec1fe4bfe96fefe41fe4bfe4efe4dfe98fec7feca035e5a = true) := ⟨by decide +kernel⟩
private theorem orb_3_ok : NoSol (orbitRem (toFun5 (0,0,0,1,1))) (orbitRem (toFun5 (0,0,0,1,1))) 17 :=
  noSol_of_orbit_validAt (r := (0,0,0,1,1)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_3_0.down) (validAt_of_checkSubtree chk_3_1.down)) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_3_2.down) (validAt_branch (validAt_of_checkSubtree chk_3_3.down) (validAt_of_checkSubtree chk_3_4.down))) (validAt_branch (validAt_of_checkSubtree chk_3_5.down) (validAt_of_checkSubtree chk_3_6.down))))
private def chk_4_0 : PLift (checkSubtree (0,0,0,1,2) [(199, true), (143, true)] 0xfefe3efe27fe2ffe69fe3dfe6afefe2b1ffefea485fefeb9febf46fefe78fe6ffefebf69fe2ffe600b = true) := ⟨by decide +kernel⟩
private def chk_4_1 : PLift (checkSubtree (0,0,0,1,2) [(199, true), (143, false)] 0xfefeaffe2bfe44fe28fec9fefe7847fe38fefe03fe09fe2efe4e69fefeaffe04fe34fe0e1dfefebffe2efe99fe5c55fefe55fec224fefe56fefeb9550afefe69fe0afea96cfefe84feaf25fefe69fe1dfe55fefe84b39dfefe10fe78fe62fe0bfefe44fe0b691efefe4dfebffe4efefe5ffe2a173dfefeb9fec9fe65fe56fefe472ffefe6efe0b2d13 = true) := ⟨by decide +kernel⟩
private def chk_4_2 : PLift (checkSubtree (0,0,0,1,2) [(199, false), (198, true), (29, true)] 0xfefe15feaffe49fe42fe2ffecafefeaf34fefebffea58dfefe03fe44fe2dfeb15efefe8d70fefe5efe2e57 = true) := ⟨by decide +kernel⟩
private def chk_4_3 : PLift (checkSubtree (0,0,0,1,2) [(199, false), (198, true), (29, false)] 0xfefe03fe4bfecafe55fe61fe13fe7efe3efe29fefe55b9fefe4010fefe2ba8fefefe4103fe2ffe4e69fefec0fe8f0afefec0fe9970fefefeb240fe2bfe2f9bfefe69fe55fe70febf39fefe8ffefe2e5efefe2e0b2dfefebbfe49fe69fefe155ffe9bfefe1efe4b2ffefe8d72fefe9cfebab558fefebbfe43fe62fe42fe2afe70fecafefea5febb32fe9bfefe6efebb134d = true) := ⟨by decide +kernel⟩
private def chk_4_4 : PLift (checkSubtree (0,0,0,1,2) [(199, false), (198, false), (86, true)] 0xfefec2feb8fe2ffe34fefeb84dfefeb7febefeb8fe2efe4efe6c69fefec8fefe69c5a0fefe5efeb2fe58fe4dfefe2efe5869cbfefe2ffe69fe9bfefe174dfe76fefe46fe4d91fefe34fefe2dbefe9efe9b0bc4 = true) := ⟨by decide +kernel⟩
private def chk_4_5 : PLift (checkSubtree (0,0,0,1,2) [(199, false), (198, false), (86, false), (85, true)] 0xfefefeb0ccfe5efe2ffe3dfefebebffe6ffefe2a84fefe81febec2fefeb6fe5fb9fe85fefe5efe15fe1f2efefe14fe2ffe4d62fefe62feb824fefe42fe4bfe7bfe70fe0afefe5e4efefe43fe78feab4dfefeb1fe5e47cbfefe36feb8febefe39fe4dfefe3609fefec1febd8fc4 = true) := ⟨by decide +kernel⟩
private def chk_4_6 : PLift (checkSubtree (0,0,0,1,2) [(199, false), (198, false), (86, false), (85, false)] 0xfefe17fefeb0cbfefebefebcc4fefe62fecbfefefe6a03fe62c42ffefeb1fec3fe0afe14fefec1fe4dfe93c4fefefe3203fe2dcbfefefe2efe41fe14fec4fe4e03fefeb1feb0fe14cb695efefec5fe39feb2fe42feb8fefeaf1dfefeb2fe2e69fefe32fe02fe69fe44cbfefe9bfe4bfe4efefebe65fe42fefe6b4dfefebefe4b87fefebefe1d1fc40b = true) := ⟨by decide +kernel⟩
private theorem orb_4_ok : NoSol (orbitRem (toFun5 (0,0,0,1,2))) (orbitRem (toFun5 (0,0,0,1,2))) 17 :=
  noSol_of_orbit_validAt (r := (0,0,0,1,2)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_4_0.down) (validAt_of_checkSubtree chk_4_1.down)) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_4_2.down) (validAt_of_checkSubtree chk_4_3.down)) (validAt_branch (validAt_of_checkSubtree chk_4_4.down) (validAt_branch (validAt_of_checkSubtree chk_4_5.down) (validAt_of_checkSubtree chk_4_6.down)))))
private def chk_5_0 : PLift (checkSubtree (0,0,0,1,3) [(45, true), (46, true)] 0xfefebefe81fe1efe41fe36fefe0bb2fefe87cbfefe87fe47c6fefe8ffefebe94fe9bc4fefe8ffe0bfe69c7fefe4bfec9fe9efe48fe47fe6afeb5fefea4c65e = true) := ⟨by decide +kernel⟩
private def chk_5_1 : PLift (checkSubtree (0,0,0,1,3) [(45, true), (46, false)] 0xfefe03fe3dfe78fe56fe57fe9dfe94fe47fefe13fe494dfefe3dfe817bfefe5e9cfefe64c4fefea0fe43fe5eb0fefe03feca8ffefe27fe49febb7dfefebffe49feb1fe8ffe81fec422fefe94fe03fe5afe34fefe4081fe1efefec491fefe9b7dfe86fefe5afe8fca0bfefe1ffe10fe0bfe22fefe94b0fefe339efefe9efe4dc446fefeb3fe91fe3dfe32fefebefefe4549fefe9681fe46fefebbc6fefe91c95e0a = true) := ⟨by decide +kernel⟩
private def chk_5_2 : PLift (checkSubtree (0,0,0,1,3) [(45, false), (88, true), (120, true)] 0xfefe4bfe15fefe4baffefeb5fec68dfefe62fe15fe2b5afefe42fe2bfe17fefe173e4d = true) := ⟨by decide +kernel⟩
private def chk_5_3 : PLift (checkSubtree (0,0,0,1,3) [(45, false), (88, true), (120, false), (95, true)] 0xfefe69fe14fe70fea4fe46fefe1587fefe13fe2ebbfefe2efe76b6fefe15fe2afec6fead17 = true) := ⟨by decide +kernel⟩
private def chk_5_4 : PLift (checkSubtree (0,0,0,1,3) [(45, false), (88, true), (120, false), (95, false)] 0xfefe15fe5afeb0fec1fefebfc7fefeb6cafe2bfefeb5fe22c9fefec1fe22c4fefec464fefefec93e75fefefeb815fe84fefeadc9fefe09fec9174efefeb0fe48fe5afefe984ecbfefe2afebbfebefe5c7dfefe1ffe22fe69fe73fefe81fe9efec94d46fefe98fe1efe3efe85feb5fefebbfe4122c6fefefefe106912feb0fe13fe61fefe43fe5a4dfefe1efe46fefebbc622fefe22fe40febbfeac4efefe12fe5afebbfeb1feb54b2f = true) := ⟨by decide +kernel⟩
private def chk_5_5 : PLift (checkSubtree (0,0,0,1,3) [(45, false), (88, false), (171, true)] 0xfefe17fe2ffe86fefe037efe80fefe4d84fefea9fe0afebdc9fefe62fe12fe8d46fefeb2fe12fe2e48fefe5afe22fe4dfe69fe470bfefe57fe03fefe8dfe03fe65c9fe75fec7fefeb1c65efefefe0a49fe2efe14fefeb3fe632ffefe5f17fefe65fea9b6fefeb6fe146ffefe46fe0bfe64fe2e94cafefe94fe17fe12fe9bfe22fe42fe91c4fefe12fe5afe17fe39fefebb6ffefe42fe0e57fefe5e41fefe43fea7c4cb = true) := ⟨by decide +kernel⟩
private def chk_5_6 : PLift (checkSubtree (0,0,0,1,3) [(45, false), (88, false), (171, false), (34, true)] 0xfefec3fe41fecafe70fefe3d4efefead4dfefe912bfea8fefeb6feb8fec2feb1fefe76feb4fe8fcafefe9efe5ecbaffefeaffecafe4efe2f39fefebffe8ffe49fe84fefe8f2ffe9ec7fefe5efe2ffe2afe10fe0afe82fe3efe74fe7efefe2584fefe4170fefe4e44c6fefe2ffe91fe4bfe4efe4dfe76fefe41fe395efefec1fe2ffe4e0bc4fefe8dfe17fefe912ffefefeacb20bfefe8dfe415ec9 = true) := ⟨by decide +kernel⟩
private def chk_5_7 : PLift (checkSubtree (0,0,0,1,3) [(45, false), (88, false), (171, false), (34, false), (72, true)] 0xfefe8ffec4feb2fe5afefe035efeb9fefe5a40fefe71fe2efec769fefe15feb7fe12fec9fe9bfe17fefe70c0fe24fefe70cbfefe4afeb0b6fefeb9fea4c743fefe38fe0bfe5efefe0325fefe5ea884fefe0bfe5efe98fec4fec9fefe8fcafefe7cfec6a4fefe7c24fefe2efeb6b0fefe5a784b = true) := ⟨by decide +kernel⟩
private def chk_5_8 : PLift (checkSubtree (0,0,0,1,3) [(45, false), (88, false), (171, false), (34, false), (72, false), (70, true)] 0xfefefefeb60369fe5afebffe56fefeb2fe4778fefe5f9bfefe476ffefeb2c0fefe9bfe94c4fefe4992fefe5cfe9bfe71fe8d1ffefe36fe57fefe156c73fefe69fe47fefe47bffefe839ec7fefe69fe5afe0afe71fefe36c4fefe0317fefe9ec7fefe5afe7afe17fec9ad4d = true) := ⟨by decide +kernel⟩
private def chk_5_9 : PLift (checkSubtree (0,0,0,1,3) [(45, false), (88, false), (171, false), (34, false), (72, false), (70, false), (57, true)] 0xfefeb2fe5efebffefe7acafe99fefe73c4fefe0310fefe1762fefe5ffe65fec42efefec6fec4fec798fefeacfeb8febfb3fefeb15bfefe73feacfe8dc9fefe4986fefe40fec1febefefebb5efefe14fe102357fefe9efe5e83fefe4bfefebf69fefe4bfe98fe2f5afefe41fe694eb0fefebffe2efe5afe4efefe4bfe0b2ffefe5ffe62178f = true) := ⟨by decide +kernel⟩
private def chk_5_10 : PLift (checkSubtree (0,0,0,1,3) [(45, false), (88, false), (171, false), (34, false), (72, false), (70, false), (57, false), (150, true)] 0xfefe5efe4dfe94fe2ffe91fefe4dfe2b3efefebb29fefe429cfefe0bfec856fefe12fe5ab0fefe40fe15fec0fe5e0a = true) := ⟨by decide +kernel⟩
private def chk_5_11 : PLift (checkSubtree (0,0,0,1,3) [(45, false), (88, false), (171, false), (34, false), (72, false), (70, false), (57, false), (150, false), (199, true)] 0xfefeaffefe2378fe29fe74fefebffefe789efe13fe745afefe84fe4efe9efe44fe4969fefe90fe9480fefeaffebafefe0b5afefe0b698ffefe8ffefeb95afe86fefe6227fe253efefe8ffe40fe3e85 = true) := ⟨by decide +kernel⟩
private def chk_5_12 : PLift (checkSubtree (0,0,0,1,3) [(45, false), (88, false), (171, false), (34, false), (72, false), (70, false), (57, false), (150, false), (199, false), (62, true)] 0xfefec3fe17feadfea2fefecab9fefecab3fe71fea0fefe15fe17c4fefefe2717c6fefefe42ad73fefe5ffe5ab0fefefe1475feadfecafe70fe79b7fefeb2fe27fe5efefe700e57fefefe72fe2717fefe781524fefe0dfe69fe5afe25fe642bfefe27fe2b85 = true) := ⟨by decide +kernel⟩
private def chk_5_13 : PLift (checkSubtree (0,0,0,1,3) [(45, false), (88, false), (171, false), (34, false), (72, false), (70, false), (57, false), (150, false), (199, false), (62, false), (116, true)] 0xfefefe4e40fe5efe4bfeb4fe27fefebbfe49feac34fec4fefe174dfefe17fe3dfeca8f = true) := ⟨by decide +kernel⟩
private def chk_5_14 : PLift (checkSubtree (0,0,0,1,3) [(45, false), (88, false), (171, false), (34, false), (72, false), (70, false), (57, false), (150, false), (199, false), (62, false), (116, false), (168, true)] 0xfefe2efe27fe2bfe44fe63fe9bfefe5f17fefe76fe81b6 = true) := ⟨by decide +kernel⟩
private def chk_5_15 : PLift (checkSubtree (0,0,0,1,3) [(45, false), (88, false), (171, false), (34, false), (72, false), (70, false), (57, false), (150, false), (199, false), (62, false), (116, false), (168, false), (196, true)] 0xfefe2ffe17fe18fea6fe83fe5afe3ffe76fecbfe73fefe80bcfefe84bdfefe7bfe4329fefec1fe40fe2e4ffefe12fe9464 = true) := ⟨by decide +kernel⟩
private def chk_5_16 : PLift (checkSubtree (0,0,0,1,3) [(45, false), (88, false), (171, false), (34, false), (72, false), (70, false), (57, false), (150, false), (199, false), (62, false), (116, false), (168, false), (196, false), (163, true)] 0xfefe78fe12fe04fe0afefe854cfefe63febfc8 = true) := ⟨by decide +kernel⟩
private def chk_5_17 : PLift (checkSubtree (0,0,0,1,3) [(45, false), (88, false), (171, false), (34, false), (72, false), (70, false), (57, false), (150, false), (199, false), (62, false), (116, false), (168, false), (196, false), (163, false)] 0xfefe31fe03fe69fefe6994fefe0dfe5a78fefe5a40fefe1538fefe4dfe730afefeb7fe5d1ffefe47fe81fe7efe80fe36fe0afe0efefe1427fefe5ffec6872efefeb5fe94fefea099fe7529fefe5efecafe0bfe38fe9efebefecbfefeb262fe91fe5bfefec2fe12c62ffefe40fe78fe69fe29fec1fefe1fc6fefeb262fefe49fec62717fefe5ffe78fe4dfe71fe29fe32fefe29fe4469fefec0fe5f36fefe4dfea23f65 = true) := ⟨by decide +kernel⟩
private theorem orb_5_ok : NoSol (orbitRem (toFun5 (0,0,0,1,3))) (orbitRem (toFun5 (0,0,0,1,3))) 17 :=
  noSol_of_orbit_validAt (r := (0,0,0,1,3)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_5_0.down) (validAt_of_checkSubtree chk_5_1.down)) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_5_2.down) (validAt_branch (validAt_of_checkSubtree chk_5_3.down) (validAt_of_checkSubtree chk_5_4.down))) (validAt_branch (validAt_of_checkSubtree chk_5_5.down) (validAt_branch (validAt_of_checkSubtree chk_5_6.down) (validAt_branch (validAt_of_checkSubtree chk_5_7.down) (validAt_branch (validAt_of_checkSubtree chk_5_8.down) (validAt_branch (validAt_of_checkSubtree chk_5_9.down) (validAt_branch (validAt_of_checkSubtree chk_5_10.down) (validAt_branch (validAt_of_checkSubtree chk_5_11.down) (validAt_branch (validAt_of_checkSubtree chk_5_12.down) (validAt_branch (validAt_of_checkSubtree chk_5_13.down) (validAt_branch (validAt_of_checkSubtree chk_5_14.down) (validAt_branch (validAt_of_checkSubtree chk_5_15.down) (validAt_branch (validAt_of_checkSubtree chk_5_16.down) (validAt_of_checkSubtree chk_5_17.down)))))))))))))))
private def chk_6_0 : PLift (checkSubtree (0,0,0,1,4) [(98, true)] 0xfefe4dfebffe4efefe2b49fea0fefe75b7fefe0832fefe2bfe8f42fea9fefefe2db2fec7fe552efefe4dfeb2fe63fe8dfe27fec9fefe4dfec49efefefe4d275517fefe2efe17fe78feb1fefebb8dfefe41fe404efefe7dfe1749fefebbfe4e0958fefeb2fe08fec7fecafe1dfefe29fe4b58fefefe561322fefe47fec7fe58a42f = true) := ⟨by decide +kernel⟩
private def chk_6_1 : PLift (checkSubtree (0,0,0,1,4) [(98, false), (202, true)] 0xfefefe7217fefea42efe08fe22fefe0b5afefeb3b7fefe812bfefeb3feab36fefe4dfe9e46fefe4efeabfe476ffefe2dfeb6fefe1e6944fefefe8fb3feb6fe5e55fefeb3fe36fe4473fefe63fe12fe13fe1ffe422ffefe4dfeb0fe99fe76fefe2efe7315fefe5afe690b94 = true) := ⟨by decide +kernel⟩
private def chk_6_2 : PLift (checkSubtree (0,0,0,1,4) [(98, false), (202, false), (94, true)] 0xfefefec603fe02febbfefe5baffec9fefe4efe4bfe4dfecb55fefefe0e03fe4169fefefe7003fe2b5afefefeaf03fec9fe99fe39fe6322fefe4dfe1ffe2efeb1fe65fe73fefe12fe174efe961dfefe57fe2afe4bfe69fec1fec9feb1fefe4b6308fefe3dfe49fec4fe4efe55fefec7fe1d2efefe1dc6fefefe1d0ac9fefe7bfefe7b2eb12d = true) := ⟨by decide +kernel⟩
private def chk_6_3 : PLift (checkSubtree (0,0,0,1,4) [(98, false), (202, false), (94, false), (11, true)] 0xfefe64fe57fe03feb6fe2afe33fecbfe96fefe2d46fe86fefe8ffe9efe2d2efefec9fefe94c491fefe9efec4fe08fe2efe841ffefe1ffefe1f2dfeb0fe69fefec0febf8fc7fefe65fe15fe9bfe2afe22fe98fe47fe44fecbfefec491fefe2ffe3e4dfefea0fe91fe46fe0efe482eb2fefe15fe2afe2bfe65fe6ffefe2d2efec9fefe69fe5afe65c71e = true) := ⟨by decide +kernel⟩
private def chk_6_4 : PLift (checkSubtree (0,0,0,1,4) [(98, false), (202, false), (94, false), (11, false), (88, true)] 0xfefec9fec6fe84fefe1e5afe7dfe69fe22fe6ffefebefec79efefe65fe2fb6fefe99fec491fefec6fe42fec98dfefe99fe78fe6fcbfefe2afe49fe4efebf09fefe56fe44fe8dfe76fe3ffe1efeb1fefe4b36fe5afefe46fe4e41fefe9874fefec1fe9ec4fefe70feb1fe46fe093efefe97fe71fe84bbfefe632cfefe2efe8d7c15 = true) := ⟨by decide +kernel⟩
private def chk_6_5 : PLift (checkSubtree (0,0,0,1,4) [(98, false), (202, false), (94, false), (11, false), (88, false), (8, true)] 0xfefe69fe2efefe94c4fe1ffe99fefe99fec4fe324dfefe12fe2bfec4fe1f2f = true) := ⟨by decide +kernel⟩
private def chk_6_6 : PLift (checkSubtree (0,0,0,1,4) [(98, false), (202, false), (94, false), (11, false), (88, false), (8, false)] 0xfefec5fec9fec4fe96fe43fefe40fe034efefe03fe364bfefebbfe55c6fefecca6fefe0376fefe03fe46fe424dfefe1264fefe4efe8dfec4fe2f22fefec4fe69fe5afefe9955cbfefe22fe5afefe4169fe4dfe2bfefebf6ffefeb9fe4dfeb355c7fefeaffec9fefe4efe15c4fec6fefeafc7fefe9973fefea0fe9efe94fe25571dfefec0feb0fe91fefec98dfefe03fe11fe1399fefe0efe03fe154870 = true) := ⟨by decide +kernel⟩
private theorem orb_6_ok : NoSol (orbitRem (toFun5 (0,0,0,1,4))) (orbitRem (toFun5 (0,0,0,1,4))) 17 :=
  noSol_of_orbit_validAt (r := (0,0,0,1,4)) (by decide) (validAt_branch (validAt_of_checkSubtree chk_6_0.down) (validAt_branch (validAt_of_checkSubtree chk_6_1.down) (validAt_branch (validAt_of_checkSubtree chk_6_2.down) (validAt_branch (validAt_of_checkSubtree chk_6_3.down) (validAt_branch (validAt_of_checkSubtree chk_6_4.down) (validAt_branch (validAt_of_checkSubtree chk_6_5.down) (validAt_of_checkSubtree chk_6_6.down)))))))
private def chk_7_0 : PLift (checkSubtree (0,0,0,3,3) [(46, true)] 0xfefe48fe4efe4dfea4fec9fecafec4fecbfefe40fe6927fefe4efe22fe4dfe13fe69feb7fe32fea8fefe6db1fe47fefe46fe4d2015fefe65fe14fec4fe6ffefe65fe804d26fefeb8fec2fe81febffec6fe98fefe7dfec643fefec7fec647fefe43fe94fec00b2dfefe15fe40fecafeb5feb2fe82fefe870bfefe5f5efefeac39fefeabfe15fe5f364bfefe15fe26fe22feb5fefe4869fefeacfe3e4efefe2dfe158744 = true) := ⟨by decide +kernel⟩
private def chk_7_1 : PLift (checkSubtree (0,0,0,3,3) [(46, false), (34, true)] 0xfefe18fe14fe15fe74fefeaffe4b17fefe91fe09c4fefe4bfe41fe17c6fefe12fe13fe8ffeb1fe48fefe6246fefe6239fefe4efe91c4fefec0fe41fe62c62f = true) := ⟨by decide +kernel⟩
private def chk_7_2 : PLift (checkSubtree (0,0,0,3,3) [(46, false), (34, false), (90, true)] 0xfefe17fefe11fe494bfefe174efefefe0a40fe476dfefefe4e40fe4226fefefe2d4efe4b5efefe73fe17fe2ffe7d58fefe40fe9efecafe98fe7d0bfefe18fe17fe2f20fefe36fe15fe65fefe36fe4b2ffe73fe46fe20fefe0bfe4b7b13 = true) := ⟨by decide +kernel⟩
private def chk_7_3 : PLift (checkSubtree (0,0,0,3,3) [(46, false), (34, false), (90, false)] 0xfefe12fe15fe5efefe12fe6dfe4e2ffefe49feaffe27fefe5ffecb4bfefe404efefe40fe3d7417fefe7bfe12fecafebefeadfefe12fe9bfe64c494fefe17fe90feaffe9cfefebb62fefe177bfefebb7dfefe7bbafefefe34bb5ec6 = true) := ⟨by decide +kernel⟩
private theorem orb_7_ok : NoSol (orbitRem (toFun5 (0,0,0,3,3))) (orbitRem (toFun5 (0,0,0,3,3))) 17 :=
  noSol_of_orbit_validAt (r := (0,0,0,3,3)) (by decide) (validAt_branch (validAt_of_checkSubtree chk_7_0.down) (validAt_branch (validAt_of_checkSubtree chk_7_1.down) (validAt_branch (validAt_of_checkSubtree chk_7_2.down) (validAt_of_checkSubtree chk_7_3.down))))
private def chk_8_0 : PLift (checkSubtree (0,0,0,3,4) [] 0xfefe0dfefe1322fefefe2e26fe15fefe2afe241755fefe78fe2ffecbfefe9bfe4dfe7dfe2fc408fefec8fe58fec2fe4dfefebefe94c4fefe7213fefeb0fe58fefe3203fe2bcb5afefe4bfe20fe6dfe46fefe39fe2a58fefe2e26fefe2d0bfefebbfe2ffe6d62fefe91fe421dfefec0fe2ffe3e70fefec0febbfe2d5efefec2fec0fe5efe13fe10fe0afefe4d149bc6 = true) := ⟨by decide +kernel⟩
private theorem orb_8_ok : NoSol (orbitRem (toFun5 (0,0,0,3,4))) (orbitRem (toFun5 (0,0,0,3,4))) 17 :=
  noSol_of_orbit_validAt (r := (0,0,0,3,4)) (by decide) (validAt_of_checkSubtree chk_8_0.down)
private def chk_9_0 : PLift (checkSubtree (0,0,0,4,3) [(198, true), (155, true)] 0xfefefec036fe0afe17fefe5e7bfe7dfefe62fe856dfefe85fe2e14fefec0fe4efe3dfe2dfe2ffefe60fe131e22 = true) := ⟨by decide +kernel⟩
private def chk_9_1 : PLift (checkSubtree (0,0,0,4,3) [(198, true), (155, false)] 0xfefe16fe69fe5afe4dfe22fefe3efeb217fefe62fe632ffe73fefe4d32fefe497dfefe3f7ffefe4efe62fe6c09fefe9cfe69fe445ffefeb25cfefe62fe22fe4b47fefe7bfe26fefe4b5efe94fefe466dfefe15fe5f482efefe2ffe17fe7dfe5ffe5d2afefe3efebbfefe872ffe262bfefe12fe22fe17fecafe5dfefe992afefeb9853dfefe49fe87fefe44fe4b12fefe2ffebbfe2b22fefe7bfefeb578ba91 = true) := ⟨by decide +kernel⟩
private def chk_9_2 : PLift (checkSubtree (0,0,0,4,3) [(198, false), (39, true)] 0xfefe7dfec3feb2fefeb9b1fe57fefe41fec8fe43fe75fe4e69fefeccfec2fe4b78fefeb0fe98fe5efefeb1fe4e69fefeb0fe9878cbfefec1febffe15fec2fe14fe75fefe2e94fefebefe2ffefe872e91fefe49fe9e17c4 = true) := ⟨by decide +kernel⟩
private def chk_9_3 : PLift (checkSubtree (0,0,0,4,3) [(198, false), (39, false)] 0xfefefe565afe91fefe5afefe255628fefec4fe17feb009fefefec4442cfefe72feaffe69fefe6944fefe87b2fefe15c2fefe15feabfe98fe41cbfefefebe15fefe8d26fe46c42efefe69feb7fe5afe85fefe5efe22affefefeb069feaf17fefe22fe4efefe4226fe85fefebe17c4fefefe5e12fefe5f17fefeb16dfe5afefe4e7bcb3d = true) := ⟨by decide +kernel⟩
private theorem orb_9_ok : NoSol (orbitRem (toFun5 (0,0,0,4,3))) (orbitRem (toFun5 (0,0,0,4,3))) 17 :=
  noSol_of_orbit_validAt (r := (0,0,0,4,3)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_9_0.down) (validAt_of_checkSubtree chk_9_1.down)) (validAt_branch (validAt_of_checkSubtree chk_9_2.down) (validAt_of_checkSubtree chk_9_3.down)))
private def chk_10_0 : PLift (checkSubtree (0,0,1,1,1) [(9, true), (90, true)] 0xfefeb2fe84fe67fefe575efec4fefefea078b0fe72fefe9efe94feb2feac0bfefe17fe48fe34fefeb067fec158fefe2bfe1ffec0fe13fefe5834fefe679436 = true) := ⟨by decide +kernel⟩
private def chk_10_1 : PLift (checkSubtree (0,0,1,1,1) [(9, true), (90, false)] 0xfefe58fecbfec7fecafefe7394fefe12c9fefe5f25fefe466cfefefe57125efefe94fefe9412c4fefe44fe3afe12c6fefe12fe67fec6fefe8d732afefe12fe6afe6ffea1feb5fefe4ec6fefe6f8f34fefe15fefe6f122cfefeb8fec6feb3fe67fefe58feb766fefebcc4fefe0bfe58fe62fe411727 = true) := ⟨by decide +kernel⟩
private def chk_10_2 : PLift (checkSubtree (0,0,1,1,1) [(9, false)] 0xfefeb0fe41fe24fefe56a0feb4fefe0bfe58fec9fe66fe6e02fefe55fefe2866fefe9bfe67fe9108c4fefe5afe55fe91fefe32feb2affefe61fe47fe28fe24fe7b78fefe55fe08fe66c4fefebbfe7bfefe0849fea4c64b = true) := ⟨by decide +kernel⟩
private theorem orb_10_ok : NoSol (orbitRem (toFun5 (0,0,1,1,1))) (orbitRem (toFun5 (0,0,1,1,1))) 17 :=
  noSol_of_orbit_validAt (r := (0,0,1,1,1)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_10_0.down) (validAt_of_checkSubtree chk_10_1.down)) (validAt_of_checkSubtree chk_10_2.down))
private def chk_11_0 : PLift (checkSubtree (0,0,1,1,2) [(30, true), (11, true)] 0xfefebefec7feb8fe2dfe42fefe7870fefe407dfefe8fc6fefe65feaf5bfefe14fe65fe476ffefe66fe2afe14feb3fe41fefe9ec769 = true) := ⟨by decide +kernel⟩
private def chk_11_1 : PLift (checkSubtree (0,0,1,1,2) [(30, true), (11, false), (105, true)] 0xfefe11fe62fe17fe48fe7afec4fefe44c0fe73fefe44fe665efefeb1fe3efe2afe15fe92fefe104158fefe67fe27fe42b5fefe44fe17feb5fe7cb0 = true) := ⟨by decide +kernel⟩
private def chk_11_2 : PLift (checkSubtree (0,0,1,1,2) [(30, true), (11, false), (105, false)] 0xfefeb7fecbfec4fec6fefec4befefe0afe424dfe5dfefebbfecaadfefe78c7fefe62fec4b6fefe78fe8da0fefe28fe4dfe4b63fefefe0a40fec6fefe7bfe394bfefebbc95efefe10fe40fe4cfe5bfebffeb6fefe1042fefe8dc9fe45fefec1fec6fe6736fefec9fe40fe36fe76b558 = true) := ⟨by decide +kernel⟩
private def chk_11_3 : PLift (checkSubtree (0,0,1,1,2) [(30, false), (112, true)] 0xfefe09fe4dfe41feacfe42fefe43c0fefe43fe58fec0fe853efefe94fe6efe3efecbfebf13fefe9bfe47fe554bfefe41febffe320efefe67fe41fe32fefe9afe3e13febcfefe2d0eb7fefe17fefe55b0fe63fe2dfefec6fe1d8dfefe43fe17cb99fefe2bfeb7fe99fe09fe13feacfefe1141fefe13fe9bfefe7f553248 = true) := ⟨by decide +kernel⟩
private def chk_11_4 : PLift (checkSubtree (0,0,1,1,2) [(30, false), (112, false), (111, true)] 0xfefe44fe27fe48fe4dfe13fefe5ec6fecbfefeb1fe8f55fefeabc9fefe42fecafeb1fe8f10fefec6fe55fefe4dabfe4432fefe3dfe10fefe104746fefe0efe4bfe4efec9fefe170afefefe12581034fefe84fe5efe2afe8ffefe9846fefe69fe8ffe9834fefe4286bffefe42fe0bfe5efe4bfefe66b3fefe47feabfe8fb6fefe8f9814 = true) := ⟨by decide +kernel⟩
private def chk_11_5 : PLift (checkSubtree (0,0,1,1,2) [(30, false), (112, false), (111, false), (29, true), (87, true)] 0xfefeb8fe17fe67fe66fec7fea6fefe5ec6fefe5e96fefe9bfe25c4fefefe7b5efec4a0 = true) := ⟨by decide +kernel⟩
private def chk_11_6 : PLift (checkSubtree (0,0,1,1,2) [(30, false), (112, false), (111, false), (29, true), (87, false)] 0xfefec1fec2fe82fe46fe67fefea04efefe82fe63febffec2affefeb1feaffe6bfe17fe98cbfefe17fe67fe66fe63fe8fcafefe6bfe03fe8dfe5cfe0bfefe9817c7fefecbfeb8fe66fe36fefec109fe56fefebefe66c2fefe9134fefe94bdfefe67fe5cfe9efefe17279bc4fefe67fe66fe91fe7dfeb8fe7afe6cfea0fefe8fc7fefeb5fe0a73c9fefec2fe15fe66fe67fe09fe34fe7afefe2afe9bfe6217fefeaffe9bfeb15ec6 = true) := ⟨by decide +kernel⟩
private def chk_11_7 : PLift (checkSubtree (0,0,1,1,2) [(30, false), (112, false), (111, false), (29, false), (120, true)] 0xfefe42fec2fefe86bffec9fefe4dfe92fec7affefe2afe43fe12fec68dfefe8dfe912bfefe24fe43feb2fe67fe0afe3dfe73fefe435efefe73fe2b09fefe439255fefefe57affefeb355fe67a0fefe92fe91fe9efec4fefe478dfefe7afe09fe0afefeb39e5546fefe47febffefeb5c9fefefe8047affefe5efecbfecafe0afefeb32455fefe55fea4c7fefe55fe84fefe2363a04b = true) := ⟨by decide +kernel⟩
private def chk_11_8 : PLift (checkSubtree (0,0,1,1,2) [(30, false), (112, false), (111, false), (29, false), (120, false), (179, true)] 0xfefe67fe03fefe1f46fe40fe7bfe94fe42fefe400bfefe32fe63fecbabfefe40fe5efe94fefe3609fefe4b7bfefe73fe2afe5e0a55fefe9cfe56fe44fe4afe10fe73fefe37a0fefe56fe330bfefe23fe6763fefe56fe0b41feba69 = true) := ⟨by decide +kernel⟩
private def chk_11_9 : PLift (checkSubtree (0,0,1,1,2) [(30, false), (112, false), (111, false), (29, false), (120, false), (179, false), (98, true)] 0xfefeb2fe40fe56fec0fe7dfeacfefe9e5cfefe9e92fea8feadfefe83c1fefefe56b2feb0a0fefe17fe46fefe85323efefe56fe36fec7fe3efe7afe258ffefe69feaffe84fe7dfefe2cfe2967fefec1fe17b8fefebbfec1c6fefe56febbfefe9b3e2458 = true) := ⟨by decide +kernel⟩
private def chk_11_10 : PLift (checkSubtree (0,0,1,1,2) [(30, false), (112, false), (111, false), (29, false), (120, false), (179, false), (98, false), (160, true)] 0xfefe13feb5fe81fe99fefe4e5ffefe672bfefe87c0fefec3fec49bfefe55fe69fe10abfefeb8fe84fe13fecbfefe84c7fefebefe816665 = true) := ⟨by decide +kernel⟩
private def chk_11_11 : PLift (checkSubtree (0,0,1,1,2) [(30, false), (112, false), (111, false), (29, false), (120, false), (179, false), (98, false), (160, false), (125, true)] 0xfefe9bfe56fe65fe09fefeb969fefe17fe6555fefea4c6fe76fefe5efe0b2dfefec2fe9efeab81fefe66fe67feb9fefe1f9bbe = true) := ⟨by decide +kernel⟩
private def chk_11_12 : PLift (checkSubtree (0,0,1,1,2) [(30, false), (112, false), (111, false), (29, false), (120, false), (179, false), (98, false), (160, false), (125, false), (115, true)] 0xfefe12feadfe91fec0feb0fe42fefe6efe3613fefe40fe4b39fefe36fe31fe32fe34fe4409fefe09fe69fefe3655fefe36c6c1 = true) := ⟨by decide +kernel⟩
private def chk_11_13 : PLift (checkSubtree (0,0,1,1,2) [(30, false), (112, false), (111, false), (29, false), (120, false), (179, false), (98, false), (160, false), (125, false), (115, false), (128, true)] 0xfefe9afe17fec1fe66fe67fe98fecafefe4b39fefe03fe58b5fefe72fe6efeab13fefe63fec699fefe41fe3225 = true) := ⟨by decide +kernel⟩
private def chk_11_14 : PLift (checkSubtree (0,0,1,1,2) [(30, false), (112, false), (111, false), (29, false), (120, false), (179, false), (98, false), (160, false), (125, false), (115, false), (128, false), (199, true)] 0xfefefe5e03fefebfaffefeaffe4b0bfefeaffe65fe17fefe87fe174055fefe5efeb9fe17fefe030b69 = true) := ⟨by decide +kernel⟩
private def chk_11_15 : PLift (checkSubtree (0,0,1,1,2) [(30, false), (112, false), (111, false), (29, false), (120, false), (179, false), (98, false), (160, false), (125, false), (115, false), (128, false), (199, false), (146, true)] 0xfefe58fe5efe10fe0bfebefebbfe7ffefe1067fefe0329fefe6974fefe67fefe46c0fe5863 = true) := ⟨by decide +kernel⟩
private def chk_11_16 : PLift (checkSubtree (0,0,1,1,2) [(30, false), (112, false), (111, false), (29, false), (120, false), (179, false), (98, false), (160, false), (125, false), (115, false), (128, false), (199, false), (146, false), (155, true)] 0xfefe58feb2fe5efe82fea8fe13fe29fefe63fec6fe4efe3740fefe67fe94fe40fe83c4 = true) := ⟨by decide +kernel⟩
private def chk_11_17 : PLift (checkSubtree (0,0,1,1,2) [(30, false), (112, false), (111, false), (29, false), (120, false), (179, false), (98, false), (160, false), (125, false), (115, false), (128, false), (199, false), (146, false), (155, false), (196, true)] 0xfefefebe91feaffea1fe46fe76feb5fe85fefe035efefe4dfe6784fefe03fe55b9fefe87fe4efe4dfe4bfe7f0b = true) := ⟨by decide +kernel⟩
private def chk_11_18 : PLift (checkSubtree (0,0,1,1,2) [(30, false), (112, false), (111, false), (29, false), (120, false), (179, false), (98, false), (160, false), (125, false), (115, false), (128, false), (199, false), (146, false), (155, false), (196, false), (168, true)] 0xfefe09fe03fe5ffec6fefea4affefe69fec6b5 = true) := ⟨by decide +kernel⟩
private def chk_11_19 : PLift (checkSubtree (0,0,1,1,2) [(30, false), (112, false), (111, false), (29, false), (120, false), (179, false), (98, false), (160, false), (125, false), (115, false), (128, false), (199, false), (146, false), (155, false), (196, false), (168, false), (185, true)] 0xfefe58fe03feb2fe13fe7ffea9fe5bfefe406efefe5efe695f = true) := ⟨by decide +kernel⟩
private def chk_11_20 : PLift (checkSubtree (0,0,1,1,2) [(30, false), (112, false), (111, false), (29, false), (120, false), (179, false), (98, false), (160, false), (125, false), (115, false), (128, false), (199, false), (146, false), (155, false), (196, false), (168, false), (185, false)] 0xfefecbfecafe9cfe7afefeca67fefeb05efefefeb56909fefefec36956fefefe4d320afefe5efefe40551ffefe5efe0957fefeabfe69fe13fe2891fefe31fe82febffefe5ecbfefe93fe67cafefeca7efefe72fe0bb4affefeabfe28fe5efe09fea4fe29fefe03fe09b8c9fefe56fe15fe9cfefe7b4bfe96fe28feabfefe84fe3409fefe03fe0999fefe03fe4bfeb15ec6fefe67fe5efefecbb2fe2dfefe1358a6 = true) := ⟨by decide +kernel⟩
private theorem orb_11_ok : NoSol (orbitRem (toFun5 (0,0,1,1,2))) (orbitRem (toFun5 (0,0,1,1,2))) 17 :=
  noSol_of_orbit_validAt (r := (0,0,1,1,2)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_11_0.down) (validAt_branch (validAt_of_checkSubtree chk_11_1.down) (validAt_of_checkSubtree chk_11_2.down))) (validAt_branch (validAt_of_checkSubtree chk_11_3.down) (validAt_branch (validAt_of_checkSubtree chk_11_4.down) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_11_5.down) (validAt_of_checkSubtree chk_11_6.down)) (validAt_branch (validAt_of_checkSubtree chk_11_7.down) (validAt_branch (validAt_of_checkSubtree chk_11_8.down) (validAt_branch (validAt_of_checkSubtree chk_11_9.down) (validAt_branch (validAt_of_checkSubtree chk_11_10.down) (validAt_branch (validAt_of_checkSubtree chk_11_11.down) (validAt_branch (validAt_of_checkSubtree chk_11_12.down) (validAt_branch (validAt_of_checkSubtree chk_11_13.down) (validAt_branch (validAt_of_checkSubtree chk_11_14.down) (validAt_branch (validAt_of_checkSubtree chk_11_15.down) (validAt_branch (validAt_of_checkSubtree chk_11_16.down) (validAt_branch (validAt_of_checkSubtree chk_11_17.down) (validAt_branch (validAt_of_checkSubtree chk_11_18.down) (validAt_branch (validAt_of_checkSubtree chk_11_19.down) (validAt_of_checkSubtree chk_11_20.down))))))))))))))))))
private def chk_12_0 : PLift (checkSubtree (0,0,1,1,4) [(94, true), (183, true)] 0xfefe1ffe03fe75fe81fe82fe39fe65fefec132fefe6641fefe7bfec9fefe2d47b1 = true) := ⟨by decide +kernel⟩
private def chk_12_1 : PLift (checkSubtree (0,0,1,1,4) [(94, true), (183, false)] 0xfefec0fe84fe34fec2fe46fe63fefe9bfe99c6fefebfc7fefe039ffefec6fe1214fefec7fe2afe5a42fefec2fe14fec0fe0e66fefe57fe03fe22c9fefe03feaffefe6f98cbfefefeb1fe9903fe5afefe0a55b9fefe03fecbfe69fefe7855b3fefec2fe17feb5fe66fefe2d4efefe172afefe7bb11dfefeaffec6fe99fe63fe67fecbfec4fefe63fe7b4b08 = true) := ⟨by decide +kernel⟩
private def chk_12_2 : PLift (checkSubtree (0,0,1,1,4) [(94, false), (11, true)] 0xfefeb2feaffe55fefe91fe66c9fefeaffe99cbfefec9fe98fe5afeb8fefe5c1ffea4c7fefec0fe99fe1fc6fefe1efec6feaffe55cafefe14fe9efe22fe43fe0efe4bfefec19bc4fefeb2fefe565afe46fefe562213fefefe39b2fe4bfec7fe91fefec7a4fefe81fe39fe9166fefefe4b98fea4fe661e65fefec1fefe0eb2fe41fefe8fc7febefefe66ca69 = true) := ⟨by decide +kernel⟩
private def chk_12_3 : PLift (checkSubtree (0,0,1,1,4) [(94, false), (11, false)] 0xfefe4bfefeb069fefe571dfefe15fe91c4fefe47fec1feb3fe22feca55fefe43fe4efe1ffefe63fe784b08fefe15feaffe5afe47fec9fec4fefe99fe22c6fefeb1fe99cbfefe71fe7bfe46fe4bb5fefeb0fe12fe22feb509fefe78fe4efe7dfefe82fe84fe87feabfe48fe46fec9fe69156658 = true) := ⟨by decide +kernel⟩
private theorem orb_12_ok : NoSol (orbitRem (toFun5 (0,0,1,1,4))) (orbitRem (toFun5 (0,0,1,1,4))) 17 :=
  noSol_of_orbit_validAt (r := (0,0,1,1,4)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_12_0.down) (validAt_of_checkSubtree chk_12_1.down)) (validAt_branch (validAt_of_checkSubtree chk_12_2.down) (validAt_of_checkSubtree chk_12_3.down)))
private def chk_13_0 : PLift (checkSubtree (0,0,1,2,2) [(29, true), (109, true)] 0xfefe12fe66fe2afea6fe82fecbfefe8efe8dfeb1c9fefe17fe8dc6fefec7feb6fe2afe62fefe44c6fefeb5acaffefe73fe66feaffefe99c646 = true) := ⟨by decide +kernel⟩
private def chk_13_1 : PLift (checkSubtree (0,0,1,2,2) [(29, true), (109, false), (198, true)] 0xfefe91fe9bfe15fe63fecafe70fefe9b17fefe9b7afe86fefe3471fefe4efe4bfe177b = true) := ⟨by decide +kernel⟩
private def chk_13_2 : PLift (checkSubtree (0,0,1,2,2) [(29, true), (109, false), (198, false)] 0xfefe09feaffe17fe66fe67fefe7b4efefec3a0fefeaffe58fe99cbfefeaffe04fe8ffe4efe63cafefefe90affe20fe98fe86fefe4bfe828fc7fefe04fe34fe43fe2afefe8fbdfefe5658fefebefe4e66fefebefeb8fe5620c4fefe4efe40fe8dfe65fe36fe56fe1ffefe82c7fefeb2fe8d48c9fefec4feaffefec466fec7fefe0efefe2bc494fefea0fe0efe44fec9b257 = true) := ⟨by decide +kernel⟩
private def chk_13_3 : PLift (checkSubtree (0,0,1,2,2) [(29, false), (179, true)] 0xfefe03fe4efefe324dfefe03cafefeca7bfefe99cbfefe1e9efefe58fe49fe09fe60fe93fe7e4bfefe70fe6dfe58acfefe9efecafe58fe6dfe65fefebf34fefeab36fefec9acfebafefe4efe584169fefebefe0efefea4c7feb7fe0afea0fefe7bfe47fe66fe7e4bfefeb1fe4b58fefe78febafe5863fefe03fe0afe0efe47fe67feb56d55 = true) := ⟨by decide +kernel⟩
private def chk_13_4 : PLift (checkSubtree (0,0,1,2,2) [(29, false), (179, false), (152, true)] 0xfefe12fe13feb2fe70fec4fefe12fe134bfe5dfefe91fe4055fefe91fe0369fefeaffeb1fe7b6ffefea3fe69fe55fe34fe42fefe58bbfe7dfefe34bf17fefe4bfefe3255fe69b0fefe12fe6ffefe3d17fe5bfefe6efe0313fefe5583c7 = true) := ⟨by decide +kernel⟩
private def chk_13_5 : PLift (checkSubtree (0,0,1,2,2) [(29, false), (179, false), (152, false), (19, true)] 0xfefe7bfecafecbfe70fefe9efe15c7fefe15fe4d6dfefe43fecb58fefe9afe15c4fefe6dfe49febbfeb6fe95fefe7b4efec4fe5b67fefe72fe6dfe58c6fefeb7fe6dfe58fefe708dc9fefe80fe67fe6dfebbfefe6e2d47 = true) := ⟨by decide +kernel⟩
private def chk_13_6 : PLift (checkSubtree (0,0,1,2,2) [(29, false), (179, false), (152, false), (19, false), (95, true)] 0xfefe17fe4dfe4efe7bfefe4e3dfe9bfefe2b4bfefeb667fefe4bfe4dfe4efe39fe0ffe1f66fefea0fe66fe1efefea04d78fefec6fe69fe55fe16fec7fefe7847fe7da4 = true) := ⟨by decide +kernel⟩
private def chk_13_7 : PLift (checkSubtree (0,0,1,2,2) [(29, false), (179, false), (152, false), (19, false), (95, false)] 0xfefefe4e40fe73fe7dfe82fefea5fe9bc4fefe32fe41febcfe92fefe9bfe27fec67dc2fefe34feb6fea4fefeabcbfefeb2febcfe4bc2fefec132affefefe2b1efe63fefec1b65bfefeaffe6dfe58fec4fe2afe92fefe4bfec7a4fefe676ffefe78fe2c87bffefe6dfe43fe4bfe81fe48fe71fea2fe5dfefe4bfe43fe288dc9fefec2fe4efe63fe4dfec4fe61fefeb7fe4d81fefec0fe58fe554bfefe15fe3dfeb7fe4b0e9f = true) := ⟨by decide +kernel⟩
private theorem orb_13_ok : NoSol (orbitRem (toFun5 (0,0,1,2,2))) (orbitRem (toFun5 (0,0,1,2,2))) 17 :=
  noSol_of_orbit_validAt (r := (0,0,1,2,2)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_13_0.down) (validAt_branch (validAt_of_checkSubtree chk_13_1.down) (validAt_of_checkSubtree chk_13_2.down))) (validAt_branch (validAt_of_checkSubtree chk_13_3.down) (validAt_branch (validAt_of_checkSubtree chk_13_4.down) (validAt_branch (validAt_of_checkSubtree chk_13_5.down) (validAt_branch (validAt_of_checkSubtree chk_13_6.down) (validAt_of_checkSubtree chk_13_7.down))))))
private def chk_14_0 : PLift (checkSubtree (0,0,1,2,3) [(109, true), (145, true)] 0xfefe4dfe6afefe0312fe67fefeb1fe3d0efe86fe75fe7ffefe49fe784bfefeb0fec6fe67fe6522fefe0efe22fe2746fefe78fe22feb1fecbfefec946ac = true) := ⟨by decide +kernel⟩
private def chk_14_1 : PLift (checkSubtree (0,0,1,2,3) [(109, true), (145, false), (90, true)] 0xfefe43fe1ffe4dfe66febbfe9cfe7afe85fefe40acfefe4d62fefe57fe78fefe2a4042fefe0afecbfe67fefeb0b513fefea4fe03fefeb04b47 = true) := ⟨by decide +kernel⟩
private def chk_14_2 : PLift (checkSubtree (0,0,1,2,3) [(109, true), (145, false), (90, false), (198, true)] 0xfefe8cfe03fe69fe47fe9bfe85fefe9bfe1322fefe99fe0afe47fe8517 = true) := ⟨by decide +kernel⟩
private def chk_14_3 : PLift (checkSubtree (0,0,1,2,3) [(109, true), (145, false), (90, false), (198, false)] 0xfefe57fe17fe66feabfe7afefe36fe8c1ffefe8ffeab6ffefe8cfe390afea6fefe78fe67fe66fefe4d17fefe326eaffefe1ffeaffe94fe83feb546fefeaffe9bfe2dfe4dfe14fe63fea9fefeaf6722fefe66fe67fe17febefeb8fefe1236fefe462dfefe0a44fefe03fe661469fefe03fe46fe44fe4da1fefe03fe22fe17fe94fefe2246fefecbfe4669fefeb5fe22fe46c9ac = true) := ⟨by decide +kernel⟩
private def chk_14_4 : PLift (checkSubtree (0,0,1,2,3) [(109, false), (153, true)] 0xfefe22fe4efe15fe4dfe3efea1fefec769fefe0efe754bfefeaffe43fe9efe6917fefe7823fefefec422fe6941fefec7fe94fefe784b5afefe15fec9fe94fe36febffefe43fe4e1758fefe46fefe70fea0b2fefeb6fec494fefeaffeb3c7fefe692720fefe20fe41feacfe4afeabfe44fefeb37bfefeb0fe4b5afefeafb4cbfefeaafe58fe1efea2fe09fefe15fe175ffefe17fe364bfefe20fe58fe4722c6 = true) := ⟨by decide +kernel⟩
private def chk_14_5 : PLift (checkSubtree (0,0,1,2,3) [(109, false), (153, false), (183, true)] 0xfefe4efe4dfec4fefe18fe9afeb35afefe27fe1269fefe70fec4feb122fefe9afe5afe1efe364bfefe22fe4efe6941fefeb2fec45cfefe20fe36feb3fe4efe1efe09fecafefec991fefe753767fefe20fec0fe81bcfefe82fefe804bfe6ffefe2220fefe17fe0aa447fefeb2fe8dfe58fec4fe20fe1efefe41fe4e69fefe22fe27fec491fefe58fe20fe32febc4dfefe40fe4bfe81fe4dfe41b366 = true) := ⟨by decide +kernel⟩
private def chk_14_6 : PLift (checkSubtree (0,0,1,2,3) [(109, false), (153, false), (183, false), (75, true), (88, true)] 0xfefeacfec2fe67fe17feb1fecafe96fefea4bffefe7bfe65b5fefeb5fe17cbfefea4fe39feb066fefe5afefe65cbfec6fe7336fefeb5fe49fe36fe8dc9 = true) := ⟨by decide +kernel⟩
private def chk_14_7 : PLift (checkSubtree (0,0,1,2,3) [(109, false), (153, false), (183, false), (75, true), (88, false)] 0xfefe27fe12fec9febefefe8d22fefe47a4fefec7fecb69fefe39a2fefe8dfeaffe7678fefe67fe66fe86fe9bfe22c4fefe94fe48fe66cafefefe7bb8fea4fea0fefe6c39fefe39fe7b6665fefe78fe49fe7bfe22c6fefe65fea4fec4feb2fecbfea2fefeacb5fe92fefe66cafefe0e7c5afefeb2fec6fec9fe27fec7fefe94cafefe91c4fefe13fe945afefeb2a3fefe6bfe94fe65fe660a20 = true) := ⟨by decide +kernel⟩
private def chk_14_8 : PLift (checkSubtree (0,0,1,2,3) [(109, false), (153, false), (183, false), (75, false), (78, true)] 0xfefefe6769fe22fe5afec6fefec627fefe40fe58cbfefefea7affe69fe20c7fefe41fe40fe20fe66feb0cafefeb8fe22fe20fe66c4fefeb8fe39fec7fe65c9fefe73fe40feb0a8fefe22fe69fe65fefe66fe5afe9e40fefe40b4b9fefec6fe3dfefe6322fe65fefec1fe22c49bfefefe4740fe41fec780fefe67fe69fec4fec7fefeb8fe67fecb58fefe8f25fefe58c6fefe69fe8ffe3866fefe62fe58fe65fe63a07b = true) := ⟨by decide +kernel⟩
private def chk_14_9 : PLift (checkSubtree (0,0,1,2,3) [(109, false), (153, false), (183, false), (75, false), (78, false), (77, true)] 0xfefe1ffe20fecbfefe815afefe81fefeaccbb2fefeb2c9fefe43fe3efeacfebb58fefe87fe67fec1fefeb69ec4fefefec043c6fefe20fe5afea9febecafefe3efe5afe78fec1fe8fc7fefeaffe2bfe69fe82fe9b5ffefebbfe9efe1ffefec2fe672b7dfefefe2b22fefe7dfe4327fefe27c491fefe86fec9fec4fecbfec6fecafefe9ec7fe3cfefead793dfefe67feb8fe15febffeb6feb9a1fefe8ffea0fefe3efec4fe5a4325 = true) := ⟨by decide +kernel⟩
private def chk_14_10 : PLift (checkSubtree (0,0,1,2,3) [(109, false), (153, false), (183, false), (75, false), (78, false), (77, false), (39, true)] 0xfefe66fe65fec4fefe67feb8fec7feb3fefe6cfe58fe20fe926669fefe13fe20fefe14fe476640fefefec698fe69fe75fecbfefea4fe8fc717 = true) := ⟨by decide +kernel⟩
private def chk_14_11 : PLift (checkSubtree (0,0,1,2,3) [(109, false), (153, false), (183, false), (75, false), (78, false), (77, false), (39, false), (118, true)] 0xfefe39fefe41b8fefe47fe2215fefe9efeb8fe94c1 = true) := ⟨by decide +kernel⟩
private def chk_14_12 : PLift (checkSubtree (0,0,1,2,3) [(109, false), (153, false), (183, false), (75, false), (78, false), (77, false), (39, false), (118, false), (199, true)] 0xfefe74febffe22fea4febbfe56fe5bfefebfb0fefe43fe699efe6afefebffe47fe0afe2bfe22fefe445f20 = true) := ⟨by decide +kernel⟩
private def chk_14_13 : PLift (checkSubtree (0,0,1,2,3) [(109, false), (153, false), (183, false), (75, false), (78, false), (77, false), (39, false), (118, false), (199, false), (196, true)] 0xfefe43fe12fe20fe64fe73fefeb89efefe2066fefebefe9bfe58fefebefe912022 = true) := ⟨by decide +kernel⟩
private def chk_14_14 : PLift (checkSubtree (0,0,1,2,3) [(109, false), (153, false), (183, false), (75, false), (78, false), (77, false), (39, false), (118, false), (199, false), (196, false)] 0xfefeb5fe5afe67fe8dfe09fefe37fe44feb069fefe62fe22affefe7ffe67febbc2fefe2bfe69fefe20b266fefefe8db5fe49fe66fe73fefeb5fe43feb422c9fefeb2fe40fe2bfe12fefeb041fe65fe74fefeb01efe72cbfefe5afe12fe2bfeb9fefec0fec222fe61fefefe41229bc6fefeb8fe67feb0fe22fe6afefe4358fefe6966fefe4cfe48fe0afe41fefe946720ca = true) := ⟨by decide +kernel⟩
private theorem orb_14_ok : NoSol (orbitRem (toFun5 (0,0,1,2,3))) (orbitRem (toFun5 (0,0,1,2,3))) 17 :=
  noSol_of_orbit_validAt (r := (0,0,1,2,3)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_14_0.down) (validAt_branch (validAt_of_checkSubtree chk_14_1.down) (validAt_branch (validAt_of_checkSubtree chk_14_2.down) (validAt_of_checkSubtree chk_14_3.down)))) (validAt_branch (validAt_of_checkSubtree chk_14_4.down) (validAt_branch (validAt_of_checkSubtree chk_14_5.down) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_14_6.down) (validAt_of_checkSubtree chk_14_7.down)) (validAt_branch (validAt_of_checkSubtree chk_14_8.down) (validAt_branch (validAt_of_checkSubtree chk_14_9.down) (validAt_branch (validAt_of_checkSubtree chk_14_10.down) (validAt_branch (validAt_of_checkSubtree chk_14_11.down) (validAt_branch (validAt_of_checkSubtree chk_14_12.down) (validAt_branch (validAt_of_checkSubtree chk_14_13.down) (validAt_of_checkSubtree chk_14_14.down)))))))))))
private def chk_15_0 : PLift (checkSubtree (0,0,1,2,4) [(129, true)] 0xfefe09fe02feabfebbfefe66c9fefe40fe5baffefe4efe6dfefe82a01dfefe03fec9fefe4eaffe1322fefeb8fe66fecbfefeb667fe345afefe27fe4dfecbfeb5feca55fefe03fecafe58fefe27fe4e4169fefe4efeb0fefe4220fefe464d9efefe4dfe69feaffea0fefe6d1f08fefe58fe44fe1ffe40fec7fefea620fefe17fe4e82c1fefec1fe43fe6dfefe58fe1d4efefe56fe4d20fefe9b08c4 = true) := ⟨by decide +kernel⟩
private def chk_15_1 : PLift (checkSubtree (0,0,1,2,4) [(129, false), (75, true), (54, true)] 0xfefefe7349fe48fe75fe46fe84fe14fefe12fe08fefe7bcaabfefeabfeb058fefeabfebe93 = true) := ⟨by decide +kernel⟩
private def chk_15_2 : PLift (checkSubtree (0,0,1,2,4) [(129, false), (75, true), (54, false)] 0xfefe31fe1dfe08fe22fefe5834fefe34feb05afefe82febefefebe91c4fefe27feb3fe9e55fefe40feb369fefeacfe58fefe3491c9fefe48fe87fe14fefefea76f34fefe7b08feb5affefe25fe09fe47fefe476ffefe5a70fefe09fe65fe5afec049fefe47ca32fefe49fe6dfe66feacfefe3c7bfefe8fc7fefe8dfe39081ffefe65fe17fe67fe66fefe5afe7b58fefe65c71e = true) := ⟨by decide +kernel⟩
private def chk_15_3 : PLift (checkSubtree (0,0,1,2,4) [(129, false), (75, false), (78, true)] 0xfefe03fe84fe55fe69fe7bfefe7bfeacc9fefeb0fe03fe99cbfefebefefebe40fe22c4fefefe3440fe6ffe94cafefe40fe0afe7bfefe3469fefe3422fefe98fe17cb58fefe5afeaffec4fec9fefe91feac571dfefe84fec0fe58fe9bfecafefe8d22c6fefe82fe40fe69fe0afe99fe7bfefe409ec7 = true) := ⟨by decide +kernel⟩
private def chk_15_4 : PLift (checkSubtree (0,0,1,2,4) [(129, false), (75, false), (78, false), (77, true)] 0xfefea4fe66feb8fe67fe65fefeb9c7fefebec4fefebbc6fefe5622fefeb0fe58fe6dcbfefeb3fe67fe66fe7bcafefe8ffe90a1fefe46fe43feb5fe22fe66c0fefe20fe58fe6dfe92fe91c9fefefe4620fefeca43fefebec49efefe6dfe15fe17fefe70fe5843fe22fecb99fefeaffe2bfe55fea6fe8dfefe4298fefe87bffe2378 = true) := ⟨by decide +kernel⟩
private def chk_15_5 : PLift (checkSubtree (0,0,1,2,4) [(129, false), (75, false), (78, false), (77, false), (45, true)] 0xfefe46fe40fe69fe03fe08febefe79fe5afe6bfe44fefe87c0fe71fefe47a6fefe1322fefe4cfe66fea47dfefe20fe0afec4fe2794 = true) := ⟨by decide +kernel⟩
private def chk_15_6 : PLift (checkSubtree (0,0,1,2,4) [(129, false), (75, false), (78, false), (77, false), (45, false), (29, true)] 0xfefe67fe17fe66fefe9ec7fec6fe5afefe20fe66c4fefe5ffe03fe40fe57fe82fefe49466d = true) := ⟨by decide +kernel⟩
private def chk_15_7 : PLift (checkSubtree (0,0,1,2,4) [(129, false), (75, false), (78, false), (77, false), (45, false), (29, false), (199, true)] 0xfefe69fe08fe94fe67fe66fefe1322fefe135afefea4fe2a17fefe85fe55feaffe698f = true) := ⟨by decide +kernel⟩
private def chk_15_8 : PLift (checkSubtree (0,0,1,2,4) [(129, false), (75, false), (78, false), (77, false), (45, false), (29, false), (199, false), (105, true)] 0xfefe09fe0efe08fefe6db5febbfefe46fe0920fe74fefe12fe48fe6544fefecafe66fe73b3 = true) := ⟨by decide +kernel⟩
private def chk_15_9 : PLift (checkSubtree (0,0,1,2,4) [(129, false), (75, false), (78, false), (77, false), (45, false), (29, false), (199, false), (105, false)] 0xfefe6dfecafeb2fec4fefeb817fefe12fec467fefe43fea4c6fefe58a6fefe2bfe13fe1798fefe03fe55fec6fec466fefeb7feaffec6fec4fefe6d551ffefe46feb2fec6fefead22fefe22fe91c420fefe03fe43fe20fe2b5afefe8ffeb6fe91fefec0fe086dfe10fecbfefe7bfe40fe2258b5fefe39feb2fe09fe6dfefe1f08fefe0867fefeaffe20fefe41c62263 = true) := ⟨by decide +kernel⟩
private theorem orb_15_ok : NoSol (orbitRem (toFun5 (0,0,1,2,4))) (orbitRem (toFun5 (0,0,1,2,4))) 17 :=
  noSol_of_orbit_validAt (r := (0,0,1,2,4)) (by decide) (validAt_branch (validAt_of_checkSubtree chk_15_0.down) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_15_1.down) (validAt_of_checkSubtree chk_15_2.down)) (validAt_branch (validAt_of_checkSubtree chk_15_3.down) (validAt_branch (validAt_of_checkSubtree chk_15_4.down) (validAt_branch (validAt_of_checkSubtree chk_15_5.down) (validAt_branch (validAt_of_checkSubtree chk_15_6.down) (validAt_branch (validAt_of_checkSubtree chk_15_7.down) (validAt_branch (validAt_of_checkSubtree chk_15_8.down) (validAt_of_checkSubtree chk_15_9.down)))))))))
private def chk_16_0 : PLift (checkSubtree (0,0,1,3,3) [(203, true)] 0xfefe90fe20fefe7b0bfe26fefeb1fe4e5efefeb244fefeb1feb5fe1758fefe4dfe22fe69fe91c4fefeb0feb2fe4dfe09feb9fefe2b585afefeb1fe42fe13fe696dfefeaffe5afec4fe5efefeb06d47fefefe2a17fe5efec4feb4fe14fefe1744fefeb05a99 = true) := ⟨by decide +kernel⟩
private def chk_16_1 : PLift (checkSubtree (0,0,1,3,3) [(203, false), (201, true)] 0xfefe67feb8fe40feb3fe14fefe3efea0b2fea8fefeb2fe4122fefe67fe17fe8fc7fefeb2feb3fefe275e66fefeb5fe15fe67fe426dfefe4efebbfe3bfe7358fefec7feb2fe58fefeb77548fefe66fe22fe65fe44feb4fefe5efe394bfefeb5fe736d91 = true) := ⟨by decide +kernel⟩
private def chk_16_2 : PLift (checkSubtree (0,0,1,3,3) [(203, false), (201, false), (199, true)] 0xfefe36fe22fe67fe32fe17fefe130bfefe6526fefe63a0fefea4fe5afe277dfefebffe8f6ffefe98fe13fe4bfe26c1fefe5afe87fe98fe26c0fefe5efe67fe26fe66fe0bfefebffe0bfe201769fefe42fe17fe4bfe65fefebffe0bfe205a78 = true) := ⟨by decide +kernel⟩
private def chk_16_3 : PLift (checkSubtree (0,0,1,3,3) [(203, false), (201, false), (199, false), (196, true)] 0xfefe4efe43fe44fe84fe85fe47fe58fe7ffefec173fefe126ffe7dfe80fefebefe43fe4efe6322fefe17fe67fe9e20fefe84fe49fe36fe224bfefe15fe40fe1efe56fe4bfefe1426fefe9eb766fefe42fe4bfe57fefebcfea5fe8622fefe17fe6627fefe73fe222091 = true) := ⟨by decide +kernel⟩
private def chk_16_4 : PLift (checkSubtree (0,0,1,3,3) [(203, false), (201, false), (199, false), (196, false), (198, true)] 0xfefe49fe4dfe4efefe7043fefe15fe364bfefe5afe466dfefebbfe4b58fefebbfe4bfefe36145efefeb2fe4dfe1426fefeb2fecafe6dfe5efe58fe83fe85fefe98fe6d2717fefeb2fe99fe26fefe426dfe58fefeb15efefe9b4efefe09fe416322 = true) := ⟨by decide +kernel⟩
private def chk_16_5 : PLift (checkSubtree (0,0,1,3,3) [(203, false), (201, false), (199, false), (196, false), (198, false), (202, true)] 0xfefeb3fe69fefeb640fe41fefe84fe424dfefe4d65fefe84fe394bfefe22fe69fe344efefe22fe69fe6d46fefe6975fefe40fe67fe4bfe42fe65fe285afefe7bfe67fe69fe4dfe6cfeb3fe48fefeb3fe097394 = true) := ⟨by decide +kernel⟩
private def chk_16_6 : PLift (checkSubtree (0,0,1,3,3) [(203, false), (201, false), (199, false), (196, false), (198, false), (202, false)] 0xfefeccfe12fec0fefe7041fefe22fe690bfefe66fe1426fefeb2fe69fe4620fefe0efec0fefebe67feb16dfefec0fe12fe4efe4bfebb58fefe66fe4efe14fefe86bf5efefe69feb2fe73fea0fe10fe63fe2afe36fe24fefecca6fefe1778b8fefe4efe4dfe4bfeb1fe58fefeb0b2fefe4bfe6d135afefea0fefea067fe28fe27fefe4dbcfebdfefe665efefeafbafefe69a6fefe69fea024c2 = true) := ⟨by decide +kernel⟩
private theorem orb_16_ok : NoSol (orbitRem (toFun5 (0,0,1,3,3))) (orbitRem (toFun5 (0,0,1,3,3))) 17 :=
  noSol_of_orbit_validAt (r := (0,0,1,3,3)) (by decide) (validAt_branch (validAt_of_checkSubtree chk_16_0.down) (validAt_branch (validAt_of_checkSubtree chk_16_1.down) (validAt_branch (validAt_of_checkSubtree chk_16_2.down) (validAt_branch (validAt_of_checkSubtree chk_16_3.down) (validAt_branch (validAt_of_checkSubtree chk_16_4.down) (validAt_branch (validAt_of_checkSubtree chk_16_5.down) (validAt_of_checkSubtree chk_16_6.down)))))))
private def chk_17_0 : PLift (checkSubtree (0,0,1,3,4) [(201, true)] 0xfefe6ffeb2fe6dfe1dfe69fefe1322fefeb3feb7feb266fefeb0fe9bfe47fe8fc7fefefe73b5fe1e58fefe8efeb1fe34fec1fe0efe4291fefe78fe65fe6708 = true) := ⟨by decide +kernel⟩
private def chk_17_1 : PLift (checkSubtree (0,0,1,3,4) [(201, false), (152, true)] 0xfefe5afeb1fefebdc6fe1dfec3fe20fefebb58fefeb0fe12fe83fefe2017fe48c7fefe46fe176dfefe9efe91c4fefe7bfe20fe26fefe266f8ffefe12fe17fe6ffe46fe5acb = true) := ⟨by decide +kernel⟩
private def chk_17_2 : PLift (checkSubtree (0,0,1,3,4) [(201, false), (152, false)] 0xfefec3fefe12cbfefe12fe9bc4fefe58c6fefe0bfe15fe4469fefe08fe1dfec6fefea469fefea4fe0a5517fefe65fec2fe15fe58fe6dfefe7bfe15b2fefe14fea427fefe0bfe15fe91feb7c466fefe6dfe5efe58fefe1e0bfe20fefe58b5fe6afefea47dfefe36feb5fe72fe56135afefe4efec3fecbfec7fe6dfefe20c4fefe8dc6fefe41fe67fec463fefe56fe13fec40b22 = true) := ⟨by decide +kernel⟩
private theorem orb_17_ok : NoSol (orbitRem (toFun5 (0,0,1,3,4))) (orbitRem (toFun5 (0,0,1,3,4))) 17 :=
  noSol_of_orbit_validAt (r := (0,0,1,3,4)) (by decide) (validAt_branch (validAt_of_checkSubtree chk_17_0.down) (validAt_branch (validAt_of_checkSubtree chk_17_1.down) (validAt_of_checkSubtree chk_17_2.down)))
private def chk_18_0 : PLift (checkSubtree (0,0,1,4,3) [(120, true), (90, true)] 0xfefe41fe4dfe98fe72fecafefefeb64d67fe92fefe92fe2b48fefe25fe24fe6756fefeb2fe4dfefec742fe0926fefefe6dfefe4db2b0fe98cbfefeb6feb2feb3fec7fe1ffefe145efefe39764b = true) := ⟨by decide +kernel⟩
private def chk_18_1 : PLift (checkSubtree (0,0,1,4,3) [(120, true), (90, false)] 0xfefe6dfebefe14fec6fefe42fe1448fefeac70fefe3efe5efe814efefe14fe17c7fefe46febffe4efefe672afe70fefe275cfefe14fec4fec96691fefe17fe73fefe4efe17affefe91c9b8fefe9efe3efe3bfe6dfea1febbfefec494fefe26fe65fe17fe6dfefe4214affefec4feaffec798fefe42fefe7391c94dfefe91febffe5efe17fefe271ffebafefe3afe92fea0fe6faffefe91c9fefe91fefe915e394b = true) := ⟨by decide +kernel⟩
private def chk_18_2 : PLift (checkSubtree (0,0,1,4,3) [(120, false), (34, true), (196, true)] 0xfefe8dfe9bfe4efefea591fecbfefe2afe9bfe4efeb667fefe9bfebefec1fefebec226 = true) := ⟨by decide +kernel⟩
private def chk_18_3 : PLift (checkSubtree (0,0,1,4,3) [(120, false), (34, true), (196, false)] 0xfefe91fe8dfe43fe82fe44fe1ffefe4473fe7ffefe4370fefeb1fe6dfeb8fe14fecafeb4affefe84feadfeb1febbfec03dfefeaffe1ffe9179fefe26fe6dfe43fec0fefe6dfe47af67fefeaffe62fe99fe3dfe86fefe14fe9e26c7fefe66fecafec7fefeb1cbfe1efefe0963fefec7fe67fe15fe63c9acfefe85feaffe1efe15fea4fe8dfe86febafe09fe3bfe81fe73fefec032fefe9b60fefebbfeb1fe84fe4efe4799c6 = true) := ⟨by decide +kernel⟩
private def chk_18_4 : PLift (checkSubtree (0,0,1,4,3) [(120, false), (34, false), (105, true)] 0xfefe35fe2afe76fefe174dfe4bfeabfefe9415fefe1566fefe27cbfefe35fe17fe9ec7fefefe5d1e44fefe44fe392cfefe17fe66fe67fecbfefe5fc74efefe39feacfe10fe66fefe5ffe27fe57feb743fefe39fe66feb7145efefe56fec7fe48fefe564efe73fefe34fe435eb3fefec1feb2feaffe4bfeb1feb0fe81fe73fefe27fe1f41fefe2afe1e42fefe12befefe41fe99feb1fe1efeb8176d = true) := ⟨by decide +kernel⟩
private def chk_18_5 : PLift (checkSubtree (0,0,1,4,3) [(120, false), (34, false), (105, false)] 0xfefe40fe83feabfefe12fec491fefe4bc6fefe5ffe40fefe36feacfe4315fefe94fe39feb7fe9bc466fefe4bfe4dfefe9bc4fefe9bc6fefe90fe43fe35fe2a2717fefe15fe09fec7feabfec4fe83fefe1599fefe13fe43febe67fefe70fe13b0fefe66fe17fe09fe1ffefeb667fecbfec0fe83fefe67b040fefe49fefe7043fefe6ffe3940fe7dfe83fefeb1fe98cb5e5a = true) := ⟨by decide +kernel⟩
private theorem orb_18_ok : NoSol (orbitRem (toFun5 (0,0,1,4,3))) (orbitRem (toFun5 (0,0,1,4,3))) 17 :=
  noSol_of_orbit_validAt (r := (0,0,1,4,3)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_18_0.down) (validAt_of_checkSubtree chk_18_1.down)) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_18_2.down) (validAt_of_checkSubtree chk_18_3.down)) (validAt_branch (validAt_of_checkSubtree chk_18_4.down) (validAt_of_checkSubtree chk_18_5.down))))
private def chk_19_0 : PLift (checkSubtree (0,0,2,2,4) [(115, true)] 0xfefe8ffeb5feadfe94fefe82c1fe34fe32fefe4bfeb3fe0a36fefe1efe4efe1dfe9444fefe0afe58fe94fefe36c1fefe4bb539fefe7bfefe4d6dfefe9e20fefe83c146 = true) := ⟨by decide +kernel⟩
private def chk_19_1 : PLift (checkSubtree (0,0,2,2,4) [(115, false), (119, true)] 0xfefe14fe22fe17fe70fecafe6dfeadfefe2cfe6912fefe4bfe2b5afefec2fec1fe91c4fefe14fec4feaf6ffefeb5feb7fe22c9fefe14fe4bfe22fefe2d9efe6dfefe8fca47 = true) := ⟨by decide +kernel⟩
private def chk_19_2 : PLift (checkSubtree (0,0,2,2,4) [(115, false), (119, false)] 0xfefe16fe4efefe3dfe62feb8fefea4c917fefe14feb5fe4bfec4fe70fefe5f1d2efefe12fe7dfe70fe08fefe126ffefe12fe08b82ffefec8fe58fecbfe42fe57fefeb3cafefe9efe7dc4fefe2bfe5809fefeb7fe08c9fefe70fe49fe81fe40fefe3d6fb667fefebefe58fe03feb6fe55fec9feaffefe6941fec1fefe1d44fefefec63efe27c0fefe20fe6d46fefefe492dfe277dfefe2dfe81febcfe14fefe0e70b766 = true) := ⟨by decide +kernel⟩
private theorem orb_19_ok : NoSol (orbitRem (toFun5 (0,0,2,2,4))) (orbitRem (toFun5 (0,0,2,2,4))) 17 :=
  noSol_of_orbit_validAt (r := (0,0,2,2,4)) (by decide) (validAt_branch (validAt_of_checkSubtree chk_19_0.down) (validAt_branch (validAt_of_checkSubtree chk_19_1.down) (validAt_of_checkSubtree chk_19_2.down)))
private def chk_20_0 : PLift (checkSubtree (0,0,2,3,4) [] 0xfefe55fe08fefeaffea4fec41dfefefe4049feb6fe2efefe47fea4784bfefe9afe18fe66fe67fe2ffefe4b2efe77fefe5ffe8117fe6afefe4efe6941fefecafec7fe73fea82009 = true) := ⟨by decide +kernel⟩
private theorem orb_20_ok : NoSol (orbitRem (toFun5 (0,0,2,3,4))) (orbitRem (toFun5 (0,0,2,3,4))) 17 :=
  noSol_of_orbit_validAt (r := (0,0,2,3,4)) (by decide) (validAt_of_checkSubtree chk_20_0.down)
private def chk_21_0 : PLift (checkSubtree (0,0,2,4,3) [(145, true)] 0xfefe4dfe49fe7cfe99fe77fe7ffe1ffefe3673fe8ffe63fe70fefe5e39fefe222bfefe6ffe4b47fefe22fe2a67fefe4efe4bfe4dfe6627fefec4fe4bfe6d2ffefe87fe48fe73fe4efefe426dfefe739444fefe46fe4efefe3e4dfe98fefe4dc4fefe7bfebf4b78fefe27fe26fe22fe2fc7fefe66fe0efe77fec7fefeb7fe13fe4122fefeb5feb8feb16dfefe6dfe4bfe7378c9 = true) := ⟨by decide +kernel⟩
private def chk_21_1 : PLift (checkSubtree (0,0,2,4,3) [(145, false), (95, true)] 0xfefe36fe66fefe15c6fe7bfefe4efe4baffefe3efeaf4dfefefe7d9bbbfefeaffe472ffefe77fe8dfe67b6fefe9efe6ffea0fefec0c6fefe9bfeaf4b2efefe09fe0afe56fe26fe7cfe03fe66fefe5e7bfe7dfe57fefeb070fe80fefe4efeb9fe264469fefefea0fe4daffefe4e69fefeb89bfefe81fe692a17 = true) := ⟨by decide +kernel⟩
private def chk_21_2 : PLift (checkSubtree (0,0,2,4,3) [(145, false), (95, false), (179, true)] 0xfefe18fe44fe90febefe72fe17fefe406ffe46fe5bfe7efefe5eacfefe1463fefe15feac6dfefe98fe56fe0afea065fefe7dfe5efe562dfefe78feb5bafefe36fe5efec7fe6dfe6673fefe22fe69fe5a2f = true) := ⟨by decide +kernel⟩
private def chk_21_3 : PLift (checkSubtree (0,0,2,4,3) [(145, false), (95, false), (179, false), (71, true)] 0xfefefe2640fe86fecafe98febbfefe411ffec6fefe2682fefe5eb1fefe15fe5afefe7865fe14fe81fecb4bfefe40fe41fe4b2dfefe80fea4fe6ffec02f = true) := ⟨by decide +kernel⟩
private def chk_21_4 : PLift (checkSubtree (0,0,2,4,3) [(145, false), (95, false), (179, false), (71, false)] 0xfefe22fe5afeb9fefe77bffefecbabfefecafe40fe4bfe1efe84b6fefe42feaffe5efec4feb0fe3b2efefec1feaffe3bfec9feabfe9efe2efefeb0fe13fecb5afefeadfeca3e4dfefe5efe22fe2ffe09fe7bfefe434dfefe437dfefe63fe5efe174efefefe15992ec6fefeb7fe4efefe4eaffec4fefe0dfe3e4dfefec0c6fefe0efe5ab0fefeb6fe2d7dfefe27fe4dc966 = true) := ⟨by decide +kernel⟩
private theorem orb_21_ok : NoSol (orbitRem (toFun5 (0,0,2,4,3))) (orbitRem (toFun5 (0,0,2,4,3))) 17 :=
  noSol_of_orbit_validAt (r := (0,0,2,4,3)) (by decide) (validAt_branch (validAt_of_checkSubtree chk_21_0.down) (validAt_branch (validAt_of_checkSubtree chk_21_1.down) (validAt_branch (validAt_of_checkSubtree chk_21_2.down) (validAt_branch (validAt_of_checkSubtree chk_21_3.down) (validAt_of_checkSubtree chk_21_4.down)))))
private def chk_22_0 : PLift (checkSubtree (0,0,3,2,2) [(61, true), (111, true)] 0xfefe8ffeb6fe6dfefe86bffeadfefefe4676fe7410fefebffe42feb6fec066 = true) := ⟨by decide +kernel⟩
private def chk_22_1 : PLift (checkSubtree (0,0,3,2,2) [(61, true), (111, false)] 0xfefe23feaffeb0fec4fe85fefefe344eadfefeb5c9fefeb2a0fefe5536fefeaffeb3fe86fe8fc7fefe4ffe4efe77fe0afe69fe74fefe72a6fefead4dfefe037013fefeaffeb5fe60fe73fefe20c4fefebffe20c7fefe4efe20feb5fec9ad12fefec8fe65fecbfefe20fe1dc4fecafefeb7c9fefe0efe4e58fefec085feb4fefeada6fefefe86bffe8fc766fefecafeb2fe58fe85fefe4bfe4dfe4ea4fefea4fe6dfe661dc6 = true) := ⟨by decide +kernel⟩
private def chk_22_2 : PLift (checkSubtree (0,0,3,2,2) [(61, false), (43, true), (145, true)] 0xfefe6dfe20fe62fefe1dfec781fefe44fe2d77fefe43fefe093458fefe09fe77c4 = true) := ⟨by decide +kernel⟩
private def chk_22_3 : PLift (checkSubtree (0,0,3,2,2) [(61, false), (43, true), (145, false), (119, true)] 0xfefe58fecafeb2fec4feb6fec9fe98fe25fe82fec7fefe40feaf42fefe4470fe80fefe43fe9e7dfefe60fe32a8fefec7fe208ffefe48fecafec4fe55fec9fe344b = true) := ⟨by decide +kernel⟩
private def chk_22_4 : PLift (checkSubtree (0,0,3,2,2) [(61, false), (43, true), (145, false), (119, false)] 0xfefe82fe1efec2fe6ffe1dfe85fe73feacfefe49fe44c7fe9cfefec0a8fefe326efefe1dfe551ffefe6efe3e41fefe1dfe94fe6d57fefe4bfe4e62fefe81fec7fefe9832fefe60fe703e4dfefeb7fefe5bc7fe29fec0fefe09fe10208ffefeb4fe46fefe5bfe5781fefeb558fe6fcbfefec6febefe9efeadfe8ffefe55fe5bfe4e817d = true) := ⟨by decide +kernel⟩
private def chk_22_5 : PLift (checkSubtree (0,0,3,2,2) [(61, false), (43, false), (30, true), (105, true)] 0xfefeb8fe27fe5ffe98fefe1377fe73feb3fefe9e7cfefe9cfec191fefe65b6fefe7afe82fe344efefe9efe2dfe277dfefe20fe4e41fefe58fe92fe99fe34fe4610 = true) := ⟨by decide +kernel⟩
private def chk_22_6 : PLift (checkSubtree (0,0,3,2,2) [(61, false), (43, false), (30, true), (105, false)] 0xfefeb2fea6fe7bfe0afe74febefefec49efefe2094fefe5dbbfefe98fe58b5fefe8dfe0f63fefe8cfec6a5fefe57fe9910fefefea41660fefe10feaf5bfefe78fe12fe36fe20fe7e47fefec2fe4dfe2efefe582dfeb37dfefe77fec6feb3fe84fec4bffefe58fe77fe49fe47fefe77fe43fe658dfe74c9 = true) := ⟨by decide +kernel⟩
private def chk_22_7 : PLift (checkSubtree (0,0,3,2,2) [(61, false), (43, false), (30, false), (70, true)] 0xfefe47fe55fe69fe66fefe57fe2efefe44c41dfefeb3fe8fcafefe2efe8fc7fefe6ffe49fe56fefec66258fefe47fe7afea9fe66fefe6387fe23fe3efefe1f73fefe497d6dfefe2efe49fe10fe16fe1dfeabfeb3fe0efefe12fe7afe5677fefebffe9ec7fefe9e5c20fefe34fe13fe62fe03fe3efefe342efefe3efeb766fefe6d73fefe7ffeb8fe667bfefe3ffe9efe27fec4fe3e20fefe81fe79fe32284d = true) := ⟨by decide +kernel⟩
private def chk_22_8 : PLift (checkSubtree (0,0,3,2,2) [(61, false), (43, false), (30, false), (70, false), (198, true)] 0xfefe4dfefe124bfe4efefeb2fe0920fefe03fe4dfe1d6dfefe1d34fefe4286fefeb7fe2a70fefe43fe86feaffe34feb558fefe6323fefe48fe4efea4fe2dfefe434dfe57fefe99fe1d44fefefe7ba4fe1f4b2efefe27fe36fe32fe48fe10fefe92fe2efe6d1d9b = true) := ⟨by decide +kernel⟩
private def chk_22_9 : PLift (checkSubtree (0,0,3,2,2) [(61, false), (43, false), (30, false), (70, false), (198, false), (75, true)] 0xfefe2efefe63feb677fefe49fec966fefe48fe77fe477bfefe1ffe2efeb2fec9b8fefe87fe8fc7fefe49fe1dfefebd8fc4fefeb3fe48feabfec432fefe47fec7feacfe77fea2fefe1dc434fefe66fe2efe77fec4fefeb5fe77c9fefe2ecb58fefe12fe91fe78feb7fefe4813fefe78befefe77cafea4fefe24fec7fecb2efefe2efeb3fecafefea7391f55 = true) := ⟨by decide +kernel⟩
private def chk_22_10 : PLift (checkSubtree (0,0,3,2,2) [(61, false), (43, false), (30, false), (70, false), (198, false), (75, false), (72, true)] 0xfefe6dfeb8fecafec7fefe42c9fefe9bc4fefe4298fefe81cbfefeb9fe84fecbfeb3fefebf99fefe7c1dfec9fe25fefea41f2efefe43fe55fe1dfe69fefe13b677 = true) := ⟨by decide +kernel⟩
private def chk_22_11 : PLift (checkSubtree (0,0,3,2,2) [(61, false), (43, false), (30, false), (70, false), (198, false), (75, false), (72, false), (158, true)] 0xfefe4efe43fe6ffe7dfefe24fe4055fe73fefe1dfeb844fefe41fe3e70fefefe471dfe4efe4daffefec7fe77fe2afefe4944fe99fefe434d20fefe4efe4dfe55fefefe5c661dfefe1dfe4d20c4 = true) := ⟨by decide +kernel⟩
private def chk_22_12 : PLift (checkSubtree (0,0,3,2,2) [(61, false), (43, false), (30, false), (70, false), (198, false), (75, false), (72, false), (158, false), (85, true)] 0xfefe47fe6dfe4ffec7fecbfeb6fefe78fe43fe3efeadfe794dfefefec2fe8540feacfead4efefefe6f40fecbabfefefe4e40fe6dfe992afefefe3440fe94fe6d2dfefe40fe66fe0ffec7fecbfecafefe362afefe43fe6db31f = true) := ⟨by decide +kernel⟩
private def chk_22_13 : PLift (checkSubtree (0,0,3,2,2) [(61, false), (43, false), (30, false), (70, false), (198, false), (75, false), (72, false), (158, false), (85, false), (115, true)] 0xfefe41fe82fefe1dfe094efefe364dfefefe7a4efefe1494fefeadb544 = true) := ⟨by decide +kernel⟩
private def chk_22_14 : PLift (checkSubtree (0,0,3,2,2) [(61, false), (43, false), (30, false), (70, false), (198, false), (75, false), (72, false), (158, false), (85, false), (115, false), (77, true)] 0xfefec1feaffeb8fec9fecbfecafefe2e87fefe56fe87a0fefe16fe77fe87fe58fe70fefe99cbfefe2efe58b843fefec9fe1dfe69feaffebbfe78fefe811ffe2566 = true) := ⟨by decide +kernel⟩
private def chk_22_15 : PLift (checkSubtree (0,0,3,2,2) [(61, false), (43, false), (30, false), (70, false), (198, false), (75, false), (72, false), (158, false), (85, false), (115, false), (77, false), (78, true)] 0xfefe40fec7fecafefe9bc4fefe40cbfefe40fe58c9fefe8ffeb2fe58fefe40fe43fe6dfeacfe2703fefe56b3fefe033769fefeadfe7afe66fefeb2fec7fe6daffefe9bc4fefe58fe57ac1dfefec1fec7fe38fe29fe25fefe69cbfefe56cafefe41c97b = true) := ⟨by decide +kernel⟩
private def chk_22_16 : PLift (checkSubtree (0,0,3,2,2) [(61, false), (43, false), (30, false), (70, false), (198, false), (75, false), (72, false), (158, false), (85, false), (115, false), (77, false), (78, false)] 0xfefec7fec4feb8feb7fecafecbfefe61fec42afefe77fe49fe70c9fefe56fe6afe77fea9fecbfecaaffefefe3703feaffe2afefe03fe6f40fe61fefe0314fefe56fe20b3fefefe1427fe77fefe2756feb04169fefe41fe44fe2dfe66feb5fefec9fecafec7fecbaffefe8dfe770afefe45fe6d1ffefe6dfe82c4fefeafa91d = true) := ⟨by decide +kernel⟩
private theorem orb_22_ok : NoSol (orbitRem (toFun5 (0,0,3,2,2))) (orbitRem (toFun5 (0,0,3,2,2))) 17 :=
  noSol_of_orbit_validAt (r := (0,0,3,2,2)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_22_0.down) (validAt_of_checkSubtree chk_22_1.down)) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_22_2.down) (validAt_branch (validAt_of_checkSubtree chk_22_3.down) (validAt_of_checkSubtree chk_22_4.down))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_22_5.down) (validAt_of_checkSubtree chk_22_6.down)) (validAt_branch (validAt_of_checkSubtree chk_22_7.down) (validAt_branch (validAt_of_checkSubtree chk_22_8.down) (validAt_branch (validAt_of_checkSubtree chk_22_9.down) (validAt_branch (validAt_of_checkSubtree chk_22_10.down) (validAt_branch (validAt_of_checkSubtree chk_22_11.down) (validAt_branch (validAt_of_checkSubtree chk_22_12.down) (validAt_branch (validAt_of_checkSubtree chk_22_13.down) (validAt_branch (validAt_of_checkSubtree chk_22_14.down) (validAt_branch (validAt_of_checkSubtree chk_22_15.down) (validAt_of_checkSubtree chk_22_16.down)))))))))))))
private def chk_23_0 : PLift (checkSubtree (0,0,3,4,2) [(75, true), (57, true)] 0xfefe2cfe66fe77feb9feb0fe56fefe0e2efe28fefe0973fefe10fe62fe7778fefeacfe48fe7afe78fe73fe7d5efefefeac4992 = true) := ⟨by decide +kernel⟩
private def chk_23_1 : PLift (checkSubtree (0,0,3,4,2) [(75, true), (57, false), (99, true)] 0xfefefe2877fea0fe40fec0fefe7b56fefe401ffe70fefe78feac34fefeabfe8f36 = true) := ⟨by decide +kernel⟩
private def chk_23_2 : PLift (checkSubtree (0,0,3,4,2) [(75, true), (57, false), (99, false), (31, true)] 0xfefe49fec4fec7fecbfec6fefe49b7fefec4befe5bfefe0efe99fea42e = true) := ⟨by decide +kernel⟩
private def chk_23_3 : PLift (checkSubtree (0,0,3,4,2) [(75, true), (57, false), (99, false), (31, false), (42, true)] 0xfefe12fe48fe27fe5ffecafefea42bfe47fefe94c4fefefe694899 = true) := ⟨by decide +kernel⟩
private def chk_23_4 : PLift (checkSubtree (0,0,3,4,2) [(75, true), (57, false), (99, false), (31, false), (42, false), (176, true)] 0xfefeb6fe49fe2efe8ffefe2ecbfe84fefe3270 = true) := ⟨by decide +kernel⟩
private def chk_23_5 : PLift (checkSubtree (0,0,3,4,2) [(75, true), (57, false), (99, false), (31, false), (42, false), (176, false)] 0xfefe47fe3cfec9fe32fefe8756fe6bfefe1efec4fec6fe29fec949fefefe49b226fefe49fe1efe466dfefe3dfe77fe91fe29fefea4fec62e48fefe0afe2efec4cbfefe47fe77fe48fec78ffefe03fe0afe57fe76feac38fefe47fe4870fefefe9149fe48fecbfec9fefe8ffeb16f34fefe7bfe47fe12fe35fe34fefeb894cafefe49fe34feb2fe6bfe7dfe8ffefe7bb1fefe1efe788dfefe47fe25562d = true) := ⟨by decide +kernel⟩
private def chk_23_6 : PLift (checkSubtree (0,0,3,4,2) [(75, false)] 0xfefe1dfe56fe0afefe86bffefec1a6fefe41fe03fe70fe1efefeb7fe4877fefe92fea6b8fefeccfe49fe426d69fefe9bfeb2fe48fe2bfefe9b2efe73fefe77feb1fe9bfe27feb0b7fefeb2feb7fe478dfefeb7fe42fe77fefeb5fe151dfeb16dc9fefeb8fe6dfe1dfefe6d2efefebe66fefebefe12fefe4a4877fefec1fe779efefe40fe1dfeb8fe46fe82fe84fe9226fefe83fe77fe26fefe92fe9e1d9bc4 = true) := ⟨by decide +kernel⟩
private theorem orb_23_ok : NoSol (orbitRem (toFun5 (0,0,3,4,2))) (orbitRem (toFun5 (0,0,3,4,2))) 17 :=
  noSol_of_orbit_validAt (r := (0,0,3,4,2)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_23_0.down) (validAt_branch (validAt_of_checkSubtree chk_23_1.down) (validAt_branch (validAt_of_checkSubtree chk_23_2.down) (validAt_branch (validAt_of_checkSubtree chk_23_3.down) (validAt_branch (validAt_of_checkSubtree chk_23_4.down) (validAt_of_checkSubtree chk_23_5.down)))))) (validAt_of_checkSubtree chk_23_6.down))
private def chk_24_0 : PLift (checkSubtree (0,1,2,3,4) [] 0xfefefe2bfe2e03fefefe3d2a6f = true) := ⟨by decide +kernel⟩
private theorem orb_24_ok : NoSol (orbitRem (toFun5 (0,1,2,3,4))) (orbitRem (toFun5 (0,1,2,3,4))) 17 :=
  noSol_of_orbit_validAt (r := (0,1,2,3,4)) (by decide) (validAt_of_checkSubtree chk_24_0.down)
private def chk_25_0 : PLift (checkSubtree (0,1,2,4,3) [] 0xfefe27fe3dfefe17fefe137722fefe5afe69feaffefe99cbfefeb0c7fefe47fe6d67fefe6528fefe99fe9bc6fefebbfe67fe8744fefe22fe94c4fefe0afe69b3fefe5ffe76fe27fefe992614fefe5ffe7bfe36fe484b2e = true) := ⟨by decide +kernel⟩
private theorem orb_25_ok : NoSol (orbitRem (toFun5 (0,1,2,4,3))) (orbitRem (toFun5 (0,1,2,4,3))) 17 :=
  noSol_of_orbit_validAt (r := (0,1,2,4,3)) (by decide) (validAt_of_checkSubtree chk_25_0.down)
private def chk_26_0 : PLift (checkSubtree (0,1,3,2,2) [(129, true)] 0xfefe4bfe8afe89fe88fefea0fe58b8fefe16fec78ffefe4bc9fefeb9feb846fefe69fe98cbfefe20fe1dc4fefe2bfefe20b8fe91fefea078fefe32cb4dfefe4bfe43fe20fe57fe1ffe89fefe1dc9fe6ffefeb756fe70fefe20fe6dfec4fe784d66fefefec4b8fe58fea0fefe2bfe4498fefe3bfe1d66fefeabfe58fe1d7b4e = true) := ⟨by decide +kernel⟩
private def chk_26_1 : PLift (checkSubtree (0,1,3,2,2) [(129, false), (75, true)] 0xfefec4fec6fefe8dc9fe8afefe87cbfefe55cafefe0afe1f6dfefe8ac7fefe56fe8afe7610fefe55fe0efefe1e58fefe65a07bfefe35fe0efea057fefe2bfeb2fe12fe1dfe55fefeb7fe12feb558fefe8ffe55ca77 = true) := ⟨by decide +kernel⟩
private def chk_26_2 : PLift (checkSubtree (0,1,3,2,2) [(129, false), (75, false), (136, true)] 0xfefeb1feb2fe10fe1dfe73fe84fefe2afefe774348fefe20c7fefecab6fefe46fe03fe77feb369fefe1dfe69fe584efefe45fe77fefe37c0fec98dfefe8ffe40fe32fe74fefe466dfefe45b355 = true) := ⟨by decide +kernel⟩
private def chk_26_3 : PLift (checkSubtree (0,1,3,2,2) [(129, false), (75, false), (136, false)] 0xfefe47fe4afe49fefeccfe63fec74efefe6dfeb8fec6fec7fefeab324dfefe58fefe804efe4d34fefe66feaffea9feb3fefeb0cbfefe8dc6fefe40fe69c7fefec7fec6feb1c08afefe1dfe55fefe1daffe85fe13fecafefebffe772dfefec6fe772bfefe47fe1efe58feb0fe4169fefeb2fe78feca4dfefe03fe69fe0afe6ffefebbfe7758fe783489 = true) := ⟨by decide +kernel⟩
private theorem orb_26_ok : NoSol (orbitRem (toFun5 (0,1,3,2,2))) (orbitRem (toFun5 (0,1,3,2,2))) 17 :=
  noSol_of_orbit_validAt (r := (0,1,3,2,2)) (by decide) (validAt_branch (validAt_of_checkSubtree chk_26_0.down) (validAt_branch (validAt_of_checkSubtree chk_26_1.down) (validAt_branch (validAt_of_checkSubtree chk_26_2.down) (validAt_of_checkSubtree chk_26_3.down))))
private def chk_27_0 : PLift (checkSubtree (0,1,3,4,2) [] 0xfefe42fefeae40fefe77fe66fe2efe2bfe2afefeb7c9fefe77cafefeb7fe1ffeb8feb5fe426dfefe48feb7feb8fecbfeb63288fefe87fec7fe8afecafefe8dc6fefe87cbfefefebe49fe8a66fefec6feb8fecafecb2efefe36fe12fec4feb3fe49fefead0a77fefe49fefeb777feacc9fefecafe77fefea4c7fecbb9fefec2fe5efe66fefec2fe7877fefeb2fe5e2efefeadca7b4b = true) := ⟨by decide +kernel⟩
private theorem orb_27_ok : NoSol (orbitRem (toFun5 (0,1,3,4,2))) (orbitRem (toFun5 (0,1,3,4,2))) 17 :=
  noSol_of_orbit_validAt (r := (0,1,3,4,2)) (by decide) (validAt_of_checkSubtree chk_27_0.down)
private def chk_28_0 : PLift (checkSubtree (0,2,1,1,1) [(65, true), (155, true)] 0xfefefe5a43fe66fe6cfefe3a84fefe39fe3a89fefe84fe8908fefe14fe43fefe7d1ffefe14c627 = true) := ⟨by decide +kernel⟩
private def chk_28_1 : PLift (checkSubtree (0,2,1,1,1) [(65, true), (155, false), (137, true)] 0xfefe3cfe98fe38fe9dfe87fe70fefe6648fe6bfe6afefe66fea5c4fe7efefe56fe03feaffeb05afefe7cfe70fe08c6 = true) := ⟨by decide +kernel⟩
private def chk_28_2 : PLift (checkSubtree (0,2,1,1,1) [(65, true), (155, false), (137, false)] 0xfefe84fe9efe81fe0afe09fe10fe17fefe848ffe24fe6bfefea35dfefe66fe1f5efefec6fec4fec7bffefe9874fefec06cfefe2dfe8d7dfefe7cfe4329fefe43fe84fe66fe29feb0fe8fcafefe7cfe6efe17fefe841ffefe6e81fe99cbfefe27fe8dfec0fefec00efeb0fefeb01370fefe15fefe5a03fefe156a25 = true) := ⟨by decide +kernel⟩
private def chk_28_3 : PLift (checkSubtree (0,2,1,1,1) [(65, false), (90, true), (16, true)] 0xfefe03fe3efec4fe13fe34fefe1efe98fe3e58fe7dfefe6763fe7afefe78fe3efea5b0 = true) := ⟨by decide +kernel⟩
private def chk_28_4 : PLift (checkSubtree (0,2,1,1,1) [(65, false), (90, true), (16, false), (185, true)] 0xfefe56fe5efe36fe99fe81fe62fe2bfefe4bfec7c2fefe33fecafefec789fefe13c20bfefe13b4 = true) := ⟨by decide +kernel⟩
private def chk_28_5 : PLift (checkSubtree (0,2,1,1,1) [(65, false), (90, true), (16, false), (185, false)] 0xfefe9cfe4afe0bfe63fe9ffe17fefe12fe2a67fe70fefe1efeb745fe76fefe3efe8944fefe4c38fefe0bfe6665fefe58feb6b5fefe2bfe3bfe2d87fefe0bfe67fe65fe38fe63fe444bfefe94fec1fe65fe67fe27fe44c4fefe03fe58fe2bfefe364bfe70fefe1e98cbfefe1efe5dfe09fefe5efe589bc6fefe0bfe17fe66fecafe8dfefe0367fefeafc78f = true) := ⟨by decide +kernel⟩
private def chk_28_6 : PLift (checkSubtree (0,2,1,1,1) [(65, false), (90, false), (50, true)] 0xfefe12fe3efeaffefeaf4bfe6cfefe58c6fec7feb7fefec1fe94c4fefeb2fe58fe8dfefeaf6f34fefe70fec6fefe8f5b03fefe5cfe12fe88feb0fec1fecafeb3fe57fe91fefe0a9f55fefefea0affefe5767fe1ffec9fefefe8594c4fefec699fefe6cfe700a08fefe3dfec4fe03fe70fe25fefe66fe57fefe7217feb3550e = true) := ⟨by decide +kernel⟩
private def chk_28_7 : PLift (checkSubtree (0,2,1,1,1) [(65, false), (90, false), (50, false), (201, true)] 0xfefe09fefe0917fe66fe24fe6bfefeb855fe7afefe78a0fefe66fe4bacfefeb5fe1ffe2afe6267fefeb257fefe0bfe12fe17c7fefe62fefeac0bfefe67581efefe58feacfe0efefe360891 = true) := ⟨by decide +kernel⟩
private def chk_28_8 : PLift (checkSubtree (0,2,1,1,1) [(65, false), (90, false), (50, false), (201, false), (196, true)] 0xfefe88feaffe9bfefe27fe12feb8fe46fe5855fefe57fe67fe6bfe58fefebec2fefe8836fefe5713fefe9bfe1ffe1e0b08 = true) := ⟨by decide +kernel⟩
private def chk_28_9 : PLift (checkSubtree (0,2,1,1,1) [(65, false), (90, false), (50, false), (201, false), (196, false)] 0xfefe55feaffe1efefe5517fefe15fe89fe46fec2fe78fefe3d0e66fefec3fe08fe17feb9fefea078b8fefe78fe4afefeb066fefe55fe5f17fefeb0a2fefeb0fe17fe1e98fefe0bfe1756cbfefec2fe89fe6bfe88fefec255fefe0b1efefec1fec2fe6308fefe08feba9bfefec2fec1feb2fe1ffe62fefe999b17c6 = true) := ⟨by decide +kernel⟩
private theorem orb_28_ok : NoSol (orbitRem (toFun5 (0,2,1,1,1))) (orbitRem (toFun5 (0,2,1,1,1))) 17 :=
  noSol_of_orbit_validAt (r := (0,2,1,1,1)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_28_0.down) (validAt_branch (validAt_of_checkSubtree chk_28_1.down) (validAt_of_checkSubtree chk_28_2.down))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_28_3.down) (validAt_branch (validAt_of_checkSubtree chk_28_4.down) (validAt_of_checkSubtree chk_28_5.down))) (validAt_branch (validAt_of_checkSubtree chk_28_6.down) (validAt_branch (validAt_of_checkSubtree chk_28_7.down) (validAt_branch (validAt_of_checkSubtree chk_28_8.down) (validAt_of_checkSubtree chk_28_9.down))))))
private def chk_29_0 : PLift (checkSubtree (0,2,1,1,2) [(11, true), (196, true)] 0xfefe9efeb2fe65fe1ffefebefe9b94fefebf91fe7ffefebe82fefe99fe81cbfefe94fe660efefec1fe65a0fefe8ffec2fe5cfe871e = true) := ⟨by decide +kernel⟩
private def chk_29_1 : PLift (checkSubtree (0,2,1,1,2) [(11, true), (196, false), (30, true)] 0xfefefe618ffe15fefe15fe7d40fefecafe8836fea2fefe60fe70fe5b65fefe5b63fefe14fe0e6ffefe2afe66fefea082fefec798fefe94ca69 = true) := ⟨by decide +kernel⟩
private def chk_29_2 : PLift (checkSubtree (0,2,1,1,2) [(11, true), (196, false), (30, false)] 0xfefec2fe89fe88fefe6566fefe9463fefe84fe66feb7fe98fe63b2fefebbfefec0b2fe89fe84fefec0fe849bc6fefec2fe47fe89fe36fe17fe66fe2afe34fe3bfefe9e3dfefe8884fefe899dc7fefeb7fe67fe9bfe81fefeb765fec7fefeb2fe65feb4acc9fefeaffec6fe69fe17fefefebeb366fefeb6fe6967fefe55fe8ffe944bcafefe13feaffe99fe69fe17fefe63accb = true) := ⟨by decide +kernel⟩
private def chk_29_3 : PLift (checkSubtree (0,2,1,1,2) [(11, false), (179, true)] 0xfefe32feb8fe17feabfebefe90fec7fefe12fe6367fefe1efeb87bfefe73fe6794fefe32fe8dfefe033e70fefe40fe88fe7142fefebefeb8fe89fe3efe84fecbfefe9cb7fefe03acfefe27fe6f41fefe14fe67fe4163fefeb5ba69fefecafe24fe0afeabfe6ffe88fe58fe73febafefe23fecafea063fefe1ffe12fe2dfe655efefe4bfea3fea07b55 = true) := ⟨by decide +kernel⟩
private def chk_29_4 : PLift (checkSubtree (0,2,1,1,2) [(11, false), (179, false), (19, true)] 0xfefefe9bc6fec9fe55fec4fe69fea9fefe15abfefe5873fefe6efeabfe96fe56cbfefe3bfe3afe6587fefe6efe40fe88c7fefe15fe88fec1fe4bfefeb16a36fefec9fe6efec4fec7feab70fefe6efe32fe03fe72feb5fe36fefe9efeb262fefe88c4fefe6efe2afe55fe6958fefeabfefec18884fefeb2fe58c967 = true) := ⟨by decide +kernel⟩
private def chk_29_5 : PLift (checkSubtree (0,2,1,1,2) [(11, false), (179, false), (19, false), (85, true)] 0xfefe90fe5ffec4feacfe67fefe0aabfefec2fec1c7fefe62fe88fec2fecbb2fefe40fe15fe1efeb058fefe12fe4bfe81fe47fe99fefe32665efefec2fec1feca94fefe32fe0afe48fe85fefe2cfe3287c0fefe88fec7fecafe58fe5e3dfefe39feb1fe3dfe5cfec4fe8ffefeb9c7fefe6fab1f = true) := ⟨by decide +kernel⟩
private def chk_29_6 : PLift (checkSubtree (0,2,1,1,2) [(11, false), (179, false), (19, false), (85, false)] 0xfefe67feaffefeb0cbfefec9feaffe88c7fefefe3ebefe60fe0efefe9b81c4fefeb2fecafe99fefe9f8dc6fefe66fe03fecafe84fefeabcbfefe31c7fefe03febec4fefe31fe4bfe92c9fefe03fe9bc6fefefec703fecbfe41fe66fec1fec9fefe39fefe394114695e = true) := ⟨by decide +kernel⟩
private theorem orb_29_ok : NoSol (orbitRem (toFun5 (0,2,1,1,2))) (orbitRem (toFun5 (0,2,1,1,2))) 17 :=
  noSol_of_orbit_validAt (r := (0,2,1,1,2)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_29_0.down) (validAt_branch (validAt_of_checkSubtree chk_29_1.down) (validAt_of_checkSubtree chk_29_2.down))) (validAt_branch (validAt_of_checkSubtree chk_29_3.down) (validAt_branch (validAt_of_checkSubtree chk_29_4.down) (validAt_branch (validAt_of_checkSubtree chk_29_5.down) (validAt_of_checkSubtree chk_29_6.down)))))
private def chk_30_0 : PLift (checkSubtree (0,2,1,1,3) [(203, true)] 0xfefe89fe17feabfe42fefe4388fefeabfeb069fefeaffe5a13fefefe71b2fe9efe41fe5afeab0bfefeb0fe5afe3bfe17fefeb0fe1769fefe7142feac58fefe58fe0bfe17fe13fe91fefe9187c4fefefe6b0afeb7fefe2457fefeb0feb703fefeb16f5efefeaffeb2fe17fe7bfefe5eabfefeb057fefe36c4fefe78fe13feacfeb95a4bfefe5afea2fe7efefe1f5efe70fefe14b4fefeaffec4fe6917fefe14fe17fe41ab99 = true) := ⟨by decide +kernel⟩
private def chk_30_1 : PLift (checkSubtree (0,2,1,1,3) [(203, false), (196, true)] 0xfefebdfe15fe5efe64fefeb8b9fefeb8fe6722fefefebe67feb82afefe94fe220bfefea4fec1fe94fe82fe7647fefe4bfefe94fe128836fefeb8feaffe47fe80fec0fe9efe7ffefe22bf89fefebffec2fe88fe94fefebe27fefebe56fe6bfefe15b766fefefeb8c1fe27fe69fe22fefebe67fea0fe13fefebefe882584fefe81fe17febefe0afefec094fefe88fe6736fefeb8fe44fe82fefebe67229b = true) := ⟨by decide +kernel⟩
private def chk_30_2 : PLift (checkSubtree (0,2,1,1,3) [(203, false), (196, false), (34, true), (19, true)] 0xfefecafec6fe89fe47fefec641fefec6feca67fefe82fe98c7fefeb7fe15feacfefe8d67c9 = true) := ⟨by decide +kernel⟩
private def chk_30_3 : PLift (checkSubtree (0,2,1,1,3) [(203, false), (196, false), (34, true), (19, false)] 0xfefec3feaffe42fe0efe84fe41fefe82feaf89fefe84fe4bfe82c2fefefe60feabaffe63febefe82fefe82fe638fcafefe09fe5efe67fe1efeacfe46fefe8dfe5e4bfe71fefe7cfe09fe5e41c9fefeadfec2fe89fe88fe44fefebb5efecafefe99fe8d17fefea5fefe09fe5e9b41c6fefe17fe6ffec2fec1fec9fefeb2fe8f0bfefe9b41c7 = true) := ⟨by decide +kernel⟩
private def chk_30_4 : PLift (checkSubtree (0,2,1,1,3) [(203, false), (196, false), (34, false), (90, true)] 0xfefec3feb0fe62fe34fefe36fe32c1fefe88c0fefe4265fefe3663fefe89fe87fec1fe42fefec51040fefe57fe58fe4bfefeb913c2fefe9bfe63feb3fe5efefeb5fe3667c9fefe40fec2fe13fefec25efefe43fe5efec188c6fefe40fe88feb6fec1fea2fe63fefe6ffe1398fefe40fefe9e130bfefe40febcb0fe85c7fefe15fe17fe66fefe10fe1367fe8ffefe40fe4b0bfefebefe4bfe94abca = true) := ⟨by decide +kernel⟩
private def chk_30_5 : PLift (checkSubtree (0,2,1,1,3) [(203, false), (196, false), (34, false), (90, false), (105, true), (187, true)] 0xfefe67fe66fefe6217fefec7fe145efec9fefec1fe5efebffefe2717c6 = true) := ⟨by decide +kernel⟩
private def chk_30_6 : PLift (checkSubtree (0,2,1,1,3) [(203, false), (196, false), (34, false), (90, false), (105, true), (187, false)] 0xfefe1ffeb8fe81fe70fe82feb9fefe8efe27feb0cafefeb2fe0bfe7bfefeb3ca89fefe64fe66fe89fefec00afefecab3fefecafeb3fe81feb56712fefe12fecafe0bfe88fefe3c1f84fefefe94cafefeb3fe0b66fefe41fe1267befefebffec6fe82fe89fe84fec9fefe8ffeb8ca17fefefe6712fe58fe5efe99fefe890bfefe12fe3dfe3efe8217c7fefefeca43fe82fe4bfe81fe14fefeca56fefe42fe66c9fefe12fe17c7ac = true) := ⟨by decide +kernel⟩
private def chk_30_7 : PLift (checkSubtree (0,2,1,1,3) [(203, false), (196, false), (34, false), (90, false), (105, false), (143, true)] 0xfefe70fe24fefec6feb80afe92fe6ffe9cfefe400bfefec6fec94bfefec9fe88fe87fefe6f98c7fefe78fe88fefec71784fefea1fe4bfeabfeb4fe42ca = true) := ⟨by decide +kernel⟩
private def chk_30_8 : PLift (checkSubtree (0,2,1,1,3) [(203, false), (196, false), (34, false), (90, false), (105, false), (143, false), (187, true)] 0xfefe94febffefe4bc9fefec9fe5f58fefe57fec7fe4bfeb45efefe9cfe17fefe9c88fefe92fe5ffe88fe1558fefe88fefe8ec2fe895ec6 = true) := ⟨by decide +kernel⟩
private def chk_30_9 : PLift (checkSubtree (0,2,1,1,3) [(203, false), (196, false), (34, false), (90, false), (105, false), (143, false), (187, false), (201, true)] 0xfefe9cfebefefe5eb8fefebe92fec7fefe78fe17fe12fe0efe57fe56b2fefe78fefe78b573fefefe0391febdfe1fb1fefefeb5b8fe66fe487bfefe36fe91fe70fe42fe62fefe665eac = true) := ⟨by decide +kernel⟩
private def chk_30_10 : PLift (checkSubtree (0,2,1,1,3) [(203, false), (196, false), (34, false), (90, false), (105, false), (143, false), (187, false), (201, false)] 0xfefe88fe15fe67fe27fe42fefe9e0bfefeccfe7bfe8858fefe66fec2fe6ffeb85efefe5efe88fe0bfe87fea0b2fefeaffeb8fe27fe12fe65fe9dfe7bfe82fe6bfefe66a6fefefe124bfefe6566abcafefe66fe88fe65fe98fe7bfefe98fe6712fefebffe88fefe882717c7fefec0fe58fe0bfec2fefe58febd13fefeb266fefe91bafefe88c1fefebefe15cafefefeb103fe0afe665efefe5ffe88fefe329bfefe4027feca17c6 = true) := ⟨by decide +kernel⟩
private theorem orb_30_ok : NoSol (orbitRem (toFun5 (0,2,1,1,3))) (orbitRem (toFun5 (0,2,1,1,3))) 17 :=
  noSol_of_orbit_validAt (r := (0,2,1,1,3)) (by decide) (validAt_branch (validAt_of_checkSubtree chk_30_0.down) (validAt_branch (validAt_of_checkSubtree chk_30_1.down) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_30_2.down) (validAt_of_checkSubtree chk_30_3.down)) (validAt_branch (validAt_of_checkSubtree chk_30_4.down) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_30_5.down) (validAt_of_checkSubtree chk_30_6.down)) (validAt_branch (validAt_of_checkSubtree chk_30_7.down) (validAt_branch (validAt_of_checkSubtree chk_30_8.down) (validAt_branch (validAt_of_checkSubtree chk_30_9.down) (validAt_of_checkSubtree chk_30_10.down)))))))))
private def chk_31_0 : PLift (checkSubtree (0,2,1,4,3) [(95, true), (128, true)] 0xfefe36fe9efec6fefe3dfe42affefecafec769fefe69fe98cb = true) := ⟨by decide +kernel⟩
private def chk_31_1 : PLift (checkSubtree (0,2,1,4,3) [(95, true), (128, false), (54, true)] 0xfefeacfeb3feb0fe84fefeb089fe73fe3bfefe73fe43fe26fe6afe3d88fefea0fe6dfec1c6fefea0fe1762fefeabfe67fe66fe17fe394b = true) := ⟨by decide +kernel⟩
private def chk_31_2 : PLift (checkSubtree (0,2,1,4,3) [(95, true), (128, false), (54, false)] 0xfefe4bfefeb069feb8fec4fe29fefeb7c9fefeb4fec49bfefeb05dfefe69b9fefea0feacfefec18982fefe4875fefeb2fe6dfefe6da062fefeb6fefeb369fefeb64bcafefe31fe89fe99fe62feadfefe6998c7fefefebb5efe6dfe82feadfefe17fe9b99c6fefe6dfe5efefe1742fefea299fefe31fe5e4bcbfefe14fec7fefeacfe9bb2fefe488dfea0fefe66cafefec7feb2fe0a8226 = true) := ⟨by decide +kernel⟩
private def chk_31_3 : PLift (checkSubtree (0,2,1,4,3) [(95, false)] 0xfefefe146ffefe6cfeb1fe9bfec1feb0fe64febefe8ffefe17a4fefe12fe9973fefefe5e8efe6ffe9e3409fefe75fe3dfec4feaafe74fe72fe2dfefebefec173fefe39fe6dfe34fefe853e10fefe27fe34fe46fe9efefe44108156fefe1efe12fe96fefea1b6fefefe741798fefe13fec4fe7d915c = true) := ⟨by decide +kernel⟩
private theorem orb_31_ok : NoSol (orbitRem (toFun5 (0,2,1,4,3))) (orbitRem (toFun5 (0,2,1,4,3))) 17 :=
  noSol_of_orbit_validAt (r := (0,2,1,4,3)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_31_0.down) (validAt_branch (validAt_of_checkSubtree chk_31_1.down) (validAt_of_checkSubtree chk_31_2.down))) (validAt_of_checkSubtree chk_31_3.down))
private def chk_32_0 : PLift (checkSubtree (0,2,3,1,1) [(43, true), (8, true)] 0xfefefe7d49fe81fe39fe84fe88fe7bfea1fe9dfefe42feaffec477fefe1ffe778dfefe6afe77fe8144fefe32fe64fefe3277fefe914457 = true) := ⟨by decide +kernel⟩
private def chk_32_1 : PLift (checkSubtree (0,2,3,1,1) [(43, true), (8, false)] 0xfefefeb2c6fecbfecafec9fefe81fe0bc4fefe2962fefec6fe49fe3efec958fefeaffe98c7fefefe6faffe1efefe4803fe9bfe7cfefe0ebf77fefe81fe49fe89fe4bfe88fefe87fec177fefeaccb55fefe9cfe8dfec2fe9bfe6ffe3efeb5fefeb6cafefe56b9fefe48fe3e44fefe2afeb6feb564fefe88fe89fefec744c1fefeb0fe98fe44feabcb5a = true) := ⟨by decide +kernel⟩
private def chk_32_2 : PLift (checkSubtree (0,2,3,1,1) [(43, false), (54, true), (61, true)] 0xfefe42fe94fe46fe6ffe62fe58fe09fefe73fe13adfefea4c6fefec4fe99fec9fecafe5f66 = true) := ⟨by decide +kernel⟩
private def chk_32_3 : PLift (checkSubtree (0,2,3,1,1) [(43, false), (54, true), (61, false), (132, true)] 0xfefeb1fec6fec4fe56fec9fe8ffefeadcafe33fec7fefe5fa0fefe88fe992a = true) := ⟨by decide +kernel⟩
private def chk_32_4 : PLift (checkSubtree (0,2,3,1,1) [(43, false), (54, true), (61, false), (132, false)] 0xfefeacfe89fefeab4bfefe4bc4fefea4fe2ec6fefeacfe4bfe7bfe8dc9fefeacfefeab4bfe94cafefe49fec2fe8dfefeacbe66fefe82fe62fe65a0fefe42feb8fe08fe66fe87fe6ffefe42c6fefefe2e4333fefec4c188fefe88fe0afefe154bfe8dfefec49473fefe88fe2efeacfefeacb9fefeabfe58feac4bcbfefe42fe43fe2efe0bfea4fe0efefe6f4bc7 = true) := ⟨by decide +kernel⟩
private def chk_32_5 : PLift (checkSubtree (0,2,3,1,1) [(43, false), (54, false), (85, true), (71, true)] 0xfefe0efe12fecafe6ffe58fefe2d0bfefec157fefecafe8884fefe8f2cfefe2efe2dfe9dfeab5efefe6efe5ffe99fefec762b9 = true) := ⟨by decide +kernel⟩
private def chk_32_6 : PLift (checkSubtree (0,2,3,1,1) [(43, false), (54, false), (85, true), (71, false), (185, true)] 0xfefe09fe0afe1efe03fe3dfefe661ffe6ffefe42cbfefe437cfefebeb4fefe5ffe66fe0aa0 = true) := ⟨by decide +kernel⟩
private def chk_32_7 : PLift (checkSubtree (0,2,3,1,1) [(43, false), (54, false), (85, true), (71, false), (185, false), (61, true)] 0xfefefe0e66fe12fe89fe85fefebbfecaabfe71fefe1fadfefe12c7 = true) := ⟨by decide +kernel⟩
private def chk_32_8 : PLift (checkSubtree (0,2,3,1,1) [(43, false), (54, false), (85, true), (71, false), (185, false), (61, false)] 0xfefe12fe66fecbfea4fe14fe86fe73fec7fe80fefefebb661ffefeb7fecbb2fefe0afe41fe1efe5e9bfefeb3fe27fe0acafefec9fec282fefe12fe1ffe6637fefe0afe0e7cfefe12fe48fe66fefeb781fe87fec6fe7389fefe99fe66fecafefe278fbefefe03fecafe3efe7ffefeb65810fefe4bfeb2fe84fe44fe41fe6ffe73fec798fefe12fe89fefe929bfefec1febe66c4 = true) := ⟨by decide +kernel⟩
private def chk_32_9 : PLift (checkSubtree (0,2,3,1,1) [(43, false), (54, false), (85, false), (201, true)] 0xfefeb2feb6feaffe13fefe03fe575efefefe41b20bfefeb2acfefeb272fefe77fe2efe78fe8fc7fefe0323fefe77feb8fe3dfefe62bbfefe101e58fefe5efefe0eb2fefe9258feb6fefe8214fe45fe6cfefe92be66fefe27fe08fe58fe46fe7bfe6ffefeb76afe75fea0fec7fefefeacb4be91 = true) := ⟨by decide +kernel⟩
private def chk_32_10 : PLift (checkSubtree (0,2,3,1,1) [(43, false), (54, false), (85, false), (201, false), (66, true)] 0xfefecbfec6fec1fe5efe3efe6cfefe139efe25fefefe2ac494fefe6ffe66fe9efe10fe2efefe5efe7efefe5eb05a03fefe08fe66fefe0bfeb05afefea5441efefe03fe9efefeb177fefe5ffe442efefe86fe4966fefe1efe9981fefe6ffe9efe10fe8808af = true) := ⟨by decide +kernel⟩
private def chk_32_11 : PLift (checkSubtree (0,2,3,1,1) [(43, false), (54, false), (85, false), (201, false), (66, false), (198, true)] 0xfefe5afe84feb7fe46fefe5a89fefe5afe0bcafefebbfe09fefe348958fefeaffe5afe9bfe0efefe0efe99892efefe14fe58febefe70fe10fe5a66fefebbfe4bfe89fecafefe891efefe4388fefe5e1408fefec2fe2efe96fe10fe3dfe29fefebffe588dfefe58fe2e89a4 = true) := ⟨by decide +kernel⟩
private def chk_32_12 : PLift (checkSubtree (0,2,3,1,1) [(43, false), (54, false), (85, false), (201, false), (66, false), (198, false), (110, true)] 0xfefe77fe66fe89fe2efe82fe81fefecbfe58fec7fecafefe65fe0ea0af = true) := ⟨by decide +kernel⟩
private def chk_32_13 : PLift (checkSubtree (0,2,3,1,1) [(43, false), (54, false), (85, false), (201, false), (66, false), (198, false), (110, false), (196, true)] 0xfefeb8fefe0377fefeb82efe73fefe2ecbfe25fefe56fe439bfefe77fe2efe5afe73febf89fefe58fe0bfe88fefe4089fe9bfefe8939fefe81febcb766fefec2fe27fe88fe10fe41fefec189fefebffe8991fe9f08 = true) := ⟨by decide +kernel⟩
private def chk_32_14 : PLift (checkSubtree (0,2,3,1,1) [(43, false), (54, false), (85, false), (201, false), (66, false), (198, false), (110, false), (196, false), (202, true)] 0xfefeb8fe12fe76fe82fefeb82efefe03fe49feb766fefe03feb777fefe94fe77fe66fe3eabfefe12fe66fefec2b8feb7fe280b = true) := ⟨by decide +kernel⟩
private def chk_32_15 : PLift (checkSubtree (0,2,3,1,1) [(43, false), (54, false), (85, false), (201, false), (66, false), (198, false), (110, false), (196, false), (202, false), (203, true)] 0xfefeb2fe40fe46fe4bfe3efe57fec0fe63fe74fefe2e98fefeb1fead82fefeb25ffefe4bfe6ffe41fe7cfe72abfefe2efe15fe81fe3efe7cfe45fefebba458 = true) := ⟨by decide +kernel⟩
private def chk_32_16 : PLift (checkSubtree (0,2,3,1,1) [(43, false), (54, false), (85, false), (201, false), (66, false), (198, false), (110, false), (196, false), (202, false), (203, false)] 0xfefefec188feadfe0bfefe77fe88fe32fe665efefe77fe66feb858fefebcfe58fefe5866fe7dfefe65a0c2fefeb7fe4bfe88fe5ffe82fe46fefec3fe56fe660bb2fefe15fe14fe65fe63fe62fe2dfefe8146fefeccfe09fec158fefe772389fefec2fe88fe99fe5efe58fe3dfefe560bfefe885ffefe40fec1fefe982e89fefe8928fefea1fe46fefe340b8ffefe5afe3efe2efefe5a89a4c7 = true) := ⟨by decide +kernel⟩
private theorem orb_32_ok : NoSol (orbitRem (toFun5 (0,2,3,1,1))) (orbitRem (toFun5 (0,2,3,1,1))) 17 :=
  noSol_of_orbit_validAt (r := (0,2,3,1,1)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_32_0.down) (validAt_of_checkSubtree chk_32_1.down)) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_32_2.down) (validAt_branch (validAt_of_checkSubtree chk_32_3.down) (validAt_of_checkSubtree chk_32_4.down))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_32_5.down) (validAt_branch (validAt_of_checkSubtree chk_32_6.down) (validAt_branch (validAt_of_checkSubtree chk_32_7.down) (validAt_of_checkSubtree chk_32_8.down)))) (validAt_branch (validAt_of_checkSubtree chk_32_9.down) (validAt_branch (validAt_of_checkSubtree chk_32_10.down) (validAt_branch (validAt_of_checkSubtree chk_32_11.down) (validAt_branch (validAt_of_checkSubtree chk_32_12.down) (validAt_branch (validAt_of_checkSubtree chk_32_13.down) (validAt_branch (validAt_of_checkSubtree chk_32_14.down) (validAt_branch (validAt_of_checkSubtree chk_32_15.down) (validAt_of_checkSubtree chk_32_16.down)))))))))))
private def chk_33_0 : PLift (checkSubtree (0,2,3,4,1) [(90, true), (176, true)] 0xfefeb2fe98fe09fe3efe70fe6cfe5dfefe03cafea0fefe6dfe2642fefeb2fec7fe6dfe4bfebcfefe41fead7778fefe78fe3ffe4480 = true) := ⟨by decide +kernel⟩
private def chk_33_1 : PLift (checkSubtree (0,2,3,4,1) [(90, true), (176, false), (42, true)] 0xfefe03fe34fe43fefe6481fec6fefe03fe1e6dfefe6dfe78b3fefefe6d36fec113 = true) := ⟨by decide +kernel⟩
private def chk_33_2 : PLift (checkSubtree (0,2,3,4,1) [(90, true), (176, false), (42, false), (98, true)] 0xfefe9efe89fe3efefeb8fec6b2fefefecbb1fe81fe136dfefe3ec9fefe98fe89c7fefe9efefe4113fe6d36 = true) := ⟨by decide +kernel⟩
private def chk_33_3 : PLift (checkSubtree (0,2,3,4,1) [(90, true), (176, false), (42, false), (98, false), (72, true)] 0xfefe03fe98fe34fe2efe63fec7feb3fe41fefe9842fefe8dfeb9fe09a4fefe03fe09fe3afe7ffefec1b677 = true) := ⟨by decide +kernel⟩
private def chk_33_4 : PLift (checkSubtree (0,2,3,4,1) [(90, true), (176, false), (42, false), (98, false), (72, false)] 0xfefec4fe56fe89fe39fefe6111fefe09c9fefe81fe56fe4bcbfefec0fe8dc6fefe26fe4bcafefeb8fe99fe5efe26fe7bfeabfec12efefe4bfe89fec0feacfefe1e65fefeb72dfefeb6ca77fefe7bfe34fe43fe82fe79fe26fefe96fe3ea4c7fefe03fe1efe34fefe03fe09feacfe8ffe88feb5156dfefe43fe89feb7feacfe26feb1fe29fefe03fe89b6fefecafe3efebeb366fefefe6d15fe65fe14fe66fecbfe8480 = true) := ⟨by decide +kernel⟩
private def chk_33_5 : PLift (checkSubtree (0,2,3,4,1) [(90, false), (141, true)] 0xfefefebcc4feb2fec6fecafe45fec7fefefe7013fe6377fefe5ffe43fec2feb22efefe77fe2efec6fefe43fe63085efefe08fe77fefeb82efefec7a4fefebcc4fefe1ffefe08888426fefe09fe08fe70fe3bfec7fefeb2fe7b4bc9 = true) := ⟨by decide +kernel⟩
private def chk_33_6 : PLift (checkSubtree (0,2,3,4,1) [(90, false), (141, false)] 0xfefeaffefeb8fe26fe5ec3fefe2efe77feb9fefe77af57fefe14fe08fecafefeb865fe57fefe9fb1fefe5efea07bc6fefe81fe26fe1ffeacfefe26fe2b91fefefec1b8fecb2efefe43fe12fe9177fefe63fe84a0c4 = true) := ⟨by decide +kernel⟩
private theorem orb_33_ok : NoSol (orbitRem (toFun5 (0,2,3,4,1))) (orbitRem (toFun5 (0,2,3,4,1))) 17 :=
  noSol_of_orbit_validAt (r := (0,2,3,4,1)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_33_0.down) (validAt_branch (validAt_of_checkSubtree chk_33_1.down) (validAt_branch (validAt_of_checkSubtree chk_33_2.down) (validAt_branch (validAt_of_checkSubtree chk_33_3.down) (validAt_of_checkSubtree chk_33_4.down))))) (validAt_branch (validAt_of_checkSubtree chk_33_5.down) (validAt_of_checkSubtree chk_33_6.down)))
private def chk_34_0 : PLift (checkSubtree (1,0,0,0,0) [(75, true), (8, true)] 0xfefe1ffe03fe0bfe46fefe78b3fe0afeb5febffefe36fea739fefe78fe40fe48fe13febffeb3fefe7b7c2efefe63fe0bfebffeabbefefe1efe5ffe8dfea8febefe7c17fefe57fe63fefe87c4fec7fe62fefe10a7fefefe6b39acfefe487bfefeb2fea4c62f = true) := ⟨by decide +kernel⟩
private def chk_34_1 : PLift (checkSubtree (1,0,0,0,0) [(75, true), (8, false)] 0xfefe7cfe2efefe17fe4840fefefeab12febefe3936fefe04fe23fe175ffefe03fefe472ffefe1e44fefe2532fefefe47fec0032622fefe36fec4fec6fe57fec0fe62fea2feb0fefe49b9fefe5f99fefe2efe12fe1426fefe84fe5f37fefe94731dfefe12feacfe62fefe0e2efefe9cfe17fe7b49fefe47fe7bfefe561078fefe20fec773b3 = true) := ⟨by decide +kernel⟩
private def chk_34_2 : PLift (checkSubtree (1,0,0,0,0) [(75, false)] 0xfefefe43fefe450b08fefe2cfe0bfe20feb8feb4fefeb6fe6526fefe81fe49fe2dfec1feb4fe2a17fefefe62fe5712fe9e2ffefe25fe0bfea1fe20feb4fe262e1dfefe12fe91fefe6fb6fe1efe09fefe20fe49fe26fe8ffefe9456fe7022fefeaffe44fe27fe56fe1e17fefe15fe20fe0bfe2afefe9426fe39fe0afe60fefe65fe159efefe2dfe15c02ec4 = true) := ⟨by decide +kernel⟩
private theorem orb_34_ok : NoSol (orbitRem (toFun5 (1,0,0,0,0))) (orbitRem (toFun5 (1,0,0,0,0))) 17 :=
  noSol_of_orbit_validAt (r := (1,0,0,0,0)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_34_0.down) (validAt_of_checkSubtree chk_34_1.down)) (validAt_of_checkSubtree chk_34_2.down))
private def chk_35_0 : PLift (checkSubtree (1,0,0,0,1) [(181, true), (198, true)] 0xfefe2efe17fe15fe7bfefe6c0bfe73fefe08bffefe12fe6efe4b2ffefe1570fefe8dfebffe7bfe200dfefe46fe2efebffe4e98fefea4fe4a37fefe08fe12fe2091fefe98fe2ffefe1f08fe322bfefe4dfe4efe27fe2ffe4bfe20c1fefe17fe20fe4efefe178dfe44fefe48fe9b2e5f = true) := ⟨by decide +kernel⟩
private def chk_35_1 : PLift (checkSubtree (1,0,0,0,1) [(181, true), (198, false), (118, true)] 0xfefefe5fadfefeacfea749fefe5afe7015fefe5d7b = true) := ⟨by decide +kernel⟩
private def chk_35_2 : PLift (checkSubtree (1,0,0,0,1) [(181, true), (198, false), (118, false), (87, true)] 0xfefe26fe2bfe4efefebe12fe4bfefe4e73fe6afefe9efe26fe7bfe48b6fefe5ffe4bfe44a0 = true) := ⟨by decide +kernel⟩
private def chk_35_3 : PLift (checkSubtree (1,0,0,0,1) [(181, true), (198, false), (118, false), (87, false)] 0xfefefe2e0bfe87fe26fe20fefe7855fefe6c41fe61fefe0efe081ffefe127ffefe4dfefe454917fefefe2b43fe20fefe78035afefe91fe5ffe5aa0fefe49fe4dfe2b32fefe2dfe74fe863dfefe44fe4efe0bfe4b7bfefec2feacfefefe9fb89d80fefe7bfe2e5dfefe39fefe6c0afefec120fe5dfefe20ba73fefe2ffe20fe32fe64fe7cfefe1210fefe0afe2c65fe38fefe55fe4d78fefe7b5dfefe03fe09fe55fe5afefe7c4e41b6 = true) := ⟨by decide +kernel⟩
private def chk_35_4 : PLift (checkSubtree (1,0,0,0,1) [(181, false), (32, true), (86, true)] 0xfefe5afe91fe9bfe47fe96fe3dfeb0fe64fe65fe3ffea3fefe2e48fefe5abffefefe105ac5fefebefec7fe9b9efefe9476fefeaffe5a3efefe15fec6fe17fea0fe6fb1fefe42fe5ffe46fe91fe1723 = true) := ⟨by decide +kernel⟩
private def chk_35_5 : PLift (checkSubtree (1,0,0,0,1) [(181, false), (32, true), (86, false), (173, true)] 0xfefe46fec6fe17fe27fe5afe96fea3fefea742fefec4feb9b6fefe6224fefeb8fe6273fefe62fe17fe55bb = true) := ⟨by decide +kernel⟩
private def chk_35_6 : PLift (checkSubtree (1,0,0,0,1) [(181, false), (32, true), (86, false), (173, false), (23, true)] 0xfefe97fec4fefec6fec4fec715fefe84c1fea3fefe81fe0857fefe2774fefe49fe7bfe4dfe41fefe4d2762fefe2afec6fec7fe32fefe84c199 = true) := ⟨by decide +kernel⟩
private def chk_35_7 : PLift (checkSubtree (1,0,0,0,1) [(181, false), (32, true), (86, false), (173, false), (23, false), (150, true)] 0xfefe8ffefe122ffe9efefe482efefefeb181c8 = true) := ⟨by decide +kernel⟩
private def chk_35_8 : PLift (checkSubtree (1,0,0,0,1) [(181, false), (32, true), (86, false), (173, false), (23, false), (150, false)] 0xfefe49fe4bfebffe4dfe32fe28fefe124efe9dfe42fefe1563fefeb8fe08c4fefe447efefeaffec4fe5afe7013fefe2bfefe2a02fefe2c465cfefe9bfeaffe32fefea441fe6bfe70fefefe13035afefe64fe6bfe9efe73fec612fefe08febffe5a2bfefe10fefe1e5a8f2ffefefe4afeb815fe41fec7febffe98fefe4b36fefe6a44fe32fefec2feb6fe99feab5f2efefe65fe42fefe94fe41fe99fe61153e = true) := ⟨by decide +kernel⟩
private def chk_35_9 : PLift (checkSubtree (1,0,0,0,1) [(181, false), (32, false), (85, true), (31, true)] 0xfefe17fe9bfe70fec7fe5dfefe2f63fe45fefe0efe78b3fefefe122ffe1739fefe0efe9bfec7fefe9e4626 = true) := ⟨by decide +kernel⟩
private def chk_35_10 : PLift (checkSubtree (1,0,0,0,1) [(181, false), (32, false), (85, true), (31, false), (98, true)] 0xfefe5ffefe1412feadfefe5ffe3efec7feadfebb17fefe12fe4bfe472f = true) := ⟨by decide +kernel⟩
private def chk_35_11 : PLift (checkSubtree (1,0,0,0,1) [(181, false), (32, false), (85, true), (31, false), (98, false)] 0xfefec8fe76fec6fefefe27434dfefe17fe7bfead4efefe32fe12fe784bfefeb8fe2afec0febbc4fefe4dfe4efe61fe4bfefe9874c7fefe24fe1564fefe2afe157ffefe43fe4bfe4efefe1257fefe429efefec76ffefe43fe78fe804d26fefefe3412fe49fe39fe14fefe4381fe93fe5cfefe4e570bfefeb9fe15fefeac17fe2ffefe34c1fec0fefefeb217fe3d2a99 = true) := ⟨by decide +kernel⟩
private def chk_35_12 : PLift (checkSubtree (1,0,0,0,1) [(181, false), (32, false), (85, false), (8, true)] 0xfefe43fefe418dfefeaffeabfefea8ac4bfefe43fefe6e414efefec7fec6fe4efea4fe44fefe94fe4ec4fefe2d97fea6fe6bfefeaf170bfefec4fec7feb4fec6fec5fefeafb1fea8fefe72febf8dfefe1f46fefefec7affec4fefe8d3e4dfefebdfe36fe62fe72fec4fe47abfefefe442ffe14fec8fe61fefec494fefe1f462b26 = true) := ⟨by decide +kernel⟩
private def chk_35_13 : PLift (checkSubtree (1,0,0,0,1) [(181, false), (32, false), (85, false), (8, false), (11, true)] 0xfefefeac49fe48fe4dfe98fec1fefe499efefe7c1efefe56bffea9fefe3dfe34fefe2c81fe49fe7ffe7a4efefe56fec8a2fefeaffe4efe8fc0fefe12feaffebffe1efe032ffefefe404efe4bfe4dfe7dfebdfe86fe5bfea9fe7417fefe12fefe5bfe6e43fefe12fe49fe3d4e41 = true) := ⟨by decide +kernel⟩
private def chk_35_14 : PLift (checkSubtree (1,0,0,0,1) [(181, false), (32, false), (85, false), (8, false), (11, false)] 0xfefe03fec4fefeaffe124bfefe7bfe43fe7a4efefe12fe9bfefec7fe81affefeaffeb6fe70fe42fe98fead03fefe94fe4dfe4efe9ec4fefe03fec6feaffec72f26 = true) := ⟨by decide +kernel⟩
private theorem orb_35_ok : NoSol (orbitRem (toFun5 (1,0,0,0,1))) (orbitRem (toFun5 (1,0,0,0,1))) 17 :=
  noSol_of_orbit_validAt (r := (1,0,0,0,1)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_35_0.down) (validAt_branch (validAt_of_checkSubtree chk_35_1.down) (validAt_branch (validAt_of_checkSubtree chk_35_2.down) (validAt_of_checkSubtree chk_35_3.down)))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_35_4.down) (validAt_branch (validAt_of_checkSubtree chk_35_5.down) (validAt_branch (validAt_of_checkSubtree chk_35_6.down) (validAt_branch (validAt_of_checkSubtree chk_35_7.down) (validAt_of_checkSubtree chk_35_8.down))))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_35_9.down) (validAt_branch (validAt_of_checkSubtree chk_35_10.down) (validAt_of_checkSubtree chk_35_11.down))) (validAt_branch (validAt_of_checkSubtree chk_35_12.down) (validAt_branch (validAt_of_checkSubtree chk_35_13.down) (validAt_of_checkSubtree chk_35_14.down))))))
private def chk_36_0 : PLift (checkSubtree (1,0,0,0,2) [(164, true), (199, true)] 0xfefeaffe03fe87fe0bfe7dfeabfefe9565fe70fe86fea8fefe4b78fefe03fe5693fefe1dfe69fefe20fe1daffea896fefeb3fec0fe7d1efefe13fefe44b3fe0973fefe69fe6ffe9dfe7d61fefe56fe27fe46fefe0b4e41fefefefe264095fe78fe0afefe47fe78feadfefe4d26b3fefe0afefe1f784b55 = true) := ⟨by decide +kernel⟩
private def chk_36_1 : PLift (checkSubtree (1,0,0,0,2) [(164, true), (199, false), (75, true)] 0xfefefe7847fe48fec4fe87fe69fefe47fe0a55fea8fefeb573fefeb5fe481dfefeb27cfefe48fe49feabfeacfe560bfefec6feb3fe0bfe0afefec67bb1 = true) := ⟨by decide +kernel⟩
private def chk_36_2 : PLift (checkSubtree (1,0,0,0,2) [(164, true), (199, false), (75, false), (155, true)] 0xfefe32fec6feb1fe47fefe323efe73fefec60bfe86fefec6fe2a7dfefe4085fefec6fe42fe34fe8efefe4226fefec6411d = true) := ⟨by decide +kernel⟩
private def chk_36_3 : PLift (checkSubtree (1,0,0,0,2) [(164, true), (199, false), (75, false), (155, false), (182, true)] 0xfefe69feaffe56fe2bfefe421dfefe62fe40fe43b9fefe3d6ffefe0bfebafe03fe2efe91fe20b5fefebffe42fe1efe85feadfefe261dc4 = true) := ⟨by decide +kernel⟩
private def chk_36_4 : PLift (checkSubtree (1,0,0,0,2) [(164, true), (199, false), (75, false), (155, false), (182, false)] 0xfefe15feb5fefeb226fefe25fe261dfefe43fe560bfefec672fefec6fe482ffefeb5fe2ffefe422efe175ffefeb5fec3fe609ffefefeb243fe342afefec6fe26fe0efe231ffefe69feadfe62fefe57fe7dfeafc6bbfefeb7fe1571fefefec615fe69fe5ffebbfe42fe9ffe7820fefe4dfe2ffe69fe61fefe202afe3dfe73fefe0afe0326fefe03fe2f13fefe47fe91fefe9d4386bffefe0afebffe78fefe41fead69fefea671b3 = true) := ⟨by decide +kernel⟩
private def chk_36_5 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, true)] 0xfefe11fe25fefe1ffe7855fefe15fe4620fefe5526fefe2afe1ffe261dfefe7bfe43fe740bfefe4efe46fe6efe5ffe2bfe65b0fefe40fe9972fefe42fe34fea1fe96fefe4055fe4157fefefe463dfe15fe1ffe1e76fefe7bfe43fefeb369fefe69fe152056fefe46fe4efe1ffe9bfe14fe78fe23fe62fefefe55b375b1fefe1efe26fe0bfefe6920fefec7feb7b3fefec6fe1ffe42fe261dfefeb1fe1d7b44 = true) := ⟨by decide +kernel⟩
private def chk_36_6 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, true), (85, true)] 0xfefe48fe2ffe49fefe7cfeab4dfefe814efefeb8c6fe47fefeb070fefe43fe0afe39feb04bfefe2afec1fe99feb0fe6217fefe0afe8ffe5cfe0ec4fefefe8517fefec0703efefe2efeb1fe65feb3feb0fe57fe91fefe0afeb04d26 = true) := ⟨by decide +kernel⟩
private def chk_36_7 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, true), (85, false), (171, true)] 0xfefea9fec4fe4bfeb1fe46fe70fe63fefe6ffe2f47fefebdfea90bfefebdfefe9b43fefe2603fefeaabbfefe1325fefe56fe7ffe09204d = true) := ⟨by decide +kernel⟩
private def chk_36_8 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, true), (85, false), (171, false)] 0xfefe15fe43fe7bfec1fefe092bfe83fe96fefe84fefe94c426fefeb2fe4efe43fe09fefeb8fe43c40bfefe0bfe47fe3dfefe4d3efe48fefe43fe3efe9cc6fefe6ffe43fe2fb6fefec6fe48feb6fe3efefe14c42603fefeb6feb2fe9efefeb809feb1fe28fe3dfe13fefe7072fefe15b7fefec4fec6fe6efe70fefe9efe83465620 = true) := ⟨by decide +kernel⟩
private def chk_36_9 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, false), (196, true), (192, true)] 0xfefeb6fe26fe43fe87fe48fe27fefe9e46fefe978ffefeb66ffefefe0a40fe8755fefeaffe2efeb6fe4e1dfefe17fe2ffe09fe26fe2efe4db7fefe94feb8fe2ffefe2d0b56 = true) := ⟨by decide +kernel⟩
private def chk_36_10 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, false), (196, true), (192, false), (29, true)] 0xfefe9efebefeb8fe84fe9dfe81fe44fefe360afefe916bfefeb8fe8117fefe62feb6feb82ffefe3efeb6fe39fe2d4efefe0bfeb6fe26fe9e2efefebefeb880fefe2dfeb6fe265cfefe9bfeb6fe4efe2bfefe170afe2f2afefe91fe94fe44feb673 = true) := ⟨by decide +kernel⟩
private def chk_36_11 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, false), (196, true), (192, false), (29, false), (11, true)] 0xfefec2fefe37fe364bfefe3dfeac4efefec227fefeb84dfefe34fe430efefe83c1fefe39fe86fe2dfefe78a9fe87bffefeb8fe5bfebffe131e = true) := ⟨by decide +kernel⟩
private def chk_36_12 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, false), (196, true), (192, false), (29, false), (11, false)] 0xfefefec2fe34fe39b8fefe10befefe75b7fefeb83efefe3164fefe4efe3613fefeb89dfefe6ffe36fe7d9bfefe10fe43febc8dfefe3976fefe4efe2efe2ffefe137dfefebe17b9fefeb8febefe69fe4efeadfe8dfefe23fe122ffefeb8fe8d2efefe03fe9efefe78bffe554d26fefe09fe2ffe8dfeb3fe5cfe4bfefe694efe6ffefe6949fefefe2fbf91fefe40fe691efefe4676fefeb8fe9efeb7fe27fe69fefe84bf4d20 = true) := ⟨by decide +kernel⟩
private def chk_36_13 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, false), (196, false), (168, true)] 0xfefe2bfe81fe49fe12fe2efe6bfefeb8b5fefe81fe344efefe81fe4b78fefec780fefe1375fefe6bfefeaf1576fefe4bfe78fe4efe65fe2017fefeb8fe48feb0fe43fe1537fefe28feaffeb3fe23fe3dfe6bfe20fe9d63fefefe42b1feb8feb66ffefe4efe69fe27fe9dfe6bfefeb070fefe632f41 = true) := ⟨by decide +kernel⟩
private def chk_36_14 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, false), (196, false), (168, false), (62, true), (23, true)] 0xfefe0afe38fe44fe1ffe20fe61fe24fefeb7feb842fe74fefe62fe4e41fefefeb127fe6ffe61fefeab2098fefe55fe69fe1dfe8dfefe84fe092099fefe4dfe4e28 = true) := ⟨by decide +kernel⟩
private def chk_36_15 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, false), (196, false), (168, false), (62, true), (23, false)] 0xfefe87fefe754dfe41fefe44fe344efefe0afe7855fefeb7fefeb0fe4d1520fefe43fe69feadfe39fe440bfefe14fe43fefe1e0bfe20fefeaf65fefe1509c7fefe2bfe4dfe0bfe4efe62fefe0bfe0afe8dfe2015c6fefe15fe42fe55fe41fe75fefe97febaadfe7afefe0ffe4dfeb56526 = true) := ⟨by decide +kernel⟩
private def chk_36_16 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, false), (196, false), (168, false), (62, false), (78, true), (52, true)] 0xfefeacfeb2feb9fefebcfe571dfefebc71fefeacfe3dfeb7fe6903fefe1dfe03fe27fe81fefe3db5a7fefec2fec1feabfeadfe1efefe6ffe69ac0b = true) := ⟨by decide +kernel⟩
private def chk_36_17 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, false), (196, false), (168, false), (62, false), (78, true), (52, false), (122, true)] 0xfefe44feb0fe23fe81fefe441dfe98feb7fefe81fe40bbfefe40fe440b = true) := ⟨by decide +kernel⟩
private def chk_36_18 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, false), (196, false), (168, false), (62, false), (78, true), (52, false), (122, false), (183, true)] 0xfefe81fe41fec0fe20fe5dfe5ffefe62fe81b1 = true) := ⟨by decide +kernel⟩
private def chk_36_19 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, false), (196, false), (168, false), (62, false), (78, true), (52, false), (122, false), (183, false), (108, true)] 0xfefe03fe44fe40fec6fefe69fe0a39 = true) := ⟨by decide +kernel⟩
private def chk_36_20 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, false), (196, false), (168, false), (62, false), (78, true), (52, false), (122, false), (183, false), (108, false), (189, true)] 0xfefe81fe62fefe7bb2 = true) := ⟨by decide +kernel⟩
private def chk_36_21 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, false), (196, false), (168, false), (62, false), (78, true), (52, false), (122, false), (183, false), (108, false), (189, false)] 0xfefec6fe42fe84fe87feabfefeafb1fefe7bfe650bfefeb8fe0bfe03fe98fefe41bffe3769fefefe3840fe2dfe2afe98fe1f55fefefeb1c6fe1f9bfefefe6569fe55fefe40c7fefe6917b0fefe03fe1efe55feb1fefe3dfe7417b9fefe0bfe986efefe69fe55fe1efeb9fe72fe6ffe56fe7ffe9bfefec173fefe1370fe5d99fefe2ffe81fe13fe64fe5ffe37febafe7cfefe41fe8298fe72fefe03fe0a26fefe98fefe7bc6b11d = true) := ⟨by decide +kernel⟩
private def chk_36_22 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, false), (196, false), (168, false), (62, false), (78, false), (77, true), (130, true)] 0xfefe69fe0bfec1fe62fefe492afefe1d26fefec0fe2e87fefe379dfefe69fe55fe9936 = true) := ⟨by decide +kernel⟩
private def chk_36_23 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, false), (196, false), (168, false), (62, false), (78, false), (77, true), (130, false), (55, true)] 0xfefe20feabfefeb026fe0bfefe992a = true) := ⟨by decide +kernel⟩
private def chk_36_24 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, false), (196, false), (168, false), (62, false), (78, false), (77, true), (130, false), (55, false)] 0xfefe46fe42fe12fe87fe72fe2efe6cfefea2b7fefeb148fefe4673fefe03fe2028fefefe84202afefe43fe2e0bfefeaffe2efeb3fe83fefe42fec726fefe40feb30955fefe43fe2efefe204641fefe43fe4871fefe0afe0bfefe1520fe26fec7febefefec22afefec6fe209917fefeabfebffe10fefe42b16ffefe36fe25fefe7226fe20fe0bfe9dfe70fefe72feb9ad13fefec6fe1ffe62fefe430bfefe46fe6220fefe55fe422698 = true) := ⟨by decide +kernel⟩
private def chk_36_25 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, false), (196, false), (168, false), (62, false), (78, false), (77, false), (75, true), (11, true)] 0xfefeb6fe55feb8fec6fec7fefe7b0efea2fefe2efebeacfefe43feb9fe87fe7b78fefeb0fea9feb1febeabfefe7cfe69feacfeab56 = true) := ⟨by decide +kernel⟩
private def chk_36_26 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, false), (196, false), (168, false), (62, false), (78, false), (77, false), (75, true), (11, false), (31, true)] 0xfefe2ffe43fe7dfeb1fefe39fe7855fe76fefe55fe4626fefe48fe0e7bfefe84fec6fe2ffe23fefe553699 = true) := ⟨by decide +kernel⟩
private def chk_36_27 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, false), (196, false), (168, false), (62, false), (78, false), (77, false), (75, true), (11, false), (31, false)] 0xfefefe4448fec7fe5ffe0efe8dfefefeb94055fefe12fe17fe2e78fefe3682fefe15fec7fe55fe62fefe24feac472ffefe03fe65fefeb32ffefe872efefe87c726fefe38feb2fe8dfec7fe55fe78fefe55fec717fefe55fe032649fefefe3449febefefe042ffefe35fe398dfefe8dfe2e26fefe3613c6fefe10fe13fefe2efe2f87fefe2f62fefeb2fe69fe7bfeab49fefe15fe78fe10fe991e20 = true) := ⟨by decide +kernel⟩
private def chk_36_28 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, false), (196, false), (168, false), (62, false), (78, false), (77, false), (75, false), (38, true)] 0xfefe94fe69fe17fe97fe63fefe2c65fefe44fe17fe131dfefefeb603fe49fe6ffe87fefe69802efefe12fefe6903feb02ffefeb6fe55fefe744540fefe69fe8dfe1ffe1efefebffe9b1dc6fefe03fe49fe14fefe942dfe6ffefe03fe1dfe619ec7 = true) := ⟨by decide +kernel⟩
private def chk_36_29 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, false), (196, false), (168, false), (62, false), (78, false), (77, false), (75, false), (38, false), (155, true)] 0xfefe0bfefeb320fe63fefe0bfe2fc6fefeb11ffefe49fe2efefe49c6fefe440bfefec6fe44fe15201d = true) := ⟨by decide +kernel⟩
private def chk_36_30 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, false), (196, false), (168, false), (62, false), (78, false), (77, false), (75, false), (38, false), (155, false), (105, true)] 0xfefe2ffe15fefe3510feb6fefe47fe43fefe432efebf0bfefe15fe2afefe42fefe372f1020fefe0bfe20fe99fe45fe2dfefe1efe2a17fea949fefe17fe2efe2f79fefe20fe10fe81fefe0bfeb7fe0343fefe2ffe278441fefe2efe76fe17fec0fe7dfefe5f40febcfefeb5fe4341fefe4170b0 = true) := ⟨by decide +kernel⟩
private def chk_36_31 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, false), (196, false), (168, false), (62, false), (78, false), (77, false), (75, false), (38, false), (155, false), (105, false), (47, true)] 0xfefe6afefeb355fe1dfefe430bfefe15fe62fe5520fefeb1fec7fe6ffec698fefec5fe559dfefe10fefe7fc8fe20fefe47c7fefe2afe20c699 = true) := ⟨by decide +kernel⟩
private def chk_36_32 : PLift (checkSubtree (1,0,0,0,2) [(164, false), (166, false), (50, false), (196, false), (168, false), (62, false), (78, false), (77, false), (75, false), (38, false), (155, false), (105, false), (47, false)] 0xfefeb2fe40fec7fefe49fe03c6fefe2efe1efea9fe740bfefe46feaffec2feb1fe27fefec7fec69920fefe8dfe20fefe1e0b2dfefe0afe49fe1ffe98fe0bfefe0a70fe73fefe1520fefe17fe44fe2dfe2bfe46fe0efe27fefe6f98fefe82a0fefe74b4af1dfefe36feb9fe45feb3fe27fefea9abfefe17fe2e5ffe74fe1ffefe45fe2e0efefe2efe1ffe09fe5ffefe5fc77855 = true) := ⟨by decide +kernel⟩
private theorem orb_36_ok : NoSol (orbitRem (toFun5 (1,0,0,0,2))) (orbitRem (toFun5 (1,0,0,0,2))) 17 :=
  noSol_of_orbit_validAt (r := (1,0,0,0,2)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_36_0.down) (validAt_branch (validAt_of_checkSubtree chk_36_1.down) (validAt_branch (validAt_of_checkSubtree chk_36_2.down) (validAt_branch (validAt_of_checkSubtree chk_36_3.down) (validAt_of_checkSubtree chk_36_4.down))))) (validAt_branch (validAt_of_checkSubtree chk_36_5.down) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_36_6.down) (validAt_branch (validAt_of_checkSubtree chk_36_7.down) (validAt_of_checkSubtree chk_36_8.down))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_36_9.down) (validAt_branch (validAt_of_checkSubtree chk_36_10.down) (validAt_branch (validAt_of_checkSubtree chk_36_11.down) (validAt_of_checkSubtree chk_36_12.down)))) (validAt_branch (validAt_of_checkSubtree chk_36_13.down) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_36_14.down) (validAt_of_checkSubtree chk_36_15.down)) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_36_16.down) (validAt_branch (validAt_of_checkSubtree chk_36_17.down) (validAt_branch (validAt_of_checkSubtree chk_36_18.down) (validAt_branch (validAt_of_checkSubtree chk_36_19.down) (validAt_branch (validAt_of_checkSubtree chk_36_20.down) (validAt_of_checkSubtree chk_36_21.down)))))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_36_22.down) (validAt_branch (validAt_of_checkSubtree chk_36_23.down) (validAt_of_checkSubtree chk_36_24.down))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_36_25.down) (validAt_branch (validAt_of_checkSubtree chk_36_26.down) (validAt_of_checkSubtree chk_36_27.down))) (validAt_branch (validAt_of_checkSubtree chk_36_28.down) (validAt_branch (validAt_of_checkSubtree chk_36_29.down) (validAt_branch (validAt_of_checkSubtree chk_36_30.down) (validAt_branch (validAt_of_checkSubtree chk_36_31.down) (validAt_of_checkSubtree chk_36_32.down))))))))))))))
private def chk_37_0 : PLift (checkSubtree (1,0,0,1,2) [(66, true), (77, true)] 0xfefe03fe28fe10fe3bfe0bfe5bfefefe1e7d2afe70fefec456fefe0224fefe5efe0bfec7feadfe62affefe1efeabfefe7ec4fe2a36fefefe5e03fe0932fefe71fe7efec896fefe17fe96fec7feb6fe3e6ffefe78fe7efe2ffe17fec4feb0fefe785efefe17c7fefe0bfe179e55 = true) := ⟨by decide +kernel⟩
private def chk_37_1 : PLift (checkSubtree (1,0,0,1,2) [(66, true), (77, false), (111, true)] 0xfefe3dfe5efeb7fe9efefe1e0bfefe8ffe5810fefe270afefe1dfeb1fe14fefe0b69fefe71b644 = true) := ⟨by decide +kernel⟩
private def chk_37_2 : PLift (checkSubtree (1,0,0,1,2) [(66, true), (77, false), (111, false), (158, true)] 0xfefe82fe44fe2afe0bfe0efefe82fe0bb0fefe82fe44fe2afe75c4fefe40fe1efe257d = true) := ⟨by decide +kernel⟩
private def chk_37_3 : PLift (checkSubtree (1,0,0,1,2) [(66, true), (77, false), (111, false), (158, false)] 0xfefe7efe44fefe440bfefe44fe0958fe56fefec824fefefe14035efefefe0bbefeb8fe2bfefe7e82c4fefe14feb2fe44fe2ffefe3dfeb369c7fefe44fe1576fefe1dfe5efe55fefe442a0afefeb2fe40fefeb12bfe55fe6afefe7e82fefe9bfe69fe55b3fefe48feb12eb7fefeb5feb2feb7feaafebefe32fefe441dfefe44fe96fe9ca4fefea4fe71fe829bc6 = true) := ⟨by decide +kernel⟩
private def chk_37_4 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, true), (198, true)] 0xfefe2ffeb5fe32fe36fe14fe56fe73febbfe78fefe7339fe85fe8dfefe2efe0b2dfefeb5feb2fe2dbffefeb5fe4bfe2ffeadfe9bfeb0febbfefe2a97fea858fefeb5fe5efe7bfefe9b96fefeb5fe5e8d1dfefe7bfe69fe97fe0bfefe8dbffefe9cfe8db21e = true) := ⟨by decide +kernel⟩
private def chk_37_5 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, true), (198, false), (199, true)] 0xfefe15fefe6958fe9efefe7d5efefe86bffefeb3fe5e12fefeb3fe482efefefeb303fe15fe41c0fefefe8fb3fe96fe87fefe602bfefeb34bfefeb0fe2d560bfefe69fe13fe8ffe17fe2bfe7362fefe78fe43fe96fe8ffefe4095fefefeb3784bfefeb3fe4dfe4bfead0a55 = true) := ⟨by decide +kernel⟩
private def chk_37_6 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, true), (198, false), (199, false)] 0xfefe69feaffe47feb3fe1ffe71fe13fe70fea8fefe4c65fefeb739fefe1ffe6958fefe4c7afefe55fe5817fefe0bfe5e2dfefe31fe55fe1dfefeb069fe6c41fefeb5fe4efe55fe3efefeb0febab2fefeb4bbadfefe32fe55fefe62affe2dfe73fe1efefefe5547784bfefe4bfe9bfe4efe4dfefe8dbffefe0bfec08ffefefe9bb6fe441dfefe9bfe8f2bfefe43fe9460c4 = true) := ⟨by decide +kernel⟩
private def chk_37_7 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, true), (196, true)] 0xfefe2bfe69fefe324dfe4efe6cfefe9e38fe25fefe6355fefe8cfe8d1efefe90fe12fe9410fefe13fe12feb68ffefe49fe47febefe1efe55fefe878f4bfefe62feaffe87fefe449bfe38fe571d = true) := ⟨by decide +kernel⟩
private def chk_37_8 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, true), (196, false), (153, true)] 0xfefec8fec7fefe03fe9bc6fefec7b3fefea0fec7affefe445bfefe13feab62fefe4bfe13fe4870fefe10fe69fea1fec7fefe1efe4bfe48c658 = true) := ⟨by decide +kernel⟩
private def chk_37_9 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, true), (196, false), (153, false), (98, true)] 0xfefe12fe13fe55fe9bfe41fe78fe6efefe13fe8047fefe13fe298ffefeb2fe81a0fefe69fe4dfe4bfe48fe4efefe29fe8d1e58fefe98fe58fe46fe29fe6ffe63ab = true) := ⟨by decide +kernel⟩
private def chk_37_10 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, true), (196, false), (153, false), (98, false), (10, true)] 0xfefe12fe69fe1dfe44fe46fefe5e65fefeb3fe5e55 = true) := ⟨by decide +kernel⟩
private def chk_37_11 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, true), (196, false), (153, false), (98, false), (10, false)] 0xfefeaffe15feabfe6afefe6539fe29fe70fe74fefefe5615fe1efe6358fefe12fe63fe58fe98fe4755fefeaffe15fe36fe44fe741dfefe8dfeb2fefe4655fefe552bfefeb2fe554b78fefe78fefeb355fe1dfe38fefeaf7457fefe12fe4bfea624fefe12feabfebffeb7fefeaffe47986ffefe11fe12fe4cfe15fe39fe41fefe03fe48feb558fefe1074fefe10fe0bfe5efe58b369 = true) := ⟨by decide +kernel⟩
private def chk_37_12 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, false), (196, true), (148, true)] 0xfefe10feb6fe56fe27fe9dfefec09bfe0efe73fefe15fe324dfefe44fe57fefe5cfe2e151dfefe49febffefeb8c0fefe87fe4939fe46fefeb8fe9b56fefec0fe4b2e0b = true) := ⟨by decide +kernel⟩
private def chk_37_13 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, false), (196, true), (148, false), (29, true)] 0xfefe13fe49fe5efefeb84dfe6bfefe814efea2fefeb7fe5e2efefe81fe11fe6217fefebefeb7fe0a34fefe49fe27febffe38fe4dfefe444efefe4457b6 = true) := ⟨by decide +kernel⟩
private def chk_37_14 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, false), (196, true), (148, false), (29, false), (185, true)] 0xfefe4efe4dfefead58fefe130bfe96fefe555efefe2dfe2b8ffefe65fe15fe2d2efefe69fe55fefe4d6217 = true) := ⟨by decide +kernel⟩
private def chk_37_15 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, false), (196, true), (148, false), (29, false), (185, false)] 0xfefeb8fefeb349fe81fefeab32fefe63fe4b2efefe62fe49fe81fe9d17fefe9dfe15febffe4bfebeb5fefe4efe78fea5adfefe9efeb8fe81fe09fefe394bfefe2d560bfefe15fe32fefe560bfefe553613fefefefea10bb8fefe63b7feb6fefe0b2efefea1fe62178ffefe7dfe5bfe92fefebb4bfefe404efefeb6febbfefe62174dfefe40fe36fe0efefe814e0b9bfefe17fe15febbfe0bfefeac70fe2bfefeb6fe1efe0bbf8d = true) := ⟨by decide +kernel⟩
private def chk_37_16 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, false), (196, false), (65, true), (78, true)] 0xfefeb6feb2feadfe70febefe14fe09fea0fefeafc7fefe2dfe65fe692efefe15fe7099fefe7bfec6b1fefe69fe17fe78fe99fe6ffeb727fefe0bfe03fe17fe76fefe7b0afefe17693d = true) := ⟨by decide +kernel⟩
private def chk_37_17 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, false), (196, false), (65, true), (78, false)] 0xfefeb2febbfe55fec1fea3fe60fe6efefeaf9dfefefe8415fe9d2efefeb2fe560bfefe43fe62fe5817fefea0feb6feb1fe7cfe1ffe23fe73fefeb1fe7814fefe8d6e46fefe17fe69fe1ffefeaffe7d43feb0feb6fefeb763fefe468527fefeb0fe8dfe27fefec0b7fefeb0fe2d1370 = true) := ⟨by decide +kernel⟩
private def chk_37_18 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, false), (196, false), (65, false), (94, true), (45, true)] 0xfefe49fefe8d46fe64fefe0ac7fe96fefe169dfefec3feaffeb32efefeafb6fefe81fe1ffefe463dfefe1f2efe45fefe0ac755fefe49fe3dfe2efefe2e1dc6 = true) := ⟨by decide +kernel⟩
private def chk_37_19 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, false), (196, false), (65, false), (94, true), (45, false), (50, true)] 0xfefefe3e03fec1fe2efefeb0b6fefe4dfe49fe17fe2e55fefe55fe4bfefebb4dc6 = true) := ⟨by decide +kernel⟩
private def chk_37_20 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, false), (196, false), (65, false), (94, true), (45, false), (50, false)] 0xfefe63fe65fe2afeb1fe76fe7cfe81fefea3fe76fe7cb6fefe4bfe4dfe76fe3955fefe78fe74fea0fea3fe96fe36feb0fefebf8db8fefeb5fe3973fefefe6903feb1fe78fefe73c1fe9d99fefe49fe15fe0afe57fea837fefe5bfe17fe36fe2efe9da2fefeadfefeb14975fefe55fec6fec7feb1fe6ffeb9fefec7fe1fc198fefe44fefe0a55fefe571dfefeb7fec7fe40fe3403fefe0afe44c6fefe0afe03feb93d4e = true) := ⟨by decide +kernel⟩
private def chk_37_21 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, false), (196, false), (65, false), (94, false), (176, true)] 0xfefe40fe4efe46fe39fe78fe65fefe4e1dfefe1570fefe13fe4dfefe465f55fefe76fe1efefe17fe1e5f69fefe0bfe58fe5ffe28fe36fe2bfefe2584fefe550afe7dfefe17fe5fadbbfefe5ffe5dfe4dfefe48fe5f58fea3feacfe82fefe153efefe173dfe38fea8fefe49fe4dfe17fe2efe1e0bb2fefe55fefe5517fec1fea8fefe15fe0e2efefe6efe4d13fefe87fe17fe4d3efefe91fe49fe7dfe55fe2efefe9efe5f690bc7 = true) := ⟨by decide +kernel⟩
private def chk_37_22 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, false), (196, false), (65, false), (94, false), (176, false), (56, true)] 0xfefeaffe2bfefeaffe2717fefe652efe69fefe0bfe0e94fefe0bfefeb5581efefe17fe6ffea0fe7862fefe2efe17fefe690bfe584c = true) := ⟨by decide +kernel⟩
private def chk_37_23 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, false), (196, false), (65, false), (94, false), (176, false), (56, false), (86, true)] 0xfefe15fe49fefe794dfefe7e1ffefeaffeb2fec6fe4efe2e0bfefe17fe15fefe243e58fefe3efeaf25fefe58fe0bfe62a0fefe2efe17fe4efe4afefe2efe1758fefe34fe33fe2d0b69fefe58fe0bfefe6ffeb24bfefe0b1447fefeb2fe4efefebf6ffefe464dfefe0bfe17fefebaad693d = true) := ⟨by decide +kernel⟩
private def chk_37_24 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, false), (196, false), (65, false), (94, false), (176, false), (56, false), (86, false), (141, true)] 0xfefe03fec7fefeb9fe1e0bfefe24fe0958fefe6efea2feb5fe34fe5ffefefe4b58fe0b1ec3fefeb5feb2fefeb21efe5dc6fefe49fe15fefe7c2efefe49fe6217fefe98fe70341dfefe17fe15fefe0958fe0bfefeb2febb3efefe70324d = true) := ⟨by decide +kernel⟩
private def chk_37_25 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, false), (196, false), (65, false), (94, false), (176, false), (56, false), (86, false), (141, false), (152, true)] 0xfefe69fe2efe1dfefec355fefe16fea3fe9cfe2efe1dc6fefec1fe55fe1dfea1fefeaac0fefeaffe559dc7fefe2bfe12fe58feadfefe942eb1fefec8fe58fefe0bfe58c6fefeaffe49fe32c7fefec1fe3d7417 = true) := ⟨by decide +kernel⟩
private def chk_37_26 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, false), (196, false), (65, false), (94, false), (176, false), (56, false), (86, false), (141, false), (152, false), (125, true)] 0xfefe2afe1efe0efe13fefe2b9bfe09fefeb7fe4a27fefe55fe8ffefe2b1eb9fefeb1fe2d9e = true) := ⟨by decide +kernel⟩
private def chk_37_27 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, false), (196, false), (65, false), (94, false), (176, false), (56, false), (86, false), (141, false), (152, false), (125, false), (62, true)] 0xfefeb8fe1dfe99fe75fefe0afe99feb7feb955fefec6fe1ffeadfe140bfefefebb4dfeb1fe4efe44fe2458fefeaffec6feb6fe092bfefefe6217fe1579 = true) := ⟨by decide +kernel⟩
private def chk_37_28 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, false), (196, false), (65, false), (94, false), (176, false), (56, false), (86, false), (141, false), (152, false), (125, false), (62, false), (61, true)] 0xfefe62fe0bfefeb16ffefefe2d4eadfefe4dfeadfe34fe3918fefe87fe5536fefe82feb3fea363fefeaffe62fe4efe74fe0efe2417fefeaafe58fe0bfeadfefe8f6f99 = true) := ⟨by decide +kernel⟩
private def chk_37_29 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, false), (196, false), (65, false), (94, false), (176, false), (56, false), (86, false), (141, false), (152, false), (125, false), (62, false), (61, false), (87, true)] 0xfefebbfe2efeb3fefec6fe24b2fe5bfefeb2fe550efefe81feafa0 = true) := ⟨by decide +kernel⟩
private def chk_37_30 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, false), (196, false), (65, false), (94, false), (176, false), (56, false), (86, false), (141, false), (152, false), (125, false), (62, false), (61, false), (87, false), (107, true)] 0xfefe4efe4dfeabfe04fe9bfefeb8fe02fe78feac4bfefe2bfe7245 = true) := ⟨by decide +kernel⟩
private def chk_37_31 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, false), (196, false), (65, false), (94, false), (176, false), (56, false), (86, false), (141, false), (152, false), (125, false), (62, false), (61, false), (87, false), (107, false), (10, true)] 0xfefe49fe17fe2efe4efefe2dfe5f62fefe32feaffe27fe9cfeb9fe7ffe9d55 = true) := ⟨by decide +kernel⟩
private def chk_37_32 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, false), (196, false), (65, false), (94, false), (176, false), (56, false), (86, false), (141, false), (152, false), (125, false), (62, false), (61, false), (87, false), (107, false), (10, false), (46, true)] 0xfefeb7feb1fe1efe7afe1ffe72febefe7efefe2d37fe47fefe47b6fefe58fe7048fefe0bfe58febefefe7847fefe3648fe7f4b = true) := ⟨by decide +kernel⟩
private def chk_37_33 : PLift (checkSubtree (1,0,0,1,2) [(66, false), (164, false), (47, false), (196, false), (65, false), (94, false), (176, false), (56, false), (86, false), (141, false), (152, false), (125, false), (62, false), (61, false), (87, false), (107, false), (10, false), (46, false)] 0xfefe40fe8ffe4bfefe4bc6fefe5d4dfefe0334fefe1f7efefe15fe0369fefe155cfefe2b5bfefe69fe1dfe55fe9dfefeb774fefe2afe329917fefe15fe09fe48fefec3fe45fec617fefec6fe55fe174dfefe17fe48fefe2cfe7b154bfefe34fe69fe844e58fefeaffe17fec6fea6fefeb234fe5bfefe8184fefe4572fefe3f4dfe2cfefec7fe09b9fefe81fe3f63fefe17fe2c650b = true) := ⟨by decide +kernel⟩
private theorem orb_37_ok : NoSol (orbitRem (toFun5 (1,0,0,1,2))) (orbitRem (toFun5 (1,0,0,1,2))) 17 :=
  noSol_of_orbit_validAt (r := (1,0,0,1,2)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_37_0.down) (validAt_branch (validAt_of_checkSubtree chk_37_1.down) (validAt_branch (validAt_of_checkSubtree chk_37_2.down) (validAt_of_checkSubtree chk_37_3.down)))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_37_4.down) (validAt_branch (validAt_of_checkSubtree chk_37_5.down) (validAt_of_checkSubtree chk_37_6.down))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_37_7.down) (validAt_branch (validAt_of_checkSubtree chk_37_8.down) (validAt_branch (validAt_of_checkSubtree chk_37_9.down) (validAt_branch (validAt_of_checkSubtree chk_37_10.down) (validAt_of_checkSubtree chk_37_11.down))))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_37_12.down) (validAt_branch (validAt_of_checkSubtree chk_37_13.down) (validAt_branch (validAt_of_checkSubtree chk_37_14.down) (validAt_of_checkSubtree chk_37_15.down)))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_37_16.down) (validAt_of_checkSubtree chk_37_17.down)) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_37_18.down) (validAt_branch (validAt_of_checkSubtree chk_37_19.down) (validAt_of_checkSubtree chk_37_20.down))) (validAt_branch (validAt_of_checkSubtree chk_37_21.down) (validAt_branch (validAt_of_checkSubtree chk_37_22.down) (validAt_branch (validAt_of_checkSubtree chk_37_23.down) (validAt_branch (validAt_of_checkSubtree chk_37_24.down) (validAt_branch (validAt_of_checkSubtree chk_37_25.down) (validAt_branch (validAt_of_checkSubtree chk_37_26.down) (validAt_branch (validAt_of_checkSubtree chk_37_27.down) (validAt_branch (validAt_of_checkSubtree chk_37_28.down) (validAt_branch (validAt_of_checkSubtree chk_37_29.down) (validAt_branch (validAt_of_checkSubtree chk_37_30.down) (validAt_branch (validAt_of_checkSubtree chk_37_31.down) (validAt_branch (validAt_of_checkSubtree chk_37_32.down) (validAt_of_checkSubtree chk_37_33.down)))))))))))))))))))
private def chk_38_0 : PLift (checkSubtree (1,0,0,2,2) [(68, true), (29, true)] 0xfefe48fefe9b20fe0efefeb287fefe57fea1fe20c4fe75fefe2073fefe49fe577dfefe9bfe4858fefe73fe7dfefefe149bc42bfefe9bfeb6fefe38febbfe2a49fefec0fe2e87fefe49b16dfefeb6feb8feadfec0fec6feb5fefe57b7fe2cfe96fe80fefe9b7bfefe13fec40afefefe75adfe573e4e = true) := ⟨by decide +kernel⟩
private def chk_38_1 : PLift (checkSubtree (1,0,0,2,2) [(68, true), (29, false), (78, true)] 0xfefe81fec6feb8fec7fefe09fe1058feb7fefe692afefe6938fe5dfefeb5fe433efefe56fe03fe9efebfc4fefec4fea6fe03fe58fe17febaadfefe092cfefeadfe5872fefe58feb7fe55fefe81fe586934 = true) := ⟨by decide +kernel⟩
private def chk_38_2 : PLift (checkSubtree (1,0,0,2,2) [(68, true), (29, false), (78, false)] 0xfefe78fec3fec6fec7febbfea0fefe48b1fefec69cfefe8dfe48bffefe2a7dfefec7fea6fefe3965fefe49fec69b56fefe87fefe8d4870fefe03fe49fe87fefe5620fe76fe9ffe38c4fefefe0a49fe87fe20feb7fe58fefe5fb0fefe0afeb3feb56d55fefefe481efe03feb5fea6fe73fea2fefe9e83fefe1e8dfefe2bfe4910fefe87fe39fea265fefe49febf91fefeb0feb9febe7dfefefe1e49fec7fe2fb369 = true) := ⟨by decide +kernel⟩
private def chk_38_3 : PLift (checkSubtree (1,0,0,2,2) [(68, false), (85, true), (31, true)] 0xfefe4efefe2e4bfefe5cfec7feb743fe45fefe40fe4bfe4739fefe2bfe2efefe632ffe176dfefe40a6fefe2bfe7bfe4dfe2efe92fe75fefe40c6fefebefe8fc4fefeb1fe6d47fefeaffe2efe7bfe7dc70e = true) := ⟨by decide +kernel⟩
private def chk_38_4 : PLift (checkSubtree (1,0,0,2,2) [(68, false), (85, true), (31, false), (172, true)] 0xfefe17febefec4fe2efefe6db1fefe4057fefe7b58fefea8fe40b2fefe43fe4bc7fefe58fea8feb92bfefe7bfe9e24fefe2bfeb9fefeb3fe9e4b47 = true) := ⟨by decide +kernel⟩
private def chk_38_5 : PLift (checkSubtree (1,0,0,2,2) [(68, false), (85, true), (31, false), (172, false), (77, true)] 0xfefeb8fec6fec7fea6fec4fe80fefeba3efe71fefe62fe3217fefe6dfe04feb8fe58fe70fe7dfe3743fefe32fe09fefe9ec7fe6db0fefe9179 = true) := ⟨by decide +kernel⟩
private def chk_38_6 : PLift (checkSubtree (1,0,0,2,2) [(68, false), (85, true), (31, false), (172, false), (77, false), (71, true)] 0xfefe16fe3ffeb9fe13fe2dfe86fe7efefeb6fe4b17fefe15fe40fefea4c72efefeaafe75febbfe80feb1fefe12fe40c72f = true) := ⟨by decide +kernel⟩
private def chk_38_7 : PLift (checkSubtree (1,0,0,2,2) [(68, false), (85, true), (31, false), (172, false), (77, false), (71, false)] 0xfefe84fe43feb8fe82fe7afea0fe62fe73fefe4ffe6bfe2efe2afe7cfe7240fefe426ffefeb7a2fefec070fefea4fe9efe2b7dfefe15fe2dfe17fe65fe09fe87fefe172afefe092bfefe17fefeb9feb0ad3d4efefeadfec0feabfe7cfe2dfefe8784fefeb558fefe490afefe87bffefefe7b78b3fefe12fe58fe622ffefe48fec7b04bfefe84fe42fe43fefe3d4efefe494b9cfefe40fe58fefe58fe484bfefe7efea7feb94e34 = true) := ⟨by decide +kernel⟩
private def chk_38_8 : PLift (checkSubtree (1,0,0,2,2) [(68, false), (85, false), (46, true), (75, true)] 0xfefec7fe65feb0feb6fe60fefe036dfe92fe7efefe65a0fefe3613fefe03fe7bfec7a4fefeb2fe6920fefe65fe87befefefe2d31fefe7c15fefe47788d = true) := ⟨by decide +kernel⟩
private def chk_38_9 : PLift (checkSubtree (1,0,0,2,2) [(68, false), (85, false), (46, true), (75, false)] 0xfefe43fe15fefec0fe1dc4fefe03fea4c7fefe69feb037fefefe4f03feb3fefeb5b66dfefe9efeaffe6d57fefeb6fec7fe27fefec4b720fefefefeaf6d4c38fefec4fe69fefe7dfe694360fefeb2fe43fe27feacfe57fefea48dc6fefeb2feaffec4fefe2dfec769fefec4feaf1dfefe41fe63acfefeaffeb27b4efefe5ffeb2feabfe27fe7cfe6ffe25fefe9bfe69feaffe7dfeabfefe4870434d = true) := ⟨by decide +kernel⟩
private def chk_38_10 : PLift (checkSubtree (1,0,0,2,2) [(68, false), (85, false), (46, false), (23, true)] 0xfefe40fe37fefeb1fe4927fefe824bfefefe2043fe42fe41fea04dfefefe4a49fe4dfe60fefe49fe4d8dc4fefefea0b2fe36fe38fefeb22afefe38fe2a8dfea2fefeb241fefe499cc6fefe3dfec1fe6dfe2bfefe49fe09b2fefe56fe09ab32 = true) := ⟨by decide +kernel⟩
private def chk_38_11 : PLift (checkSubtree (1,0,0,2,2) [(68, false), (85, false), (46, false), (23, false), (35, true)] 0xfefe41fe3dfec6fe42fe70fefe2dc4fefea0affe71fe9bfefe78fec491 = true) := ⟨by decide +kernel⟩
private def chk_38_12 : PLift (checkSubtree (1,0,0,2,2) [(68, false), (85, false), (46, false), (23, false), (35, false), (182, true)] 0xfefe2bfefe15fe14fe9cfe6faffe69fe7cfe32fefefe76affe6e4efefe2c65fefe4efe4bfe76fe9efe42fe93fea8fefe324dfefe9bfe4efe0a1dc4 = true) := ⟨by decide +kernel⟩
private def chk_38_13 : PLift (checkSubtree (1,0,0,2,2) [(68, false), (85, false), (46, false), (23, false), (35, false), (182, false)] 0xfefe82fe40fefeb04bfe45fefeb8fe3c4dfefe12feb8fe2dabfefe72fe2b32fefeaf6efefe6dfe2bfe2c7cfefe49fe69fe36fefe40fe361dfefe9efe9b56fefe64fe86fefe12fe2bb8bfc4fefe20fe0afefe2b43fe69fe2afec1fefeb27bfe38fefe9971fe6efefe167efefeb285fefe038dfefea9fe4bfe86fe4dbffefeb2fe40fec1fe7bfe36fefe4e571dc6 = true) := ⟨by decide +kernel⟩
private theorem orb_38_ok : NoSol (orbitRem (toFun5 (1,0,0,2,2))) (orbitRem (toFun5 (1,0,0,2,2))) 17 :=
  noSol_of_orbit_validAt (r := (1,0,0,2,2)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_38_0.down) (validAt_branch (validAt_of_checkSubtree chk_38_1.down) (validAt_of_checkSubtree chk_38_2.down))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_38_3.down) (validAt_branch (validAt_of_checkSubtree chk_38_4.down) (validAt_branch (validAt_of_checkSubtree chk_38_5.down) (validAt_branch (validAt_of_checkSubtree chk_38_6.down) (validAt_of_checkSubtree chk_38_7.down))))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_38_8.down) (validAt_of_checkSubtree chk_38_9.down)) (validAt_branch (validAt_of_checkSubtree chk_38_10.down) (validAt_branch (validAt_of_checkSubtree chk_38_11.down) (validAt_branch (validAt_of_checkSubtree chk_38_12.down) (validAt_of_checkSubtree chk_38_13.down)))))))
private def chk_39_0 : PLift (checkSubtree (1,0,0,2,3) [(70, true), (109, true)] 0xfefe03fe0efeb0feb9fe9dfefe1f9bfefe41fe4994fefe0efe9bc6fefeb8a6fefe69fe730afefe9bfe69fe2efe9dfebffefe767a47fefe1ffe22fe2efe83c0fefe1ffeb8fe57fec6fefe18fe173dfeabfefe78fead5afefe81fec4b74dfefefe36c6fefe624dfefe1ffe4722fefe9bfe4d5bb1 = true) := ⟨by decide +kernel⟩
private def chk_39_1 : PLift (checkSubtree (1,0,0,2,3) [(70, true), (109, false), (77, true)] 0xfefe58fe20fe15feb2fe91fe2efeb7fe37fe6cfefe153efefeb2fe3efe5f17fefe20fea6c1fefe20fe32fe79fefe2bb05afefe20fe17fe32fe5cfe6f3dfefeb6feb8fe91fefe15fe56feb7fe22fe9420fefe9babc4 = true) := ⟨by decide +kernel⟩
private def chk_39_2 : PLift (checkSubtree (1,0,0,2,3) [(70, true), (109, false), (77, false), (32, true)] 0xfefeb2fe5ffe22fe0efe63feb5fefe9b7dfefe472bfefeaf6ffefec1fe0973fefe61fe492dfefeb7fe49fe7d27fefe17fe13fe2ffefe9e2e87fefe17fe2ffebffe2dfe2cfefe9e2efefea7fe4791c4 = true) := ⟨by decide +kernel⟩
private def chk_39_3 : PLift (checkSubtree (1,0,0,2,3) [(70, true), (109, false), (77, false), (32, false)] 0xfefea1fe7bfe9efe1ffe9bfefe8f6ffe23fefeb0fe22feb8c0fefe495dfefeb5fe2258fefe57fe58fe9bfefe13fefe13a4472ffefe49fe58fe22fefe9e57fefe7b2717fefe57fe15fe22fe5dfefe4758fe74fefe14fe695ffea32efefe9bfe69fe73fe6ffefe5887fea6fefe4791fefe87fefe2f7b8f12 = true) := ⟨by decide +kernel⟩
private def chk_39_4 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, true), (95, true)] 0xfefe41fe3efe4bfe2dfefe9b2ffefe9bfe6217fefe7bfe43febb8dfefe14fe4bfeb6fe8d2efefe43fe48fe94feb3fefe2efefe4448b5fefeb0fe17fe414e69 = true) := ⟨by decide +kernel⟩
private def chk_39_5 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, true), (95, false), (78, true)] 0xfefe78fefe41fefeb31269fefe25fe63fe8222fefeb5a6fefeb5fe22fe14fe6efe1740fefe407efefe34fe94fe7bfe3e5afefe407afefeaffec6fe17fe81fe63b1fefe41fe40fe12fe2dfe8dfefe39c40a = true) := ⟨by decide +kernel⟩
private def chk_39_6 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, true), (95, false), (78, false), (120, true)] 0xfefe43fe48fe98fe12fe75fe72fe2bfefefe7b5afe17fefe47fea42ffefe472e4bfefe8dfefe3efe2b5afe6f4d = true) := ⟨by decide +kernel⟩
private def chk_39_7 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, true), (95, false), (78, false), (120, false), (171, true)] 0xfefe48fe40fe2ffe41fe7dfea4fefea9fe5a4dfefe39fe2ffe5afe324bfefe2efea9febe2d = true) := ⟨by decide +kernel⟩
private def chk_39_8 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, true), (95, false), (78, false), (120, false), (171, false), (34, true)] 0xfefe4bfe3dfe65fe70fefe132dfe09fefe912bfefe4844fefe12feb1fefe63c62f = true) := ⟨by decide +kernel⟩
private def chk_39_9 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, true), (95, false), (78, false), (120, false), (171, false), (34, false)] 0xfefe4bfe12fe9cfe60fefe7b62fe93fe91fefe1292fefe3efe124dfefe43fe1256fefe91feb373fefeb3fe56a1fefe12fec46bfefe43fe0d72fefe9bfe2dfeb9fe2f7dfefe40fec1fe5a98fefeb3fec3fec4fec6fe3efefe6b9436fefe43fe56fefe6914feb6fe9cfe85fefe122f48fefeb3fe2dfefe14affefefe9b40fe91c6fefe75fe48b7b1fefe39fea5fe70fe65fefec2fefe2b5a40fefe2efe4869b0 = true) := ⟨by decide +kernel⟩
private def chk_39_10 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, true), (129, true)] 0xfefe43feaffe20fe5ffe25fefeaffe0a6dfefe44fe0afe574efefe48fe36fe9efe4efefe8d0afefe9722c4 = true) := ⟨by decide +kernel⟩
private def chk_39_11 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, true), (129, false), (196, true)] 0xfefe12fefe1240fe93fe86fefe154bfeacfefea385fefe9bfe2565fefe0efe1291fefe12fea3fea5fe658dfefebffe1497fefefe2a49fe145cfefe9bfe4efe32fe8ffe39fefe9b44fe2f22 = true) := ⟨by decide +kernel⟩
private def chk_39_12 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, true), (129, false), (196, false)] 0xfefe03fe22fe60fefe6e1ffe9efe5bfe2dfefe43fe84aafefe1ffe4dfe7db9fefe4475fefe4cfe4d5ffefea3fe40fe135afefe1ffe40fefe40affefe1f224efefe15fe6dfea3fe65fefe7b5bfefeb9784bfefe8ffe4bfe3dfe42fefe8f656ffefe9efe4bfe40fe2efefefe6f785afefe5bfe5f69fefe5ffe5afe1220fefe5ffe5afe0efefe57396db0 = true) := ⟨by decide +kernel⟩
private def chk_39_13 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, false), (152, true), (193, true)] 0xfefeb7fe34fe1ffe04fe73fe5ffe5cfefe346ffefeb2fe9efe8257fefefea6c7b3fefeaffeb020fefe4bfea6fe6dfe84fe3dc6 = true) := ⟨by decide +kernel⟩
private def chk_39_14 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, false), (152, true), (193, false), (111, true)] 0xfefe94fec6fec7fe47feb0fefea9fe84bffefebffe13fe1434fefe2efefe034d42 = true) := ⟨by decide +kernel⟩
private def chk_39_15 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, false), (152, true), (193, false), (111, false), (75, true)] 0xfefe49fe87fe73fea3fe8ffeabfefe1f2bfebdfefeabfe496dfefea8fec7febcacfefeacfe2efe8d7c = true) := ⟨by decide +kernel⟩
private def chk_39_16 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, false), (152, true), (193, false), (111, false), (75, false)] 0xfefe2ffe2efe0efeb0fefeb220fefe2e6dfebcfefe20fe6dfe2d49fefe2efe7dfe70fe1ffefe744543fefe49fe20fe1f2afefe42fe8ffe20fe6dfefe6dfefe3e5a78fefe27fe9bfe8dfe69fefe2b5afe5c434dfefeb2fe2dfe3efe13fe5dfefe8d39fefe4057fefe3efe03c0fe2afefe405cfebdfefeacbcfefebdfeb2fe227b4e = true) := ⟨by decide +kernel⟩
private def chk_39_17 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, false), (152, false), (179, true), (105, true)] 0xfefebefefe56fe12b8fefeb814fe7efefe4bfe12fe99c7fefe1244fefe9efe41fe14fe7ffeba4efefeadfe4c75 = true) := ⟨by decide +kernel⟩
private def chk_39_18 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, false), (152, false), (179, true), (105, false), (91, true)] 0xfefefe75b7fefe228ffe6d = true) := ⟨by decide +kernel⟩
private def chk_39_19 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, false), (152, false), (179, true), (105, false), (91, false)] 0xfefe04fe4efefe4020fefe5a6dfefe1356fefe6d17fefe6dfe272efefea486fefe40feb860fefe2efe3d5ffefe13fe12fe382ffefefe13befefe13feaac799fefe20fe4dfe4efefe5a6dfefe4063b7fefe4efe4dfe2efefe2d7bfefe8dfeb16d1ffefe15fe7ffe36fefeb7adfe71fefe62fe4d173efefec7feb7fefe135afe6ffefea8ac34fefe8cfe6dfebefe22fe8efe56fefe5a0afefe3624fefe497efefe36fec7fe782e4b = true) := ⟨by decide +kernel⟩
private def chk_39_20 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, false), (152, false), (179, false), (87, true), (62, true)] 0xfefe94fefeaffe5ab2fefec491fe86fefefeb4235ffefefead4dfe396dfefe69fe250e = true) := ⟨by decide +kernel⟩
private def chk_39_21 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, false), (152, false), (179, false), (87, true), (62, false), (72, true)] 0xfefe24fe69fe22fe5ffe61fe6afe25fefe24a0fefe2e32fefe34feb2feacfe24fe2dfefe2436fefe700e4b = true) := ⟨by decide +kernel⟩
private def chk_39_22 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, false), (152, false), (179, false), (87, true), (62, false), (72, false)] 0xfefe49feacfeb0fe22fefe17fe63fe4efe29b2fefec4fe2994fefe4bfeaffec7fe6e47fefe4efeb23dfefe87fe4efe9e9bfefe2efe17fe2ffe4dfe87fe6afe72fefe62396dfefe2afebe7dfefec4fe6dfe6927fefe6dfe4efe9efefebeab36fefe5ffefefe5ab0c7fefe42fe7afeb4b2fefe78fefeb79ec4fefe78fe17fe2ffe7f6d23fefe61fe91fe25fe32fefe9efe4e3dfefe9bfefe9e472e2d = true) := ⟨by decide +kernel⟩
private def chk_39_23 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, false), (152, false), (179, false), (87, false), (192, true), (133, true)] 0xfefe4efe48fe27fe96fea2fea3fefefe7b4836fefe4efe5ffe2241fefea470 = true) := ⟨by decide +kernel⟩
private def chk_39_24 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, false), (152, false), (179, false), (87, false), (192, true), (133, false)] 0xfefeaffec4fe8ffe42fefe12fea8fe4169fefe40fe1ffec85afefe8f2afefea8fe75b7fefe7bfec4fefea82e87fefe32fe0e70fefe69fefe705aa2fefe12fe2afefea5b8fe2e91fefe2efe03fefea4a860fefe13fe2efe20fefe82fe414efea2fefe20fe472ffefe4efea86022fefe8dfe82fe87fe14febefea2fefe14a0fefeb2fe8217fefe69feb2fefe482ea85f = true) := ⟨by decide +kernel⟩
private def chk_39_25 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, false), (152, false), (179, false), (87, false), (192, false), (95, true)] 0xfefe61fe9bfea2fe8dfe96fefe62fe2a2ffefe99fe693ffefe41fe69fe372efefefe41153efefe25fe69fefe252e65fefe9efe69bcfefe20fefe2eb7fefebbfeb5c6a4fefe2ffe49fe36fe1efefea4fe49febc2efefeb27b4bfefe14fe6ffefe2efe48b271fefe6dfeb2fe62fe42fe6ffec4fefefeaac699fefe4efe6dfe20fe446917 = true) := ⟨by decide +kernel⟩
private def chk_39_26 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, false), (152, false), (179, false), (87, false), (192, false), (95, false), (145, true)] 0xfefefe6f12fe0efe2dfeacfebcfe7efebafefe8f2afefefe201248fefe4c38fefe27fe4b61fefe12fe045cfefeacfe1264fefe78fe6afe4dfe64fe65fe38fefec4fe6ffe8612bffefec3fe49fe13fe5cfefea9bf75fefe13feb2fefe2dc4fe4bfe48fefe03feb16dfefe09feb2fe2b20fefe9e86fefeb1fe20fe4bfefe992a2f22 = true) := ⟨by decide +kernel⟩
private def chk_39_27 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, false), (152, false), (179, false), (87, false), (192, false), (95, false), (145, false), (114, true)] 0xfefec1fefeafa4fefe9efea0b8fefe5ac3fefe40fec896fefe0afe20b4fefeb2fefe995ab0fefe99fefe9eaffeb25cfefe70fefe240dfefeb2bf8d = true) := ⟨by decide +kernel⟩
private def chk_39_28 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, false), (152, false), (179, false), (87, false), (192, false), (95, false), (145, false), (114, false), (96, true)] 0xfefec8fe2efefeacfeb5b8fefeaffe2efe20c4fefeb8fe65fe9dc7fefec4fec7fea23efefe5afe2efeb1fe8dfe36fe44fe2afe24fefea49cc6 = true) := ⟨by decide +kernel⟩
private def chk_39_29 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, false), (152, false), (179, false), (87, false), (192, false), (95, false), (145, false), (114, false), (96, false), (141, true)] 0xfefefeb2fe1fc3feb9fe40fe39fe6cfe9ffefeb26efefe3d13fe71fe10fe23fefe63fe1f2afefeb8feb2fefe81b7fefeb7fe8695c4fefe7bfe2ffe9e24fefe04fe2afe41fe1370 = true) := ⟨by decide +kernel⟩
private def chk_39_30 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, false), (152, false), (179, false), (87, false), (192, false), (95, false), (145, false), (114, false), (96, false), (141, false), (47, true)] 0xfefec6fec2fe12fea0fe61febefe80fe6cfe5bfefe62fe2213fefe92fe3769fefefe63b27efefe6370fefe81fe4bfe208ffefe20fefe0e046bfefec6fec45cfefe12feb2fe03fe44fefeb05afe8fc7fefe10fe47fe8f6f = true) := ⟨by decide +kernel⟩
private def chk_39_31 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, false), (152, false), (179, false), (87, false), (192, false), (95, false), (145, false), (114, false), (96, false), (141, false), (47, false), (77, true)] 0xfefeb5fe20fe17feadfe28fe3efe99fefeab32fefe5a36fe5cfefe2b71fefefe9ec4fe9ffe22fe69fe79fe37fefe03fe2b5a43 = true) := ⟨by decide +kernel⟩
private def chk_39_32 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, false), (152, false), (179, false), (87, false), (192, false), (95, false), (145, false), (114, false), (96, false), (141, false), (47, false), (77, false), (68, true)] 0xfefe49fe03feb7fe2bfe0afefeaffe6522fefefea212fefe956569fefe34fe92fe6dfe2cfefe2c204e = true) := ⟨by decide +kernel⟩
private def chk_39_33 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, false), (152, false), (179, false), (87, false), (192, false), (95, false), (145, false), (114, false), (96, false), (141, false), (47, false), (77, false), (68, false), (195, true)] 0xfefe43fefe9cfe414efe4bfe9ffefe3e71fefe81fe49fe1217fefe63fe69fe5afe122efefe6dfe4efefe7b4b36 = true) := ⟨by decide +kernel⟩
private def chk_39_34 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, false), (152, false), (179, false), (87, false), (192, false), (95, false), (145, false), (114, false), (96, false), (141, false), (47, false), (77, false), (68, false), (195, false), (143, true)] 0xfefe4ffe22fe14fefe36fec8fe1f4bfefe20fe71fefe7b414e = true) := ⟨by decide +kernel⟩
private def chk_39_35 : PLift (checkSubtree (1,0,0,2,3) [(70, false), (88, false), (182, false), (152, false), (179, false), (87, false), (192, false), (95, false), (145, false), (114, false), (96, false), (141, false), (47, false), (77, false), (68, false), (195, false), (143, false)] 0xfefefe7d9bfe69fe42fe34fe37fefe9b94fe70fefe2e2dfefe0dfe4efe1439fefe6bfe2e3bfefe0a6afefec8fe2dfe39fefec709fe135afefe63fe9ffe36fe0efe70fe34fe14fe7dfefe95948cfefeaffec8fe13fe2dfe39fefec88222fefe3efe6dfe20febefefe0e6bfefe4cfe03fe6bc847fefeb0fe03fe92fefe37146cfefe17fe4bfe2cfe14fe22fefe279f5cfefeb7fe0efe7dfefe20b2fefe5afe6f035d = true) := ⟨by decide +kernel⟩
private theorem orb_39_ok : NoSol (orbitRem (toFun5 (1,0,0,2,3))) (orbitRem (toFun5 (1,0,0,2,3))) 17 :=
  noSol_of_orbit_validAt (r := (1,0,0,2,3)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_39_0.down) (validAt_branch (validAt_of_checkSubtree chk_39_1.down) (validAt_branch (validAt_of_checkSubtree chk_39_2.down) (validAt_of_checkSubtree chk_39_3.down)))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_39_4.down) (validAt_branch (validAt_of_checkSubtree chk_39_5.down) (validAt_branch (validAt_of_checkSubtree chk_39_6.down) (validAt_branch (validAt_of_checkSubtree chk_39_7.down) (validAt_branch (validAt_of_checkSubtree chk_39_8.down) (validAt_of_checkSubtree chk_39_9.down)))))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_39_10.down) (validAt_branch (validAt_of_checkSubtree chk_39_11.down) (validAt_of_checkSubtree chk_39_12.down))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_39_13.down) (validAt_branch (validAt_of_checkSubtree chk_39_14.down) (validAt_branch (validAt_of_checkSubtree chk_39_15.down) (validAt_of_checkSubtree chk_39_16.down)))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_39_17.down) (validAt_branch (validAt_of_checkSubtree chk_39_18.down) (validAt_of_checkSubtree chk_39_19.down))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_39_20.down) (validAt_branch (validAt_of_checkSubtree chk_39_21.down) (validAt_of_checkSubtree chk_39_22.down))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_39_23.down) (validAt_of_checkSubtree chk_39_24.down)) (validAt_branch (validAt_of_checkSubtree chk_39_25.down) (validAt_branch (validAt_of_checkSubtree chk_39_26.down) (validAt_branch (validAt_of_checkSubtree chk_39_27.down) (validAt_branch (validAt_of_checkSubtree chk_39_28.down) (validAt_branch (validAt_of_checkSubtree chk_39_29.down) (validAt_branch (validAt_of_checkSubtree chk_39_30.down) (validAt_branch (validAt_of_checkSubtree chk_39_31.down) (validAt_branch (validAt_of_checkSubtree chk_39_32.down) (validAt_branch (validAt_of_checkSubtree chk_39_33.down) (validAt_branch (validAt_of_checkSubtree chk_39_34.down) (validAt_of_checkSubtree chk_39_35.down))))))))))))))))))
private def chk_40_0 : PLift (checkSubtree (1,0,0,4,3) [(155, true), (46, true)] 0xfefe4ffec4fe36fe4afebbfefe6044fefe44b5fefe4870fefe2694fefeb8feb74efefeb6fe22fe9447fefe60fefe145efefe2d7bfefe60fe6315c6fefe5efe15febbfe7bfe80feb2fefe26fe5ea4fefefe93b6fe6fc45f = true) := ⟨by decide +kernel⟩
private def chk_40_1 : PLift (checkSubtree (1,0,0,4,3) [(155, true), (46, false), (196, true)] 0xfefefe6f40fe32feabfefe369efe85fefebcfe174efefe9e7dfefefebc4efe17fea8fe26fefefe419549fefe952f22fefe5cfe65fe17fe5bfefe7dfe6f40fefe41fe17fe44fe2f22fefe22fe93c0fefe22fe4efefec02694b6 = true) := ⟨by decide +kernel⟩
private def chk_40_2 : PLift (checkSubtree (1,0,0,4,3) [(155, true), (46, false), (196, false), (198, true)] 0xfefefe5fb1fec1fe2dfe29fefeb162fe73fefeb185fefe36fe99fe62abfefefe9eb1fe7bfe37fe6dfe14fea6fefeb16240fefe41fe5efe60fec0fe09fea4fefe41fe6d17fefe41fea42ffefe1e44fefe4efe6d1322 = true) := ⟨by decide +kernel⟩
private def chk_40_3 : PLift (checkSubtree (1,0,0,4,3) [(155, true), (46, false), (196, false), (198, false)] 0xfefe57fe73fefe2bb2febbfeb1fe7dfefe36b6fefeb50afefe1476fefe13fe492dfefefe433675fe85fefe2ffe43fec0fe2afefeb763fe6cfe4422fefefe2d40fefeb7fe2d22fea8fefe5e174efefefe6140fe90fe94fefe41fe4e22fefe22fe3699fefe40fe2226c7fefec7fe6dfeb5fefe13fefe466d2ffefe6dfeb51762 = true) := ⟨by decide +kernel⟩
private def chk_40_4 : PLift (checkSubtree (1,0,0,4,3) [(155, false), (65, true), (105, true)] 0xfefeb8feb5feb2fec7fe8dfe6cfea3fefe81b7fefe0973fefe12fe27fe70fe5efe7dfefe27b343fefe34fe39fefe7b2dfefe2717fefe7bfe5eb7fefe7bfe17c7fefefe6217244e = true) := ⟨by decide +kernel⟩
private def chk_40_5 : PLift (checkSubtree (1,0,0,4,3) [(155, false), (65, true), (105, false), (112, true)] 0xfefe78fe1ffe22fefe2213fefe15b7fefe22fe78fe7ffe394e = true) := ⟨by decide +kernel⟩
private def chk_40_6 : PLift (checkSubtree (1,0,0,4,3) [(155, false), (65, true), (105, false), (112, false)] 0xfefe13fe3efe8dfefe5f17fefe152efea0fefec6fefe136d2ffefe17fe22fe2ffe2afe91fe5ffe9cfe1ffe73fe6ffefeadfeb2feaa3dfefe10fec4394efefefe285afeaffe27fe2bfefe5afe17fe27fe394efefe4eba78fefe12fe13fe09fe2efe9dfefeaffe29fe39feb5fefe91ad4efefefeb14e2d5efefeb2fe2afe73fefeb2fe7326fefefeafb15efefe78fe1f6dfefe5afe12fefe73fec6a42f46 = true) := ⟨by decide +kernel⟩
private def chk_40_7 : PLift (checkSubtree (1,0,0,4,3) [(155, false), (65, false), (90, true), (43, true)] 0xfefeadfe5efe34fefe78fefe2a09feb681fefe5efe09fec7fe4549fefeb0fe40a1fefe3efefe6c09c0fefe4bfe0ffe2afe60fefe4bc72f = true) := ⟨by decide +kernel⟩
private def chk_40_8 : PLift (checkSubtree (1,0,0,4,3) [(155, false), (65, false), (90, true), (43, false), (36, true)] 0xfefeb9fe4bfefe72fefe7a4e40fefe4bfe6dfe5e78 = true) := ⟨by decide +kernel⟩
private def chk_40_9 : PLift (checkSubtree (1,0,0,4,3) [(155, false), (65, false), (90, true), (43, false), (36, false), (199, true)] 0xfefe2cfe2efe2ffe17feacfea2fe56fefe4034fe71fe38fefe62fe90a7fefe7828fefe40a3fefeaffeadfe4bbbfefe4bfec094 = true) := ⟨by decide +kernel⟩
private def chk_40_10 : PLift (checkSubtree (1,0,0,4,3) [(155, false), (65, false), (90, true), (43, false), (36, false), (199, false), (198, true)] 0xfefe8dfeb9fe5efe62fe3dfefe4098fe2dfefe13feb936fe7afefe4072fefe16feb909 = true) := ⟨by decide +kernel⟩
private def chk_40_11 : PLift (checkSubtree (1,0,0,4,3) [(155, false), (65, false), (90, true), (43, false), (36, false), (199, false), (198, false)] 0xfefe49fe48feb8fe2dfefe15acfefe9c7efefeb463fefe40feb21ffefeb07afefe26fe6dfe56fe724dfefe4b7bfefeadfe62fefe6d153efefefeb213fe46fe1ffeaffefeb6fe4b122ffefe12fe7bfeaffe16feb9fe57fe7efefe784dfefe72b4fefeb175fefe2e145efefe36fe40fe62fe78fea338fefebefeb8fe36fe34fefe81feb8fe4baffefeb8feb68dfefeb8fe5ebbc4fefe40fefe40feb0b6fefefeb0494b76 = true) := ⟨by decide +kernel⟩
private def chk_40_12 : PLift (checkSubtree (1,0,0,4,3) [(155, false), (65, false), (90, false), (105, true), (109, true)] 0xfefea0fe15fe12feb7fec7fe2cfe03feadfec1fe75fea4fefe1587fefe2efe12fe7afe0eb5fefe12feb1fe10b3fefeb5feadfefeb381fefe33feb3feb54917 = true) := ⟨by decide +kernel⟩
private def chk_40_13 : PLift (checkSubtree (1,0,0,4,3) [(155, false), (65, false), (90, false), (105, true), (109, false)] 0xfefefe482efebefe25fe17fefe274efe64fefead3dfefe39fe2749fefe2a5cfefe90fe5fbffefe179cfefe2efe17fe9cc0fefe4bfeaffeb7fe8dfe73fe4afefefe3d2a4efefe40fe4bfe56feab2f12fefe4bfeb2fe4afefe2a4efefe5ffe4bfea7c7b0fefe94fe17fefe4efe46fe2f12fefec6fe62feb0fe37fe10b2fefe5fa8fefe14fec0fefe48b22e26 = true) := ⟨by decide +kernel⟩
private def chk_40_14 : PLift (checkSubtree (1,0,0,4,3) [(155, false), (65, false), (90, false), (105, false), (34, true)] 0xfefe91fe4efe40fe62fe4bfefe8dbffefe092bfebafefe94fe9070fefe8dfe13fe2afe8ffe32fe7f2ffefe40fe78fe32fec0fe5cfeb4fefe4bfec72ffefe40fec4fec74eaffefefe2db8feadfefe8ffe14fec0affefe70feaffe2dfebfb2feba26 = true) := ⟨by decide +kernel⟩
private def chk_40_15 : PLift (checkSubtree (1,0,0,4,3) [(155, false), (65, false), (90, false), (105, false), (34, false)] 0xfefe40fe4dfefe634bfefe90c6febafefe45fefe71101efefefe4b90fe7b37fe64fefe2afe15fe4bfeabfec0febafefefe734b39fefe43fefe91fe7b4bfe6b2ffefe15fe4efefe7bab6e12fefe7bfec4fe43fe62fefe6b09fefe4b1efefeb6fea448fefe74fefe7c4bfefe8d2a175f = true) := ⟨by decide +kernel⟩
private theorem orb_40_ok : NoSol (orbitRem (toFun5 (1,0,0,4,3))) (orbitRem (toFun5 (1,0,0,4,3))) 17 :=
  noSol_of_orbit_validAt (r := (1,0,0,4,3)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_40_0.down) (validAt_branch (validAt_of_checkSubtree chk_40_1.down) (validAt_branch (validAt_of_checkSubtree chk_40_2.down) (validAt_of_checkSubtree chk_40_3.down)))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_40_4.down) (validAt_branch (validAt_of_checkSubtree chk_40_5.down) (validAt_of_checkSubtree chk_40_6.down))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_40_7.down) (validAt_branch (validAt_of_checkSubtree chk_40_8.down) (validAt_branch (validAt_of_checkSubtree chk_40_9.down) (validAt_branch (validAt_of_checkSubtree chk_40_10.down) (validAt_of_checkSubtree chk_40_11.down))))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_40_12.down) (validAt_of_checkSubtree chk_40_13.down)) (validAt_branch (validAt_of_checkSubtree chk_40_14.down) (validAt_of_checkSubtree chk_40_15.down))))))
private def chk_41_0 : PLift (checkSubtree (1,0,3,4,2) [(75, true), (179, true)] 0xfefe1efe69feb7fe26fefe7855fefeb1fe69fe78fe345efefe73fe62fe0e6dfefe12fe63fefeb15efefe64be77fefe48fe49fe55fefe7b69fefefea44778fefe49c0c7fefe5efeacfe69fefe78fe495539 = true) := ⟨by decide +kernel⟩
private def chk_41_1 : PLift (checkSubtree (1,0,3,4,2) [(75, true), (179, false), (57, true)] 0xfefe10fefe9bc6fec7fefeb8fe77c4fefe79fe49fe77fe6cfe76fe5facfefeb9feb0fe6cfec4fefec43662fefe7afe2bfe1dfe69fefe77a7fefeac555efefe1594 = true) := ⟨by decide +kernel⟩
private def chk_41_2 : PLift (checkSubtree (1,0,3,4,2) [(75, true), (179, false), (57, false), (153, true)] 0xfefe40feaffe5cfe29fe6ffe70fefe3456fefe2efe145ffefefe48ab36fefe5efeb2fe44fe84fefe36abc6 = true) := ⟨by decide +kernel⟩
private def chk_41_3 : PLift (checkSubtree (1,0,3,4,2) [(75, true), (179, false), (57, false), (153, false), (171, true)] 0xfefea9fe98fe2efe66fe5efebcfefe2afe4955fe60fefe2a61fefe36fe5efeb2fefe48c477fefefea977fec7fefe77c6fefe56c432 = true) := ⟨by decide +kernel⟩
private def chk_41_4 : PLift (checkSubtree (1,0,3,4,2) [(75, true), (179, false), (57, false), (153, false), (171, false), (164, true)] 0xfefec0fe2efe1ffeb0fe5efe7cfefeb1acfe64fefefe482e78fefefeb549fefeb5fe5e2ec6 = true) := ⟨by decide +kernel⟩
private def chk_41_5 : PLift (checkSubtree (1,0,3,4,2) [(75, true), (179, false), (57, false), (153, false), (171, false), (164, false), (31, true)] 0xfefe02fe1dfe55fe36fec4fec1fe32fefeb7feb1feb2fec477 = true) := ⟨by decide +kernel⟩
private def chk_41_6 : PLift (checkSubtree (1,0,3,4,2) [(75, true), (179, false), (57, false), (153, false), (171, false), (164, false), (31, false)] 0xfefe98fea0fe43fea2fe55fe66fefeaf77fe91fefeb2fe5e2dfefeaffe5e38fefe87fe77fe981efefe43fe6e32fefe81feadfea0feb0fe1efe29fe78fefe2bfeb2feb6fe5b77fefeacfe71fe743448fefeb5fec7fe2cfefeaf77fefe32fe9ac6feb7fe37fefe78fe5e66fefec8fec7fec63849fefefebe49fe8ffe94fefe9efe2bfe12fefe8dfe9bb677fefe9e5cfefe49fe56fe57fe26feacfeadfe64b8c4 = true) := ⟨by decide +kernel⟩
private def chk_41_7 : PLift (checkSubtree (1,0,3,4,2) [(75, false)] 0xfefe40fefeb8fe49fe2dfe0efe14fea6fe70fefe66feb4feb1fe65affefeb86b1dfefefe7d48fefe43fe4777fefe1efe56fefe377549fefe42fe56feb6fefe724540fefe40fe1efefe466d10fefe56feb2fe6dfefe70fe56fefe925e43fefe70fe46b04169 = true) := ⟨by decide +kernel⟩
private theorem orb_41_ok : NoSol (orbitRem (toFun5 (1,0,3,4,2))) (orbitRem (toFun5 (1,0,3,4,2))) 17 :=
  noSol_of_orbit_validAt (r := (1,0,3,4,2)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_41_0.down) (validAt_branch (validAt_of_checkSubtree chk_41_1.down) (validAt_branch (validAt_of_checkSubtree chk_41_2.down) (validAt_branch (validAt_of_checkSubtree chk_41_3.down) (validAt_branch (validAt_of_checkSubtree chk_41_4.down) (validAt_branch (validAt_of_checkSubtree chk_41_5.down) (validAt_of_checkSubtree chk_41_6.down))))))) (validAt_of_checkSubtree chk_41_7.down))
private def chk_42_0 : PLift (checkSubtree (1,2,0,0,0) [(34, true), (130, true)] 0xfefefe3b1efe62fefe8fc7fefe9bfe91c6fe61fe9cfefe89c4fefe0b34fe38fe6cfefe1efe2e14fefe20fe9910fefefeb3fe26036afefe1efe2dfeb160fefe2bfe13fe20fe4345fefe2bfe5ffec0fe65fefe1eacfe7db9 = true) := ⟨by decide +kernel⟩
private def chk_42_1 : PLift (checkSubtree (1,2,0,0,0) [(34, true), (130, false), (177, true)] 0xfefe10fe81fe44fe75fefe202ffefe7114fefe71feb3acfefe81fe037bfefe63a7fefe46feb32dfefe62feb8bdfefe9bfe62fea1feacfe89fe26fefe13fe102fc6 = true) := ⟨by decide +kernel⟩
private def chk_42_2 : PLift (checkSubtree (1,2,0,0,0) [(34, true), (130, false), (177, false), (70, true)] 0xfefe03fe15fe2dfe20fe17fe70fe10fe65fe6cfefe88fe9ec7fefeb8fe9efe9bfefe9e13c4 = true) := ⟨by decide +kernel⟩
private def chk_42_3 : PLift (checkSubtree (1,2,0,0,0) [(34, true), (130, false), (177, false), (70, false), (112, true)] 0xfefe41fe8dfefe038ffefefe131556fe44fefe3e17fefebefe992ffefe99fec7fe78b0 = true) := ⟨by decide +kernel⟩
private def chk_42_4 : PLift (checkSubtree (1,2,0,0,0) [(34, true), (130, false), (177, false), (70, false), (112, false), (157, true)] 0xfefe03fe2ffeb6fe34fe37feacfefe8939fefeb0fec5fe0b78 = true) := ⟨by decide +kernel⟩
private def chk_42_5 : PLift (checkSubtree (1,2,0,0,0) [(34, true), (130, false), (177, false), (70, false), (112, false), (157, false), (75, true)] 0xfefeabfec2fefe845ffe2ffefe73fe6c39feb3febafe24fe25fefead3efefe03feb2c6fefe40febefe5ffe44feba0b = true) := ⟨by decide +kernel⟩
private def chk_42_6 : PLift (checkSubtree (1,2,0,0,0) [(34, true), (130, false), (177, false), (70, false), (112, false), (157, false), (75, false), (64, true)] 0xfefefe6126fe15fe17fe2ffe88fefebec4fe10fefe2efe175ffefe88fe1e0bfefe03fe2084fefefe6f03fe0bfe3dfe2ffe2dfe3989 = true) := ⟨by decide +kernel⟩
private def chk_42_7 : PLift (checkSubtree (1,2,0,0,0) [(34, true), (130, false), (177, false), (70, false), (112, false), (157, false), (75, false), (64, false)] 0xfefeb2fec6fe9efe5dfefe9157fefe15fe0920fefe43fe20fe2ffe5f88fefe43fe57fe9ebefefefe154325fefefe6b03fe56feba94fefe84fe94fefe6cb5fe81fea1fe5db0fefe79fe13febefe5ffec593fefeadfe1efe65fec0fe42fefe2ffeb3fe9109fe258ffefebbfe89fe20fe6cfe44fea8fefe1ec7fefefe0b89fe43fefe8420c6fefe84fe89fe20febbfebefe34fe7dc49b = true) := ⟨by decide +kernel⟩
private def chk_42_8 : PLift (checkSubtree (1,2,0,0,0) [(34, false), (198, true), (23, true)] 0xfefe3efefe3d88fe89fe72fe48fe9dfefe3d03fefe2afe89fe8849fefe49fe3efe2a9bfefefeb23efe3d4bfefe3efefe431dfefec18927fefe43fe1dfebbfe7d0bfefe2afe1dfe89fe4bfefe9827fefe2a8820 = true) := ⟨by decide +kernel⟩
private def chk_42_9 : PLift (checkSubtree (1,2,0,0,0) [(34, false), (198, true), (23, false), (54, true)] 0xfefe0efe89fefe0e88fe73fe70fe2cfefe88fe995ffefe15fe20fe0b4bfefe3dfe15feb9fefe394bfefe4bfe992f08 = true) := ⟨by decide +kernel⟩
private def chk_42_10 : PLift (checkSubtree (1,2,0,0,0) [(34, false), (198, true), (23, false), (54, false), (20, true)] 0xfefe32feb9fefe4012fefe441dfefebb63fe7dfefe1dfe89fe20fe0bfe7d2e = true) := ⟨by decide +kernel⟩
private def chk_42_11 : PLift (checkSubtree (1,2,0,0,0) [(34, false), (198, true), (23, false), (54, false), (20, false)] 0xfefe40fe4bfe99fe98fe70feacfefe1047fefe4bfe89febefea5fefeb2fe2f3208fefe12fe9bfebefe70fefe38fe3489fe251dfefe31fe1dfe08fec0fefebeacfe7dfefe7d1ffe610bfefe57fe2efe89fe4bfe88feacfefe57fe12feab2ffefe1d0a20fefe8dfe3efefe8d2efefe2afe392ffefefe2d2efefe102f89bffefe15fe2ffe2efe63fefe2f479f = true) := ⟨by decide +kernel⟩
private def chk_42_12 : PLift (checkSubtree (1,2,0,0,0) [(34, false), (198, false), (196, true)] 0xfefe0dfe36feb9fefe15fe4b2efefe12fe4017fefeacfebbfe44fe5cfe88fe94fefe0a82fefe15fe344bfefe82feb6fe15fe3989fefe5764fefe2afe15fe73feb9fe64febb201dfefe4afe88feaffe91fe87fefe9113fefe10feb8fe634bfefe10fe4bfe7dfefeb8feb68940fefe32fe40fefe2f63fe3efe94fe1320fefeb8fe6bfe4bfeadfe7d0b08 = true) := ⟨by decide +kernel⟩
private def chk_42_13 : PLift (checkSubtree (1,2,0,0,0) [(34, false), (198, false), (196, false), (75, true)] 0xfefefe2c12fefe39fe0efefe36b52efefeb0feaf17fefe48fec2fe78feb3fe20fe62fe81fea2fe73fefeb7fead171dfefe40fe78feb8fe13fefe39feb8fe6bacfefe6220fefe39a3fefe63fefebe2ffe13abfefeacfeabfefe7bc20bfefe10fe157608 = true) := ⟨by decide +kernel⟩
private def chk_42_14 : PLift (checkSubtree (1,2,0,0,0) [(34, false), (198, false), (196, false), (75, false), (136, true)] 0xfefe20fe0bfeaffe2afeb3fe74fe5dfefe43fe47fe9c03fefe43fe44fefeb7781dfefefeb6436cfefe43fe2efe2f08fefeb8feb7fefeb3fe2e0bfefe102056fefe0afe10fefe2743fefe310bfefeb7fe10fe2a2017fefe12fe0efefe0e0bfefe1520fefe7bfe56fe570836 = true) := ⟨by decide +kernel⟩
private def chk_42_15 : PLift (checkSubtree (1,2,0,0,0) [(34, false), (198, false), (196, false), (75, false), (136, false)] 0xfefe40fefe152efefe40fe5f17fefe78fe15fefeabfebb40fefe4017fefefebb402ffefefe8340fe630b08fefeb3feacfe48feb9fefe15bbfe87fefefe6eb6b5fefeb4befefe0a6cfefec283fefe82fefe7cb4febdb2fefefe42aea9fefe57fe82feb2fe20fefead5ffefe41fead62171d = true) := ⟨by decide +kernel⟩
private theorem orb_42_ok : NoSol (orbitRem (toFun5 (1,2,0,0,0))) (orbitRem (toFun5 (1,2,0,0,0))) 17 :=
  noSol_of_orbit_validAt (r := (1,2,0,0,0)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_42_0.down) (validAt_branch (validAt_of_checkSubtree chk_42_1.down) (validAt_branch (validAt_of_checkSubtree chk_42_2.down) (validAt_branch (validAt_of_checkSubtree chk_42_3.down) (validAt_branch (validAt_of_checkSubtree chk_42_4.down) (validAt_branch (validAt_of_checkSubtree chk_42_5.down) (validAt_branch (validAt_of_checkSubtree chk_42_6.down) (validAt_of_checkSubtree chk_42_7.down)))))))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_42_8.down) (validAt_branch (validAt_of_checkSubtree chk_42_9.down) (validAt_branch (validAt_of_checkSubtree chk_42_10.down) (validAt_of_checkSubtree chk_42_11.down)))) (validAt_branch (validAt_of_checkSubtree chk_42_12.down) (validAt_branch (validAt_of_checkSubtree chk_42_13.down) (validAt_branch (validAt_of_checkSubtree chk_42_14.down) (validAt_of_checkSubtree chk_42_15.down))))))
private def chk_43_0 : PLift (checkSubtree (1,2,0,0,1) [(57, true), (137, true)] 0xfefec7fec4fe55fe09fefe6eb0fefe4147fefe4127fefe442cfefe8dfefeb341b7fefe33fe41fe09febbc6fefea6fe15fe3efefe62bbadfefe8dfe9bfe40feb6fe27fe55fefe27c1fe6c10fefe41fe0efe2dfe5afe14fe44fefe41fe332efefeb8feb009fefec4fe143e0b = true) := ⟨by decide +kernel⟩
private def chk_43_1 : PLift (checkSubtree (1,2,0,0,1) [(57, true), (137, false), (11, true)] 0xfefe55fe08fe5afea8fefebe24fec6fefe4bfe8213fefe8ffebbfe9414fefe2bfe4961fefeaffec4fe5ab6fefebefe5afe14fe08feb6fe3d36fefe6bfe1efe70fefe65550efefe08fe65fe2ea0fefe91fe09fe1efefe4bab73fefe37fe5afe47feb6fe94fe44fe5778fefe5afec4fefeacfe5a4b9e = true) := ⟨by decide +kernel⟩
private def chk_43_2 : PLift (checkSubtree (1,2,0,0,1) [(57, true), (137, false), (11, false), (75, true)] 0xfefe2efe86fec4fe78fe98feb3fefe6b91fefe76b6fefebe63fefeb5fe175ffefe12fe1ffe63fe622ffefec2fe17fe703efefe62feb3fe10b1fefeb7fe10fe5ffe80bc = true) := ⟨by decide +kernel⟩
private def chk_43_3 : PLift (checkSubtree (1,2,0,0,1) [(57, true), (137, false), (11, false), (75, false)] 0xfefe65fefe8215fec7fefe2f62fefe41abfefefe73b8c4fefe15fe10c6fefe55fe6240fefe87bdfefe62fe106ffefe09fe10fec6fe5afefe3e5517fefe5afe5561fefe5afe0efe2ffe5ffe8dfefe84fe6c10fefe157388fefe8dfeabfe41fefeab62fe15fe6ffefebffe108808 = true) := ⟨by decide +kernel⟩
private def chk_43_4 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, true), (95, true)] 0xfefeaffe2ffefefe26af2efe70fefe43fe37fec49bfefe3dfefe4620fefe209b17fefe0afe20fe0bfefe7817fefeb02afefe0afe2e2655 = true) := ⟨by decide +kernel⟩
private def chk_43_5 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, true), (95, false), (86, true)] 0xfefefe2a43feb1fefe1ffe9426fefe84fe9bfe6ffe9120fefe43fe44fe2d0bfefe0bfeadfe2afe2dfefe10fe2f205a = true) := ⟨by decide +kernel⟩
private def chk_43_6 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, true), (95, false), (86, false), (38, true)] 0xfefe42feb8fe65fe43fe2efefe5732fefe0891fefe5794fefec1fec7fe14fefebf081ffefefe135afe08fe61fe65fe94fe5bfe70fe60fe6ffefe42fec79803fefe43fe75fe1ffefe08c4b7 = true) := ⟨by decide +kernel⟩
private def chk_43_7 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, true), (95, false), (86, false), (38, false), (47, true)] 0xfefe46fe5afefe4755fefeb781fe2bfe6cfefeb13bfefe128ffefe20feaffec608fefe20fe08fe992a = true) := ⟨by decide +kernel⟩
private def chk_43_8 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, true), (95, false), (86, false), (38, false), (47, false), (112, true)] 0xfefeb2fe17fe2efeb6fefe328ffefec0fe173e = true) := ⟨by decide +kernel⟩
private def chk_43_9 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, true), (95, false), (86, false), (38, false), (47, false), (112, false)] 0xfefe55fe5afe80fe9dfe27fefe12fe5afefe469e20fefefe55fe5a430bfefe0bfe6b94fefe43fe17fefe17202afefe46fe3673fefea4fe0d60fefe1ffec6fe2afe0afefe435708fefefe71affeb9fe3bfefeadfe08c6fefe43fe44b3b1fefec4fe09fe60fe73fefead3e8ffefe76fe43feb9fe6ffefe08c4fefe4381fe64b6fefe43fe46fec1fe44fefec12efefe3dadfefe20fe551798 = true) := ⟨by decide +kernel⟩
private def chk_43_10 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, false), (38, true), (20, true)] 0xfefeb6fefead12fec6fefeafc7fefeab6ffefe12fe40c4fefe12fec484fefe9bfeb985fefefeac03fefeab0863fefe7bfe94fe74fe34fe84fefe038dfefe4bfe74552e = true) := ⟨by decide +kernel⟩
private def chk_43_11 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, false), (38, true), (20, false), (123, true)] 0xfefe2efe5afe55fe08fefec24bfefe57fe0338fefe55fe03fe2fb1fefe55feb1fe63fe0e17fefe0386fefe03fe2ffe41fe42fea4fe5f48 = true) := ⟨by decide +kernel⟩
private def chk_43_12 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, false), (38, true), (20, false), (123, false), (8, true)] 0xfefe1ffeaffeb8fe84fefeafc7fefeb2fe84c6fefec7fec6febdfea9abfefe81feb8fe10fe15fea1fe17c4fefeb8fe46feaffefe8940fefe843761 = true) := ⟨by decide +kernel⟩
private def chk_43_13 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, false), (38, true), (20, false), (123, false), (8, false), (132, true)] 0xfefea9febdfeb0fefeb681feb3fefe1fbbfefeb8fe33fe7dfea0feb7feb0c2fefe1ffeb3febbad = true) := ⟨by decide +kernel⟩
private def chk_43_14 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, false), (38, true), (20, false), (123, false), (8, false), (132, false)] 0xfefeb5fea2fe2ffe2efec7fefe40feb8fe44fe41c4fefefe8d03fe89c6fefe65fe03fec7fe9eaffefe03fe2efe61acfefefe8d3dfe49fe2dfe10feb1fe8617fefefe820afefe70feabfea9fe6303fefeb36afefe0346fefe61fe4bfe3ec2fefe40feb098fefefe4bfe9e03135afefe57fe0afe9bfeacfe17feb5fe75fe6efe8ffefe4bfe57c2fefeb9fe12fe863dfefe41fec2feb1fe5f1f55 = true) := ⟨by decide +kernel⟩
private def chk_43_15 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, false), (38, false), (125, true)] 0xfefe27febefefe272efefe63fe622ffefe2e15fefe1efebefe55fec117fefe56fe1efeb5fe41fe6bfefe2dc4fefec7fe5ab90bfefe62fe2afefe5a1efe56fefec6bbfefe2afe17fe822720fefebbfe27fefefe174355fefec6081ffefe2ffefe5a0bfefe2f08fefe5a20fefe08fe0bfe2abe2b = true) := ⟨by decide +kernel⟩
private def chk_43_16 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, false), (38, false), (125, false), (126, true)] 0xfefe11fe0bfeb9feadfeb7fefe2efe2ffea0c2fea2fefe0b96fefefe794b36fefefe154b32fefeadfe78bafefefe124b9dfefe15fe91feb7fe87fe28fefe108ffefe1023fefe8f0920fefefe6f40fe44fe82fe2dfefe5dbbfefe153efe9d89fefe3bfefe20fe4bfe09fe8949fefe20fe99fe853e17fefe2ffeb2fe15fe17fefebebafefe20febebbab = true) := ⟨by decide +kernel⟩
private def chk_43_17 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, false), (38, false), (125, false), (126, false), (66, true)] 0xfefefeacfe40fe8235fefe443efefe3bfe3efe56fe9e20fefe3efe74fefe7120fefeb95517fefe40fe82fe5afeb60bfefe81fe82fefeb12ffefeaafea42e48fefefe657bfe2ffefe8217fefe09fefe5cfec49efea2202afefefe82b8feb0fefe6381fefe2380bcfefe7bfe3dfeb1fe0bfefe2afe56206f = true) := ⟨by decide +kernel⟩
private def chk_43_18 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, false), (38, false), (125, false), (126, false), (66, false), (132, true)] 0xfefe35feabfefeabfe2f08fefefeab1255fe23fea3fefeabfe4afe94fe9bfea00bfefec2fe2dfe135afefe34feabfe63fec6fe5ffe62fefe5ffe0a5517fefe0bfefe34ab6ffefefeafc2fea0fe8dfe55fe5afefeb645fefec2c7fe64fefefe5f17fe15fefe5dbbadfefe2afefe4117fefe17379bfefebbfefe2a5afe6afec4fefe64270920 = true) := ⟨by decide +kernel⟩
private def chk_43_19 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, false), (38, false), (125, false), (126, false), (66, false), (132, false), (130, true), (30, true)] 0xfefe15fe89fe0bfe17fe8ffefead20fefeacfe2798fefe0bfe1745 = true) := ⟨by decide +kernel⟩
private def chk_43_20 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, false), (38, false), (125, false), (126, false), (66, false), (132, false), (130, true), (30, false)] 0xfefe0afeacfe2ffe37fe2dfe08fec7fefe23c4fefec3b5febafefe03fe08c6fefec2fe5afeadfefe37fe272d0bfefe71fec2fec4feb5fefe2f5afe3d20fefe0afe0bfe55fe45fec6fefe37fead2017fefe55fe08fe03fe0bfefe563dfe75fe98fefe37fe482ffefeb873fefe8738fefe45fe0bfea07bfefe38fe569d89fefec2fefe340bfefe4c20fefe34fe56fe15fea023fefe3dfe55fe2afefe6220175f = true) := ⟨by decide +kernel⟩
private def chk_43_21 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, false), (38, false), (125, false), (126, false), (66, false), (132, false), (130, false), (134, true)] 0xfefe34febefebbfe9bfefe345afefec1fe2afebb17fefe4afe13fe34fefe340afefe34fe4a17fefe2dfe17fe5a0bc2 = true) := ⟨by decide +kernel⟩
private def chk_43_22 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, false), (38, false), (125, false), (126, false), (66, false), (132, false), (130, false), (134, false), (106, true)] 0xfefe91feaffe09fefeafa8fefe418ffefe7bfe20abfefe4481fefe2bfe0bfefec048fefe091734fefe91fe89fefe48fe38fea144bf = true) := ⟨by decide +kernel⟩
private def chk_43_23 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, false), (38, false), (125, false), (126, false), (66, false), (132, false), (130, false), (134, false), (106, false), (72, true)] 0xfefe3ffe2efefe5fb9fe60fec6fefe7cb0fefe2efe0afe43b1fefe63b7fefe15fe2efeab20fefe9bfe5a13fefe5637fefefe4b03fe088dfefe3dfe2efec60efefefe7f55fe5afea4fefe2508fefe2536fefeb1fe12102ffefe32fe2efe5afec4fec6fe2dfefe2eacfefe2e5ffefe56feab36fefe56fe2e440bfefe20feaefe62fefeb17bfefe0b34a9fefefe7c41feb7fefe154bfefe9944fefeb0fec4b6fefeb2fe0efea8ac70 = true) := ⟨by decide +kernel⟩
private def chk_43_24 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, false), (38, false), (125, false), (126, false), (66, false), (132, false), (130, false), (134, false), (106, false), (72, false), (56, true)] 0xfefe27fefe4089fe56fefe36fec24bfefeafc7fefe49fe5ab9fefe5afe2f2bfefeb8fe41fe2bc4fefe7bfeb1fefe7217fe87c6fefefeabfec4fe5a204cfefe10fe17fe87fe6bfefebb5dfefe40fe089efefea8febeac35 = true) := ⟨by decide +kernel⟩
private def chk_43_25 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, false), (38, false), (125, false), (126, false), (66, false), (132, false), (130, false), (134, false), (106, false), (72, false), (56, false), (61, true)] 0xfefebbfefe124bfe85fe76fefe08fe0bfe2a87fefeb5bafefe1209fefe12fefeaa346ffefe43fec4fe08fe55fec680fefe0bfe20fe43fefe134b5afefe80fe03fe99fe9dfe0efebcfefe43fe560bfefe80fe03fe5620fefeadfec6fe853cfefe4bfe87fe80fefeb9ac5517 = true) := ⟨by decide +kernel⟩
private def chk_43_26 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, false), (38, false), (125, false), (126, false), (66, false), (132, false), (130, false), (134, false), (106, false), (72, false), (56, false), (61, false), (112, true)] 0xfefefe4341fe55fe40fe4bfeb6fefe0bfeb9c7fefe5ffe08feb9c6fefeacfec7fe999efefe3cfe3e44fefec6feb0fe9eabfefe89fe4afe81fe4bfefe5641fefe910ec4 = true) := ⟨by decide +kernel⟩
private def chk_43_27 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, false), (38, false), (125, false), (126, false), (66, false), (132, false), (130, false), (134, false), (106, false), (72, false), (56, false), (61, false), (112, false), (69, true)] 0xfefec2fe43feb6feadfe6bfec4fefeb1fe72fe7417fefe89feb6fefe91082b = true) := ⟨by decide +kernel⟩
private def chk_43_28 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, false), (38, false), (125, false), (126, false), (66, false), (132, false), (130, false), (134, false), (106, false), (72, false), (56, false), (61, false), (112, false), (69, false), (60, true)] 0xfefefe1f83fe47feacfefe896ffefe0b37fefe49fe03fec2fe73fe6ffefe36fe5afe11feb57bfefe78a04bfefebefefe7bfe0bfe1789fefe0e6e41fefe81fe20fe89feadfefe89fec4fead0b44 = true) := ⟨by decide +kernel⟩
private def chk_43_29 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, false), (38, false), (125, false), (126, false), (66, false), (132, false), (130, false), (134, false), (106, false), (72, false), (56, false), (61, false), (112, false), (69, false), (60, false), (67, true)] 0xfefe12fe80feb5fe6bfe1ffefe3b83fe5cfec0fe9efefe4074fefe1556fefe2d60fefe83fe5517fefe7ffe15feae3efefe15fe3b09fefe2efea8fe17acfefe4bfe40fefeac7a2afefe9bfe3efe8044fefeb0fefe60b8bcfefe3bfe08feb3fec6fe47feb9fe80fefe2d37fefe83b6fefe2bfe3bfea95afefe40fe4bfe9b7a0b = true) := ⟨by decide +kernel⟩
private def chk_43_30 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, false), (38, false), (125, false), (126, false), (66, false), (132, false), (130, false), (134, false), (106, false), (72, false), (56, false), (61, false), (112, false), (69, false), (60, false), (67, false), (32, true)] 0xfefe3efe3bfefe7a2afefefeaf15fe47fe87fefe8117fe3efeb6fefe9e73fefe730946fefefe9e46fe73fe2afe285afefe9bfefe4bfe9efe6bfe4446fefebe56c4 = true) := ⟨by decide +kernel⟩
private def chk_43_31 : PLift (checkSubtree (1,2,0,0,1) [(57, false), (136, false), (38, false), (125, false), (126, false), (66, false), (132, false), (130, false), (134, false), (106, false), (72, false), (56, false), (61, false), (112, false), (69, false), (60, false), (67, false), (32, false)] 0xfefe1ffe03feb9febdfefe46fe032ffefefe2c4615fefe4ba0fefe0a73fefe81fe49fead17fefe0325fefe62feb6fe15fefe2b08c4fefeabfeb66ffefe75feb8fe41fefe4678fec7febeb3fefe9bfefe9babfebbfe91fe2bfec2fe47fe8dfea3c6fefe46feb8fec6febdfe47fe37fe08fefeb1feab62fefe4cb6fefe98febdfeb35a0b = true) := ⟨by decide +kernel⟩
private theorem orb_43_ok : NoSol (orbitRem (toFun5 (1,2,0,0,1))) (orbitRem (toFun5 (1,2,0,0,1))) 17 :=
  noSol_of_orbit_validAt (r := (1,2,0,0,1)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_43_0.down) (validAt_branch (validAt_of_checkSubtree chk_43_1.down) (validAt_branch (validAt_of_checkSubtree chk_43_2.down) (validAt_of_checkSubtree chk_43_3.down)))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_43_4.down) (validAt_branch (validAt_of_checkSubtree chk_43_5.down) (validAt_branch (validAt_of_checkSubtree chk_43_6.down) (validAt_branch (validAt_of_checkSubtree chk_43_7.down) (validAt_branch (validAt_of_checkSubtree chk_43_8.down) (validAt_of_checkSubtree chk_43_9.down)))))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_43_10.down) (validAt_branch (validAt_of_checkSubtree chk_43_11.down) (validAt_branch (validAt_of_checkSubtree chk_43_12.down) (validAt_branch (validAt_of_checkSubtree chk_43_13.down) (validAt_of_checkSubtree chk_43_14.down))))) (validAt_branch (validAt_of_checkSubtree chk_43_15.down) (validAt_branch (validAt_of_checkSubtree chk_43_16.down) (validAt_branch (validAt_of_checkSubtree chk_43_17.down) (validAt_branch (validAt_of_checkSubtree chk_43_18.down) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_43_19.down) (validAt_of_checkSubtree chk_43_20.down)) (validAt_branch (validAt_of_checkSubtree chk_43_21.down) (validAt_branch (validAt_of_checkSubtree chk_43_22.down) (validAt_branch (validAt_of_checkSubtree chk_43_23.down) (validAt_branch (validAt_of_checkSubtree chk_43_24.down) (validAt_branch (validAt_of_checkSubtree chk_43_25.down) (validAt_branch (validAt_of_checkSubtree chk_43_26.down) (validAt_branch (validAt_of_checkSubtree chk_43_27.down) (validAt_branch (validAt_of_checkSubtree chk_43_28.down) (validAt_branch (validAt_of_checkSubtree chk_43_29.down) (validAt_branch (validAt_of_checkSubtree chk_43_30.down) (validAt_of_checkSubtree chk_43_31.down)))))))))))))))))))
private def chk_44_0 : PLift (checkSubtree (1,2,0,0,3) [(155, true), (34, true)] 0xfefeb8fe44fea1fe47fe8ffe17fe81fe6cfe2dfe70fefe4337fefeb3fe99fe89c7fefe92feb1fe4bfe25fe71fe20fefeabbefefeb1fe4489fefe41fe8e17c6fefeb1febbfe39fe20fe3763fefe56fe10fe09fe3dfeacfe7dfefe1efe8344fefe1426c4fefe41fe5ffe63fe2bfe81a8fefefec21efe89fefec2fe89b1fefe1ec482 = true) := ⟨by decide +kernel⟩
private def chk_44_1 : PLift (checkSubtree (1,2,0,0,3) [(155, true), (34, false), (196, true)] 0xfefe32fe65fe17fe49feb7fe2bfe83fe6ffefe9414fefe8134fefe2b85fefeb6a8fefe9e7dfefe13fe2efe0bfefe1488fefeb61736fefe39fe83fefe3626fe3b1ffefe2afe4bfe32fe34fefe9226fe3bab = true) := ⟨by decide +kernel⟩
private def chk_44_2 : PLift (checkSubtree (1,2,0,0,3) [(155, true), (34, false), (196, false), (198, true)] 0xfefe13fe2efe2bfefead17fe5bfefeb1fe62fe0bfe98fe1040fefe1783fefe17fe88fe4b32fefeb1fe40fe17fe32abfefe6bfefe2732fe360afefe36fefe2ec0fefe3efe489971 = true) := ⟨by decide +kernel⟩
private def chk_44_3 : PLift (checkSubtree (1,2,0,0,3) [(155, true), (34, false), (196, false), (198, false)] 0xfefe3efe36feb7fefe26c7fe71fe85fefeb070fefeb5fe3649fefe2b7dfefe260afefeb5fec7fe89fefec7362ffefec3fe14fec7fe57fe42fefe14fec7362efefe40fe43fec7fe84fefe88c1fefe9dfe3db517fefe2ffe17fefeb032fe2dfe2efefe5fbdfea64b = true) := ⟨by decide +kernel⟩
private def chk_44_4 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, true), (97, true)] 0xfefec7fe20fe8dfe37fe89fe42fe91fefe0efe121ffefe1234fefec7febcb0 = true) := ⟨by decide +kernel⟩
private def chk_44_5 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, true), (97, false), (191, true)] 0xfefe33fe40fe88fe1efea0fe79feb5fe2ffe64fe1ffe37fefe0bfe8dfe1741fefe2782fe86fefe6ffe41fefe122010fefefea0b2fe57fe87fefe5fc7b0fefe26fe43fe89fefeadfe89feb31214 = true) := ⟨by decide +kernel⟩
private def chk_44_6 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, true), (97, false), (191, false), (23, true)] 0xfefe20fe0bfe11fec7fe84fefe43b9fefe27abfefe350afefe2779fefe0afe8426fe72fefe4974fefe12fe2729fefe11fec7fe62fe0b89fefe49fe62feb5fe814bfefe49fe3efeadfefe12fe5f20febbfefe27c110fefe49feb8fefe27c7fefe5620b3fefe7bfe0afefe4943fefe49fec7202a = true) := ⟨by decide +kernel⟩
private def chk_44_7 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, true), (97, false), (191, false), (23, false), (176, true)] 0xfefe49fe2ffefea82efe81feadfe7cfefe14fe4226fefe7cfec7c0fefe82a0fe2cfefe46fe2ffe2efe0b9ffefea8fe1576fefe5ffe4bfe26febbab = true) := ⟨by decide +kernel⟩
private def chk_44_8 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, true), (97, false), (191, false), (23, false), (176, false), (46, true)] 0xfefe42fe15feb9feb5fe89fe32fea6fefeafc7fefe159cfefe26fe15febdabfefe7bfe43feb90bfefe5ffe268efefeabfe4bfe8939fefe65fe56a0fefe0bfe26fefebcfe39158d = true) := ⟨by decide +kernel⟩
private def chk_44_9 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, true), (97, false), (191, false), (23, false), (176, false), (46, false)] 0xfefe12fe88fefec24bfefe1489fefe56fe3720fefefe7112fe49fe3efe41fec00bfefe2dfe12fe14fec4fe92febefe9c26fefe0bfe49feadfe821efefe3dfe26fe8842fefe41fe91fe8dfe32fefe4b2cfefe85fe2c2015fefe65fe48fe82febbfeacfefe4120fefeabfe43fe46fe89fe4bfefe3973fe6ffe82fefe4184fefe649ffefeb2c6fefe4bfe2062122f = true) := ⟨by decide +kernel⟩
private def chk_44_10 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, false), (59, true)] 0xfefe81fe2efefe8217fe03febffefec2feacfe88feb136fefe84fe6afefe6b6eaffefe82fefe26fefea01eaffe4122fefe62fe87fe42fe0efe135afefe36feaffec4fefe2b5afe4109fefe22feb6fe7bfefeb65afefe84fe62fe8d261ffefeadfeaffefeaf22fe89fefeadfe155afefead17fefe5cfe5afe22feabfefe4285263f = true) := ⟨by decide +kernel⟩
private def chk_44_11 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, false), (59, false), (90, true), (156, true)] 0xfefe13fe03fe20fefeb74bfe73fefeb75dfefe88c7fefe092bfefe26fe4b57fefe4870fefec2fe89feb5fe2afe2bfea8fefe572640 = true) := ⟨by decide +kernel⟩
private def chk_44_12 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, false), (59, false), (90, true), (156, false), (43, true)] 0xfefe84fe40fe0bfeb3feb5fefe7d9efefe78feb681fefeb745fefe85fe92fe34fe423efefe40feb0fec6fe60fefe09c7fefe4b392f = true) := ⟨by decide +kernel⟩
private def chk_44_13 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, false), (59, false), (90, true), (156, false), (43, false), (199, true)] 0xfefe43fe27fe2ffe3efefe32fe8826fefe88fe6220fefeb9fe880bfefeb9fe8846fefeb0fe0bfebbfe4834fefefe0b4bfe8939fefeaffeb9fefeb0fe788842 = true) := ⟨by decide +kernel⟩
private def chk_44_14 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, false), (59, false), (90, true), (156, false), (43, false), (199, false), (61, true)] 0xfefe0afe17fe1efe76fe26fec4febcfefec4befefe0b56fefe5dfe40bbfefe36feaafeb946fefe17fe261f = true) := ⟨by decide +kernel⟩
private def chk_44_15 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, false), (59, false), (90, true), (156, false), (43, false), (199, false), (61, false), (11, true)] 0xfefe40fe43feb2fec4fe0efefe78feb956fefe2efe562dfefefe39feb0acfeabfe75fefeb0fe56c24b = true) := ⟨by decide +kernel⟩
private def chk_44_16 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, false), (59, false), (90, true), (156, false), (43, false), (199, false), (61, false), (11, false), (66, true)] 0xfefe88fe6afe2ffec6fefe88fe5620fefe40fe88fe6a26 = true) := ⟨by decide +kernel⟩
private def chk_44_17 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, false), (59, false), (90, true), (156, false), (43, false), (199, false), (61, false), (11, false), (66, false)] 0xfefe26fe20fe16fe46fea2fe6cfefe811ffefeb1b9fefebbb4fefeb2fe0efe36fe20fe26fea84bfefeb5fe4072fefeb0fea2fe1744fefeb9feb8fe0afeabfec0c4fefeb6fe17fe4ba9fefec5feb5feb2fec4bffefe65fe71feb0fe45fe44fe6434fefe26fe20fe4b7ffefe13fefeb14975fefeb4fe12fe81fefec2fe364bfefe12c4fefe49fe8163fefe627f2ffefe17fe2efe26fe20fefe0e3efefe32feb90afefeb2feb9febb2fc6 = true) := ⟨by decide +kernel⟩
private def chk_44_18 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, false), (59, false), (90, false), (34, true), (175, true)] 0xfefe04fe0bfe20fe32fe80fe7dfe73fefe9da8fefeb4a2fefe09fe13fe8995fefe2bfe6afe3726fefe32fe4afec747fefec7fe71bcfefe2bfe26fe1efe2d60fefe2bfe89fe47fe1341fefe3dfe49feb47cfefe16fe5cfe93feb4fe7472fefe47fe7cfe40fe8292fefec0fe56fefe2657fefe2062fefe7bb1a0fefe3dfebffefe2f47fefe4714fefe20106f = true) := ⟨by decide +kernel⟩
private def chk_44_19 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, false), (59, false), (90, false), (34, true), (175, false), (137, true)] 0xfefe7bfeb8febffe26fe7efe5dfe70fefe139efefe40fe412ffefec6fe15fe0b39 = true) := ⟨by decide +kernel⟩
private def chk_44_20 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, false), (59, false), (90, false), (34, true), (175, false), (137, false)] 0xfefeb2feb9fe40fefe8426fe1ffe70fefe853efefe91fe2bfe3dc4fefe13fe43fe78fe44fefe437088fefe8dfe46fe2afe6c2ffefe79fe26fe437ffefe8dfe88fefe84fe13adfe2dfefe0963bbfefe8dfe40fe2dfe0efe2ffefeb71ffefe47fe40febcacfefe13fe73444bfefe79fe7cfe26fe32fe47fe70fe63fe2bfe7dfefe91fe4badfefe8d99bffefeacfe2ffeb8fe26fe3efefe8445fe2b82 = true) := ⟨by decide +kernel⟩
private def chk_44_21 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, false), (59, false), (90, false), (34, false), (128, true)] 0xfefe9efe88fe39fe2afe24fefe9efeb5feab12febcfefeaf65fefe36feaf94fefe4045fefe26fec6fe9efefe0d6f42 = true) := ⟨by decide +kernel⟩
private def chk_44_22 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, false), (59, false), (90, false), (34, false), (128, false), (191, true)] 0xfefe3efe0afe34fe6bfea1fefe44fe49fe27fefe0a6217fefe88fe4bfe89fe872efefe15fe17fe88fe9efeb120fefe89fe43feb6fe14fe6b0bfefe12feb6fe47fec6fefe6f102ffefe40fe88fe9efefe612efea0fe94fefe2eb626fefe12fe46fe86fefe5ffeadfe2a17fefe12fe176f3d = true) := ⟨by decide +kernel⟩
private def chk_44_23 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, false), (59, false), (90, false), (34, false), (128, false), (191, false), (75, true), (181, true)] 0xfefeabfe91fe73fe3dfefe9dc6fefe36fe64befefe57fe2efe367b = true) := ⟨by decide +kernel⟩
private def chk_44_24 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, false), (59, false), (90, false), (34, false), (128, false), (191, false), (75, true), (181, false), (126, true)] 0xfefe78feb2fec4fec7fe0bfefeb2c6fefebabe = true) := ⟨by decide +kernel⟩
private def chk_44_25 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, false), (59, false), (90, false), (34, false), (128, false), (191, false), (75, true), (181, false), (126, false), (189, true)] 0xfefe36fe12fe62fe65 = true) := ⟨by decide +kernel⟩
private def chk_44_26 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, false), (59, false), (90, false), (34, false), (128, false), (191, false), (75, true), (181, false), (126, false), (189, false)] 0xfefe56fefe272ffe17fefe563dfefe708dfe6efefe346ffefeacfe8d2efefe24feacfe6ffe17affefe6ea6fefeb7fe12fe39fe5f79fefe0efeac6bfefefeaf12fe1762fefe5ffe12fe3973fefeabfe17fe349cfefe8dfe91febafec7febcfe6ffe38fefe03feaf3778fefeb2fe5ffe0dfe24fe36a0fefe31fe49fe0bfe48fefead3dfe6ffefe47781efefe62fe15fefe7826febefebc0afefe36feacfec5fefe271785 = true) := ⟨by decide +kernel⟩
private def chk_44_27 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, false), (59, false), (90, false), (34, false), (128, false), (191, false), (75, false), (111, true)] 0xfefeb6fe8cfe46fec4fec6fefe63b7fefe88fe3dc7fefec7fe10feb7fe3dfefebcac42fefe2ffe14fe46fe1734 = true) := ⟨by decide +kernel⟩
private def chk_44_28 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, false), (59, false), (90, false), (34, false), (128, false), (191, false), (75, false), (111, false), (132, true)] 0xfefe1ffe17fefe24bbfe2afefe9cfe1703fefeab45fefe12fe1039fefe262dfefe2614fefe73fe1ffe8894fefe26fe2e65fefeb2bafefe2afe78fe12febbfe32fefe6efea0affe6420 = true) := ⟨by decide +kernel⟩
private def chk_44_29 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, false), (59, false), (90, false), (34, false), (128, false), (191, false), (75, false), (111, false), (132, false), (158, true)] 0xfefec4fe43fe15fe3efeb1fe61fefe122ffefe652efefe88fe40feb1fefeaf5f17fefe78fe65fe3dfec1fe6efefe917dc7 = true) := ⟨by decide +kernel⟩
private def chk_44_30 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, false), (59, false), (90, false), (34, false), (128, false), (191, false), (75, false), (111, false), (132, false), (158, false), (115, true)] 0xfefe0afe17fec1fefe2694fefe91b5fefe940bfefeacfefe368846 = true) := ⟨by decide +kernel⟩
private def chk_44_31 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, false), (59, false), (90, false), (34, false), (128, false), (191, false), (75, false), (111, false), (132, false), (158, false), (115, false), (38, true)] 0xfefeacfe2dfe81fefe43fe141ffefe8cfeaffe2efe88fe14fe7003fefeb7a2fefe62fe2efe14fe47fe3d57 = true) := ⟨by decide +kernel⟩
private def chk_44_32 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, false), (59, false), (90, false), (34, false), (128, false), (191, false), (75, false), (111, false), (132, false), (158, false), (115, false), (38, false), (125, true)] 0xfefe2dfeacfebefe2afec0fefe43fe2a17 = true) := ⟨by decide +kernel⟩
private def chk_44_33 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, false), (59, false), (90, false), (34, false), (128, false), (191, false), (75, false), (111, false), (132, false), (158, false), (115, false), (38, false), (125, false), (127, true)] 0xfefe17fec6fe0bfe20 = true) := ⟨by decide +kernel⟩
private def chk_44_34 : PLift (checkSubtree (1,2,0,0,3) [(155, false), (105, false), (59, false), (90, false), (34, false), (128, false), (191, false), (75, false), (111, false), (132, false), (158, false), (115, false), (38, false), (125, false), (127, false)] 0xfefe81fefe63c0feaefea8fe61fefe8975fea2feabfefe949ffefeaf98fefe70feaf99fefefe271762fefe12fefec6172afefeaefe88fe44fe5b1ffefeb2fe20fe0bfe94feaefefe94872efefe41fe17fefea47efec0fea947fefeb7fe17fe20fefe360bfefe70c6acfefe48fefe2717fe75fefe71c6fefe71fe17fe96afb1fefec4fe70fe17fe10fefe17fe6efea0afb6fefefe86fec6fec017fefe88adfefe86feaf123d = true) := ⟨by decide +kernel⟩
private theorem orb_44_ok : NoSol (orbitRem (toFun5 (1,2,0,0,3))) (orbitRem (toFun5 (1,2,0,0,3))) 17 :=
  noSol_of_orbit_validAt (r := (1,2,0,0,3)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_44_0.down) (validAt_branch (validAt_of_checkSubtree chk_44_1.down) (validAt_branch (validAt_of_checkSubtree chk_44_2.down) (validAt_of_checkSubtree chk_44_3.down)))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_44_4.down) (validAt_branch (validAt_of_checkSubtree chk_44_5.down) (validAt_branch (validAt_of_checkSubtree chk_44_6.down) (validAt_branch (validAt_of_checkSubtree chk_44_7.down) (validAt_branch (validAt_of_checkSubtree chk_44_8.down) (validAt_of_checkSubtree chk_44_9.down)))))) (validAt_branch (validAt_of_checkSubtree chk_44_10.down) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_44_11.down) (validAt_branch (validAt_of_checkSubtree chk_44_12.down) (validAt_branch (validAt_of_checkSubtree chk_44_13.down) (validAt_branch (validAt_of_checkSubtree chk_44_14.down) (validAt_branch (validAt_of_checkSubtree chk_44_15.down) (validAt_branch (validAt_of_checkSubtree chk_44_16.down) (validAt_of_checkSubtree chk_44_17.down))))))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_44_18.down) (validAt_branch (validAt_of_checkSubtree chk_44_19.down) (validAt_of_checkSubtree chk_44_20.down))) (validAt_branch (validAt_of_checkSubtree chk_44_21.down) (validAt_branch (validAt_of_checkSubtree chk_44_22.down) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_44_23.down) (validAt_branch (validAt_of_checkSubtree chk_44_24.down) (validAt_branch (validAt_of_checkSubtree chk_44_25.down) (validAt_of_checkSubtree chk_44_26.down)))) (validAt_branch (validAt_of_checkSubtree chk_44_27.down) (validAt_branch (validAt_of_checkSubtree chk_44_28.down) (validAt_branch (validAt_of_checkSubtree chk_44_29.down) (validAt_branch (validAt_of_checkSubtree chk_44_30.down) (validAt_branch (validAt_of_checkSubtree chk_44_31.down) (validAt_branch (validAt_of_checkSubtree chk_44_32.down) (validAt_branch (validAt_of_checkSubtree chk_44_33.down) (validAt_of_checkSubtree chk_44_34.down))))))))))))))))
private def chk_45_0 : PLift (checkSubtree (1,2,3,0,0) [(59, true), (66, true)] 0xfefe0afe9efefeb7bcfefe12fe0888fefe66fe0840fefeacfe2022 = true) := ⟨by decide +kernel⟩
private def chk_45_1 : PLift (checkSubtree (1,2,3,0,0) [(59, true), (66, false), (32, true)] 0xfefe15fe63feabfefe8409fe10fefeb6fe9f66fefe09fe15fec6fe8222 = true) := ⟨by decide +kernel⟩
private def chk_45_2 : PLift (checkSubtree (1,2,3,0,0) [(59, true), (66, false), (32, false)] 0xfefe98fe08fe15fe77feb3fefe43c6fe5dfefe4010fefefe7943fe8222fefefe8843fe09fe41fefe8f1e0bfefe12fe08fec6fe22fea4fea1feb3fea026fefeb7fe43fe65fe41fefe651dfe8366fefe40feb8fec7fec6fefe0836fea6fe92fefe0b8439fefe62fe3ffefe3f26fefe1efead0bfefe08fe261f14fefebdfec4feaffeb5fe14fefe26fe0bfefe6ebd65b6 = true) := ⟨by decide +kernel⟩
private def chk_45_3 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, true), (75, true)] 0xfefe0efe03fe13fe39feb9fe61fe32fefe0afe3962fefe08c6fefe1ffec2fea21dfefe1ffec2feb5b0fefefe10c2feacfe26befefec2fe10feb3febb20fefe26fe20fe36fe99fe27fefe0e91fefeb7fe1d8146fefec2feabfe82fe08fe28fe8efe27fe7cfefeac56fefe366b0b = true) := ⟨by decide +kernel⟩
private def chk_45_4 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, true), (75, false), (14, true)] 0xfefeb9fe86feabfeb2fe99fe25fe70fefe3d91feacfefe9910fefe3dfe46b6fefea2fe56fe46fe81b7fefe82fe89fe46fe88fe6e1efefe37fe89fe38fe42fe41fefe8d0afebbfefe9ffe721ffefe42861d = true) := ⟨by decide +kernel⟩
private def chk_45_5 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, true), (75, false), (14, false), (136, true)] 0xfefe43fe20fe26fefe491ffe56fefe46b6fefe92b9fea8fe9dfefebffe4691fe96fefe08fe2036fefe26fe62fe5f14fefe4360fefe81fe49fefe84202a = true) := ⟨by decide +kernel⟩
private def chk_45_6 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, true), (75, false), (14, false), (136, false), (137, true)] 0xfefe12fe0dfe08fefe1efe4122fefe03feb7fe2afefeb7fe26fe2a0840fefe2cfe20fe26feb61dfefe15fe62fe1d39fefe34fe13fe39fec0fe910b = true) := ⟨by decide +kernel⟩
private def chk_45_7 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, true), (75, false), (14, false), (136, false), (137, false), (34, true)] 0xfefe3efe49fe82fe10fefe03b1fefe12fe9bc4fefe45fe492afefe03febbfe825f = true) := ⟨by decide +kernel⟩
private def chk_45_8 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, true), (75, false), (14, false), (136, false), (137, false), (34, false)] 0xfefeabfe20feb6feb9fefe83adfefeb66ffe60fefe8145fefe81febcb0fefe1dfeabbefefe0dfebdfe71b1fefe26fe20fe99fe7ffe80fefe6cb5fe8ffefe1e0b49fefeabfeb1fec4febcfe46fefeaa44fe83b7fefe08fefebe26fefe0ffe801d57fefe43feb7fe83fe7dfefe1dfeab261ffefe4afe83fec6feb7fe82fea3fe7dfefe78a0fe1ffe9dfefe57fe3efe03fe9426fefe83fea39ffefefe4083a1c2 = true) := ⟨by decide +kernel⟩
private def chk_45_9 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, true), (119, true)] 0xfefe7dfe96fe62fe57fefe7d98fea2fe6ffe71fea3fefeb770fefe2b56fefe26fe1065fefe65fe0bb6fefe7dfe34fe20fec42afefe7dfe08fe8d1ffefec1fe08fe8273fefefeae2bfe09fe78feb6a8fefe63fe12fe62feacfea1feabfe64fe70fefe2084fefeb7a97f = true) := ⟨by decide +kernel⟩
private def chk_45_10 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, true), (119, false), (46, true)] 0xfefe26fe41fe32fe0bfe84fefec67dfea1fefeaffea4c7fefeb9acfefefe9cc7fe0ab3fefe9dfe4bfe89fe57b5fefe32fe22fe40fe1dfe8dfefe4b7314fefe2afe7ffec720fefeb7fec6fe27feb0a8fefebbfeb2fe42fe34fefe2ab5fe37fefeb3c7aafefefe65c7fe34fe20fefeabc6fefe9870fefe0bb9fefe57fe8dfec7fefe98c61d0e = true) := ⟨by decide +kernel⟩
private def chk_45_11 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, true), (119, false), (46, false)] 0xfefe40fec7fe20fefe3dfe26fe43fe41fefe632022fefe12fe20fe261dfefe63fe34fec2fefe220bfeb14bfefe43fec1fe2afe9b88fefe98fefebd4bfe8836fefe82fe40feb3fe9bfefefe34fe1282c1fefe34fe826f89fefe63fe36fe13fe72fea4fe73fe84feb5fe28fefe63b1fefec6fe3788fefe912b08 = true) := ⟨by decide +kernel⟩
private def chk_45_12 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, true), (57, true)] 0xfefe15fe4bfe2efeadfefeb777fefe1efec4fec70bfefe1ffe6cc6fefe82fe63fe9bfe73fe3efeb6fefe822b89 = true) := ⟨by decide +kernel⟩
private def chk_45_13 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, true), (57, false), (143, true)] 0xfefe0bfec7fefebaadfe26fe80fefe3dc0fe2dfefe09fe81feb3fe13fe7efe2b20fefe09fe1efe2e89fefec4fe3dfe47feb3fefeb7c077 = true) := ⟨by decide +kernel⟩
private def chk_45_14 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, true), (57, false), (143, false), (45, true)] 0xfefeb3fe9efec6fe98fe41fec1fe9cfea9fefe43fe56fe3494fefec6fe71b1fefe09feb8fe86fefe037763 = true) := ⟨by decide +kernel⟩
private def chk_45_15 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, true), (57, false), (143, false), (45, false), (130, true)] 0xfefeb8fe20fe77fe9efebffefe3799fe9dfefebafe20adfefeac80fefe37fe4574fefe3dfe20fe37fefe64452a = true) := ⟨by decide +kernel⟩
private def chk_45_16 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, true), (57, false), (143, false), (45, false), (130, false), (118, true)] 0xfefe10fe46fefe20b8 = true) := ⟨by decide +kernel⟩
private def chk_45_17 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, true), (57, false), (143, false), (45, false), (130, false), (118, false), (198, true)] 0xfefeb2fe09fe60feb1fe77fea8fe86feb9fefeb5fe9b26fefe10fe9bfe1399fefe9bfe84febbfefe8415fefeab9920 = true) := ⟨by decide +kernel⟩
private def chk_45_18 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, true), (57, false), (143, false), (45, false), (130, false), (118, false), (198, false)] 0xfefe03fe60fe26fec7fe0efe72fe70fe80fefeb02bfefe803dfefe9bc4fefe03fe56fe6ffe8134fefe1efeb1fefe81567bfefefe2603fe34fe609dfefe09fe28fe29fec7fe94fe1ffeb5fe0ffe8163fefe03fe84fe3cfe7ffe44fefe5663fefeb8feab09fefe633d20fefeb3fe03fe63fefe03fe78fe46c7fefe13fe46fe56c49e = true) := ⟨by decide +kernel⟩
private def chk_45_19 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, false), (8, true), (43, true)] 0xfefe1ffe57fe03fe6bfeb5fe98fefe600bfefe2a64fefe4bfe77fe3e39fefe77fe49feb520fefefe7791feabfefe9a4226fefe40fe1ffe1045fefec8fe91a1 = true) := ⟨by decide +kernel⟩
private def chk_45_20 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, false), (8, true), (43, false), (191, true)] 0xfefea9fec4fec7fe87fe3efefe72fe89feb2c6fefe400bfefe88fe3d20fefe394bfefe40fe88fe63fe3dfe6126 = true) := ⟨by decide +kernel⟩
private def chk_45_21 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, false), (8, true), (43, false), (191, false), (75, true)] 0xfefeabfe46fe12fe39fefe6399fefe78b3fec6fefe396bfefe63fe78fefe36c6fefe36c7fe7ba4fefeabfefe49fe78b8fea4fe602efefefea7abfe13fefe1facfe72fefe78fe87c277 = true) := ⟨by decide +kernel⟩
private def chk_45_22 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, false), (8, true), (43, false), (191, false), (75, false), (45, true)] 0xfefe40fe0bfe26feabfea4fea9fefe78fe2687fefe437dfefe3673 = true) := ⟨by decide +kernel⟩
private def chk_45_23 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, false), (8, true), (43, false), (191, false), (75, false), (45, false), (92, true)] 0xfefe40fec1feb2feaf = true) := ⟨by decide +kernel⟩
private def chk_45_24 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, false), (8, true), (43, false), (191, false), (75, false), (45, false), (92, false)] 0xfefeb9feb6fe9efeb3fec6fe61fefec6b5fefe916bfefec2fec477fefe4581fefe40feb7b1fefeb8fe42fe132efefec2fe6287fefe6bfe89fe85feb3fe87fe3dfefe3dfe8746c0fefefe2afebd40febbfe6fabfefefe4cabfefe14fea6fec688fefea689fefe849dc1fefe11fe26fe47fe3efe3dfec0fefe40c6fe2afefebb831ffefe99fe0afe20feb3fe3dfe57fefe128f1efefefe3d36feb4fe12fefec1fe401129 = true) := ⟨by decide +kernel⟩
private def chk_45_25 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, false), (8, false), (29, true), (57, true)] 0xfefe79fe6cfec2fe6bfe41fe7afefeadfe0e1ffefe12fe78fe8242fefe9ebcfefe41fe2efefeb612fead89 = true) := ⟨by decide +kernel⟩
private def chk_45_26 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, false), (8, false), (29, true), (57, false), (45, true)] 0xfefe12feb3fe26fe9efefec4fec72efefe2efe9bc6fefe43fe2677fefe87fe57bb = true) := ⟨by decide +kernel⟩
private def chk_45_27 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, false), (8, false), (29, true), (57, false), (45, false), (97, true)] 0xfefe12fe82fe11fe4bfe89fefec7b3fefe0e2e = true) := ⟨by decide +kernel⟩
private def chk_45_28 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, false), (8, false), (29, true), (57, false), (45, false), (97, false), (56, true)] 0xfefe0efe76fe0afe27fe65fe56fe9dfe5cfefe73fe9b44fe9c = true) := ⟨by decide +kernel⟩
private def chk_45_29 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, false), (8, false), (29, true), (57, false), (45, false), (97, false), (56, false)] 0xfefeb5feb8fefea0b2fe82fe8ffe70fefeb1b3fefe73fec094fe71fefe2084fefefe46c4fefe20c79efefeb1feb2fe7bfe26c6fefe12fe3dfefe2e98fe4574fefe1ffe26fe4280fefe5ffe1296fefe4bfe49fe2c7efefe34fe42fec1fefe7414fe3d6ffefe12feb2fec7fefe821ffe8629fefe12fe44fe29fefe62feb457bbfefe12fe20feb5fe81fec7fe87fe41fe86fefefe2e8dfe86fe450a2a = true) := ⟨by decide +kernel⟩
private def chk_45_30 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, false), (8, false), (29, false), (97, true)] 0xfefe34feb8feb0fec6fefe0e2efefeb2b7fefeb8fe0920fefe23fec4fec6fe8940fefeb0feb3fe8ffe2efefe4bfe27a4c7 = true) := ⟨by decide +kernel⟩
private def chk_45_31 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, false), (8, false), (29, false), (97, false), (71, true)] 0xfefe0bfec7feb2fea9fefe80fe0bfec7fe94fefea4c6fe252efefe12fe80fe2d77fefe7bfec7b3fefe88fe6f42fefec1fe2d73fefe32fefe6ffe8077b6fefefe6f03fefe6ffe8f0b34fefe1ffe26fefe2d0b7dfefe88fe77fe2efefe62fe2ec7fefe09b720fefe6ffefec7feb52efefe6f77fefec1fe4bfec7fe6f2010 = true) := ⟨by decide +kernel⟩
private def chk_45_32 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, false), (8, false), (29, false), (97, false), (71, false), (61, true)] 0xfefe40fefe10c6fec7fe70feabfe85fefe132afefe36fefe1e20adfefe6ffeb5fe20feb0feb1fefe23fea2c7fefe36fe6486fefe3660fefe40bbfe3212 = true) := ⟨by decide +kernel⟩
private def chk_45_33 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, false), (8, false), (29, false), (97, false), (71, false), (61, false), (189, true)] 0xfefeabfe87fe65fefeab20fefe87fe7b4b = true) := ⟨by decide +kernel⟩
private def chk_45_34 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, false), (8, false), (29, false), (97, false), (71, false), (61, false), (189, false), (32, true)] 0xfefe62fe2afe10fe9efe9cfebcfefe9e5cfe9ffefe40fec1febf89fefe73fe0dfe10fec64bfefec7fe4bfe42fe78b3fefe37fec6fec7fec0fec4fefec72afefe42fec73688fefe32fefe6281fefe5c122c = true) := ⟨by decide +kernel⟩
private def chk_45_35 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, false), (8, false), (29, false), (97, false), (71, false), (61, false), (189, false), (32, false), (125, true)] 0xfefe4bfe88fe2afefe36a4fefe9bfe362dfefe0b39 = true) := ⟨by decide +kernel⟩
private def chk_45_36 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, false), (8, false), (29, false), (97, false), (71, false), (61, false), (189, false), (32, false), (125, false), (75, true)] 0xfefec5fe87feb4fec4fe63fe91feb5fefe12feafc7fefeb878fefe39feb2c6fefe7bfe12fe6bfe43fe1efe780b = true) := ⟨by decide +kernel⟩
private def chk_45_37 : PLift (checkSubtree (1,2,3,0,0) [(59, false), (102, false), (72, false), (34, false), (8, false), (29, false), (97, false), (71, false), (61, false), (189, false), (32, false), (125, false), (75, false)] 0xfefe2afe62fe15fefe6b0bfe26fe92fefe3646fe80fefe033afefe2785fefebf6ffefeaca8fefe37feb32dfefe03fe4938fefe42bcfefe6cfe26fe0bfe91b5fefefe5bc2fe62feacb9fefebffec2fe34a1fefe2efec6fec7fe7ffe85fefe2efe12fe2d87c0fefe40fe45fe49fe73fe10fe80fefe8846fefe88fe2e87fefe0efe3941fefeb89cc1fefe83fe03fe26fe3cfe70fe42fefe0d6ffefe3173fefe2e38fefe73fe893944 = true) := ⟨by decide +kernel⟩
private theorem orb_45_ok : NoSol (orbitRem (toFun5 (1,2,3,0,0))) (orbitRem (toFun5 (1,2,3,0,0))) 17 :=
  noSol_of_orbit_validAt (r := (1,2,3,0,0)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_45_0.down) (validAt_branch (validAt_of_checkSubtree chk_45_1.down) (validAt_of_checkSubtree chk_45_2.down))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_45_3.down) (validAt_branch (validAt_of_checkSubtree chk_45_4.down) (validAt_branch (validAt_of_checkSubtree chk_45_5.down) (validAt_branch (validAt_of_checkSubtree chk_45_6.down) (validAt_branch (validAt_of_checkSubtree chk_45_7.down) (validAt_of_checkSubtree chk_45_8.down)))))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_45_9.down) (validAt_branch (validAt_of_checkSubtree chk_45_10.down) (validAt_of_checkSubtree chk_45_11.down))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_45_12.down) (validAt_branch (validAt_of_checkSubtree chk_45_13.down) (validAt_branch (validAt_of_checkSubtree chk_45_14.down) (validAt_branch (validAt_of_checkSubtree chk_45_15.down) (validAt_branch (validAt_of_checkSubtree chk_45_16.down) (validAt_branch (validAt_of_checkSubtree chk_45_17.down) (validAt_of_checkSubtree chk_45_18.down))))))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_45_19.down) (validAt_branch (validAt_of_checkSubtree chk_45_20.down) (validAt_branch (validAt_of_checkSubtree chk_45_21.down) (validAt_branch (validAt_of_checkSubtree chk_45_22.down) (validAt_branch (validAt_of_checkSubtree chk_45_23.down) (validAt_of_checkSubtree chk_45_24.down)))))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_45_25.down) (validAt_branch (validAt_of_checkSubtree chk_45_26.down) (validAt_branch (validAt_of_checkSubtree chk_45_27.down) (validAt_branch (validAt_of_checkSubtree chk_45_28.down) (validAt_of_checkSubtree chk_45_29.down))))) (validAt_branch (validAt_of_checkSubtree chk_45_30.down) (validAt_branch (validAt_of_checkSubtree chk_45_31.down) (validAt_branch (validAt_of_checkSubtree chk_45_32.down) (validAt_branch (validAt_of_checkSubtree chk_45_33.down) (validAt_branch (validAt_of_checkSubtree chk_45_34.down) (validAt_branch (validAt_of_checkSubtree chk_45_35.down) (validAt_branch (validAt_of_checkSubtree chk_45_36.down) (validAt_of_checkSubtree chk_45_37.down))))))))))))))
private def chk_46_0 : PLift (checkSubtree (1,2,3,4,0) [(34, true), (71, true)] 0xfefeb2feacfe32fe62fe13feb7fefe628ffefe77fefe62b226fefe8ffeb15efefe39fe77fec7fe63fefe3e26fe2c9efefefea589fe77fe26fefe9b5e41fefe03fe62fe84fe63fea4feb5fefeb1feac826d = true) := ⟨by decide +kernel⟩
private def chk_46_1 : PLift (checkSubtree (1,2,3,4,0) [(34, true), (71, false), (198, true)] 0xfefea4fe5efe26fe99fefe3da3fe7dfefe03b7fefe1e44fefeb278fefe7bfe44fe5efeb7fea389fefe09fe03fe9bacfefe15fe84fe44fe3dfe78feb96dfefeadfeacfe5dfe5ffefe46fe5d8982 = true) := ⟨by decide +kernel⟩
private def chk_46_2 : PLift (checkSubtree (1,2,3,4,0) [(34, true), (71, false), (198, false), (59, true)] 0xfefefeac1efe3ffe40fe41fe12fefe82feac5efefeb2fe8226fefe8213fefe82fe6389fefe82fe2a6d = true) := ⟨by decide +kernel⟩
private def chk_46_3 : PLift (checkSubtree (1,2,3,4,0) [(34, true), (71, false), (198, false), (59, false), (43, true)] 0xfefe77fe82fe78fefe77fe95c4fefeb9fe89fefe9eb0fe9dc7fefefec477fe81fe7dfe7391fefeb9fe5eb1fefe39fe6dfe8f62 = true) := ⟨by decide +kernel⟩
private def chk_46_4 : PLift (checkSubtree (1,2,3,4,0) [(34, true), (71, false), (198, false), (59, false), (43, false), (134, true)] 0xfefe03feb3fe44febbfefec4fec7c2fefe63fe0362 = true) := ⟨by decide +kernel⟩
private def chk_46_5 : PLift (checkSubtree (1,2,3,4,0) [(34, true), (71, false), (198, false), (59, false), (43, false), (134, false), (55, true)] 0xfefefe2eb8feb0fe56fe6dfe66fefe7f77fe25fefe63fe563dfefe9efe7839 = true) := ⟨by decide +kernel⟩
private def chk_46_6 : PLift (checkSubtree (1,2,3,4,0) [(34, true), (71, false), (198, false), (59, false), (43, false), (134, false), (55, false), (109, true)] 0xfefe8ffe94feb7fe81fe39fe93feb0fe2cfefeb30efefe1eb5fefe72feb713fefe16fe1eb9fefefe8015fec7feb93dfefeb1fe15fe3441 = true) := ⟨by decide +kernel⟩
private def chk_46_7 : PLift (checkSubtree (1,2,3,4,0) [(34, true), (71, false), (198, false), (59, false), (43, false), (134, false), (55, false), (109, false), (183, true)] 0xfefe66feb3fe39fe13fe48fe28fe14fefe5678fefeb0bcfefeb170fefe26fe13fe80fefe6289fe7fc4 = true) := ⟨by decide +kernel⟩
private def chk_46_8 : PLift (checkSubtree (1,2,3,4,0) [(34, true), (71, false), (198, false), (59, false), (43, false), (134, false), (55, false), (109, false), (183, false)] 0xfefeb5fe03fe89fe5efefe03fe56fec0fe13fe98c7fefefe9403fefe419bc4fefe34fefe62c76afefec4fec7fe0efeb026fefe72feb8fe3d45fefe09feb8fe9efeb979fefefe09afb4fefe14feb2fe3dfe39a3fefe10fe89fefe983d76fefe09fe03fe9efe5f96fefe78fe62fe89fe94a0fefec4fec7fe89fe80fefe897693fefeb2fec4fefe62c77cfefec7fe10fe41fefe7b1efefe56fe3d5efefe42feb22665 = true) := ⟨by decide +kernel⟩
private def chk_46_9 : PLift (checkSubtree (1,2,3,4,0) [(34, false), (18, true), (119, true)] 0xfefeb6fe08fe23fe3bfec6fefe14febec4fefe09a9fefe73feab41fefe88fec442fefe89fe88c1fefeb2fefe26c4b7fefe40fe82fec1fe41feb7fefe89c6fefe88fe89c4fefeb6fec49e1d = true) := ⟨by decide +kernel⟩
private def chk_46_10 : PLift (checkSubtree (1,2,3,4,0) [(34, false), (18, true), (119, false)] 0xfefec4fec6fe23fe87fe6efe75fe62fe70fe56fefec6fe8f36fefeb8fe7591fefe39fe269efefe8ffefebf086ffefe5efe26feb1feab98fefe89fe88fe36c1fefeb1febbfec4fec1fefe46c094fefe26fe5efeadfefe4cfe88fe89c4fefeb2fe89c6fefe40fe62fe429efefe80fe88fefe7389c11d = true) := ⟨by decide +kernel⟩
private def chk_46_11 : PLift (checkSubtree (1,2,3,4,0) [(34, false), (18, false)] 0xfefefe2afe2dfe48fe10fe146f = true) := ⟨by decide +kernel⟩
private theorem orb_46_ok : NoSol (orbitRem (toFun5 (1,2,3,4,0))) (orbitRem (toFun5 (1,2,3,4,0))) 17 :=
  noSol_of_orbit_validAt (r := (1,2,3,4,0)) (by decide) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_46_0.down) (validAt_branch (validAt_of_checkSubtree chk_46_1.down) (validAt_branch (validAt_of_checkSubtree chk_46_2.down) (validAt_branch (validAt_of_checkSubtree chk_46_3.down) (validAt_branch (validAt_of_checkSubtree chk_46_4.down) (validAt_branch (validAt_of_checkSubtree chk_46_5.down) (validAt_branch (validAt_of_checkSubtree chk_46_6.down) (validAt_branch (validAt_of_checkSubtree chk_46_7.down) (validAt_of_checkSubtree chk_46_8.down))))))))) (validAt_branch (validAt_branch (validAt_of_checkSubtree chk_46_9.down) (validAt_of_checkSubtree chk_46_10.down)) (validAt_of_checkSubtree chk_46_11.down)))

private theorem all_orbits47_ok : ∀ r ∈ orbitReps47, NoSol (orbitRem (toFun5 r)) (orbitRem (toFun5 r)) 17 := by
  intro r hr
  simp only [orbitReps47, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact orb_0_ok
  · exact orb_1_ok
  · exact orb_2_ok
  · exact orb_3_ok
  · exact orb_4_ok
  · exact orb_5_ok
  · exact orb_6_ok
  · exact orb_7_ok
  · exact orb_8_ok
  · exact orb_9_ok
  · exact orb_10_ok
  · exact orb_11_ok
  · exact orb_12_ok
  · exact orb_13_ok
  · exact orb_14_ok
  · exact orb_15_ok
  · exact orb_16_ok
  · exact orb_17_ok
  · exact orb_18_ok
  · exact orb_19_ok
  · exact orb_20_ok
  · exact orb_21_ok
  · exact orb_22_ok
  · exact orb_23_ok
  · exact orb_24_ok
  · exact orb_25_ok
  · exact orb_26_ok
  · exact orb_27_ok
  · exact orb_28_ok
  · exact orb_29_ok
  · exact orb_30_ok
  · exact orb_31_ok
  · exact orb_32_ok
  · exact orb_33_ok
  · exact orb_34_ok
  · exact orb_35_ok
  · exact orb_36_ok
  · exact orb_37_ok
  · exact orb_38_ok
  · exact orb_39_ok
  · exact orb_40_ok
  · exact orb_41_ok
  · exact orb_42_ok
  · exact orb_43_ok
  · exact orb_44_ok
  · exact orb_45_ok
  · exact orb_46_ok

end Soundness56

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2010_11112.main) :=
  Soundness56.disproof_of_orbits47 Soundness56.all_orbits47_ok
