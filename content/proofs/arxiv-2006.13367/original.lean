import OMAStatements.S_arxiv_2006_13367

namespace SubwordPos
open Finset Matrix Polynomial
abbrev P := Polynomial ℤ

def Pos (p : P) : Prop := ∃ q : Polynomial ℕ, q.map (Nat.castRingHom ℤ) = p

lemma pos_nat (n : ℕ) : Pos (n : P) := ⟨n, by simp⟩
lemma pos_X : Pos (X : P) := ⟨X, by simp⟩
lemma pos_zero : Pos 0 := ⟨0, by simp⟩
lemma pos_mul {p q : P} (hp : Pos p) (hq : Pos q) : Pos (p * q) := by
  obtain ⟨p', rfl⟩ := hp
  obtain ⟨q', rfl⟩ := hq
  exact ⟨p' * q', by simp⟩
lemma pos_sum {ι : Type*} (s : Finset ι) (f : ι → P) (h : ∀ i ∈ s, Pos (f i)) :
    Pos (∑ i ∈ s, f i) := by
  classical
  have h' : ∀ i, ∃ q : Polynomial ℕ, i ∈ s → q.map (Nat.castRingHom ℤ) = f i := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨q, hq⟩ := h i hi
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose q hq using h'
  exact ⟨∑ i ∈ s, q i, by rw [Polynomial.map_sum]; exact sum_congr rfl hq⟩

noncomputable def pascal (i j : ℕ) : P := (j.choose i : P) * X ^ (j - i)
noncomputable def step (i j : ℕ) : P := ∑ a ∈ Icc i j, pascal a j

lemma pascal_succ_succ (i j : ℕ) : pascal (i+1) (j+1) = pascal i j + X * pascal (i+1) j := by
  simp only [pascal, Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right, add_mul]
  by_cases h : i < j
  · rw [show j-i = (j-(i+1))+1 by omega, pow_succ]; ring
  · simp [Nat.choose_eq_zero_of_lt (show j < i+1 by omega)]

lemma pascal_zero_succ (j : ℕ) : pascal 0 (j+1) = X * pascal 0 j := by
  simp [pascal, pow_succ, mul_comm]

lemma step_diag (i : ℕ) : step i i = 1 := by simp [step, pascal]
lemma step_zero {i j : ℕ} (h : j < i) : step i j = 0 := by simp [step, Icc_eq_empty (not_le.mpr h)]

lemma sum_shift {R : Type*} [AddCommMonoid R] (f : ℕ → R) (i j : ℕ) :
    ∑ a ∈ Icc (i+1) (j+1), f a = ∑ a ∈ Icc i j, f (a+1) := by
  symm
  apply Finset.sum_bij (fun a _ => a+1)
  · intro a ha; simp only [mem_Icc] at *; omega
  · intro a ha b hb hab; omega
  · intro b hb; simp only [mem_Icc] at hb
    exact ⟨b-1, by simp only [mem_Icc]; omega, by omega⟩
  · intros; rfl

lemma step_split (i j : ℕ) (h : i ≤ j) : step i j = pascal i j + step (i+1) j := by
  have he : Icc i j = insert i (Icc (i+1) j) := by ext a; simp; omega
  unfold step
  rw [he, sum_insert (by simp)]

lemma step_succ_succ (i j : ℕ) : step (i+1) (j+1) = step i j + X * step (i+1) j := by
  unfold step
  rw [sum_shift]
  simp_rw [pascal_succ_succ]
  rw [sum_add_distrib, ← mul_sum]
  have he : (∑ a ∈ Icc i j, pascal (a+1) j) = ∑ a ∈ Icc (i+1) j, pascal a j := by
    rw [← sum_shift (fun a => pascal a j) i j]
    symm
    apply sum_subset
    · intro a; simp only [mem_Icc]; omega
    · intro a ha hn
      simp only [mem_Icc] at *
      simp [pascal, Nat.choose_eq_zero_of_lt (by omega : j < a)]
  rw [he]

lemma step_nil (j : ℕ) : step 0 j = (1 + X)^j := by
  induction j with
  | zero => simp [step_diag]
  | succ j ih =>
    rw [step_split 0 (j+1) (Nat.zero_le _), pascal_zero_succ, step_succ_succ, ← add_assoc,
      add_comm (X * pascal 0 j), add_assoc, ← mul_add, ← step_split 0 j (Nat.zero_le _), ih, pow_succ]
    ring

lemma det_row_add {k : ℕ} (A B : Fin k → Fin k → P) :
    (Matrix.of fun i j => A i j + B i j).det =
      ∑ s ∈ (univ : Finset (Fin k)).powerset, (Matrix.of (s.piecewise A B)).det := by
  classical
  exact (Matrix.detRowAlternating (n := Fin k) (R := P)).toMultilinearMap.map_add_univ A B

lemma det_row_scale {k : ℕ} (w : Fin k → P) (A : Fin k → Fin k → P) :
    (Matrix.of fun i j => w i * A i j).det = (∏ i, w i) * (Matrix.of A).det := by
  classical
  exact (Matrix.detRowAlternating (n := Fin k) (R := P)).toMultilinearMap.map_smul_univ w A

lemma det_pos_aux (N : ℕ) {k : ℕ} (b t : Fin k → ℕ) (hb : StrictMono b) (ht : StrictMono t)
    (htN : k + (∑ j, t j) ≤ N) : Pos (Matrix.det (Matrix.of fun i j => pascal (b i) (t j))) := by
  classical
  induction N generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    simpa using pos_nat 1
  | succ N ih =>
    cases k with
    | zero => simpa using pos_nat 1
    | succ k =>
      by_cases h0 : t 0 = 0
      · have hcol (i : Fin k) : pascal (b i.succ) (t 0) = 0 := by
          have hh := hb (show (0 : Fin (k+1)) < i.succ by simp)
          simp [pascal, h0, Nat.choose_eq_zero_of_lt (show 0 < b i.succ by omega)]
        rw [Matrix.det_succ_column _ 0, Fin.sum_univ_succ]
        simp only [Fin.val_zero, add_zero, pow_zero, one_mul, Matrix.of_apply, hcol, mul_zero, zero_mul,
          Finset.sum_const_zero]
        have hp : Pos (pascal (b 0) (t 0)) :=
          ⟨((t 0).choose (b 0) : Polynomial ℕ) * X ^ (t 0 - b 0), by simp [pascal]⟩
        exact pos_mul hp (ih (b ∘ Fin.succ) (t ∘ Fin.succ)
          (hb.comp Fin.strictMono_succ) (ht.comp Fin.strictMono_succ) (by
            rw [Fin.sum_univ_succ, h0, zero_add] at htN
            simp only [Function.comp_apply]
            omega))
      · let u := fun j => t j - 1
        have hu : ∀ j, u j + 1 = t j := by
          intro j
          have hh := ht.monotone (show (0 : Fin (k+1)) ≤ j by exact Fin.zero_le _)
          dsimp [u]; omega
        have hsu : StrictMono u := by
          intro a d had
          have hh := ht had
          have := hu a
          have := hu d
          omega
        have heSum : (∑ j, t j) = (∑ j, u j) + (k+1) := by
          simp_rw [← hu, sum_add_distrib]
          simp
        have huN : k+1 + (∑ j, u j) ≤ N := by omega
        let A : Fin (k+1) → Fin (k+1) → P := fun i j => if b i = 0 then 0 else pascal (b i-1) (u j)
        let B : Fin (k+1) → Fin (k+1) → P := fun i j => X * pascal (b i) (u j)
        have he : (fun i j => pascal (b i) (t j)) = (fun i j => A i j + B i j) := by
          funext i j
          dsimp [A, B]
          conv_lhs => rw [← hu j]
          cases hb' : b i with
          | zero => simp [pascal_zero_succ]
          | succ d => simp [pascal_succ_succ]
        rw [he, det_row_add A B]
        apply pos_sum
        intro s hs
        let c : Fin (k+1) → ℕ := fun i => if i ∈ s then b i - 1 else b i
        let w : Fin (k+1) → P := fun i => if i ∈ s then 1 else X
        by_cases hz : ∃ i ∈ s, b i = 0
        · obtain ⟨i, hi, hb0⟩ := hz
          have hw (j : Fin (k+1)) : (Matrix.of (s.piecewise A B)) i j = 0 := by
            simp [Finset.piecewise, hi, A, hb0]
          rw [Matrix.det_eq_zero_of_row_eq_zero i hw]
          exact pos_zero
        have hsimp : s.piecewise A B = (fun i j => w i * pascal (c i) (u j)) := by
          funext i j
          by_cases hi : i ∈ s
          · have hb0 : b i ≠ 0 := fun e => hz ⟨i, hi, e⟩
            simp [Finset.piecewise, A, hi, hb0, c, w]
          · simp [Finset.piecewise, B, hi, c, w]
        rw [hsimp, det_row_scale]
        apply pos_mul
        · have hh (s' : Finset (Fin (k+1))) : Pos (∏ i ∈ s', w i) := by
            induction s' using Finset.induction_on with
            | empty => simpa using pos_nat 1
            | insert i s' hi ih' =>
              rw [Finset.prod_insert hi]
              apply pos_mul _ ih'
              by_cases e : i ∈ s
              · simpa [w,e] using pos_nat 1
              · simpa [w,e] using pos_X
          exact hh univ
        · have hm : Monotone c := by
            intro a d h
            rcases eq_or_lt_of_le h with e | hlt
            · exact congrArg c e |>.le
            have hbd := hb hlt
            dsimp [c]
            split <;> split <;> omega
          by_cases hsc : StrictMono c
          · exact ih c u hsc hsu huN
          · obtain ⟨a,d,had,hcd⟩ : ∃ a d, a < d ∧ c a = c d := by
              simp only [StrictMono, not_forall, not_lt] at hsc
              obtain ⟨a,d,h,e⟩ := hsc
              exact ⟨a,d,h,le_antisymm (hm h.le) e⟩
            rw [Matrix.det_zero_of_row_eq had.ne (by funext j; simp [hcd])]
            exact pos_zero

lemma det_pascal_pos {k : ℕ} (b t : Fin k → ℕ) (hb : StrictMono b) (ht : StrictMono t) :
    Pos (Matrix.det (Matrix.of fun i j => pascal (b i) (t j))) :=
  det_pos_aux (k + ∑ j, t j) b t hb ht le_rfl

noncomputable def hes {k : ℕ} (a : Fin (k+1) → ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) P :=
  Matrix.of fun i => Fin.lastCases 1 (fun j => step (a i) (a j.succ))

lemma hes_apply_castSucc {k : ℕ} (a : Fin (k+1) → ℕ) (i : Fin (k+1)) (j : Fin k) :
    hes a i j.castSucc = step (a i) (a j.succ) := by simp [hes]
lemma hes_apply_last {k : ℕ} (a : Fin (k+1) → ℕ) (i : Fin (k+1)) : hes a i (Fin.last k) = 1 := by simp [hes]
lemma hes_zero (a : Fin (0+1) → ℕ) : (hes a).det = 1 := by
  rw [Matrix.det_fin_one]
  exact hes_apply_last a 0

lemma hes_recur {k : ℕ} (a : Fin (k+2) → ℕ) (ha : StrictMono a) :
    (hes a).det = step (a 0) (a 1) * (hes (a ∘ Fin.succ)).det - (hes (a ∘ Fin.succAbove (1 : Fin (k+2)))).det := by
  classical
  have hcast (j : Fin k) : j.castSucc.succ = j.succ.castSucc := by apply Fin.ext; simp
  have hA (f : Fin (k+1) → Fin (k+2)) (hf : ∀ j : Fin k, f j.succ = j.succ.succ) :
      (hes a).submatrix f Fin.succ = hes (a ∘ f) := by
    apply Matrix.ext
    intro x y
    refine Fin.lastCases ?_ (fun j => ?_) y
    · simp [hes_apply_last]
    · rw [submatrix_apply, hcast, hes_apply_castSucc, hes_apply_castSucc, Function.comp_apply, Function.comp_apply, hf]
  have h0 : (0 : Fin (k+2)) = (0 : Fin (k+1)).castSucc := by apply Fin.ext; simp
  have h1 : (0 : Fin (k+1)).succ = (1 : Fin (k+2)) := by apply Fin.ext; simp
  have hcol (i : Fin (k+2)) : hes a i 0 = step (a i) (a 1) := by
    calc
      _ = hes a i (0 : Fin (k+1)).castSucc := congrArg (hes a i) h0
      _ = _ := by rw [hes_apply_castSucc, h1]
  have hZ (i : Fin k) : hes a i.succ.succ 0 = 0 := by
    rw [hcol]
    apply step_zero
    apply ha
    apply Fin.mk_lt_mk.mpr
    simp
  rw [Matrix.det_succ_column _ 0, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [hZ, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, h1, hcol, step_diag,
    Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, mul_one, Fin.succAbove_zero]
  rw [hA Fin.succ (by simp), hA (Fin.succAbove 1) (by simp)]
  ring

noncomputable def beta (i : ℕ) : List ℕ → P
  | [] => 1
  | j::l => step i j * beta j l - beta i l

lemma hes_beta {k : ℕ} (a : Fin (k+1) → ℕ) (ha : StrictMono a) :
    (hes a).det = beta (a 0) (List.ofFn (a ∘ Fin.succ)) := by
  induction k with
  | zero => rw [hes_zero]; simp [beta]
  | succ k ih =>
    rw [hes_recur a ha, ih _ (ha.comp Fin.strictMono_succ), ih _ (ha.comp (Fin.strictMono_succAbove _)), List.ofFn_succ]
    have h1 : (0 : Fin (k+1)).succ = (1 : Fin (k+2)) := by apply Fin.ext; simp
    have hc : (a ∘ Fin.succAbove 1) ∘ Fin.succ = (a ∘ Fin.succ) ∘ Fin.succ := by funext i; simp
    simp only [beta, hc, Function.comp_apply, h1, Fin.one_succAbove_zero]
    rfl

lemma step_diff {i k : ℕ} (h : i ≤ k) (j : ℕ) : step i j - step k j = ∑ a ∈ Ico i k, pascal a j := by
  have hx : Icc i j = (Ico i k ∩ Icc i j) ∪ Icc k j := by
    ext a; simp only [mem_Icc, mem_Ico, mem_union, mem_inter]; omega
  have hd : Disjoint (Ico i k ∩ Icc i j) (Icc k j) := by
    refine disjoint_left.mpr fun a ha hb => ?_
    simp only [mem_inter, mem_Ico, mem_Icc] at *; omega
  have hs : (∑ a ∈ Ico i k ∩ Icc i j, pascal a j) = ∑ a ∈ Ico i k, pascal a j := by
    apply sum_subset (inter_subset_left)
    intro a ha hb
    simp only [mem_inter, mem_Icc, mem_Ico] at *
    simp [pascal, Nat.choose_eq_zero_of_lt (show j < a by omega)]
  rw [step, step, hx, sum_union hd, hs, add_sub_cancel_right]

noncomputable def dm (k : ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) P :=
  Matrix.of (fun i j => if j = i then 1 else if j.val = i.val + 1 then -1 else 0)

lemma dm_det (k : ℕ) : (dm k).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [dm]
  · intro i j hij
    have hne : j ≠ i := ne_of_lt hij
    have hval : j.val < i.val := hij
    simp [dm, hne, show j.val ≠ i.val+1 by omega]

lemma dm_hes {k : ℕ} (a : Fin (k+1) → ℕ) (i : Fin k) (j : Fin (k+1)) :
    (dm k * hes a) i.castSucc j = hes a i.castSucc j - hes a i.succ j := by
  have he (b : Fin (k+1)) : (b.val = i.val + 1) ↔ b = i.succ := by
    constructor
    · intro h; apply Fin.ext; exact h
    · rintro rfl; rfl
  have hn : i.castSucc ≠ i.succ := by intro h; have := congrArg Fin.val h; simp at this
  have hr (b : Fin (k+1)) : dm k i.castSucc b = (if b = i.castSucc then 1 else 0) - (if b = i.succ then 1 else 0) := by
    by_cases e : b = i.castSucc
    · simp [dm, e, hn]
    · simp [dm, he, e]; split <;> simp
  simp [Matrix.mul_apply, hr, sub_mul, sum_sub_distrib]

lemma dm_hes_last {k : ℕ} (a : Fin (k+1) → ℕ) (j : Fin (k+1)) :
    (dm k * hes a) (Fin.last k) j = hes a (Fin.last k) j := by
  have hr (b : Fin (k+1)) : dm k (Fin.last k) b = if b = Fin.last k then 1 else 0 := by
    have hb := b.isLt
    simp [dm, show b.val ≠ k + 1 by omega]
  simp [Matrix.mul_apply, hr]

lemma hes_diff {k : ℕ} (a : Fin (k+1) → ℕ) (ha : StrictMono a) :
    (hes a).det = (Matrix.of fun (i j : Fin k) => ∑ b ∈ Ico (a i.castSucc) (a i.succ), pascal b (a j.succ)).det := by
  have he : (dm k * hes a).det = (hes a).det := by rw [Matrix.det_mul, dm_det, one_mul]
  rw [← he, Matrix.det_succ_column _ (Fin.last k), Fin.sum_univ_castSucc]
  have hZ (i : Fin k) : (dm k * hes a) i.castSucc (Fin.last k) = 0 := by simp [dm_hes, hes_apply_last]
  simp only [hZ, mul_zero, zero_mul, sum_const_zero, zero_add, dm_hes_last, hes_apply_last, mul_one, Fin.val_last,
    Fin.succAbove_last]
  rw [← two_mul, pow_mul]
  norm_num
  congr 1
  apply Matrix.ext
  intro i j
  simp only [submatrix_apply, dm_hes, hes_apply_castSucc, Matrix.of_apply]
  exact step_diff ((ha (Fin.castSucc_lt_succ (i:=i))).le) _

set_option maxHeartbeats 1000000 in
lemma hes_pos {k : ℕ} (a : Fin (k+1) → ℕ) (ha : StrictMono a) : Pos (hes a).det := by
  classical
  rw [hes_diff a ha]
  let I (i : Fin k) := Ico (a i.castSucc) (a i.succ)
  let f (_ : Fin k) (b : ℕ) (j : Fin k) := pascal b (a j.succ)
  have he : (fun (i j : Fin k) => ∑ b ∈ I i, f i b j) = (fun i => ∑ b ∈ I i, f i b) := by
    funext i j; simp
  change Pos (Matrix.of (fun i j => ∑ b ∈ I i, f i b j)).det
  rw [he]
  have hh : (Matrix.of (fun i => ∑ b ∈ I i, f i b)).det =
      ∑ b ∈ Fintype.piFinset I, (Matrix.of fun i => f i (b i)).det :=
    (Matrix.detRowAlternating (n := Fin k) (R := P)).toMultilinearMap.map_sum_finset f I
  rw [hh]
  apply pos_sum
  intro b hb
  apply det_pascal_pos b (a ∘ Fin.succ) _ (ha.comp Fin.strictMono_succ)
  intro i j hij
  have hbi := mem_Ico.mp (Fintype.mem_piFinset.mp hb i)
  have hbj := mem_Ico.mp (Fintype.mem_piFinset.mp hb j)
  refine lt_of_lt_of_le hbi.2 ((ha.monotone ?_).trans hbj.1)
  change i.val + 1 ≤ j.val
  exact hij

lemma beta_pos (l : List ℕ) (hl : (0 :: l).Pairwise (· < ·)) : Pos (beta 0 l) := by
  let a : Fin (l.length+1) → ℕ := fun i => (0::l)[i.val]'(by simpa using i.isLt)
  have ha : StrictMono a := by
    rw [List.pairwise_iff_getElem] at hl
    exact fun i j hij => hl i j _ _ hij
  have htail : List.ofFn (a ∘ Fin.succ) = l := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp [a]
  have he := hes_beta a ha
  rw [htail] at he
  change (hes a).det = beta 0 l at he
  rw [← he]
  exact hes_pos a ha

lemma step_eval (x : ℤ) (i j : ℕ) :
    (step i j).eval x = OMA.S_arxiv_2006_13367.step x i j := by
  unfold step OMA.S_arxiv_2006_13367.step
  split_ifs with h
  · rw [Polynomial.eval_finsetSum]
    apply Finset.sum_bij (fun a _ => j-a)
    · intro a ha; simp only [mem_Icc, mem_range] at *; omega
    · intro a ha b hb e; simp only [mem_Icc] at *; omega
    · intro b hb
      simp only [mem_range, mem_Icc] at *
      exact ⟨j-b, by omega, by omega⟩
    · intro a ha
      simp [pascal, Nat.choose_symm (mem_Icc.mp ha).2]
  · simp [Icc_eq_empty h]

open OMA.S_arxiv_2006_13367 (chains homologyCharacter)

def signed (x : ℤ) (i : ℕ) (T : Finset ℕ) : ℤ :=
  ∑ S ∈ T.powerset, (-1 : ℤ)^(T.card-S.card) * chains x i (S.sort (· ≤ ·))

lemma signed_insert (x : ℤ) (i k : ℕ) (T : Finset ℕ) (hk : ∀ t ∈ T, k < t) :
    signed x i (insert k T) = (step i k).eval x * signed x k T - signed x i T := by
  classical
  have hn : k ∉ T := fun h => (lt_irrefl k) (hk k h)
  have hn' : ∀ S ∈ T.powerset, k ∉ S := fun S hS h => hn (mem_powerset.mp hS h)
  have hd : Disjoint T.powerset (T.powerset.image (insert k)) := by
    apply disjoint_left.mpr
    intro S hS hI
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hI
    exact hn' _ hS (mem_insert_self _ _)
  have hinj : ∀ a ∈ T.powerset, ∀ b ∈ T.powerset, insert k a = insert k b → a = b := by
    intro a ha b hb h
    simpa only [erase_insert (hn' a ha), erase_insert (hn' b hb)] using congrArg (fun s : Finset ℕ => s.erase k) h
  unfold signed
  rw [powerset_insert, sum_union hd, sum_image hinj, card_insert_of_notMem hn, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
  conv_rhs => rw [add_comm]
  congr 1
  · apply sum_congr rfl
    intro S hS
    have hle := card_le_card (mem_powerset.mp hS)
    rw [show T.card + 1 - S.card = T.card - S.card + 1 by omega, pow_succ]
    ring
  · apply sum_congr rfl
    intro S hS
    rw [card_insert_of_notMem (hn' S hS), Nat.add_sub_add_right,
      sort_insert (· ≤ ·) (fun t ht => (hk t (mem_powerset.mp hS ht)).le) (hn' S hS), chains, step_eval]
    ring

lemma beta_signed (x : ℤ) (i : ℕ) (l : List ℕ) (hl : l.Pairwise (· < ·)) :
    (beta i l).eval x = signed x i l.toFinset := by
  induction l generalizing i with
  | nil => simp [beta, signed, chains]
  | cons k l ih =>
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp hl
    simp only [List.toFinset_cons, beta, Polynomial.eval_mul, Polynomial.eval_sub]
    rw [signed_insert x i k _ (fun t ht' => hh t (List.mem_toFinset.mp ht')), ih k ht, ih i ht]

lemma sort_lt (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have h₁ := S.pairwise_sort (· ≤ ·)
  have h₂ : (S.sort (· ≤ ·)).Pairwise (· ≠ ·) := S.sort_nodup (· ≤ ·)
  rw [List.pairwise_iff_getElem] at h₁ h₂ ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (h₁ i j hi hj hij) (h₂ i j hi hj hij)

lemma char_eval (S : Finset ℕ) (x : ℤ) :
    homologyCharacter S x = (beta 0 (S.sort (· ≤ ·))).eval x := by
  rw [beta_signed x 0 _ (sort_lt S), sort_toFinset]
  rfl

def fb : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, r => if r < 2 then 0 else if r = 2 then (d+1) % 2 else fb d (r-1) + (r-1) * fb d r

lemma fb_small (d r : ℕ) (h : r < 2) : fb d r = 0 := by cases d <;> simp [fb, h]
lemma fb_two (d : ℕ) : fb d 2 = d % 2 := by cases d <;> simp [fb]
lemma pow_sign (d : ℕ) : (-1 : ℤ)^d = 1 - 2 * (d%2 : ℕ) := by
  induction d with
  | zero => norm_num
  | succ d ih => rw [pow_succ, ih]; omega

lemma fb_recur (d r : ℕ) : (fb (d+1) r : ℤ) =
    (fb d (r-1) : ℤ) + ((r : ℤ)-1) * (fb d r : ℤ) - (if r = 2 then (-1 : ℤ)^(d+1) else 0) := by
  by_cases h : r < 2
  · have hr : r-1 < 2 := by omega
    simp [fb_small _ _ h, fb_small _ _ hr, show r ≠ 2 by omega]
  · by_cases hr : r = 2
    · subst r
      simp only [fb_two, Nat.reduceSub, fb_small d 1 (by decide), Nat.cast_zero, Nat.cast_ofNat, zero_add, if_true]
      rw [pow_succ, pow_sign]
      omega
    · simp [fb, h, hr, Int.natCast_sub (by omega : 1 ≤ r)]

def ff (m r : ℕ) : ℤ := (m.descFactorial r : ℤ)

lemma ff_recur (m r : ℕ) : ((m : ℤ)-1) * ff m r = ff m (r+1) + ((r : ℤ)-1) * ff m r := by
  by_cases h : r ≤ m
  · have he : ff m (r+1) = ((m : ℤ)-r) * ff m r := by
      simp only [ff, Nat.descFactorial_succ, Nat.cast_mul, Int.natCast_sub h]
    rw [he]; ring
  · simp [ff, Nat.descFactorial_of_lt (by omega : m < r), Nat.descFactorial_of_lt (by omega : m < r+1), -Nat.descFactorial_succ]

lemma fb_eval {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n) (d : ℕ) :
    ((m : ℤ)-1)^(d+1) + (-1 : ℤ)^(d+1) * ((m : ℤ)-1) =
      ∑ r ∈ Icc 2 n, (fb d r : ℤ) * ff m r := by
  have h (d : ℕ) : ((m : ℤ)-1)^(d+1) + (-1 : ℤ)^(d+1) * ((m : ℤ)-1) =
      ∑ r ∈ range (n+1), (fb d r : ℤ) * ff m r := by
    induction d with
    | zero => simp [fb]
    | succ d ih =>
      let x : ℤ := (m : ℤ)-1
      have ht : ff m 2 = x * (x + 1) := by
        simp only [ff, Nat.cast_descFactorial_two]
        dsimp [x]; ring
      have hs : x^(d+1+1) + (-1 : ℤ)^(d+1+1) * x =
          x * (x^(d+1) + (-1 : ℤ)^(d+1) * x) - (-1 : ℤ)^(d+1) * ff m 2 := by
        rw [ht, pow_succ x (d+1), pow_succ (-1 : ℤ) (d+1)]; ring
      change x^(d+1+1) + (-1 : ℤ)^(d+1+1) * x = _
      rw [hs, ih, mul_sum]
      have hu (r : ℕ) : x * ((fb d r : ℤ) * ff m r) =
          (fb d r : ℤ) * ff m (r+1) + ((r : ℤ)-1) * (fb d r : ℤ) * ff m r := by
        rw [mul_left_comm, ff_recur]; ring
      simp_rw [hu, fb_recur, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib]
      have hshift : (∑ r ∈ range (n+1), (fb d r : ℤ) * ff m (r+1)) =
          ∑ r ∈ range (n+1), (fb d (r-1) : ℤ) * ff m r := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun r => (fb d (r-1) : ℤ) * ff m r)]
        simp [ff, Nat.descFactorial_of_lt (by omega : m < n+1), fb_small d 0 (by decide), -Nat.descFactorial_succ]
      have hz : (∑ r ∈ range (n+1), (if r = 2 then (-1 : ℤ)^(d+1) else 0) * ff m r) = (-1 : ℤ)^(d+1) * ff m 2 := by
        simp [ite_mul, Finset.sum_ite_eq', show 2 < n+1 by omega]
      rw [hshift, hz]
      simp_rw [sub_mul]
  rw [h]
  symm
  apply Finset.sum_subset
  · intro r; simp only [mem_Icc, mem_range]; omega
  · intro r hr hnr
    rw [fb_small d r (by simp only [mem_Icc, mem_range] at *; omega)]
    simp

lemma step_eval_zero {i j : ℕ} (h : i ≤ j) : (step i j).eval 0 = 1 := by
  rw [step, Polynomial.eval_finsetSum, sum_eq_single j]
  · simp [pascal]
  · intro a ha hn
    have hlt : a < j := lt_of_le_of_ne (mem_Icc.mp ha).2 hn
    simp [pascal, show j-a ≠ 0 by omega]
  · exact fun hn => (hn (mem_Icc.mpr ⟨h,le_rfl⟩)).elim

lemma beta_eval_zero (i : ℕ) (l : List ℕ) (hl : (i::l).Pairwise (· < ·)) (hn : l ≠ []) : (beta i l).eval 0 = 0 := by
  induction l generalizing i with
  | nil => contradiction
  | cons j l ih =>
    obtain ⟨hi, hl'⟩ := List.pairwise_cons.mp hl
    simp only [beta, Polynomial.eval_mul, Polynomial.eval_sub, step_eval_zero (hi j (by simp)).le, one_mul]
    cases l with
    | nil => simp [beta]
    | cons k l =>
      rw [ih j hl' (by simp), ih i (List.pairwise_cons.mpr ⟨fun a ha => hi a (by simp [ha]), (List.pairwise_cons.mp hl').2⟩) (by simp), sub_zero]

lemma beta_neg (l : List ℕ) (h : 0 ∉ l) : (beta 0 l).eval (-1) = (-1 : ℤ)^l.length := by
  induction l with
  | nil => simp [beta]
  | cons j l ih =>
    have hj : j ≠ 0 := by intro e; apply h; simp [e]
    have hl : 0 ∉ l := fun e => h (by simp [e])
    simp [beta, step_nil, hj, pow_succ, ih hl]

lemma poly_expand (q : Polynomial ℕ) (hq : q.coeff 0 = 0) (x : ℤ) :
    (q.map (Nat.castRingHom ℤ)).eval x = ∑ i ∈ range q.natDegree, (q.coeff (i+1) : ℤ) * x^(i+1) := by
  rw [← Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_over_range _ (by intro i; simp), Finset.sum_range_succ']
  simp [hq]

lemma coeff0_of_eval0 (q : Polynomial ℕ) (h : (q.map (Nat.castRingHom ℤ)).eval 0 = 0) : q.coeff 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h
  change ((q.coeff 0 : ℕ) : ℤ) = 0 at h
  exact_mod_cast h

lemma sum_succ_Icc (D : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ range D, f (i+1)) = ∑ j ∈ Icc 1 D, f j := by
  apply Finset.sum_bij (fun i _ => i+1)
  · intro i hi; simp only [mem_range, mem_Icc] at *; omega
  · intros; omega
  · intro j hj; simp only [mem_Icc] at hj
    exact ⟨j-1, by simp only [mem_range]; omega, by omega⟩
  · intros; rfl

end SubwordPos

open Finset Polynomial SubwordPos OMA.S_arxiv_2006_13367

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_13367.main := by
  classical
  intro n hn S hS hpos
  let l := S.sort (· ≤ ·)
  have hl : 0 ∉ l := by
    intro h
    exact (Nat.lt_irrefl 0) (hpos 0 (by simpa [l] using h))
  have hlen : l.length = S.card := by simp [l]
  have hne : l ≠ [] := by
    intro e
    have hh := hS.card_pos
    rw [e, List.length_nil] at hlen
    omega
  have hs : (0::l).Pairwise (· < ·) := List.pairwise_cons.mpr
    ⟨fun j hj => Nat.pos_of_ne_zero (fun e => hl (e ▸ hj)), sort_lt S⟩
  obtain ⟨q, hq⟩ := beta_pos l hs
  have hc₀ : q.coeff 0 = 0 := coeff0_of_eval0 q (by rw [hq, beta_eval_zero 0 l hs hne])
  have he (x : ℤ) : (beta 0 l).eval x = ∑ i ∈ range q.natDegree, (q.coeff (i+1) : ℤ) * x^(i+1) := by
    rw [← hq, poly_expand q hc₀]
  have hsign : (∑ i ∈ range q.natDegree, (q.coeff (i+1) : ℤ) * (-1 : ℤ)^(i+1)) = (-1 : ℤ)^S.card := by
    rw [← he, beta_neg l hl, hlen]
  let b (r : ℕ) := ∑ i ∈ range q.natDegree, q.coeff (i+1) * fb i r
  refine ⟨q.natDegree, q.coeff, b, fun g => ?_⟩
  let m := ((univ : Finset (Fin n)).filter (fun i => g i = i)).card
  let x : ℤ := (m : ℤ)-1
  have hm : m ≤ n := by
    simpa only [m, card_univ, Fintype.card_fin] using
      (Finset.card_filter_le (s := (univ : Finset (Fin n))) (fun a => g a = a))
  change homologyCharacter S x = ∑ j ∈ Icc 1 q.natDegree, (q.coeff j : ℤ) * x^j ∧
    homologyCharacter S x + (-1 : ℤ)^S.card * x = ∑ r ∈ Icc 2 n, (b r : ℤ) * ff m r
  have hchar : homologyCharacter S x = (beta 0 l).eval x := char_eval S x
  rw [hchar, he]
  constructor
  · exact sum_succ_Icc q.natDegree (fun j => (q.coeff j : ℤ) * x^j)
  · rw [← hsign, sum_mul, ← sum_add_distrib]
    simp_rw [mul_assoc, ← mul_add, show x = (m : ℤ)-1 from rfl, fb_eval hn hm, mul_sum]
    rw [Finset.sum_comm]
    simp_rw [b, Nat.cast_sum, Nat.cast_mul, sum_mul, mul_assoc]
