import OMAStatements.S_arxiv_2201_08767

namespace Proof_S_arxiv_2201_08767

open Filter
open scoped Nat

private lemma q1 (n : ℕ) : ∃ b : ℕ, n < (b + 1)! :=
  ⟨n + 1, lt_of_lt_of_le (by omega) (Nat.self_le_factorial (n + 1 + 1))⟩

private def block (n : ℕ) : ℕ :=
  Nat.find (q1 n)

private lemma q2 (n b : ℕ) : block n ≤ b ↔ n < (b + 1)! := by
  constructor
  · intro h
    exact (Nat.find_spec (q1 n)).trans_le
      (Nat.factorial_le (Nat.add_le_add_right h 1))
  · exact Nat.find_min' (q1 n)

private lemma q3 : Monotone block := by
  intro x y h
  exact (q2 x (block y)).2
    (h.trans_lt ((q2 y (block y)).1 le_rfl))

private def q4 (n : ℕ) : Fin 10 :=
  ⟨n % 10, Nat.mod_lt _ (by decide)⟩

private def q5 (a b : Fin 10) : Prop :=
  (a.val < 5 ∧ 5 ≤ b.val) ∨ (b.val < 5 ∧ 5 ≤ a.val)

private lemma q6 {a b : Fin 10} (h : q5 a b) : q5 b a :=
  h.symm

-- The row gives the type in the earlier block and the column gives the type
-- in the later block. Only entries between opposite sides are used.
private def q7 : Fin 10 → Fin 10 → Fin 7 :=
  ![![0, 0, 0, 0, 0, 5, 5, 6, 5, 5],
    ![0, 0, 0, 0, 0, 1, 6, 1, 1, 1],
    ![0, 0, 0, 0, 0, 3, 0, 3, 0, 3],
    ![0, 0, 0, 0, 0, 4, 4, 4, 6, 6],
    ![0, 0, 0, 0, 0, 2, 2, 0, 2, 0],
    ![0, 0, 6, 0, 6, 0, 0, 0, 0, 0],
    ![1, 3, 1, 1, 1, 0, 0, 0, 0, 0],
    ![2, 5, 5, 5, 5, 0, 0, 0, 0, 0],
    ![3, 4, 4, 3, 3, 0, 0, 0, 0, 0],
    ![4, 2, 2, 2, 4, 0, 0, 0, 0, 0]]

-- For each color, every directed edge goes from the center of a star to a leaf.
private def q8 : Fin 7 → Fin 10 → Fin 10 :=
  ![![5, 5, 2, 5, 4, 5, 2, 4, 2, 4],
    ![6, 1, 6, 6, 6, 1, 6, 1, 1, 1],
    ![7, 9, 9, 9, 4, 4, 4, 7, 4, 9],
    ![8, 6, 2, 8, 8, 2, 6, 2, 8, 2],
    ![9, 8, 8, 3, 9, 3, 3, 3, 8, 9],
    ![0, 7, 7, 7, 7, 0, 0, 7, 0, 0],
    ![0, 1, 5, 3, 5, 5, 1, 0, 3, 3]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma q9 (a b : Fin 10) (h : q5 a b) :
    q8 (q7 a b) a = a ∧ q8 (q7 a b) b = a := by
  unfold q5 at h
  revert a b
  decide

private def q10 (s n : ℕ) : ℕ :=
  (block n + s) / 2

private def q11 (c : Fin 7) : Fin 9 :=
  ⟨c.val, c.isLt.trans (by decide)⟩

private def q12 (s : Fin 2) : Fin 9 :=
  ⟨7 + s.val, by omega⟩

private lemma q13 (c : Fin 7) (s : Fin 2) : q11 c ≠ q12 s := by
  intro h
  have he := congrArg Fin.val h
  change c.val = 7 + s.val at he
  omega

private lemma q14 : Function.Injective q12 := by
  intro s t h
  have he := congrArg Fin.val h
  change 7 + s.val = 7 + t.val at he
  exact Fin.ext (by omega)

private def q15 (x y : ℕ) : Fin 9 :=
  if q10 0 x = q10 0 y then q12 0
  else if q10 1 x = q10 1 y then q12 1
  else if block x + 2 ≤ block y then q11 (q7 (q4 x) (q4 y))
  else q11 (q7 (q4 y) (q4 x))

private lemma q16 {x y : ℕ} (h0 : q10 0 x ≠ q10 0 y)
    (h1 : q10 1 x ≠ q10 1 y) :
    block x + 2 ≤ block y ∨ block y + 2 ≤ block x := by
  unfold q10 at h0 h1
  omega

private lemma q17 (x y : ℕ) : q15 x y = q15 y x := by
  by_cases h0 : q10 0 x = q10 0 y
  · simp only [q15, if_pos h0, if_pos h0.symm]
  by_cases h1 : q10 1 x = q10 1 y
  · simp only [q15, if_neg h0, if_neg (Ne.symm h0), if_pos h1, if_pos h1.symm]
  rcases q16 h0 h1 with h | h
  · have h' : ¬ block y + 2 ≤ block x := by omega
    simp only [q15, if_neg h0, if_neg (Ne.symm h0), if_neg h1,
      if_neg (Ne.symm h1), if_pos h, if_neg h']
  · have h' : ¬ block x + 2 ≤ block y := by omega
    simp only [q15, if_neg h0, if_neg (Ne.symm h0), if_neg h1,
      if_neg (Ne.symm h1), if_pos h, if_neg h']

private lemma q18 {x y : ℕ} {s : Fin 2} (h : q15 x y = q12 s) :
    q10 s.val x = q10 s.val y := by
  unfold q15 at h
  split at h
  · have hs := q14 h
    subst s
    assumption
  split at h
  · have hs := q14 h
    subst s
    assumption
  split at h
  · exact (q13 _ _ h).elim
  · exact (q13 _ _ h).elim

private lemma q19 {x y : ℕ} {c : Fin 7} (hside : q5 (q4 x) (q4 y))
    (h : q15 x y = q11 c) :
    (block x + 2 ≤ block y ∧ q8 c (q4 x) = q4 x ∧ q8 c (q4 y) = q4 x) ∨
    (block y + 2 ≤ block x ∧ q8 c (q4 y) = q4 y ∧ q8 c (q4 x) = q4 y) := by
  unfold q15 at h
  split at h
  · exact (q13 _ _ h.symm).elim
  rename_i h0
  split at h
  · exact (q13 _ _ h.symm).elim
  rename_i h1
  split at h
  · rename_i hxy
    have hc : q7 (q4 x) (q4 y) = c := Fin.ext (congrArg (fun d : Fin 9 => d.val) h)
    subst c
    exact Or.inl ⟨hxy, q9 _ _ hside⟩
  · rename_i hxy
    have hc : q7 (q4 y) (q4 x) = c := Fin.ext (congrArg (fun d : Fin 9 => d.val) h)
    subst c
    exact Or.inr ⟨(q16 h0 h1).resolve_left hxy, q9 _ _ (q6 hside)⟩

private lemma q20 (p : ℕ ↪ ℕ) (s : Fin 2)
    (h : ∀ i, q15 (p i) (p (i + 1)) = q12 s) : False := by
  have hg (i : ℕ) : q10 s.val (p i) = q10 s.val (p 0) := by
    induction i with
    | zero => rfl
    | succ i ih => exact (q18 (h i)).symm.trans ih
  let b := 2 * q10 s.val (p 0) + 1
  have hbound (i : ℕ) : p i < (b + 1)! := (q2 _ _).1 (by
    have he := hg i
    unfold q10 at he
    dsimp [b, q10]
    omega)
  have hc := Finset.card_le_card_of_injOn p
    (s := Finset.range ((b + 1)! + 1)) (t := Finset.range ((b + 1)!))
    (fun i _ => Finset.mem_range.mpr (hbound i)) p.injective.injOn
  simp at hc

private lemma q21 (s : Finset ℕ) (n : ℕ) (r : Fin 10)
    (hs : ∀ x ∈ s, x ≤ n ∧ q4 x = r) : s.card ≤ n / 10 + 1 := by
  have hc := Finset.card_le_card_of_injOn (fun x : ℕ => x / 10)
    (s := s) (t := Finset.range (n / 10 + 1)) (by
      intro x hx
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hs x hx).1))) (by
      intro x hx y hy hxy
      have hr := congrArg Fin.val ((hs x hx).2.trans (hs y hy).2.symm)
      change x % 10 = y % 10 at hr
      change x / 10 = y / 10 at hxy
      omega)
  simpa using hc

private lemma q22 (p : ℕ ↪ ℕ) (c : Fin 7)
    (hside : ∀ i, q5 (q4 (p i)) (q4 (p (i + 1))))
    (hedge : ∀ i, q15 (p i) (p (i + 1)) = q11 c) :
    OMA.S_arxiv_2201_08767.upperDensity (Set.range p) ≤ (11 : ℝ) / 100 := by
  classical
  have hstep (i : ℕ) := q19 (hside i) (hedge i)
  let r := q8 c (q4 (p 0))
  have hcenter (i : ℕ) : q8 c (q4 (p i)) = r := by
    induction i with
    | zero => rfl
    | succ i ih =>
        rcases hstep i with h | h
        · exact h.2.2.trans (h.2.1.symm.trans ih)
        · exact h.2.1.trans (h.2.2.symm.trans ih)
  unfold OMA.S_arxiv_2201_08767.upperDensity
  apply Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_eventually_le atTop (x := (0 : ℝ))
      (Filter.Eventually.of_forall fun _ => by positivity))
  filter_upwards [eventually_ge_atTop ((200 : ℕ)!)] with n hn
  have hb : 200 ≤ block n := by
    by_contra! h
    exact (not_lt_of_ge hn) ((q2 n 199).1 (by omega))
  have hfactorial : (block n)! ≤ n := by
    by_contra! h
    have he : block n - 1 + 1 = block n := by omega
    have h' := (q2 n (block n - 1)).2 (he.symm ▸ h)
    omega
  let q := (block n - 1)!
  have hq : 200 * q ≤ n := calc
    200 * q ≤ block n * q := Nat.mul_le_mul_right _ hb
    _ = (block n)! := by
      have he : block n - 1 + 1 = block n := by omega
      have hs := Nat.factorial_succ (block n - 1)
      rw [he] at hs
      exact hs.symm
    _ ≤ n := hfactorial
  let vertices := (Finset.Icc 1 n).filter fun x => x ∈ Set.range p
  let centers := vertices.filter fun x => q4 x = r
  let leaves := vertices.filter fun x => q4 x ≠ r
  have hcenters : centers.card ≤ n / 10 + 1 := by
    apply q21 centers n r
    intro x hx
    obtain ⟨hxp, hxr⟩ := Finset.mem_filter.mp hx
    exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hxp).1).2, hxr⟩
  -- The next vertex after a leaf is a center at least two blocks earlier.
  -- Different leaves have different successors.
  let next := fun x : ℕ => p (Function.invFun p x + 1)
  have hnext (i : ℕ) : next (p i) = p (i + 1) := by
    change p (Function.invFun p (p i) + 1) = _
    rw [Function.leftInverse_invFun p.injective i]
  have hleaves : leaves.card ≤ q := by
    have hc := Finset.card_le_card_of_injOn next (s := leaves) (t := Finset.range q) (by
      intro x hx
      obtain ⟨hxp, hxr⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxn, hxpath⟩ := Finset.mem_filter.mp hxp
      obtain ⟨i, rfl⟩ := hxpath
      have he := (hstep i).resolve_left (fun h => hxr (h.2.1.symm.trans (hcenter i)))
      have hn' := q3 (Finset.mem_Icc.mp hxn).2
      have hy : block (p (i + 1)) ≤ block n - 2 := by omega
      have hy' := (q2 _ _).1 hy
      have hsub : block n - 2 + 1 = block n - 1 := by omega
      rw [hsub] at hy'
      exact Finset.mem_range.mpr (by simpa only [hnext] using hy')) (by
      intro x hx y hy he
      obtain ⟨i, rfl⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
      rw [hnext, hnext] at he
      exact congrArg p (Nat.add_right_cancel (p.injective he)))
    simpa using hc
  have hsplit : centers.card + leaves.card = vertices.card :=
    Finset.card_filter_add_card_filter_not (fun x => q4 x = r)
  have htotal : vertices.card ≤ n / 10 + 1 + q := by omega
  have htotalR : (vertices.card : ℝ) ≤ ((n / 10 : ℕ) : ℝ) + 1 + (q : ℝ) := by
    exact_mod_cast htotal
  have hdiv : ((n / 10 : ℕ) : ℝ) ≤ (n : ℝ) / 10 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 10)).2
    exact_mod_cast Nat.div_mul_le_self n 10
  have hqR : (q : ℝ) ≤ (n : ℝ) / 200 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 200)).2
    exact_mod_cast (show q * 200 ≤ n by simpa only [Nat.mul_comm] using hq)
  have hnR : (200 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Nat.self_le_factorial 200).trans hn
  change (vertices.card : ℝ) / (n : ℝ) ≤ (11 : ℝ) / 100
  apply (div_le_iff₀ (by linarith : (0 : ℝ) < (n : ℝ))).2
  linarith

private def q23 : Set ℕ :=
  {n | 0 < n ∧ (q4 n).val < 5}

private def q24 : Set ℕ :=
  {n | 0 < n ∧ 5 ≤ (q4 n).val}

private lemma q25 : q23.Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun i : ℕ => 10 * (i + 1))
  · intro i j h
    change 10 * (i + 1) = 10 * (j + 1) at h
    omega
  · intro i
    change 0 < 10 * (i + 1) ∧ (10 * (i + 1)) % 10 < 5
    omega

private lemma q26 : q24.Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun i : ℕ => 10 * i + 5)
  · intro i j h
    change 10 * i + 5 = 10 * j + 5 at h
    omega
  · intro i
    change 0 < 10 * i + 5 ∧ 5 ≤ (10 * i + 5) % 10
    omega

private lemma q27 : Disjoint q23 q24 := by
  rw [Set.disjoint_left]
  intro n hn hm
  exact (not_le_of_gt hn.2) hm.2

private lemma q28 : q23 ∪ q24 = Set.Ioi 0 := by
  ext n
  change ((0 < n ∧ (q4 n).val < 5) ∨ (0 < n ∧ 5 ≤ (q4 n).val)) ↔ 0 < n
  omega

private lemma q29
    (h : ∃ (c : Fin 9) (p : ℕ ↪ ℕ),
        (∀ i : ℕ,
          (∃ (u : q23) (v : q24),
            p i = u.val ∧ p (i + 1) = v.val ∧ q15 u.val v.val = c) ∨
          (∃ (u : q23) (v : q24),
            p i = v.val ∧ p (i + 1) = u.val ∧ q15 u.val v.val = c)) ∧
        (1 : ℝ) / (9 : ℝ) ≤ OMA.S_arxiv_2201_08767.upperDensity (Set.range p)) : False := by
  obtain ⟨c, p, hp, hd⟩ := h
  have he (i : ℕ) : q5 (q4 (p i)) (q4 (p (i + 1))) ∧
      q15 (p i) (p (i + 1)) = c := by
    rcases hp i with ⟨u, v, hui, hvj, hc⟩ | ⟨u, v, hvi, huj, hc⟩
    · rw [hui, hvj]
      exact ⟨Or.inl ⟨u.property.2, v.property.2⟩, hc⟩
    · rw [hvi, huj, q17 v.val u.val]
      exact ⟨Or.inr ⟨u.property.2, v.property.2⟩, hc⟩
  by_cases hc : c.val < 7
  · let c' : Fin 7 := ⟨c.val, hc⟩
    have hcc : q11 c' = c := Fin.ext rfl
    have hu := q22 p c' (fun i => (he i).1) (fun i => hcc.symm ▸ (he i).2)
    linarith
  · let s : Fin 2 := ⟨c.val - 7, by omega⟩
    have hcs : q12 s = c := Fin.ext (by change 7 + (c.val - 7) = c.val; omega)
    exact q20 p s (fun i => hcs.symm ▸ (he i).2)

end Proof_S_arxiv_2201_08767

open Proof_S_arxiv_2201_08767 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2201_08767.main) := by
  intro h
  exact q29 (h 9 (by decide) q23 q24
    q25 q26 q27 q28 (fun u v => q15 u.val v.val))
