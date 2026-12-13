import OMAStatements.S_arxiv_1808_06438

open OMA.S_arxiv_1808_06438

private lemma q1 {n : ℕ} {a b : Exponents n} (z4 : ∀ l, a l ≤ b l)
    (hs : ∑ l, b l = (∑ l, a l) + 1) {k : Fin n} (hk : a k < b k) :
    ∀ l, b l = a l + (if l = k then 1 else 0) := by
  let c : Exponents n := fun l => a l + (if l = k then 1 else 0)
  have z18 : ∀ l, c l ≤ b l := by
    intro l
    by_cases he : l = k
    · subst l
      simpa [c] using hk
    · simpa [c, he] using z4 l
  have hc : ∑ l, c l = ∑ l, b l := by
    rw [hs]
    simp [c, Finset.sum_add_distrib]
  intro l
  change b l = c l
  by_contra h
  have z34 := Finset.sum_lt_sum (s := Finset.univ) (fun l _ => z18 l)
    ⟨l, Finset.mem_univ _, lt_of_le_of_ne (z18 l) (Ne.symm h)⟩
  omega

private lemma q2 {n : ℕ} {v w : Exponents n} {z0 : Fin n → ℕ}
    (z1 : Function.Injective z0) {j : Fin n}
    (hgt : RevLexGreater z0 w v)
    (hbound : ∀ l, w l ≤ v l + (if l = j then 1 else 0))
    (hsum : ∑ l, w l = ∑ l, v l) :
    ∃ k, z0 j < z0 k ∧ 0 < v k ∧ w = exchange v k j := by
  obtain ⟨k, hk, htop⟩ := hgt
  let b : Exponents n := fun l => v l + (if l = j then 1 else 0)
  have hb : ∑ l, b l = (∑ l, w l) + 1 := by
    rw [hsum]
    simp [b, Finset.sum_add_distrib]
  have he := q1 hbound hb (lt_of_lt_of_le hk (Nat.le_add_right _ _))
  have z7 : k ≠ j := by
    intro h
    subst k
    have h' := he j
    simp at h'
    omega
  have z35 : w j = v j + 1 := by simpa [b, z7.symm] using (he j).symm
  have hr : z0 j < z0 k := by
    rcases lt_trichotomy (z0 j) (z0 k) with h | h | h
    · exact h
    · exact (z7 (z1 h).symm).elim
    · have := htop j h
      omega
  refine ⟨k, hr, by omega, ?_⟩
  funext l
  have hl := he l
  by_cases z6 : l = j <;> by_cases z16 : l = k <;>
    simp [exchange, z6, z16] at hl ⊢ <;> omega

private lemma q3 {n : ℕ} {v : Exponents n} {i j : Fin n} (hvi : 0 < v i)
    {z0 : Fin n → ℕ} (z5 : z0 j < z0 i) :
    RevLexGreater z0 (exchange v i j) v := by
  have z23 : i ≠ j := by
    intro h
    subst j
    exact (lt_irrefl _) z5
  refine ⟨i, ?_, ?_⟩
  · simp [exchange, z23]
    omega
  · intro k hk
    have z11 : k ≠ i := by
      intro h
      subst k
      exact (lt_irrefl _) hk
    have z7 : k ≠ j := by
      intro h
      subst k
      omega
    simp [exchange, z11, z7]

private lemma q4 {n : ℕ} {z0 : Fin n → ℕ} (z1 : Function.Injective z0)
    {a b c : Exponents n} (z4 : RevLexGreater z0 a b) (hbc : RevLexGreater z0 b c) :
    RevLexGreater z0 a c := by
  obtain ⟨i, hi, hiTop⟩ := z4
  obtain ⟨j, hj, hjTop⟩ := hbc
  rcases lt_trichotomy (z0 i) (z0 j) with h | h | h
  · exact ⟨j, (hiTop j h).trans_lt hj, fun k hk => (hiTop k (h.trans hk)).trans (hjTop k hk)⟩
  · have h' := z1 h
    subst j
    exact ⟨i, hi.trans hj, fun k hk => (hiTop k hk).trans (hjTop k hk)⟩
  · exact ⟨i, hi.trans_le (hjTop i h).le, fun k hk => (hiTop k hk).trans (hjTop k (h.trans hk))⟩

/-- The desired donor is last, with all potential recipients later than the other variables. -/
private def exchangeRank {n : ℕ} (u v : Exponents n) (i k : Fin n) : ℕ :=
  (if k = i then 2 * n else if v k < u k then n else 0) + k.val

private lemma q5 {n : ℕ} (u v : Exponents n) (i : Fin n) :
    Function.Injective (exchangeRank u v i) := by
  intro a b z4
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  unfold exchangeRank at z4
  all_goals repeat' split at z4
  all_goals omega

private lemma q6 {n : ℕ} (u v : Exponents n) {i k : Fin n} (hk : k ≠ i) :
    exchangeRank u v i k < exchangeRank u v i i := by
  have z33 := k.isLt
  simp only [exchangeRank, if_true, if_neg hk]
  split <;> omega

private lemma q7 {n d : ℕ} {G : Finset (Exponents n)}
    (hdegree : ∀ u ∈ G, ∑ i, u i = d)
    (hlin : ∀ z0 : Fin n → ℕ, Function.Injective z0 → LinearQuotients G z0) :
    Polymatroidal G := by
  classical
  intro u₀ z19 v hv i z21
  -- Choose a closest test vector with the same deficient donor and no new recipients.
  let z12 : Exponents n → ℕ := fun x => ∑ l, (x l - v l)
  let z8 : Exponents n → Prop := fun x =>
    x ∈ G ∧ x i < v i ∧ ∀ l, v l < x l → v l < u₀ l
  let C := G.filter z8
  have hc : C.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨z19, z19, z21, fun _ h => h⟩⟩
  obtain ⟨u, huC, huMin⟩ := C.exists_min_image z12 hc
  obtain ⟨hu, hi, hsubset⟩ := (Finset.mem_filter.mp huC).2
  let z0 := exchangeRank u v i
  have z1 : Function.Injective z0 := q5 u v i
  -- Maximize the reverse lex order in the fiber that only moves among recipients.
  let z2 : Set (Exponents n) := {x | x ∈ G ∧ x i = v i ∧
    ∀ l, if v l < u l then x l ≤ u l else x l = v l}
  have z25 : v ∈ z2 := by
    refine ⟨hv, rfl, fun l => ?_⟩
    split <;> omega
  let : IsStrictOrder (Exponents n) (RevLexGreater z0) :=
    { irrefl := fun _ ⟨_, h, _⟩ => (lt_irrefl _) h
      trans := fun _ _ _ => q4 z1 }
  have hf : z2.Finite := G.finite_toSet.subset (fun _ h => h.1)
  have z26 : WellFounded (Subrel (RevLexGreater z0) (· ∈ z2)) := hf.wellFoundedOn
  obtain ⟨⟨w, hwF⟩, _, hwMax⟩ := z26.has_min Set.univ
    (show (Set.univ : Set z2).Nonempty from ⟨⟨v, z25⟩, Set.mem_univ _⟩)
  obtain ⟨z20, hwi, hwcoords⟩ := hwF
  have z24 : RevLexGreater z0 u w := by
    refine ⟨i, by omega, ?_⟩
    intro l hl
    by_cases he : l = i
    · subst l
      exact (lt_irrefl _ hl).elim
    · exact (not_lt_of_ge (q6 u v he).le hl).elim
  obtain ⟨j, hj, x, hx, hxgt, hxbound⟩ := hlin z0 z1 u hu w z20 z24
  have z9 : v j < u j := by
    by_contra! hj'
    have he := hwcoords j
    simp [not_lt.mpr hj'] at he
    omega
  have z5 : j ≠ i := by
    intro he
    subst j
    omega
  obtain ⟨k, hkRank, hkPos, hxEq⟩ :=
    q2 z1 hxgt hxbound ((hdegree x hx).trans (hdegree w z20).symm)
  have hk : k = i := by
    by_contra z11
    have z22 : v k < u k := by
      by_contra! hkn
      have z31 := j.isLt
      have z32 := k.isLt
      simp [z0, exchangeRank, z5, z11, z9, not_lt.mpr hkn] at hkRank
      omega
    have z7 : k ≠ j := by
      intro he
      subst k
      exact (lt_irrefl _) hkRank
    have z28 : x ∈ z2 := by
      refine ⟨hx, ?_, ?_⟩
      · simp [hxEq, exchange, Ne.symm z11, z5.symm, hwi]
      · intro l
        have z3 := hwcoords l
        rw [hxEq]
        by_cases hl : v l < u l
        · simp only [if_pos hl] at z3 ⊢
          by_cases hej : l = j
          · subst l
            simp [exchange, z7.symm]
            omega
          · simp [exchange, hej]
            omega
        · have z6 : l ≠ j := by
            intro he
            subst l
            exact hl z9
          have z16 : l ≠ k := by
            intro he
            subst l
            exact hl z22
          simpa [hl, exchange, z6, z16] using z3
    exact hwMax ⟨x, z28⟩ (Set.mem_univ _) hxgt
  subst k
  have z30 : x i = v i - 1 := by simp [hxEq, exchange, z5.symm, hwi]
  have z10 : ∀ l, x l - v l ≤ u l - v l := by
    intro l
    have z3 := hwcoords l
    by_cases hl : v l < u l
    · simp only [if_pos hl] at z3
      by_cases he : l = j
      · subst l
        simp [hxEq, exchange, z5]
        omega
      · simp [hxEq, exchange, he]
        omega
    · simp only [if_neg hl] at z3
      have z6 : l ≠ j := by
        intro he
        subst l
        exact hl z9
      simp [hxEq, exchange, z6, z3]
  have z27 : x ∈ C := Finset.mem_filter.mpr ⟨hx, hx, by omega, fun l hl =>
    hsubset l (by have := z10 l; omega)⟩
  have z14 : ∀ l, x l - v l = u l - v l := by
    intro l
    refine le_antisymm (z10 l) ?_
    by_contra! h
    have hs : z12 x < z12 u := Finset.sum_lt_sum (fun a _ => z10 a)
      ⟨l, Finset.mem_univ _, h⟩
    exact (not_lt_of_ge (huMin x z27)) hs
  let a : Exponents n := fun l => v l - (if l = i then 1 else 0)
  have z4 : ∀ l, a l ≤ x l := by
    intro l
    by_cases he : l = i
    · subst l
      simp [a, z30]
    · by_cases hl : v l < u l
      · have := z14 l
        simp [a, he]
        omega
      · have z6 : l ≠ j := by
          intro h
          subst l
          exact hl z9
        have z3 := hwcoords l
        simp [hl] at z3
        simp [a, hxEq, exchange, he, z6, z3]
  have z13 : ∀ l, a l + (if l = i then 1 else 0) = v l := by
    intro l
    by_cases he : l = i
    · subst l
      simp [a]
      omega
    · simp [a, he]
  have z17 : (∑ l, a l) + 1 = ∑ l, v l := by
    rw [← show ∑ l : Fin n, (if l = i then (1 : ℕ) else 0) = 1 by simp]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun l _ => z13 l)
  have hs : ∑ l, x l = (∑ l, a l) + 1 := by rw [z17, hdegree x hx, hdegree v hv]
  have z15 : a j < x j := by
    have := z14 j
    simp [a, z5]
    omega
  have z29 : x = exchange v i j := funext (q1 z4 hs z15)
  exact ⟨j, hsubset j z9, z29 ▸ hx⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_06438.main := by
  intro n d G z1
  constructor
  · intro z4 z0 z2 u hu v hv z6
    obtain ⟨i, hi, htop⟩ := z6
    obtain ⟨j, hj, hm⟩ := z4 u hu v hv i hi
    have z5 : i ≠ j := by
      intro h
      subst j
      omega
    have z3 : z0 j < z0 i := by
      rcases lt_trichotomy (z0 j) (z0 i) with h | h | h
      · exact h
      · exact (z5 (z2 h).symm).elim
      · have he := htop j h
        omega
    refine ⟨j, hj, exchange v i j, hm, q3 (by omega) z3, ?_⟩
    intro k
    dsimp [exchange]
    omega
  · exact q7 z1
