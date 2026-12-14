import OMAStatements.S_arxiv_2608_09183

open OMA.S_arxiv_2608_09183

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_09183.main := by
  classical
  intro n m b c hb hc h
  have factVal (d : ℕ) (hd : 2 ≤ d) (k : ℕ) :
      emultiplicity (Polynomial.cyclotomic d ℚ) (qFact k) = (k / d : ℕ) := by
    have hp := (Polynomial.cyclotomic.irreducible_rat (by omega : 0 < d)).prime
    unfold qFact
    rw [Finset.emultiplicity_prod hp]
    by_cases hdk : d ≤ k
    · rw [Finset.sum_eq_single d]
      · exact emultiplicity_pow_self_of_prime hp _
      · intro j _ hj
        rw [emultiplicity_pow hp, emultiplicity_eq_zero.mpr, mul_zero]
        exact fun dvd => hp.not_isUnit ((Polynomial.cyclotomic.isCoprime_rat (Ne.symm hj)).isUnit_of_dvd dvd)
      · simp [Finset.mem_Icc, hd, hdk]
    · rw [Nat.div_eq_of_lt (by omega : k < d)]
      push_cast
      apply Finset.sum_eq_zero
      intro j hj
      have hjd : d ≠ j := by have := (Finset.mem_Icc.mp hj).2; omega
      rw [emultiplicity_pow hp, emultiplicity_eq_zero.mpr, mul_zero]
      exact fun dvd => hp.not_isUnit ((Polynomial.cyclotomic.isCoprime_rat hjd).isUnit_of_dvd dvd)
  have denVal (d : ℕ) (hd : 2 ≤ d) (k : ℕ) (f : ℕ → ℕ) :
      emultiplicity (Polynomial.cyclotomic d ℚ) (denominator k f) =
        ((∑ i ∈ Finset.range k, f i * (i / d) : ℕ) : ℕ∞) := by
    have hp := (Polynomial.cyclotomic.irreducible_rat (by omega : 0 < d)).prime
    simp only [denominator, Finset.emultiplicity_prod hp, emultiplicity_pow hp, factVal d hd,
      Nat.cast_sum, Nat.cast_mul]
  have eqVal (d : ℕ) (hd : 2 ≤ d) :
      n / d + ∑ i ∈ Finset.range m, c i * (i / d) =
      m / d + ∑ i ∈ Finset.range n, b i * (i / d) := by
    have hv := congrArg (emultiplicity (Polynomial.cyclotomic d ℚ)) h
    have hp := (Polynomial.cyclotomic.irreducible_rat (by omega : 0 < d)).prime
    simp only [emultiplicity_mul hp, factVal d hd, denVal d hd] at hv
    exact_mod_cast hv
  have vanish (k d : ℕ) (hkd : k ≤ d) (f : ℕ → ℕ) :
      ∑ i ∈ Finset.range k, f i * (i / d) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_range.mp hi
    simp [Nat.div_eq_of_lt (by omega : i < d)]
  have hnm : n = m := by
    rcases lt_trichotomy n m with hlt | heq | hgt
    · have v := eqVal m hc.1
      rw [Nat.div_eq_of_lt hlt, Nat.div_self (by have := hc.1; omega),
        vanish m m le_rfl, vanish n m hlt.le] at v
      omega
    · exact heq
    · have v := eqVal n hb.1
      rw [Nat.div_eq_of_lt hgt, Nat.div_self (by have := hb.1; omega),
        vanish n n le_rfl, vanish m n hgt.le] at v
      omega
  subst m
  have hhigh (k : ℕ) (hk : 2 ≤ k) : b k = c k := by
    by_contra bad
    let s := (Finset.range n).filter fun j => 2 ≤ j ∧ b j ≠ c j
    have hkn : k < n := by
      by_contra! h'
      exact bad ((hb.2.2.1 k h').trans (hc.2.2.1 k h').symm)
    have hks : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkn, hk, bad⟩
    let j := s.max' ⟨k,hks⟩
    have hjs : j ∈ s := Finset.max'_mem _ _
    obtain ⟨hjn,hj2,hne⟩ := Finset.mem_filter.mp hjs
    have ve := eqVal j hj2
    have same : ∑ i ∈ (Finset.range n).erase j, c i * (i / j) =
        ∑ i ∈ (Finset.range n).erase j, b i * (i / j) := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hij,hin⟩ := Finset.mem_erase.mp hi
      by_cases hlt : i < j
      · simp [Nat.div_eq_of_lt hlt]
      · have v : b i = c i := by
          by_contra hdiff
          have his : i ∈ s := Finset.mem_filter.mpr ⟨hin, by omega, hdiff⟩
          have := Finset.le_max' s i his
          change i ≤ j at this
          omega
        rw [v]
    rw [← Finset.sum_erase_add _ _ hjn, ← Finset.sum_erase_add _ (fun i => b i * (i / j)) hjn,
      same, Nat.div_self (by omega : 0 < j), Nat.mul_one, Nat.mul_one] at ve
    omega
  have hone : b 1 = c 1 := by
    have hmem : 1 ∈ Finset.range n := Finset.mem_range.mpr (by have := hb.1; omega)
    have H := hb.2.2.2.trans hc.2.2.2.symm
    have hs : ∑ i ∈ (Finset.range n).erase 1, i * b i =
        ∑ i ∈ (Finset.range n).erase 1, i * c i := by
      apply Finset.sum_congr rfl
      intro i hi
      have := (Finset.mem_erase.mp hi).1
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simp
      · rw [hhigh i (by omega)]
    rw [← Finset.sum_erase_add _ (fun i => i * b i) hmem,
      ← Finset.sum_erase_add _ (fun i => i * c i) hmem, hs] at H
    simpa using H
  have hbc : b = c := by
    funext k
    rcases k with _ | _ | k
    · exact hb.2.1.trans hc.2.1.symm
    · exact hone
    · exact hhigh _ (by omega)
  subst c
  exact ⟨⟨Homeomorph.refl _⟩, ⟨Homeomorph.refl _⟩⟩
