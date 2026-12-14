import OMAStatements.S_arxiv_2601_16944

open MvPolynomial OMA.S_arxiv_2601_16944

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_16944.main := by
  intro p _ _ _ K _ _ α _ j
  ext i
  rw [Polynomial.coeff_reflect]
  by_cases hi : i ≤ hasseDegree p j
  · simp [Polynomial.revAt_le hi, partialHasse, Polynomial.coeff_monomial, hi, entryCoeff, Nat.sub_sub_self hi]
    congr 1
    rw [← coeff_rename_mapDomain _ (Equiv.swap (1 : Fin 3) 2).injective, map_pow]
    congr 2
    · simp [monomialExponents, Finsupp.mapDomain_add, Equiv.swap_apply_of_ne_of_ne, -Finsupp.single_tsub]; ac_rfl
    · simp [homogeneousQuintic, Equiv.swap_apply_of_ne_of_ne]; ring
  · rw [Polynomial.revAt_eq_self_of_lt (Nat.lt_of_not_ge hi)]
