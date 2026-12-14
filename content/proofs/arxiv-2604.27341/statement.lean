import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2604_27341

abbrev CoeffRing (K : Type*) [CommSemiring K] (p q : ℕ) := MvPolynomial (Fin p × Fin q) K

abbrev Columns (p q : ℕ) := Σ i : Fin p, Fin (if i.val = 0 then q - 1 else q)

noncomputable def genericPolynomial (K : Type*) [Field K] (p q : ℕ) (i : Fin p) :
    Polynomial (CoeffRing K p q) :=
  (if i.val = 0 then Polynomial.X ^ q else 0) +
    ∑ j : Fin q, Polynomial.monomial j.val (MvPolynomial.X (i, j))

noncomputable def coefficientMatrix (K : Type*) [Field K] (p q : ℕ) :
    Matrix (Fin (2 * q - 1)) (Columns p q) (CoeffRing K p q) :=
  fun j c => (Polynomial.X ^ c.2.val * genericPolynomial K p q c.1).coeff j.val

/-- Conjecture 4.2, equality of the generic elimination and maximal-minor ideals. -/
theorem main :
    ∀ (K : Type) [Field K], ∀ (p q : ℕ), 3 ≤ p → 1 ≤ q →
      Ideal.comap (Polynomial.C : CoeffRing K p q →+* Polynomial (CoeffRing K p q))
        (Ideal.span (Set.range (genericPolynomial K p q))) =
      Ideal.span {g | ∃ c : Fin (2 * q - 1) ↪ Columns p q,
        g = ((coefficientMatrix K p q).submatrix id c).det} := by
  sorry

end OMA.S_arxiv_2604_27341
