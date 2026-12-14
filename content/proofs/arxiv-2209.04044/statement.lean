import Mathlib

namespace OMA.S_arxiv_2209_04044

abbrev CoeffRing (m : ℕ) := MvPolynomial (Fin (m + 1)) ℤ

noncomputable def indexedVariable (m : ℕ) (k : ℤ) : CoeffRing m :=
  if h : 0 ≤ k ∧ k.toNat ≤ m then
    MvPolynomial.X ⟨k.toNat, Nat.lt_succ_of_le h.2⟩
  else 0

noncomputable def coefficientD (m i : ℕ) : CoeffRing m :=
  let A : Matrix (Fin (m - 1)) (Fin (m - 1)) (Polynomial (CoeffRing m)) :=
    fun r c => Polynomial.C (indexedVariable m (2 * (c.val : ℤ) - (r.val : ℤ) + 1)) -
      (if r = c then Polynomial.X else 0)
  A.det.coeff i

noncomputable def coefficientH (m i j : ℕ) : CoeffRing m :=
  let B : Matrix (Fin m) (Fin m) (Polynomial (Polynomial (CoeffRing m))) :=
    fun r c =>
      let k : ℤ := 2 * (c.val : ℤ) - (r.val : ℤ) + 1
      let entry := Polynomial.C (indexedVariable m k) * Polynomial.X -
        Polynomial.C (indexedVariable m (k - 1))
      (if r = c then 1 else 0) - Polynomial.C entry * Polynomial.X
  (B.det.coeff (m - i)).coeff j

/-- Conjecture 9, radical membership for the explicit resultantal coefficients. -/
theorem main :
    ∀ (m i j : ℕ), i < m → j ≤ m - i →
      coefficientH m i j ∈ (Ideal.span (coefficientD m '' Set.Iic i)).radical := by
  sorry

end OMA.S_arxiv_2209_04044
