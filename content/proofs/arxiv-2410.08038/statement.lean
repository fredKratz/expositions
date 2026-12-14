import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2410_08038

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℤ
abbrev Composition (n : ℕ) := Fin n → ℕ

/-- The monomial for a composition in weakly decreasing order. -/
noncomputable def baseMonomial {n : ℕ} (α : Composition n) : Poly n :=
  ∏ i : Fin n, MvPolynomial.X i ^ α i

/-- The defining Lascoux recurrence, with the divided difference written after
multiplication by its nonzero denominator. -/
def IsLascoux {n : ℕ} (L : Composition n → Poly n) : Prop :=
  (∀ α, Antitone α → L α = baseMonomial α) ∧
  ∀ (α : Composition n) (j k : Fin n), j.val + 1 = k.val → α j < α k →
    let s := Equiv.swap j k
    let f := MvPolynomial.X j * (1 - MvPolynomial.X k) * L (α ∘ s)
    (MvPolynomial.X j - MvPolynomial.X k) * L α = f - MvPolynomial.rename s f

noncomputable def initialProduct {n : ℕ} (i : ℕ) : Poly n :=
  ∏ j : Fin n, if j.val < i then MvPolynomial.X j else 1 - MvPolynomial.X j

def weight {n : ℕ} (α : Composition n) : ℕ :=
  ∑ j : Fin n, α j

/-- Conjecture 1.5 of Setiabrata and St. Dizier.
The sign of a coefficient for `β` is determined by the parity of
`weight β - (weight α + i)`. -/
theorem main : ∀ (n : ℕ) (L : Composition n → Poly n), IsLascoux L →
    ∀ (α : Composition n) (i : ℕ), 1 ≤ i → i ≤ n →
      ∃ (support : Finset (Composition n)) (c : Composition n → ℕ),
        initialProduct i * L α =
          ∑ β ∈ support, MvPolynomial.C ((-1 : ℤ) ^ (weight β + weight α + i) * c β) * L β := by
  sorry

end OMA.S_arxiv_2410_08038
