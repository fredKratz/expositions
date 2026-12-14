import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2303_10486

abbrev Poly (d : ℕ) (K : Type*) [Field K] := MvPolynomial (Fin d) K

noncomputable def term {d : ℕ} {K : Type*} [Field K] (a : Fin d → ℕ) : Poly d K :=
  ∏ i : Fin d, MvPolynomial.X i ^ a i

def lexLess {d : ℕ} (a b : Fin d → ℕ) : Prop :=
  ∃ i : Fin d, (∀ j < i, a j = b j) ∧ a i < b i

/-- A monomial ideal generated in one degree and upward closed for the lex order
in every fixed degree, with the first variable greatest. -/
def IsLexSegment {d : ℕ} {K : Type*} [Field K] (L : Ideal (Poly d K)) (δ : ℕ) : Prop :=
  L = Ideal.span {p | ∃ a : Fin d → ℕ, (∑ i, a i) = δ ∧ term a ∈ L ∧ p = term a} ∧
    ∀ a b : Fin d → ℕ, (∑ i, a i) = (∑ i, b i) → lexLess a b →
      term a ∈ L → term b ∈ L

/-- The core is the intersection of all reductions. -/
def core {R : Type*} [CommRing R] (I : Ideal R) : Ideal R :=
  sInf {J | J ≤ I ∧ ∃ r : ℕ, J * I ^ r = I ^ (r + 1)}

noncomputable def homogeneousMaximal (d : ℕ) (K : Type*) [Field K] : Ideal (Poly d K) :=
  Ideal.span (Set.range MvPolynomial.X)

/-- Conjecture 6.1 of `The Core of Monomial Ideals`. -/
theorem main : ∀ (d : ℕ) (K : Type) [Field K] [CharZero K]
    (L : Ideal (Poly d K)) (δ g : ℕ), 2 ≤ δ → 2 ≤ g →
    L.height = g → IsLexSegment L δ →
    core L = L * homogeneousMaximal d K ^ (d * (δ - 2) + g + 1 - δ) := by
  sorry

end OMA.S_arxiv_2303_10486
