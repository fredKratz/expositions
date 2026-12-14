import Mathlib

/-!
# Images of simple derivations are not Mathieu-Zhao spaces (arXiv:2203.05783)

Source: https://arxiv.org/abs/2203.05783
Credit: Sudharsan Rajendiran

Conjecture 1.1 of the paper (abstract: we conjecture that the images of simple derivations in
dimension greater than one are not Mathieu-Zhao spaces): if `D` is a simple derivation of the
polynomial algebra `K[x₁, …, xₙ]` over a field `K` of characteristic zero and `n ≥ 2`, then
`Im D` is not a Mathieu-Zhao space. The paper proves this only for simple Shamsuddin
derivations and some derivations in dimension three; we state the open conjecture.

Conventions (as in the paper): a `K`-derivation `D` is simple if the only `D`-stable ideals
(`D(I) ⊆ I`) are `0` and the whole ring. A `K`-subspace `M` of `R` is a Mathieu-Zhao space if
for all `a, b ∈ R` with `a ^ m ∈ M` for all `m ≥ 1`, one has `b * a ^ m ∈ M` for all large `m`.
-/

namespace OMA.S_arxiv_2203_05783

/-- `D` is simple: the only `D`-stable ideals are `⊥` and `⊤`. -/
def IsSimpleDerivation {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (D : Derivation K A A) : Prop :=
  ∀ I : Ideal A, (∀ f ∈ I, D f ∈ I) → I = ⊥ ∨ I = ⊤

/-- `M` is a Mathieu-Zhao space of the commutative `K`-algebra `A`. -/
def IsMathieuZhao {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (M : Submodule K A) : Prop :=
  ∀ a b : A, (∀ m : ℕ, 1 ≤ m → a ^ m ∈ M) → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → b * a ^ m ∈ M

theorem main :
    ∀ (K : Type) [Field K] [CharZero K] (n : ℕ), 2 ≤ n →
      ∀ D : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K),
        IsSimpleDerivation D →
          ¬ IsMathieuZhao (LinearMap.range (D : MvPolynomial (Fin n) K →ₗ[K] MvPolynomial (Fin n) K)) := by
  sorry

end OMA.S_arxiv_2203_05783
