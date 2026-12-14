import Mathlib

/-!
# (σ, τ)-Derivations of Number Rings with Coding Theory Applications

Source: https://arxiv.org/abs/2412.03500 (Praveen Manju and Rajendra Kumar Sharma),
Conjectures 3.12 and 3.13 of Subsection 3.2.
Credit: @marcusbuffett

Setting of Subsection 3.2: `p` is an odd prime, `K = ℚ(ζ)` is the `p`-th cyclotomic field,
`O_K = ℤ[ζ]` has the integral basis `1, ζ, …, ζ^(p-2)`, and `σ`, `τ` are two different
non-zero ring endomorphisms of `O_K`. (A non-zero ring endomorphism of the domain `O_K` sends
`1` to a non-zero idempotent, hence to `1`, so these are exactly the unital ring endomorphisms
`O_K →+* O_K` used below.)

Definition 2.2 of the paper: a `(σ, τ)`-derivation is a `ℤ`-linear map `D : O_K → O_K` with
`D(αβ) = D(α) τ(β) + σ(α) D(β)`; it is inner if there is `β ∈ O_K` with
`D(α) = β τ(α) - σ(α) β` for all `α`.

Conjecture 3.12: writing `β = ∑ b_j ζ^j` and `β (τ - σ)(ζ) = ∑_i (∑_j a_ij b_j) ζ^i`, the
`(p-1) × (p-1)` integer matrix `A = [a_ij]` has determinant `p`. Equivalently `a_ij` is the
coefficient of `ζ^i` in `(τ(ζ) - σ(ζ)) ζ^j`.

Conjecture 3.13: with `D(ζ) = ∑ c_i ζ^i` and `C = (c_0, …, c_(p-2))`, the `(σ, τ)`-derivation
`D` is inner if and only if `(1/p) Adj(A) C ∈ ℤ^(p-1)`; in particular (i) if `p` divides every
`c_i` then `D` is inner, and (ii) `O_K` has non-inner `(σ, τ)`-derivations
(`Out_(σ,τ)(O_K) ≠ 0`).

The field `K` is taken to be any `p`-th cyclotomic extension of `ℚ`, `ζ ∈ O_K` any primitive
`p`-th root of unity, and the integral basis `1, ζ, …, ζ^(p-2)` is the `ℤ`-basis `b` of `𝓞 K`
with `b i = ζ ^ i`; the statement also asserts that this basis exists.
-/

open NumberField Matrix

namespace OMA.S_arxiv_2412_03500

/-- A `(σ, τ)`-derivation of a ring `R` (Definition 2.2): a `ℤ`-linear map `D` with
`D (a * b) = D a * τ b + σ a * D b`. -/
def IsSigmaTauDerivation {R : Type} [CommRing R] (σ τ : R →+* R) (D : R →ₗ[ℤ] R) : Prop :=
  ∀ a b : R, D (a * b) = D a * τ b + σ a * D b

/-- An inner `(σ, τ)`-derivation (Definition 2.2): `D a = β * τ a - σ a * β` for a fixed `β`. -/
def IsInnerSigmaTau {R : Type} [CommRing R] (σ τ : R →+* R) (D : R →ₗ[ℤ] R) : Prop :=
  ∃ β : R, ∀ a : R, D a = β * τ a - σ a * β

theorem main :
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
      (ζ : 𝓞 K), IsPrimitiveRoot ζ p →
      (∃ b : Module.Basis (Fin (p - 1)) ℤ (𝓞 K), ∀ i, b i = ζ ^ (i : ℕ)) ∧
      ∀ (b : Module.Basis (Fin (p - 1)) ℤ (𝓞 K)), (∀ i, b i = ζ ^ (i : ℕ)) →
      ∀ σ τ : 𝓞 K →+* 𝓞 K, σ ≠ τ →
        let A : Matrix (Fin (p - 1)) (Fin (p - 1)) ℤ :=
          fun i j => b.repr ((τ ζ - σ ζ) * ζ ^ (j : ℕ)) i
        -- Conjecture 3.12
        A.det = (p : ℤ) ∧
        -- Conjecture 3.13, main equivalence
        (∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
          (IsInnerSigmaTau σ τ D ↔
            ∀ i, (p : ℤ) ∣ (A.adjugate *ᵥ (fun j => b.repr (D ζ) j)) i)) ∧
        -- Conjecture 3.13 (i)
        (∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
          (∀ i, (p : ℤ) ∣ b.repr (D ζ) i) → IsInnerSigmaTau σ τ D) ∧
        -- Conjecture 3.13 (ii)
        (∃ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D ∧ ¬ IsInnerSigmaTau σ τ D) := by
  sorry

end OMA.S_arxiv_2412_03500
