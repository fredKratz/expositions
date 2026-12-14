import Mathlib

/-!
# Unipotent monodromy of a variation of polarized Hodge structure with flat Hodge filtration is trivial
Source: https://mathoverflow.net/questions/207078

Setting.  A variation of polarized Hodge structure (weight `k`) on the punctured disc is pulled back
to the upper half plane (the universal cover).  Trivialising the flat bundle there, every fibre is
the same finite dimensional complex vector space `V`, with
* a real structure `c` (an antilinear involution),
* a flat bilinear form `Q`,
* at each point `z` of the upper half plane a polarized Hodge decomposition `V = ⊕ H z p`
  (the summand `H z p` is the space `H^{p, k-p}` of the Hodge structure at `z`),
* the monodromy `T`, a real (`T c = c T`) automorphism of `V` preserving `Q`; the deck
  transformation `z ↦ z + 1` acts on the Hodge filtration through `T`, i.e. `F^p_{z+1} = T F^p_z`.
The Hodge bundles are `F^p_z = ⊕_{a ≥ p} H z a`.  The hypothesis "the connection preserves the Hodge
filtration" says that each `F^p` is a flat subbundle; in the flat trivialisation this means that the
subspace `F^p_z ⊆ V` does not depend on `z`.

Claim.  If the monodromy `T` is unipotent, then `T = 1`.  (This is exactly the asker's question.
Proof idea: `T` preserves each `H^{p,q} = F^p ∩ conj F^q`, on which `i^{p-q} Q(u, conj v)` is a
positive definite Hermitian form preserved by `T`; a unitary unipotent map is the identity.)
-/

namespace OMA.S_mo_207078

/-- The Hodge filtration `F^p = ⊕_{a ≥ p} H^{a, k-a}` attached to a family of subspaces `H`. -/
def Fil {V : Type*} [AddCommGroup V] [Module ℂ V] (H : ℤ → Submodule ℂ V) (p : ℤ) :
    Submodule ℂ V :=
  ⨆ a ∈ Set.Ici p, H a

/-- `H p` is the space `H^{p, k-p}` of a Hodge decomposition of weight `k` of `V`, with real
structure `c` and polarization `Q`: direct sum decomposition, Hodge symmetry, Hodge-Riemann
orthogonality, `(-1)^k`-symmetry of `Q`, and positivity of `i^{p-q} Q(u, conj u)`. -/
def IsPolarizedHodge {V : Type*} [AddCommGroup V] [Module ℂ V] (k : ℤ)
    (c : V →ₛₗ[starRingEnd ℂ] V) (Q : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (H : ℤ → Submodule ℂ V) : Prop :=
  DirectSum.IsInternal H ∧
  (∀ p, ∀ v ∈ H p, c v ∈ H (k - p)) ∧
  (∀ p r, r ≠ k - p → ∀ u ∈ H p, ∀ v ∈ H r, Q u v = 0) ∧
  (∀ u v, Q u v = (-1) ^ k.natAbs * Q v u) ∧
  (∀ p, ∀ u ∈ H p, u ≠ 0 → 0 < (Complex.I ^ (2 * p - k) * Q u (c u)).re)

theorem main : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (k : ℤ)
    (c : V →ₛₗ[starRingEnd ℂ] V) (_ : ∀ v, c (c v) = v)
    (Q : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (T : V ≃ₗ[ℂ] V)
    (_ : ∀ v, T (c v) = c (T v)) (_ : ∀ u v, Q (T u) (T v) = Q u v)
    (_ : IsNilpotent ((T : V →ₗ[ℂ] V) - LinearMap.id))
    (H : ℂ → ℤ → Submodule ℂ V)
    (_ : ∀ z : ℂ, 0 < z.im → IsPolarizedHodge k c Q (H z))
    (_ : ∀ z w : ℂ, 0 < z.im → 0 < w.im → ∀ p, Fil (H z) p = Fil (H w) p)
    (_ : ∀ z : ℂ, 0 < z.im → ∀ p, Fil (H (z + 1)) p = (Fil (H z) p).map (T : V →ₗ[ℂ] V)),
    ∀ v, T v = v := by
  sorry

end OMA.S_mo_207078
