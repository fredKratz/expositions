import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Infinitesimal Ricci-flat deformations at ALE orbifold points

Source: https://mathoverflow.net/questions/409278
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The question asks whether a decaying transverse traceless tensor in the
Lichnerowicz kernel vanishes at every singular point of a hyperkähler ALE
four-orbifold. The metric, quaternionic structures and tensor are given
by their smooth lifts to uniformizing charts, including the ALE end.
-/

namespace OMA.S_mo_409278

open Matrix
open scoped BigOperators ContDiff

abbrev Idx := Fin 4
abbrev V := Idx → ℝ
abbrev Mat := Matrix Idx Idx ℝ
abbrev Field₂ := V → Mat

noncomputable def radius (x : V) : ℝ := Real.sqrt (dotProduct x x)

noncomputable def coordinateDerivative (f : V → ℝ) (x : V) (i : Idx) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- The Levi-Civita connection in a smooth chart. -/
noncomputable def christoffel (g gInv : Field₂) (x : V) (a b c : Idx) : ℝ :=
  (1 / 2) * ∑ d, gInv x a d *
    (coordinateDerivative (fun y => g y d c) x b + coordinateDerivative (fun y => g y d b) x c -
      coordinateDerivative (fun y => g y b c) x d)

noncomputable def nabla (g gInv h : Field₂) (x : V) (a b c : Idx) : ℝ :=
  coordinateDerivative (fun y => h y b c) x a -
    ∑ d, (christoffel g gInv x d a b * h x d c + christoffel g gInv x d a c * h x b d)

noncomputable def nabla₂ (g gInv h : Field₂) (x : V) (a b c d : Idx) : ℝ :=
  coordinateDerivative (fun y => nabla g gInv h y b c d) x a -
    ∑ e, (christoffel g gInv x e a b * nabla g gInv h x e c d +
      christoffel g gInv x e a c * nabla g gInv h x b e d +
      christoffel g gInv x e a d * nabla g gInv h x b c e)

/-- Covariant curvature with the convention that R(X,Y)Z on the unit
sphere is ⟨Y,Z⟩X − ⟨X,Z⟩Y. -/
noncomputable def curvature (g gInv : Field₂) (x : V) (a b c d : Idx) : ℝ :=
  ∑ e, g x a e *
    (coordinateDerivative (fun y => christoffel g gInv y e d b) x c -
      coordinateDerivative (fun y => christoffel g gInv y e c b) x d +
      ∑ f, (christoffel g gInv x e c f * christoffel g gInv x f d b -
        christoffel g gInv x e d f * christoffel g gInv x f c b))

noncomputable def IsKernelTensor (g gInv h : Field₂) (x : V) : Prop :=
  (∑ a, ∑ b, gInv x a b * h x a b) = 0 ∧
  (∀ c, (∑ a, ∑ b, gInv x a b * nabla g gInv h x a b c) = 0) ∧
  ∀ c d, (∑ a, ∑ b, gInv x a b * nabla₂ g gInv h x a b c d) +
    2 * (∑ a, ∑ b, curvature g gInv x c a d b * (gInv x * h x * gInv x) a b) = 0

def PullsBack (s t : Mat) (L : V →L[ℝ] V) : Prop :=
  ∀ u v, dotProduct u (s *ᵥ v) = dotProduct (L u) (t *ᵥ L v)

/-- An orbifold chart together with the lifts of the relevant tensor fields.
The local finite orthogonal group acts freely away from the origin. -/
structure Chart (M : Type) [TopologicalSpace M] where
  domain : Set V
  isOpen : IsOpen domain
  project : V → M
  continuousProject : ContinuousOn project domain
  openProject : IsOpenMap (fun x : domain => project x)
  group : Subgroup Matˣ
  finiteGroup : Finite group
  orthogonal : ∀ A : group, (A.val.val : Mat)ᵀ * A.val.val = 1
  invariantDomain : ∀ (A : group) x, x ∈ domain → A.val.val *ᵥ x ∈ domain
  orbitFibres : ∀ x ∈ domain, ∀ y ∈ domain,
    project x = project y ↔ ∃ A : group, A.val.val *ᵥ x = y
  freeAwayFromZero : ∀ (A : group) x, x ≠ 0 → A.val.val *ᵥ x = x → A = 1
  metric : Field₂
  inverseMetric : Field₂
  deformation : Field₂
  J : Fin 3 → Field₂

noncomputable def IsSmoothHyperkahlerTensor {M : Type} [TopologicalSpace M]
    (C : Chart M) : Prop :=
  (∀ a b, ContDiffOn ℝ ∞ (fun x => C.metric x a b) C.domain ∧
    ContDiffOn ℝ ∞ (fun x => C.inverseMetric x a b) C.domain ∧
    ContDiffOn ℝ ∞ (fun x => C.deformation x a b) C.domain ∧
    ∀ k, ContDiffOn ℝ ∞ (fun x => C.J k x a b) C.domain) ∧
  ∀ x ∈ C.domain,
    (C.metric x)ᵀ = C.metric x ∧ C.metric x * C.inverseMetric x = 1 ∧
    (∀ v : V, v ≠ 0 → 0 < dotProduct v (C.metric x *ᵥ v)) ∧
    (C.deformation x)ᵀ = C.deformation x ∧
    C.J 0 x * C.J 1 x = C.J 2 x ∧
    (∀ k,
      C.J k x * C.J k x = -1 ∧ (C.J k x)ᵀ * C.metric x * C.J k x = C.metric x ∧
      ∀ a b c, coordinateDerivative (fun y => C.J k y a b) x c +
        (∑ d, (christoffel C.metric C.inverseMetric x a c d * C.J k x d b -
          C.J k x a d * christoffel C.metric C.inverseMetric x d c b)) = 0) ∧
    IsKernelTensor C.metric C.inverseMetric C.deformation x

/-- Smooth local changes of lifts intertwine all tensors on chart overlaps. -/
noncomputable def Compatible {M : Type} [TopologicalSpace M] (C D : Chart M) : Prop :=
  ∀ x ∈ C.domain, ∀ y ∈ D.domain, C.project x = D.project y →
    ∃ e : OpenPartialHomeomorph V V,
      x ∈ e.source ∧ e x = y ∧ e.source ⊆ C.domain ∧ e.target ⊆ D.domain ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ z ∈ e.source, C.project z = D.project (e z) ∧
        PullsBack (C.metric z) (D.metric (e z)) (fderiv ℝ e z) ∧
        PullsBack (C.deformation z) (D.deformation (e z)) (fderiv ℝ e z) ∧
        ∀ k v, fderiv ℝ e z (C.J k z *ᵥ v) = D.J k (e z) *ᵥ fderiv ℝ e z v

/-- The end covers the complement of a compact set. Its metric approaches
the Euclidean metric at positive order and the deformation decays. -/
noncomputable def IsALEEnd {M : Type} [TopologicalSpace M] (C : Chart M) : Prop :=
  ∃ (R η ε : ℝ), 0 < R ∧ 0 < η ∧ 0 < ε ∧
    C.domain = {x | R < radius x} ∧ IsCompact (C.project '' C.domain)ᶜ ∧
    (∀ (k : ℕ) (i j : Idx), ∃ K : ℝ, 0 < K ∧ ∀ x ∈ C.domain,
      ‖iteratedFDeriv ℝ k (fun y => C.metric y i j - (1 : Mat) i j) x‖ ≤
        K * (radius x) ^ (-η - k)) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ C.domain, ∀ i j, |C.deformation x i j| ≤ K * (radius x) ^ (-ε)

theorem main :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ConnectedSpace M] (atlas : Set (Chart M)),
      (∀ p : M, ∃ C ∈ atlas, p ∈ C.project '' C.domain) →
      (∀ C ∈ atlas, IsSmoothHyperkahlerTensor C) →
      (∀ C ∈ atlas, ∀ D ∈ atlas, Compatible C D) →
      (∃ C ∈ atlas, IsALEEnd C) →
      ∀ C ∈ atlas, 0 ∈ C.domain → Nontrivial C.group → C.deformation 0 = 0 := by
  sorry

end OMA.S_mo_409278
