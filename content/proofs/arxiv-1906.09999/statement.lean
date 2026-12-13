import Mathlib

/-!
Baňas, Röckner, and Wilke, arXiv:1906.09999, Lemma 4.4, equation (44).
The v6 notice leaves this estimate open for the original consistent-mass
P1 method.

We use nodal coordinates for the conforming P1 space on a triangulation
of a bounded convex domain. Local gradients are determined by the vertex
differences. The simplex mass bilinear form is the exact L² pairing of the
two affine interpolants; the stiffness form is their gradient pairing.
The vector z represents −Δ_h v, with Δ_h defined by (43).

The inequality concerns one mesh at a time. Nondegenerate conforming
finite meshes admit quasi-uniform refinement families, and the simplicial
Gram determinants impose nondegeneracy. The domain is the interior of
the union of the closed simplices.
-/

open scoped BigOperators RealInnerProductSpace
open Set

namespace OMA.S_arxiv_1906_09999

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {d n m : ℕ}

structure Mesh (V : Type u) (d n m : ℕ) where
  point : Fin n → V
  vertex : Fin m → Fin (d + 1) → Fin n

namespace Mesh

variable (T : Mesh V d n m)

def vertices (t : Fin m) : Finset (Fin n) :=
  Finset.univ.image (T.vertex t)

def simplex (t : Fin m) : Set V :=
  convexHull ℝ (T.point '' (T.vertices t : Set (Fin n)))

def region : Set V := ⋃ t, T.simplex t

def edge (t : Fin m) (j : Fin d) : V :=
  T.point (T.vertex t j.succ) - T.point (T.vertex t 0)

noncomputable def gram (t : Fin m) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => ⟪T.edge t i, T.edge t j⟫

def Conforming : Prop :=
  Function.Injective T.point ∧
  (∀ i : Fin n, ∃ t, i ∈ T.vertices t) ∧
  (∀ t, 0 < (T.gram t).det) ∧
  Function.Injective T.vertices ∧
  (∀ s t, T.simplex s ∩ T.simplex t =
    convexHull ℝ (T.point '' ((T.vertices s ∩ T.vertices t : Finset (Fin n)) : Set (Fin n)))) ∧
  Convex ℝ T.region ∧ (interior T.region).Nonempty

def ZeroBoundary (v : Fin n → ℝ) : Prop :=
  ∀ i, T.point i ∉ interior T.region → v i = 0

def HasGradients (v : Fin n → ℝ) (g : Fin m → V) : Prop :=
  ∀ t j, ⟪g t, T.edge t j⟫ = v (T.vertex t j.succ) - v (T.vertex t 0)

noncomputable def cellVolume (t : Fin m) : ℝ :=
  Real.sqrt (T.gram t).det / d.factorial

noncomputable def mass (v w : Fin n → ℝ) : ℝ :=
  ∑ t, T.cellVolume t / ((d + 1 : ℝ) * (d + 2)) *
    ((∑ i, v (T.vertex t i)) * (∑ i, w (T.vertex t i)) +
      ∑ i, v (T.vertex t i) * w (T.vertex t i))

noncomputable def stiffness (g h : Fin m → V) : ℝ :=
  ∑ t, T.cellVolume t * ⟪g t, h t⟫

noncomputable def pairing (ε : ℝ) (g h : Fin m → V) : ℝ :=
  ∑ t, T.cellVolume t * ⟪g t, h t⟫ / Real.sqrt (⟪g t, g t⟫ + ε ^ 2)

end Mesh

theorem main : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (d n m : ℕ), 1 ≤ d → Module.finrank ℝ V = d →
    ∀ T : Mesh V d n m, T.Conforming →
    ∀ (v z : Fin n → ℝ) (g h : Fin m → V) (ε : ℝ), 0 < ε →
      T.ZeroBoundary v → T.ZeroBoundary z →
      T.HasGradients v g → T.HasGradients z h →
      (∀ (w : Fin n → ℝ) (k : Fin m → V),
        T.ZeroBoundary w → T.HasGradients w k → T.mass z w = T.stiffness g k) →
      0 ≤ T.pairing ε g h := by
  sorry

end OMA.S_arxiv_1906_09999
