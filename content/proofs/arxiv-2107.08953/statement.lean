import Mathlib

/-!
# Minor-minimal intrinsically type I spherical 3-linked graphs

Burkhart, Castillo, Doane, Foisy and Negron, Conjecture 3.2,
https://arxiv.org/html/2107.08953#S3.SS1.

The two circle pieces are subsets of the drawing and the zero-sphere piece
is a pair of drawn vertices. A splitting circle must leave each whole piece
on one side and have a piece on each side.
-/

namespace OMA.S_arxiv_2107_08953

open scoped unitInterval

abbrev Sphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

abbrev Edge {n : ℕ} (G : SimpleGraph (Fin n)) :=
  {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}

def edgeInterior (f : I → Sphere 2) : Set (Sphere 2) :=
  f '' {t | t ≠ 0 ∧ t ≠ 1}

/-- Edges are simple arcs with disjoint interiors, meeting vertices at their endpoints. -/
structure SphericalDrawing {n : ℕ} (G : SimpleGraph (Fin n)) where
  vertex : Fin n → Sphere 2
  arc : Edge G → I → Sphere 2
  vertex_injective : Function.Injective vertex
  arc_continuous : ∀ e, Continuous (arc e)
  arc_injective : ∀ e, Function.Injective (arc e)
  arc_start : ∀ e, arc e 0 = vertex e.val.1
  arc_end : ∀ e, arc e 1 = vertex e.val.2
  interior_avoids_vertices : ∀ e, Disjoint (edgeInterior (arc e)) (Set.range vertex)
  interiors_disjoint : Pairwise fun e f => Disjoint (edgeInterior (arc e)) (edgeInterior (arc f))

def SphericalDrawing.carrier {n : ℕ} {G : SimpleGraph (Fin n)}
    (D : SphericalDrawing G) : Set (Sphere 2) :=
  Set.range D.vertex ∪ ⋃ e, edgeInterior (D.arc e)

def IsCircle (C : Set (Sphere 2)) : Prop :=
  ∃ f : Sphere 1 → Sphere 2, Continuous f ∧ Function.Injective f ∧ Set.range f = C

def IsSplit (P : Fin 3 → Set (Sphere 2)) : Prop :=
  ∃ (C U V : Set (Sphere 2)), IsCircle C ∧ IsOpen U ∧ IsOpen V ∧
    IsConnected U ∧ IsConnected V ∧ Disjoint U V ∧ U ∪ V = Cᶜ ∧
    (∀ i, P i ⊆ U ∨ P i ⊆ V) ∧ (∃ i, P i ⊆ U) ∧ (∃ i, P i ⊆ V)

def HasTypeILink {n : ℕ} {G : SimpleGraph (Fin n)} (D : SphericalDrawing G) : Prop :=
  ∃ (P : Fin 3 → Set (Sphere 2)) (a b : Fin n), a ≠ b ∧
    IsCircle (P 0) ∧ IsCircle (P 1) ∧ P 2 = {D.vertex a, D.vertex b} ∧
    (∀ i, P i ⊆ D.carrier) ∧ Pairwise (fun i j => Disjoint (P i) (P j)) ∧ ¬ IsSplit P

def IntrinsicallyTypeILinked {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  Nonempty (SphericalDrawing G) ∧ ∀ D : SphericalDrawing G, HasTypeILink D

/-- A minor model assigns a connected branch set to each vertex of the minor. -/
def IsMinor {m n : ℕ} (H : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ branch : Fin m → Set (Fin n),
    (∀ i, (G.induce (branch i)).Connected) ∧
    Pairwise (fun i j => Disjoint (branch i) (branch j)) ∧
    ∀ i j, H.Adj i j → ∃ x ∈ branch i, ∃ y ∈ branch j, G.Adj x y

def IsMinorMinimalTypeI {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  IntrinsicallyTypeILinked G ∧
    ∀ (m : ℕ) (H : SimpleGraph (Fin m)), IsMinor H G →
      IntrinsicallyTypeILinked H → Nonempty (H ≃g G)

abbrev K4 := SimpleGraph.completeGraph (Fin 4)
abbrev K32 := completeBipartiteGraph (Fin 3) (Fin 2)

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    IsMinorMinimalTypeI G ↔
      Nonempty (G ≃g K4.sum K4) ∨
      Nonempty (G ≃g K32.sum K32) ∨
      Nonempty (G ≃g K4.sum K32) := by
  sorry

end OMA.S_arxiv_2107_08953
