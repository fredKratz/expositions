import Mathlib

/-!
# Four-bounce billiard cycles in a triangular pyramid

Kochetkov and Pyatko, *Mathematical and physical billiard in pyramids*,
arXiv:2412.15611v1, Conjecture 4.1. The three orders of face reflections
are counted up to cyclic shift and reversal, as in Figure 1 and
Proposition 2.1. The dihedral angle between two faces is obtuse exactly
when their inward normals have positive dot product.
-/

namespace OMA.S_arxiv_2412_15611

open scoped BigOperators

abbrev Vec := Fin 3 → ℝ

/-- The four affine barycentric coordinates of a nondegenerate tetrahedron.
The faces are the zero sets of the coordinates. -/
structure Pyramid where
  normal : Fin 4 → Vec
  offset : Fin 4 → ℝ
  vertex : Fin 4 → Vec
  totalNormal : ∑ i, normal i = 0
  totalOffset : ∑ i, offset i = 1
  atVertex : ∀ i j, normal i ⬝ᵥ vertex j + offset i = if i = j then 1 else 0

def bary (P : Pyramid) (i : Fin 4) (x : Vec) : ℝ :=
  P.normal i ⬝ᵥ x + P.offset i

def orders : Fin 3 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3]]

def facePairs : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The incoming velocity at collision `i` is the velocity leaving collision
`i - 1`. Equal unit speeds and a positive inward-normal impulse express
specular reflection. Each collision is in the relative interior of its face. -/
def HasCycle (P : Pyramid) (o : Fin 3) : Prop :=
  ∃ (x v : Fin 4 → Vec) (time impulse : Fin 4 → ℝ),
    ∀ i, bary P (orders o i) (x i) = 0 ∧
      (∀ j ≠ orders o i, 0 < bary P j (x i)) ∧
      0 < time i ∧ x (i + 1) = x i + time i • v i ∧
      v i ⬝ᵥ v i = 1 ∧ 0 < impulse i ∧
      v i - v (i - 1) = impulse i • P.normal (orders o i)

/-- An order determines at most one four-bounce orbit, so the count is
the number of the three orders that admit an orbit. -/
noncomputable def cycleCount (P : Pyramid) : ℕ := by
  classical
  exact (Finset.univ.filter (HasCycle P)).card

noncomputable def obtuseCount (P : Pyramid) : ℕ := by
  classical
  exact (Finset.univ.filter fun e =>
    0 < P.normal (facePairs e).1 ⬝ᵥ P.normal (facePairs e).2).card

theorem main : ∀ P : Pyramid, cycleCount P ≤ 3 - obtuseCount P := by
  sorry

end OMA.S_arxiv_2412_15611
