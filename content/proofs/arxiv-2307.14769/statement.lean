import Mathlib

/-!
# Rigidity of nonconvex polyhedra with respect to edge lengths and dihedral angles

Conjecture 2 of Yunhi Cho and Seonhwa Kim, on nonconvex spherical polygons.
Source: https://arxiv.org/abs/2307.14769
-/

namespace OMA.S_arxiv_2307_14769

abbrev Vec3 := ℝ × ℝ × ℝ

def dot (u v : Vec3) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def cross (u v : Vec3) : Vec3 :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
    u.2.2 * v.1 - u.1 * v.2.2, u.1 * v.2.1 - u.2.1 * v.1)

def scale (t : ℝ) (u : Vec3) : Vec3 := (t * u.1, t * u.2.1, t * u.2.2)

def nextIndex {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- A spherical polygon with sides the shorter great-circle arcs. A positive sine
means that the side has length strictly between zero and π. The directed unit
normal is the cross product of the endpoints normalized by this sine. -/
structure SphericalPolygon (n : ℕ) where
  vertex : Fin n → Vec3
  normal : Fin n → Vec3
  edgeSine : Fin n → ℝ
  vertex_unit : ∀ i, dot (vertex i) (vertex i) = 1
  normal_unit : ∀ i, dot (normal i) (normal i) = 1
  sine_pos : ∀ i, 0 < edgeSine i
  cross_eq : ∀ i, cross (vertex i) (vertex (nextIndex i)) = scale (edgeSine i) (normal i)
  distinct_great_circles : ∀ i j, i ≠ j → |dot (normal i) (normal j)| < 1

/-- Cosine determines the length of the shorter arc. -/
def lengthCos {n : ℕ} (P : SphericalPolygon n) (i : Fin n) : ℝ :=
  dot (P.vertex i) (P.vertex (nextIndex i))

/-- Cosine and signed sine of the turn from one directed side to the next.
Together they determine the interior angle on the chosen side, including reflex angles. -/
def turn {n : ℕ} (P : SphericalPolygon n) (i : Fin n) : ℝ × ℝ :=
  (dot (P.normal i) (P.normal (nextIndex i)),
    dot (P.vertex (nextIndex i)) (cross (P.normal i) (P.normal (nextIndex i))))

def adjacent {n : ℕ} (i j : Fin n) : Prop := nextIndex i = j ∨ nextIndex j = i

/-- Equality of the Gram matrices after a reindexing of the polygon cycle
is congruence by an isometry of the sphere. -/
def Congruent {n : ℕ} (P Q : SphericalPolygon n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n),
    (∀ i j, adjacent i j ↔ adjacent (σ i) (σ j)) ∧
    ∀ i j, dot (P.vertex i) (P.vertex j) = dot (Q.vertex (σ i)) (Q.vertex (σ j))

theorem main :
    ∀ (n : ℕ), 3 ≤ n →
      ∀ (P Q : SphericalPolygon n) (given : Finset (Fin n)), given.card = n - 3 →
        (∀ i ∈ given, lengthCos P i = lengthCos Q i) →
        (∀ i, turn P i = turn Q i) →
        Congruent P Q := by
  sorry

end OMA.S_arxiv_2307_14769
