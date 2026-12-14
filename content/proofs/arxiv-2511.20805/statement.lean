import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2511_20805

abbrev LatticePoint := ℤ × ℤ
abbrev PlanePoint := ℝ × ℝ

def toPlane (p : LatticePoint) : PlanePoint := (p.1, p.2)

def cross (u v : LatticePoint) : ℤ := u.1 * v.2 - u.2 * v.1

def polygon (P : Finset LatticePoint) : Set PlanePoint :=
  convexHull ℝ (toPlane '' (P : Set LatticePoint))

def Noncollinear (P : Finset LatticePoint) : Prop :=
  ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, cross (b - a) (c - a) ≠ 0

def FullLatticePolygon (P : Finset LatticePoint) : Prop :=
  Noncollinear P ∧ ∀ p : LatticePoint, p ∈ P ↔ toPlane p ∈ polygon P

noncomputable def interiorLatticePoints (P : Finset LatticePoint) : Finset LatticePoint := by
  classical
  exact P.filter fun p => toPlane p ∈ interior (polygon P)

def LatticeWidth (P : Finset LatticePoint) (w : ℕ) : Prop :=
  IsLeast {b : ℕ | ∃ v : LatticePoint, v ≠ 0 ∧
    ∀ p ∈ P, ∀ q ∈ P,
      v.1 * (p.1 - q.1) + v.2 * (p.2 - q.2) ≤ (b : ℤ)} w

def IsDoubleUpsilon (P : Finset LatticePoint) : Prop :=
  ∃ (origin u v : LatticePoint), (cross u v).natAbs = 1 ∧
    polygon P = convexHull ℝ {toPlane (origin - (2 : ℤ) • u - (2 : ℤ) • v),
      toPlane (origin + (2 : ℤ) • u), toPlane (origin + (2 : ℤ) • v)}

def ExpectedGonality (P : Finset LatticePoint) (d : ℕ) : Prop :=
  let I := interiorLatticePoints P
  (I = ∅ ∧ d = 1) ∨
    (I.Nonempty ∧ ¬ Noncollinear I ∧ d = 2) ∨
    (IsDoubleUpsilon P ∧ d = 3) ∨
    (Noncollinear I ∧ ¬ IsDoubleUpsilon P ∧
      ∃ w : ℕ, LatticeWidth I w ∧ d = w + 2)

def tropicalTerm (height : LatticePoint → ℝ) (p : LatticePoint) (x : PlanePoint) : ℝ :=
  height p + (p.1 : ℝ) * x.1 + (p.2 : ℝ) * x.2

noncomputable def active (P : Finset LatticePoint) (height : LatticePoint → ℝ)
    (x : PlanePoint) : Finset LatticePoint := by
  classical
  exact P.filter fun p => ∀ q ∈ P, tropicalTerm height p x ≤ tropicalTerm height q x

def Smooth (P : Finset LatticePoint) (height : LatticePoint → ℝ) : Prop :=
  ∀ x : PlanePoint, 3 ≤ (active P height x).card →
    ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, active P height x = {a, b, c} ∧
      (cross (b - a) (c - a)).natAbs = 1

noncomputable def vertices (P : Finset LatticePoint) (height : LatticePoint → ℝ) :
    Finset (Finset LatticePoint) := by
  classical
  exact (P.powersetCard 3).filter fun triangle => ∃ x, active P height x = triangle

abbrev Vertex (P : Finset LatticePoint) (height : LatticePoint → ℝ) :=
  {triangle // triangle ∈ vertices P height}

variable {P : Finset LatticePoint} {height : LatticePoint → ℝ}

noncomputable def location (v : Vertex P height) : PlanePoint := by
  classical
  exact Classical.choose (Finset.mem_filter.mp v.property).2

def LexLess (a b : PlanePoint) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- Two tropical vertices are joined when their dual triangles share an edge. -/
def BoundedEdge (pair : Vertex P height × Vertex P height) : Prop :=
  LexLess (location pair.1) (location pair.2) ∧
    (pair.1.val ∩ pair.2.val).card = 2

abbrev Edge (P : Finset LatticePoint) (height : LatticePoint → ℝ) :=
  {pair : Vertex P height × Vertex P height // BoundedEdge pair}

/-- Distance in units of the primitive integral tangent to the tropical edge. -/
noncomputable def edgeLength (e : Edge P height) : ℝ :=
  let common := e.val.1.val ∩ e.val.2.val
  let endpoints : Fin 2 ≃ {p // p ∈ common} :=
    (Fintype.equivFinOfCardEq (by simpa [common] using e.property.2)).symm
  let a := (endpoints 0).val
  let b := (endpoints 1).val
  let x := location e.val.1
  let y := location e.val.2
  max |x.1 - y.1| |x.2 - y.2| /
    max |(a.1 : ℝ) - (b.1 : ℝ)| |(a.2 : ℝ) - (b.2 : ℝ)|

abbrev CurvePoint (P : Finset LatticePoint) (height : LatticePoint → ℝ) :=
  Vertex P height ⊕ (Edge P height × Set.Ioo (0 : ℝ) 1)

noncomputable def pointOn (e : Edge P height) (t : Set.Icc (0 : ℝ) 1) :
    CurvePoint P height := by
  classical
  exact if ht : t.val ∈ Set.Ioo (0 : ℝ) 1 then Sum.inr (e, ⟨t.val, ht⟩)
    else Sum.inl (if t.val = 0 then e.val.1 else e.val.2)

def HasDirection (t : Set.Icc (0 : ℝ) 1) (forward : Bool) : Prop :=
  if forward then t.val < 1 else 0 < t.val

def parameterDistance (start finish : Set.Icc (0 : ℝ) 1) (forward : Bool) : ℝ :=
  if forward then finish.val - start.val else start.val - finish.val

def HasOutgoingSlope (f : CurvePoint P height → ℝ) (p : CurvePoint P height)
    (e : Edge P height) (forward : Bool) (slope : ℤ) : Prop :=
  (¬ (∃ t, pointOn e t = p ∧ HasDirection t forward) ∧ slope = 0) ∨
    ∃ t, pointOn e t = p ∧ HasDirection t forward ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ q : Set.Icc (0 : ℝ) 1,
        0 ≤ parameterDistance t q forward → parameterDistance t q forward < ε →
          f (pointOn e q) = f p + (slope : ℝ) * edgeLength e * parameterDistance t q forward

abbrev Divisor (P : Finset LatticePoint) (height : LatticePoint → ℝ) :=
  CurvePoint P height →₀ ℤ

/-- At every point, each existing half-edge has an integral slope on an initial interval. -/
def Principal (D : Divisor P height) : Prop := by
  classical
  exact ∃ f : CurvePoint P height → ℝ, ∀ p : CurvePoint P height,
    ∃ slopes : Edge P height × Bool → ℤ,
      (∀ direction, HasOutgoingSlope f p direction.1 direction.2 (slopes direction)) ∧
        D p = ∑ direction, slopes direction

def HasPositiveRank (D : Divisor P height) : Prop :=
  ∀ p : CurvePoint P height, ∃ E : Divisor P height,
    (∀ q, 0 ≤ E q) ∧ Principal (D - Finsupp.single p 1 - E)

def IsGonality (P : Finset LatticePoint) (height : LatticePoint → ℝ) (d : ℕ) : Prop :=
  IsLeast {r : ℕ | ∃ D : Divisor P height, (∀ p, 0 ≤ D p) ∧
    D.sum (fun _ a => a) = (r : ℤ) ∧ HasPositiveRank D} d

/-- Divisorial gonality equals expected gonality, Conjecture 1.1. -/
theorem main :
    ∀ (P : Finset LatticePoint) (height : LatticePoint → ℝ), FullLatticePolygon P →
      Smooth P height →
      ∃ d : ℕ, ExpectedGonality P d ∧ IsGonality P height d := by
  sorry

end OMA.S_arxiv_2511_20805
