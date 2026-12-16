import Mathlib

/-!
# A261952: Equilateral triangle growth alternating V-V (odd) and S-S (even)

Source: https://oeis.org/A261952 (conjectures by Colin Barker, Sep 10 2015)

Entry (offset 0):
Start with a single equilateral triangle for n=0; for the odd n-th generation add a triangle
at each expandable vertex of the triangles of the (n-1)-th generation (this is the "vertex to
vertex" version); for the even n-th generation use the "side to side" version; a(n) is the
number of triangles added in the n-th generation.
Data: 1, 3, 9, 18, 18, 24, 27, 33, 36, 42, 45, 51, 54, ...
Comments:
See a comment on V-V and V-S at A249246.
Overlap rules (from the family comments in A261950/A261951/A261956/A261957 and illustration
a261952.pdf): overlap within the same generation is allowed (duplicate copies at the same
position are counted once as a set), while interior overlap with triangles of earlier
generations is prohibited.

Formalization notes:
* We work in the triangular-lattice basis e1 = (1, 0), e2 = (1/2, sqrt(3)/2) of R^2, where the
  linear bijection (u, v) |-> (u + v/2, v * sqrt(3)/2) maps lattice-aligned equilateral
  triangles of side length 2 to:
  - upward triangle `⟨true, x, y⟩` with vertices (x, y), (x+2, y), (x, y+2) and open interior
    `{ (u, v) | x < u ∧ y < v ∧ u + v < x + y + 2 }`;
  - downward triangle `⟨false, x, y⟩` with vertices (x, y), (x-2, y), (x, y-2) and open interior
    `{ (u, v) | u < x ∧ v < y ∧ x + y - 2 < u + v }`.
* `expandVV` reflects a triangle through each of its three vertices (vertex-to-vertex expansion).
* `expandSS` reflects a triangle across each of its three sides (side-to-side expansion).
* Two triangles overlap iff their open interiors intersect in R^2.
* Starting from generation 0 = {⟨true, 0, 0⟩}, generation n >= 1 consists of all triangles
  obtained from generation n-1 by `expandVV` (for odd n) or `expandSS` (for even n) that do
  not overlap any triangle of generations 0, ..., n-1.
* Conjectures from Colin Barker, Sep 10 2015:
  - `a(n) = 3*(1-(-1)^n+6*n)/4` for `n > 3`;
  - `a(n) = a(n-1)+a(n-2)-a(n-3)` for `n > 6`;
  - `G.f.: (3*x^6-3*x^5-6*x^4+7*x^3+5*x^2+2*x+1) / ((x-1)^2*(x+1))`.
  Since the denominator `((x-1)^2*(x+1))` has constant term 1, the generating function identity
  is stated as `A(X) * ((X - 1)^2 * (X + 1)) = 3*X^6 - 3*X^5 - 6*X^4 + 7*X^3 + 5*X^2 + 2*X + 1`
  in `PowerSeries ℤ`.
-/

namespace OMA.S_oeis_a261952

open PowerSeries

/-- An equilateral triangle of side length 2 on the scaled triangular lattice.
`up = true` has vertices `(x, y)`, `(x + 2, y)`, `(x, y + 2)`;
`up = false` has vertices `(x, y)`, `(x - 2, y)`, `(x, y - 2)`. -/
structure Tri where
  up : Bool
  x : ℤ
  y : ℤ
  deriving DecidableEq

/-- Membership of a point `(u, v)` in the open interior of triangle `t`
in triangular-lattice coordinates. -/
def inOpen (t : Tri) (u v : ℝ) : Prop :=
  if t.up then
    (t.x : ℝ) < u ∧ (t.y : ℝ) < v ∧ u + v < (t.x : ℝ) + (t.y : ℝ) + 2
  else
    u < (t.x : ℝ) ∧ v < (t.y : ℝ) ∧ (t.x : ℝ) + (t.y : ℝ) - 2 < u + v

/-- Two triangles overlap iff their open interiors intersect. -/
def overlaps (t₁ t₂ : Tri) : Prop :=
  ∃ u v : ℝ, inOpen t₁ u v ∧ inOpen t₂ u v

/-- Vertex-to-vertex (V-V) expansion: reflections of `t` through its three vertices. -/
def expandVV (t : Tri) : Finset Tri :=
  if t.up then
    {⟨false, t.x, t.y⟩, ⟨false, t.x + 4, t.y⟩, ⟨false, t.x, t.y + 4⟩}
  else
    {⟨true, t.x, t.y⟩, ⟨true, t.x - 4, t.y⟩, ⟨true, t.x, t.y - 4⟩}

/-- Side-to-side (S-S) expansion: reflections of `t` across its three sides. -/
def expandSS (t : Tri) : Finset Tri :=
  if t.up then
    {⟨false, t.x + 2, t.y⟩, ⟨false, t.x, t.y + 2⟩, ⟨false, t.x + 2, t.y + 2⟩}
  else
    {⟨true, t.x - 2, t.y⟩, ⟨true, t.x, t.y - 2⟩, ⟨true, t.x - 2, t.y - 2⟩}

/-- `(gen n, occ n)`: triangles added in generation `n` and all triangles from generations `≤ n`. -/
noncomputable def state : ℕ → Finset Tri × Finset Tri
  | 0 => ({⟨true, 0, 0⟩}, {⟨true, 0, 0⟩})
  | n + 1 =>
    let p := state n
    let step := if n % 2 = 0 then expandVV else expandSS
    let cands := p.1.biUnion step
    let next := by
      classical
      exact cands.filter (fun t => ∀ s ∈ p.2, ¬ overlaps t s)
    (next, p.2 ∪ next)

/-- A261952(n): number of triangles added in the `n`-th generation. -/
noncomputable def a (n : ℕ) : ℕ :=
  (state n).1.card

/-- Colin Barker's closed form, recurrence, and generating function conjectures for A261952. -/
theorem main :
    (∀ n : ℕ, 3 < n → (a n : ℚ) = 3 * (1 - (-1 : ℚ) ^ n + 6 * (n : ℚ)) / 4) ∧
    (∀ n : ℕ, 6 < n → (a n : ℤ) = (a (n - 1) : ℤ) + (a (n - 2) : ℤ) - (a (n - 3) : ℤ)) ∧
    mk (fun n => (a n : ℤ)) * ((X - 1) ^ 2 * (X + 1)) =
      (3 * X ^ 6 - 3 * X ^ 5 - 6 * X ^ 4 + 7 * X ^ 3 + 5 * X ^ 2 + 2 * X + 1 : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a261952
