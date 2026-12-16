import Mathlib

/-!
# A261950: Equilateral triangle growth alternating S-V (odd) and V-V (even)

Source: https://oeis.org/A261950 (conjectures by Colin Barker, Sep 10 2015)

Entry (offset 0):
Start with a single equilateral triangle for n=0; for the odd n-th generation add a triangle
at each expandable vertex of the triangles of the (n-1)-th generation (this is the "side to
vertex" version); for the even n-th generation use the "vertex to vertex" version; a(n) is
the number of triangles added in the n-th generation.
Data: 1, 3, 9, 12, 30, 18, 45, 27, 66, 33, 81, 42, 102, 48, 117, 57, ...
Comments:
See a comment on V-V and V-S at A249246.
The overlap rules for the expansion are: (i) overlap within generation is allowed.
(ii) overlap of different generations is prohibited.
(Duplicate copies placed at the same position in the same generation are counted once as a set,
matching the illustration a261950_2.pdf and all listed terms.)

Formalization notes:
* We work in the triangular-lattice basis e1 = (1, 0), e2 = (1/2, sqrt(3)/2) of R^2, where the
  linear bijection (u, v) |-> (u + v/2, v * sqrt(3)/2) maps lattice-aligned equilateral
  triangles of side length 2 to:
  - upward triangle `⟨true, x, y⟩` with vertices (x, y), (x+2, y), (x, y+2) and open interior
    `{ (u, v) | x < u ∧ y < v ∧ u + v < x + y + 2 }`;
  - downward triangle `⟨false, x, y⟩` with vertices (x, y), (x-2, y), (x, y-2) and open interior
    `{ (u, v) | u < x ∧ v < y ∧ x + y - 2 < u + v }`.
* `expandSV` places a same-orientation triangle whose opposite side midpoint touches each of
  the three vertices of `t` (side-to-vertex expansion).
* `expandVV` reflects `t` through each of its three vertices (vertex-to-vertex expansion).
* Two triangles overlap iff their open interiors intersect in R^2.
* Starting from generation 0 = {⟨true, 0, 0⟩}, generation n >= 1 consists of all triangles
  obtained from generation n-1 by `expandSV` (for odd n) or `expandVV` (for even n) that do
  not overlap any triangle of generations 0, ..., n-1.
* Conjectures from Colin Barker, Sep 10 2015:
  - `a(n) = a(n-2) + a(n-4) - a(n-6)` for `n > 6`;
  - `G.f.: (7*x^6+3*x^5+20*x^4+9*x^3+8*x^2+3*x+1) / ((x-1)^2*(x+1)^2*(x^2+1))`.
  Since the denominator `((x-1)^2*(x+1)^2*(x^2+1))` has constant term 1, the generating
  function identity is stated as
  `A(X) * ((X - 1)^2 * (X + 1)^2 * (X^2 + 1)) = 7*X^6 + 3*X^5 + 20*X^4 + 9*X^3 + 8*X^2 + 3*X + 1`
  in `PowerSeries ℤ`.
-/

namespace OMA.S_oeis_a261950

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

/-- Side-to-vertex (S-V) expansion: same-orientation triangles whose side midpoints
touch the three vertices of `t`. -/
def expandSV (t : Tri) : Finset Tri :=
  if t.up then
    {⟨true, t.x - 1, t.y + 2⟩, ⟨true, t.x - 1, t.y - 1⟩, ⟨true, t.x + 2, t.y - 1⟩}
  else
    {⟨false, t.x + 1, t.y - 2⟩, ⟨false, t.x + 1, t.y + 1⟩, ⟨false, t.x - 2, t.y + 1⟩}

/-- Vertex-to-vertex (V-V) expansion: reflections of `t` through its three vertices. -/
def expandVV (t : Tri) : Finset Tri :=
  if t.up then
    {⟨false, t.x, t.y⟩, ⟨false, t.x + 4, t.y⟩, ⟨false, t.x, t.y + 4⟩}
  else
    {⟨true, t.x, t.y⟩, ⟨true, t.x - 4, t.y⟩, ⟨true, t.x, t.y - 4⟩}

/-- `(gen n, occ n)`: triangles added in generation `n` and all triangles from generations `≤ n`. -/
noncomputable def state : ℕ → Finset Tri × Finset Tri
  | 0 => ({⟨true, 0, 0⟩}, {⟨true, 0, 0⟩})
  | n + 1 =>
    let p := state n
    let step := if n % 2 = 0 then expandSV else expandVV
    let cands := p.1.biUnion step
    let next := by
      classical
      exact cands.filter (fun t => ∀ s ∈ p.2, ¬ overlaps t s)
    (next, p.2 ∪ next)

/-- A261950(n): number of triangles added in the `n`-th generation. -/
noncomputable def a (n : ℕ) : ℕ :=
  (state n).1.card

/-- Colin Barker's recurrence and generating function conjectures for A261950. -/
theorem main :
    (∀ n : ℕ, 6 < n → (a n : ℤ) = (a (n - 2) : ℤ) + (a (n - 4) : ℤ) - (a (n - 6) : ℤ)) ∧
    mk (fun n => (a n : ℤ)) * ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1)) =
      (7 * X ^ 6 + 3 * X ^ 5 + 20 * X ^ 4 + 9 * X ^ 3 + 8 * X ^ 2 + 3 * X + 1 : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a261950
