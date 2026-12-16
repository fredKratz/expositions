import Mathlib

/-!
# A298792: Coordination sequence for the bil tiling (or net) with respect to a trivalent node of the first type.

Source: https://oeis.org/A298792
Net: RCSR bil, http://rcsr.net/layers/bil.

Conjectures stated here (OEIS A298792):
  Conjectures from Colin Barker, Mar 30 2018:
  G.f.: (1 + 2*x + 5*x^2 + 7*x^3 + 10*x^4 + 12*x^5 + 15*x^6 + 14*x^7 + 16*x^8 + 14*x^9 + 15*x^10 + 12*x^11 + 10*x^12 + 7*x^13 + 5*x^14 + 2*x^15 + x^16) / ((1 - x)^2*(1 + x^2)*(1 - x + x^2 - x^3 + x^4)*(1 + x + x^2 + x^3 + x^4)^2).
  a(n) = a(n-1) - 2*a(n-2) + 2*a(n-3) - 2*a(n-4) + 3*a(n-5) - 3*a(n-6) + 4*a(n-7) - 4*a(n-8) + 4*a(n-9) - 3*a(n-10) + 3*a(n-11) - 2*a(n-12) + 2*a(n-13) - 2*a(n-14) + a(n-15) - a(n-16) for n>16.

The bil net is taken from the Reticular Chemistry Structure Resource (RCSR), 2D nets,
http://rcsr.net/layers/bil (data file http://rcsr.net/data/2dall.txt). RCSR gives it with layer
symmetry c2mm, a rectangular cell a = 6.96162, b = 4.91704, and the vertex orbits
  V1: coordination 3, fractional position (0.07182, 0.31378)
  V2: coordination 3, fractional position (0.18904, 0.19623)
  V3: coordination 3, fractional position (0.37044, 0.0)
  V4: coordination 3, fractional position (0.2268, 0.0)
The vertices are the images of these points under the layer group, and every vertex is joined
to its 3 nearest vertices (in the RCSR embedding these nearest distances are well separated from
the next ones). This reproduces the RCSR coordination sequences of all vertex types.
We use the primitive cell t1 = (a/2, -b/2), t2 = (a/2, b/2) of the centred lattice.
The vertex (x, y, i) is the point (x + u) t1 + (y + w) t2, where (u, w) and the RCSR orbit are:
  i = 0: (0.75804, 0.38560), V1
  i = 1: (0.38560, 0.75804), V1
  i = 2: (0.61440, 0.24196), V1
  i = 3: (0.24196, 0.61440), V1
  i = 4: (0.99281, 0.38527), V2
  i = 5: (0.38527, 0.99281), V2
  i = 6: (0.61473, 0.00719), V2
  i = 7: (0.00719, 0.61473), V2
  i = 8: (0.37044, 0.37044), V3
  i = 9: (0.62956, 0.62956), V3
  i = 10: (0.22680, 0.22680), V4
  i = 11: (0.77320, 0.77320), V4
`adj i` lists the neighbours of (0, 0, i) as triples (dx, dy, j). The edge set is invariant
under the translations, so (x, y, i) is adjacent exactly to the (x + dx, y + dy, j).
From the base vertex (0, 0, 0) this graph reproduces all 60 terms of the OEIS data of A298792.
-/

namespace OMA.S_oeis_a298792

/-- `(x, y, i)` is the vertex `i` of the fundamental cell, translated by `x t1 + y t2`. -/
abbrev Vertex := ℤ × ℤ × Fin 12

/-- The neighbours of `(0, 0, i)`, as `(dx, dy, j)`. -/
def adj : Fin 12 → List (ℤ × ℤ × Fin 12) := ![
  [(0, 0, 2), (0, 0, 4), (0, 0, 9)],
  [(0, 0, 3), (0, 0, 5), (0, 0, 9)],
  [(0, 0, 0), (0, 0, 6), (0, 0, 8)],
  [(0, 0, 1), (0, 0, 7), (0, 0, 8)],
  [(0, 0, 0), (1, 0, 7), (1, 0, 10)],
  [(0, 0, 1), (0, 1, 6), (0, 1, 10)],
  [(0, -1, 5), (0, -1, 11), (0, 0, 2)],
  [(-1, 0, 4), (-1, 0, 11), (0, 0, 3)],
  [(0, 0, 2), (0, 0, 3), (0, 0, 10)],
  [(0, 0, 0), (0, 0, 1), (0, 0, 11)],
  [(-1, 0, 4), (0, -1, 5), (0, 0, 8)],
  [(0, 0, 9), (0, 1, 6), (1, 0, 7)]]

def neighbors (v : Vertex) : Finset Vertex :=
  ((adj v.2.2).map (fun d => (v.1 + d.1, v.2.1 + d.2.1, d.2.2))).toFinset

/-- The vertices at graph distance at most `n` from the base vertex `(0, 0, 0)`. -/
def ball : ℕ → Finset Vertex
  | 0 => {(0, 0, 0)}
  | n + 1 => ball n ∪ (ball n).biUnion neighbors

/-- The coordination sequence: the number of vertices at distance exactly `n`. -/
def a : ℕ → ℤ
  | 0 => 1
  | n + 1 => ((ball (n + 1)).card : ℤ) - (ball n).card

open PowerSeries in
theorem main :
    mk a * ((1 - X)^2*(1 + X^2)*(1 - X + X^2 - X^3 + X^4)*(1 + X + X^2 + X^3 + X^4)^2 : PowerSeries ℤ) = 1 + 2*X + 5*X^2 + 7*X^3 + 10*X^4 + 12*X^5 + 15*X^6 + 14*X^7 + 16*X^8 + 14*X^9 + 15*X^10 + 12*X^11 + 10*X^12 + 7*X^13 + 5*X^14 + 2*X^15 + X^16 ∧
    (∀ n : ℕ, 16 < n → a n = a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - 2 * a (n - 4) + 3 * a (n - 5) - 3 * a (n - 6) + 4 * a (n - 7) - 4 * a (n - 8) + 4 * a (n - 9) - 3 * a (n - 10) + 3 * a (n - 11) - 2 * a (n - 12) + 2 * a (n - 13) - 2 * a (n - 14) + a (n - 15) - a (n - 16)) := by
  sorry

end OMA.S_oeis_a298792
