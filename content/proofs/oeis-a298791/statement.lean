import Mathlib

/-!
# Partial sums of A298789 (coordination sequence of the bey tiling at a tetravalent node)

Source: https://oeis.org/A298791 and https://oeis.org/A298789

The 2D `bey` tiling (RCSR layer `bey`) has vertices `ℤ × ℤ` with:
- horizontal edges `(x, y) ~ (x ± 1, y)` for all `(x, y) ∈ ℤ × ℤ`,
- vertical edges `(x, y) ~ (x, y + 1)` whenever `y` is odd, or `y = 2*k` and `x - k` is even.

Every vertex `(x, 2*k)` with `x - k` even has degree `4` (tetravalent) and every vertex with
`x - k` odd has degree `3` (trivalent). In particular, the root `(0, 0)` is a tetravalent
node. A298789(k) is the number of vertices at graph distance `k` from `(0, 0)`, and
A298791(n) = ∑_{k=0..n} A298789(k) is its partial sum.

We formalize both of Colin Barker's January 29, 2018 conjectures for A298791:
1. `a(n) = a(n-1) + 2*a(n-3) - 2*a(n-4) - a(n-6) + a(n-7)` for `n > 6`.
2. `G.f.: (1 + x)^4*(1 + x^2) / ((1 - x)^3*(1 + x + x^2)^2)`,
   written after clearing the denominator (which has constant coefficient `1`).
-/

namespace OMA.S_oeis_a298791

/-- Directed vertical-edge predicate between `(x, y)` and `(x, y + 1)` in the `bey` tiling. -/
def hasUpEdge (x y : ℤ) : Prop :=
  Odd y ∨ ∃ k : ℤ, y = 2 * k ∧ Even (x - k)

/-- Adjacency relation of the `bey` tiling graph on `ℤ × ℤ`. -/
def beyAdj (u v : ℤ × ℤ) : Prop :=
  (u.2 = v.2 ∧ (v.1 = u.1 + 1 ∨ u.1 = v.1 + 1)) ∨
  (u.1 = v.1 ∧ ((v.2 = u.2 + 1 ∧ hasUpEdge u.1 u.2) ∨
                (u.2 = v.2 + 1 ∧ hasUpEdge v.1 v.2)))

/-- The `bey` tiling as a `SimpleGraph` on `ℤ × ℤ`. -/
def beyGraph : SimpleGraph (ℤ × ℤ) where
  Adj := beyAdj
  symm := ⟨fun u v h => by
    rcases h with ⟨hy, hx | hx⟩ | ⟨hx, ⟨hy, he⟩ | ⟨hy, he⟩⟩
    · exact Or.inl ⟨hy.symm, Or.inr hx⟩
    · exact Or.inl ⟨hy.symm, Or.inl hx⟩
    · exact Or.inr ⟨hx.symm, Or.inr ⟨hy, he⟩⟩
    · exact Or.inr ⟨hx.symm, Or.inl ⟨hy, he⟩⟩⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨_, hx | hx⟩ | ⟨_, ⟨hy, _⟩ | ⟨hy, _⟩⟩ <;> omega⟩

/-- A298789(k): number of vertices of the `bey` tiling at graph distance `k` from the
tetravalent node `(0, 0)`. -/
noncomputable def shell (k : ℕ) : ℕ :=
  Set.ncard { v : ℤ × ℤ | beyGraph.edist (0, 0) v = (k : ℕ∞) }

/-- A298791(n): partial sums `∑_{k=0..n} A298789(k)`. -/
noncomputable def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (shell k : ℤ)

open PowerSeries

theorem main :
    (∀ n : ℕ,
      a (n + 7) = a (n + 6) + 2 * a (n + 4) - 2 * a (n + 3) - a (n + 1) + a n) ∧
    ((1 - X) ^ 3 * (1 + X + X ^ 2) ^ 2 : PowerSeries ℤ) * PowerSeries.mk a =
      ((1 + X) ^ 4 * (1 + X ^ 2) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a298791
