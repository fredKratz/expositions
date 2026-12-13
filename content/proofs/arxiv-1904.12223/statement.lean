import Mathlib

/-!
# On sets in ℝ^d with DC distance function

Source: https://arxiv.org/abs/1904.12223
Credit: @bufoproover

For every integer d ≥ 3 and every DC function g : ℝ^(d − 1) → ℝ, is the
Euclidean distance to the graph of g a DC function on all of ℝ^d?
We state the affirmative answer, without assuming semiconcavity.

We write n = d − 1, so n ≥ 2, and index the coordinates of ℝ^n by
`Fin n`, from 0 to n − 1. The graph consists of the points obtained by
appending g(x) as coordinate n to each x in ℝ^n. This graph is nonempty
and is closed because DC functions are continuous.

A function is DC if it is the pointwise difference of two real-valued
functions convex on its entire domain. The distance is the infimum of
the unsquared Euclidean distances to points of the graph. A solution
must give a DC decomposition of this distance on all of ℝ^d for every
such g.
-/

namespace OMA.S_arxiv_1904_12223

def IsDC {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ u v : EuclideanSpace ℝ (Fin n) → ℝ,
    ConvexOn ℝ Set.univ u ∧ ConvexOn ℝ Set.univ v ∧
      ∀ x, f x = u x - v x

def euclideanGraph {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  Set.range fun x : EuclideanSpace ℝ (Fin n) =>
    WithLp.toLp 2 (Fin.snoc (WithLp.ofLp x) (g x) : Fin (n + 1) → ℝ)

def Claim : Prop :=
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (g : EuclideanSpace ℝ (Fin n) → ℝ), IsDC g →
        IsDC (fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
          Metric.infDist z (euclideanGraph g))


theorem main : Claim := by
  sorry

end OMA.S_arxiv_1904_12223
