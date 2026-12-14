import Mathlib

namespace OMA.S_arxiv_2609_17879

open Set
open scoped ENNReal

abbrev ArcDomain := Set.Icc (0 : ℝ) 1

/-- The ε-length from Definition 4.1. Compactness and continuity ensure
that the supremum is the largest admissible natural number for ε > 0. -/
noncomputable def epsilonLength {S : Type*} [MetricSpace S]
    (p : ArcDomain → S) (ε : ℝ) : ℝ≥0∞ := by
  classical
  exact ⨆ m : ℕ,
    if ∃ lo hi : Fin m → ArcDomain,
      Pairwise (fun i j => Disjoint (Icc (lo i) (hi i)) (Icc (lo j) (hi j))) ∧
        ∀ i, ε ≤ Metric.diam (p '' Icc (lo i) (hi i))
    then (m : ℝ≥0∞)
    else 0

/-- The conjecture in Section 1 of Bavard, Calegari and Walker,
*Entropy and Translation Length in the Ray Graph*
(https://arxiv.org/abs/2609.17879v1).

For any homeomorphism of a compact surface, the upper exponential growth rate
of the ε-length of the iterates of any arc is at most the topological entropy.
Half-plane charts describe surfaces and allow boundary points. The growth
rate is the limsup of log(ε-length) divided by the iterate number,
with log(0) interpreted as minus infinity. -/
theorem main :
    ∀ {S : Type*} [MetricSpace S] [CompactSpace S]
      [ChartedSpace (EuclideanHalfSpace 2) S]
      (f : S ≃ₜ S) (α : ArcDomain ↪ S),
    Continuous α → ∀ ε : ℝ, 0 < ε →
      ExpGrowth.expGrowthSup
        (fun n : ℕ => epsilonLength ((f : S → S)^[n] ∘ α) ε) ≤
          Dynamics.coverEntropy (f : S → S) Set.univ := by
  sorry

end OMA.S_arxiv_2609_17879
