import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace OMA.S_arxiv_2610_20088

structure MetricGraph (V E : Type) where
  source : E → V
  target : E → V
  length : E → ℝ

abbrev Dart (E : Type) := E × Bool

def tail {V E : Type} (G : MetricGraph V E) (d : Dart E) : V :=
  if d.2 then G.target d.1 else G.source d.1

def reverseDart {E : Type} (d : Dart E) : Dart E := (d.1, !d.2)

def underlying {V E : Type} (G : MetricGraph V E) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => ∃ e : E, G.source e = u ∧ G.target e = v

def IsReducedFrom {V E : Type} (G : MetricGraph V E) (u : V) (p : List (Dart E)) : Prop :=
  p.head?.map (tail G) = some u ∧
    p.IsChain (fun d e => tail G (reverseDart d) = tail G e ∧ e ≠ reverseDart d)

/-- Lifted edges are indexed by a reduced path and its next dart. -/
noncomputable def coverBallLength {V E : Type} (G : MetricGraph V E)
    (u : V) (R : ℝ) : ℝ := by
  classical
  exact ∑' s : List (Dart E) × Dart E,
    if IsReducedFrom G u (s.1 ++ [s.2]) then
      min (G.length s.2.1) (max 0 (R - (s.1.map fun d => G.length d.1).sum))
    else 0

noncomputable def trivalentBallLength (c R : ℝ) : ℝ :=
  ∑' j : ℕ, (3 : ℝ) * 2 ^ j * min c (max 0 (R - (j : ℝ) * c))

/-- The sharp all-scale comparison for short finite metric graphs, Conjecture D. -/
theorem main :
    ∀ (v e : ℕ) (G : MetricGraph (Fin v) (Fin e)),
      (underlying G).Connected → (∀ a, 0 < G.length a) →
      let b := e + 1 - v
      2 ≤ b →
      ∀ c : ℝ, 0 < c → (∑ a : Fin e, G.length a) ≤ c * (3 * (b : ℝ) - 3) →
        ∃ u : Fin v, ∀ R : ℝ, 0 ≤ R →
          trivalentBallLength c R ≤ coverBallLength G u R := by
  sorry

end OMA.S_arxiv_2610_20088
