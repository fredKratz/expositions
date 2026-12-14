import Mathlib

open Filter
open scoped BigOperators

namespace OMA.S_arxiv_2311_01750

abbrev Pair (t : ℕ) := {s : Finset (Fin t) // s.card = 2}

abbrev CliqueVertex (t : ℕ) := Fin t ⊕ Pair t

/-- Replace each ordinary clique edge by a triple containing its two endpoints
and its own new vertex. -/
noncomputable def expandedEdge {t : ℕ} (s : Pair t) : Finset (CliqueVertex t) :=
  insert (Sum.inr s) (s.val.map ⟨Sum.inl, Sum.inl_injective⟩)

noncomputable def expandedClique (t : ℕ) : Finset (Finset (CliqueVertex t)) := by
  classical
  exact Finset.univ.image expandedEdge

/-- Vertices incident to at least one edge of a subhypergraph. Isolated
vertices can be dropped when maximizing either density in the paper. -/
noncomputable def supportCard {V : Type} (F : Finset (Finset V)) : ℕ := by
  classical
  exact (F.biUnion id).card

noncomputable def threeDensity {V : Type} (F : Finset (Finset V)) : ℝ :=
  if F.card = 0 then 0
  else if F.card = 1 then 1 / 3
  else ((F.card : ℝ) - 1) / ((supportCard F : ℝ) - 3)

noncomputable def maxThreeDensity {V : Type} (H : Finset (Finset V)) : ℝ :=
  sSup {x | ∃ F : Finset (Finset V), F ⊆ H ∧ x = threeDensity F}

noncomputable def asymmetricDensity (t : ℕ) : ℝ :=
  sSup {x | ∃ F : Finset (Finset (CliqueVertex t)), F ⊆ expandedClique t ∧ F.Nonempty ∧
    x = (F.card : ℝ) / ((supportCard F : ℝ) - 3 + 1 / maxThreeDensity (expandedClique (t / 2)))}

abbrev Triple (n : ℕ) := {e : Finset (Fin n) // e.card = 3}

abbrev Hypergraph (n : ℕ) := Finset (Triple n)

def IsRamsey {n : ℕ} (H : Hypergraph n) (t : ℕ) : Prop :=
  ∀ color : Triple n → Bool,
    ∃ (f : CliqueVertex t ↪ Fin n) (c : Bool), ∀ s : Pair t,
      ∃ e ∈ H, e.val = (expandedEdge s).map f ∧ color e = c

/-- Probability that the union is Ramsey, under independent inclusion
of each triple with probability `p`. -/
noncomputable def ramseyProbability {n : ℕ} (H : Hypergraph n) (t : ℕ) (p : ℝ) : ℝ := by
  classical
  exact ∑ R : Hypergraph n, if IsRamsey (H ∪ R) t then
    p ^ R.card * (1 - p) ^ (n.choose 3 - R.card) else 0

/-- Conjecture 6.4 of Aigner-Horev, Hefetz and Schacht. The density and
probability bounds are imposed for all sufficiently large `n`, so the
finitely many sizes with fewer than three vertices are immaterial.
Source: https://arxiv.org/abs/2311.01750 -/
theorem main :
    ∀ t : ℕ, 6 ≤ t → Even t →
      ∃ (d c : ℝ), 0 < d ∧ 0 < c ∧ ∃ H : (n : ℕ) → Hypergraph n,
        (∀ᶠ n : ℕ in atTop, d * (n : ℝ) ^ 3 ≤ (H n).card) ∧
        ∀ p : ℕ → ℝ,
          (∀ n, p n ∈ Set.Icc (0 : ℝ) 1) →
          (∀ᶠ n : ℕ in atTop, p n ≤ c * (n : ℝ) ^ (-1 / asymmetricDensity t)) →
            Tendsto (fun n => ramseyProbability (H n) t (p n)) atTop (nhds 0) := by
  sorry

end OMA.S_arxiv_2311_01750
