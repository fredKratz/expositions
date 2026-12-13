import Mathlib

/-!
# Detection and reconstruction of planted complete trees above the critical density

The high-density phase diagram conjectured in the abstract of Massoulié,
Stephan and Towsley, "Planting trees in graphs, and finding them back",
https://arxiv.org/abs/1811.01800.

We use the threshold defined by equations (10) and (11), and the expected
vertex overlap from Definition 1. In the two conjectural regimes the
total variation distance vanishes for sub-square-root tree size, and
the normalized expected overlap vanishes for sublinear tree size.
-/

namespace OMA.S_arxiv_1811_01800

open Filter
open scoped BigOperators Topology

/-- The probability that a Poisson variable of mean `x` is at least `D`. -/
noncomputable def poissonTail (D : ℕ) (x : ℝ) : ℝ :=
  1 - Real.exp (-x) * ∑ j ∈ Finset.range D, x ^ j / (j.factorial : ℝ)

/-- The supremum of positive means with no positive survival fixed point. -/
noncomputable def criticalDensity (D : ℕ) : ℝ :=
  sSup {c : ℝ | 0 < c ∧ ¬ ∃ p ∈ Set.Ioc (0 : ℝ) 1, p = poissonTail D (c * p)}

/-- The root has depth zero and the leaves have depth `h`. -/
def treeSize (D h : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (h + 1), D ^ j

/-- Ordered endpoints represent a single unordered pair. -/
abbrev Edge (n : ℕ) := {uv : Fin n × Fin n // uv.1 < uv.2}

abbrev Graph (n : ℕ) := Finset (Edge n)

abbrev Planting (D h n : ℕ) := Fin (treeSize D h) ↪ Fin n

/-- In breadth-first order the parent of vertex `j > 0` has index `(j - 1) / D`. -/
def parentOf {K : ℕ} (D : ℕ) (i j : Fin K) : Prop :=
  0 < j.val ∧ i.val = (j.val - 1) / D

noncomputable def plantedEdges {D h n : ℕ} (f : Planting D h n) : Graph n := by
  classical
  exact Finset.univ.filter fun e =>
    ∃ i j, parentOf D i j ∧
      ((f i = e.val.1 ∧ f j = e.val.2) ∨ (f i = e.val.2 ∧ f j = e.val.1))

noncomputable def nullMass {n : ℕ} (p : ℝ) (G : Graph n) : ℝ :=
  p ^ G.card * (1 - p) ^ (Fintype.card (Edge n) - G.card)

/-- Given the embedding, all nonplanted edges remain independent Bernoulli edges. -/
noncomputable def conditionalMass {D h n : ℕ} (p : ℝ) (f : Planting D h n)
    (G : Graph n) : ℝ :=
  let planted := plantedEdges f
  if planted ⊆ G then
    p ^ (G \ planted).card * (1 - p) ^ (Fintype.card (Edge n) - G.card)
  else 0

noncomputable def alternativeMass (D h : ℕ) {n : ℕ} (p : ℝ) (G : Graph n) : ℝ :=
  (∑ f : Planting D h n, conditionalMass p f G) / (Fintype.card (Planting D h n) : ℝ)

noncomputable def detectionDistance (D h n : ℕ) (c : ℝ) : ℝ :=
  let p := c / (n : ℝ)
  (∑ G : Graph n, |alternativeMass D h p G - nullMass p G|) / 2

noncomputable def normalizedOverlap (D h n : ℕ) (c : ℝ)
    (estimate : Graph n → Finset (Fin n)) : ℝ :=
  let p := c / (n : ℝ)
  (∑ f : Planting D h n, ∑ G : Graph n,
    conditionalMass p f G *
      ((estimate G ∩ Finset.univ.image f).card : ℝ)) /
    ((Fintype.card (Planting D h n) : ℝ) * (treeSize D h : ℝ))

theorem main : ∀ (D : ℕ) (c : ℝ) (h : ℕ → ℕ), 2 ≤ D → 0 < c → criticalDensity D < c →
    (∀ᶠ n in atTop, treeSize D (h n) ≤ n) →
    (Tendsto (fun n : ℕ => (treeSize D (h n) : ℝ) / Real.sqrt n) atTop (𝓝 0) →
      Tendsto (fun n : ℕ => detectionDistance D (h n) n c) atTop (𝓝 0)) ∧
    (Tendsto (fun n : ℕ => (treeSize D (h n) : ℝ) / n) atTop (𝓝 0) →
      ∀ estimate : (n : ℕ) → Graph n → Finset (Fin n),
        (∀ᶠ n in atTop, ∀ G, (estimate n G).card = treeSize D (h n)) →
        Tendsto (fun n : ℕ => normalizedOverlap D (h n) n c (estimate n)) atTop (𝓝 0)) := by
  sorry

end OMA.S_arxiv_1811_01800
