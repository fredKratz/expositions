import Mathlib

/-!
# Sharp propagation threshold for the generalized random triadic process

Source: https://arxiv.org/html/2611.25447, Conjecture 4.1 and Sections 1–2.

An edge is represented by its increasing pair of endpoints. Each book
consists of the spine and an unordered set of r − 2 common neighbors.
Independent Bernoulli trials for books can be sampled in advance, then
revealed when their non-spine edges are all present for the first time.
The final graph is the closure under adding the spines of successful books.
-/

namespace OMA.S_arxiv_2611_25447

open Filter
open scoped BigOperators

abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

abbrev Book (r n : ℕ) :=
  {b : Edge n × Finset (Fin n) //
    b.2.card = r - 2 ∧ b.1.val.1 ∉ b.2 ∧ b.1.val.2 ∉ b.2}

def Adjacent {n : ℕ} (graph : Set (Edge n)) (u v : Fin n) : Prop :=
  ∃ e ∈ graph, e.val = (min u v, max u v)

def addSpines {r n : ℕ} (successful : Finset (Book r n))
    (graph : Set (Edge n)) : Set (Edge n) :=
  graph ∪ {e | ∃ b ∈ successful, b.val.1 = e ∧
    ∀ w ∈ b.val.2, Adjacent graph e.val.1 w ∧ Adjacent graph e.val.2 w}

def Propagates {r n : ℕ} (successful : Finset (Book r n)) : Prop :=
  (addSpines successful)^[n.choose 2] {e | e.val.1.val < r - 2} = Set.univ

noncomputable def propagationProbability (r n : ℕ) (p : ℝ) : ℝ := by
  classical
  exact ∑ successful : Finset (Book r n),
    if Propagates successful then
      p ^ successful.card * (1 - p) ^ (Fintype.card (Book r n) - successful.card)
    else 0

noncomputable def proposedThreshold (r n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ((r - 2).factorial : ℝ) ^ (1 / (2 * (r : ℝ) - 4)) *
    ((2 * (r : ℝ) - 5) / ((r : ℝ) - 2)) ^ ((2 * (r : ℝ) - 5) / (2 * (r : ℝ) - 4)) *
    (n : ℝ) ^ (-(1 / 2 : ℝ))

theorem main :
    ∀ (r : ℕ), 4 ≤ r → ∀ (ε : ℝ), 0 < ε → ∀ (p : ℕ → ℝ),
      (∀ n, p n ∈ Set.Icc (0 : ℝ) 1) →
      ((∀ᶠ n in atTop, (1 + ε) * proposedThreshold r n ≤ p n) →
        Tendsto (fun n => propagationProbability r n (p n)) atTop (nhds 1)) ∧
      ((∀ᶠ n in atTop, p n ≤ (1 - ε) * proposedThreshold r n) →
        Tendsto (fun n => propagationProbability r n (p n)) atTop (nhds 0)) := by
  sorry

end OMA.S_arxiv_2611_25447
