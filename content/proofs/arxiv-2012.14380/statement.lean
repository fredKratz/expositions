import Mathlib

/-!
Conjecture 1 of Adiprasito and Avohou, https://arxiv.org/abs/2012.14380.
The paragraph gives two excess thresholds, (4d-10) in the first
formulation and (3d-10) in the purportedly equivalent formulation.
Both are recorded. Vertices of a convex polytope are represented by
their finite set in ℝᵈ. An edge is identified by its two endpoints,
which are exactly the vertices minimizing some linear functional.
-/

namespace OMA.S_arxiv_2012_14380

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def Vertices [DecidableEq V] (s : Finset V) : Prop :=
  ∀ x ∈ s, x ∉ convexHull ℝ ((s.erase x : Finset V) : Set V)

noncomputable def dimension (s : Finset V) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ (s : Set V))

def face (s t : Finset V) : Prop :=
  t ⊆ s ∧ ∃ l : V →ₗ[ℝ] ℝ, ∃ c : ℝ, ∀ z ∈ s,
    (z ∈ t → l z = c) ∧ (z ∉ t → c < l z)

def edge [DecidableEq V] (s : Finset V) (x y : V) : Prop :=
  x ≠ y ∧ face s {x, y}

open Classical in
noncomputable def darts [DecidableEq V] (s : Finset V) : ℕ :=
  ((s ×ˢ s).filter (fun xy => edge s xy.1 xy.2)).card

open Classical in
def realizes (d p q : ℕ) : Prop :=
  ∃ s : Finset (Fin d → ℝ), Vertices s ∧ dimension s = d ∧ s.card = p ∧
    darts s = 2 * q

def assertion (slope : ℕ) : Prop :=
  ∀ d p q : ℕ, 4 ≤ d → d + 1 ≤ p → d * p ≤ 2 * q → q ≤ p.choose 2 →
    slope * d - 10 + d * p < 2 * q → realizes d p q

theorem main : assertion 4 ∧ assertion 3 := by
  sorry

end OMA.S_arxiv_2012_14380
