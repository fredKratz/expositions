import Mathlib

/-!
# Čech complexes for finite sets

Source: https://arxiv.org/abs/2609.32786
Author: Anamitro Biswas

Conjecture 5.2. The inclusion of `K₁ ∩ K₂` into `K₂` is null-homotopic.
In Section 5.2, `K₁` uses centers containing the last ground element and
`K₂` uses all remaining centers. The displayed condition on the centers of
`K₂` prints `1` in place of the last element, whereas the description by
complementary facets and the paragraph after the conjecture specify the last element.

Throughout the stated range `4 ≤ r < 8`, distance between two-element subsets
is at most `r/2` exactly when the two subsets intersect. The ground set has at
least three elements so both classes of centers occur. The complexes are realized
in barycentric coordinates on the set of two-element subsets.
-/

open scoped BigOperators
open Finset

namespace OMA.S_arxiv_2609_32786

/-- The vertices and centers of the Čech complex are two-element subsets. -/
abbrev Edge (m : ℕ) := {e : Finset (Fin m) // e.card = 2}

/-- The geometric realization of the union of ball facets with centers from `P`. -/
def Realization {m : ℕ} (P : Edge m → Prop) : Set (Edge m → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧ (∑ e, x e) = 1 ∧
    ∃ c : Edge m, P c ∧ ∀ e : Edge m, x e ≠ 0 → (e.val ∩ c.val).Nonempty}

/-- The center classes from the decomposition of Δₘ. -/
def K₁ {m : ℕ} (last : Fin m) : Set (Edge m → ℝ) :=
  Realization (fun c => last ∈ c.val)

def K₂ {m : ℕ} (last : Fin m) : Set (Edge m → ℝ) :=
  Realization (fun c => last ∉ c.val)

/-- Inclusion of the intersection of the two geometric realizations into the second. -/
def inclusion {m : ℕ} (last : Fin m) : C(↥(K₁ last ∩ K₂ last), ↥(K₂ last)) :=
  ⟨fun x => ⟨x.val, x.property.2⟩, continuous_subtype_val.subtype_mk _⟩

theorem main : ∀ n : ℕ, (inclusion (Fin.last (n + 2))).Nullhomotopic := by
  sorry

end OMA.S_arxiv_2609_32786
