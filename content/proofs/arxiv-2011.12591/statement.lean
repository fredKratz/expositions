import Mathlib

namespace OMA.S_arxiv_2011_12591

abbrev Normal (d : ℕ) := Fin d → ℤ
abbrev Point (d : ℕ) := Fin d → ℚ

def pairing {d : ℕ} (u : Normal d) (x : Point d) : ℚ := ∑ i, (u i : ℚ) * x i

def primitive {d : ℕ} (u : Normal d) : Prop := ∃ v : Normal d, ∑ i, u i * v i = 1

/-- Positive supports put zero in the interior. A point on each supporting
hyperplane, strictly below all the others, makes this a facet presentation.
The integer B bounds the rational polytope and is used to enumerate its lattice points. -/
def facetPresentation {d m : ℕ} (u : Fin m → Normal d) (a : Fin m → ℚ) (B : ℕ) : Prop :=
  (∀ j, primitive (u j) ∧ 0 < a j) ∧
  (∀ j, ∃ x : Point d, pairing (u j) x = a j ∧ ∀ k, k ≠ j → pairing (u k) x < a k) ∧
  (∀ x : Point d, (∀ j, pairing (u j) x ≤ a j) → ∀ i, -(B:ℚ) ≤ x i ∧ x i ≤ B)

def count {d m : ℕ} (u : Fin m → Normal d) (a : Fin m → ℚ) (B n : ℕ) : ℕ :=
  (Finset.univ.filter (fun z : Fin d → Fin (2*(B*n)+1) =>
    ∀ j, pairing (u j) (fun i => (z i).val - (B:ℚ)*n) ≤ n * a j)).card

/-- Steinert's Conjecture 18 (the combinatorial form of Conjecture 8).
In dimension d the Ehrhart quasi-polynomial has degree d, so polynomiality
means agreement with a single polynomial of degree at most d. -/
theorem main : ∀ (d m B : ℕ) (u : Fin m → Normal d) (a : Fin m → ℚ),
    facetPresentation u a B →
      ((∃ p : Polynomial ℚ, p.natDegree ≤ d ∧ ∀ n : ℕ, p.eval (n : ℚ) = count u a B n) ↔
       ∀ j, ∃ h : ℕ, 0 < h ∧ a j = (h : ℚ)) := by sorry

end OMA.S_arxiv_2011_12591
