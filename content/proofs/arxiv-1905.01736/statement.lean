import Mathlib

namespace OMA.S_arxiv_1905_01736

/-- Uniformized no-arrival transitions, with the time parameter absorbed into
each step of the exponential series. -/
noncomputable def power {n : ℕ} (K : Fin n → Fin n → ℝ) (t : ℝ) :
    ℕ → Fin n → ℝ
  | 0, _ => 1
  | m+1, i => t * ∑ j, K i j * power K t m j

noncomputable def term {n : ℕ} (K : Fin n → Fin n → ℝ) (w : Fin n → ℝ)
    (t : ℝ) (m : ℕ) : ℝ := (∑ i, w i * power K t m i) / m.factorial

/-- Phase-type survival function w exp((K-I)t) 1, in its uniformization series. -/
noncomputable def survival {n : ℕ} (K : Fin n → Fin n → ℝ) (w : Fin n → ℝ)
    (t : ℝ) := Real.exp (-t) * ∑' m, term K w t m

def irreducible {n : ℕ} (K : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j, ∃ L : ℕ, ∃ p : ℕ → Fin n, p 0 = i ∧ p L = j ∧
    ∀ a < L, 0 < K (p a) (p (a+1))

/-- Asanjarani and Nazarathy, Conjectures 4.2 and 4.1. Use units in which the
uniformization rate is one: K is the substochastic no-arrival transition matrix,
D is diagonal with entries l, and the phase generator is K+D-I. Every finite
MMPP has this representation after scaling time. The second assertion is the
event-stationary squared coefficient of variation bound, in survival moments. -/
theorem main : ∀ (n : ℕ) (K : Fin n → Fin n → ℝ) (l π α : Fin n → ℝ),
    (∀ i j, 0 ≤ K i j) → (∀ i, 0 ≤ l i) → (∀ i, (∑ j, K i j) + l i = 1) →
    irreducible K → (∀ i, 0 ≤ π i) → (∑ i, π i) = 1 →
    (∀ j, (∑ i, π i * K i j) + π j * l j = π j) →
    0 < (∑ i, π i * l i) → (∀ j, α j * (∑ i, π i * l i) = π j * l j) →
    (∀ t : ℝ, 0 ≤ t → survival K α t ≤ survival K π t) ∧
    2 * (∫ t in Set.Ioi (0:ℝ), survival K α t)^2 ≤
      ∫ t in Set.Ioi (0:ℝ), 2*t*survival K α t := by sorry

end OMA.S_arxiv_1905_01736
