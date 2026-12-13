import Mathlib

namespace OMA.S_arxiv_2003_09584

open Filter ProbabilityTheory
open scoped Topology

private noncomputable def occurrences {q m n : ℕ}
    (pattern : Fin m → Fin q) (sample : Fin n → Fin q) : ℕ :=
  {pos : Fin m ↪o Fin n | ∀ j, sample (pos j) = pattern j}.ncard

private noncomputable def wordProbability {q n : ℕ}
    (p : Fin q → ℝ) (word : Fin n → Fin q) : ℝ :=
  ∏ i, p (word i)

private noncomputable def meanOccurrences {q m : ℕ}
    (p : Fin q → ℝ) (n : ℕ) (pattern : Fin m → Fin q) : ℝ :=
  (n.choose m : ℝ) * wordProbability p pattern

/-- The first-order term at text position i when its random letter is a.
The binomial factors count placements of the pattern before and after i. -/
private noncomputable def firstProjection {q m n : ℕ}
    (p : Fin q → ℝ) (pattern : Fin m → Fin q) (i : Fin n) (a : Fin q) : ℝ := by
  classical
  exact ∑ j : Fin m,
    ((i.val.choose j.val * (n - 1 - i.val).choose (m - 1 - j.val) : ℕ) : ℝ) *
      ((if a = pattern j then (p (pattern j))⁻¹ else 0) - 1)

/-- The variance σ₁² from (3.37)–(3.39), divided by the squared binomial
coefficient to give the variance scale in Conjecture 5.3. -/
private noncomputable def relativeVariance {q m : ℕ}
    (p : Fin q → ℝ) (n : ℕ) (pattern : Fin m → Fin q) : ℝ :=
  (∑ i : Fin n, ∑ a : Fin q, p a * (firstProjection p pattern i a) ^ 2) /
    (n.choose m : ℝ) ^ 2

private noncomputable def probability {q n : ℕ}
    (p : Fin q → ℝ) (event : (Fin n → Fin q) → Prop) : ℝ := by
  classical
  exact ∑ sample ∈ (Finset.univ : Finset (Fin n → Fin q)).filter event,
    wordProbability p sample

private noncomputable def normalCDF (x : ℝ) : ℝ :=
  (gaussianReal 0 1 (Set.Iic x)).toReal

/-- Conjecture 5.3 of https://arxiv.org/abs/2003.09584.
Small relative first-projection variance gives a normal limit for the
relative occurrence count. When the pattern length is o(n), the logarithm
has an asymptotically normal law with the same variance scale and a
possibly varying center. Zero occurrences count as log Z = −∞. -/
theorem main :
    ∀ (q : ℕ) (p : Fin q → ℝ), 2 ≤ q → (∀ a, 0 < p a) → (∑ a, p a) = 1 →
      ∀ (m : ℕ → ℕ) (w : (n : ℕ) → Fin (m n) → Fin q),
        (∀ᶠ n : ℕ in atTop, 1 ≤ m n ∧ m n ≤ n) →
        let v := fun n => relativeVariance p n (w n)
        (Tendsto v atTop (𝓝 0) →
          ∀ x : ℝ, Tendsto (fun n : ℕ => probability p (fun sample : Fin n → Fin q =>
            ((occurrences (w n) sample : ℝ) / meanOccurrences p n (w n) - 1) /
              Real.sqrt (v n) ≤ x)) atTop (𝓝 (normalCDF x))) ∧
        (Tendsto (fun n : ℕ => (m n : ℝ) / (n : ℝ)) atTop (𝓝 0) →
          ∃ center : ℕ → ℝ, ∀ x : ℝ,
            Tendsto (fun n : ℕ => probability p (fun sample : Fin n → Fin q =>
              let count := occurrences (w n) sample
              count = 0 ∨ (Real.log (count : ℝ) - center n) / Real.sqrt (v n) ≤ x))
              atTop (𝓝 (normalCDF x))) := by
  sorry

end OMA.S_arxiv_2003_09584
