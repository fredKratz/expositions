import Mathlib

/-!
# OEIS A120862: The fixed-j dispersion for Q = 13

https://oeis.org/A120862 gives the fixed-j array, using the row step in
Conjecture 1 of Kimberling's "The Equation (j+k+1)²-4k=Qn² and Related
Dispersions" (2007). Section 6 conjectures that the resulting array
is a dispersion.
-/

namespace OMA.S_oeis_a120862

noncomputable def secondTerm (n : ℕ) : ℕ :=
  (⌊((11 + 3 * Real.sqrt 13) / 2) * (n : ℝ)⌋ -
    ⌊3 * Int.fract (((1 + Real.sqrt 13) / 2) * (n : ℝ))⌋).toNat

/-- Zero-based column index, with the row starting at its seed. -/
noncomputable def row (seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | 1 => secondTerm seed
  | h + 2 => 11 * row seed (h + 1) - row seed h

/-- The first positive integer unused by any earlier row. -/
noncomputable def seed (g : ℕ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧
    ∀ r : ℕ, r < g → ∀ h : ℕ, row (seed r) h ≠ n}
termination_by g
decreasing_by omega

noncomputable def entry (g h : ℕ) : ℕ := row (seed g) h

theorem main :
    (∀ g h : ℕ, 0 < entry g h) ∧
    StrictMono (fun g => entry g 0) ∧
    (∀ g : ℕ, StrictMono (entry g)) ∧
    (∀ n : ℕ, 0 < n → ∃! gh : ℕ × ℕ, entry gh.1 gh.2 = n) ∧
    (∀ g r i h : ℕ, entry g i < entry r h → entry r h < entry g (i + 1) →
      entry g (i + 1) < entry r (h + 1) ∧ entry r (h + 1) < entry g (i + 2)) ∧
    (∀ g : ℕ, ∃ j : ℤ, 0 < j ∧
      ∀ h : ℕ, ∃ k : ℤ, 0 < k ∧
        (j + k + 1) ^ 2 - 4 * k = 13 * (entry g h : ℤ) ^ 2) := by
  sorry

end OMA.S_oeis_a120862
