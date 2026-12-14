import Mathlib

/-!
# A160766: jumps in the maximum length of curling-number extensions

Source: https://oeis.org/A160766
Credit: @retiredrats

A094004 gives the longest word obtainable from a length-`n` string of twos
and threes by repeatedly appending its curling number. A curling number of
one ends the extension before that one is appended. A160766 records those
indices where the maximum length exceeds the previous maximum by more than
one. After 48, the next three proposed indices are 68, 76 and 77.
-/

namespace OMA.S_oeis_a160766

/-- Largest number of consecutive copies of a nonempty block ending the word. -/
noncomputable def curlingNumber (w : List ℕ) : ℕ :=
  sSup {k : ℕ | ∃ x y : List ℕ, y ≠ [] ∧ w = x ++ (List.replicate k y).flatten}

/-- Extend a word once, keeping it at its terminal value when the curling number is one. -/
noncomputable def step (w : List ℕ) : List ℕ :=
  let k := curlingNumber w
  if k = 1 then w else w ++ [k]

/-- Lengths reached from any allowed initial word of length `n`. -/
def lengths (n : ℕ) : Set ℕ :=
  {m | ∃ w : List ℕ, w.length = n ∧ (∀ z ∈ w, z = 2 ∨ z = 3) ∧
    ∃ t : ℕ, ((step^[t]) w).length = m}

/-- The jumps from indices 49 through 77 occur exactly at the three predicted indices. -/
theorem main : ∃ longest : ℕ → ℕ,
    (∀ n : ℕ, 48 ≤ n → n ≤ 77 → IsGreatest (lengths n) (longest n)) ∧
    (∀ n : ℕ, 49 ≤ n → n ≤ 77 →
      (longest (n - 1) + 1 < longest n ↔ n = 68 ∨ n = 76 ∨ n = 77)) := by
  sorry

end OMA.S_oeis_a160766
