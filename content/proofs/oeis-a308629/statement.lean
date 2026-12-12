import Mathlib

/-!
# OEIS A308629: Limiting step lengths on a square spiral

Source: https://oeis.org/A308629

Position zero is the origin and position one is (1,0). The spiral
moves counterclockwise. The sequence records the path lengths between
successive selected positions.
-/

namespace OMA.S_oeis_a308629

def spiralCell (n : ℕ) : ℤ × ℤ :=
  if n = 0 then (0, 0)
  else
    let r := (Nat.sqrt n + 1) / 2
    let k : ℕ := n - (2 * r - 1) ^ 2
    let radius : ℤ := r
    let step : ℤ := k
    if k < 2 * r then (radius, 1 - radius + step)
    else if k < 4 * r then (3 * radius - 1 - step, radius)
    else if k < 6 * r then (-radius, 5 * radius - 1 - step)
    else (1 - 7 * radius + step, -radius)

def squaredDistance (p q : ℤ × ℤ) : ℤ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

def IsNodeSequence (s : ℕ → ℕ) : Prop :=
  s 0 = 0 ∧ s 1 = 1 ∧ ∀ n : ℕ,
    IsLeast {t | s (n + 1) < t ∧
      squaredDistance (spiralCell t) (spiralCell (s n)) <
        squaredDistance (spiralCell t) (spiralCell (s (n + 1)))} (s (n + 2))

theorem main :
    ∃ s : ℕ → ℕ, IsNodeSequence s ∧
      Filter.Tendsto (fun n : ℕ =>
        ((s (n + 1) - s n : ℕ) : ℝ) / (n + 1 : ℝ))
        Filter.atTop (nhds (8 / 9 : ℝ)) := by
  sorry

end OMA.S_oeis_a308629
