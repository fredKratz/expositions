import Mathlib

/-!
# A Riccati equation and a Stieltjes fraction for peak-coordinate weights

Source: https://oeis.org/A258219.

A prefix with n downsteps ending at height h has n+h upsteps and horizontal
coordinate h+2n. The Boolean flag records whether a downstep follows the
prefix. Its last upstep then creates a peak, whose factor is
((h+2n)+k*h)/h. A last downstep comes from height h+1 and is recorded
by passing the flag true to the preceding prefix. A last upstep comes
from height h-1 and passes false to that prefix. These two cases count
all nonnegative paths, assigning each peak its factor exactly once.
At height zero the flag is false for the finished path. The full length
is then 2n, giving the source's semilength and initial empty-path weight.

The formal fraction is expressed by its tails. Its numerators alternate
(k+1)x, 3x, (k+3)x, 5x, and so on. Each denominator has constant term one.
The tail equations determine any coefficient of index n from the first n
levels, so they state the entire formal continued-fraction identity.
-/

namespace OMA.S_oeis_a258219

def peak (k n h : ℕ) : ℚ := ((h:ℚ)+2*n)/(h:ℚ) + k

def paths (k : ℕ) : ℕ → ℕ → Bool → ℚ
  | 0,0,_ => 1
  | n+1,0,_ => paths k n 1 true
  | n,h+1,b => (if b then peak k n (h+1) else 1) * paths k n h false +
      match n with
      | 0 => 0
      | j+1 => paths k j (h+2) true
termination_by n h _ => (n,h)
decreasing_by all_goals decreasing_tactic

noncomputable def G (k : ℕ) : PowerSeries ℚ := PowerSeries.mk (fun n => paths k n 0 false)

def numer (k i : ℕ) : ℕ := if i%2=0 then k+i+1 else i+2

open PowerSeries in
theorem main : ∀ k : ℕ,
    2*X^2*(derivative ℚ (G k)) + 1 + (C (k:ℚ)*X-1)*G k + X*(G k)^2 = 0 ∧
    ∃ tail : ℕ → PowerSeries ℚ, tail 0 = G k ∧
      ∀ i : ℕ, tail i * (1-C (numer k i:ℚ)*X*tail (i+1)) = 1 := by
  sorry

end OMA.S_oeis_a258219
