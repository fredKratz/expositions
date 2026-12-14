import Mathlib
namespace OMA.S_arxiv_2107_00442

/-- The Rueppel sequence is the indicator of the integers one less than a power of two. -/
def rueppel (i : ℕ) : ℤ := if i = 0 then 1 else if i % 2 = 0 then 0 else rueppel (i/2)
termination_by i

/-- Determinant of the size-m Hankel matrix with the indicated shift. -/
def hankel (s m : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin m => rueppel (i.val+j.val+s)).det

/-- Count the high ends of the runs of ones by reading the binary digits from right to left. -/
def runs (i : ℕ) : ℕ := if i = 0 then 0 else runs (i/2) + (if i % 4 = 1 then 1 else 0)
termination_by i

/-- Barry, Conjecture 23, https://arxiv.org/abs/2107.00442. The right side is the
parity of the number of runs of ones in the binary representation of n+1.
Both Hankel transforms have the paper's size n+1. -/
theorem main : ∀ n : ℕ, 1 + (-1 : ℤ)^n * hankel 0 (n+1) * hankel 1 (n+1)
    = 2 * ((runs (n+1) % 2 : ℕ) : ℤ) := by sorry
end OMA.S_arxiv_2107_00442
