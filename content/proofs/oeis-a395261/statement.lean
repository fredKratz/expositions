import Mathlib

/-!
# OEIS A395261: Self-convolution of the solid-partition numbers

A solid partition is a three-dimensional array of decreasing heights, or equivalently a finite
coordinatewise lower set in four dimensions. An ideal of size `n` fits in the box with
coordinates `0, …, n - 1`: a point with coordinate `j` forces at least `j + 1` points.
At `n = 0` the empty ideal gives one partition.

The conjecture gives the growth constant for the self-convolution in terms of the growth
constant for solid partitions. The cited Monte Carlo study estimates the latter as 1.822.

Sources: https://oeis.org/A395261, https://oeis.org/A000293, https://arxiv.org/abs/1406.5605
Credit: @olenzma
-/

namespace OMA.S_oeis_a395261

open Filter
open scoped Topology

/-- The solid-partition number A000293(n). The four coordinates are labelled. -/
noncomputable def solidPartitions (n : ℕ) : ℕ :=
  Set.ncard {s : Finset (Fin 4 → Fin n) | s.card = n ∧ IsLowerSet (s : Set (Fin 4 → Fin n))}

/-- A395261(n), counting ordered pairs of solid partitions of total size n. -/
noncomputable def selfConvolution (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), solidPartitions k * solidPartitions (n - k)

theorem main : ∃ C : ℝ, 0 < C ∧
    Tendsto (fun n : ℕ ↦ Real.log (solidPartitions n) / (n : ℝ) ^ (3 / 4 : ℝ)) atTop (𝓝 C) ∧
    Tendsto (fun n : ℕ ↦ Real.log (selfConvolution n) / (n : ℝ) ^ (3 / 4 : ℝ))
      atTop (𝓝 ((2 : ℝ) ^ (1 / 4 : ℝ) * C)) := by
  sorry

end OMA.S_oeis_a395261
