import OMAStatements.S_oeis_a193658
import Mathlib

namespace OMA.Helpers
open OMA.S_oeis_a193658 Finset

theorem r_succ (k : ℕ) :
    r (k + 1) = ∑ i ∈ range (k + 1), ((k + i : ℕ) : ℤ) * r (k - i) := by
  rw [r]

/-- Partial sums of `r`, written in the same orientation as the defining sum. -/
def S (k : ℕ) : ℤ := ∑ i ∈ range (k + 1), r (k - i)

theorem S_succ (k : ℕ) : S (k + 1) = r (k + 1) + S k := by
  unfold S
  rw [Finset.sum_range_succ']
  simp only [Nat.add_sub_add_right, Nat.sub_zero]
  ring

theorem r_step (k : ℕ) : r (k + 2) = ((k : ℤ) + 2) * r (k + 1) + 2 * S k := by
  have h1 := r_succ (k + 1)
  rw [Finset.sum_range_succ'] at h1
  have h2 : ∑ i ∈ range (k + 1), ((k + 1 + (i + 1) : ℕ) : ℤ) * r (k + 1 - (i + 1))
      = r (k + 1) + 2 * S k := by
    rw [r_succ k]
    unfold S
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_add_right]
    push_cast
    ring
  rw [h2] at h1
  simp only [Nat.add_zero, Nat.sub_zero] at h1
  push_cast at h1
  show r (k + 1 + 1) = _
  rw [h1]
  ring

theorem r_rec (k : ℕ) : r (k + 3) = ((k : ℤ) + 4) * r (k + 2) - (k : ℤ) * r (k + 1) := by
  have h1 : r (k + 3) = (((k + 1 : ℕ) : ℤ) + 2) * r (k + 2) + 2 * S (k + 1) := r_step (k + 1)
  have h2 := S_succ k
  have h3 := r_step k
  rw [h2] at h1
  push_cast at h1
  linear_combination h1 - h3

/-- Binomial transforms of the shifts of `r`. -/
def A (s n : ℕ) : ℤ := ∑ k ∈ range (n + 1), (n.choose k : ℤ) * r (k + s)

theorem A_pascal (s n : ℕ) : A s (n + 1) = A (s + 1) n + A s n := by
  have h1 : A s (n + 1)
      = (∑ k ∈ range (n + 1), ((n + 1).choose (k + 1) : ℤ) * r (k + 1 + s)) + r s := by
    unfold A
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.zero_add]
  have h2 : A s n = (∑ k ∈ range n, (n.choose (k + 1) : ℤ) * r (k + 1 + s)) + r s := by
    unfold A
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.zero_add]
  have h3 : (∑ k ∈ range (n + 1), (n.choose (k + 1) : ℤ) * r (k + 1 + s))
      = ∑ k ∈ range n, (n.choose (k + 1) : ℤ) * r (k + 1 + s) := by
    rw [Finset.sum_range_succ]
    simp
  have h4 : A (s + 1) n = ∑ k ∈ range (n + 1), (n.choose k : ℤ) * r (k + 1 + s) := by
    unfold A
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show k + (s + 1) = k + 1 + s by omega]
  rw [h1, h2, h4, ← h3, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.choose_succ_succ']
  push_cast
  ring

theorem A_weight (s n : ℕ) :
    ∑ k ∈ range (n + 1 + 1), ((n + 1).choose k : ℤ) * (k : ℤ) * r (k + s)
      = ((n : ℤ) + 1) * A (s + 1) n := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  unfold A
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h' : (((n + 1).choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1)
      = ((n : ℤ) + 1) * (n.choose k : ℤ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
  rw [show k + (s + 1) = k + 1 + s by omega]
  push_cast
  linear_combination r (k + 1 + s) * h'

theorem A_rel (m : ℕ) :
    A 3 (m + 1) = 4 * A 2 (m + 1) + ((m : ℤ) + 1) * A 3 m - ((m : ℤ) + 1) * A 2 m := by
  rw [← A_weight 2 m, ← A_weight 1 m]
  unfold A
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [r_rec k]
  ring

theorem a_eq (n : ℕ) : a n = A 0 n := by
  unfold a A
  rw [← Finset.sum_range_reflect (fun k => (n.choose k : ℤ) * r (k + 0))]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Nat.add_sub_cancel, Nat.add_zero]
  rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a193658.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have e1 : m + 4 - 1 = m + 3 := by omega
  have e2 : m + 4 - 2 = m + 2 := by omega
  have e3 : m + 4 - 3 = m + 1 := by omega
  have e4 : m + 4 - 4 = m := by omega
  rw [e1, e2, e3, e4, a_eq, a_eq, a_eq, a_eq, a_eq]
  have hrel := A_rel m
  push_cast
  linear_combination hrel + (A_pascal 2 (m + 1)) - ((m : ℤ) + 1) * (A_pascal 2 m) + (A_pascal 1 (m + 2)) - ((m : ℤ) + 6) * (A_pascal 1 (m + 1))
    + 2 * ((m : ℤ) + 1) * (A_pascal 1 m) + (A_pascal 0 (m + 3)) - ((m : ℤ) + 7) * (A_pascal 0 (m + 2)) + (3 * (m : ℤ) + 8) * (A_pascal 0 (m + 1))
    - 2 * ((m : ℤ) + 1) * (A_pascal 0 m)
