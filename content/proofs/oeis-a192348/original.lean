import OMAStatements.S_oeis_a192348
import Mathlib

def OMA.w : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | n + 2 => (2 * (w (n + 1)).2 + 2 * (w n).1, 2 * (w (n + 1)).1 + 2 * (w (n + 1)).2 + 2 * (w n).2)

open Polynomial OMA OMA.S_oeis_a192348 in
theorem OMA.A (n : ℕ) : a (n + 1) = (w n).1 := by
  have m : (X ^ 2 - X - 1 : ℤ[X]).Monic := by monicity!
  have ⟨s, hs⟩ : ∃ s, p n = (X ^ 2 - X - 1) * s + (C (w n).1 + C (w n).2 * X) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    match n with
    | 0 | 1 => exact ⟨0, by simp [p, w]⟩
    | n + 2 =>
      obtain ⟨s, hs⟩ := ih n (by omega)
      obtain ⟨t, ht⟩ := ih (n + 1) (by omega)
      exact ⟨2 * X * t + 2 * C (w (n + 1)).2 - p n + 2 * s, by simp [p, w, hs, ht]; ring⟩
  rw [a, reduce, Nat.add_sub_cancel, hs, add_modByMonic, self_mul_modByMonic m, (modByMonic_eq_self_iff m).2
    ((show degree _ ≤ 1 by compute_degree).trans_lt (by
      rw [show (X ^ 2 - X - 1 : ℤ[X]).degree = 2 by compute_degree!]
      norm_num))]
  simp [-eq_intCast, coeff_C]

open PowerSeries OMA in
theorem OMA.solution : type_of% @OMA.S_oeis_a192348.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 5 := ⟨n - 5, by omega⟩
    simp [A, w]
    ring
  rw [S_oeis_a192348.G, eq_mul_inv_iff_mul_eq (by simp)]
  ext (_ | _ | _ | _ | _ | n) <;> simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X,
    coeff_mul_C, ← map_ofNat (C : ℚ →+* _), A, w] <;> ring
