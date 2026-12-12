import OMAStatements.S_oeis_a230267
import Mathlib

open OMA.S_oeis_a230267 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a230267.main := by
  have h (n : ℕ) : a (n+8) = a (n+7) + a (n+6) - a (n+4) - a (n+3) + a (n+2) := by
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ n = 6*q+r := ⟨n/6, n%6, by omega⟩
    interval_cases r <;>
    simp [a, d, d2, add_assoc, show ∀ c, (6*q+c)%6 = c%6 by omega,
      show ∀ c, (6*q+c)%3 = c%3 by omega, show ∀ c, (6*q+c)%2 = c%2 by omega,
      show ∀ c : ℤ, (6*(q:ℤ)+c) % 3 = c % 3 by omega, show ∀ c : ℤ, (6*(q:ℤ)+c) % 6 = c % 6 by omega,
      show (6*(q:ℤ)) % 3 = 0 by omega, show (6*(q:ℤ)) % 6 = 0 by omega] <;> ring
  rw [show ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3) : ℤ⟦X⟧) = 1 - X - X^2 + X^4 + X^5 - X^6 by ring]
  ext (_ | _ | _ | _ | _ | _ | _ | _ | n) <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
    ← map_ofNat (C : ℤ →+* _), -eq_intCast] <;>
  first | linarith [h n] | simp [a, d, d2]
