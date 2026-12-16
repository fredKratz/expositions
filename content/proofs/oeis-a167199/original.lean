import OMAStatements.S_oeis_a167199
import Mathlib

namespace OMA.S_oeis_a167199

open PowerSeries

@[simp] lemma cc2 : constantCoeff (2 : ℚ⟦X⟧) = 2 := by simpa using map_natCast (constantCoeff (R := ℚ)) 2

lemma vanish (u : ℚ⟦X⟧) (hu : IsUnit u) (D : ℕ → ℚ⟦X⟧)
    (h : ∀ k, u * D k = X ^ 2 * D (k + 1)) : ∀ k, D k = 0 := by
  have key : ∀ m k, (X : ℚ⟦X⟧) ^ m ∣ D k := by
    intro m
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      have h2 : (X : ℚ⟦X⟧) ^ (m + 2) ∣ u * D k := by
        rw [h k, pow_add, mul_comm (X ^ m)]; exact mul_dvd_mul_left _ (ih (k + 1))
      exact (pow_dvd_pow _ (by omega : m + 1 ≤ m + 2)).trans (hu.dvd_mul_left.1 h2)
  intro k
  ext n
  simpa using X_pow_dvd_iff.1 (key (n + 1) k) n (by omega)

end OMA.S_oeis_a167199

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a167199.main := by
  intro G h0 h
  have cc2 := OMA.S_oeis_a167199.cc2
  have hc : constantCoeff (2 + 4 * X + X ^ 2 : ℚ⟦X⟧) ≠ 0 := by simp
  set H : ℚ⟦X⟧ := 2 * (1 + X) * (2 + 4 * X + X ^ 2)⁻¹ with hHdef
  have hH : (2 + 4 * X + X ^ 2 : ℚ⟦X⟧) * H = 2 * (1 + X) := by
    rw [hHdef]
    linear_combination (2 * (1 + X)) * PowerSeries.mul_inv_cancel _ hc
  have c2 : (C (2 : ℚ) : ℚ⟦X⟧) = 2 := map_ofNat C 2
  have c4 : (C (4 : ℚ) : ℚ⟦X⟧) = 4 := map_ofNat C 4
  have hE : ∀ k, (2 * (1 + X) ^ 2 : ℚ⟦X⟧) * (G k - H) = X ^ 2 * (G (k + 1) - H) := by
    intro k
    have hk := h k
    rw [c2] at hk
    linear_combination hk - hH
  have hu : IsUnit (2 * (1 + X) ^ 2 : ℚ⟦X⟧) := PowerSeries.isUnit_iff_constantCoeff.2 (by simp)
  have hz := OMA.S_oeis_a167199.vanish _ hu (fun k => G k - H) hE 0
  rw [c2, c4, sub_eq_zero.1 hz]
  linear_combination hH
