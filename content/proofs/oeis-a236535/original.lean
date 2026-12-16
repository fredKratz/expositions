import OMAStatements.S_oeis_a236535
import Mathlib

namespace OMA.S_oeis_a236535

lemma ctr_per (p : Fin 3 → ℤ) (k : ℕ) : ctr p (k + 3) = ctr p k := by
  have : (⟨(k + 3) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = ⟨k % 3, Nat.mod_lt _ (by norm_num)⟩ :=
    Fin.ext (by simp [Nat.add_mod_right])
  simp only [ctr, this]

lemma start_six (c : ℕ → ℤ) (hc : ∀ k, c (k + 3) = c k) (s : ℤ) (k : ℕ) :
    start c s (k + 6) = start c s k := by
  have h3 : c (k + 3) = c k := hc k
  have h4 : c (k + 4) = c (k + 1) := hc (k + 1)
  have h5 : c (k + 5) = c (k + 2) := hc (k + 2)
  have two : ∀ j, start c s (j + 2) = 2 * c (j + 1) - 2 * c j + start c s j := by
    intro j; simp only [start]; ring
  have a1 : start c s (k + 2) = 2 * c (k + 1) - 2 * c k + start c s k := two k
  have a2 : start c s (k + 4) = 2 * c (k + 3) - 2 * c (k + 2) + start c s (k + 2) := two (k + 2)
  have a3 : start c s (k + 6) = 2 * c (k + 5) - 2 * c (k + 4) + start c s (k + 4) := two (k + 4)
  rw [a3, a2, a1, h3, h4, h5]; ring

lemma ctr6 (p : Fin 3 → ℤ) (k : ℕ) : ctr p (k + 6) = ctr p k := by
  rw [show k + 6 = (k + 3) + 3 from rfl, ctr_per, ctr_per]

lemma radius_per (k : ℕ) : radius (k + 6) = radius k := by
  unfold radius
  rw [start_six (ctr place) (fun k => ctr_per place k), ctr6]

lemma radius_vals : radius 0 = 1 ∧ radius 1 = 1 ∧ radius 2 = 2 ∧ radius 3 = 1 ∧ radius 4 = 1 ∧ radius 5 = 2 := by
  simp [radius, start, ctr, place]

lemma sum6 (m : ℕ) : ∑ j ∈ Finset.range 6, radius (m + j) = 8 := by
  induction m with
  | zero =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := radius_vals
    simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, h5]
  | succ m ih =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, Nat.add_assoc,
      Nat.reduceAdd] at ih ⊢
    have := radius_per m
    linarith

lemma a_succ3 (n : ℕ) : a (n + 3) = a n + 8 := by
  unfold a
  rw [show 2 * (n + 3) = 2 * n + 6 by ring]
  have : ∑ k ∈ Finset.range (2 * n + 6), radius k =
      ∑ k ∈ Finset.range (2 * n), radius k + ∑ j ∈ Finset.range 6, radius (2 * n + j) :=
    Finset.sum_range_add _ _ _
  rw [this, sum6]

lemma a_vals : a 0 = 0 ∧ a 1 = 2 ∧ a 2 = 5 ∧ a 3 = 8 ∧ a 4 = 10 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := radius_vals
  have a0 : a 0 = 0 := by simp [a]
  have a1 : a 1 = 2 := by simp [a, Finset.sum_range_succ, h0, h1] <;> norm_num
  have a2 : a 2 = 5 := by simp [a, Finset.sum_range_succ, h0, h1, h2, h3] <;> norm_num
  have a3 := a_succ3 0
  have a4 := a_succ3 1
  refine ⟨a0, a1, a2, ?_, ?_⟩ <;> simp_all

lemma a_rec (m : ℕ) : a (m + 4) = a (m + 3) + a (m + 1) - a m := by
  have h1 := a_succ3 (m + 1)
  have h2 := a_succ3 m
  linarith

end OMA.S_oeis_a236535

theorem OMA.solution : type_of% @OMA.S_oeis_a236535.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ s _
    exact ⟨6, by norm_num, fun k => ⟨OMA.S_oeis_a236535.start_six _
      (fun k => OMA.S_oeis_a236535.ctr_per _ k) s k, OMA.S_oeis_a236535.ctr6 _ k, by omega⟩⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have := OMA.S_oeis_a236535.a_rec (m + 1)
    simpa using this
  · open PowerSeries OMA.S_oeis_a236535 in
    have e : ((X - 1) ^ 2 * (X ^ 2 + X + 1) : PowerSeries ℚ) = X ^ 4 - X ^ 3 - X ^ 1 + 1 := by ring
    have e2 : (X * (3 * X ^ 2 + 3 * X + 2) : PowerSeries ℚ) = C (3 : ℚ) * X ^ 3 + C (3 : ℚ) * X ^ 2 + C (2 : ℚ) * X ^ 1 := by
      simp only [map_ofNat]; ring
    rw [e, e2]
    ext n
    simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_C_mul,
      coeff_X_pow, coeff_one]
    obtain ⟨h0, h1, h2, h3, h4⟩ := a_vals
    rcases n with _ | _ | _ | _ | _ | n
    · simp
    · simp [h1]
    · simp [h1, h2] <;> norm_num
    · simp [h1, h2, h3, h0] <;> norm_num
    · simp [h1, h3, h4] <;> norm_num
    · have := a_rec (n + 1)
      have e5 : ((a (n + 5) : ℤ) : ℚ) - a (n + 4) - a (n + 2) + a (n + 1) = 0 := by
        have : (a (n + 5) : ℚ) = a (n + 4) + a (n + 2) - a (n + 1) := by exact_mod_cast this
        linarith
      simp
      linarith
