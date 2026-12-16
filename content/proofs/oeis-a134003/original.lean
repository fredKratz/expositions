import OMAStatements.S_oeis_a134003
import Mathlib

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a134003.main := by
  intro n hn hp
  rintro ⟨a, b, ha, hb, h⟩
  have key : ∀ (N u d : ℤ), 0 < N → 0 < u → u ^ 2 + d ^ 2 = N ^ 2 + (N + 5) ^ 2 →
      (N ^ 2 + (N + 5) ^ 2) ∣ u * (N + 5) + d * N →
      (u = N + 5 ∧ d ^ 2 = N ^ 2) ∨ (u = N ∧ d = -(N + 5)) := by
    intro N u d hN hu hud ⟨k, hk⟩
    have hPpos : 0 < N ^ 2 + (N + 5) ^ 2 := by positivity
    have hid : (u * (N + 5) + d * N) ^ 2 + (u * N - d * (N + 5)) ^ 2 =
        (N ^ 2 + (N + 5) ^ 2) ^ 2 := by
      have : (u * (N + 5) + d * N) ^ 2 + (u * N - d * (N + 5)) ^ 2 =
          (u ^ 2 + d ^ 2) * (N ^ 2 + (N + 5) ^ 2) := by ring
      rw [this, hud]; ring
    rw [hk] at hid
    have hk2 : k ^ 2 ≤ 1 := by
      by_contra hc
      have h2 : 2 ≤ k ^ 2 := by omega
      nlinarith [sq_nonneg (u * N - d * (N + 5)), mul_pos hPpos hPpos]
    have hk1 : k ≤ 1 := by nlinarith
    have hk0 : -1 ≤ k := by nlinarith
    have hcases : k = 0 ∨ k ^ 2 = 1 := by
      interval_cases k <;> simp
    rcases hcases with rfl | hk1'
    · right
      have h0 : u * (N + 5) + d * N = 0 := by rw [hk]; ring
      have hu2 : (u ^ 2 - N ^ 2) * (N ^ 2 + (N + 5) ^ 2) = 0 := by
        have : (u ^ 2 - N ^ 2) * (N ^ 2 + (N + 5) ^ 2) =
            u ^ 2 * (N + 5) ^ 2 - d ^ 2 * N ^ 2 + (u ^ 2 + d ^ 2 - (N ^ 2 + (N + 5) ^ 2)) * N ^ 2 := by ring
        rw [this, hud]
        have : u * (N + 5) = -(d * N) := by linarith
        have h3 : u ^ 2 * (N + 5) ^ 2 = d ^ 2 * N ^ 2 := by
          calc u ^ 2 * (N + 5) ^ 2 = (u * (N + 5)) ^ 2 := by ring
            _ = (-(d * N)) ^ 2 := by rw [this]
            _ = d ^ 2 * N ^ 2 := by ring
        rw [h3]; ring
      have hu3 : u ^ 2 - N ^ 2 = 0 := by
        rcases mul_eq_zero.mp hu2 with h4 | h4
        · exact h4
        · omega
      have huN : u = N := by nlinarith
      subst huN
      refine ⟨rfl, ?_⟩
      have : u * (u + 5 + d) = 0 := by linarith
      rcases mul_eq_zero.mp this with h4 | h4
      · omega
      · linarith
    · left
      have hz : (u * N - d * (N + 5)) ^ 2 = 0 := by
        have : ((N ^ 2 + (N + 5) ^ 2) * k) ^ 2 = (N ^ 2 + (N + 5) ^ 2) ^ 2 * k ^ 2 := by ring
        rw [this, hk1'] at hid
        linarith
      have hz' : u * N = d * (N + 5) := by
        have := pow_eq_zero_iff (two_ne_zero) |>.mp hz
        linarith
      have hd2 : (d ^ 2 - N ^ 2) * (N ^ 2 + (N + 5) ^ 2) = 0 := by
        have : (d ^ 2 - N ^ 2) * (N ^ 2 + (N + 5) ^ 2) =
            d ^ 2 * (N + 5) ^ 2 - u ^ 2 * N ^ 2 + (u ^ 2 + d ^ 2 - (N ^ 2 + (N + 5) ^ 2)) * N ^ 2 := by ring
        rw [this, hud]
        have h3 : u ^ 2 * N ^ 2 = d ^ 2 * (N + 5) ^ 2 := by
          calc u ^ 2 * N ^ 2 = (u * N) ^ 2 := by ring
            _ = (d * (N + 5)) ^ 2 := by rw [hz']
            _ = d ^ 2 * (N + 5) ^ 2 := by ring
        rw [h3]; ring
      have hd3 : d ^ 2 = N ^ 2 := by
        rcases mul_eq_zero.mp hd2 with h4 | h4
        · linarith
        · omega
      refine ⟨?_, hd3⟩
      have : u ^ 2 = (N + 5) ^ 2 := by linarith
      nlinarith
  have h' : (n : ℤ) * (n + 5) = a * (a + 5) + b * (b + 5) := by exact_mod_cast h
  have hP : Prime ((n : ℤ) ^ 2 + ((n : ℤ) + 5) ^ 2) := by
    have := Nat.prime_iff_prime_int.mp hp
    push_cast at this
    exact this
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have hud : ((a : ℤ) + b + 5) ^ 2 + ((a : ℤ) - b) ^ 2 = (n : ℤ) ^ 2 + ((n : ℤ) + 5) ^ 2 := by
    linear_combination (-2 : ℤ) * h'
  have hdvd : ((n : ℤ) ^ 2 + ((n : ℤ) + 5) ^ 2) ∣
      (((a : ℤ) + b + 5) * (n + 5) + (a - b) * n) * (((a : ℤ) + b + 5) * (n + 5) + (-(a - b)) * n) := by
    refine ⟨((a : ℤ) + b + 5) ^ 2 - n ^ 2, ?_⟩
    linear_combination (-(n : ℤ) ^ 2) * hud
  rcases hP.dvd_or_dvd hdvd with h1 | h1
  · rcases key n (a + b + 5) (a - b) hn' (by positivity) hud h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have hn2 : (n : ℤ) = a + b := by linarith
      rw [hn2] at e2
      have h4 : (4 : ℤ) * (a * b) = 0 := by linear_combination (-1 : ℤ) * e2
      have := mul_pos ha' hb'
      omega
    · linarith
  · rcases key n (a + b + 5) (-(a - b)) hn' (by positivity) (by rw [neg_sq]; exact hud) h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have hn2 : (n : ℤ) = a + b := by linarith
      rw [hn2] at e2
      have h4 : (4 : ℤ) * (a * b) = 0 := by linear_combination (-1 : ℤ) * e2
      have := mul_pos ha' hb'
      omega
    · linarith
