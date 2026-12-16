import OMAStatements.S_oeis_a281627
import Mathlib

/-!
OEIS A281627. If `σ(φ(k))` is prime then `k > 2` (`σ(φ(k)) ≤ 1` otherwise), so `φ(k) = 2 ^ e * m` with
`m` odd. Then `σ(φ(k)) = σ(2 ^ e) σ(m)` is prime, so one factor is `1`: `σ(m) = 1` gives `m = 1` and the
prime is `σ(2 ^ e) = 2 ^ (e + 1) - 1`, while `σ(2 ^ e) = 1` gives `e = 0`, so `φ(k)` is odd, impossible.
Conversely `σ(φ(2 ^ m)) = σ(2 ^ (m - 1)) = 2 ^ m - 1`. Same argument as the earlier proof.
-/

open ArithmeticFunction

lemma OMA.s2 (e : ℕ) : sigma 1 (2 ^ e) = 2 ^ (e + 1) - 1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq le_rfl, Nat.div_one]

theorem OMA.solution : type_of% @OMA.S_oeis_a281627.main := by
  ext q
  refine ⟨fun ⟨hq, k, hk⟩ => ⟨hq, ?_⟩, fun ⟨hq, m, hm⟩ => ⟨hq, 2 ^ m, ?_⟩⟩
  · rcases Nat.lt_or_ge 2 k with h2 | h2
    · obtain ⟨e, m, hm, hn⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.totient_pos.2 (by omega : 0 < k)).ne'
      have := Nat.totient_even h2
      rw [hn, isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_two_left.2 hm).pow_left e)] at hk
      rcases Nat.prime_mul_iff.1 (hk ▸ hq) with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [sigma_eq_one_iff] at h
      · subst h
        exact ⟨e + 1, by rw [← hk, OMA.s2]; simp⟩
      · simp_all [← Nat.not_even_iff_odd]
    · interval_cases k <;> simp at hk <;> subst hk <;> norm_num at hq
  · obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by rcases m with _ | _ <;> simp_all [Nat.not_prime_zero]⟩
    rw [Nat.totient_prime_pow_succ Nat.prime_two, hm]
    simp [OMA.s2]
