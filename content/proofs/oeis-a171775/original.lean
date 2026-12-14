import OMAStatements.S_oeis_a171775

/-!
# A171775: a counterexample at n = 18

Credit: @CubeJerry. The original sequence is due to James G. Merickel,
the general equality conjecture to Max Alekseyev, and the canonical
Lean statement to @gaudinfrederic. The conjectured value 2^272 is not
a fourteen-digit palindrome in any base. The exact definitions are unchanged.
-/

/- A171775Palindrome -/
section
namespace A171775Palindrome

theorem base_add_one_dvd {b n : ℕ}
    (p : (Nat.digits b n).Palindrome) (h : Even (Nat.digits b n).length) :
    b + 1 ∣ n := by
  have hd : ((b + 1 : ℕ) : ℤ) ∣ (b : ℤ) - (-1) := by
    norm_num
  apply (Nat.dvd_iff_dvd_ofDigits (b + 1) b (-1 : ℤ) hd n).2
  rw [Nat.ofDigits_neg_one]
  let dig := (Nat.digits b n).map fun m : ℕ => (m : ℤ)
  replace h : Even dig.length := by rwa [List.length_map]
  refine ⟨0, (?_ : dig.alternatingSum = 0)⟩
  have heq := dig.alternatingSum_reverse
  rw [(p.map _).reverse_eq, _root_.pow_succ', h.neg_one_pow, mul_one,
    neg_one_zsmul] at heq
  exact eq_zero_of_neg_eq heq.symm

end A171775Palindrome
end

/- A171775Base -/
section
namespace A171775Base

/-- The size of a fourteen-digit expansion narrows a possible power-of-two
divisor `b+1` to the single value `2^20`. -/
lemma base_of_bounds {b : ℕ} (hdiv : b + 1 ∣ 2 ^ 272)
    (hlo : b ^ 13 ≤ 2 ^ 272) (hhi : 2 ^ 272 < b ^ 14) :
    b = 1048575 := by
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have hrlo : 20 ≤ r := by
    by_contra hn
    have hp : (2 : ℕ) ^ r ≤ 2 ^ 19 := pow_le_pow_right' (by decide) (by omega)
    have hb : b ≤ 524287 := by norm_num at hp; omega
    have hpow := pow_le_pow_left' hb 14
    have hc : (524287 : ℕ) ^ 14 < 2 ^ 272 := by decide +kernel
    exact (lt_irrefl (2 ^ 272)) (lt_trans (lt_of_lt_of_le hhi hpow) hc)
  have hrhi : r ≤ 20 := by
    by_contra hn
    have hp : (2 : ℕ) ^ 21 ≤ 2 ^ r := pow_le_pow_right' (by decide) (by omega)
    have hb : 2097151 ≤ b := by norm_num at hp; omega
    have hpow := pow_le_pow_left' hb 13
    have hc : 2 ^ 272 < (2097151 : ℕ) ^ 13 := by decide +kernel
    exact (not_lt_of_ge (le_trans hpow hlo)) hc
  have hr20 : r = 20 := by omega
  rw [hr20] at hr
  norm_num at hr
  omega

lemma base_of_length {b : ℕ} (hb : 2 ≤ b)
    (hlen : (Nat.digits b (2 ^ 272)).length = 14)
    (hdiv : b + 1 ∣ 2 ^ 272) : b = 1048575 := by
  apply base_of_bounds hdiv
  · exact (Nat.lt_digits_length_iff (by omega) (2 ^ 272)).mp (by omega)
  · exact (Nat.digits_length_le_iff (by omega) (2 ^ 272)).mp (by omega)

end A171775Base
end

/- A171775Cert -/
section
namespace A171775Cert

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem not_palindrome :
    ¬ List.Palindrome (Nat.digits 1048575 (2 ^ 272)) := by
  decide +kernel

end A171775Cert
end

/- A171775Bridge -/
section
namespace A171775Bridge
open OMA.S_oeis_a171775

theorem refutes_conjecture (hbad : ¬ palInSomeBase (2 ^ 272) 14) :
    ¬ (∀ n : ℕ, 7 ≤ n → sInf (goodSet n) = 2 ^ ((n - 1) * (n - 2))) := by
  intro h
  have he : sInf (goodSet 18) = 2 ^ 272 := by
    exact h 18 (by decide)
  have hn : (goodSet 18).Nonempty := by
    by_contra hne
    have hemp : goodSet 18 = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hemp] at he
    have he0 : 0 = (2 : ℕ) ^ 272 := by simpa using he
    exact (pow_ne_zero 272 (by decide : (2 : ℕ) ≠ 0)) he0.symm
  have hm := Nat.sInf_mem hn
  rw [he] at hm
  exact hbad (hm 14 (by norm_num))

end A171775Bridge
end

/- A171775Final -/
section
namespace A171775Final
open OMA.S_oeis_a171775

theorem no_fourteen_digit_palindrome : ¬ palInSomeBase (2 ^ 272) 14 := by
  rintro ⟨b, hb, hlen, hpal⟩
  have hdiv : b + 1 ∣ 2 ^ 272 :=
    A171775Palindrome.base_add_one_dvd hpal (by rw [hlen]; decide)
  have hbase := A171775Base.base_of_length hb hlen hdiv
  subst b
  exact A171775Cert.not_palindrome hpal

theorem disproof :
    ¬ (∀ n : ℕ, 7 ≤ n → sInf (goodSet n) = 2 ^ ((n - 1) * (n - 2))) :=
  A171775Bridge.refutes_conjecture no_fourteen_digit_palindrome

end A171775Final
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a171775.main) :=
  A171775Final.disproof
