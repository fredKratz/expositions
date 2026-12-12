import OMAStatements.S_oeis_a248897

/-!
# Proof of OEIS A248897 (Bala's bilateral series for `2√3π/9`)

Write `P k n = ∏_{j=0}^{k} (3n + 3j + 1)` and `a k n = (-1)^|n| / P k n`, so that `S k = ∑' n, a k n`.

1. *Telescoping recurrence.* From `P (k+1) n = P k n * (3n + 3k + 4) = (3n + 1) * P k (n + 1)` we get
   `1 / P k n - 1 / P k (n + 1) = 3(k+1) / P (k+1) n`, hence
   `a (k+1) n = (a k n + a k (n + 1)) / (3(k+1))` since the sign flips under `n ↦ n + 1`.
   For `k ≥ 1` the series are absolutely summable (`|P k n| ≥ |P 1 n| ≥ n^2` off `{0, -1}`), and
   shifting the index gives `S (k+1) = 2 / (3(k+1)) * S k`, so `(3/2)^k k! S k` is constant.
2. *Base case `k = 1`.* Splitting `ℤ` into even and odd indices,
   `a 1 (2m) + a 1 (2m+1) = (1/18) (1/(m + 1/6) - 2/(m + 2/3) + 1/(m + 7/6))`, and pairing
   `m = ±(n+1)` turns the sum into the Mittag-Leffler expansion of the cotangent
   (`cot_series_rep'`), giving `S 1 = (π/18) (cot(π/6) - 2 cot(2π/3) + cot(7π/6)) = 4√3π/27`.
-/

namespace OMA.A248897Proof

open OMA.S_oeis_a248897

noncomputable section

/-- The denominator product `∏_{j=0}^{k} (3n + 3j + 1)`. -/
def P (k : ℕ) (n : ℤ) : ℝ := ∏ j ∈ Finset.range (k + 1), ((3 * n + 3 * j + 1 : ℤ) : ℝ)

/-- The `n`-th term of the `k`-th series. -/
def a (k : ℕ) (n : ℤ) : ℝ := (-1 : ℝ) ^ n.natAbs / P k n

lemma S_eq (k : ℕ) : S k = ∑' n : ℤ, a k n := rfl

lemma factor_ne_zero (n : ℤ) (j : ℕ) : ((3 * n + 3 * j + 1 : ℤ) : ℝ) ≠ 0 :=
  Int.cast_ne_zero.mpr (by omega)

lemma P_ne_zero (k : ℕ) (n : ℤ) : P k n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => factor_ne_zero n j

lemma one_le_abs_factor (n : ℤ) (j : ℕ) : 1 ≤ |((3 * n + 3 * j + 1 : ℤ) : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (by omega)

lemma P_succ (k : ℕ) (n : ℤ) : P (k + 1) n = P k n * (3 * (n : ℝ) + 3 * (k + 1) + 1) := by
  unfold P
  rw [Finset.prod_range_succ]
  push_cast
  ring

lemma P_succ' (k : ℕ) (n : ℤ) : P (k + 1) n = (3 * (n : ℝ) + 1) * P k (n + 1) := by
  unfold P
  rw [Finset.prod_range_succ', mul_comm]
  congr 1
  · (push_cast; ring)
  · refine Finset.prod_congr rfl fun j _ => ?_
    (push_cast; ring)

lemma P_one (n : ℤ) : P 1 n = (3 * (n : ℝ) + 1) * (3 * n + 4) := by
  unfold P
  rw [Finset.prod_range_succ, Finset.prod_range_one]
  push_cast
  ring

lemma abs_P_one_le (k : ℕ) (hk : 1 ≤ k) (n : ℤ) : |P 1 n| ≤ |P k n| := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    rw [P_succ k n, abs_mul]
    have hf : 1 ≤ |3 * (n : ℝ) + 3 * ((k : ℝ) + 1) + 1| := by
      have := one_le_abs_factor n (k + 1)
      convert this using 2
      (push_cast; ring)
    nlinarith [abs_nonneg (P k n)]

lemma summable_inv_abs_P_one : Summable (fun n : ℤ => 1 / |P 1 n|) := by
  have hg : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  refine Summable.of_norm_bounded_eventually hg ?_
  have hfin : ({0, -1} : Set ℤ).Finite := Set.toFinite _
  refine Filter.eventually_cofinite.mpr (hfin.subset ?_)
  intro n hn
  simp only [Set.mem_ofPred_eq, not_le] at hn
  by_contra hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
  obtain ⟨h0, h1⟩ := hne
  have hpos_int : n ^ 2 ≤ (3 * n + 1) * (3 * n + 4) := by
    rcases le_or_gt 1 n with h | h
    · nlinarith
    · have h2 : n ≤ -2 := by omega
      nlinarith
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast h0
  have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hP : (n : ℝ) ^ 2 ≤ P 1 n := by
    rw [P_one]
    exact_mod_cast hpos_int
  have hPpos : 0 < P 1 n := lt_of_lt_of_le hpos hP
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos hPpos] at hn
  exact absurd (one_div_le_one_div_of_le hpos hP) (not_le.mpr hn)

lemma summable_a (k : ℕ) (hk : 1 ≤ k) : Summable (a k) := by
  refine Summable.of_norm_bounded_eventually summable_inv_abs_P_one
    (Filter.Eventually.of_forall fun n => ?_)
  have h1 : |P 1 n| ≤ |P k n| := abs_P_one_le k hk n
  have h0 : 0 < |P 1 n| := abs_pos.mpr (P_ne_zero 1 n)
  rw [Real.norm_eq_abs, a, abs_div, abs_pow, abs_neg, abs_one, one_pow]
  exact one_div_le_one_div_of_le h0 h1

lemma sign_succ (n : ℤ) : (-1 : ℝ) ^ (n + 1).natAbs = -(-1 : ℝ) ^ n.natAbs := by
  rcases Int.even_or_odd n with h | h
  · rw [(Int.natAbs_odd.mpr h.add_one).neg_one_pow, (Int.natAbs_even.mpr h).neg_one_pow]
  · rw [(Int.natAbs_even.mpr h.add_one).neg_one_pow, (Int.natAbs_odd.mpr h).neg_one_pow, neg_neg]

lemma a_succ (k : ℕ) (n : ℤ) :
    a (k + 1) n = (a k n + a k (n + 1)) / (3 * ((k : ℝ) + 1)) := by
  have hY := P_ne_zero k (n + 1)
  have hc0 : (3 * (n : ℝ) + 1) ≠ 0 := by
    have h := factor_ne_zero n 0
    push_cast at h
    simpa using h
  have hc1 : (3 * (n : ℝ) + 3 * ((k : ℝ) + 1) + 1) ≠ 0 := by
    have h := factor_ne_zero n (k + 1)
    push_cast at h
    exact h
  have hk : (3 * ((k : ℝ) + 1)) ≠ 0 := by positivity
  have hX0 := P_ne_zero k n
  have hrel : P k n * (3 * (n : ℝ) + 3 * ((k : ℝ) + 1) + 1) = (3 * (n : ℝ) + 1) * P k (n + 1) :=
    (P_succ k n).symm.trans (P_succ' k n)
  unfold a
  rw [sign_succ, P_succ k n, div_add_div _ _ hX0 hY, div_div,
    div_eq_div_iff (mul_ne_zero hX0 hc1) (mul_ne_zero (mul_ne_zero hX0 hY) hk)]
  linear_combination ((-1 : ℝ) ^ n.natAbs * P k n) * hrel

lemma S_succ (k : ℕ) (hk : 1 ≤ k) : S (k + 1) = 2 / (3 * ((k : ℝ) + 1)) * S k := by
  have hs := summable_a k hk
  have hs' : Summable (fun n : ℤ => a k (n + 1)) :=
    hs.comp_injective (add_left_injective (1 : ℤ))
  have hshift : ∑' n : ℤ, a k (n + 1) = ∑' n : ℤ, a k n := by
    have := (Equiv.addRight (1 : ℤ)).tsum_eq (a k)
    simpa only [Equiv.coe_addRight] using this
  rw [S_eq (k + 1), S_eq k]
  simp_rw [a_succ k]
  rw [tsum_div_const, hs.tsum_add hs', hshift]
  ring

/-! ## The base case `k = 1` via the cotangent expansion -/

lemma hasSum_int_even_add_odd {f : ℤ → ℂ} {x y : ℂ}
    (he : HasSum (fun m : ℤ => f (2 * m)) x) (ho : HasSum (fun m : ℤ => f (2 * m + 1)) y) :
    HasSum f (x + y) := by
  have h2 : Function.Injective (fun m : ℤ => 2 * m) := mul_right_injective₀ (two_ne_zero' ℤ)
  have h2' : Function.Injective (fun m : ℤ => 2 * m + 1) := (add_left_injective 1).comp h2
  have he' := h2.hasSum_range_iff.2 he
  have ho' := h2'.hasSum_range_iff.2 ho
  refine he'.add_isCompl ?_ ho'
  constructor
  · rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    simp only at hq
    omega
  · rw [codisjoint_iff_le_sup]
    intro n _
    rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
    · exact Or.inl ⟨m, rfl⟩
    · exact Or.inr ⟨m, rfl⟩

/-- Complexified terms of the first series. -/
def tc (n : ℤ) : ℂ := ((a 1 n : ℝ) : ℂ)

/-- Even plus odd terms. -/
def u (m : ℤ) : ℂ := tc (2 * m) + tc (2 * m + 1)

lemma a_one_even (m : ℤ) : a 1 (2 * m) = 1 / ((6 * (m : ℝ) + 1) * (6 * m + 4)) := by
  unfold a
  rw [P_one, (Int.natAbs_even.mpr (even_two_mul m)).neg_one_pow]
  push_cast
  ring

lemma a_one_odd (m : ℤ) : a 1 (2 * m + 1) = -1 / ((6 * (m : ℝ) + 4) * (6 * m + 7)) := by
  unfold a
  rw [P_one, (Int.natAbs_odd.mpr (odd_two_mul_add_one m)).neg_one_pow]
  push_cast
  ring

lemma u_eq (m : ℤ) : u m =
    (1 / 18 : ℂ) * (1 / ((1 / 6 : ℂ) + m) - 2 / ((2 / 3 : ℂ) + m) + 1 / ((7 / 6 : ℂ) + m)) := by
  unfold u tc
  rw [a_one_even, a_one_odd]
  push_cast
  have h1 : (6 * (m : ℂ) + 1) ≠ 0 := by
    have : (6 * m + 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  have h4 : (6 * (m : ℂ) + 4) ≠ 0 := by
    have : (6 * m + 4 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  have h7 : (6 * (m : ℂ) + 7) ≠ 0 := by
    have : (6 * m + 7 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  have e1 : (1 / 6 : ℂ) + m = (6 * m + 1) / 6 := by ring
  have e2 : (2 / 3 : ℂ) + m = (6 * m + 4) / 6 := by ring
  have e3 : (7 / 6 : ℂ) + m = (6 * m + 7) / 6 := by ring
  rw [e1, e2, e3]
  field_simp
  ring

lemma mem_ic (c d : ℤ) (hd : d ≠ 0) (h : ∀ n : ℤ, d * n ≠ c) :
    ((c : ℂ) / d) ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n, hn⟩
  apply h n
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have : (d : ℂ) * n = c := by
    rw [hn]
    field_simp
  exact_mod_cast this

lemma mem1 : (1 / 6 : ℂ) ∈ Complex.integerComplement := by
  have := mem_ic 1 6 (by norm_num) (fun n => by omega)
  push_cast at this
  exact this

lemma mem2 : (2 / 3 : ℂ) ∈ Complex.integerComplement := by
  have := mem_ic 2 3 (by norm_num) (fun n => by omega)
  push_cast at this
  exact this

lemma mem3 : (7 / 6 : ℂ) ∈ Complex.integerComplement := by
  have := mem_ic 7 6 (by norm_num) (fun n => by omega)
  push_cast at this
  exact this

lemma cot1 : Complex.cot ((Real.pi : ℂ) * (1 / 6)) = ((Real.sqrt 3 / 2 / (1 / 2) : ℝ) : ℂ) := by
  rw [show ((Real.pi : ℂ) * (1 / 6)) = ((Real.pi / 6 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cot, Real.cot_eq_cos_div_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]

lemma cot2 : Complex.cot ((Real.pi : ℂ) * (2 / 3)) =
    ((-(1 / 2) / (Real.sqrt 3 / 2) : ℝ) : ℂ) := by
  rw [show ((Real.pi : ℂ) * (2 / 3)) = ((Real.pi - Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cot, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three]

lemma cot3 : Complex.cot ((Real.pi : ℂ) * (7 / 6)) =
    ((-(Real.sqrt 3 / 2) / -(1 / 2) : ℝ) : ℂ) := by
  rw [show ((Real.pi : ℂ) * (7 / 6)) = ((Real.pi / 6 + Real.pi : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cot, Real.cot_eq_cos_div_sin, Real.cos_add_pi, Real.sin_add_pi,
    Real.cos_pi_div_six, Real.sin_pi_div_six]

lemma hC {x : ℂ} (hx : x ∈ Complex.integerComplement) :
    ∑' n : ℕ, cotTerm x n = (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x) - 1 / x :=
  (cot_series_rep' hx).symm

lemma S_one : S 1 = 4 * Real.sqrt 3 * Real.pi / 27 := by
  have hsa := summable_a 1 le_rfl
  have hst : Summable tc := Complex.summable_ofReal.mpr hsa
  have hse : Summable (fun m : ℤ => tc (2 * m)) :=
    hst.comp_injective (mul_right_injective₀ (two_ne_zero' ℤ))
  have hso : Summable (fun m : ℤ => tc (2 * m + 1)) :=
    hst.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℤ)))
  have hsu : Summable u := hse.add hso
  have h1 : ∑' n, tc n = ∑' m, u m := by
    rw [(hasSum_int_even_add_odd hse.hasSum hso.hasSum).tsum_eq, ← hse.tsum_add hso]
    rfl
  have hsu1 : Summable (fun n : ℕ => u (n + 1)) :=
    hsu.comp_injective (fun p q h => by simpa using h)
  have hsu2 : Summable (fun n : ℕ => u (-(n + 1))) :=
    hsu.comp_injective (fun p q h => by simpa using h)
  have h2 := tsum_of_add_one_of_neg_add_one hsu1 hsu2
  have hpair : ∀ n : ℕ, u (n + 1) + u (-(n + 1)) =
      (1 / 18 : ℂ) * (cotTerm (1 / 6) n - 2 * cotTerm (2 / 3) n + cotTerm (7 / 6) n) := by
    intro n
    rw [u_eq, u_eq]
    simp only [cotTerm]
    push_cast
    ring
  have s1 := summable_cotTerm mem1
  have s2 := summable_cotTerm mem2
  have s3 := summable_cotTerm mem3
  have hsum : ∑' n : ℕ, (u (n + 1) + u (-(n + 1))) =
      (1 / 18 : ℂ) * (((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (1 / 6)) - 1 / (1 / 6))
        - 2 * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (2 / 3)) - 1 / (2 / 3))
        + ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (7 / 6)) - 1 / (7 / 6))) := by
    rw [tsum_congr hpair, tsum_mul_left, (s1.sub (s2.mul_left 2)).tsum_add s3,
      s1.tsum_sub (s2.mul_left 2), tsum_mul_left, hC mem1, hC mem2, hC mem3]
  have hu0 : u 0 = (1 / 18 : ℂ) * (1 / (1 / 6) - 2 / (2 / 3) + 1 / (7 / 6)) := by
    rw [u_eq]
    push_cast
    ring
  have hkey : ((S 1 : ℝ) : ℂ) = (((1 / 18 : ℝ) * (Real.pi * (Real.sqrt 3 / 2 / (1 / 2))
      - 2 * (Real.pi * (-(1 / 2) / (Real.sqrt 3 / 2)))
      + Real.pi * (-(Real.sqrt 3 / 2) / -(1 / 2))) : ℝ) : ℂ) := by
    rw [S_eq, Complex.ofReal_tsum]
    change ∑' n, tc n = _
    rw [h1, h2, add_right_comm, ← hsu1.tsum_add hsu2, hsum, hu0, cot1, cot2, cot3]
    push_cast
    ring
  have hreal := Complex.ofReal_injective hkey
  rw [hreal]
  have hs1 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs0 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp
  nlinarith [hs1, Real.pi_pos]

theorem main_proof : ∀ k : ℕ, 1 ≤ k →
    2 * Real.sqrt 3 * Real.pi / 9 = (3 / 2 : ℝ) ^ k * k.factorial * S k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    rw [S_one, pow_one, Nat.factorial_one, Nat.cast_one]
    ring
  | succ k hk ih =>
    rw [ih, S_succ k hk, Nat.factorial_succ]
    push_cast
    field_simp
    ring

end

end OMA.A248897Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a248897.main :=
  OMA.A248897Proof.main_proof
