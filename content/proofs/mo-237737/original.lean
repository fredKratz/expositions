import OMAStatements.S_mo_237737

namespace OMA.S_mo_237737.Proof

lemma pellPair_pos (n : ℕ) : 1 ≤ (pellPair n).1 ∧ 0 ≤ (pellPair n).2 := by
  induction n with
  | zero => simp [pellPair]
  | succ n ih =>
    simp only [pellPair]
    omega

lemma pellPair_succ_snd (n : ℕ) : (pellPair n).2 < (pellPair (n + 1)).2 := by
  have h := (pellPair_pos n).1
  simp only [pellPair]
  omega

lemma pellPair_eq (n : ℕ) :
    (pellPair n).1 ^ 2 - 2 * (pellPair n).2 ^ 2 = (-1 : ℤ) ^ n := by
  induction n with
  | zero => norm_num [pellPair]
  | succ n ih =>
    simp only [pellPair, pow_succ]
    nlinarith [ih]

lemma pellPair_odd (n : ℕ) : (pellPair n).1 % 2 = 1 := by
  induction n with
  | zero => simp [pellPair]
  | succ n ih =>
    simp only [pellPair]
    omega

lemma pell_descent :
    ∀ k : ℕ, ∀ m y : ℤ, y.toNat = k → 1 ≤ m → 0 ≤ y →
      (m ^ 2 - 2 * y ^ 2 = 1 ∨ m ^ 2 - 2 * y ^ 2 = -1) →
      ∃ n : ℕ, pellPair n = (m, y) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro m y hk hm hy hd
    by_cases hy0 : y = 0
    · subst hy0
      have hm1 : m = 1 := by
        rcases hd with h1 | h1 <;> nlinarith
      subst hm1
      exact ⟨0, rfl⟩
    · have hy1 : 1 ≤ y := by omega
      let m' : ℤ := 2 * y - m
      let y' : ℤ := m - y
      have hm_ge_y : y ≤ m := by
        rcases hd with h1 | h1 <;> nlinarith
      have hm_lt_2y : m < 2 * y := by
        rcases hd with h1 | h1 <;> nlinarith
      have hm' : 1 ≤ m' := by dsimp [m']; omega
      have hy'0 : 0 ≤ y' := by dsimp [y']; omega
      have hy'_lt : y' < y := by dsimp [y']; omega
      have hd' : m' ^ 2 - 2 * y' ^ 2 = 1 ∨ m' ^ 2 - 2 * y' ^ 2 = -1 := by
        have hid : m' ^ 2 - 2 * y' ^ 2 = -(m ^ 2 - 2 * y ^ 2) := by
          dsimp [m', y']; ring
        rw [hid]
        rcases hd with h1 | h1
        · right; linarith
        · left; linarith
      have hk' : y'.toNat < k := by omega
      obtain ⟨n, hn⟩ := ih y'.toNat hk' m' y' rfl hm' hy'0 hd'
      refine ⟨n + 1, ?_⟩
      simp only [pellPair, hn]
      ext <;> dsimp [m', y'] <;> omega

lemma sqrt_two_bounds : (1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

end OMA.S_mo_237737.Proof

open OMA.S_mo_237737 OMA.S_mo_237737.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_237737.main := by
  have h1 : Irrational (Real.sqrt 2 / 2) := by
    simpa using irrational_sqrt_two.div_natCast (m := 2) (by norm_num)
  have h2 : ∀ a b : ℤ, (1 : ℝ) / 2 ≠ (a : ℝ) * (Real.sqrt 2 / 2) + (b : ℝ) := by
    intro a b hab
    by_cases ha : a = 0
    · subst ha
      simp only [Int.cast_zero, zero_mul, zero_add] at hab
      have hbad : (1 : ℤ) = 2 * b := by
        have : ((1 : ℤ) : ℝ) = ((2 * b : ℤ) : ℝ) := by
          push_cast
          linarith
        exact Int.cast_injective this
      omega
    · exact ((h1.intCast_mul ha).add_intCast b).ne_rational 1 2 (by simpa using hab.symm)
  have h3 : StrictMono (fun n => (pellPair n).2) :=
    strictMono_nat_of_lt_succ pellPair_succ_snd
  have h4 : ∀ q : ℤ, qualifies q ↔
      ∃ n : ℕ, (q.natAbs : ℤ) = (pellPair n).2 := by
    intro q
    constructor
    · rintro ⟨k, hk⟩
      by_cases hq0 : q = 0
      · subst hq0
        exact ⟨0, rfl⟩
      · set y : ℤ := (q.natAbs : ℤ)
        have hy1 : 1 ≤ y := by
          have : 0 < q.natAbs := Int.natAbs_pos.mpr hq0
          omega
        have hqy : q = y ∨ q = -y := Int.natAbs_eq q |>.imp id id
        have hq_abs : |(q : ℝ)| = (y : ℝ) := by
          rcases hqy with hqeq | hqeq
          · rw [hqeq, abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ y))]
          · rw [hqeq]; push_cast
            rw [abs_neg, abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ y))]
        let m : ℤ := if q = y then 2 * k - 1 else 1 - 2 * k
        have hm_eq : |(q : ℝ) * (Real.sqrt 2 / 2) + 1 / 2 - (k : ℝ)| =
            |(m : ℝ) - (y : ℝ) * Real.sqrt 2| / 2 := by
          rcases hqy with hqeq | hqeq
          · have hm_val : m = 2 * k - 1 := if_pos hqeq
            rw [hqeq, hm_val]
            have hsub : (y : ℝ) * (Real.sqrt 2 / 2) + 1 / 2 - (k : ℝ) =
                -(((2 * (k : ℝ) - 1) - (y : ℝ) * Real.sqrt 2) / 2) := by ring
            push_cast
            rw [hsub, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          · have hne : q ≠ y := by omega
            have hm_val : m = 1 - 2 * k := if_neg hne
            rw [hqeq, hm_val]
            have hsub : (-(y : ℝ)) * (Real.sqrt 2 / 2) + 1 / 2 - (k : ℝ) =
                ((1 - 2 * (k : ℝ)) - (y : ℝ) * Real.sqrt 2) / 2 := by ring
            push_cast
            rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [hq_abs, hm_eq] at hk
        have hprod : (y : ℝ) * |(m : ℝ) - (y : ℝ) * Real.sqrt 2| < 1 / 2 := by linarith
        have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1
        have hs_lo : (1 : ℝ) < Real.sqrt 2 := sqrt_two_bounds.1
        have hs_hi : Real.sqrt 2 < 3 / 2 := sqrt_two_bounds.2
        have hdiff_lt : |(m : ℝ) - (y : ℝ) * Real.sqrt 2| < 1 / (2 * (y : ℝ)) := by
          rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (y : ℝ))]
          linarith
        have hdiff_half : |(m : ℝ) - (y : ℝ) * Real.sqrt 2| < 1 / 2 := by
          have : 1 / (2 * (y : ℝ)) ≤ 1 / 2 := by
            apply one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        have hmR_pos : (0 : ℝ) < (m : ℝ) := by
          have h1 : - (1 / 2 : ℝ) < (m : ℝ) - (y : ℝ) * Real.sqrt 2 :=
            (abs_lt.mp hdiff_half).1
          nlinarith
        have hm1 : 1 ≤ m := by
          have : (0 : ℤ) < m := Int.cast_lt.mp (by exact_mod_cast hmR_pos)
          omega
        have hsum_lt : |(m : ℝ) + (y : ℝ) * Real.sqrt 2| <
            2 * (y : ℝ) * Real.sqrt 2 + 1 / (2 * (y : ℝ)) := by
          have hpos_sum : 0 ≤ (m : ℝ) + (y : ℝ) * Real.sqrt 2 := by positivity
          rw [abs_of_nonneg hpos_sum]
          have h1 : (m : ℝ) - (y : ℝ) * Real.sqrt 2 < 1 / (2 * (y : ℝ)) :=
            (abs_lt.mp hdiff_lt).2
          linarith
        have hsq_abs : |(m : ℝ) ^ 2 - 2 * (y : ℝ) ^ 2| < 2 := by
          have hfac : (m : ℝ) ^ 2 - 2 * (y : ℝ) ^ 2 =
              ((m : ℝ) - (y : ℝ) * Real.sqrt 2) * ((m : ℝ) + (y : ℝ) * Real.sqrt 2) := by
            have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            nlinarith [hsq]
          rw [hfac, abs_mul]
          have hnn1 : 0 ≤ |(m : ℝ) - (y : ℝ) * Real.sqrt 2| := abs_nonneg _
          have hnn2 : 0 ≤ |(m : ℝ) + (y : ℝ) * Real.sqrt 2| := abs_nonneg _
          have hmul_lt : |(m : ℝ) - (y : ℝ) * Real.sqrt 2| * |(m : ℝ) + (y : ℝ) * Real.sqrt 2| <
              (1 / (2 * (y : ℝ))) * (2 * (y : ℝ) * Real.sqrt 2 + 1 / (2 * (y : ℝ))) := by
            nlinarith [hdiff_lt, hsum_lt, hnn1, hnn2]
          have hcalc : (1 / (2 * (y : ℝ))) * (2 * (y : ℝ) * Real.sqrt 2 + 1 / (2 * (y : ℝ))) =
              Real.sqrt 2 + 1 / (4 * (y : ℝ) ^ 2) := by
            have hy_ne : (y : ℝ) ≠ 0 := by linarith
            field_simp [hy_ne]
            ring
          have hy_sq : (1 : ℝ) ≤ (y : ℝ) ^ 2 := by nlinarith
          have hinv : 1 / (4 * (y : ℝ) ^ 2) ≤ 1 / 4 := by
            apply one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        have hd_int : |m ^ 2 - 2 * y ^ 2| < 2 := by
          have : ((|m ^ 2 - 2 * y ^ 2| : ℤ) : ℝ) < (2 : ℤ) := by
            push_cast
            exact hsq_abs
          exact Int.cast_lt.mp this
        have hm_odd : m % 2 = 1 := by
          dsimp [m]; split_ifs <;> omega
        have hd_ne_zero : m ^ 2 - 2 * y ^ 2 ≠ 0 := by
          intro hz
          have hmod := congrArg (fun z : ℤ => z % 2) hz
          norm_num [Int.sub_emod, pow_two, Int.mul_emod, hm_odd] at hmod
        have hd_pm : m ^ 2 - 2 * y ^ 2 = 1 ∨ m ^ 2 - 2 * y ^ 2 = -1 := by
          rw [abs_lt] at hd_int
          omega
        obtain ⟨n, hn⟩ := pell_descent y.toNat m y rfl hm1 (by omega) hd_pm
        exact ⟨n, by rw [hn]⟩
    · rintro ⟨n, hn⟩
      by_cases hq0 : q = 0
      · subst hq0
        refine ⟨0, ?_⟩
        norm_num
      · set x : ℤ := (pellPair n).1
        set y : ℤ := (pellPair n).2
        have hx1 : 1 ≤ x := (pellPair_pos n).1
        have hy1 : 1 ≤ y := by
          have : 0 < q.natAbs := Int.natAbs_pos.mpr hq0
          omega
        have hpel : x ^ 2 - 2 * y ^ 2 = (-1 : ℤ) ^ n := pellPair_eq n
        have hx_ge_y : y ≤ x := by
          have h1 : (-1 : ℤ) ^ n ≥ -1 := by
            rcases neg_one_pow_eq_or ℤ n with h | h <;> rw [h] <;> omega
          nlinarith
        have hs_lo : (1 : ℝ) < Real.sqrt 2 := sqrt_two_bounds.1
        have hsum_gt : 2 * (y : ℝ) < (x : ℝ) + (y : ℝ) * Real.sqrt 2 := by
          have hxR : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_ge_y
          have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1
          nlinarith
        have hpelR : |(x : ℝ) - (y : ℝ) * Real.sqrt 2| * ((x : ℝ) + (y : ℝ) * Real.sqrt 2) = 1 := by
          have hfac : ((x : ℝ) - (y : ℝ) * Real.sqrt 2) * ((x : ℝ) + (y : ℝ) * Real.sqrt 2) =
              ((-1 : ℤ) ^ n : ℝ) := by
            have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            have hpR : (x : ℝ) ^ 2 - 2 * (y : ℝ) ^ 2 = ((-1 : ℤ) ^ n : ℝ) := by
              exact_mod_cast hpel
            nlinarith
          have hpos : 0 < (x : ℝ) + (y : ℝ) * Real.sqrt 2 := by
            have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1
            nlinarith
          have habs_fac : |((x : ℝ) - (y : ℝ) * Real.sqrt 2) * ((x : ℝ) + (y : ℝ) * Real.sqrt 2)| = 1 := by
            rw [hfac]
            simp [abs_pow]
          rw [abs_mul, abs_of_pos hpos] at habs_fac
          exact habs_fac
        have hbound : (y : ℝ) * |(x : ℝ) - (y : ℝ) * Real.sqrt 2| < 1 / 2 := by
          have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
          have hpos_diff : 0 ≤ |(x : ℝ) - (y : ℝ) * Real.sqrt 2| := abs_nonneg _
          nlinarith
        have hxodd : x % 2 = 1 := pellPair_odd n
        have hqy : q = y ∨ q = -y := by
          have := Int.natAbs_eq q
          omega
        rcases hqy with hqeq | hqeq
        · refine ⟨(x + 1) / 2, ?_⟩
          have hk_eq : 2 * ((x + 1) / 2) - 1 = x := by omega
          have hkq : (q : ℝ) * (Real.sqrt 2 / 2) + 1 / 2 - (((x + 1) / 2 : ℤ) : ℝ) =
              -((x : ℝ) - (y : ℝ) * Real.sqrt 2) / 2 := by
            rw [hqeq]
            have : (2 * ((x + 1) / 2 : ℤ) - 1 : ℝ) = (x : ℝ) := by exact_mod_cast hk_eq
            linarith
          have hqabs : |(q : ℝ)| = (y : ℝ) := by
            rw [hqeq, abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ y))]
          rw [hqabs, hkq, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        · refine ⟨(1 - x) / 2, ?_⟩
          have hk_eq : 1 - 2 * ((1 - x) / 2) = x := by omega
          have hkq : (q : ℝ) * (Real.sqrt 2 / 2) + 1 / 2 - (((1 - x) / 2 : ℤ) : ℝ) =
              ((x : ℝ) - (y : ℝ) * Real.sqrt 2) / 2 := by
            rw [hqeq]
            push_cast
            have : (1 - 2 * ((1 - x) / 2 : ℤ) : ℝ) = (x : ℝ) := by exact_mod_cast hk_eq
            linarith
          have hqabs : |(q : ℝ)| = (y : ℝ) := by
            rw [hqeq]; push_cast
            rw [abs_neg, abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ y))]
          rw [hqabs, hkq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
  exact ⟨h1, h2, h3, h4⟩
