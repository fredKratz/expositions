import OMAStatements.S_arxiv_2610_07442

namespace Arxiv261007442Proof

namespace Alg
open scoped BigOperators
open PowerSeries


/-! ### Exact statement's `choose` and `F_lean` -/

abbrev chooseZ (n : ℕ) (j : ℤ) : ℤ := OMA.S_arxiv_2610_07442.choose n j

lemma chooseZ_of_neg {n : ℕ} {j : ℤ} (h : j < 0) : chooseZ n j = 0 := by
  unfold chooseZ OMA.S_arxiv_2610_07442.choose; exact if_pos h

lemma chooseZ_of_nonneg {n : ℕ} {j : ℤ} (h : 0 ≤ j) : chooseZ n j = (n.choose j.toNat : ℤ) := by
  unfold chooseZ OMA.S_arxiv_2610_07442.choose; exact if_neg (not_lt.mpr h)

def F_lean (r k d : ℕ) : ℤ :=
  (∑ i ∈ Finset.Icc 1 d, (2 : ℤ) ^ (i - 1) * (k.choose i : ℤ) *
    (chooseZ (r - 2) ((d : ℤ) - i) - 2 * chooseZ (r - 2) ((d : ℤ) - i - 2))) +
  (r.choose d : ℤ) +
  (∑ i ∈ Finset.range (d + 1), (catalan (2 * i) : ℤ) *
    chooseZ (r - 1 + 2 * i) ((d : ℤ) - 1 - 2 * i)) +
  2 * (∑ i ∈ Finset.Icc 1 d, (-1 : ℤ) ^ i * (r.choose (d - i) : ℤ))

/-! ### Large Schröder numbers and their power series -/

def Sch : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    Sch n + ∑ j : Fin (n + 1), Sch j.val * Sch (n - j.val)
termination_by n => n

lemma Sch_zero : Sch 0 = 1 := by unfold Sch; rfl

lemma Sch_succ (n : ℕ) :
    Sch (n + 1) = Sch n + ∑ j ∈ Finset.range (n + 1), Sch j * Sch (n - j) := by
  rw [Sch]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j => Sch j * Sch (n - j))]

lemma C_eq_ofNat (n : ℕ) [n.AtLeastTwo] :
    (PowerSeries.C (OfNat.ofNat n : ℚ) : PowerSeries ℚ) = OfNat.ofNat n :=
  map_ofNat PowerSeries.C n

lemma two_mul_C_half : (2 : PowerSeries ℚ) * PowerSeries.C (1 / 2 : ℚ) = 1 := by
  rw [← C_eq_ofNat 2, ← map_mul]; norm_num

lemma two_mul_C_neg_half : (2 : PowerSeries ℚ) * PowerSeries.C (-1 / 2 : ℚ) = -1 := by
  rw [← C_eq_ofNat 2, ← map_mul]; norm_num

lemma constantCoeff_two_ne_zero : PowerSeries.constantCoeff (2 : PowerSeries ℚ) ≠ 0 := by
  rw [← C_eq_ofNat 2, PowerSeries.constantCoeff_C]; norm_num

noncomputable def S_ps : PowerSeries ℚ :=
  PowerSeries.mk fun n => (Sch n : ℚ)

lemma coeff_S_ps (n : ℕ) : PowerSeries.coeff n S_ps = (Sch n : ℚ) := by
  simp [S_ps]

lemma constantCoeff_S_ps : PowerSeries.constantCoeff S_ps = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_S_ps, Sch_zero, Nat.cast_one]

lemma coeff_zero_S_ps : PowerSeries.coeff 0 S_ps = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_S_ps]

lemma coeff_mul_range (f g : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j f * PowerSeries.coeff (n - j) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n

lemma sch_quad : X * S_ps ^ 2 - (1 - X) * S_ps + 1 = 0 := by
  ext n
  cases n with
  | zero =>
    simp [constantCoeff_S_ps]
  | succ n =>
    simp only [map_add, map_sub, pow_two]
    rw [show PowerSeries.coeff (n + 1) (1 : PowerSeries ℚ) = 0 from by simp]
    rw [show PowerSeries.coeff (n + 1) (X * (S_ps * S_ps)) = PowerSeries.coeff n (S_ps * S_ps) from
      PowerSeries.coeff_succ_X_mul _ _]
    have h1mX : PowerSeries.coeff (n + 1) ((1 - X) * S_ps) =
        PowerSeries.coeff (n + 1) S_ps - PowerSeries.coeff n S_ps := by
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]
    rw [h1mX, coeff_mul_range]
    simp only [coeff_S_ps, Sch_succ, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, map_zero]
    ring

noncomputable def P_half : PowerSeries ℚ := (1 + S_ps) * PowerSeries.C (1 / 2 : ℚ)

noncomputable def u_ps : PowerSeries ℚ := (S_ps - 1) * PowerSeries.C (1 / 2 : ℚ)

lemma constantCoeff_P_half : PowerSeries.constantCoeff P_half = 1 := by
  simp [P_half, constantCoeff_S_ps]; norm_num

lemma constantCoeff_u_ps : PowerSeries.constantCoeff u_ps = 0 := by
  simp [u_ps, constantCoeff_S_ps]

lemma two_mul_P_half : (2 : PowerSeries ℚ) * P_half = 1 + S_ps := by
  rw [P_half]
  linear_combination (1 + S_ps) * two_mul_C_half

lemma two_mul_u_ps : (2 : PowerSeries ℚ) * u_ps = S_ps - 1 := by
  rw [u_ps]
  linear_combination (S_ps - 1) * two_mul_C_half

lemma h_inv_S : S_ps * (1 - X - X * S_ps) = 1 := by
  linear_combination -sch_quad

lemma ps_eq_zero_of_mul_unit {u f : PowerSeries ℚ} (hu : PowerSeries.constantCoeff u ≠ 0)
    (h : u * f = 0) : f = 0 := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hc := congrArg (PowerSeries.coeff n) h
    rw [coeff_mul_range, map_zero] at hc
    have hsplit : ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j u * PowerSeries.coeff (n - j) f =
        PowerSeries.constantCoeff u * PowerSeries.coeff n f := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff]
      have hrest : ∑ k ∈ Finset.range n, PowerSeries.coeff (k + 1) u * PowerSeries.coeff (n - (k + 1)) f = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hlt : n - (k + 1) < n := by
          have := Finset.mem_range.mp hk
          omega
        rw [ih _ hlt, map_zero, mul_zero]
      rw [hrest, zero_add]
    rw [hsplit] at hc
    rcases mul_eq_zero.mp hc with h0 | h0
    · exact absurd h0 hu
    · simpa using h0

lemma h_inv_1mXS : (1 - X * S_ps) * P_half = 1 := by
  have h2 : (2 : PowerSeries ℚ) * ((1 - X * S_ps) * P_half - 1) = 0 := by
    linear_combination (1 - X * S_ps) * two_mul_P_half - sch_quad
  have hz := ps_eq_zero_of_mul_unit constantCoeff_two_ne_zero h2
  linear_combination hz

lemma h_step_S : (S_ps - 1) * (1 + X * S_ps) = 2 * X * S_ps ^ 2 := by
  linear_combination -sch_quad

lemma h_sq_D : (1 - X - 2 * X * S_ps) ^ 2 = 1 - 6 * X + X ^ 2 := by
  linear_combination 4 * X * sch_quad

lemma h_L_b_step : S_ps - 1 = 2 * X * S_ps * P_half := by
  linear_combination -X * S_ps * two_mul_P_half - sch_quad

lemma h_L_a_step : P_half - 1 = X * S_ps * P_half := by
  linear_combination h_inv_1mXS

/-! ### Formal derivative on `PowerSeries ℚ` -/

noncomputable def derivPS (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) f

lemma coeff_derivPS (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (derivPS f) = ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) f := by
  simp [derivPS]

lemma derivPS_mul (f g : PowerSeries ℚ) :
    derivPS (f * g) = derivPS f * g + f * derivPS g := by
  ext n
  rw [coeff_derivPS, map_add, coeff_mul_range, coeff_mul_range, coeff_mul_range]
  have h1 : ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j (derivPS f) * PowerSeries.coeff (n - j) g =
      ∑ k ∈ Finset.range (n + 2), (k : ℚ) * PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g := by
    symm
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, coeff_derivPS]
    apply Finset.sum_congr rfl
    intro j _
    rw [show n + 1 - (j + 1) = n - j by omega]
  have h2 : ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j f * PowerSeries.coeff (n - j) (derivPS g) =
      ∑ k ∈ Finset.range (n + 2), ((n + 1 - k : ℕ) : ℚ) * PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g := by
    symm
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, coeff_derivPS]
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show n + 1 - j = n - j + 1 by omega]
    ring
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkle : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hcast : (k : ℚ) + ((n + 1 - k : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.add_sub_of_le hkle
  linear_combination PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g * (-hcast)

lemma ps_eq_const_of_derivPS_eq_zero {f : PowerSeries ℚ} (h : derivPS f = 0) :
    f = PowerSeries.C (PowerSeries.constantCoeff f) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero n)]
    have hc := congrArg (PowerSeries.coeff n) h
    rw [coeff_derivPS, map_zero] at hc
    have hpos : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hc).resolve_left hpos

/-! ### Central Delannoy numbers `D_ps` and WZ telescoping proof -/

def L_val (a b d : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (d + 1), (2 : ℚ) ^ i * ((d + b).choose i : ℚ) * ((d + a).choose (d - i) : ℚ)

noncomputable def D_ps : PowerSeries ℚ :=
  PowerSeries.mk fun d => L_val 0 0 d

lemma constantCoeff_D_ps : PowerSeries.constantCoeff D_ps = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [D_ps, L_val]

lemma L_val_00 (d : ℕ) :
    L_val 0 0 d = ∑ k ∈ Finset.range (d + 1), (2 : ℚ) ^ k * (d.choose k : ℚ) ^ 2 := by
  unfold L_val
  apply Finset.sum_congr rfl
  intro k hk
  have hle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [add_zero, Nat.choose_symm hle]
  ring

private def wzH (n k : ℕ) : ℚ :=
  if k = 0 then 0
  else (2 : ℚ) ^ k * (n.choose (k - 1) : ℚ) ^ 2 *
    ((k : ℚ) ^ 2 - 2 * (k : ℚ) - 2 * (n : ℚ) ^ 2 - (n : ℚ) + 1)

private lemma wz_step (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n + 1) :
    (n : ℚ) * ((n + 1 : ℕ) : ℚ) * ((2 : ℚ) ^ k * ((n + 1).choose k : ℚ) ^ 2)
    - 3 * (n : ℚ) * (2 * (n : ℚ) + 1) * ((2 : ℚ) ^ k * (n.choose k : ℚ) ^ 2)
    + (n : ℚ) ^ 2 * ((2 : ℚ) ^ k * ((n - 1).choose k : ℚ) ^ 2) =
    wzH n (k + 1) - wzH n k := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [wzH, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, add_tsub_cancel_right,
      Nat.choose_zero_right, pow_zero, Nat.cast_one, one_pow, mul_one, sub_zero]
    push_cast
    ring
  · have hge1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hkn : k - 1 + 1 = k := Nat.sub_add_cancel hge1
    simp only [wzH, if_neg hk0, if_neg (Nat.succ_ne_zero k), add_tsub_cancel_right]
    by_cases hktop : k = n + 1
    · subst hktop
      rw [Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega : n < n + 1),
          Nat.choose_eq_zero_of_lt (by omega : n - 1 < n + 1)]
      simp only [add_tsub_cancel_right, Nat.choose_self, Nat.cast_one, Nat.cast_zero, zero_pow two_ne_zero,
        mul_zero, zero_mul, sub_zero, add_zero, one_pow, mul_one]
      push_cast
      ring
    · have hkle : k ≤ n := by omega
      have hrel1 : (k : ℚ) * (n.choose k : ℚ) = ((n + 1 - k : ℕ) : ℚ) * (n.choose (k - 1) : ℚ) := by
        have hnat : n.choose k * k = n.choose (k - 1) * (n + 1 - k) := by
          have := Nat.choose_succ_right_eq n (k - 1)
          rw [hkn, show n - (k - 1) = n + 1 - k by omega] at this
          exact this
        have hq : (n.choose k : ℚ) * (k : ℚ) = (n.choose (k - 1) : ℚ) * ((n + 1 - k : ℕ) : ℚ) := by
          exact_mod_cast hnat
        linarith
      have hrel2 : ((n + 1 - k : ℕ) : ℚ) * ((n + 1).choose k : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.choose k : ℚ) := by
        have hp : (n + 1).choose k = n.choose (k - 1) + n.choose k := by
          simpa [hkn] using Nat.choose_succ_succ n (k - 1)
        have hq : ((n + 1).choose k : ℚ) = (n.choose (k - 1) : ℚ) + (n.choose k : ℚ) := by
          exact_mod_cast hp
        have hsum : ((n + 1 - k : ℕ) : ℚ) + (k : ℚ) = ((n + 1 : ℕ) : ℚ) := by
          exact_mod_cast (by omega : (n + 1 - k) + k = n + 1)
        rw [hq]
        linear_combination -hrel1 + (n.choose k : ℚ) * hsum
      have hrel3 : (n : ℚ) * ((n - 1).choose k : ℚ) = ((n - k : ℕ) : ℚ) * (n.choose k : ℚ) := by
        by_cases hkn_eq : k = n
        · rw [hkn_eq, Nat.choose_eq_zero_of_lt (by omega : n - 1 < n), Nat.sub_self]
          simp
        · have hlt : k < n := by omega
          have hp : n.choose k = (n - 1).choose (k - 1) + (n - 1).choose k := by
            simpa [show n - 1 + 1 = n by omega, hkn] using Nat.choose_succ_succ (n - 1) (k - 1)
          have hq : (n.choose k : ℚ) = ((n - 1).choose (k - 1) : ℚ) + ((n - 1).choose k : ℚ) := by
            exact_mod_cast hp
          have hnat : (n - 1).choose k * k = (n - 1).choose (k - 1) * (n - k) := by
            have := Nat.choose_succ_right_eq (n - 1) (k - 1)
            rw [hkn, show n - 1 - (k - 1) = n - k by omega] at this
            exact this
          have hmul : ((n - 1).choose k : ℚ) * (k : ℚ) = ((n - 1).choose (k - 1) : ℚ) * ((n - k : ℕ) : ℚ) := by
            exact_mod_cast hnat
          have hsum : ((n - k : ℕ) : ℚ) + (k : ℚ) = (n : ℚ) := by
            exact_mod_cast (by omega : (n - k) + k = n)
          rw [hq]
          linear_combination hmul - ((n - 1).choose k : ℚ) * hsum
      have hcast1 : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - (k : ℚ) := by
        have hq : ((n + 1 - k : ℕ) : ℚ) + (k : ℚ) = ((n + 1 : ℕ) : ℚ) := by
          exact_mod_cast (by omega : n + 1 - k + k = n + 1)
        push_cast at hq; linarith
      have hcast2 : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := by
        have hq : ((n - k : ℕ) : ℚ) + (k : ℚ) = (n : ℚ) := by
          exact_mod_cast (by omega : n - k + k = n)
        linarith
      rw [hcast1] at hrel1 hrel2
      rw [hcast2] at hrel3
      have hnk_ne : ((n : ℚ) + 1 - (k : ℚ)) ≠ 0 := by
        have : (k : ℚ) ≤ (n : ℚ) := by exact_mod_cast hkle
        linarith
      have hn_ne : (n : ℚ) ≠ 0 := by positivity
      have hc_p1 : ((n + 1).choose k : ℚ) = ((n : ℚ) + 1) * (n.choose k : ℚ) / ((n : ℚ) + 1 - (k : ℚ)) := by
        rw [eq_div_iff hnk_ne]; push_cast at hrel2; linarith
      have hc_m1 : ((n - 1).choose k : ℚ) = ((n : ℚ) - (k : ℚ)) * (n.choose k : ℚ) / (n : ℚ) := by
        rw [eq_div_iff hn_ne]; linarith
      have hcm : (n.choose (k - 1) : ℚ) = (k : ℚ) * (n.choose k : ℚ) / ((n : ℚ) + 1 - (k : ℚ)) := by
        rw [eq_div_iff hnk_ne]; linarith
      rw [hc_p1, hc_m1, hcm]
      push_cast
      field_simp [hnk_ne, hn_ne]
      ring

lemma delannoy_rec (n : ℕ) (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℚ) * L_val 0 0 (n + 1)
    - 3 * (2 * (n : ℚ) + 1) * L_val 0 0 n
    + (n : ℚ) * L_val 0 0 (n - 1) = 0 := by
  have hsum_step :
      ∑ k ∈ Finset.range (n + 2),
        ((n : ℚ) * ((n + 1 : ℕ) : ℚ) * ((2 : ℚ) ^ k * ((n + 1).choose k : ℚ) ^ 2)
        - 3 * (n : ℚ) * (2 * (n : ℚ) + 1) * ((2 : ℚ) ^ k * (n.choose k : ℚ) ^ 2)
        + (n : ℚ) ^ 2 * ((2 : ℚ) ^ k * ((n - 1).choose k : ℚ) ^ 2)) =
      ∑ k ∈ Finset.range (n + 2), (wzH n (k + 1) - wzH n k) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact wz_step n k hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have htelesc : ∑ k ∈ Finset.range (n + 2), (wzH n (k + 1) - wzH n k) =
      wzH n (n + 2) - wzH n 0 := Finset.sum_range_sub (wzH n) (n + 2)
  have hH0 : wzH n 0 = 0 := by simp [wzH]
  have hHtop : wzH n (n + 2) = 0 := by
    simp only [wzH, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    rw [show n + 2 - 1 = n + 1 by omega, Nat.choose_eq_zero_of_lt (by omega : n < n + 1)]
    simp
  rw [htelesc, hH0, hHtop, sub_zero] at hsum_step
  have hL_p1 : ∑ k ∈ Finset.range (n + 2), (2 : ℚ) ^ k * ((n + 1).choose k : ℚ) ^ 2 = L_val 0 0 (n + 1) := by
    rw [L_val_00]
  have hL_0 : ∑ k ∈ Finset.range (n + 2), (2 : ℚ) ^ k * (n.choose k : ℚ) ^ 2 = L_val 0 0 n := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : n < n + 1)]
    simp [L_val_00]
  have hL_m1 : ∑ k ∈ Finset.range (n + 2), (2 : ℚ) ^ k * ((n - 1).choose k : ℚ) ^ 2 = L_val 0 0 (n - 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rw [Nat.choose_eq_zero_of_lt (by omega : n - 1 < n + 1),
        Nat.choose_eq_zero_of_lt (by omega : n - 1 < n)]
    have hrm : n - 1 + 1 = n := Nat.sub_add_cancel hn
    simp [L_val_00, hrm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hL_p1, hL_0, hL_m1] at hsum_step
  have hn_ne : (n : ℚ) ≠ 0 := by positivity
  have hfac : (n : ℚ) * (((n + 1 : ℕ) : ℚ) * L_val 0 0 (n + 1)
      - 3 * (2 * (n : ℚ) + 1) * L_val 0 0 n
      + (n : ℚ) * L_val 0 0 (n - 1)) = 0 := by linarith
  exact (mul_eq_zero.mp hfac).resolve_left hn_ne

lemma D_ps_ode : (1 - 6 * X + X ^ 2) * derivPS D_ps = (3 - X) * D_ps := by
  ext n
  have hcoeff_D : ∀ m, PowerSeries.coeff m D_ps = L_val 0 0 m := fun m => by simp [D_ps]
  have hL : (1 - 6 * X + X ^ 2) * derivPS D_ps =
      derivPS D_ps - PowerSeries.C 6 * (X * derivPS D_ps) + X * (X * derivPS D_ps) := by
    rw [C_eq_ofNat 6]; ring
  have hR : (3 - X) * D_ps = PowerSeries.C 3 * D_ps - X * D_ps := by
    rw [C_eq_ofNat 3]; ring
  rw [hL, hR]
  cases n with
  | zero =>
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
      coeff_derivPS, hcoeff_D]
    have h0 : L_val 0 0 0 = 1 := by simp [L_val]
    have h1 : L_val 0 0 1 = 3 := by simp [L_val, Finset.sum_range_succ]; norm_num
    rw [h0, h1]; norm_num
  | succ n =>
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      coeff_derivPS, hcoeff_D]
    cases n with
    | zero =>
      simp only [PowerSeries.coeff_zero_X_mul, add_zero]
      have hrec := delannoy_rec 1 (le_refl 1)
      simp only [Nat.sub_self] at hrec
      push_cast at hrec ⊢
      linarith
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, coeff_derivPS, hcoeff_D]
      have hrec := delannoy_rec (m + 2) (by omega)
      simp only [show m + 2 - 1 = m + 1 by omega] at hrec
      push_cast at hrec ⊢
      linarith

lemma D_ps_mul_sq_eq_one : (1 - X - 2 * X * S_ps) * D_ps = 1 := by
  have hpoly : derivPS (1 - 6 * X + X ^ 2 : PowerSeries ℚ) = -6 + 2 * X := by
    have h1 : (1 - 6 * X + X ^ 2 : PowerSeries ℚ) = 1 - PowerSeries.C 6 * X + X * X := by
      rw [C_eq_ofNat 6]; ring
    have h2 : (-6 + 2 * X : PowerSeries ℚ) = -PowerSeries.C 6 + PowerSeries.C 2 * X := by
      rw [C_eq_ofNat 6, C_eq_ofNat 2]
    rw [h1, h2]
    ext n
    rw [coeff_derivPS]
    cases n with
    | zero =>
      simp [PowerSeries.coeff_X]
    | succ n =>
      cases n with
      | zero =>
        simp [PowerSeries.coeff_X]
      | succ m =>
        simp [PowerSeries.coeff_X]
  have hderiv_zero : derivPS ((1 - 6 * X + X ^ 2) * D_ps ^ 2) = 0 := by
    rw [derivPS_mul, hpoly, pow_two, derivPS_mul]
    linear_combination 2 * D_ps * D_ps_ode
  have hconst := ps_eq_const_of_derivPS_eq_zero hderiv_zero
  have h0 : PowerSeries.constantCoeff ((1 - 6 * X + X ^ 2) * D_ps ^ 2) = 1 := by
    simp [constantCoeff_D_ps]
  rw [h0, map_one] at hconst
  have hsq : ((1 - X - 2 * X * S_ps) * D_ps) ^ 2 = 1 := by
    calc ((1 - X - 2 * X * S_ps) * D_ps) ^ 2
        = (1 - X - 2 * X * S_ps) ^ 2 * D_ps ^ 2 := by ring
      _ = (1 - 6 * X + X ^ 2) * D_ps ^ 2 := by rw [h_sq_D]
      _ = 1 := hconst
  have hfac : ((1 - X - 2 * X * S_ps) * D_ps + 1) * ((1 - X - 2 * X * S_ps) * D_ps - 1) = 0 := by
    linear_combination hsq
  have hu : PowerSeries.constantCoeff ((1 - X - 2 * X * S_ps) * D_ps + 1) ≠ 0 := by
    simp [constantCoeff_D_ps]
  have hzero := ps_eq_zero_of_mul_unit hu hfac
  linear_combination hzero

/-! ### Exact generating function of `L_val a b d` via 5-line Pascal induction -/

lemma L_val_pascal_b (a b d : ℕ) :
    L_val a (b + 1) (d + 1) - L_val a b (d + 1) = 2 * L_val (a + 1) (b + 1) d := by
  unfold L_val
  rw [← Finset.sum_sub_distrib]
  have hsplit : ∑ i ∈ Finset.range (d + 2),
      ((2 : ℚ) ^ i * ((d + 1 + (b + 1)).choose i : ℚ) * ((d + 1 + a).choose (d + 1 - i) : ℚ) -
       (2 : ℚ) ^ i * ((d + 1 + b).choose i : ℚ) * ((d + 1 + a).choose (d + 1 - i) : ℚ)) =
      ∑ j ∈ Finset.range (d + 1),
        (2 : ℚ) ^ (j + 1) * ((d + 1 + b).choose j : ℚ) * ((d + 1 + a).choose (d - j) : ℚ) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, sub_self, add_zero]
    apply Finset.sum_congr rfl
    intro j _
    rw [show d + 1 + (b + 1) = (d + 1 + b) + 1 by omega, Nat.choose_succ_succ]
    rw [show d + 1 - (j + 1) = d - j by omega]
    push_cast
    ring
  rw [hsplit, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show d + (b + 1) = d + 1 + b by omega, show d + (a + 1) = d + 1 + a by omega, pow_succ]
  ring

lemma L_val_pascal_a (a b d : ℕ) :
    L_val (a + 1) b (d + 1) - L_val a b (d + 1) = L_val (a + 1) (b + 1) d := by
  unfold L_val
  rw [← Finset.sum_sub_distrib, Finset.sum_range_succ]
  simp only [Nat.sub_self, Nat.choose_zero_right, sub_self, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show d + 1 + (a + 1) = (d + 1 + a) + 1 by omega,
      show d + 1 - i = (d - i) + 1 by omega, Nat.choose_succ_succ]
  rw [show d + (b + 1) = d + 1 + b by omega, show d + (a + 1) = d + 1 + a by omega]
  push_cast
  ring

lemma coeff_L_target (a b d : ℕ) :
    L_val a b d = PowerSeries.coeff d (D_ps * S_ps ^ b * P_half ^ a) := by
  induction d generalizing a b with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp [L_val, constantCoeff_D_ps, constantCoeff_S_ps, constantCoeff_P_half]
  | succ d ih =>
    have h00 : L_val 0 0 (d + 1) = PowerSeries.coeff (d + 1) (D_ps * S_ps ^ 0 * P_half ^ 0) := by
      simp [D_ps]
    have hstep_b : ∀ a' b',
        L_val a' (b' + 1) (d + 1) - PowerSeries.coeff (d + 1) (D_ps * S_ps ^ (b' + 1) * P_half ^ a') =
        L_val a' b' (d + 1) - PowerSeries.coeff (d + 1) (D_ps * S_ps ^ b' * P_half ^ a') := by
      intro a' b'
      have hps : D_ps * S_ps ^ (b' + 1) * P_half ^ a' - D_ps * S_ps ^ b' * P_half ^ a' =
          PowerSeries.C 2 * (X * (D_ps * S_ps ^ (b' + 1) * P_half ^ (a' + 1))) := by
        rw [C_eq_ofNat 2, pow_succ S_ps b', pow_succ P_half a']
        linear_combination D_ps * S_ps ^ b' * P_half ^ a' * h_L_b_step
      have hc := congrArg (PowerSeries.coeff (d + 1)) hps
      rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, ← ih (a' + 1) (b' + 1)] at hc
      have hpb := L_val_pascal_b a' b' d
      linarith
    have hstep_a : ∀ a' b',
        L_val (a' + 1) b' (d + 1) - PowerSeries.coeff (d + 1) (D_ps * S_ps ^ b' * P_half ^ (a' + 1)) =
        L_val a' b' (d + 1) - PowerSeries.coeff (d + 1) (D_ps * S_ps ^ b' * P_half ^ a') := by
      intro a' b'
      have hps : D_ps * S_ps ^ b' * P_half ^ (a' + 1) - D_ps * S_ps ^ b' * P_half ^ a' =
          X * (D_ps * S_ps ^ (b' + 1) * P_half ^ (a' + 1)) := by
        rw [pow_succ P_half a', pow_succ S_ps b']
        linear_combination D_ps * S_ps ^ b' * P_half ^ a' * h_L_a_step
      have hc := congrArg (PowerSeries.coeff (d + 1)) hps
      rw [map_sub, PowerSeries.coeff_succ_X_mul, ← ih (a' + 1) (b' + 1)] at hc
      have hpa := L_val_pascal_a a' b' d
      linarith
    have hsub_eq : L_val a b (d + 1) - PowerSeries.coeff (d + 1) (D_ps * S_ps ^ b * P_half ^ a) =
        L_val 0 0 (d + 1) - PowerSeries.coeff (d + 1) (D_ps * S_ps ^ 0 * P_half ^ 0) := by
      induction a with
      | zero =>
        induction b with
        | zero => rfl
        | succ b' ihb => rw [hstep_b 0 b', ihb]
      | succ a' iha => rw [hstep_a a' b, iha]
    linarith

/-! ### Even Catalan binomial sum via Chu–Vandermonde (`M_t` quadratic) -/

private noncomputable def M_ps (t : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1), t ^ k * (catalan k : ℚ) * ((n + k).choose (2 * k) : ℚ)

private lemma coeff_M_ps (t : ℚ) (n : ℕ) :
    PowerSeries.coeff n (M_ps t) =
      ∑ k ∈ Finset.range (n + 1), t ^ k * (catalan k : ℚ) * ((n + k).choose (2 * k) : ℚ) := by
  simp [M_ps]

private lemma choose_conv_catalan (j k n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), ((m + j).choose (2 * j) : ℚ) * ((n - m + k).choose (2 * k) : ℚ) =
      ((n + j + k + 1).choose (2 * j + 2 * k + 1) : ℚ) := by
  suffices hnat : ∀ (p q N : ℕ),
      ∑ a ∈ Finset.range (N + 1), a.choose p * (N - a).choose q = (N + 1).choose (p + q + 1) by
    have hspec := hnat (2 * j) (2 * k) (n + j + k)
    have hsplit : ∑ a ∈ Finset.range (n + j + k + 1), a.choose (2 * j) * (n + j + k - a).choose (2 * k) =
        ∑ m ∈ Finset.range (n + 1), (m + j).choose (2 * j) * (n - m + k).choose (2 * k) := by
      have h1 : ∑ a ∈ Finset.range (n + j + k + 1), a.choose (2 * j) * (n + j + k - a).choose (2 * k) =
          ∑ a ∈ Finset.Ico j (n + j + 1), a.choose (2 * j) * (n + j + k - a).choose (2 * k) := by
        symm
        apply Finset.sum_subset
        · intro a ha; rw [Finset.mem_Ico] at ha; rw [Finset.mem_range]; omega
        · intro a ha hnot
          rw [Finset.mem_range] at ha; rw [Finset.mem_Ico] at hnot
          by_cases hlt : a < j
          · rw [Nat.choose_eq_zero_of_lt (by omega : a < 2 * j), zero_mul]
          · have hgt : n + j + 1 ≤ a := by omega
            rw [Nat.choose_eq_zero_of_lt (by omega : n + j + k - a < 2 * k), mul_zero]
      rw [h1, Finset.sum_Ico_eq_sum_range, show n + j + 1 - j = n + 1 by omega]
      apply Finset.sum_congr rfl
      intro m hm
      have hmlt : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [show j + m = m + j by omega, show n + j + k - (m + j) = n - m + k by omega]
    rw [hsplit] at hspec
    exact_mod_cast hspec
  intro p q N
  induction N generalizing p q with
  | zero =>
    cases p <;> cases q <;> simp [Nat.choose_eq_zero_of_lt]
  | succ N ih =>
    cases q with
    | zero =>
      have hih := ih p 0
      simp only [Nat.choose_zero_right, mul_one, add_zero] at hih ⊢
      rw [Finset.sum_range_succ, hih, add_comm]
      exact (Nat.choose_succ_succ (N + 1) p).symm
    | succ q =>
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
      have hstep : ∀ a ∈ Finset.range (N + 1),
          a.choose p * (N + 1 - a).choose (q + 1) =
          a.choose p * (N - a).choose q + a.choose p * (N - a).choose (q + 1) := by
        intro a ha
        have hle : a ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [show N + 1 - a = (N - a) + 1 by omega, Nat.choose_succ_succ, mul_add]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih p q, ih p (q + 1)]
      have hidx : p + (q + 1) + 1 = (p + q + 1) + 1 := by omega
      rw [hidx]
      exact (Nat.choose_succ_succ (N + 1) (p + q + 1)).symm

private lemma M_ps_quad (t : ℚ) :
    PowerSeries.C t * X * M_ps t ^ 2 - (1 - X) * M_ps t + 1 = 0 := by
  suffices hmul : (1 - X) * (PowerSeries.C t * X * M_ps t ^ 2 - (1 - X) * M_ps t + 1) = 0 by
    exact ps_eq_zero_of_mul_unit (by simp) hmul
  have h1 : (1 - X) * (PowerSeries.C t * X * M_ps t ^ 2 - (1 - X) * M_ps t + 1) =
      PowerSeries.C t * (X * ((1 - X) * (M_ps t * M_ps t))) - ((1 - X) * ((1 - X) * M_ps t) - (1 - X)) := by
    ring
  rw [h1]
  have hconv : ∀ n, PowerSeries.coeff n ((1 - X) * (M_ps t * M_ps t)) =
      ∑ m ∈ Finset.range (n + 1), t ^ m * (catalan (m + 1) : ℚ) * ((n + m).choose (2 * m) : ℚ) := by
    have hsq : ∀ n, PowerSeries.coeff n (M_ps t * M_ps t) =
        ∑ m ∈ Finset.range (n + 1), t ^ m * (catalan (m + 1) : ℚ) * ((n + m + 1).choose (2 * m + 1) : ℚ) := by
      intro n
      rw [coeff_mul_range]
      simp_rw [coeff_M_ps]
      have hext : ∀ i ∈ Finset.range (n + 1),
          (∑ j ∈ Finset.range (i + 1), t ^ j * (catalan j : ℚ) * ((i + j).choose (2 * j) : ℚ)) *
          (∑ k ∈ Finset.range (n - i + 1), t ^ k * (catalan k : ℚ) * ((n - i + k).choose (2 * k) : ℚ)) =
          ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            t ^ (j + k) * ((catalan j : ℚ) * (catalan k : ℚ)) *
            (((i + j).choose (2 * j) : ℚ) * ((n - i + k).choose (2 * k) : ℚ)) := by
        intro i hi
        have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsum1 : ∑ j ∈ Finset.range (i + 1), t ^ j * (catalan j : ℚ) * ((i + j).choose (2 * j) : ℚ) =
            ∑ j ∈ Finset.range (n + 1), t ^ j * (catalan j : ℚ) * ((i + j).choose (2 * j) : ℚ) := by
          apply Finset.sum_subset (Finset.range_mono (by omega))
          intro j _ hnot; rw [Finset.mem_range] at hnot
          rw [Nat.choose_eq_zero_of_lt (by omega : i + j < 2 * j)]; simp
        have hsum2 : ∑ k ∈ Finset.range (n - i + 1), t ^ k * (catalan k : ℚ) * ((n - i + k).choose (2 * k) : ℚ) =
            ∑ k ∈ Finset.range (n + 1), t ^ k * (catalan k : ℚ) * ((n - i + k).choose (2 * k) : ℚ) := by
          apply Finset.sum_subset (Finset.range_mono (by omega))
          intro k _ hnot; rw [Finset.mem_range] at hnot
          rw [Nat.choose_eq_zero_of_lt (by omega : n - i + k < 2 * k)]; simp
        rw [hsum1, hsum2, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _
        rw [pow_add]; ring
      rw [Finset.sum_congr rfl hext, Finset.sum_comm]
      trans ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          t ^ (j + k) * ((catalan j : ℚ) * (catalan k : ℚ)) *
          ((n + j + k + 1).choose (2 * j + 2 * k + 1) : ℚ)
      · apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        rw [← Finset.mul_sum, choose_conv_catalan]
      · have hgroup :
            ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
              t ^ (j + k) * ((catalan j : ℚ) * (catalan k : ℚ)) *
              ((n + j + k + 1).choose (2 * j + 2 * k + 1) : ℚ) =
            ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
              t ^ m * ((catalan j : ℚ) * (catalan (m - j) : ℚ)) *
              ((n + m + 1).choose (2 * m + 1) : ℚ) := by
          symm
          have hsig :
              ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
                t ^ m * ((catalan j : ℚ) * (catalan (m - j) : ℚ)) *
                ((n + m + 1).choose (2 * m + 1) : ℚ) =
              ∑ s ∈ (Finset.range (n + 1)).sigma (fun m => Finset.range (m + 1)),
                t ^ s.1 * ((catalan s.2 : ℚ) * (catalan (s.1 - s.2) : ℚ)) *
                ((n + s.1 + 1).choose (2 * s.1 + 1) : ℚ) := by
            rw [Finset.sum_sigma]
          rw [hsig]
          have hsub :
              ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
                t ^ (j + k) * ((catalan j : ℚ) * (catalan k : ℚ)) *
                ((n + j + k + 1).choose (2 * j + 2 * k + 1) : ℚ) =
              ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n),
                t ^ (p.1 + p.2) * ((catalan p.1 : ℚ) * (catalan p.2 : ℚ)) *
                ((n + p.1 + p.2 + 1).choose (2 * p.1 + 2 * p.2 + 1) : ℚ) := by
            rw [← Finset.sum_product']
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro p hp hnot
            rw [Finset.mem_filter] at hnot
            have hgt : n < p.1 + p.2 := by
              by_contra hle; exact hnot ⟨hp, Nat.not_lt.mp hle⟩
            rw [Nat.choose_eq_zero_of_lt (by omega : n + p.1 + p.2 + 1 < 2 * p.1 + 2 * p.2 + 1)]
            simp
          rw [hsub]
          apply Finset.sum_bij (fun (s : Σ _ : ℕ, ℕ) _ => (s.2, s.1 - s.2))
          · intro s hs
            rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hs
            rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
            omega
          · intro s1 hs1 s2 hs2 heq
            rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hs1 hs2
            simp only [Prod.mk.injEq] at heq
            rcases s1 with ⟨a1, b1⟩
            rcases s2 with ⟨a2, b2⟩
            simp only at heq hs1 hs2
            have ha : a1 = a2 := by omega
            subst ha
            congr 1; exact heq.1
          · intro p hp
            rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
            refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩
            · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]; dsimp only; omega
            · simp
          · intro s hs
            rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hs
            have hle : s.2 ≤ s.1 := Nat.lt_succ_iff.mp hs.2
            rw [Nat.add_sub_of_le hle, show n + s.2 + (s.1 - s.2) + 1 = n + s.1 + 1 by omega,
                show 2 * s.2 + 2 * (s.1 - s.2) + 1 = 2 * s.1 + 1 by omega]
        rw [hgroup]
        apply Finset.sum_congr rfl
        intro m _
        have hcat : ∑ j ∈ Finset.range (m + 1), (catalan j : ℚ) * (catalan (m - j) : ℚ) =
            (catalan (m + 1) : ℚ) := by
          have hnat : catalan (m + 1) = ∑ j ∈ Finset.range (m + 1), catalan j * catalan (m - j) := by
            rw [catalan_succ']
            exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j) m
          exact_mod_cast hnat.symm
        calc ∑ j ∈ Finset.range (m + 1), t ^ m * ((catalan j : ℚ) * (catalan (m - j) : ℚ)) *
                ((n + m + 1).choose (2 * m + 1) : ℚ)
            = t ^ m * (∑ j ∈ Finset.range (m + 1), (catalan j : ℚ) * (catalan (m - j) : ℚ)) *
                ((n + m + 1).choose (2 * m + 1) : ℚ) := by
              rw [Finset.mul_sum, Finset.sum_mul]
          _ = t ^ m * (catalan (m + 1) : ℚ) * ((n + m + 1).choose (2 * m + 1) : ℚ) := by rw [hcat]
    intro n
    cases n with
    | zero =>
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero, hsq 0]
      simp
    | succ n =>
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, hsq (n + 1), hsq n]
      rw [Finset.sum_range_succ (fun m => t ^ m * (catalan (m + 1) : ℚ) * ((n + 1 + m + 1).choose (2 * m + 1) : ℚ))]
      rw [show n + 1 + (n + 1) + 1 = 2 * (n + 1) + 1 by omega, Nat.choose_self]
      rw [Finset.sum_range_succ (fun m => t ^ m * (catalan (m + 1) : ℚ) * ((n + 1 + m).choose (2 * m) : ℚ))]
      rw [show n + 1 + (n + 1) = 2 * (n + 1) by omega, Nat.choose_self]
      rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      rw [show n + 1 + m + 1 = (n + m + 1) + 1 by omega, show n + 1 + m = n + m + 1 by omega]
      rw [Nat.choose_succ_succ]
      push_cast; ring
  have hdiff1 : ∀ r, PowerSeries.coeff (r + 1) ((1 - X) * M_ps t) =
      ∑ m ∈ Finset.range (r + 1), t ^ (m + 1) * (catalan (m + 1) : ℚ) * ((r + 1 + m).choose (2 * m + 1) : ℚ) := by
    intro r
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, coeff_M_ps, coeff_M_ps]
    conv_lhs =>
      arg 1
      rw [Finset.sum_range_succ']
    conv_lhs =>
      arg 2
      rw [Finset.sum_range_succ']
    simp only [pow_zero, catalan_zero, mul_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_add_right_eq_sub]
    rw [Finset.sum_range_succ (fun m => t ^ (m + 1) * (catalan (m + 1) : ℚ) * ((r + 1 + (m + 1)).choose (2 * (m + 1)) : ℚ))]
    rw [show r + 1 + (r + 1) = 2 * (r + 1) by omega, Nat.choose_self]
    rw [Finset.sum_range_succ (fun m => t ^ (m + 1) * (catalan (m + 1) : ℚ) * ((r + 1 + m).choose (2 * m + 1) : ℚ))]
    rw [show r + 1 + r = 2 * r + 1 by omega, Nat.choose_self]
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [show r + 1 + (m + 1) = (r + m + 1) + 1 by omega,
        show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        show r + 1 + m = r + m + 1 by omega,
        show r + (m + 1) = r + m + 1 by omega]
    rw [Nat.choose_succ_succ]
    push_cast; ring
  ext n
  rw [map_sub, map_zero, PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, mul_zero, zero_sub, map_sub]
    have h0a : PowerSeries.coeff 0 ((1 - X) * ((1 - X) * M_ps t)) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      simp [M_ps]
    have h0b : PowerSeries.coeff 0 (1 - X : PowerSeries ℚ) = 1 := by simp
    rw [h0a, h0b]; ring
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, hconv n]
    cases n with
    | zero =>
      have h1a : PowerSeries.coeff 1 ((1 - X) * ((1 - X) * M_ps t)) = t - 1 := by
        rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, hdiff1 0]
        have h0c : PowerSeries.coeff 0 ((1 - X) * M_ps t) = 1 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff]; simp [M_ps]
        rw [h0c]; simp
      have h1b : PowerSeries.coeff 1 (1 - X : PowerSeries ℚ) = -1 := by simp
      rw [map_sub, h1a, h1b]
      simp
    | succ n =>
      have h1mX_zero : PowerSeries.coeff (n + 2) (1 - X : PowerSeries ℚ) = 0 := by
        simp [PowerSeries.coeff_X]
      rw [map_sub, h1mX_zero, sub_zero, sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
          hdiff1 (n + 1), hdiff1 n]
      have htop :
          ∑ m ∈ Finset.range (n + 2), t ^ (m + 1) * (catalan (m + 1) : ℚ) * ((n + 2 + m).choose (2 * m + 1) : ℚ) =
          (∑ m ∈ Finset.range (n + 1), t ^ (m + 1) * (catalan (m + 1) : ℚ) * ((n + 2 + m).choose (2 * m + 1) : ℚ)) +
          t ^ (n + 2) * (catalan (n + 2) : ℚ) := by
        rw [Finset.sum_range_succ, show n + 2 + (n + 1) = 2 * (n + 1) + 1 by omega, Nat.choose_self]
        simp
      have hL :
          t * ∑ m ∈ Finset.range (n + 2), t ^ m * (catalan (m + 1) : ℚ) * ((n + 1 + m).choose (2 * m) : ℚ) =
          (∑ m ∈ Finset.range (n + 1), t * (t ^ m * (catalan (m + 1) : ℚ) * ((n + 1 + m).choose (2 * m) : ℚ))) +
          t ^ (n + 2) * (catalan (n + 2) : ℚ) := by
        rw [Finset.sum_range_succ, show n + 1 + (n + 1) = 2 * (n + 1) by omega, Nat.choose_self, mul_add, Finset.mul_sum]
        rw [show t * (t ^ (n + 1) * (catalan (n + 2) : ℚ) * (1 : ℕ)) = t ^ (n + 2) * (catalan (n + 2) : ℚ) by
          rw [pow_succ']; push_cast; ring]
      have hmid :
          (∑ m ∈ Finset.range (n + 1), t ^ (m + 1) * (catalan (m + 1) : ℚ) * ((n + 2 + m).choose (2 * m + 1) : ℚ)) -
          (∑ m ∈ Finset.range (n + 1), t ^ (m + 1) * (catalan (m + 1) : ℚ) * ((n + 1 + m).choose (2 * m + 1) : ℚ)) =
          ∑ m ∈ Finset.range (n + 1),
            t * (t ^ m * (catalan (m + 1) : ℚ) * ((n + 1 + m).choose (2 * m) : ℚ)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro m _
        rw [show n + 2 + m = (n + 1 + m) + 1 by omega, Nat.choose_succ_succ, pow_succ']
        push_cast; ring
      rw [htop, hL]
      linarith

lemma M_ps_one : M_ps 1 = S_ps := by
  have h1 := M_ps_quad 1
  simp only [map_one, one_mul] at h1
  have hdiff : (X * (M_ps 1 + S_ps) - (1 - X)) * (M_ps 1 - S_ps) = 0 := by
    linear_combination h1 - sch_quad
  have hu : PowerSeries.constantCoeff (X * (M_ps 1 + S_ps) - (1 - X)) ≠ 0 := by simp
  have hz := ps_eq_zero_of_mul_unit hu hdiff
  linear_combination hz

lemma M_ps_neg_one : M_ps (-1) = 1 := by
  have h1 := M_ps_quad (-1)
  have hfac : (1 + X * M_ps (-1)) * (M_ps (-1) - 1) = 0 := by
    have hC : PowerSeries.C (-1 : ℚ) = -1 := by simp
    rw [hC] at h1
    linear_combination -h1
  have hu : PowerSeries.constantCoeff (1 + X * M_ps (-1)) ≠ 0 := by simp
  have hz := ps_eq_zero_of_mul_unit hu hfac
  linear_combination hz

lemma even_catalan_sum (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
      (catalan (2 * i) : ℚ) * (chooseZ (n + 2 * i) ((n : ℤ) - 2 * i) : ℚ) =
    PowerSeries.coeff n P_half := by
  have havg : P_half = (M_ps 1 + M_ps (-1)) * PowerSeries.C (1 / 2 : ℚ) := by
    rw [P_half, M_ps_one, M_ps_neg_one, add_comm]
  rw [havg, mul_comm, PowerSeries.coeff_C_mul, map_add, coeff_M_ps, coeff_M_ps, ← Finset.sum_add_distrib]
  have hzero_odd : ∀ k ∈ Finset.range (n + 1),
      (1 : ℚ) ^ k * (catalan k : ℚ) * ((n + k).choose (2 * k) : ℚ) +
      (-1 : ℚ) ^ k * (catalan k : ℚ) * ((n + k).choose (2 * k) : ℚ) =
      if k % 2 = 0 then 2 * (catalan k : ℚ) * ((n + k).choose (2 * k) : ℚ) else 0 := by
    intro k _
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · simp [pow_mul]; ring
    · simp [pow_add, pow_mul]
  rw [Finset.sum_congr rfl hzero_odd, Finset.mul_sum]
  have hsimp : ∑ k ∈ Finset.range (n + 1),
      (1 / 2 : ℚ) * (if k % 2 = 0 then 2 * (catalan k : ℚ) * ((n + k).choose (2 * k) : ℚ) else 0) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % 2 = 0),
        (catalan k : ℚ) * ((n + k).choose (2 * k) : ℚ) := by
    symm
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring
  rw [hsimp]
  have hfilt : ∑ i ∈ Finset.range (n + 1),
      (catalan (2 * i) : ℚ) * (chooseZ (n + 2 * i) ((n : ℤ) - 2 * i) : ℚ) =
      ∑ i ∈ (Finset.range (n + 1)).filter (fun i => 2 * i ≤ n),
        (catalan (2 * i) : ℚ) * ((n + 2 * i).choose (2 * (2 * i)) : ℚ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun i => 2 * i ≤ n)]
    have hvan : ∑ i ∈ (Finset.range (n + 1)).filter (fun i => ¬ 2 * i ≤ n),
        (catalan (2 * i) : ℚ) * (chooseZ (n + 2 * i) ((n : ℤ) - 2 * i) : ℚ) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [chooseZ_of_neg (by omega)]; simp
    rw [hvan, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [chooseZ_of_nonneg (by omega)]
    have hto : ((n : ℤ) - 2 * i).toNat = n - 2 * i := by omega
    rw [hto]
    have hsym : (n + 2 * i).choose (n - 2 * i) = (n + 2 * i).choose (2 * (2 * i)) := by
      rw [← Nat.choose_symm (by omega : n - 2 * i ≤ n + 2 * i)]
      congr 1; omega
    rw [hsym]; push_cast; rfl
  rw [hfilt]
  apply Finset.sum_bij (fun i _ => 2 * i)
  · intro i hi; rw [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
  · intro i1 _ i2 _ heq; omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨k / 2, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_range]; omega
  · intro i _; rfl

/-! ### Power series `inv1mX = 1 / (1 - X)` and all four terms of `F_lean` -/

noncomputable def inv1mX : PowerSeries ℚ :=
  PowerSeries.mk fun _ => 1

lemma constantCoeff_inv1mX : PowerSeries.constantCoeff inv1mX = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [inv1mX]

lemma one_sub_X_mul_inv1mX : (1 - X) * inv1mX = 1 := by
  ext n
  cases n with
  | zero => simp [constantCoeff_inv1mX]
  | succ n =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]
    simp [inv1mX]

lemma coeff_inv1mX_pow (m n : ℕ) :
    PowerSeries.coeff n (inv1mX ^ (m + 1)) = ((n + m).choose n : ℚ) := by
  induction m generalizing n with
  | zero => simp [inv1mX]
  | succ m ih =>
    rw [pow_succ, coeff_mul_range]
    have hsum : ∑ j ∈ Finset.range (n + 1),
        PowerSeries.coeff j (inv1mX ^ (m + 1)) * PowerSeries.coeff (n - j) inv1mX =
        ∑ j ∈ Finset.range (n + 1), ((j + m).choose m : ℚ) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [ih j, show PowerSeries.coeff (n - j) inv1mX = 1 from by simp [inv1mX], mul_one]
      have hsym : (j + m).choose j = (j + m).choose m := by
        rw [← Nat.choose_symm (by omega : j ≤ j + m)]
        congr 1; omega
      rw [hsym]
    rw [hsum]
    have hhs : ∀ N : ℕ, ∑ j ∈ Finset.range (N + 1), ((j + m).choose m : ℚ) =
        ((N + (m + 1)).choose (m + 1) : ℚ) := by
      intro N
      induction N with
      | zero => simp
      | succ N ihN =>
        rw [Finset.sum_range_succ, ihN]
        rw [show N + 1 + (m + 1) = (N + (m + 1)) + 1 by omega, Nat.choose_succ_succ]
        rw [show N + 1 + m = N + (m + 1) by omega]
        push_cast; ring
    rw [hhs n]
    have hsym : (n + (m + 1)).choose (m + 1) = (n + (m + 1)).choose n := by
      rw [← Nat.choose_symm (by omega : m + 1 ≤ n + (m + 1))]
      congr 1; omega
    rw [hsym]

lemma alt_choose_sum (r d : ℕ) (hr : 1 ≤ r) :
    ∑ i ∈ Finset.range (d + 1), (-1 : ℚ) ^ i * (r.choose (d - i) : ℚ) =
      ((r - 1).choose d : ℚ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.sub_zero, one_mul]
    have hshift : ∑ k ∈ Finset.range (d + 1), (-1 : ℚ) ^ (k + 1) * (r.choose (d + 1 - (k + 1)) : ℚ) =
        - ∑ k ∈ Finset.range (d + 1), (-1 : ℚ) ^ k * (r.choose (d - k) : ℚ) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_succ', show d + 1 - (k + 1) = d - k by omega]
      ring
    rw [hshift, ih]
    have hpas : r.choose (d + 1) = (r - 1).choose d + (r - 1).choose (d + 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega]
      exact Nat.choose_succ_succ (r - 1) d
    have hq : (r.choose (d + 1) : ℚ) = ((r - 1).choose d : ℚ) + ((r - 1).choose (d + 1) : ℚ) := by
      exact_mod_cast hpas
    linarith

lemma term24_eq (a d : ℕ) :
    ((d + a).choose d : ℚ) +
      2 * (∑ i ∈ Finset.Icc 1 d, (-1 : ℚ) ^ i * ((d + a).choose (d - i) : ℚ)) =
    PowerSeries.coeff d ((1 - 2 * X) * inv1mX ^ (a + 1)) := by
  have hIcc : ∑ i ∈ Finset.Icc 1 d, (-1 : ℚ) ^ i * ((d + a).choose (d - i) : ℚ) =
      (∑ i ∈ Finset.range (d + 1), (-1 : ℚ) ^ i * ((d + a).choose (d - i) : ℚ)) -
        ((d + a).choose d : ℚ) := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.sub_zero, one_mul, add_sub_cancel_right]
    apply Finset.sum_bij (fun i _ => i - 1)
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    · intro i1 hi1 i2 hi2 heq; rw [Finset.mem_Icc] at hi1 hi2; omega
    · intro k hk; rw [Finset.mem_range] at hk
      refine ⟨k + 1, ?_, by omega⟩; rw [Finset.mem_Icc]; omega
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [show i - 1 + 1 = i by omega]
  rw [hIcc]
  cases d with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp [constantCoeff_inv1mX]
  | succ d =>
    rw [alt_choose_sum (d + 1 + a) (d + 1) (by omega)]
    have hcoeff : PowerSeries.coeff (d + 1) ((1 - 2 * X) * inv1mX ^ (a + 1)) =
        PowerSeries.coeff (d + 1) (inv1mX ^ (a + 1)) -
        2 * PowerSeries.coeff d (inv1mX ^ (a + 1)) := by
      have h2 : (2 : PowerSeries ℚ) * X * inv1mX ^ (a + 1) =
          PowerSeries.C 2 * (X * inv1mX ^ (a + 1)) := by
        rw [C_eq_ofNat 2]; ring
      rw [sub_mul, one_mul, map_sub, h2, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    rw [hcoeff, coeff_inv1mX_pow, coeff_inv1mX_pow]
    have hpas : (d + 1 + a).choose (d + 1) = (d + a).choose d + (d + a).choose (d + 1) := by
      rw [show d + 1 + a = (d + a) + 1 by omega, Nat.choose_succ_succ]
    have hq : ((d + 1 + a).choose (d + 1) : ℚ) =
        ((d + a).choose d : ℚ) + ((d + a).choose (d + 1) : ℚ) := by exact_mod_cast hpas
    rw [show d + 1 + a - 1 = d + a by omega]
    linarith

lemma term3_eq (a d : ℕ) :
    ∑ i ∈ Finset.range (d + 1),
      (catalan (2 * i) : ℚ) * (chooseZ (d + a - 1 + 2 * i) ((d : ℤ) - 1 - 2 * i) : ℚ) =
    PowerSeries.coeff d (X * P_half * inv1mX ^ a) := by
  induction a generalizing d with
  | zero =>
    cases d with
    | zero =>
      rw [pow_zero, mul_one, PowerSeries.coeff_zero_X_mul, Finset.sum_range_one]
      rw [chooseZ_of_neg (by omega)]; simp
    | succ d =>
      simp only [pow_zero, mul_one, PowerSeries.coeff_succ_X_mul]
      rw [Finset.sum_range_succ, chooseZ_of_neg (by omega)]
      simp only [Int.cast_zero, mul_zero, add_zero]
      have hcongr : ∑ i ∈ Finset.range (d + 1),
          (catalan (2 * i) : ℚ) * (chooseZ (d + 1 + 0 - 1 + 2 * i) (((d + 1 : ℕ) : ℤ) - 1 - 2 * i) : ℚ) =
          ∑ i ∈ Finset.range (d + 1),
          (catalan (2 * i) : ℚ) * (chooseZ (d + 2 * i) ((d : ℤ) - 2 * i) : ℚ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show d + 1 + 0 - 1 + 2 * i = d + 2 * i by omega]
        congr 2; push_cast; ring
      rw [hcongr, even_catalan_sum]
  | succ a ih =>
    have hstep_ps : (1 - X) * (X * P_half * inv1mX ^ (a + 1)) = X * P_half * inv1mX ^ a := by
      rw [pow_succ]
      calc (1 - X) * (X * P_half * (inv1mX ^ a * inv1mX))
          = (X * P_half * inv1mX ^ a) * ((1 - X) * inv1mX) := by ring
        _ = X * P_half * inv1mX ^ a := by rw [one_sub_X_mul_inv1mX, mul_one]
    induction d with
    | zero =>
      rw [mul_assoc, PowerSeries.coeff_zero_X_mul, Finset.sum_range_one]
      rw [chooseZ_of_neg (by omega)]; simp
    | succ d ihd =>
      have hc := congrArg (PowerSeries.coeff (d + 1)) hstep_ps
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul] at hc
      have hsum_diff :
          (∑ i ∈ Finset.range (d + 2),
            (catalan (2 * i) : ℚ) * (chooseZ (d + 1 + (a + 1) - 1 + 2 * i) (((d + 1 : ℕ) : ℤ) - 1 - 2 * i) : ℚ)) -
          (∑ i ∈ Finset.range (d + 1),
            (catalan (2 * i) : ℚ) * (chooseZ (d + (a + 1) - 1 + 2 * i) ((d : ℤ) - 1 - 2 * i) : ℚ)) =
          ∑ i ∈ Finset.range (d + 2),
            (catalan (2 * i) : ℚ) * (chooseZ (d + 1 + a - 1 + 2 * i) (((d + 1 : ℕ) : ℤ) - 1 - 2 * i) : ℚ) := by
        have hext : ∑ i ∈ Finset.range (d + 1),
            (catalan (2 * i) : ℚ) * (chooseZ (d + (a + 1) - 1 + 2 * i) ((d : ℤ) - 1 - 2 * i) : ℚ) =
            ∑ i ∈ Finset.range (d + 2),
            (catalan (2 * i) : ℚ) * (chooseZ (d + (a + 1) - 1 + 2 * i) ((d : ℤ) - 1 - 2 * i) : ℚ) := by
          symm
          rw [Finset.sum_range_succ, chooseZ_of_neg (by omega)]
          simp
        rw [hext, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_sub]
        congr 1
        by_cases h2i : 2 * i ≤ d
        · rw [chooseZ_of_nonneg (by omega : (0 : ℤ) ≤ ((d + 1 : ℕ) : ℤ) - 1 - 2 * i)]
          rw [chooseZ_of_nonneg (by omega : (0 : ℤ) ≤ ((d + 1 : ℕ) : ℤ) - 1 - 2 * i)]
          have hto1 : (((d + 1 : ℕ) : ℤ) - 1 - 2 * i).toNat = d - 2 * i := by omega
          rw [hto1]
          by_cases hEq : 2 * i = d
          · rw [chooseZ_of_neg (by omega : (d : ℤ) - 1 - 2 * i < 0)]
            simp [show d - 2 * i = 0 by omega]
          · rw [chooseZ_of_nonneg (by omega : (0 : ℤ) ≤ (d : ℤ) - 1 - 2 * i)]
            have hto2 : ((d : ℤ) - 1 - 2 * i).toNat = d - 1 - 2 * i := by omega
            rw [hto2]
            have hpas : (d + 1 + (a + 1) - 1 + 2 * i).choose (d - 2 * i) =
                (d + (a + 1) - 1 + 2 * i).choose (d - 1 - 2 * i) +
                (d + 1 + a - 1 + 2 * i).choose (d - 2 * i) := by
              rw [show d + 1 + (a + 1) - 1 + 2 * i = (d + a + 2 * i) + 1 by omega,
                  show d + (a + 1) - 1 + 2 * i = d + a + 2 * i by omega,
                  show d + 1 + a - 1 + 2 * i = d + a + 2 * i by omega,
                  show d - 2 * i = (d - 1 - 2 * i) + 1 by omega,
                  Nat.choose_succ_succ]
            have hq : ((d + 1 + (a + 1) - 1 + 2 * i).choose (d - 2 * i) : ℚ) =
                ((d + (a + 1) - 1 + 2 * i).choose (d - 1 - 2 * i) : ℚ) +
                ((d + 1 + a - 1 + 2 * i).choose (d - 2 * i) : ℚ) := by exact_mod_cast hpas
            push_cast; linarith
        · rw [chooseZ_of_neg (by omega : ((d + 1 : ℕ) : ℤ) - 1 - 2 * i < 0),
              chooseZ_of_neg (by omega : (d : ℤ) - 1 - 2 * i < 0),
              chooseZ_of_neg (by omega : ((d + 1 : ℕ) : ℤ) - 1 - 2 * i < 0)]
          simp
      rw [ih (d + 1)] at hsum_diff
      linarith

/-! ### Exact generating function `G_ps a b` for `F_lean (d + a) (d + b) d` -/

noncomputable def K_ps : ℕ → PowerSeries ℚ
  | 0 => D_ps * (1 - X * S_ps) ^ 2 * (1 - 2 * u_ps ^ 2) * PowerSeries.C (1 / 2 : ℚ)
  | 1 => D_ps * (1 - X * S_ps) * (1 - 2 * u_ps ^ 2) * PowerSeries.C (1 / 2 : ℚ)
  | a + 2 => D_ps * P_half ^ a * (1 - 2 * u_ps ^ 2) * PowerSeries.C (1 / 2 : ℚ)

lemma constantCoeff_K_ps (a : ℕ) : PowerSeries.constantCoeff (K_ps a) = 1 / 2 := by
  cases a with
  | zero => simp [K_ps, constantCoeff_D_ps, constantCoeff_u_ps]
  | succ a =>
    cases a with
    | zero => simp [K_ps, constantCoeff_D_ps, constantCoeff_u_ps]
    | succ a => simp [K_ps, constantCoeff_D_ps, constantCoeff_P_half, constantCoeff_u_ps]

lemma K_ps_succ (a : ℕ) : K_ps (a + 1) = K_ps a * P_half := by
  cases a with
  | zero =>
    simp only [K_ps]
    calc D_ps * (1 - X * S_ps) * (1 - 2 * u_ps ^ 2) * PowerSeries.C (1 / 2)
        = D_ps * (1 - X * S_ps) * ((1 - X * S_ps) * P_half) * (1 - 2 * u_ps ^ 2) * PowerSeries.C (1 / 2) := by
          rw [h_inv_1mXS, mul_one]
      _ = D_ps * (1 - X * S_ps) ^ 2 * (1 - 2 * u_ps ^ 2) * PowerSeries.C (1 / 2) * P_half := by ring
  | succ a =>
    cases a with
    | zero =>
      simp only [K_ps, pow_zero, mul_one]
      calc D_ps * (1 - 2 * u_ps ^ 2) * PowerSeries.C (1 / 2)
          = D_ps * ((1 - X * S_ps) * P_half) * (1 - 2 * u_ps ^ 2) * PowerSeries.C (1 / 2) := by
            rw [h_inv_1mXS, mul_one]
        _ = D_ps * (1 - X * S_ps) * (1 - 2 * u_ps ^ 2) * PowerSeries.C (1 / 2) * P_half := by ring
    | succ a =>
      simp only [K_ps, pow_succ]
      ring

noncomputable def G_ps (a b : ℕ) : PowerSeries ℚ :=
  K_ps a * S_ps ^ b + (1 + X * S_ps) * inv1mX ^ a * PowerSeries.C (1 / 2 : ℚ)

lemma h_one_sub_two_u_sq :
    (1 - 2 * u_ps ^ 2 : PowerSeries ℚ) = 1 - 2 * X ^ 2 * S_ps ^ 2 * P_half ^ 2 := by
  have hu : u_ps = X * S_ps * P_half := by
    have h2 : (2 : PowerSeries ℚ) * (u_ps - X * S_ps * P_half) = 0 := by
      linear_combination two_mul_u_ps + h_L_b_step
    have hz := ps_eq_zero_of_mul_unit constantCoeff_two_ne_zero h2
    linear_combination hz
  rw [hu]; ring

private def L_shift (a b d : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (d + 1),
    (2 : ℚ) ^ i * ((d + b).choose i : ℚ) * (chooseZ (d + a - 2) ((d : ℤ) - i) : ℚ)

private def L_shift2 (a b d : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (d + 1),
    (2 : ℚ) ^ i * ((d + b).choose i : ℚ) * (chooseZ (d + a - 2) ((d : ℤ) - i - 2) : ℚ)

private lemma L_shift2_eq (a b d : ℕ) :
    L_shift2 a b d = PowerSeries.coeff d (X ^ 2 * (D_ps * S_ps ^ (b + 2) * P_half ^ a)) := by
  cases d with
  | zero =>
    simp [L_shift2, pow_two, chooseZ, OMA.S_arxiv_2610_07442.choose]
  | succ d =>
    cases d with
    | zero =>
      simp only [L_shift2, pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
      apply Finset.sum_eq_zero
      intro i _
      rw [chooseZ_of_neg (by omega)]; simp
    | succ m =>
      rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, ← coeff_L_target]
      unfold L_shift2 L_val
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rw [chooseZ_of_neg (by omega), chooseZ_of_neg (by omega)]
      simp only [Int.cast_zero, mul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro i hi
      have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [chooseZ_of_nonneg (by omega)]
      have hto : (((m + 2 : ℕ) : ℤ) - (i : ℤ) - 2).toNat = m - i := by omega
      rw [hto, show m + 2 + b = m + (b + 2) by omega, show m + 2 + a - 2 = m + a by omega]
      push_cast; rfl

private lemma L_shift_eq_ge2 (a b d : ℕ) :
    L_shift (a + 2) b d = PowerSeries.coeff d (D_ps * S_ps ^ b * P_half ^ a) := by
  rw [← coeff_L_target]
  unfold L_shift L_val
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [chooseZ_of_nonneg (by omega)]
  have hto : ((d : ℤ) - (i : ℤ)).toNat = d - i := by omega
  rw [hto, show d + (a + 2) - 2 = d + a by omega]
  push_cast; rfl

private lemma L_shift_eq_1 (b d : ℕ) (hd : d ≠ 0) :
    L_shift 1 b d = PowerSeries.coeff d (D_ps * S_ps ^ b * (1 - X * S_ps)) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hps : D_ps * S_ps ^ b * (1 - X * S_ps) = D_ps * S_ps ^ b - X * (D_ps * S_ps ^ (b + 1)) := by
    rw [pow_succ]; ring
  rw [hps, map_sub, PowerSeries.coeff_succ_X_mul]
  have h1 : PowerSeries.coeff (m + 1) (D_ps * S_ps ^ b) = L_val 0 b (m + 1) := by
    simpa using (coeff_L_target 0 b (m + 1)).symm
  have h2 : PowerSeries.coeff m (D_ps * S_ps ^ (b + 1)) = L_val 0 (b + 1) m := by
    simpa using (coeff_L_target 0 (b + 1) m).symm
  rw [h1, h2]
  unfold L_shift L_val
  simp only [add_zero]
  rw [Finset.sum_range_succ (fun i => (2 : ℚ) ^ i * ((m + 1 + b).choose i : ℚ) * ((m + 1).choose (m + 1 - i) : ℚ))]
  rw [Finset.sum_range_succ (fun i => (2 : ℚ) ^ i * ((m + 1 + b).choose i : ℚ) * (chooseZ (m + 1 + 1 - 2) (((m + 1 : ℕ) : ℤ) - i) : ℚ))]
  rw [chooseZ_of_nonneg (by omega)]
  have hto0 : (((m + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ)).toNat = 0 := by omega
  simp only [hto0, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, Int.cast_one, mul_one]
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [chooseZ_of_nonneg (by omega)]
  have hto : (((m + 1 : ℕ) : ℤ) - (i : ℤ)).toNat = m + 1 - i := by omega
  rw [hto, show m + 1 + 1 - 2 = m by omega, show m + (b + 1) = m + 1 + b by omega]
  have hpas : (m + 1).choose (m + 1 - i) = m.choose (m - i) + m.choose (m + 1 - i) := by
    rw [show m + 1 - i = (m - i) + 1 by omega, Nat.choose_succ_succ]
  have hq : ((m + 1).choose (m + 1 - i) : ℚ) = (m.choose (m - i) : ℚ) + (m.choose (m + 1 - i) : ℚ) := by
    exact_mod_cast hpas
  push_cast; rw [hq]; ring

private lemma L_shift_eq_0 (b d : ℕ) (hd : 2 ≤ d) :
    L_shift 0 b d = PowerSeries.coeff d (D_ps * S_ps ^ b * (1 - X * S_ps) ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hps : D_ps * S_ps ^ b * (1 - X * S_ps) ^ 2 =
      D_ps * S_ps ^ b * (1 - X * S_ps) - X * (D_ps * S_ps ^ (b + 1) * (1 - X * S_ps)) := by
    rw [pow_succ S_ps b]; ring
  rw [hps, map_sub, PowerSeries.coeff_succ_X_mul]
  rw [← L_shift_eq_1 b (m + 2) (by omega), ← L_shift_eq_1 (b + 1) (m + 1) (by omega)]
  unfold L_shift
  rw [Finset.sum_range_succ (fun i => (2 : ℚ) ^ i * ((m + 2 + b).choose i : ℚ) * (chooseZ (m + 2 + 1 - 2) (((m + 2 : ℕ) : ℤ) - i) : ℚ))]
  rw [Finset.sum_range_succ (fun i => (2 : ℚ) ^ i * ((m + 2 + b).choose i : ℚ) * (chooseZ (m + 2 + 0 - 2) (((m + 2 : ℕ) : ℤ) - i) : ℚ))]
  rw [chooseZ_of_nonneg (by omega), chooseZ_of_nonneg (by omega)]
  have hto0 : (((m + 2 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ)).toNat = 0 := by omega
  simp only [hto0, Nat.choose_zero_right]
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [chooseZ_of_nonneg (by omega), chooseZ_of_nonneg (by omega), chooseZ_of_nonneg (by omega)]
  have hto1 : (((m + 2 : ℕ) : ℤ) - (i : ℤ)).toNat = m + 2 - i := by omega
  have hto2 : (((m + 1 : ℕ) : ℤ) - (i : ℤ)).toNat = m + 1 - i := by omega
  rw [hto1, hto2, show m + 2 + 1 - 2 = m + 1 by omega, show m + 2 + 0 - 2 = m by omega,
      show m + 1 + (b + 1) = m + 2 + b by omega]
  have hpas : (m + 1).choose (m + 2 - i) = m.choose (m + 1 - i) + m.choose (m + 2 - i) := by
    rw [show m + 2 - i = (m + 1 - i) + 1 by omega, Nat.choose_succ_succ]
  have hq : ((m + 1).choose (m + 2 - i) : ℚ) = (m.choose (m + 1 - i) : ℚ) + (m.choose (m + 2 - i) : ℚ) := by
    exact_mod_cast hpas
  push_cast; rw [hq]; ring

theorem F_lean_eq_coeff_G_ps (a b d : ℕ) :
    (F_lean (d + a) (d + b) d : ℚ) = PowerSeries.coeff d (G_ps a b) := by
  by_cases hd0 : d = 0
  · subst hd0
    have hF0 : (F_lean (0 + a) (0 + b) 0 : ℚ) = 1 := by
      simp [F_lean, chooseZ, OMA.S_arxiv_2610_07442.choose]
    have hG0 : PowerSeries.coeff 0 (G_ps a b) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      simp [G_ps, constantCoeff_K_ps, constantCoeff_S_ps, constantCoeff_inv1mX]
      norm_num
    rw [hF0, hG0]
  by_cases ha0d1 : a = 0 ∧ d = 1
  · rcases ha0d1 with ⟨rfl, rfl⟩
    have hF : (F_lean (1 + 0) (1 + b) 1 : ℚ) = (1 + b : ℚ) := by
      simp [F_lean, chooseZ, OMA.S_arxiv_2610_07442.choose, Finset.sum_range_succ]
      ring
    have hD0 : PowerSeries.coeff 0 D_ps = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_D_ps]
    have hD1 : PowerSeries.coeff 1 D_ps = 3 := by
      simp [D_ps, L_val, Finset.sum_range_succ]; norm_num
    have hS0 : PowerSeries.coeff 0 S_ps = 1 := coeff_zero_S_ps
    have hS1 : PowerSeries.coeff 1 S_ps = 2 := by
      simp [coeff_S_ps, Sch_succ, Sch_zero]
    have hSb0 : ∀ m : ℕ, PowerSeries.coeff 0 (S_ps ^ m) = 1 := fun m => by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]; simp [constantCoeff_S_ps]
    have hSb1 : ∀ m : ℕ, PowerSeries.coeff 1 (S_ps ^ m) = 2 * (m : ℚ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, coeff_mul_range, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.sub_zero, Nat.sub_self, hS0, hS1, hSb0 m, ih]
        push_cast; ring
    have hu0 : PowerSeries.coeff 0 u_ps = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_u_ps]
    have hu2_0 : PowerSeries.coeff 0 (1 - 2 * u_ps ^ 2 : PowerSeries ℚ) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]; simp [constantCoeff_u_ps]
    have hu2_1 : PowerSeries.coeff 1 (1 - 2 * u_ps ^ 2 : PowerSeries ℚ) = 0 := by
      have h2u : (2 : PowerSeries ℚ) * u_ps ^ 2 = PowerSeries.C 2 * (u_ps * u_ps) := by
        rw [C_eq_ofNat 2, pow_two]
      rw [map_sub, h2u, PowerSeries.coeff_C_mul, coeff_mul_range, Finset.sum_range_succ, Finset.sum_range_one]
      simp [hu0]
    have h1mXS0 : PowerSeries.coeff 0 ((1 - X * S_ps) ^ 2) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]; simp
    have h1mXS1 : PowerSeries.coeff 1 ((1 - X * S_ps) ^ 2) = -2 := by
      rw [pow_two, coeff_mul_range, Finset.sum_range_succ, Finset.sum_range_one]
      simp [hS0]; ring
    have hK0_0 : PowerSeries.coeff 0 (K_ps 0) = 1 / 2 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_K_ps]
    have hK0_1 : PowerSeries.coeff 1 (K_ps 0) = 1 / 2 := by
      have hKeq : K_ps 0 = PowerSeries.C (1 / 2 : ℚ) * ((D_ps * (1 - X * S_ps) ^ 2) * (1 - 2 * u_ps ^ 2)) := by
        simp [K_ps]; ring
      rw [hKeq, PowerSeries.coeff_C_mul, coeff_mul_range, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.sub_zero, Nat.sub_self, hu2_0, hu2_1, mul_zero, mul_one, zero_add]
      rw [coeff_mul_range, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.sub_zero, Nat.sub_self, hD0, hD1, h1mXS0, h1mXS1]
      norm_num
    have hG1 : PowerSeries.coeff 1 (G_ps 0 b) = 1 + (b : ℚ) := by
      simp only [G_ps, pow_zero, mul_one, map_add]
      have h1 : PowerSeries.coeff 1 (K_ps 0 * S_ps ^ b) = 1 / 2 + (b : ℚ) := by
        rw [coeff_mul_range, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.sub_zero, Nat.sub_self, hK0_0, hK0_1, hSb0 b, hSb1 b]; ring
      have h2 : PowerSeries.coeff 1 ((1 + X * S_ps) * PowerSeries.C (1 / 2 : ℚ)) = 1 / 2 := by
        rw [mul_comm, PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_one, PowerSeries.coeff_succ_X_mul, hS0]
        simp
      rw [h1, h2]; ring
    rw [hF, hG1]
  have hF_split :
      (F_lean (d + a) (d + b) d : ℚ) =
      (1 / 2 : ℚ) * (L_shift a b d - 2 * L_shift2 a b d -
        ((chooseZ (d + a - 2) (d : ℤ) : ℚ) - 2 * (chooseZ (d + a - 2) ((d : ℤ) - 2) : ℚ))) +
      PowerSeries.coeff d ((1 - 2 * X) * inv1mX ^ (a + 1)) +
      PowerSeries.coeff d (X * P_half * inv1mX ^ a) := by
    rw [← term24_eq a d, ← term3_eq a d]
    unfold F_lean L_shift L_shift2
    push_cast
    have hT1 :
        (∑ i ∈ Finset.Icc 1 d, (2 : ℚ) ^ (i - 1) * ((d + b).choose i : ℚ) *
          ((chooseZ (d + a - 2) ((d : ℤ) - (i : ℤ)) : ℚ) -
            2 * (chooseZ (d + a - 2) ((d : ℤ) - (i : ℤ) - 2) : ℚ))) =
        (1 / 2 : ℚ) *
          ((∑ i ∈ Finset.range (d + 1), (2 : ℚ) ^ i * ((d + b).choose i : ℚ) *
              (chooseZ (d + a - 2) ((d : ℤ) - (i : ℤ)) : ℚ)) -
           2 * (∑ i ∈ Finset.range (d + 1), (2 : ℚ) ^ i * ((d + b).choose i : ℚ) *
              (chooseZ (d + a - 2) ((d : ℤ) - (i : ℤ) - 2) : ℚ)) -
           ((chooseZ (d + a - 2) (d : ℤ) : ℚ) - 2 * (chooseZ (d + a - 2) ((d : ℤ) - 2) : ℚ))) := by
      have hcomb :
          (∑ i ∈ Finset.range (d + 1), (2 : ℚ) ^ i * ((d + b).choose i : ℚ) *
              (chooseZ (d + a - 2) ((d : ℤ) - (i : ℤ)) : ℚ)) -
          2 * (∑ i ∈ Finset.range (d + 1), (2 : ℚ) ^ i * ((d + b).choose i : ℚ) *
              (chooseZ (d + a - 2) ((d : ℤ) - (i : ℤ) - 2) : ℚ)) =
          ∑ i ∈ Finset.range (d + 1), (2 : ℚ) ^ i * ((d + b).choose i : ℚ) *
            ((chooseZ (d + a - 2) ((d : ℤ) - (i : ℤ)) : ℚ) -
              2 * (chooseZ (d + a - 2) ((d : ℤ) - (i : ℤ) - 2) : ℚ)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hcomb, Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, sub_zero,
        add_sub_cancel_right]
      rw [Finset.mul_sum]
      apply Finset.sum_bij (fun i _ => i - 1)
      · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
      · intro i1 hi1 i2 hi2 heq; rw [Finset.mem_Icc] at hi1 hi2; omega
      · intro k hk; rw [Finset.mem_range] at hk
        refine ⟨k + 1, ?_, by omega⟩; rw [Finset.mem_Icc]; omega
      · intro i hi
        rw [Finset.mem_Icc] at hi
        rw [show i - 1 + 1 = i by omega]
        have h2p : (2 : ℚ) ^ i = 2 * (2 : ℚ) ^ (i - 1) := by
          conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
        rw [h2p]; ring
    rw [hT1]; ring
  rw [hF_split]
  have hK_part :
      (1 / 2 : ℚ) * (L_shift a b d - 2 * L_shift2 a b d) =
      PowerSeries.coeff d (K_ps a * S_ps ^ b) := by
    rw [L_shift2_eq]
    cases a with
    | zero =>
      have hd2 : 2 ≤ d := by omega
      rw [L_shift_eq_0 b d hd2]
      have hps : K_ps 0 * S_ps ^ b =
          PowerSeries.C (1 / 2 : ℚ) *
            (D_ps * S_ps ^ b * (1 - X * S_ps) ^ 2 -
             PowerSeries.C 2 * (X ^ 2 * (D_ps * S_ps ^ (b + 2) * P_half ^ 0))) := by
        simp only [K_ps, pow_zero, mul_one, h_one_sub_two_u_sq, C_eq_ofNat 2]
        have hP2 : ((1 - X * S_ps) * P_half) ^ 2 = 1 := by rw [h_inv_1mXS, one_pow]
        have hS2 : S_ps ^ (b + 2) = S_ps ^ b * S_ps ^ 2 := by rw [pow_add]
        rw [hS2]
        linear_combination -(PowerSeries.C (1 / 2 : ℚ) * D_ps * S_ps ^ b * 2 * X ^ 2 * S_ps ^ 2) * hP2
      rw [hps, PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C_mul]
    | succ a =>
      cases a with
      | zero =>
        rw [L_shift_eq_1 b d hd0]
        have hps : K_ps 1 * S_ps ^ b =
            PowerSeries.C (1 / 2 : ℚ) *
              (D_ps * S_ps ^ b * (1 - X * S_ps) -
               PowerSeries.C 2 * (X ^ 2 * (D_ps * S_ps ^ (b + 2) * P_half ^ 1))) := by
          simp only [K_ps, pow_one, h_one_sub_two_u_sq, C_eq_ofNat 2]
          have hS2 : S_ps ^ (b + 2) = S_ps ^ b * S_ps ^ 2 := by rw [pow_add]
          rw [hS2]
          linear_combination -(PowerSeries.C (1 / 2 : ℚ) * D_ps * S_ps ^ b * 2 * X ^ 2 * S_ps ^ 2 * P_half) * h_inv_1mXS
        rw [hps, PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C_mul]
      | succ a =>
        rw [L_shift_eq_ge2 a b d]
        have hps : K_ps (a + 2) * S_ps ^ b =
            PowerSeries.C (1 / 2 : ℚ) *
              (D_ps * S_ps ^ b * P_half ^ a -
               PowerSeries.C 2 * (X ^ 2 * (D_ps * S_ps ^ (b + 2) * P_half ^ (a + 2)))) := by
          simp only [K_ps, h_one_sub_two_u_sq, C_eq_ofNat 2]
          rw [pow_add S_ps b 2, pow_add P_half a 2]
          ring
        rw [hps, PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C_mul]
  have h1st : (chooseZ (d + a - 2) (d : ℤ) : ℚ) =
      PowerSeries.coeff d ((1 - X) * inv1mX ^ a) := by
    rw [chooseZ_of_nonneg (by omega), Int.toNat_natCast]
    cases a with
    | zero =>
      have hd2 : 2 ≤ d := by omega
      simp only [add_zero, pow_zero, mul_one, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X]
      rw [Nat.choose_eq_zero_of_lt (by omega : d - 2 < d)]
      have hne0 : d ≠ 0 := by omega
      have hne1 : d ≠ 1 := by omega
      simp [hne0, hne1]
    | succ a =>
      cases a with
      | zero =>
        change ((d + 1 - 2).choose d : ℚ) = PowerSeries.coeff d ((1 - X) * inv1mX ^ 1)
        rw [pow_one, one_sub_X_mul_inv1mX, PowerSeries.coeff_one, if_neg hd0,
            Nat.choose_eq_zero_of_lt (by omega : d + 1 - 2 < d)]
        simp
      | succ a =>
        have hps : (1 - X) * inv1mX ^ (a + 2) = inv1mX ^ (a + 1) := by
          rw [pow_succ']
          calc (1 - X) * (inv1mX * inv1mX ^ (a + 1))
              = ((1 - X) * inv1mX) * inv1mX ^ (a + 1) := by ring
            _ = inv1mX ^ (a + 1) := by rw [one_sub_X_mul_inv1mX, one_mul]
        rw [hps, coeff_inv1mX_pow, show d + (a + 2) - 2 = d + a by omega]
        push_cast; rfl
  have h2nd : (chooseZ (d + a - 2) ((d : ℤ) - 2) : ℚ) =
      PowerSeries.coeff d (X ^ 2 * inv1mX ^ (a + 1)) := by
    cases d with
    | zero => exact absurd rfl hd0
    | succ d =>
      cases d with
      | zero =>
        rw [chooseZ_of_neg (by omega), pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
        exact Int.cast_zero
      | succ m =>
        rw [chooseZ_of_nonneg (by omega)]
        have hto : (((m + 2 : ℕ) : ℤ) - 2).toNat = m := by omega
        rw [hto, show m + 2 + a - 2 = m + a by omega]
        rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, coeff_inv1mX_pow]
        push_cast; rfl
  have hb_indep_ps :
      PowerSeries.C (-1 / 2 : ℚ) * ((1 - X) * inv1mX ^ a) +
      X ^ 2 * inv1mX ^ (a + 1) +
      (1 - 2 * X) * inv1mX ^ (a + 1) +
      X * P_half * inv1mX ^ a =
      (1 + X * S_ps) * inv1mX ^ a * PowerSeries.C (1 / 2 : ℚ) := by
    have h2 : (2 : PowerSeries ℚ) *
        (PowerSeries.C (-1 / 2 : ℚ) * ((1 - X) * inv1mX ^ a) +
         X ^ 2 * inv1mX ^ (a + 1) +
         (1 - 2 * X) * inv1mX ^ (a + 1) +
         X * P_half * inv1mX ^ a -
         (1 + X * S_ps) * inv1mX ^ a * PowerSeries.C (1 / 2 : ℚ)) = 0 := by
      rw [pow_succ inv1mX a]
      linear_combination
        ((1 - X) * inv1mX ^ a) * two_mul_C_neg_half
        + (2 * (1 - X) * inv1mX ^ a) * one_sub_X_mul_inv1mX
        + (X * inv1mX ^ a) * two_mul_P_half
        - ((1 + X * S_ps) * inv1mX ^ a) * two_mul_C_half
    have hz := ps_eq_zero_of_mul_unit constantCoeff_two_ne_zero h2
    linear_combination hz
  have hb_indep :
      -(1 / 2 : ℚ) * ((chooseZ (d + a - 2) (d : ℤ) : ℚ) - 2 * (chooseZ (d + a - 2) ((d : ℤ) - 2) : ℚ)) +
      PowerSeries.coeff d ((1 - 2 * X) * inv1mX ^ (a + 1)) +
      PowerSeries.coeff d (X * P_half * inv1mX ^ a) =
      PowerSeries.coeff d ((1 + X * S_ps) * inv1mX ^ a * PowerSeries.C (1 / 2 : ℚ)) := by
    have hc := congrArg (PowerSeries.coeff d) hb_indep_ps
    simp only [map_add, PowerSeries.coeff_C_mul] at hc
    rw [h1st, h2nd]
    linarith
  rw [G_ps, map_add, ← hK_part, ← hb_indep]
  ring

/-! ### All 7 recurrence identities for `F_lean` derived from `G_ps` -/

lemma G_ps_00 : G_ps 0 0 = 1 + X * S_ps := by
  have h1 : K_ps 0 = (1 + X * S_ps) * PowerSeries.C (1 / 2 : ℚ) := by
    have hmul : (2 : PowerSeries ℚ) * (1 - X - 2 * X * S_ps) *
        (K_ps 0 - (1 + X * S_ps) * PowerSeries.C (1 / 2 : ℚ)) = 0 := by
      simp only [K_ps]
      have hu2 : (4 : PowerSeries ℚ) * u_ps ^ 2 = (S_ps - 1) ^ 2 := by
        linear_combination (2 * u_ps + S_ps - 1) * two_mul_u_ps
      have h4 : (2 : PowerSeries ℚ) * ((2 : PowerSeries ℚ) * (1 - X - 2 * X * S_ps) *
          (D_ps * (1 - X * S_ps) ^ 2 * (1 - 2 * u_ps ^ 2) * PowerSeries.C (1 / 2 : ℚ) -
           (1 + X * S_ps) * PowerSeries.C (1 / 2 : ℚ))) = 0 := by
        linear_combination
          (2 * (1 - X - 2 * X * S_ps) * D_ps * (1 - X * S_ps) ^ 2 * (1 - 2 * u_ps ^ 2)
            - 2 * (1 - X - 2 * X * S_ps) * (1 + X * S_ps)) * two_mul_C_half
          + (2 * (1 - X * S_ps) ^ 2 * (1 - 2 * u_ps ^ 2)) * D_ps_mul_sq_eq_one
          - ((1 - X * S_ps) ^ 2) * hu2
          + (-X * S_ps ^ 2 + (3 * X + 1) * S_ps + (2 * X - 1)) * sch_quad
      exact ps_eq_zero_of_mul_unit constantCoeff_two_ne_zero h4
    have hu : PowerSeries.constantCoeff ((2 : PowerSeries ℚ) * (1 - X - 2 * X * S_ps)) ≠ 0 := by
      rw [map_mul, ← C_eq_ofNat 2, PowerSeries.constantCoeff_C]; simp
    have hz := ps_eq_zero_of_mul_unit hu hmul
    linear_combination hz
  simp only [G_ps, pow_zero, mul_one, h1]
  linear_combination (1 + X * S_ps) * two_mul_C_half

lemma G_ps_step_b (a b : ℕ) :
    (1 - X - X * S_ps) * G_ps a (b + 1) = G_ps a b - X * S_ps * inv1mX ^ a := by
  have hdiff : S_ps * G_ps a b - G_ps a (b + 1) = X * S_ps ^ 2 * inv1mX ^ a := by
    simp only [G_ps, pow_succ]
    linear_combination
      (inv1mX ^ a * PowerSeries.C (1 / 2 : ℚ)) * h_step_S
      + (X * S_ps ^ 2 * inv1mX ^ a) * two_mul_C_half
  calc (1 - X - X * S_ps) * G_ps a (b + 1)
      = (1 - X - X * S_ps) * (S_ps * G_ps a b - X * S_ps ^ 2 * inv1mX ^ a) := by
        linear_combination -(1 - X - X * S_ps) * hdiff
    _ = (S_ps * (1 - X - X * S_ps)) * (G_ps a b - X * S_ps * inv1mX ^ a) := by ring
    _ = G_ps a b - X * S_ps * inv1mX ^ a := by rw [h_inv_S, one_mul]

theorem F_d0 (r k : ℕ) : F_lean r k 0 = 1 := by
  simp [F_lean, chooseZ, OMA.S_arxiv_2610_07442.choose]

theorem F_r1 (k : ℕ) : F_lean 1 k 1 = (k : ℤ) := by
  simp [F_lean, chooseZ, OMA.S_arxiv_2610_07442.choose, Finset.sum_range_succ]
  omega

theorem F_k1 (r : ℕ) (hr : 1 ≤ r) : F_lean r 1 1 = (r : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  simp [F_lean, chooseZ, OMA.S_arxiv_2610_07442.choose, Finset.sum_range_succ]
  ring

theorem F_diag (n : ℕ) (hn : 1 ≤ n) : F_lean n n n = (Sch (n - 1) : ℤ) := by
  suffices hq : (F_lean n n n : ℚ) = (Sch (n - 1) : ℚ) by exact_mod_cast hq
  have h1 := F_lean_eq_coeff_G_ps 0 0 n
  simp only [add_zero, G_ps_00] at h1
  rw [h1]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [coeff_S_ps]

theorem F_prop42 (r k : ℕ) (hr : 1 ≤ r) (hrk : r < k) :
    F_lean r k r = F_lean r (k - 1) r + F_lean (r - 1) (k - 1) (r - 1) +
      ∑ i ∈ Finset.Icc 2 r, (Sch (i - 2) : ℤ) * F_lean (r + 1 - i) (k + 1 - i) (r + 1 - i) := by
  suffices hq : (F_lean r k r : ℚ) = (F_lean r (k - 1) r : ℚ) + (F_lean (r - 1) (k - 1) (r - 1) : ℚ) +
      ∑ i ∈ Finset.Icc 2 r, (Sch (i - 2) : ℚ) * (F_lean (r + 1 - i) (k + 1 - i) (r + 1 - i) : ℚ) by
    exact_mod_cast hq
  set b := k - 1 - r
  have hstep := congrArg (PowerSeries.coeff r) (G_ps_step_b 0 b)
  simp only [pow_zero, mul_one, sub_mul, one_mul, map_sub] at hstep
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [PowerSeries.coeff_succ_X_mul, mul_assoc X S_ps, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, coeff_mul_range] at hstep
  rw [Finset.sum_range_succ] at hstep
  have hG0 : PowerSeries.coeff 0 (G_ps 0 (b + 1)) = 1 := by
    have := (F_lean_eq_coeff_G_ps 0 (b + 1) 0).symm
    simpa [F_d0] using this
  simp only [Nat.sub_self, hG0, mul_one] at hstep
  have hsum : ∑ j ∈ Finset.range m, PowerSeries.coeff j S_ps * PowerSeries.coeff (m - j) (G_ps 0 (b + 1)) =
      ∑ i ∈ Finset.Icc 2 (m + 1), (Sch (i - 2) : ℚ) * (F_lean (m + 1 + 1 - i) (k + 1 - i) (m + 1 + 1 - i) : ℚ) := by
    apply Finset.sum_bij (fun j _ => j + 2)
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro j1 _ j2 _ h; omega
    · intro i hi; rw [Finset.mem_Icc] at hi; refine ⟨i - 2, ?_, by omega⟩; rw [Finset.mem_range]; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [coeff_S_ps, show j + 2 - 2 = j by omega, ← F_lean_eq_coeff_G_ps]
      rw [show m + 1 + 1 - (j + 2) = m - j by omega, show (m - j) + 0 = m - j by omega,
          show (m - j) + (b + 1) = k + 1 - (j + 2) by omega]
  rw [hsum] at hstep
  have hF_l : PowerSeries.coeff (m + 1) (G_ps 0 (b + 1)) = (F_lean (m + 1) k (m + 1) : ℚ) := by
    rw [← F_lean_eq_coeff_G_ps, add_zero, show m + 1 + (b + 1) = k by omega]
  have hF_r1 : PowerSeries.coeff (m + 1) (G_ps 0 b) = (F_lean (m + 1) (k - 1) (m + 1) : ℚ) := by
    rw [← F_lean_eq_coeff_G_ps, add_zero, show m + 1 + b = k - 1 by omega]
  have hF_r2 : PowerSeries.coeff m (G_ps 0 (b + 1)) = (F_lean m (k - 1) m : ℚ) := by
    rw [← F_lean_eq_coeff_G_ps, add_zero, show m + (b + 1) = k - 1 by omega]
  rw [hF_l, hF_r1, hF_r2] at hstep
  simp only [Nat.add_sub_cancel]
  linarith

theorem F_thm44 (r k d : ℕ) (hd : 1 ≤ d) (hdr : d < r) (hdk : d < k) :
    F_lean r k d = F_lean r (k - 1) d + F_lean (r - 1) (k - 1) (d - 1) +
      ∑ i ∈ Finset.Icc 2 d, (Sch (i - 2) : ℤ) *
        (F_lean (r + 1 - i) (k + 1 - i) (d + 1 - i) - ((r - i).choose (d + 1 - i) : ℤ)) := by
  suffices hq : (F_lean r k d : ℚ) = (F_lean r (k - 1) d : ℚ) + (F_lean (r - 1) (k - 1) (d - 1) : ℚ) +
      ∑ i ∈ Finset.Icc 2 d, (Sch (i - 2) : ℚ) *
        ((F_lean (r + 1 - i) (k + 1 - i) (d + 1 - i) : ℚ) - ((r - i).choose (d + 1 - i) : ℚ)) by
    exact_mod_cast hq
  set a := r - d
  set b := k - 1 - d
  have ha : 1 ≤ a := by omega
  have hstep := congrArg (PowerSeries.coeff d) (G_ps_step_b a b)
  simp only [sub_mul, one_mul, map_sub] at hstep
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [PowerSeries.coeff_succ_X_mul, mul_assoc X S_ps, PowerSeries.coeff_succ_X_mul,
      mul_assoc X S_ps, PowerSeries.coeff_succ_X_mul, coeff_mul_range, coeff_mul_range] at hstep
  rw [Finset.sum_range_succ (fun j => PowerSeries.coeff j S_ps * PowerSeries.coeff (m - j) (G_ps a (b + 1)))] at hstep
  rw [Finset.sum_range_succ (fun j => PowerSeries.coeff j S_ps * PowerSeries.coeff (m - j) (inv1mX ^ a))] at hstep
  have hG0 : PowerSeries.coeff 0 (G_ps a (b + 1)) = 1 := by
    have := (F_lean_eq_coeff_G_ps a (b + 1) 0).symm; simpa [F_d0] using this
  have hI0 : PowerSeries.coeff 0 (inv1mX ^ a) = 1 := by
    rw [show a = (a - 1) + 1 by omega, coeff_inv1mX_pow]; simp
  simp only [Nat.sub_self, hG0, hI0, mul_one] at hstep
  have hsum :
      (∑ j ∈ Finset.range m, PowerSeries.coeff j S_ps * PowerSeries.coeff (m - j) (G_ps a (b + 1))) -
      (∑ j ∈ Finset.range m, PowerSeries.coeff j S_ps * PowerSeries.coeff (m - j) (inv1mX ^ a)) =
      ∑ i ∈ Finset.Icc 2 (m + 1), (Sch (i - 2) : ℚ) *
        ((F_lean (r + 1 - i) (k + 1 - i) (m + 1 + 1 - i) : ℚ) - ((r - i).choose (m + 1 + 1 - i) : ℚ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_bij (fun j _ => j + 2)
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro j1 _ j2 _ h; omega
    · intro i hi; rw [Finset.mem_Icc] at hi; refine ⟨i - 2, ?_, by omega⟩; rw [Finset.mem_range]; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [coeff_S_ps, show j + 2 - 2 = j by omega, ← F_lean_eq_coeff_G_ps,
          show a = (a - 1) + 1 by omega, coeff_inv1mX_pow]
      rw [show m + 1 + 1 - (j + 2) = m - j by omega,
          show (m - j) + ((a - 1) + 1) = r + 1 - (j + 2) by omega,
          show (m - j) + (b + 1) = k + 1 - (j + 2) by omega,
          show (m - j) + (a - 1) = r - (j + 2) by omega]
      ring
  have hF_l : PowerSeries.coeff (m + 1) (G_ps a (b + 1)) = (F_lean r k (m + 1) : ℚ) := by
    rw [← F_lean_eq_coeff_G_ps, show m + 1 + a = r by omega, show m + 1 + (b + 1) = k by omega]
  have hF_r1 : PowerSeries.coeff (m + 1) (G_ps a b) = (F_lean r (k - 1) (m + 1) : ℚ) := by
    rw [← F_lean_eq_coeff_G_ps, show m + 1 + a = r by omega, show m + 1 + b = k - 1 by omega]
  have hF_r2 : PowerSeries.coeff m (G_ps a (b + 1)) = (F_lean (r - 1) (k - 1) m : ℚ) := by
    rw [← F_lean_eq_coeff_G_ps, show m + a = r - 1 by omega, show m + (b + 1) = k - 1 by omega]
  rw [hF_l, hF_r1, hF_r2] at hstep
  simp only [Nat.add_sub_cancel]
  linarith

theorem F_prop43 (r k : ℕ) (_hk : 1 ≤ k) (hkr : k < r) :
    F_lean r k k = ∑ j ∈ Finset.range (k + 1),
      F_lean j k j * ((r - j - 1).choose (k - j) : ℤ) := by
  suffices hq : (F_lean r k k : ℚ) = ∑ j ∈ Finset.range (k + 1),
      (F_lean j k j : ℚ) * ((r - j - 1).choose (k - j) : ℚ) by
    exact_mod_cast hq
  set a := r - k
  have ha : 1 ≤ a := by omega
  have hK_a : K_ps a = K_ps 0 * P_half ^ a := by
    have hgen : ∀ m, K_ps m = K_ps 0 * P_half ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [K_ps_succ, ih, pow_succ]; ring
    exact hgen a
  have hgeom : ∀ (g u : PowerSeries ℚ) (hinv : (1 - X * g) * u = 1) (f : PowerSeries ℚ) (n : ℕ),
      PowerSeries.coeff n (f * u ^ a) =
      ∑ m ∈ Finset.range (n + 1), ((m + (a - 1)).choose m : ℚ) * PowerSeries.coeff (n - m) (f * g ^ m) := by
    intro g u hinv f n
    obtain ⟨a', ha'⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rw [ha', Nat.add_sub_cancel]
    have hgen : ∀ (a' : ℕ) (f : PowerSeries ℚ) (n : ℕ),
        PowerSeries.coeff n (f * u ^ (a' + 1)) =
        ∑ m ∈ Finset.range (n + 1), ((m + a').choose m : ℚ) * PowerSeries.coeff (n - m) (f * g ^ m) := by
      intro a'
      induction a' with
      | zero =>
        intro f n
        simp only [zero_add, pow_one, add_zero, Nat.choose_self, Nat.cast_one, one_mul]
        induction n generalizing f with
        | zero =>
          have hu0 : PowerSeries.constantCoeff u = 1 := by
            have := congrArg PowerSeries.constantCoeff hinv; simpa using this
          rw [PowerSeries.coeff_zero_eq_constantCoeff, Finset.sum_range_one]
          simp [hu0]
        | succ n ihn =>
          have hstep_u : f * u = f + X * ((f * g) * u) := by
            have h1 : (1 - X * g) * (f * u) = f := by
              calc (1 - X * g) * (f * u) = f * ((1 - X * g) * u) := by ring
                _ = f := by rw [hinv, mul_one]
            linear_combination h1
          rw [hstep_u, map_add, PowerSeries.coeff_succ_X_mul, ihn (f * g)]
          symm
          rw [Finset.sum_range_succ']
          simp only [Nat.sub_zero, pow_zero, mul_one, add_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro m _
          rw [show n + 1 - (m + 1) = n - m by omega, pow_succ', mul_assoc]
      | succ a' iha =>
        intro f n
        induction n generalizing f with
        | zero =>
          have hu0 : PowerSeries.constantCoeff u = 1 := by
            have := congrArg PowerSeries.constantCoeff hinv; simpa using this
          rw [PowerSeries.coeff_zero_eq_constantCoeff, Finset.sum_range_one]
          simp [hu0]
        | succ n ihn =>
          have hstep_u : f * u ^ (a' + 2) = f * u ^ (a' + 1) + X * ((f * g) * u ^ (a' + 2)) := by
            have h1 : (1 - X * g) * (f * u ^ (a' + 2)) = f * u ^ (a' + 1) := by
              rw [pow_succ u (a' + 1)]
              calc (1 - X * g) * (f * (u ^ (a' + 1) * u))
                  = (f * u ^ (a' + 1)) * ((1 - X * g) * u) := by ring
                _ = f * u ^ (a' + 1) := by rw [hinv, mul_one]
            linear_combination h1
          rw [hstep_u, map_add, PowerSeries.coeff_succ_X_mul, iha f (n + 1), ihn (f * g)]
          rw [Finset.sum_range_succ' (fun m => ((m + (a' + 1)).choose m : ℚ) * PowerSeries.coeff (n + 1 - m) (f * g ^ m))]
          rw [Finset.sum_range_succ' (fun m => ((m + a').choose m : ℚ) * PowerSeries.coeff (n + 1 - m) (f * g ^ m))]
          simp only [Nat.sub_zero, zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one]
          rw [add_right_comm, ← Finset.sum_add_distrib]
          congr 1
          apply Finset.sum_congr rfl
          intro m _
          rw [show n + 1 - (m + 1) = n - m by omega, pow_succ' g m, mul_assoc f g (g ^ m)]
          have hpas : (m + 1 + (a' + 1)).choose (m + 1) = (m + (a' + 1)).choose m + (m + 1 + a').choose (m + 1) := by
            rw [show m + 1 + (a' + 1) = (m + 1 + a') + 1 by omega, show m + (a' + 1) = m + 1 + a' by omega,
                Nat.choose_succ_succ]
          have hq : ((m + 1 + (a' + 1)).choose (m + 1) : ℚ) =
              ((m + (a' + 1)).choose m : ℚ) + ((m + 1 + a').choose (m + 1) : ℚ) := by exact_mod_cast hpas
          rw [hq]; ring
    exact hgen a' f n
  have h1 := hgeom S_ps P_half h_inv_1mXS (K_ps 0) k
  have h2 := hgeom 1 inv1mX (by simpa using one_sub_X_mul_inv1mX) ((1 + X * S_ps) * PowerSeries.C (1 / 2 : ℚ)) k
  have hG_a0 : PowerSeries.coeff k (G_ps a 0) =
      ∑ m ∈ Finset.range (k + 1), ((m + (a - 1)).choose m : ℚ) * PowerSeries.coeff (k - m) (G_ps 0 m) := by
    simp only [G_ps, pow_zero, mul_one, map_add, hK_a]
    have hmul_comm : (1 + X * S_ps) * inv1mX ^ a * PowerSeries.C (1 / 2 : ℚ) =
        ((1 + X * S_ps) * PowerSeries.C (1 / 2 : ℚ)) * inv1mX ^ a := by ring
    rw [hmul_comm, h1, h2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    simp only [one_pow, mul_one, ← mul_add, ← map_add]
  have hLHS : (F_lean r k k : ℚ) = PowerSeries.coeff k (G_ps a 0) := by
    rw [← F_lean_eq_coeff_G_ps, add_zero, show k + a = r by omega]
  rw [hLHS, hG_a0]
  apply Finset.sum_bij (fun m _ => k - m)
  · intro m hm; rw [Finset.mem_range] at hm ⊢; omega
  · intro m1 hm1 m2 hm2 heq; rw [Finset.mem_range] at hm1 hm2; omega
  · intro j hj; rw [Finset.mem_range] at hj; refine ⟨k - j, ?_, by omega⟩; rw [Finset.mem_range]; omega
  · intro m hm
    rw [Finset.mem_range] at hm
    rw [← F_lean_eq_coeff_G_ps, add_zero, show k - m + m = k by omega,
        show r - (k - m) - 1 = m + (a - 1) by omega, show k - (k - m) = m by omega]
    ring

end Alg

namespace Comb
open scoped BigOperators
open OMA.S_arxiv_2610_07442

/-! ### Section 1: Canonical Finsets and partial-sum basics -/

open scoped Classical in
noncomputable def nzRows {r k : ℕ} (M : Matrix (Fin r) (Fin k) ℤ) : Finset (Fin r) :=
  Finset.univ.filter (fun i : Fin r => ∃ j : Fin k, M i j ≠ 0)

open scoped Classical in
noncomputable def emptyRows {r k : ℕ} (M : Matrix (Fin r) (Fin k) ℤ) : Finset (Fin r) :=
  Finset.univ.filter (fun i : Fin r => ∀ j : Fin k, M i j = 0)

open scoped Classical in
noncomputable def oneCols {r k : ℕ} (M : Matrix (Fin r) (Fin k) ℤ) : Finset (Fin k) :=
  Finset.univ.filter (fun j : Fin k => ∑ i : Fin r, M i j = 1)

open scoped Classical in
noncomputable def zeroCols {r k : ℕ} (M : Matrix (Fin r) (Fin k) ℤ) : Finset (Fin k) :=
  Finset.univ.filter (fun j : Fin k => ∑ i : Fin r, M i j = 0)

lemma mem_nzRows {r k : ℕ} {M : Matrix (Fin r) (Fin k) ℤ} {i : Fin r} :
    i ∈ nzRows M ↔ ∃ j : Fin k, M i j ≠ 0 := by
  simp [nzRows]

lemma mem_emptyRows {r k : ℕ} {M : Matrix (Fin r) (Fin k) ℤ} {i : Fin r} :
    i ∈ emptyRows M ↔ ∀ j : Fin k, M i j = 0 := by
  simp [emptyRows]

lemma mem_oneCols {r k : ℕ} {M : Matrix (Fin r) (Fin k) ℤ} {j : Fin k} :
    j ∈ oneCols M ↔ ∑ i : Fin r, M i j = 1 := by
  simp [oneCols]

lemma mem_zeroCols {r k : ℕ} {M : Matrix (Fin r) (Fin k) ℤ} {j : Fin k} :
    j ∈ zeroCols M ↔ ∑ i : Fin r, M i j = 0 := by
  simp [zeroCols]

def psum {n : ℕ} (line : Fin n → ℤ) (j : ℕ) : ℤ :=
  ∑ i : Fin n, if i.val < j then line i else 0

lemma psum_zero {n : ℕ} (line : Fin n → ℤ) : psum line 0 = 0 := by
  simp [psum]

lemma psum_full {n : ℕ} (line : Fin n → ℤ) : psum line n = ∑ i : Fin n, line i := by
  unfold psum
  apply Finset.sum_congr rfl
  intro i _
  simp [i.isLt]

lemma psum_succ {n : ℕ} (line : Fin n → ℤ) (i : Fin n) :
    psum line (i.val + 1) = psum line i.val + line i := by
  unfold psum
  have h : (∑ x : Fin n, if x.val < i.val + 1 then line x else 0) =
      (∑ x : Fin n, ((if x.val < i.val then line x else 0) + (if x = i then line x else 0))) := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x = i
    · subst hx; simp
    · have hne : x.val ≠ i.val := fun h => hx (Fin.ext h)
      by_cases hlt : x.val < i.val
      · have hlt1 : x.val < i.val + 1 := by omega
        simp [hx, hlt, hlt1]
      · have hnot : ¬ x.val < i.val + 1 := by omega
        simp [hx, hlt, hnot]
  rw [h, Finset.sum_add_distrib]
  simp

lemma alt_psum_mem {n : ℕ} {line : Fin n → ℤ} (h : AlternatesFromOne line) {j : ℕ} (hj : j ≤ n) :
    psum line j = 0 ∨ psum line j = 1 := by
  have := h j hj
  simpa [psum] using this

lemma alt_entry_mem {n : ℕ} {line : Fin n → ℤ} (h : AlternatesFromOne line) (i : Fin n) :
    line i = -1 ∨ line i = 0 ∨ line i = 1 := by
  have h1 := alt_psum_mem h (by omega : i.val ≤ n)
  have h2 := alt_psum_mem h (by omega : i.val + 1 ≤ n)
  have hs := psum_succ line i
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega

lemma alt_first_nonzero_pos {n : ℕ} {line : Fin n → ℤ} (h : AlternatesFromOne line)
    {j : ℕ} (hps : psum line j = 0) {i : Fin n} (hi : j ≤ i.val)
    (hne : line i ≠ 0) (hmin : ∀ x : Fin n, j ≤ x.val → x < i → line x = 0) :
    line i = 1 := by
  have hpi : psum line i.val = 0 := by
    have hdiff : psum line i.val = psum line j := by
      unfold psum
      apply Finset.sum_congr rfl
      intro x _
      by_cases hxj : x.val < j
      · have hxi : x.val < i.val := by omega
        simp [hxj, hxi]
      · by_cases hxi : x.val < i.val
        · have hx0 : line x = 0 := hmin x (by omega) hxi
          simp [hxj, hxi, hx0]
        · simp [hxj, hxi]
    rw [hdiff, hps]
  have h2 := alt_psum_mem h (by omega : i.val + 1 ≤ n)
  have hs := psum_succ line i
  rcases h2 with h2 | h2 <;> omega

lemma alt_exists_one_in_interval {n : ℕ} {line : Fin n → ℤ} (h : AlternatesFromOne line)
    {j k : ℕ} (hjk : j ≤ k) (_hk : k ≤ n) (hj0 : psum line j = 0) (hk1 : psum line k = 1) :
    ∃ c : Fin n, j ≤ c.val ∧ c.val < k ∧ line c = 1 := by
  have hex : ∃ c : Fin n, j ≤ c.val ∧ c.val < k ∧ line c ≠ 0 := by
    by_contra hall
    push Not at hall
    have heq : psum line k = psum line j := by
      unfold psum
      apply Finset.sum_congr rfl
      intro x _
      by_cases hxj : x.val < j
      · have hxk : x.val < k := by omega
        simp [hxj, hxk]
      · by_cases hxk : x.val < k
        · have hx0 : line x = 0 := hall x (by omega) hxk
          simp [hxj, hxk, hx0]
        · simp [hxj, hxk]
    omega
  let S : Finset (Fin n) := Finset.univ.filter (fun c => j ≤ c.val ∧ c.val < k ∧ line c ≠ 0)
  have hSne : S.Nonempty := by
    rcases hex with ⟨c, h1, h2, h3⟩
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, h1, h2, h3⟩⟩
  let c := S.min' hSne
  have hcS : c ∈ S := Finset.min'_mem S hSne
  have hc := (Finset.mem_filter.mp hcS).2
  refine ⟨c, hc.1, hc.2.1, ?_⟩
  apply alt_first_nonzero_pos h hj0 hc.1 hc.2.2
  intro x hxj hxc
  by_contra hne
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxj, by omega, hne⟩
  have hle : c ≤ x := Finset.min'_le S x hxS
  exact absurd hle (not_le.mpr hxc)

lemma alt_exists_one_before_neg {n : ℕ} {line : Fin n → ℤ} (h : AlternatesFromOne line)
    {i : Fin n} (hi : line i = -1) :
    ∃ a : Fin n, a < i ∧ line a = 1 := by
  have h1 := alt_psum_mem h (by omega : i.val ≤ n)
  have h2 := alt_psum_mem h (by omega : i.val + 1 ≤ n)
  have hs := psum_succ line i
  have hpi : psum line i.val = 1 := by rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
  rcases alt_exists_one_in_interval h (Nat.zero_le _) (Nat.le_of_lt i.isLt) (psum_zero line) hpi with
    ⟨a, _, hal, ha1⟩
  exact ⟨a, hal, ha1⟩

lemma alt_exists_one_after_neg {n : ℕ} {line : Fin n → ℤ} (h : AlternatesFromOne line)
    (hsum : ∑ x, line x = 1) {i : Fin n} (hi : line i = -1) :
    ∃ c : Fin n, i < c ∧ line c = 1 := by
  have h1 := alt_psum_mem h (by omega : i.val ≤ n)
  have h2 := alt_psum_mem h (by omega : i.val + 1 ≤ n)
  have hs := psum_succ line i
  have hpi1 : psum line (i.val + 1) = 0 := by rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
  have hfull : psum line n = 1 := by rw [psum_full]; exact hsum
  rcases alt_exists_one_in_interval h (by omega : i.val + 1 ≤ n) (le_refl n) hpi1 hfull with ⟨c, hcl, _, hc1⟩
  exact ⟨c, hcl, hc1⟩

lemma alt_no_neg_at_zero {n : ℕ} {line : Fin n → ℤ} (h : AlternatesFromOne line)
    (i : Fin n) (hi0 : i.val = 0) : line i = 0 ∨ line i = 1 := by
  have h1 := psum_succ line i
  rw [hi0, psum_zero, zero_add] at h1
  have h2 := alt_psum_mem h (by omega : 1 ≤ n)
  rcases h2 with h2 | h2 <;> omega

lemma alt_sum_zero_of_all_zero {n : ℕ} {line : Fin n → ℤ} (h : ∀ i, line i = 0) :
    ∑ i, line i = 0 := by
  simp [h]

lemma rect_row_sum_eq_one {r k : ℕ} {M : Matrix (Fin r) (Fin k) ℤ} (hM : IsRectangle M)
    {i : Fin r} (hne : ∃ j, M i j ≠ 0) : ∑ j, M i j = 1 := by
  rcases (hM.1 i).2 with hall | h1
  · rcases hne with ⟨j, hj⟩; exact absurd (hall j) hj
  · exact h1

lemma rect_col_sum_mem {r k : ℕ} {M : Matrix (Fin r) (Fin k) ℤ} (hM : IsRectangle M) (j : Fin k) :
    (∑ i, M i j) = 0 ∨ (∑ i, M i j) = 1 := by
  have := alt_psum_mem (hM.2 j) (le_refl r)
  rwa [psum_full] at this

lemma rect_entry_mem {r k : ℕ} {M : Matrix (Fin r) (Fin k) ℤ} (hM : IsRectangle M)
    (i : Fin r) (j : Fin k) : M i j = -1 ∨ M i j = 0 ∨ M i j = 1 :=
  alt_entry_mem (hM.1 i).1 j

lemma rect_sum_rows_eq_card {r k : ℕ} {M : Matrix (Fin r) (Fin k) ℤ} (hM : IsRectangle M) :
    (∑ i : Fin r, ∑ j : Fin k, M i j) = ((nzRows M).card : ℤ) := by
  classical
  calc (∑ i : Fin r, ∑ j : Fin k, M i j)
      = ∑ i : Fin r, if i ∈ nzRows M then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ nzRows M
        · rw [if_pos hi]; exact rect_row_sum_eq_one hM (mem_nzRows.mp hi)
        · rw [if_neg hi]
          have hall : ∀ j, M i j = 0 := by
            intro j; by_contra hne; exact hi (mem_nzRows.mpr ⟨j, hne⟩)
          exact alt_sum_zero_of_all_zero hall
    _ = ((nzRows M).card : ℤ) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        simp

lemma rect_sum_cols_eq_card {r k : ℕ} {M : Matrix (Fin r) (Fin k) ℤ} (hM : IsRectangle M) :
    (∑ j : Fin k, ∑ i : Fin r, M i j) = ((oneCols M).card : ℤ) := by
  classical
  calc (∑ j : Fin k, ∑ i : Fin r, M i j)
      = ∑ j : Fin k, if j ∈ oneCols M then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        rcases rect_col_sum_mem hM j with h0 | h1
        · rw [if_neg (by rw [mem_oneCols]; omega), h0]
        · rw [if_pos (mem_oneCols.mpr h1), h1]
    _ = ((oneCols M).card : ℤ) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        simp

lemma rect_nonzero_rows_eq_sum_one_cols {r k : ℕ} {M : Matrix (Fin r) (Fin k) ℤ}
    (hM : IsRectangle M) :
    (nzRows M).card = (oneCols M).card := by
  have h : ((nzRows M).card : ℤ) = ((oneCols M).card : ℤ) := by
    rw [← rect_sum_rows_eq_card hM, ← rect_sum_cols_eq_card hM, Finset.sum_comm]
  exact_mod_cast h

lemma rect_nonzero_rows_le_cols {r k : ℕ} {M : Matrix (Fin r) (Fin k) ℤ}
    (hM : IsRectangle M) :
    (nzRows M).card ≤ k := by
  rw [rect_nonzero_rows_eq_sum_one_cols hM]
  calc (oneCols M).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
    _ = k := Fintype.card_fin k

lemma rect_zero_cols_card {r k : ℕ} {M : Matrix (Fin r) (Fin k) ℤ} (hM : IsRectangle M) :
    (zeroCols M).card + (nzRows M).card = k := by
  rw [rect_nonzero_rows_eq_sum_one_cols hM]
  rw [← Finset.card_union_of_disjoint]
  · have hunion : zeroCols M ∪ oneCols M = Finset.univ := by
      ext j; simp only [Finset.mem_union, mem_zeroCols, mem_oneCols, Finset.mem_univ, iff_true]
      exact rect_col_sum_mem hM j
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.disjoint_left]; intro j hj0 hj1
    rw [mem_zeroCols] at hj0; rw [mem_oneCols] at hj1; omega

lemma rect_empty_rows_card {r k : ℕ} {M : Matrix (Fin r) (Fin k) ℤ} :
    (emptyRows M).card + (nzRows M).card = r := by
  rw [← Finset.card_union_of_disjoint]
  · have hunion : emptyRows M ∪ nzRows M = Finset.univ := by
      ext i; simp only [Finset.mem_union, mem_emptyRows, mem_nzRows, Finset.mem_univ, iff_true]
      by_cases h : ∃ j, M i j ≠ 0
      · exact Or.inr h
      · left; push Not at h; exact h
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.disjoint_left]; intro i hi0 hi1
    rw [mem_emptyRows] at hi0; rcases mem_nzRows.mp hi1 with ⟨j, hj⟩; exact hj (hi0 j)

/-! ### Section 2: Intrinsic 4-condition characterization `Intrinsic312 M ↔ ExtendsToAvoidingMatrix M` -/

structure Intrinsic312 {r k : ℕ} (M : Matrix (Fin r) (Fin k) ℤ) : Prop where
  real312 : ∀ a b c : Fin r, ∀ x y z : Fin k, a < b → b < c → x < y → y < z →
    ¬ (M a z = 1 ∧ M b x = 1 ∧ M c y = 1)
  emptyRow312 : ∀ a b c : Fin r, ∀ x y : Fin k, (∀ j, M a j = 0) →
    a < b → b < c → x < y → ¬ (M b x = 1 ∧ M c y = 1)
  zeroCol312 : ∀ a b : Fin r, ∀ x y z : Fin k, (∑ i, M i y = 0) →
    a < b → x < y → y < z → ¬ (M a z = 1 ∧ M b x = 1)
  emptyZero312 : ∀ a b : Fin r, ∀ x y : Fin k, (∀ j, M a j = 0) → (∑ i, M i y = 0) →
    a < b → x < y → ¬ (M b x = 1)

lemma extends_to_intrinsic {r k : ℕ} {M : Matrix (Fin r) (Fin k) ℤ}
    (hExt : ExtendsToAvoidingMatrix M) : Intrinsic312 M := by
  rcases hExt with ⟨n, hr, hk, A, hArect, hArow, hAcol, hA312, hAsub⟩
  have hEmptyExt : ∀ a : Fin r, (∀ j, M a j = 0) →
      ∃ z : Fin n, k ≤ z.val ∧ A (Fin.castLE hr a) z = 1 := by
    intro a ha
    have hps : psum (A (Fin.castLE hr a)) k = 0 := by
      unfold psum
      apply Finset.sum_eq_zero
      intro j _
      split_ifs with hj
      · have h1 := hAsub a ⟨j.val, hj⟩
        simpa [ha ⟨j.val, hj⟩] using h1
      · rfl
    have hfull : psum (A (Fin.castLE hr a)) n = 1 := by rw [psum_full]; exact hArow _
    rcases alt_exists_one_in_interval (hArect.1 _).1 hk (le_refl n) hps hfull with ⟨z, hkz, _, hz1⟩
    exact ⟨z, hkz, hz1⟩
  have hZeroColExt : ∀ y : Fin k, (∑ i, M i y = 0) →
      ∃ c : Fin n, r ≤ c.val ∧ A c (Fin.castLE hk y) = 1 := by
    intro y hy
    have hps : psum (fun i => A i (Fin.castLE hk y)) r = 0 := by
      unfold psum
      have h1 : (∑ i : Fin n, if i.val < r then A i (Fin.castLE hk y) else 0) =
          ∑ i : Fin r, M i y := by
        rw [← Finset.sum_filter]
        symm
        apply Finset.sum_bij (fun i _ => Fin.castLE hr i)
        · intro i _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, i.isLt⟩
        · intro i1 _ i2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro i hi; rw [Finset.mem_filter] at hi; exact ⟨⟨i.val, hi.2⟩, Finset.mem_univ _, rfl⟩
        · intro i _; exact (hAsub i y).symm
      rw [h1, hy]
    have hfull : psum (fun i => A i (Fin.castLE hk y)) n = 1 := by rw [psum_full]; exact hAcol _
    rcases alt_exists_one_in_interval (hArect.2 _) hr (le_refl n) hps hfull with ⟨c, hrc, _, hc1⟩
    exact ⟨c, hrc, hc1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c x y z hab hbc hxy hyz ⟨h1, h2, h3⟩
    exact hA312 (Fin.castLE hr a) (Fin.castLE hr b) (Fin.castLE hr c)
      (Fin.castLE hk x) (Fin.castLE hk y) (Fin.castLE hk z) hab hbc hxy hyz
      ⟨by rwa [hAsub], by rwa [hAsub], by rwa [hAsub]⟩
  · intro a b c x y ha hab hbc hxy ⟨h1, h2⟩
    rcases hEmptyExt a ha with ⟨z, hkz, hz1⟩
    have hyz : Fin.castLE hk y < z := Nat.lt_of_lt_of_le y.isLt hkz
    exact hA312 (Fin.castLE hr a) (Fin.castLE hr b) (Fin.castLE hr c)
      (Fin.castLE hk x) (Fin.castLE hk y) z hab hbc hxy hyz
      ⟨hz1, by rwa [hAsub], by rwa [hAsub]⟩
  · intro a b x y z hy hab hxy hyz ⟨h1, h2⟩
    rcases hZeroColExt y hy with ⟨c, hrc, hc1⟩
    have hbc : Fin.castLE hr b < c := Nat.lt_of_lt_of_le b.isLt hrc
    exact hA312 (Fin.castLE hr a) (Fin.castLE hr b) c
      (Fin.castLE hk x) (Fin.castLE hk y) (Fin.castLE hk z) hab hbc hxy hyz
      ⟨by rwa [hAsub], by rwa [hAsub], hc1⟩
  · intro a b x y ha hy hab hxy h1
    rcases hEmptyExt a ha with ⟨z, hkz, hz1⟩
    rcases hZeroColExt y hy with ⟨c, hrc, hc1⟩
    have hbc : Fin.castLE hr b < c := Nat.lt_of_lt_of_le b.isLt hrc
    have hyz : Fin.castLE hk y < z := Nat.lt_of_lt_of_le y.isLt hkz
    exact hA312 (Fin.castLE hr a) (Fin.castLE hr b) c
      (Fin.castLE hk x) (Fin.castLE hk y) z hab hbc hxy hyz
      ⟨hz1, by rwa [hAsub], hc1⟩

lemma alt_single_one {n : ℕ} (p : Fin n) :
    AlternatesFromOne (fun i : Fin n => if i = p then (1 : ℤ) else 0) ∧
      (∑ i : Fin n, if i = p then (1 : ℤ) else 0) = 1 := by
  constructor
  · intro j hj
    have hsum : (∑ i : Fin n, if i.val < j then (if i = p then (1 : ℤ) else 0) else 0) =
        if p.val < j then 1 else 0 := by
      have h1 : ∀ i : Fin n, (if i.val < j then (if i = p then (1 : ℤ) else 0) else 0) =
          if i = p then (if p.val < j then (1 : ℤ) else 0) else 0 := by
        intro i; by_cases hip : i = p <;> simp [hip]
      simp_rw [h1]; simp
    rw [hsum]; split_ifs <;> simp
  · simp

lemma intrinsic_to_extends {r k : ℕ} {M : Matrix (Fin r) (Fin k) ℤ}
    (hM : IsRectangle M) (hInt : Intrinsic312 M) : ExtendsToAvoidingMatrix M := by
  set E : Finset (Fin r) := emptyRows M
  set U : Finset (Fin k) := zeroCols M
  set d := (nzRows M).card
  have hd_r : d ≤ r := by
    calc d ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
      _ = r := Fintype.card_fin r
  have hd_k : d ≤ k := rect_nonzero_rows_le_cols hM
  have hEcard : E.card = r - d := by
    have h := rect_empty_rows_card (M := M); change E.card + d = r at h; omega
  have hUcard : U.card = k - d := by
    have h := rect_zero_cols_card hM; change U.card + d = k at h; omega
  let eEmb : Fin (r - d) ↪o Fin r := E.orderEmbOfFin hEcard
  let uEmb : Fin (k - d) ↪o Fin k := U.orderEmbOfFin hUcard
  set n : ℕ := r + (k - d) with hn_def
  have hr : r ≤ n := Nat.le_add_right r (k - d)
  have hk : k ≤ n := by omega
  let A : Matrix (Fin n) (Fin n) ℤ := fun i j =>
    if hi : i.val < r then
      if hj : j.val < k then M ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else if eEmb ⟨j.val - k, by omega⟩ = ⟨i.val, hi⟩ then 1 else 0
    else
      if hj : j.val < k then
        if uEmb (Fin.rev ⟨i.val - r, by omega⟩) = ⟨j.val, hj⟩ then 1 else 0
      else 0
  have hsub : ∀ i j, A (Fin.castLE hr i) (Fin.castLE hk j) = M i j := by
    intro i j; simp [A, i.isLt, j.isLt]
  have hArow : ∀ i : Fin n, AlternatesFromOne (A i) ∧ (∑ j, A i j) = 1 := by
    intro i
    by_cases hi : i.val < r
    · set i0 : Fin r := ⟨i.val, hi⟩
      by_cases hiE : i0 ∈ E
      · have hmem_range : i0 ∈ Set.range eEmb := by rw [Finset.range_orderEmbOfFin]; exact hiE
        rcases hmem_range with ⟨t, ht⟩
        have hEmpty : ∀ j, M i0 j = 0 := mem_emptyRows.mp hiE
        let p : Fin n := ⟨k + t.val, by omega⟩
        have hrow_eq : A i = fun j => if j = p then 1 else 0 := by
          funext j
          simp only [A, hi, ↓reduceDIte]
          by_cases hj : j.val < k
          · have hne : j ≠ p := fun h => by have := congrArg Fin.val h; dsimp [p] at this; omega
            simp only [hj, ↓reduceDIte, hne, ↓reduceIte]
            exact hEmpty ⟨j.val, hj⟩
          · simp only [hj, ↓reduceDIte]
            have hiff : eEmb ⟨j.val - k, by omega⟩ = i0 ↔ j = p := by
              constructor
              · intro heq
                have hteq : (⟨j.val - k, by omega⟩ : Fin (r - d)) = t := eEmb.injective (heq.trans ht.symm)
                exact Fin.ext (by have := congrArg Fin.val hteq; dsimp [p] at this ⊢; omega)
              · intro hjp; subst hjp
                have hidx : (⟨(p : Fin n).val - k, by omega⟩ : Fin (r - d)) = t :=
                  Fin.ext (by dsimp [p]; omega)
                rw [hidx]; exact ht
            by_cases hjp : j = p
            · rw [if_pos (hiff.mpr hjp), if_pos hjp]
            · rw [if_neg (mt hiff.mp hjp), if_neg hjp]
        rw [hrow_eq]; exact alt_single_one p
      · have hne : ∃ j, M i0 j ≠ 0 := by
          by_contra hall; push Not at hall
          exact hiE (mem_emptyRows.mpr hall)
        have hzero_right : ∀ j : Fin n, ¬ j.val < k → A i j = 0 := by
          intro j hj
          simp only [A, hi, hj, ↓reduceDIte]
          split_ifs with heq
          · exfalso; apply hiE; rw [show i0 = eEmb ⟨j.val - k, by omega⟩ from heq.symm]
            exact Finset.orderEmbOfFin_mem E hEcard _
          · rfl
        constructor
        · intro m hm
          have hps : (∑ j : Fin n, if j.val < m then A i j else 0) =
              psum (M i0) (min m k) := by
            unfold psum
            have hleft : (∑ j : Fin n, if j.val < m then A i j else 0) =
                ∑ j : Fin n, if j.val < min m k then A i j else 0 := by
              apply Finset.sum_congr rfl
              intro j _
              by_cases hj : j.val < k
              · by_cases hjm : j.val < m <;> simp [hjm, hj]
              · have hnot : ¬ j.val < min m k := by omega
                simp [hnot, hzero_right j hj]
            rw [hleft, ← Finset.sum_filter, ← Finset.sum_filter]
            symm
            apply Finset.sum_bij (fun j _ => Fin.castLE hk j)
            · intro j hj; rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, hj.2⟩
            · intro j1 _ j2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro j hj
              rw [Finset.mem_filter] at hj
              exact ⟨⟨j.val, lt_of_lt_of_le hj.2 (min_le_right m k)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, rfl⟩
            · intro j _; simp [A, hi, j.isLt, i0]
          rw [hps]
          exact (hM.1 i0).1 (min m k) (min_le_right m k)
        · have htot : (∑ j : Fin n, A i j) = ∑ j : Fin k, M i0 j := by
            have hleft : (∑ j : Fin n, A i j) = ∑ j : Fin n, if j.val < k then A i j else 0 := by
              apply Finset.sum_congr rfl; intro j _
              split_ifs with hj
              · rfl
              · exact hzero_right j hj
            rw [hleft, ← Finset.sum_filter]
            symm
            apply Finset.sum_bij (fun j _ => Fin.castLE hk j)
            · intro j _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, j.isLt⟩
            · intro j1 _ j2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro j hj; rw [Finset.mem_filter] at hj; exact ⟨⟨j.val, hj.2⟩, Finset.mem_univ _, rfl⟩
            · intro j _; simp [A, hi, j.isLt, i0]
          rw [htot]
          exact rect_row_sum_eq_one hM hne
    · set t : Fin (k - d) := ⟨i.val - r, by omega⟩
      let p : Fin n := Fin.castLE hk (uEmb (Fin.rev t))
      have hrow_eq : A i = fun j => if j = p then 1 else 0 := by
        funext j
        simp only [A, hi, ↓reduceDIte]
        by_cases hj : j.val < k
        · simp only [hj, ↓reduceDIte]
          have hiff : uEmb (Fin.rev t) = ⟨j.val, hj⟩ ↔ j = p := by
            constructor
            · intro heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp [p] at this ⊢; exact this.symm)
            · intro hjp; subst hjp; rfl
          by_cases hjp : j = p
          · rw [if_pos (hiff.mpr hjp), if_pos hjp]
          · rw [if_neg (mt hiff.mp hjp), if_neg hjp]
        · have hne : j ≠ p := fun h => by
            have h1 := congrArg Fin.val h
            have h2 : p.val < k := (uEmb (Fin.rev t)).isLt
            omega
          simp [hj, hne]
      rw [hrow_eq]; exact alt_single_one p
  have hAcol : ∀ j : Fin n, AlternatesFromOne (fun i => A i j) ∧ (∑ i, A i j) = 1 := by
    intro j
    by_cases hj : j.val < k
    · set j0 : Fin k := ⟨j.val, hj⟩
      by_cases hjU : j0 ∈ U
      · have hmem_range : j0 ∈ Set.range uEmb := by rw [Finset.range_orderEmbOfFin]; exact hjU
        rcases hmem_range with ⟨s, hs⟩
        have hZeroSum : ∑ i : Fin r, M i j0 = 0 := mem_zeroCols.mp hjU
        let p : Fin n := ⟨r + (Fin.rev s).val, by omega⟩
        have hbot : ∀ i : Fin n, ¬ i.val < r → A i j = if i = p then 1 else 0 := by
          intro i hi
          simp only [A, hi, hj, ↓reduceDIte]
          have hiff : uEmb (Fin.rev ⟨i.val - r, by omega⟩) = j0 ↔ i = p := by
            constructor
            · intro heq
              have hrev : Fin.rev (⟨i.val - r, by omega⟩ : Fin (k - d)) = s :=
                uEmb.injective (heq.trans hs.symm)
              have ht : (⟨i.val - r, by omega⟩ : Fin (k - d)) = Fin.rev s := by
                rw [← hrev, Fin.rev_rev]
              exact Fin.ext (by have := congrArg Fin.val ht; dsimp [p] at this ⊢; omega)
            · intro hip; subst hip
              have hidx : (⟨(p : Fin n).val - r, by omega⟩ : Fin (k - d)) = Fin.rev s :=
                Fin.ext (by dsimp [p]; omega)
              rw [hidx, Fin.rev_rev]; exact hs
          by_cases hip : i = p
          · rw [if_pos (hiff.mpr hip), if_pos hip]
          · rw [if_neg (mt hiff.mp hip), if_neg hip]
        have hps_le_r : ∀ m, m ≤ r → (∑ i : Fin n, if i.val < m then A i j else 0) = psum (fun i => M i j0) m := by
          intro m hm
          unfold psum
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          symm
          apply Finset.sum_bij (fun i _ => Fin.castLE hr i)
          · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
          · intro i1 _ i2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro i hi
            rw [Finset.mem_filter] at hi
            exact ⟨⟨i.val, lt_of_lt_of_le hi.2 hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩
          · intro i _; simp [A, i.isLt, hj, j0]
        have hps_gt_r : ∀ m, r ≤ m → m ≤ n →
            (∑ i : Fin n, if i.val < m then A i j else 0) = if p.val < m then 1 else 0 := by
          intro m hrm hmn
          have hsplit : (∑ i : Fin n, if i.val < m then A i j else 0) =
              (∑ i : Fin n, if i.val < r then A i j else 0) +
              (∑ i : Fin n, if r ≤ i.val ∧ i.val < m then A i j else 0) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro i _
            by_cases hir : i.val < r
            · have him : i.val < m := lt_of_lt_of_le hir hrm
              have hnr : ¬ r ≤ i.val := by omega
              simp [hir, him, hnr]
            · by_cases him : i.val < m
              · have hge : r ≤ i.val := by omega
                simp [hir, him, hge]
              · simp [hir, him]
          rw [hsplit, hps_le_r r (le_refl r), psum_full, hZeroSum, zero_add]
          have hbot_sum : (∑ i : Fin n, if r ≤ i.val ∧ i.val < m then A i j else 0) =
              ∑ i : Fin n, if i = p then (if p.val < m then (1 : ℤ) else 0) else 0 := by
            apply Finset.sum_congr rfl; intro i _
            by_cases hir : r ≤ i.val
            · rw [hbot i (by omega)]
              by_cases hip : i = p
              · subst hip; simp [hir]
              · simp [hip]
            · have hne : i ≠ p := fun h => by subst h; dsimp [p] at hir; omega
              simp [hir, hne]
          rw [hbot_sum]; simp
        constructor
        · intro m hm
          by_cases hmr : m ≤ r
          · rw [hps_le_r m hmr]; exact hM.2 j0 m hmr
          · rw [hps_gt_r m (by omega) hm]; split_ifs <;> simp
        · have hfull := hps_gt_r n hr (le_refl n)
          have hlt : p.val < n := p.isLt
          have heq : (∑ i : Fin n, A i j) = ∑ i : Fin n, if i.val < n then A i j else 0 := by
            apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
          rw [heq, hfull, if_pos hlt]
      · have hsum1 : ∑ i : Fin r, M i j0 = 1 := by
          rcases rect_col_sum_mem hM j0 with h0 | h1
          · exfalso; exact hjU (mem_zeroCols.mpr h0)
          · exact h1
        have hzero_bot : ∀ i : Fin n, ¬ i.val < r → A i j = 0 := by
          intro i hi
          simp only [A, hi, hj, ↓reduceDIte]
          split_ifs with heq
          · exfalso; apply hjU; rw [show j0 = uEmb (Fin.rev ⟨i.val - r, by omega⟩) from heq.symm]
            exact Finset.orderEmbOfFin_mem U hUcard _
          · rfl
        constructor
        · intro m hm
          have hps : (∑ i : Fin n, if i.val < m then A i j else 0) =
              psum (fun i => M i j0) (min m r) := by
            unfold psum
            have hleft : (∑ i : Fin n, if i.val < m then A i j else 0) =
                ∑ i : Fin n, if i.val < min m r then A i j else 0 := by
              apply Finset.sum_congr rfl; intro i _
              by_cases hir : i.val < r
              · by_cases him : i.val < m <;> simp [him, hir]
              · have hnot : ¬ i.val < min m r := by omega
                simp [hnot, hzero_bot i hir]
            rw [hleft, ← Finset.sum_filter, ← Finset.sum_filter]
            symm
            apply Finset.sum_bij (fun i _ => Fin.castLE hr i)
            · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
            · intro i1 _ i2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro i hi
              rw [Finset.mem_filter] at hi
              exact ⟨⟨i.val, lt_of_lt_of_le hi.2 (min_le_right m r)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩
            · intro i _; simp [A, i.isLt, hj, j0]
          rw [hps]; exact hM.2 j0 (min m r) (min_le_right m r)
        · have htot : (∑ i : Fin n, A i j) = ∑ i : Fin r, M i j0 := by
            have hleft : (∑ i : Fin n, A i j) = ∑ i : Fin n, if i.val < r then A i j else 0 := by
              apply Finset.sum_congr rfl; intro i _
              split_ifs with hi
              · rfl
              · exact hzero_bot i hi
            rw [hleft, ← Finset.sum_filter]
            symm
            apply Finset.sum_bij (fun i _ => Fin.castLE hr i)
            · intro i _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, i.isLt⟩
            · intro i1 _ i2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro i hi; rw [Finset.mem_filter] at hi; exact ⟨⟨i.val, hi.2⟩, Finset.mem_univ _, rfl⟩
            · intro i _; simp [A, i.isLt, hj, j0]
          rw [htot, hsum1]
    · set t : Fin (r - d) := ⟨j.val - k, by omega⟩
      let p : Fin n := Fin.castLE hr (eEmb t)
      have hcol_eq : (fun i => A i j) = fun i => if i = p then 1 else 0 := by
        funext i
        simp only [A, hj, ↓reduceDIte]
        by_cases hi : i.val < r
        · simp only [hi, ↓reduceDIte]
          have hiff : eEmb t = ⟨i.val, hi⟩ ↔ i = p := by
            constructor
            · intro heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp [p] at this ⊢; exact this.symm)
            · intro hip; subst hip; rfl
          by_cases hip : i = p
          · rw [if_pos (hiff.mpr hip), if_pos hip]
          · rw [if_neg (mt hiff.mp hip), if_neg hip]
        · have hne : i ≠ p := fun h => by
            have h1 := congrArg Fin.val h
            have h2 : p.val < r := (eEmb t).isLt
            omega
          simp [hi, hne]
      rw [hcol_eq]; exact alt_single_one p
  have hA312 : Avoids312 A := by
    intro a b c x y z hab hbc hxy hyz ⟨haz, hbx, hcy⟩
    have hRight : ∀ (p q : Fin n) (hqk : ¬ q.val < k), A p q = 1 →
        ∃ (hp : p.val < r), (∀ j, M ⟨p.val, hp⟩ j = 0) ∧ eEmb ⟨q.val - k, by omega⟩ = ⟨p.val, hp⟩ := by
      intro p q hqk hpq
      simp only [A, hqk, ↓reduceDIte] at hpq
      by_cases hp : p.val < r
      · simp only [hp, ↓reduceDIte] at hpq
        split_ifs at hpq with heq
        · refine ⟨hp, ?_, heq⟩
          have hmem : (⟨p.val, hp⟩ : Fin r) ∈ E := by rw [← heq]; exact Finset.orderEmbOfFin_mem E hEcard _
          exact mem_emptyRows.mp hmem
        · omega
      · simp only [hp, ↓reduceDIte] at hpq; omega
    have hBot : ∀ (p q : Fin n) (hpr : ¬ p.val < r), A p q = 1 →
        ∃ (hq : q.val < k), (∑ i, M i ⟨q.val, hq⟩ = 0) ∧ uEmb (Fin.rev ⟨p.val - r, by omega⟩) = ⟨q.val, hq⟩ := by
      intro p q hpr hpq
      simp only [A, hpr, ↓reduceDIte] at hpq
      by_cases hq : q.val < k
      · simp only [hq, ↓reduceDIte] at hpq
        split_ifs at hpq with heq
        · refine ⟨hq, ?_, heq⟩
          have hmem : (⟨q.val, hq⟩ : Fin k) ∈ U := by rw [← heq]; exact Finset.orderEmbOfFin_mem U hUcard _
          exact mem_zeroCols.mp hmem
        · omega
      · simp only [hq, ↓reduceDIte] at hpq; omega
    by_cases hbr : b.val < r
    · have har : a.val < r := lt_trans hab hbr
      by_cases hxk : x.val < k
      · have hbxM : M ⟨b.val, hbr⟩ ⟨x.val, hxk⟩ = 1 := by simpa [A, hbr, hxk] using hbx
        by_cases hzk : z.val < k
        · have hyk : y.val < k := lt_trans hyz hzk
          have hazM : M ⟨a.val, har⟩ ⟨z.val, hzk⟩ = 1 := by simpa [A, har, hzk] using haz
          by_cases hcr : c.val < r
          · have hcyM : M ⟨c.val, hcr⟩ ⟨y.val, hyk⟩ = 1 := by simpa [A, hcr, hyk] using hcy
            exact hInt.real312 ⟨a.val, har⟩ ⟨b.val, hbr⟩ ⟨c.val, hcr⟩
              ⟨x.val, hxk⟩ ⟨y.val, hyk⟩ ⟨z.val, hzk⟩ hab hbc hxy hyz ⟨hazM, hbxM, hcyM⟩
          · rcases hBot c y hcr hcy with ⟨_, hy0, _⟩
            exact hInt.zeroCol312 ⟨a.val, har⟩ ⟨b.val, hbr⟩ ⟨x.val, hxk⟩ ⟨y.val, hyk⟩ ⟨z.val, hzk⟩
              hy0 hab hxy hyz ⟨hazM, hbxM⟩
        · rcases hRight a z hzk haz with ⟨_, ha0, hazE⟩
          by_cases hyk : y.val < k
          · by_cases hcr : c.val < r
            · have hcyM : M ⟨c.val, hcr⟩ ⟨y.val, hyk⟩ = 1 := by simpa [A, hcr, hyk] using hcy
              exact hInt.emptyRow312 ⟨a.val, har⟩ ⟨b.val, hbr⟩ ⟨c.val, hcr⟩ ⟨x.val, hxk⟩ ⟨y.val, hyk⟩
                ha0 hab hbc hxy ⟨hbxM, hcyM⟩
            · rcases hBot c y hcr hcy with ⟨_, hy0, _⟩
              exact hInt.emptyZero312 ⟨a.val, har⟩ ⟨b.val, hbr⟩ ⟨x.val, hxk⟩ ⟨y.val, hyk⟩
                ha0 hy0 hab hxy hbxM
          · rcases hRight c y hyk hcy with ⟨hcr, _, hcyE⟩
            have hlt : (⟨y.val - k, by omega⟩ : Fin (r - d)) < ⟨z.val - k, by omega⟩ := by
              change y.val - k < z.val - k; have : y.val < z.val := hyz; omega
            have hca : (⟨c.val, hcr⟩ : Fin r) < ⟨a.val, har⟩ := by
              rw [← hcyE, ← hazE]; exact eEmb.strictMono hlt
            have h1 : c.val < a.val := hca
            have h2 : a.val < b.val := hab
            have h3 : b.val < c.val := hbc
            omega
      · have hzk : ¬ z.val < k := by have : x.val < y.val := hxy; have : y.val < z.val := hyz; omega
        rcases hRight b x hxk hbx with ⟨_, _, hbxE⟩
        rcases hRight a z hzk haz with ⟨_, _, hazE⟩
        have hlt : (⟨x.val - k, by omega⟩ : Fin (r - d)) < ⟨z.val - k, by omega⟩ := by
          change x.val - k < z.val - k; have : x.val < y.val := hxy; have : y.val < z.val := hyz; omega
        have hba : (⟨b.val, hbr⟩ : Fin r) < ⟨a.val, har⟩ := by
          rw [← hbxE, ← hazE]; exact eEmb.strictMono hlt
        have h1 : b.val < a.val := hba
        have h2 : a.val < b.val := hab
        omega
    · have hcr : ¬ c.val < r := by have : b.val < c.val := hbc; omega
      rcases hBot b x hbr hbx with ⟨hxk, _, hbxU⟩
      rcases hBot c y hcr hcy with ⟨hyk, _, hcyU⟩
      have hlt : (⟨b.val - r, by omega⟩ : Fin (k - d)) < ⟨c.val - r, by omega⟩ := by
        change b.val - r < c.val - r; have : b.val < c.val := hbc; omega
      have hrev : Fin.rev (⟨c.val - r, by omega⟩ : Fin (k - d)) < Fin.rev ⟨b.val - r, by omega⟩ :=
        Fin.rev_lt_rev.mpr hlt
      have hyx : (⟨y.val, hyk⟩ : Fin k) < ⟨x.val, hxk⟩ := by
        rw [← hcyU, ← hbxU]; exact uEmb.strictMono hrev
      have h1 : y.val < x.val := hyx
      have h2 : x.val < y.val := hxy
      omega
  refine ⟨n, hr, hk, A, ⟨fun i => ⟨(hArow i).1, Or.inr (hArow i).2⟩, fun j => (hAcol j).1⟩,
    fun i => (hArow i).2, fun j => (hAcol j).2, hA312, hsub⟩

theorem extends_iff_intrinsic {r k : ℕ} {M : Matrix (Fin r) (Fin k) ℤ} (hM : IsRectangle M) :
    ExtendsToAvoidingMatrix M ↔ Intrinsic312 M :=
  ⟨extends_to_intrinsic, intrinsic_to_extends hM⟩

/-! ### Section 3: `ASR` type, cardinality helpers, and base cases -/

abbrev ASR (r k d : ℕ) :=
  {M : Matrix (Fin r) (Fin k) ℤ // IsRectangle M ∧ Intrinsic312 M ∧ (nzRows M).card = d}

lemma finite_of_isRectangle {r k : ℕ} (P : Matrix (Fin r) (Fin k) ℤ → Prop)
    (hP : ∀ M, P M → IsRectangle M) : Finite {M : Matrix (Fin r) (Fin k) ℤ // P M} := by
  let f : {M : Matrix (Fin r) (Fin k) ℤ // P M} → (Fin r → Fin k → Fin 3) := fun M i j =>
    if M.val i j = -1 then 0 else if M.val i j = 0 then 1 else 2
  apply Finite.of_injective f
  intro M1 M2 h
  apply Subtype.ext
  ext i j
  have hij := congrFun (congrFun h i) j
  dsimp [f] at hij
  rcases rect_entry_mem (hP M1.val M1.prop) i j with h1 | h1 | h1 <;>
    rcases rect_entry_mem (hP M2.val M2.prop) i j with h2 | h2 | h2 <;>
    simp [h1, h2] at hij ⊢

instance instFiniteASR (r k d : ℕ) : Finite (ASR r k d) :=
  finite_of_isRectangle _ (fun _ h => h.1)

lemma nat_card_sigma_fin {n : ℕ} {α : Fin n → Type*} [∀ i, Finite (α i)] :
    Nat.card (Σ i : Fin n, α i) = ∑ i : Fin n, Nat.card (α i) := by
  let _ : ∀ i, Fintype (α i) := fun i => Fintype.ofFinite (α i)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  exact (Nat.card_eq_fintype_card).symm

lemma nat_card_sigma_of_const {α : Type*} {β : α → Type*} [Finite α] [∀ a, Finite (β a)]
    {c : ℕ} (hc : ∀ a, Nat.card (β a) = c) :
    Nat.card (Σ a : α, β a) = Nat.card α * c := by
  let _ := Fintype.ofFinite α
  let _ : ∀ a, Fintype (β a) := fun a => Fintype.ofFinite (β a)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card]
  trans (∑ _a : α, c)
  · apply Finset.sum_congr rfl
    intro a _
    rw [← Nat.card_eq_fintype_card, hc a]
  · simp

lemma nat_card_subtype_add_compl {α : Type*} [Finite α] (p : α → Prop) :
    Nat.card {a : α // p a} + Nat.card {a : α // ¬ p a} = Nat.card α := by
  classical
  let _ := Fintype.ofFinite α
  have hEq : α ≃ Sum {a : α // p a} {a : α // ¬ p a} :=
    { toFun := fun a => if h : p a then Sum.inl ⟨a, h⟩ else Sum.inr ⟨a, h⟩
      invFun := fun s => match s with | Sum.inl x => x.val | Sum.inr x => x.val
      left_inv := fun a => by by_cases h : p a <;> simp [h]
      right_inv := fun s => by
        rcases s with ⟨a, ha⟩ | ⟨a, ha⟩
        · simp [ha]
        · simp [ha] }
  rw [Nat.card_congr hEq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_sum]

lemma nat_card_eq_zero_of_empty {α : Type*} (h : IsEmpty α) : Nat.card α = 0 := by
  have hEq : α ≃ Empty := @Equiv.equivOfIsEmpty _ _ h inferInstance
  rw [Nat.card_congr hEq, Nat.card_eq_fintype_card, Fintype.card_empty]

lemma countRectangles_eq_card_ASR (r k d : ℕ) :
    countRectangles r k d = Nat.card (ASR r k d) := by
  unfold countRectangles
  apply Nat.card_congr
  have hcard : ∀ M : Matrix (Fin r) (Fin k) ℤ,
      Nat.card {i : Fin r // ∃ j, M i j ≠ 0} = (nzRows M).card := by
    intro M
    classical
    have hEq : {i : Fin r // ∃ j, M i j ≠ 0} ≃ {i : Fin r // i ∈ nzRows M} :=
      Equiv.subtypeEquivRight (fun _ => mem_nzRows.symm)
    rw [Nat.card_congr hEq, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact
    { toFun := fun M => ⟨M.val, M.prop.1, (extends_iff_intrinsic M.prop.1).mp M.prop.2.1,
        by rw [← hcard]; exact M.prop.2.2⟩
      invFun := fun M => ⟨M.val, M.prop.1, (extends_iff_intrinsic M.prop.1).mpr M.prop.2.1,
        by rw [hcard]; exact M.prop.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma countRectangles_eq_zero_of_gt_cols {r k d : ℕ} (h : k < d) :
    countRectangles r k d = 0 := by
  rw [countRectangles_eq_card_ASR]
  apply nat_card_eq_zero_of_empty
  exact ⟨fun M => by have hle := rect_nonzero_rows_le_cols M.prop.1; omega⟩

lemma countRectangles_d0 (r k : ℕ) : countRectangles r k 0 = 1 := by
  rw [countRectangles_eq_card_ASR]
  have hzero : IsRectangle (0 : Matrix (Fin r) (Fin k) ℤ) ∧
      Intrinsic312 (0 : Matrix (Fin r) (Fin k) ℤ) ∧
      (nzRows (0 : Matrix (Fin r) (Fin k) ℤ)).card = 0 := by
    refine ⟨⟨fun i => ⟨fun j _ => by simp, Or.inl (fun _ => rfl)⟩, fun j _ _ => by simp⟩,
      ⟨by simp, by simp, by simp, by simp⟩, ?_⟩
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi; rcases mem_nzRows.mp hi with ⟨j, hj⟩; exact hj rfl
  have hEq : ASR r k 0 ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨0, hzero⟩
      left_inv := fun M => by
        apply Subtype.ext; ext i j
        change (0 : ℤ) = M.val i j
        have h0 : nzRows M.val = ∅ := Finset.card_eq_zero.mp M.prop.2.2
        by_contra hne
        have hi : i ∈ nzRows M.val := mem_nzRows.mpr ⟨j, Ne.symm hne⟩
        rw [h0] at hi; exact Finset.notMem_empty i hi
      right_inv := fun _ => rfl }
  rw [Nat.card_congr hEq, Nat.card_eq_fintype_card, Fintype.card_unit]

lemma countRectangles_r1 (k : ℕ) : countRectangles 1 k 1 = k := by
  rw [countRectangles_eq_card_ASR]
  have hex_one : ∀ M : ASR 1 k 1, ∃ j : Fin k, M.val 0 j = 1 := fun M => by
    have hnon : (nzRows M.val).Nonempty := Finset.card_pos.mp (by rw [M.prop.2.2]; omega)
    rcases hnon with ⟨i, hi⟩
    rw [Fin.eq_zero i] at hi
    have hsum1 : ∑ j : Fin k, M.val 0 j = 1 := rect_row_sum_eq_one M.prop.1 (mem_nzRows.mp hi)
    have hfull : psum (M.val 0) k = 1 := by rw [psum_full]; exact hsum1
    rcases alt_exists_one_in_interval (M.prop.1.1 0).1 (Nat.zero_le k) (le_refl k)
      (psum_zero _) hfull with ⟨j, _, _, hj1⟩
    exact ⟨j, hj1⟩
  let mk : Fin k → Matrix (Fin 1) (Fin k) ℤ := fun p _ j => if j = p then 1 else 0
  have hmk : ∀ p : Fin k, IsRectangle (mk p) ∧ Intrinsic312 (mk p) ∧ (nzRows (mk p)).card = 1 := by
    intro p
    refine ⟨⟨fun _ => ⟨(alt_single_one p).1, Or.inr (alt_single_one p).2⟩, ?_⟩, ?_, ?_⟩
    · intro j m hm
      have h1 : (∑ i : Fin 1, if i.val < m then mk p i j else 0) =
          if 0 < m then (if j = p then 1 else 0) else 0 := by simp [mk]
      rw [h1]; split_ifs <;> simp
    · refine ⟨fun a b _ _ _ _ hab => by omega, fun a b _ _ _ _ hab => by omega,
        fun a b _ _ _ _ hab => by omega, fun a b _ _ _ _ hab => by omega⟩
    · have hflt : nzRows (mk p) = Finset.univ := by
        ext i; simp only [mem_nzRows, Finset.mem_univ, iff_true]
        exact ⟨p, by simp [mk]⟩
      rw [hflt, Finset.card_univ, Fintype.card_fin]
  have hEquiv : ASR 1 k 1 ≃ Fin k :=
    { toFun := fun M => Classical.choose (hex_one M)
      invFun := fun p => ⟨mk p, hmk p⟩
      left_inv := fun M => by
        apply Subtype.ext; ext i j
        rw [Fin.eq_zero i]
        set p := Classical.choose (hex_one M) with hp_def
        have hp1 : M.val 0 p = 1 := Classical.choose_spec (hex_one M)
        change mk p 0 j = M.val 0 j
        have hsum1 : ∑ c : Fin k, M.val 0 c = 1 := rect_row_sum_eq_one M.prop.1 ⟨p, by omega⟩
        have hnonneg : ∀ c : Fin k, M.val 0 c = 0 ∨ M.val 0 c = 1 := fun c =>
          alt_no_neg_at_zero (M.prop.1.2 c) 0 rfl
        by_cases hjp : j = p
        · subst hjp; simp [mk, hp1]
        · simp only [mk, hjp, ↓reduceIte]
          rcases hnonneg j with h0 | h1
          · exact h0.symm
          · exfalso
            have hge2 : 2 ≤ ∑ c : Fin k, M.val 0 c := by
              have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun c : Fin k => M.val 0 c)
                (Finset.subset_univ ({j, p} : Finset (Fin k)))
                (fun c _ _ => by rcases hnonneg c with hc | hc <;> omega)
              rw [Finset.sum_pair hjp, h1, hp1] at hle; exact hle
            omega
      right_inv := fun p => by
        set q := Classical.choose (hex_one ⟨mk p, hmk p⟩) with hq_def
        have hspec : mk p 0 q = 1 := Classical.choose_spec (hex_one ⟨mk p, hmk p⟩)
        change q = p
        by_contra hne
        simp [mk, hne] at hspec }
  rw [Nat.card_congr hEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]

lemma countRectangles_k1 (r : ℕ) : countRectangles r 1 1 = r := by
  rw [countRectangles_eq_card_ASR]
  have hnon : ∀ M : ASR r 1 1, (nzRows M.val).Nonempty :=
    fun M => Finset.card_pos.mp (by rw [M.prop.2.2]; omega)
  let mk : Fin r → Matrix (Fin r) (Fin 1) ℤ := fun p i _ => if i = p then 1 else 0
  have hmk : ∀ p : Fin r, IsRectangle (mk p) ∧ Intrinsic312 (mk p) ∧ (nzRows (mk p)).card = 1 := by
    intro p
    refine ⟨⟨fun i => ⟨fun m hm => ?_, ?_⟩, fun _ => (alt_single_one p).1⟩, ?_, ?_⟩
    · have h1 : (∑ j : Fin 1, if j.val < m then mk p i j else 0) =
          if 0 < m then (if i = p then 1 else 0) else 0 := by simp [mk]
      rw [h1]; split_ifs <;> simp
    · by_cases hip : i = p
      · right; simp [mk, hip]
      · left; intro _; simp [mk, hip]
    · refine ⟨fun _ _ _ x y _ _ _ hxy => by omega, fun _ _ _ x y _ _ _ hxy => by omega,
        fun _ _ x y _ _ _ hxy => by omega, fun _ _ x y _ _ _ hxy => by omega⟩
    · have hflt : nzRows (mk p) = {p} := by
        ext i; rw [mem_nzRows, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hne⟩; by_contra hip; simp [mk, hip] at hne
        · intro hip; subst hip; exact ⟨0, by simp [mk]⟩
      rw [hflt, Finset.card_singleton]
  have hEquiv : ASR r 1 1 ≃ Fin r :=
    { toFun := fun M => Classical.choose (hnon M)
      invFun := fun p => ⟨mk p, hmk p⟩
      left_inv := fun M => by
        apply Subtype.ext; ext i j
        rw [Fin.eq_zero j]
        set p := Classical.choose (hnon M) with hp_def
        have hp_mem : p ∈ nzRows M.val := Classical.choose_spec (hnon M)
        change mk p i 0 = M.val i 0
        have hp_ne : M.val p 0 ≠ 0 := by
          rcases mem_nzRows.mp hp_mem with ⟨j', hj'⟩
          rwa [Fin.eq_zero j'] at hj'
        have hp1 : M.val p 0 = 1 := by
          have := rect_row_sum_eq_one M.prop.1 ⟨0, hp_ne⟩
          simpa using this
        have hsing : nzRows M.val = {p} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨hp_mem, fun q hq => by
            by_contra hqp
            have hge2 : 2 ≤ (nzRows M.val).card := by
              have hsub : ({q, p} : Finset (Fin r)) ⊆ nzRows M.val := by
                intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
                · exact hq
                · rw [Finset.mem_singleton.mp hx]; exact hp_mem
              have := Finset.card_le_card hsub
              rwa [Finset.card_pair hqp] at this
            have := M.prop.2.2; omega⟩
        by_cases hip : i = p
        · subst hip; simp [mk, hp1]
        · simp only [mk, hip, ↓reduceIte]
          by_contra hne
          have hi_mem : i ∈ nzRows M.val := mem_nzRows.mpr ⟨0, Ne.symm hne⟩
          rw [hsing, Finset.mem_singleton] at hi_mem
          exact hip hi_mem
      right_inv := fun p => by
        set q := Classical.choose (hnon ⟨mk p, hmk p⟩) with hq_def
        have hmem : q ∈ nzRows (mk p) := Classical.choose_spec (hnon ⟨mk p, hmk p⟩)
        rcases mem_nzRows.mp hmem with ⟨_, hne⟩
        change q = p
        by_contra hne'
        simp [mk, hne'] at hne }
  rw [Nat.card_congr hEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### Section 4: Decreasing unit-row matrices, empty first row, and Proposition 4.3 -/

lemma strictAnti_fin_eq_rev {n : ℕ} {g : Fin n → Fin n} (hg : StrictAnti g) (s : Fin n) :
    g s = Fin.rev s := by
  have hle : ∀ (d : ℕ) (a b : Fin n), a.val + d = b.val →
      b.val + (g b).val ≤ a.val + (g a).val := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have heq : a = b := Fin.ext (by omega)
      subst heq; exact le_refl _
    | succ d ih =>
      intro a b hab
      let c : Fin n := ⟨a.val + d, by omega⟩
      have hcb : c < b := by change a.val + d < b.val; omega
      have hgb : (g b).val < (g c).val := hg hcb
      have hih := ih a c rfl
      have hcval : c.val = a.val + d := rfl
      omega
  have hn : 0 < n := Nat.pos_of_ne_zero (by have := s.isLt; omega)
  have h1 := hle s.val ⟨0, hn⟩ s (by simp)
  have h2 := hle (n - 1 - s.val) s ⟨n - 1, by omega⟩ (by dsimp; have := s.isLt; omega)
  have hlt0 : (g ⟨0, hn⟩).val < n := (g ⟨0, hn⟩).isLt
  dsimp only at h1 h2
  apply Fin.ext
  simp only [Fin.val_rev]
  omega

abbrev DecUnitMat (r' k' : ℕ) (U : Finset (Fin k')) :=
  {B : Matrix (Fin r') (Fin k') ℤ //
    IsRectangle B ∧
    (∀ i j, B i j = 0 ∨ B i j = 1) ∧
    oneCols B = U ∧
    (∀ a b : Fin r', ∀ x y : Fin k', a < b → x < y → ¬ (B a x = 1 ∧ B b y = 1))}

instance instFiniteDecUnitMat (r' k' : ℕ) (U : Finset (Fin k')) : Finite (DecUnitMat r' k' U) :=
  finite_of_isRectangle _ (fun _ h => h.1)

lemma sum_eq_one_unique_of_zero_one {n : ℕ} {f : Fin n → ℤ}
    (h01 : ∀ i, f i = 0 ∨ f i = 1) (hsum : ∑ i, f i = 1) :
    ∃! p : Fin n, f p = 1 := by
  have hex : ∃ p : Fin n, f p = 1 := by
    by_contra hall; push Not at hall
    have hz : ∀ i, f i = 0 := fun i => by rcases h01 i with h0 | h1; exact h0; exact absurd h1 (hall i)
    simp [hz] at hsum
  rcases hex with ⟨p, hp⟩
  refine ⟨p, hp, fun q hq => ?_⟩
  by_contra hqp
  have hge2 : 2 ≤ ∑ i : Fin n, f i := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := f)
      (Finset.subset_univ ({q, p} : Finset (Fin n)))
      (fun i _ _ => by rcases h01 i with hi | hi <;> omega)
    rw [Finset.sum_pair hqp, hq, hp] at hle; exact hle
  omega

lemma card_decreasing_unit_rows (r' k' : ℕ) (U : Finset (Fin k')) :
    Nat.card (DecUnitMat r' k' U) = r'.choose U.card := by
  set d' := U.card with hd'_def
  let uEmb : Fin d' ↪o Fin k' := U.orderEmbOfFin rfl
  let mkB : {T : Finset (Fin r') // T.card = d'} → Matrix (Fin r') (Fin k') ℤ := fun T i j =>
    open scoped Classical in
    if ∃ s : Fin d', T.val.orderEmbOfFin T.prop s = i ∧ uEmb (Fin.rev s) = j then 1 else 0
  have hmkB : ∀ T : {T : Finset (Fin r') // T.card = d'},
      IsRectangle (mkB T) ∧
      (∀ i j, mkB T i j = 0 ∨ mkB T i j = 1) ∧
      oneCols (mkB T) = U ∧
      (∀ a b : Fin r', ∀ x y : Fin k', a < b → x < y → ¬ (mkB T a x = 1 ∧ mkB T b y = 1)) := by
    intro T
    let tEmb : Fin d' ↪o Fin r' := T.val.orderEmbOfFin T.prop
    have hval : ∀ i j, mkB T i j = if ∃ s : Fin d', tEmb s = i ∧ uEmb (Fin.rev s) = j then 1 else 0 := by
      intro i j; rfl
    have hrow : ∀ i : Fin r', AlternatesFromOne (mkB T i) ∧ ((∀ j, mkB T i j = 0) ∨ ∑ j, mkB T i j = 1) := by
      intro i
      by_cases hi : i ∈ T.val
      · have hmem : i ∈ Set.range tEmb := by rw [Finset.range_orderEmbOfFin]; exact hi
        rcases hmem with ⟨s, hs⟩
        have heq : mkB T i = fun j => if j = uEmb (Fin.rev s) then 1 else 0 := by
          funext j
          rw [hval]
          have hiff : (∃ s' : Fin d', tEmb s' = i ∧ uEmb (Fin.rev s') = j) ↔ j = uEmb (Fin.rev s) := by
            constructor
            · rintro ⟨s', hs1, hs2⟩
              have hss : s' = s := tEmb.injective (hs1.trans hs.symm)
              subst hss; exact hs2.symm
            · intro hjeq; exact ⟨s, hs, hjeq.symm⟩
          by_cases hj : j = uEmb (Fin.rev s)
          · rw [if_pos (hiff.mpr hj), if_pos hj]
          · rw [if_neg (mt hiff.mp hj), if_neg hj]
        rw [heq]; exact ⟨(alt_single_one _).1, Or.inr (alt_single_one _).2⟩
      · have heq : ∀ j, mkB T i j = 0 := by
          intro j; rw [hval]; split_ifs with hex
          · rcases hex with ⟨s, hs, _⟩
            exfalso; apply hi; rw [← hs]; exact Finset.orderEmbOfFin_mem T.val T.prop s
          · rfl
        exact ⟨fun m _ => by simp [heq], Or.inl heq⟩
    have hcol : ∀ j : Fin k', AlternatesFromOne (fun i => mkB T i j) ∧
        (∑ i, mkB T i j = if j ∈ U then 1 else 0) := by
      intro j
      by_cases hj : j ∈ U
      · have hmem : j ∈ Set.range uEmb := by rw [Finset.range_orderEmbOfFin]; exact hj
        rcases hmem with ⟨t, ht⟩
        have heq : (fun i => mkB T i j) = fun i => if i = tEmb (Fin.rev t) then 1 else 0 := by
          funext i; rw [hval]
          have hiff : (∃ s : Fin d', tEmb s = i ∧ uEmb (Fin.rev s) = j) ↔ i = tEmb (Fin.rev t) := by
            constructor
            · rintro ⟨s, hs1, hs2⟩
              have hst : Fin.rev s = t := uEmb.injective (hs2.trans ht.symm)
              have hsrev : s = Fin.rev t := by rw [← hst, Fin.rev_rev]
              subst hsrev; exact hs1.symm
            · intro hieq; exact ⟨Fin.rev t, hieq.symm, by rw [Fin.rev_rev]; exact ht⟩
          by_cases hi : i = tEmb (Fin.rev t)
          · rw [if_pos (hiff.mpr hi), if_pos hi]
          · rw [if_neg (mt hiff.mp hi), if_neg hi]
        rw [heq, if_pos hj]; exact alt_single_one _
      · have heq : ∀ i, mkB T i j = 0 := by
          intro i; rw [hval]; split_ifs with hex
          · rcases hex with ⟨s, _, hs⟩
            exfalso; apply hj; rw [← hs]; exact Finset.orderEmbOfFin_mem U rfl _
          · rfl
        rw [if_neg hj]
        exact ⟨fun m _ => by simp [heq], by simp [heq]⟩
    refine ⟨⟨hrow, fun j => (hcol j).1⟩, ?_, ?_, ?_⟩
    · intro i j; rw [hval]; split_ifs <;> simp
    · ext j; simp only [mem_oneCols, (hcol j).2]
      by_cases hj : j ∈ U <;> simp [hj]
    · intro a b x y hab hxy ⟨hax, hby⟩
      rw [hval] at hax hby
      split_ifs at hax with hex1
      · split_ifs at hby with hex2
        · rcases hex1 with ⟨s1, hs1a, hs1x⟩
          rcases hex2 with ⟨s2, hs2b, hs2y⟩
          have hs12 : s1 < s2 := tEmb.strictMono.lt_iff_lt.mp (by rw [hs1a, hs2b]; exact hab)
          have hrev : Fin.rev s2 < Fin.rev s1 := Fin.rev_lt_rev.mpr hs12
          have hyx : y < x := by rw [← hs2y, ← hs1x]; exact uEmb.strictMono hrev
          exact absurd (lt_trans hxy hyx) (lt_irrefl x)
        · omega
      · omega
  have hEq1 : DecUnitMat r' k' U ≃ {T : Finset (Fin r') // T.card = d'} :=
    { toFun := fun B => ⟨nzRows B.val, by
        rw [rect_nonzero_rows_eq_sum_one_cols B.prop.1, B.prop.2.2.1]⟩
      invFun := fun T => ⟨mkB T, hmkB T⟩
      left_inv := fun B => by
        apply Subtype.ext; ext i j
        set T : {T : Finset (Fin r') // T.card = d'} :=
          ⟨nzRows B.val, by rw [rect_nonzero_rows_eq_sum_one_cols B.prop.1, B.prop.2.2.1]⟩
        change mkB T i j = B.val i j
        let tEmb : Fin d' ↪o Fin r' := T.val.orderEmbOfFin T.prop
        have hrow_ex : ∀ s : Fin d', ∃! c : Fin k', B.val (tEmb s) c = 1 := fun s => by
          have hs_mem : tEmb s ∈ nzRows B.val := Finset.orderEmbOfFin_mem T.val T.prop s
          exact sum_eq_one_unique_of_zero_one (B.prop.2.1 (tEmb s))
            (rect_row_sum_eq_one B.prop.1 (mem_nzRows.mp hs_mem))
        let colOf : Fin d' → Fin k' := fun s => Classical.choose (hrow_ex s).exists
        have hcolOf_one : ∀ s : Fin d', B.val (tEmb s) (colOf s) = 1 :=
          fun s => Classical.choose_spec (hrow_ex s).exists
        have hcolOf_mem : ∀ s : Fin d', colOf s ∈ U := fun s => by
          rw [← B.prop.2.2.1, mem_oneCols]
          rcases rect_col_sum_mem B.prop.1 (colOf s) with h0 | h1
          · exfalso
            have hge1 : 1 ≤ ∑ r : Fin r', B.val r (colOf s) := by
              have hle := Finset.sum_le_sum_of_subset_of_nonneg
                (f := fun r : Fin r' => B.val r (colOf s))
                (Finset.subset_univ ({tEmb s} : Finset (Fin r')))
                (fun r _ _ => by rcases B.prop.2.1 r (colOf s) with h | h <;> omega)
              simpa [hcolOf_one s] using hle
            omega
          · exact h1
        have hcolOf_inj : Function.Injective colOf := by
          intro s1 s2 heq
          by_contra hne
          have hrow_ne : tEmb s1 ≠ tEmb s2 := fun h => hne (tEmb.injective h)
          have hge2 : 2 ≤ ∑ r : Fin r', B.val r (colOf s1) := by
            have hle := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun r : Fin r' => B.val r (colOf s1))
              (Finset.subset_univ ({tEmb s1, tEmb s2} : Finset (Fin r')))
              (fun r _ _ => by rcases B.prop.2.1 r (colOf s1) with h | h <;> omega)
            have h2 := hcolOf_one s2; rw [← heq] at h2
            rw [Finset.sum_pair hrow_ne, hcolOf_one s1, h2] at hle
            exact hle
          rcases rect_col_sum_mem B.prop.1 (colOf s1) with h0 | h1 <;> omega
        have hcolOf_anti : StrictAnti colOf := by
          intro s1 s2 hlt
          have hne : colOf s1 ≠ colOf s2 := fun h => ne_of_lt hlt (hcolOf_inj h)
          rcases lt_or_gt_of_ne hne with hltc | hgtc
          · exfalso
            exact B.prop.2.2.2 (tEmb s1) (tEmb s2) (colOf s1) (colOf s2)
              (tEmb.strictMono hlt) hltc ⟨hcolOf_one s1, hcolOf_one s2⟩
          · exact hgtc
        have hex_u : ∀ s : Fin d', ∃ t : Fin d', uEmb t = colOf s := fun s => by
          have : colOf s ∈ Set.range uEmb := by rw [Finset.range_orderEmbOfFin]; exact hcolOf_mem s
          exact this
        let g : Fin d' → Fin d' := fun s => Classical.choose (hex_u s)
        have hg_spec : ∀ s : Fin d', uEmb (g s) = colOf s := fun s => Classical.choose_spec (hex_u s)
        have hg_anti : StrictAnti g := fun s1 s2 hlt => by
          have h := hcolOf_anti hlt
          rw [← hg_spec s1, ← hg_spec s2] at h
          exact uEmb.strictMono.lt_iff_lt.mp h
        have hg_rev : ∀ s : Fin d', g s = Fin.rev s := strictAnti_fin_eq_rev hg_anti
        have hcolOf_eq : ∀ s : Fin d', colOf s = uEmb (Fin.rev s) := fun s => by
          rw [← hg_spec s, hg_rev s]
        dsimp only [mkB]
        split_ifs with hex
        · rcases hex with ⟨s, hs1, hs2⟩
          rw [← hs1, ← hs2, ← hcolOf_eq s, hcolOf_one s]
        · rcases B.prop.2.1 i j with h0 | h1
          · exact h0.symm
          · exfalso; apply hex
            have hi_mem : i ∈ T.val := mem_nzRows.mpr ⟨j, by omega⟩
            have hrange : i ∈ Set.range tEmb := by rw [Finset.range_orderEmbOfFin]; exact hi_mem
            rcases hrange with ⟨s, hs⟩
            have hj_eq : j = colOf s := (hrow_ex s).unique (by rwa [hs]) (hcolOf_one s)
            exact ⟨s, hs, by rw [← hcolOf_eq s, hj_eq]⟩
      right_inv := fun T => by
        apply Subtype.ext; ext i
        simp only [mem_nzRows]
        let tEmb : Fin d' ↪o Fin r' := T.val.orderEmbOfFin T.prop
        constructor
        · rintro ⟨j, hj⟩
          dsimp only [mkB] at hj
          split_ifs at hj with hex
          · rcases hex with ⟨s, hs, _⟩
            rw [← hs]; exact Finset.orderEmbOfFin_mem T.val T.prop s
          · exact absurd rfl hj
        · intro hi
          have hrange : i ∈ Set.range tEmb := by rw [Finset.range_orderEmbOfFin]; exact hi
          rcases hrange with ⟨s, hs⟩
          refine ⟨uEmb (Fin.rev s), ?_⟩
          dsimp only [mkB]
          rw [if_pos ⟨s, hs, rfl⟩]
          decide }
  have hEq2 : {T : Finset (Fin r') // T.card = d'} ≃
      {T : Finset (Fin r') // T ∈ Finset.powersetCard d' (Finset.univ : Finset (Fin r'))} :=
    Equiv.subtypeEquivRight (fun T => by simp [Finset.mem_powersetCard])
  rw [Nat.card_congr (hEq1.trans hEq2), Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma card_right_cols (k d : ℕ) (hdk : d ≤ k) :
    (Finset.univ.filter (fun j : Fin k => k - d ≤ j.val)).card = d := by
  have hEq : {j : Fin k // j ∈ Finset.univ.filter (fun j : Fin k => k - d ≤ j.val)} ≃ Fin d :=
    { toFun := fun j => ⟨j.val.val - (k - d), by
        have h1 := (Finset.mem_filter.mp j.prop).2; have h2 := j.val.isLt; omega⟩
      invFun := fun t => ⟨⟨k - d + t.val, by have := t.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
      left_inv := fun j => by
        apply Subtype.ext; apply Fin.ext
        have h1 := (Finset.mem_filter.mp j.prop).2; dsimp; omega
      right_inv := fun t => by apply Fin.ext; dsimp; omega }
  rw [← Fintype.card_coe, Fintype.card_congr hEq, Fintype.card_fin]

lemma count_empty_first_row {r k d : ℕ} (hdr : d < r) (hdk : d ≤ k) :
    Nat.card {M : ASR r k d // ∀ j : Fin k, M.val ⟨0, by omega⟩ j = 0} = (r - 1).choose d := by
  let U_right : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => k - d ≤ j.val)
  have hUcard : U_right.card = d := card_right_cols k d hdk
  let dropRow0 : Matrix (Fin r) (Fin k) ℤ → Matrix (Fin (r - 1)) (Fin k) ℤ :=
    fun M i j => M ⟨i.val + 1, by omega⟩ j
  let addRow0 : Matrix (Fin (r - 1)) (Fin k) ℤ → Matrix (Fin r) (Fin k) ℤ :=
    fun B i j => if hi : i.val = 0 then 0 else B ⟨i.val - 1, by omega⟩ j
  have hdrop : ∀ M : {M : ASR r k d // ∀ j : Fin k, M.val ⟨0, by omega⟩ j = 0},
      IsRectangle (dropRow0 M.val.val) ∧
      (∀ i j, dropRow0 M.val.val i j = 0 ∨ dropRow0 M.val.val i j = 1) ∧
      oneCols (dropRow0 M.val.val) = U_right ∧
      (∀ a b : Fin (r - 1), ∀ x y : Fin k, a < b → x < y →
        ¬ (dropRow0 M.val.val a x = 1 ∧ dropRow0 M.val.val b y = 1)) := by
    intro ⟨M, hM0⟩
    have hno_neg : ∀ i : Fin r, ∀ j : Fin k, M.val i j = 0 ∨ M.val i j = 1 := by
      intro i j
      rcases rect_entry_mem M.prop.1 i j with hneg | h0 | h1
      · exfalso
        have hi0 : 0 < i.val := by
          by_contra hle; have heq : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq, hM0 j] at hneg; omega
        rcases alt_exists_one_before_neg (M.prop.1.2 j) hneg with ⟨b, hbi, hbj1⟩
        have hb0 : (⟨0, by omega⟩ : Fin r) < b := by
          change 0 < b.val
          by_contra hle; have heq : b = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq, hM0 j] at hbj1; omega
        have hrow_sum : ∑ c, M.val i c = 1 := rect_row_sum_eq_one M.prop.1 ⟨j, by omega⟩
        rcases alt_exists_one_after_neg (M.prop.1.1 i).1 hrow_sum hneg with ⟨y, hjy, hiy1⟩
        exact M.prop.2.1.emptyRow312 ⟨0, by omega⟩ b i j y hM0 hb0 hbi hjy ⟨hbj1, hiy1⟩
      · exact Or.inl h0
      · exact Or.inr h1
    have hcol_sum_eq : ∀ j : Fin k, (∑ i : Fin (r - 1), dropRow0 M.val i j) = ∑ i : Fin r, M.val i j := by
      intro j
      have hsplit : (∑ i : Fin r, M.val i j) =
          M.val ⟨0, by omega⟩ j + ∑ i : Fin r, if i.val ≠ 0 then M.val i j else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin r))]
        congr 1
        rw [← Finset.sum_filter]
        apply Finset.sum_congr
        · ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
          constructor
          · intro hne heq; exact hne (Fin.ext heq)
          · intro hne heq; exact hne (congrArg Fin.val heq)
        · intro _ _; rfl
      rw [hsplit, hM0 j, zero_add, ← Finset.sum_filter]
      apply Finset.sum_bij (fun i _ => ⟨i.val + 1, by omega⟩)
      · intro i _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro i1 _ i2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro i hi; rw [Finset.mem_filter] at hi
        exact ⟨⟨i.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro _ _; rfl
    have hcol_psum : ∀ j : Fin k, ∀ m : ℕ, m ≤ r - 1 →
        (∑ i : Fin (r - 1), if i.val < m then dropRow0 M.val i j else 0) =
        psum (fun i => M.val i j) (m + 1) := by
      intro j m hm
      unfold psum
      have h0 : (∑ i : Fin r, if i.val < m + 1 then M.val i j else 0) =
          ∑ i : Fin r, if 0 < i.val ∧ i.val < m + 1 then M.val i j else 0 := by
        apply Finset.sum_congr rfl; intro i _
        by_cases hi0 : i.val = 0
        · have heq : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [heq, hM0 j]; split_ifs <;> rfl
        · have hpos : 0 < i.val := by omega
          simp [hpos]
      rw [h0, ← Finset.sum_filter, ← Finset.sum_filter]
      apply Finset.sum_bij (fun i _ => ⟨i.val + 1, by omega⟩)
      · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
      · intro i1 _ i2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro i hi; rw [Finset.mem_filter] at hi
        exact ⟨⟨i.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩
      · intro _ _; rfl
    have hone_eq : oneCols (dropRow0 M.val) = oneCols M.val := by
      ext j; simp only [mem_oneCols, hcol_sum_eq]
    have hUeq : oneCols M.val = U_right := by
      have hcard_one : (oneCols M.val).card = d := by
        rw [← rect_nonzero_rows_eq_sum_one_cols M.prop.1, M.prop.2.2]
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hlt
        push Not at hlt
        have hsub : Finset.univ.filter (fun y : Fin k => x.val ≤ y.val) ⊆ oneCols M.val := by
          intro y hy
          have hxy : x.val ≤ y.val := (Finset.mem_filter.mp hy).2
          by_cases heq : x = y
          · rwa [← heq]
          · have hlt_xy : x < y := lt_of_le_of_ne (Fin.le_def.mpr hxy) heq
            rw [mem_oneCols]
            rcases rect_col_sum_mem M.prop.1 y with hy0 | hy1
            · exfalso
              rcases (sum_eq_one_unique_of_zero_one (fun i => hno_neg i x) (mem_oneCols.mp hx)).exists with
                ⟨b, hb1⟩
              have hb0 : (⟨0, by omega⟩ : Fin r) < b := by
                change 0 < b.val
                by_contra hle; have heq0 : b = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [heq0, hM0 x] at hb1; omega
              exact M.prop.2.1.emptyZero312 ⟨0, by omega⟩ b x y hM0 hy0 hb0 hlt_xy hb1
            · exact hy1
        have hle_card := Finset.card_le_card hsub
        have htail_card : (Finset.univ.filter (fun y : Fin k => x.val ≤ y.val)).card = k - x.val := by
          have := card_right_cols k (k - x.val) (Nat.sub_le k x.val)
          rwa [show k - (k - x.val) = x.val by omega] at this
        omega
      · rw [hUcard, hcard_one]
    refine ⟨⟨fun i => M.prop.1.1 ⟨i.val + 1, by omega⟩, fun j m hm => ?_⟩,
      fun i j => hno_neg ⟨i.val + 1, by omega⟩ j, by rw [hone_eq, hUeq], ?_⟩
    · rw [hcol_psum j m hm]; exact M.prop.1.2 j (m + 1) (by omega)
    · intro a b x y hab hxy ⟨h1, h2⟩
      exact M.prop.2.1.emptyRow312 ⟨0, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ x y
        hM0 (by change 0 < a.val + 1; omega) (by change a.val + 1 < b.val + 1; exact Nat.add_lt_add_right hab 1)
        hxy ⟨h1, h2⟩
  have hadd : ∀ B : DecUnitMat (r - 1) k U_right,
      IsRectangle (addRow0 B.val) ∧ Intrinsic312 (addRow0 B.val) ∧
      (nzRows (addRow0 B.val)).card = d ∧ ∀ j : Fin k, addRow0 B.val ⟨0, by omega⟩ j = 0 := by
    intro B
    have h0row : ∀ j : Fin k, addRow0 B.val ⟨0, by omega⟩ j = 0 := fun j => by simp [addRow0]
    have hcol_psum : ∀ j : Fin k, ∀ m : ℕ, m ≤ r →
        (∑ i : Fin r, if i.val < m then addRow0 B.val i j else 0) =
        if m = 0 then 0 else psum (fun i => B.val i j) (m - 1) := by
      intro j m hm
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [if_neg hm0]; unfold psum
        have hpos : (∑ i : Fin r, if i.val < m then addRow0 B.val i j else 0) =
            ∑ i : Fin r, if 0 < i.val ∧ i.val < m then addRow0 B.val i j else 0 := by
          apply Finset.sum_congr rfl; intro i _
          by_cases hi0 : i.val = 0
          · have heq : i = ⟨0, by omega⟩ := Fin.ext hi0
            rw [heq, h0row j]; split_ifs <;> rfl
          · have hgt : 0 < i.val := by omega
            simp [hgt]
        rw [hpos, ← Finset.sum_filter, ← Finset.sum_filter]
        symm
        apply Finset.sum_bij (fun i _ => ⟨i.val + 1, by omega⟩)
        · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
        · intro i1 _ i2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro i hi; rw [Finset.mem_filter] at hi
          exact ⟨⟨i.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩
        · intro i _; simp [addRow0]
    have hcol_sum : ∀ j : Fin k, (∑ i : Fin r, addRow0 B.val i j) = ∑ i : Fin (r - 1), B.val i j := by
      intro j
      have h1 := hcol_psum j r (le_refl r)
      have hr0 : r ≠ 0 := by omega
      rw [if_neg hr0, psum_full] at h1
      simpa [psum_full] using h1
    have hBzero_col : ∀ j : Fin k, j ∉ U_right → ∀ i : Fin (r - 1), B.val i j = 0 := by
      intro j hj i
      have hsum0 : ∑ r : Fin (r - 1), B.val r j = 0 := by
        rcases rect_col_sum_mem B.prop.1 j with h0 | h1
        · exact h0
        · exfalso; apply hj; rw [← B.prop.2.2.1, mem_oneCols]; exact h1
      rcases B.prop.2.1 i j with h0 | h1
      · exact h0
      · exfalso
        have hge1 : 1 ≤ ∑ r : Fin (r - 1), B.val r j := by
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r => B.val r j)
            (Finset.subset_univ ({i} : Finset (Fin (r - 1))))
            (fun r _ _ => by rcases B.prop.2.1 r j with h | h <;> omega)
          simpa [h1] using hle
        omega
    have hrect : IsRectangle (addRow0 B.val) := by
      refine ⟨fun i => ?_, fun j m hm => ?_⟩
      · by_cases hi0 : i.val = 0
        · have heq : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [heq]; exact ⟨fun m _ => by simp [h0row], Or.inl h0row⟩
        · have hrow_eq : addRow0 B.val i = B.val ⟨i.val - 1, by omega⟩ := by
            funext j; simp [addRow0, hi0]
          rw [hrow_eq]; exact B.prop.1.1 _
      · rw [hcol_psum j m hm]
        split_ifs with hm0
        · simp
        · exact B.prop.1.2 j (m - 1) (by omega)
    have hint : Intrinsic312 (addRow0 B.val) := by
      have hno12 : ∀ b c : Fin r, ∀ x y : Fin k, b < c → x < y →
          ¬ (addRow0 B.val b x = 1 ∧ addRow0 B.val c y = 1) := by
        intro b c x y hbc hxy ⟨hb1, hc1⟩
        have hb0 : b.val ≠ 0 := by intro h0; have : b = ⟨0, by omega⟩ := Fin.ext h0; rw [this, h0row] at hb1; omega
        have hc0 : c.val ≠ 0 := by intro h0; have : c = ⟨0, by omega⟩ := Fin.ext h0; rw [this, h0row] at hc1; omega
        simp only [addRow0, hb0, hc0, ↓reduceDIte] at hb1 hc1
        exact B.prop.2.2.2 ⟨b.val - 1, by omega⟩ ⟨c.val - 1, by omega⟩ x y
          (by change b.val - 1 < c.val - 1; have : b.val < c.val := hbc; omega) hxy ⟨hb1, hc1⟩
      have hno_left_zero : ∀ b : Fin r, ∀ x y : Fin k, (∑ i, addRow0 B.val i y = 0) →
          x < y → ¬ (addRow0 B.val b x = 1) := by
        intro b x y hy0 hxy hbx
        rw [hcol_sum] at hy0
        have hy_not : y ∉ U_right := by
          rw [← B.prop.2.2.1, mem_oneCols]; omega
        have hylt : y.val < k - d := by
          by_contra hge; exact hy_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        have hx_not : x ∉ U_right := by
          intro hx; have := (Finset.mem_filter.mp hx).2; have : x.val < y.val := hxy; omega
        by_cases hb0 : b.val = 0
        · have : b = ⟨0, by omega⟩ := Fin.ext hb0; rw [this, h0row] at hbx; omega
        · simp only [addRow0, hb0, ↓reduceDIte] at hbx
          rw [hBzero_col x hx_not] at hbx; omega
      exact
        ⟨fun _ b c x y _ _ hbc hxy _ ⟨_, hbx, hcy⟩ => hno12 b c x y hbc hxy ⟨hbx, hcy⟩,
         fun _ b c x y _ _ hbc hxy ⟨hbx, hcy⟩ => hno12 b c x y hbc hxy ⟨hbx, hcy⟩,
         fun _ b x y _ hy0 _ hxy _ ⟨_, hbx⟩ => hno_left_zero b x y hy0 hxy hbx,
         fun _ b x y _ hy0 _ hxy hbx => hno_left_zero b x y hy0 hxy hbx⟩
    have hcard : (nzRows (addRow0 B.val)).card = d := by
      rw [rect_nonzero_rows_eq_sum_one_cols hrect]
      have hone : oneCols (addRow0 B.val) = oneCols B.val := by
        ext j; simp only [mem_oneCols, hcol_sum]
      rw [hone, B.prop.2.2.1, hUcard]
    exact ⟨hrect, hint, hcard, h0row⟩
  have hEq : {M : ASR r k d // ∀ j : Fin k, M.val ⟨0, by omega⟩ j = 0} ≃
      DecUnitMat (r - 1) k U_right :=
    { toFun := fun M => ⟨dropRow0 M.val.val, hdrop M⟩
      invFun := fun B => ⟨⟨addRow0 B.val, (hadd B).1, (hadd B).2.1, (hadd B).2.2.1⟩, (hadd B).2.2.2⟩
      left_inv := fun ⟨M, hM0⟩ => by
        apply Subtype.ext; apply Subtype.ext; ext i j
        change addRow0 (dropRow0 M.val) i j = M.val i j
        dsimp only [addRow0, dropRow0]
        split_ifs with hi0
        · have heq : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [heq, hM0 j]
        · exact congrArg (fun x => M.val x j) (Fin.ext (by dsimp; omega))
      right_inv := fun B => by
        apply Subtype.ext; ext i j
        change dropRow0 (addRow0 B.val) i j = B.val i j
        simp [dropRow0, addRow0] }
  rw [Nat.card_congr hEq, card_decreasing_unit_rows, hUcard]

lemma count_prop43 {r k : ℕ} (_hk : 1 ≤ k) (hkr : k < r) :
    countRectangles r k k =
      ∑ j ∈ Finset.range (k + 1), countRectangles j k j * (r - j - 1).choose (k - j) := by
  rw [countRectangles_eq_card_ASR]
  have hfirst_ex : ∀ M : ASR r k k, (emptyRows M.val).Nonempty := fun M => by
    apply Finset.card_pos.mp
    have h := rect_empty_rows_card (M := M.val)
    have hd := M.prop.2.2
    omega
  let firstEmpty : ASR r k k → Fin (k + 1) := fun M =>
    ⟨((emptyRows M.val).min' (hfirst_ex M)).val, by
      set e := (emptyRows M.val).min' (hfirst_ex M)
      have hsub : Finset.univ.filter (fun i : Fin r => i.val < e.val) ⊆ nzRows M.val := by
        intro i hi
        have hilt : i < e := (Finset.mem_filter.mp hi).2
        by_contra hnot
        have hiE : i ∈ emptyRows M.val := by
          rw [mem_emptyRows]; intro j; by_contra hne; exact hnot (mem_nzRows.mpr ⟨j, hne⟩)
        exact absurd (Finset.min'_le _ i hiE) (not_le.mpr hilt)
      have hle := Finset.card_le_card hsub
      have hpref : (Finset.univ.filter (fun i : Fin r => i.val < e.val)).card = e.val := by
        have hEq : {i : Fin r // i ∈ Finset.univ.filter (fun i : Fin r => i.val < e.val)} ≃ Fin e.val :=
          { toFun := fun i => ⟨i.val.val, (Finset.mem_filter.mp i.prop).2⟩
            invFun := fun t => ⟨⟨t.val, lt_trans t.isLt e.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩⟩
            left_inv := fun _ => by apply Subtype.ext; apply Fin.ext; rfl
            right_inv := fun _ => by apply Fin.ext; rfl }
        rw [← Fintype.card_coe, Fintype.card_congr hEq, Fintype.card_fin]
      rw [hpref, M.prop.2.2] at hle
      omega⟩
  let topMat : ∀ (j : Fin (k + 1)), Matrix (Fin r) (Fin k) ℤ → Matrix (Fin j.val) (Fin k) ℤ :=
    fun _ M i c => M ⟨i.val, by omega⟩ c
  let botMat : ∀ (j : Fin (k + 1)), Matrix (Fin r) (Fin k) ℤ → Matrix (Fin (r - j.val - 1)) (Fin k) ℤ :=
    fun j M i c => M ⟨j.val + 1 + i.val, by omega⟩ c
  let stackMat : ∀ (j : Fin (k + 1)), Matrix (Fin j.val) (Fin k) ℤ →
      Matrix (Fin (r - j.val - 1)) (Fin k) ℤ → Matrix (Fin r) (Fin k) ℤ :=
    fun j T B i c =>
      if h1 : i.val < j.val then T ⟨i.val, h1⟩ c
      else if h2 : i.val = j.val then 0
      else B ⟨i.val - j.val - 1, by omega⟩ c
  have hsplit : ∀ M : ASR r k k,
      let j := firstEmpty M
      let T := topMat j M.val
      let B := botMat j M.val
      (IsRectangle T ∧ Intrinsic312 T ∧ (nzRows T).card = j.val) ∧
      (IsRectangle B ∧ (∀ i c, B i c = 0 ∨ B i c = 1) ∧ oneCols B = zeroCols T ∧
        (∀ a b : Fin (r - j.val - 1), ∀ x y : Fin k, a < b → x < y → ¬ (B a x = 1 ∧ B b y = 1))) := by
    intro M
    set j := firstEmpty M with hj_def
    set e := (emptyRows M.val).min' (hfirst_ex M) with he_def
    have he_val : e.val = j.val := rfl
    have he_empty : ∀ c : Fin k, M.val e c = 0 := mem_emptyRows.mp (Finset.min'_mem _ _)
    have habove_nz : ∀ i : Fin r, i.val < j.val → ∃ c : Fin k, M.val i c ≠ 0 := by
      intro i hi; by_contra hall; push Not at hall
      have hiE : i ∈ emptyRows M.val := mem_emptyRows.mpr hall
      have hle : e ≤ i := Finset.min'_le _ i hiE
      change e.val ≤ i.val at hle; omega
    have hall_col1 : ∀ c : Fin k, ∑ i : Fin r, M.val i c = 1 := by
      intro c
      have hzero_empty : zeroCols M.val = ∅ := by
        rw [← Finset.card_eq_zero]
        have h := rect_zero_cols_card M.prop.1
        rw [M.prop.2.2] at h; omega
      rcases rect_col_sum_mem M.prop.1 c with h0 | h1
      · exfalso; have hc : c ∈ zeroCols M.val := mem_zeroCols.mpr h0
        rw [hzero_empty] at hc; exact Finset.notMem_empty c hc
      · exact h1
    set T := topMat j M.val
    set B := botMat j M.val
    have hB01 : ∀ i : Fin (r - j.val - 1), ∀ c : Fin k, B i c = 0 ∨ B i c = 1 := by
      intro i c
      rcases rect_entry_mem M.prop.1 ⟨j.val + 1 + i.val, by omega⟩ c with hneg | h0 | h1
      · exfalso
        have hrow_sum : ∑ x, M.val ⟨j.val + 1 + i.val, by omega⟩ x = 1 :=
          rect_row_sum_eq_one M.prop.1 ⟨c, by omega⟩
        rcases alt_exists_one_before_neg (M.prop.1.1 ⟨j.val + 1 + i.val, by omega⟩).1 hneg with
          ⟨x, hxc, hix1⟩
        rcases alt_exists_one_after_neg (M.prop.1.2 c) (hall_col1 c) hneg with ⟨b, hib, hbc1⟩
        exact M.prop.2.1.emptyRow312 e ⟨j.val + 1 + i.val, by omega⟩ b x c he_empty
          (by change e.val < j.val + 1 + i.val; omega) hib hxc ⟨hix1, hbc1⟩
      · exact Or.inl h0
      · exact Or.inr h1
    have hT_psum : ∀ c : Fin k, ∀ m : ℕ, m ≤ j.val →
        (∑ i : Fin j.val, if i.val < m then T i c else 0) = psum (fun i => M.val i c) m := by
      intro c m hm
      unfold psum; rw [← Finset.sum_filter, ← Finset.sum_filter]
      apply Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩)
      · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
      · intro i1 _ i2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i hi; rw [Finset.mem_filter] at hi
        exact ⟨⟨i.val, lt_of_lt_of_le hi.2 hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩
      · intro _ _; rfl
    have hT_rect : IsRectangle T :=
      ⟨fun i => M.prop.1.1 ⟨i.val, by omega⟩, fun c m hm => by
        rw [hT_psum c m hm]; exact M.prop.1.2 c m (by omega)⟩
    have hT_nz : (nzRows T).card = j.val := by
      have hall : nzRows T = Finset.univ := by
        ext i; simp only [mem_nzRows, Finset.mem_univ, iff_true]
        exact habove_nz ⟨i.val, by omega⟩ i.isLt
      rw [hall, Finset.card_univ, Fintype.card_fin]
    have hcol_split : ∀ c : Fin k, (∑ i : Fin j.val, T i c) + (∑ i : Fin (r - j.val - 1), B i c) = 1 := by
      intro c
      have htot : (∑ i : Fin r, M.val i c) =
          (∑ i : Fin r, if i.val < j.val then M.val i c else 0) +
          (∑ i : Fin r, if j.val < i.val then M.val i c else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        by_cases hlt : i.val < j.val
        · have hnot : ¬ j.val < i.val := by omega
          simp [hlt, hnot]
        · by_cases heq : i.val = j.val
          · have hnot : ¬ j.val < i.val := by omega
            have hie : i = e := Fin.ext (by omega)
            rw [hie, he_empty c]; simp
          · have hgt : j.val < i.val := by omega
            simp [hlt, hgt]
      have h1 : (∑ i : Fin j.val, T i c) = ∑ i : Fin r, if i.val < j.val then M.val i c else 0 := by
        have ht := hT_psum c j.val (le_refl _)
        unfold psum at ht
        simpa [Fin.is_lt] using ht
      have h2 : (∑ i : Fin (r - j.val - 1), B i c) =
          ∑ i : Fin r, if j.val < i.val then M.val i c else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_bij (fun i _ => ⟨j.val + 1 + i.val, by omega⟩)
        · intro i _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro i1 _ i2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro i hi; rw [Finset.mem_filter] at hi
          exact ⟨⟨i.val - j.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        · intro _ _; rfl
      rw [h1, h2, ← htot, hall_col1 c]
    have hB_col_alt : ∀ c : Fin k, AlternatesFromOne (fun i => B i c) := by
      intro c m hm
      have hsumB : ∑ i : Fin (r - j.val - 1), B i c = 0 ∨ ∑ i : Fin (r - j.val - 1), B i c = 1 := by
        have hcs := hcol_split c
        rcases rect_col_sum_mem hT_rect c with h0 | h1 <;> omega
      have hle : (∑ i : Fin (r - j.val - 1), if i.val < m then B i c else 0) ≤
          ∑ i : Fin (r - j.val - 1), B i c := by
        apply Finset.sum_le_sum; intro i _
        rcases hB01 i c with h0 | h1 <;> split_ifs <;> omega
      have hge : 0 ≤ ∑ i : Fin (r - j.val - 1), if i.val < m then B i c else 0 :=
        Finset.sum_nonneg (fun i _ => by rcases hB01 i c with h0 | h1 <;> split_ifs <;> omega)
      change (∑ i : Fin (r - j.val - 1), if i.val < m then B i c else 0) = 0 ∨
        (∑ i : Fin (r - j.val - 1), if i.val < m then B i c else 0) = 1
      rcases hsumB with h0 | h1 <;> omega
    have hB_rect : IsRectangle B := ⟨fun i => M.prop.1.1 ⟨j.val + 1 + i.val, by omega⟩, hB_col_alt⟩
    have hB_one : oneCols B = zeroCols T := by
      ext c; simp only [mem_oneCols, mem_zeroCols]
      have := hcol_split c; omega
    have hT_int : Intrinsic312 T := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a b c x y z hab hbc hxy hyz ⟨h1, h2, h3⟩
        exact M.prop.2.1.real312 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val, by omega⟩
          x y z hab hbc hxy hyz ⟨h1, h2, h3⟩
      · intro a _ _ _ _ ha0; exfalso
        rcases habove_nz ⟨a.val, by omega⟩ a.isLt with ⟨c, hc⟩; exact hc (ha0 c)
      · intro a b x y z hy0 hab hxy hyz ⟨haz, hbx⟩
        have hyB : ∑ i : Fin (r - j.val - 1), B i y = 1 := by have := hcol_split y; omega
        rcases (sum_eq_one_unique_of_zero_one (fun i => hB01 i y) hyB).exists with ⟨c', hc'1⟩
        exact M.prop.2.1.real312 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ⟨j.val + 1 + c'.val, by omega⟩
          x y z hab (by change b.val < j.val + 1 + c'.val; omega) hxy hyz ⟨haz, hbx, hc'1⟩
      · intro a _ _ _ ha0; exfalso
        rcases habove_nz ⟨a.val, by omega⟩ a.isLt with ⟨c, hc⟩; exact hc (ha0 c)
    have hB_no12 : ∀ a b : Fin (r - j.val - 1), ∀ x y : Fin k, a < b → x < y → ¬ (B a x = 1 ∧ B b y = 1) := by
      intro a b x y hab hxy ⟨h1, h2⟩
      exact M.prop.2.1.emptyRow312 e ⟨j.val + 1 + a.val, by omega⟩ ⟨j.val + 1 + b.val, by omega⟩ x y
        he_empty (by change e.val < j.val + 1 + a.val; omega)
        (by change j.val + 1 + a.val < j.val + 1 + b.val; exact Nat.add_lt_add_left hab _)
        hxy ⟨h1, h2⟩
    exact ⟨⟨hT_rect, hT_int, hT_nz⟩, ⟨hB_rect, hB01, hB_one, hB_no12⟩⟩
  have hstack : ∀ (j : Fin (k + 1)) (T : ASR j.val k j.val)
      (B : DecUnitMat (r - j.val - 1) k (zeroCols T.val)),
      let M := stackMat j T.val B.val
      (IsRectangle M ∧ Intrinsic312 M ∧ (nzRows M).card = k) ∧
      (∀ i : Fin r, i.val < j.val → ∃ c : Fin k, M i c ≠ 0) ∧
      (∀ c : Fin k, M ⟨j.val, by omega⟩ c = 0) := by
    intro j T B
    set M := stackMat j T.val B.val
    have hT_all_nz : ∀ i : Fin j.val, ∃ c : Fin k, T.val i c ≠ 0 := by
      have hcard := T.prop.2.2
      have huniv : nzRows T.val = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_fin])
      intro i; exact mem_nzRows.mp (by rw [huniv]; exact Finset.mem_univ i)
    have hB_zero_col : ∀ c : Fin k, c ∉ zeroCols T.val → ∀ i : Fin (r - j.val - 1), B.val i c = 0 := by
      intro c hc i
      have hsum0 : ∑ r : Fin (r - j.val - 1), B.val r c = 0 := by
        rcases rect_col_sum_mem B.prop.1 c with h0 | h1
        · exact h0
        · exfalso; apply hc; rw [← B.prop.2.2.1, mem_oneCols]; exact h1
      rcases B.prop.2.1 i c with h0 | h1
      · exact h0
      · exfalso
        have hge1 : 1 ≤ ∑ r : Fin (r - j.val - 1), B.val r c := by
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r => B.val r c)
            (Finset.subset_univ ({i} : Finset (Fin (r - j.val - 1))))
            (fun r _ _ => by rcases B.prop.2.1 r c with h | h <;> omega)
          simpa [h1] using hle
        omega
    have hM_psum : ∀ c : Fin k, ∀ m : ℕ, m ≤ r →
        (∑ i : Fin r, if i.val < m then M i c else 0) =
        if m ≤ j.val then psum (fun i => T.val i c) m
        else (∑ i : Fin j.val, T.val i c) + psum (fun i => B.val i c) (m - j.val - 1) := by
      intro c m hm
      by_cases hmj : m ≤ j.val
      · rw [if_pos hmj]; unfold psum
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        symm
        apply Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩)
        · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
        · intro i1 _ i2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro i hi; rw [Finset.mem_filter] at hi
          exact ⟨⟨i.val, lt_of_lt_of_le hi.2 hmj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩
        · intro i _; simp [M, stackMat, i.isLt]
      · rw [if_neg hmj]; unfold psum
        have hsplit_sum : (∑ i : Fin r, if i.val < m then M i c else 0) =
            (∑ i : Fin r, if i.val < j.val then M i c else 0) +
            (∑ i : Fin r, if j.val < i.val ∧ i.val < m then M i c else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _
          by_cases h1 : i.val < j.val
          · have h2 : i.val < m := by omega
            have h3 : ¬ j.val < i.val := by omega
            simp [h1, h2, h3]
          · by_cases h2 : i.val = j.val
            · have h3 : ¬ (j.val < i.val ∧ i.val < m) := by omega
              have hM0 : M i c = 0 := by simp [M, stackMat, h2]
              rw [hM0]; simp [h1, h3]
            · have h3 : j.val < i.val := by omega
              by_cases him : i.val < m <;> simp [h1, h3, him]
        rw [hsplit_sum]
        congr 1
        · rw [← Finset.sum_filter]
          symm
          apply Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩)
          · intro i _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, i.isLt⟩
          · intro i1 _ i2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro i hi; rw [Finset.mem_filter] at hi; exact ⟨⟨i.val, hi.2⟩, Finset.mem_univ _, rfl⟩
          · intro i _; simp [M, stackMat, i.isLt]
        · rw [← Finset.sum_filter, ← Finset.sum_filter]
          symm
          apply Finset.sum_bij (fun i _ => ⟨j.val + 1 + i.val, by omega⟩)
          · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
          · intro i1 _ i2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
          · intro i hi; rw [Finset.mem_filter] at hi
            exact ⟨⟨i.val - j.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
              Fin.ext (by dsimp; omega)⟩
          · intro i _
            have h1 : ¬ j.val + 1 + i.val < j.val := by omega
            have h2 : ¬ j.val + 1 + i.val = j.val := by omega
            simp only [M, stackMat, h1, h2, ↓reduceDIte]
            exact congrArg (fun x => B.val x c) (Fin.ext (by dsimp; omega))
    have hM_col_sum : ∀ c : Fin k, ∑ i : Fin r, M i c = 1 := by
      intro c
      have h1 := hM_psum c r (le_refl r)
      have hrj : ¬ r ≤ j.val := by omega
      rw [if_neg hrj, psum_full] at h1
      have hfull : (∑ i : Fin r, M i c) = ∑ i : Fin r, if i.val < r then M i c else 0 := by
        apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
      rw [hfull, h1]
      rcases rect_col_sum_mem T.prop.1 c with h0 | h1T
      · have hB1 : ∑ i : Fin (r - j.val - 1), B.val i c = 1 := by
          rw [← mem_oneCols, B.prop.2.2.1, mem_zeroCols]; exact h0
        omega
      · have hc_not : c ∉ zeroCols T.val := by rw [mem_zeroCols]; omega
        have hB0 : ∑ i : Fin (r - j.val - 1), B.val i c = 0 := by
          simp [hB_zero_col c hc_not]
        omega
    have hM_rect : IsRectangle M := by
      refine ⟨fun i => ?_, fun c m hm => ?_⟩
      · by_cases h1 : i.val < j.val
        · have heq : M i = T.val ⟨i.val, h1⟩ := by funext c; simp [M, stackMat, h1]
          rw [heq]; exact T.prop.1.1 _
        · by_cases h2 : i.val = j.val
          · have heq : ∀ c, M i c = 0 := fun c => by simp [M, stackMat, h2]
            exact ⟨fun m _ => by simp [heq], Or.inl heq⟩
          · have heq : M i = B.val ⟨i.val - j.val - 1, by omega⟩ := by
              funext c; simp [M, stackMat, h1, h2]
            rw [heq]; exact B.prop.1.1 _
      · rw [hM_psum c m hm]
        split_ifs with hmj
        · exact T.prop.1.2 c m hmj
        · rcases rect_col_sum_mem T.prop.1 c with h0 | h1T
          · rw [h0, zero_add]; exact B.prop.1.2 c (m - j.val - 1) (by omega)
          · have hc_not : c ∉ zeroCols T.val := by rw [mem_zeroCols]; omega
            have hB0 : psum (fun i => B.val i c) (m - j.val - 1) = 0 := by
              unfold psum; simp [hB_zero_col c hc_not]
            rw [h1T, hB0, add_zero]; simp
    have hM_nz : (nzRows M).card = k := by
      rw [rect_nonzero_rows_eq_sum_one_cols hM_rect]
      have huniv : oneCols M = Finset.univ := by
        ext c; simp [mem_oneCols, hM_col_sum]
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    have hM_above : ∀ i : Fin r, i.val < j.val → ∃ c : Fin k, M i c ≠ 0 := by
      intro i hi
      rcases hT_all_nz ⟨i.val, hi⟩ with ⟨c, hc⟩
      exact ⟨c, by simpa [M, stackMat, hi] using hc⟩
    have hM_rowj : ∀ c : Fin k, M ⟨j.val, by omega⟩ c = 0 := by
      intro c; simp [M, stackMat]
    have hM_int : Intrinsic312 M := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a b c x y z hab hbc hxy hyz ⟨haz, hbx, hcy⟩
        have ha_ne : a.val ≠ j.val := by intro h; have : a = ⟨j.val, by omega⟩ := Fin.ext h; rw [this, hM_rowj] at haz; omega
        have hb_ne : b.val ≠ j.val := by intro h; have : b = ⟨j.val, by omega⟩ := Fin.ext h; rw [this, hM_rowj] at hbx; omega
        have hc_ne : c.val ≠ j.val := by intro h; have : c = ⟨j.val, by omega⟩ := Fin.ext h; rw [this, hM_rowj] at hcy; omega
        by_cases hcj : c.val < j.val
        · have hbj : b.val < j.val := lt_trans hbc hcj
          have haj : a.val < j.val := lt_trans hab hbj
          simp only [M, stackMat, haj, hbj, hcj, ↓reduceDIte] at haz hbx hcy
          exact T.prop.2.1.real312 ⟨a.val, haj⟩ ⟨b.val, hbj⟩ ⟨c.val, hcj⟩ x y z hab hbc hxy hyz ⟨haz, hbx, hcy⟩
        · by_cases hbj : b.val < j.val
          · have haj : a.val < j.val := lt_trans hab hbj
            simp only [M, stackMat, haj, hbj, hcj, hc_ne, ↓reduceDIte] at haz hbx hcy
            have hy_zero : ∑ i : Fin j.val, T.val i y = 0 := by
              rw [← mem_zeroCols, ← B.prop.2.2.1, mem_oneCols]
              rcases rect_col_sum_mem B.prop.1 y with h0 | h1
              · exfalso
                have hge1 : 1 ≤ ∑ i : Fin (r - j.val - 1), B.val i y := by
                  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => B.val i y)
                    (Finset.subset_univ ({⟨c.val - j.val - 1, by omega⟩} : Finset (Fin (r - j.val - 1))))
                    (fun i _ _ => by rcases B.prop.2.1 i y with h | h <;> omega)
                  simpa [hcy] using hle
                omega
              · exact h1
            exact T.prop.2.1.zeroCol312 ⟨a.val, haj⟩ ⟨b.val, hbj⟩ x y z hy_zero hab hxy hyz ⟨haz, hbx⟩
          · simp only [M, stackMat, hbj, hb_ne, hcj, hc_ne, ↓reduceDIte] at hbx hcy
            exact B.prop.2.2.2 ⟨b.val - j.val - 1, by omega⟩ ⟨c.val - j.val - 1, by omega⟩ x y
              (by change b.val - j.val - 1 < c.val - j.val - 1; have : b.val < c.val := hbc; omega)
              hxy ⟨hbx, hcy⟩
      · intro a b c x y ha0 hab hbc hxy ⟨hbx, hcy⟩
        have haj : ¬ a.val < j.val := fun hlt => by
          rcases hM_above a hlt with ⟨c', hc'⟩; exact hc' (ha0 c')
        have hbj : ¬ b.val < j.val := by have : a.val < b.val := hab; omega
        have hb_ne : b.val ≠ j.val := by have : a.val < b.val := hab; omega
        have hcj : ¬ c.val < j.val := by have : a.val < b.val := hab; have : b.val < c.val := hbc; omega
        have hc_ne : c.val ≠ j.val := by have : a.val < b.val := hab; have : b.val < c.val := hbc; omega
        simp only [M, stackMat, hbj, hb_ne, hcj, hc_ne, ↓reduceDIte] at hbx hcy
        exact B.prop.2.2.2 ⟨b.val - j.val - 1, by omega⟩ ⟨c.val - j.val - 1, by omega⟩ x y
          (by change b.val - j.val - 1 < c.val - j.val - 1; have : b.val < c.val := hbc; omega)
          hxy ⟨hbx, hcy⟩
      · intro _ _ _ y _ hy0; rw [hM_col_sum y] at hy0; omega
      · intro _ _ _ y _ hy0; rw [hM_col_sum y] at hy0; omega
    exact ⟨⟨hM_rect, hM_int, hM_nz⟩, hM_above, hM_rowj⟩
  have hEq : ASR r k k ≃ Σ (j : Fin (k + 1)), Σ (T : ASR j.val k j.val),
      DecUnitMat (r - j.val - 1) k (zeroCols T.val) :=
    { toFun := fun M =>
        ⟨firstEmpty M, ⟨topMat (firstEmpty M) M.val, (hsplit M).1⟩,
          ⟨botMat (firstEmpty M) M.val, (hsplit M).2⟩⟩
      invFun := fun ⟨j, T, B⟩ => ⟨stackMat j T.val B.val, (hstack j T B).1⟩
      left_inv := fun M => by
        apply Subtype.ext; ext i c
        set j := firstEmpty M
        change stackMat j (topMat j M.val) (botMat j M.val) i c = M.val i c
        dsimp only [stackMat, topMat, botMat]
        split_ifs with h1 h2
        · rfl
        · have he : i = (emptyRows M.val).min' (hfirst_ex M) := Fin.ext h2
          rw [he, (mem_emptyRows.mp (Finset.min'_mem (emptyRows M.val) (hfirst_ex M)) c).symm]
        · exact congrArg (fun x => M.val x c) (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨j, T, B⟩ => by
        set M : ASR r k k := ⟨stackMat j T.val B.val, (hstack j T B).1⟩
        have hfe : firstEmpty M = j := by
          apply Fin.ext
          change ((emptyRows M.val).min' (hfirst_ex M)).val = j.val
          have hj_mem : (⟨j.val, by omega⟩ : Fin r) ∈ emptyRows M.val :=
            mem_emptyRows.mpr (hstack j T B).2.2
          have hle : ((emptyRows M.val).min' (hfirst_ex M)).val ≤ j.val :=
            Finset.min'_le _ _ hj_mem
          have hge : j.val ≤ ((emptyRows M.val).min' (hfirst_ex M)).val := by
            by_contra hlt; push Not at hlt
            have hempty := mem_emptyRows.mp (Finset.min'_mem (emptyRows M.val) (hfirst_ex M))
            rcases (hstack j T B).2.1 _ hlt with ⟨c, hc⟩
            exact hc (hempty c)
          omega
        have hsigma_eq : ∀ (j1 j2 : Fin (k + 1)) (h : j1 = j2)
            (T1 : ASR j1.val k j1.val) (T2 : ASR j2.val k j2.val)
            (B1 : DecUnitMat (r - j1.val - 1) k (zeroCols T1.val))
            (B2 : DecUnitMat (r - j2.val - 1) k (zeroCols T2.val)),
            (∀ i c (hi1 : i < j1.val) (hi2 : i < j2.val), T1.val ⟨i, hi1⟩ c = T2.val ⟨i, hi2⟩ c) →
            (∀ i c (hi1 : i < r - j1.val - 1) (hi2 : i < r - j2.val - 1),
              B1.val ⟨i, hi1⟩ c = B2.val ⟨i, hi2⟩ c) →
            (⟨j1, T1, B1⟩ : Σ j : Fin (k + 1), Σ T : ASR j.val k j.val,
              DecUnitMat (r - j.val - 1) k (zeroCols T.val)) = ⟨j2, T2, B2⟩ := by
          rintro j0 _ rfl T1 T2 B1 B2 hT hB
          have hTeq : T1 = T2 := Subtype.ext (by ext i c; exact hT i.val c i.isLt i.isLt)
          subst hTeq
          have hBeq : B1 = B2 := Subtype.ext (by ext i c; exact hB i.val c i.isLt i.isLt)
          subst hBeq; rfl
        apply hsigma_eq (firstEmpty M) j hfe _ T _ B
        · intro i c hi1 hi2
          change stackMat j T.val B.val ⟨i, by omega⟩ c = T.val ⟨i, hi2⟩ c
          simp [stackMat, hi2]
        · intro i c hi1 hi2
          change stackMat j T.val B.val ⟨(firstEmpty M).val + 1 + i, by omega⟩ c = B.val ⟨i, hi2⟩ c
          have hfev : (firstEmpty M).val = j.val := congrArg Fin.val hfe
          have h1 : ¬ (firstEmpty M).val + 1 + i < j.val := by omega
          have h2 : ¬ (firstEmpty M).val + 1 + i = j.val := by omega
          simp only [stackMat, h1, h2, ↓reduceDIte]
          exact congrArg (fun x => B.val x c) (Fin.ext (by dsimp; omega)) }
  have hfin_inner : ∀ i : Fin (k + 1),
      Finite (Σ T : ASR i.val k i.val, DecUnitMat (r - i.val - 1) k (zeroCols T.val)) := fun i => by
    let _ := Fintype.ofFinite (ASR i.val k i.val)
    let _ : ∀ T : ASR i.val k i.val, Fintype (DecUnitMat (r - i.val - 1) k (zeroCols T.val)) :=
      fun T => Fintype.ofFinite _
    exact Finite.of_fintype _
  rw [Nat.card_congr hEq, @nat_card_sigma_fin _ _ hfin_inner]
  rw [Fin.sum_univ_eq_sum_range
    (fun j => Nat.card (Σ T : ASR j k j, DecUnitMat (r - j - 1) k (zeroCols T.val))) (k + 1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j < k + 1 := Finset.mem_range.mp hj
  rw [nat_card_sigma_of_const (c := (r - j - 1).choose (k - j))]
  · rw [countRectangles_eq_card_ASR]
  · intro T
    rw [card_decreasing_unit_rows]
    have hzc : (zeroCols T.val).card = k - j := by
      have h := rect_zero_cols_card T.prop.1
      rw [T.prop.2.2] at h; omega
    rw [hzc]

/-! ### Section 5: First-column decomposition (`count_diag`, `count_prop42`, `count_thm44`) -/

lemma sum_lt_split_zero {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℤ) {t : ℕ} (ht : 1 ≤ t) :
    (∑ j : Fin n, if j.val < t then f j else 0) =
      f ⟨0, by omega⟩ + ∑ j : Fin n, if 0 < j.val ∧ j.val < t then f j else 0 := by
  have hrew : (∑ j : Fin n, if j.val < t then f j else 0) =
      (∑ j : Fin n, if j = ⟨0, by omega⟩ then f j else 0) +
      (∑ j : Fin n, if 0 < j.val ∧ j.val < t then f j else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    by_cases hj0 : j.val = 0
    · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
      have hlt : j.val < t := by omega
      have hng : ¬ (0 < j.val ∧ j.val < t) := by omega
      rw [if_pos hlt, if_pos hjeq, if_neg hng, add_zero]
    · have hne : j ≠ ⟨0, by omega⟩ := fun h => hj0 (congrArg Fin.val h)
      have hpos : 0 < j.val := by omega
      rw [if_neg hne, zero_add]
      by_cases hlt : j.val < t
      · rw [if_pos hlt, if_pos ⟨hpos, hlt⟩]
      · rw [if_neg hlt, if_neg (fun h => hlt h.2)]
  rw [hrew]; simp

lemma sum_lt_split_at {n m t : ℕ} (hm : m < n) (hmt : m < t) (f : Fin n → ℤ) :
    (∑ j : Fin n, if j.val < t then f j else 0) =
      (∑ j : Fin n, if j.val < m then f j else 0) + f ⟨m, hm⟩ +
      (∑ j : Fin n, if m < j.val ∧ j.val < t then f j else 0) := by
  have hrew : (∑ j : Fin n, if j.val < t then f j else 0) =
      (∑ j : Fin n, if j.val < m then f j else 0) +
      (∑ j : Fin n, if j = ⟨m, hm⟩ then f j else 0) +
      (∑ j : Fin n, if m < j.val ∧ j.val < t then f j else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    by_cases hjm : j.val < m
    · have hlt : j.val < t := by omega
      have hne : j ≠ ⟨m, hm⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hng : ¬ (m < j.val ∧ j.val < t) := by omega
      rw [if_pos hlt, if_pos hjm, if_neg hne, if_neg hng]; ring
    · by_cases heq : j.val = m
      · have hjeq : j = ⟨m, hm⟩ := Fin.ext heq
        have hlt : j.val < t := by omega
        have hng : ¬ (m < j.val ∧ j.val < t) := by omega
        rw [if_pos hlt, if_neg hjm, if_pos hjeq, if_neg hng]; ring
      · have hne : j ≠ ⟨m, hm⟩ := fun h => heq (congrArg Fin.val h)
        have hgt : m < j.val := by omega
        rw [if_neg hjm, if_neg hne, zero_add, zero_add]
        by_cases hlt : j.val < t
        · rw [if_pos hlt, if_pos ⟨hgt, hlt⟩]
        · rw [if_neg hlt, if_neg (fun h => hlt h.2)]
  rw [hrew]; simp

lemma card_col0_zero {r k d : ℕ} (hk : 1 ≤ k) :
    Nat.card {M : ASR r k d // ∀ i : Fin r, M.val i ⟨0, by omega⟩ = 0} =
      countRectangles r (k - 1) d := by
  rw [countRectangles_eq_card_ASR]
  let dropCol0 : Matrix (Fin r) (Fin k) ℤ → Matrix (Fin r) (Fin (k - 1)) ℤ :=
    fun M i j => M i ⟨j.val + 1, by omega⟩
  let addCol0 : Matrix (Fin r) (Fin (k - 1)) ℤ → Matrix (Fin r) (Fin k) ℤ :=
    fun M i j => if hj : j.val = 0 then 0 else M i ⟨j.val - 1, by omega⟩
  have hdrop : ∀ M : {M : ASR r k d // ∀ i : Fin r, M.val i ⟨0, by omega⟩ = 0},
      IsRectangle (dropCol0 M.val.val) ∧ Intrinsic312 (dropCol0 M.val.val) ∧
      (nzRows (dropCol0 M.val.val)).card = d := by
    intro ⟨M, hM0⟩
    have hrow_psum : ∀ i : Fin r, ∀ m : ℕ, m ≤ k - 1 →
        (∑ j : Fin (k - 1), if j.val < m then dropCol0 M.val i j else 0) =
        psum (M.val i) (m + 1) := by
      intro i m hm; unfold psum
      have h0 : (∑ j : Fin k, if j.val < m + 1 then M.val i j else 0) =
          ∑ j : Fin k, if 0 < j.val ∧ j.val < m + 1 then M.val i j else 0 := by
        apply Finset.sum_congr rfl; intro j _
        by_cases hj0 : j.val = 0
        · have heq : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [heq, hM0 i]; split_ifs <;> rfl
        · have hpos : 0 < j.val := by omega
          simp [hpos]
      rw [h0, ← Finset.sum_filter, ← Finset.sum_filter]
      apply Finset.sum_bij (fun j _ => ⟨j.val + 1, by omega⟩)
      · intro j hj; rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
      · intro j1 _ j2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro j hj; rw [Finset.mem_filter] at hj
        exact ⟨⟨j.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩
      · intro _ _; rfl
    have hrow_sum : ∀ i : Fin r, (∑ j : Fin (k - 1), dropCol0 M.val i j) = ∑ j : Fin k, M.val i j := by
      intro i
      have h1 := hrow_psum i (k - 1) (le_refl _)
      rw [show k - 1 + 1 = k by omega, psum_full] at h1
      simpa [Fin.is_lt] using h1
    have hrect : IsRectangle (dropCol0 M.val) := by
      refine ⟨fun i => ⟨fun m hm => ?_, ?_⟩, fun j => M.prop.1.2 ⟨j.val + 1, by omega⟩⟩
      · rw [hrow_psum i m hm]; exact (M.prop.1.1 i).1 (m + 1) (by omega)
      · rcases (M.prop.1.1 i).2 with hall | h1
        · left; intro j; exact hall ⟨j.val + 1, by omega⟩
        · right; rw [hrow_sum i, h1]
    have hrow_empty : ∀ i : Fin r, (∀ j : Fin (k - 1), dropCol0 M.val i j = 0) ↔ ∀ j : Fin k, M.val i j = 0 := by
      intro i; constructor
      · intro h j; by_cases hj0 : j.val = 0
        · have heq : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [heq, hM0 i]
        · have h1 := h ⟨j.val - 1, by omega⟩
          simpa [dropCol0, show j.val - 1 + 1 = j.val by omega] using h1
      · intro h j; exact h ⟨j.val + 1, by omega⟩
    have hint : Intrinsic312 (dropCol0 M.val) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a b c x y z hab hbc hxy hyz ⟨h1, h2, h3⟩
        exact M.prop.2.1.real312 a b c ⟨x.val + 1, by omega⟩ ⟨y.val + 1, by omega⟩ ⟨z.val + 1, by omega⟩
          hab hbc (Nat.add_lt_add_right hxy 1) (Nat.add_lt_add_right hyz 1) ⟨h1, h2, h3⟩
      · intro a b c x y ha0 hab hbc hxy ⟨h1, h2⟩
        exact M.prop.2.1.emptyRow312 a b c ⟨x.val + 1, by omega⟩ ⟨y.val + 1, by omega⟩
          ((hrow_empty a).mp ha0) hab hbc (Nat.add_lt_add_right hxy 1) ⟨h1, h2⟩
      · intro a b x y z hy0 hab hxy hyz ⟨h1, h2⟩
        exact M.prop.2.1.zeroCol312 a b ⟨x.val + 1, by omega⟩ ⟨y.val + 1, by omega⟩ ⟨z.val + 1, by omega⟩
          hy0 hab (Nat.add_lt_add_right hxy 1) (Nat.add_lt_add_right hyz 1) ⟨h1, h2⟩
      · intro a b x y ha0 hy0 hab hxy h1
        exact M.prop.2.1.emptyZero312 a b ⟨x.val + 1, by omega⟩ ⟨y.val + 1, by omega⟩
          ((hrow_empty a).mp ha0) hy0 hab (Nat.add_lt_add_right hxy 1) h1
    have hcard : (nzRows (dropCol0 M.val)).card = d := by
      have heq : nzRows (dropCol0 M.val) = nzRows M.val := by
        ext i; simp only [mem_nzRows]; constructor
        · rintro ⟨j, hj⟩; exact ⟨⟨j.val + 1, by omega⟩, hj⟩
        · rintro ⟨j, hj⟩
          have hj0 : j.val ≠ 0 := by intro h0; have : j = ⟨0, by omega⟩ := Fin.ext h0; rw [this, hM0 i] at hj; exact hj rfl
          refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
          simpa [dropCol0, show j.val - 1 + 1 = j.val by omega] using hj
      rw [heq, M.prop.2.2]
    exact ⟨hrect, hint, hcard⟩
  have hadd : ∀ M : ASR r (k - 1) d,
      IsRectangle (addCol0 M.val) ∧ Intrinsic312 (addCol0 M.val) ∧
      (nzRows (addCol0 M.val)).card = d ∧ ∀ i : Fin r, addCol0 M.val i ⟨0, by omega⟩ = 0 := by
    intro M
    have h0col : ∀ i : Fin r, addCol0 M.val i ⟨0, by omega⟩ = 0 := fun i => by simp [addCol0]
    have hrow_psum : ∀ i : Fin r, ∀ m : ℕ, m ≤ k →
        (∑ j : Fin k, if j.val < m then addCol0 M.val i j else 0) =
        if m = 0 then 0 else psum (M.val i) (m - 1) := by
      intro i m hm
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [if_neg hm0]; unfold psum
        have hpos : (∑ j : Fin k, if j.val < m then addCol0 M.val i j else 0) =
            ∑ j : Fin k, if 0 < j.val ∧ j.val < m then addCol0 M.val i j else 0 := by
          apply Finset.sum_congr rfl; intro j _
          by_cases hj0 : j.val = 0
          · have heq : j = ⟨0, by omega⟩ := Fin.ext hj0
            rw [heq, h0col i]; split_ifs <;> rfl
          · have hgt : 0 < j.val := by omega
            simp [hgt]
        rw [hpos, ← Finset.sum_filter, ← Finset.sum_filter]
        symm
        apply Finset.sum_bij (fun j _ => ⟨j.val + 1, by omega⟩)
        · intro j hj; rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
        · intro j1 _ j2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro j hj; rw [Finset.mem_filter] at hj
          exact ⟨⟨j.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩
        · intro j _; simp [addCol0]
    have hrow_sum : ∀ i : Fin r, (∑ j : Fin k, addCol0 M.val i j) = ∑ j : Fin (k - 1), M.val i j := by
      intro i
      have h1 := hrow_psum i k (le_refl _)
      have hk0 : k ≠ 0 := by omega
      rw [if_neg hk0, psum_full] at h1
      simpa [Fin.is_lt] using h1
    have hrect : IsRectangle (addCol0 M.val) := by
      refine ⟨fun i => ⟨fun m hm => ?_, ?_⟩, fun j => ?_⟩
      · rw [hrow_psum i m hm]; split_ifs with hm0
        · simp
        · exact (M.prop.1.1 i).1 (m - 1) (by omega)
      · rcases (M.prop.1.1 i).2 with hall | h1
        · left; intro j; dsimp only [addCol0]; split_ifs; rfl; exact hall _
        · right; rw [hrow_sum i, h1]
      · by_cases hj0 : j.val = 0
        · have heq : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [heq]; intro m _; simp [h0col]
        · have hceq : (fun i => addCol0 M.val i j) = fun i => M.val i ⟨j.val - 1, by omega⟩ := by
            funext i; simp [addCol0, hj0]
          rw [hceq]; exact M.prop.1.2 _
    have hpos_of_one : ∀ (i : Fin r) (j : Fin k), addCol0 M.val i j = 1 → j.val ≠ 0 := by
      intro i j h1 h0; simp [addCol0, h0] at h1
    have hrow_empty : ∀ a : Fin r, (∀ j : Fin k, addCol0 M.val a j = 0) →
        ∀ j : Fin (k - 1), M.val a j = 0 := by
      intro a ha j; have := ha ⟨j.val + 1, by omega⟩; simpa [addCol0] using this
    have hint : Intrinsic312 (addCol0 M.val) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a b c x y z hab hbc hxy hyz ⟨haz, hbx, hcy⟩
        have hx0 := hpos_of_one b x hbx
        have hy0 : y.val ≠ 0 := by have : x.val < y.val := hxy; omega
        have hz0 : z.val ≠ 0 := by have : x.val < y.val := hxy; have : y.val < z.val := hyz; omega
        simp only [addCol0, hx0, hy0, hz0, ↓reduceDIte] at haz hbx hcy
        exact M.prop.2.1.real312 a b c ⟨x.val - 1, by omega⟩ ⟨y.val - 1, by omega⟩ ⟨z.val - 1, by omega⟩
          hab hbc (by change x.val - 1 < y.val - 1; have : x.val < y.val := hxy; omega)
          (by change y.val - 1 < z.val - 1; have : y.val < z.val := hyz; omega) ⟨haz, hbx, hcy⟩
      · intro a b c x y ha0 hab hbc hxy ⟨hbx, hcy⟩
        have hx0 := hpos_of_one b x hbx
        have hy0 : y.val ≠ 0 := by have : x.val < y.val := hxy; omega
        simp only [addCol0, hx0, hy0, ↓reduceDIte] at hbx hcy
        exact M.prop.2.1.emptyRow312 a b c ⟨x.val - 1, by omega⟩ ⟨y.val - 1, by omega⟩
          (hrow_empty a ha0) hab hbc (by change x.val - 1 < y.val - 1; have : x.val < y.val := hxy; omega)
          ⟨hbx, hcy⟩
      · intro a b x y z hy0 hab hxy hyz ⟨haz, hbx⟩
        have hx0 := hpos_of_one b x hbx
        have hy_ne : y.val ≠ 0 := by have : x.val < y.val := hxy; omega
        have hz_ne : z.val ≠ 0 := by have : x.val < y.val := hxy; have : y.val < z.val := hyz; omega
        simp only [addCol0, hx0, hy_ne, hz_ne, ↓reduceDIte] at haz hbx hy0
        exact M.prop.2.1.zeroCol312 a b ⟨x.val - 1, by omega⟩ ⟨y.val - 1, by omega⟩ ⟨z.val - 1, by omega⟩
          hy0 hab (by change x.val - 1 < y.val - 1; have : x.val < y.val := hxy; omega)
          (by change y.val - 1 < z.val - 1; have : y.val < z.val := hyz; omega) ⟨haz, hbx⟩
      · intro a b x y ha0 hy0 hab hxy hbx
        have hx0 := hpos_of_one b x hbx
        have hy_ne : y.val ≠ 0 := by have : x.val < y.val := hxy; omega
        simp only [addCol0, hx0, hy_ne, ↓reduceDIte] at hbx hy0
        exact M.prop.2.1.emptyZero312 a b ⟨x.val - 1, by omega⟩ ⟨y.val - 1, by omega⟩
          (hrow_empty a ha0) hy0 hab (by change x.val - 1 < y.val - 1; have : x.val < y.val := hxy; omega) hbx
    have hcard : (nzRows (addCol0 M.val)).card = d := by
      have heq : nzRows (addCol0 M.val) = nzRows M.val := by
        ext i; simp only [mem_nzRows]; constructor
        · rintro ⟨j, hj⟩
          dsimp only [addCol0] at hj; split_ifs at hj with hj0
          · exact absurd rfl hj
          · exact ⟨⟨j.val - 1, by omega⟩, hj⟩
        · rintro ⟨j, hj⟩; exact ⟨⟨j.val + 1, by omega⟩, by simpa [addCol0] using hj⟩
      rw [heq, M.prop.2.2]
    exact ⟨hrect, hint, hcard, h0col⟩
  have hEq : {M : ASR r k d // ∀ i : Fin r, M.val i ⟨0, by omega⟩ = 0} ≃ ASR r (k - 1) d :=
    { toFun := fun M => ⟨dropCol0 M.val.val, hdrop M⟩
      invFun := fun M => ⟨⟨addCol0 M.val, (hadd M).1, (hadd M).2.1, (hadd M).2.2.1⟩, (hadd M).2.2.2⟩
      left_inv := fun ⟨M, hM0⟩ => by
        apply Subtype.ext; apply Subtype.ext; ext i j
        change addCol0 (dropCol0 M.val) i j = M.val i j
        dsimp only [addCol0, dropCol0]; split_ifs with hj0
        · have heq : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [heq, hM0 i]
        · exact congrArg (fun x => M.val i x) (Fin.ext (by dsimp; omega))
      right_inv := fun M => by
        apply Subtype.ext; ext i j
        change dropCol0 (addCol0 M.val) i j = M.val i j
        simp [dropCol0, addCol0] }
  rw [Nat.card_congr hEq]

lemma rect_col0_unique_one {r k : ℕ} {M : Matrix (Fin r) (Fin k) ℤ} (hM : IsRectangle M)
    (hk : 1 ≤ k) {m : Fin r} (hm : M m ⟨0, by omega⟩ = 1) :
    ∀ i : Fin r, i ≠ m → M i ⟨0, by omega⟩ = 0 := by
  have h01 : ∀ i : Fin r, M i ⟨0, by omega⟩ = 0 ∨ M i ⟨0, by omega⟩ = 1 := fun i =>
    alt_no_neg_at_zero (hM.1 i).1 ⟨0, by omega⟩ rfl
  have hsum1 : ∑ i : Fin r, M i ⟨0, by omega⟩ = 1 := by
    rcases rect_col_sum_mem hM ⟨0, by omega⟩ with h0 | h1
    · exfalso
      have hge1 : 1 ≤ ∑ i : Fin r, M i ⟨0, by omega⟩ := by
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => M i ⟨0, by omega⟩)
          (Finset.subset_univ ({m} : Finset (Fin r)))
          (fun i _ _ => by rcases h01 i with h | h <;> omega)
        simpa [hm] using hle
      omega
    · exact h1
  have huniq := sum_eq_one_unique_of_zero_one h01 hsum1
  intro i hi
  rcases h01 i with h0 | h1
  · exact h0
  · exact absurd (huniq.unique h1 hm) hi

lemma rect_row0_unique_one {r k : ℕ} {M : Matrix (Fin r) (Fin k) ℤ} (hM : IsRectangle M)
    (hr : 1 ≤ r) {p : Fin k} (hp : M ⟨0, by omega⟩ p = 1) :
    ∀ j : Fin k, j ≠ p → M ⟨0, by omega⟩ j = 0 := by
  have h01 : ∀ j : Fin k, M ⟨0, by omega⟩ j = 0 ∨ M ⟨0, by omega⟩ j = 1 := fun j =>
    alt_no_neg_at_zero (hM.2 j) ⟨0, by omega⟩ rfl
  have hsum1 : ∑ j : Fin k, M ⟨0, by omega⟩ j = 1 := rect_row_sum_eq_one hM ⟨p, by omega⟩
  have huniq := sum_eq_one_unique_of_zero_one h01 hsum1
  intro j hj
  rcases h01 j with h0 | h1
  · exact h0
  · exact absurd (huniq.unique h1 hp) hj

lemma card_entry00_one {r k d : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    Nat.card {M : ASR r k d // M.val ⟨0, by omega⟩ ⟨0, by omega⟩ = 1} =
      countRectangles (r - 1) (k - 1) (d - 1) := by
  rw [countRectangles_eq_card_ASR]
  let drop00 : Matrix (Fin r) (Fin k) ℤ → Matrix (Fin (r - 1)) (Fin (k - 1)) ℤ :=
    fun M i j => M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
  let add00 : Matrix (Fin (r - 1)) (Fin (k - 1)) ℤ → Matrix (Fin r) (Fin k) ℤ :=
    fun M i j =>
      if hi : i.val = 0 then if j.val = 0 then 1 else 0
      else if hj : j.val = 0 then 0
      else M ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
  have hdrop : ∀ M : {M : ASR r k d // M.val ⟨0, by omega⟩ ⟨0, by omega⟩ = 1},
      IsRectangle (drop00 M.val.val) ∧ Intrinsic312 (drop00 M.val.val) ∧
      (nzRows (drop00 M.val.val)).card = d - 1 := by
    intro ⟨M, hM00⟩
    have hcol0 : ∀ i : Fin r, i.val ≠ 0 → M.val i ⟨0, by omega⟩ = 0 := fun i hi =>
      rect_col0_unique_one M.prop.1 hk hM00 i (fun h => hi (congrArg Fin.val h))
    have hrow0 : ∀ j : Fin k, j.val ≠ 0 → M.val ⟨0, by omega⟩ j = 0 := fun j hj =>
      rect_row0_unique_one M.prop.1 hr hM00 j (fun h => hj (congrArg Fin.val h))
    have hrow_psum : ∀ i : Fin (r - 1), ∀ m : ℕ, m ≤ k - 1 →
        (∑ j : Fin (k - 1), if j.val < m then drop00 M.val i j else 0) =
        psum (M.val ⟨i.val + 1, by omega⟩) (m + 1) := by
      intro i m hm; unfold psum
      have h0 : (∑ j : Fin k, if j.val < m + 1 then M.val ⟨i.val + 1, by omega⟩ j else 0) =
          ∑ j : Fin k, if 0 < j.val ∧ j.val < m + 1 then M.val ⟨i.val + 1, by omega⟩ j else 0 := by
        apply Finset.sum_congr rfl; intro j _
        by_cases hj0 : j.val = 0
        · have heq : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [heq, hcol0 _ (by dsimp; omega)]; split_ifs <;> rfl
        · have hpos : 0 < j.val := by omega
          simp [hpos]
      rw [h0, ← Finset.sum_filter, ← Finset.sum_filter]
      apply Finset.sum_bij (fun j _ => ⟨j.val + 1, by omega⟩)
      · intro j hj; rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
      · intro j1 _ j2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro j hj; rw [Finset.mem_filter] at hj
        exact ⟨⟨j.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩
      · intro _ _; rfl
    have hcol_psum : ∀ j : Fin (k - 1), ∀ m : ℕ, m ≤ r - 1 →
        (∑ i : Fin (r - 1), if i.val < m then drop00 M.val i j else 0) =
        psum (fun i => M.val i ⟨j.val + 1, by omega⟩) (m + 1) := by
      intro j m hm; unfold psum
      have h0 : (∑ i : Fin r, if i.val < m + 1 then M.val i ⟨j.val + 1, by omega⟩ else 0) =
          ∑ i : Fin r, if 0 < i.val ∧ i.val < m + 1 then M.val i ⟨j.val + 1, by omega⟩ else 0 := by
        apply Finset.sum_congr rfl; intro i _
        by_cases hi0 : i.val = 0
        · have heq : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [heq, hrow0 _ (by dsimp; omega)]; split_ifs <;> rfl
        · have hpos : 0 < i.val := by omega
          simp [hpos]
      rw [h0, ← Finset.sum_filter, ← Finset.sum_filter]
      apply Finset.sum_bij (fun i _ => ⟨i.val + 1, by omega⟩)
      · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
      · intro i1 _ i2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro i hi; rw [Finset.mem_filter] at hi
        exact ⟨⟨i.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩
      · intro _ _; rfl
    have hrow_sum : ∀ i : Fin (r - 1), (∑ j : Fin (k - 1), drop00 M.val i j) =
        ∑ j : Fin k, M.val ⟨i.val + 1, by omega⟩ j := by
      intro i
      have h1 := hrow_psum i (k - 1) (le_refl _)
      rw [show k - 1 + 1 = k by omega, psum_full] at h1
      simpa [Fin.is_lt] using h1
    have hcol_sum : ∀ j : Fin (k - 1), (∑ i : Fin (r - 1), drop00 M.val i j) =
        ∑ i : Fin r, M.val i ⟨j.val + 1, by omega⟩ := by
      intro j
      have h1 := hcol_psum j (r - 1) (le_refl _)
      rw [show r - 1 + 1 = r by omega, psum_full] at h1
      simpa [Fin.is_lt] using h1
    have hrect : IsRectangle (drop00 M.val) := by
      refine ⟨fun i => ⟨fun m hm => ?_, ?_⟩, fun j m hm => ?_⟩
      · rw [hrow_psum i m hm]; exact (M.prop.1.1 ⟨i.val + 1, by omega⟩).1 (m + 1) (by omega)
      · rcases (M.prop.1.1 ⟨i.val + 1, by omega⟩).2 with hall | h1
        · left; intro j; exact hall ⟨j.val + 1, by omega⟩
        · right; rw [hrow_sum i, h1]
      · rw [hcol_psum j m hm]; exact M.prop.1.2 ⟨j.val + 1, by omega⟩ (m + 1) (by omega)
    have hrow_empty : ∀ i : Fin (r - 1), (∀ j : Fin (k - 1), drop00 M.val i j = 0) →
        ∀ j : Fin k, M.val ⟨i.val + 1, by omega⟩ j = 0 := by
      intro i hi j; by_cases hj0 : j.val = 0
      · have heq : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [heq, hcol0 _ (by dsimp; omega)]
      · have h1 := hi ⟨j.val - 1, by omega⟩
        simpa [drop00, show j.val - 1 + 1 = j.val by omega] using h1
    have hint : Intrinsic312 (drop00 M.val) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a b c x y z hab hbc hxy hyz ⟨h1, h2, h3⟩
        exact M.prop.2.1.real312 ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩
          ⟨x.val + 1, by omega⟩ ⟨y.val + 1, by omega⟩ ⟨z.val + 1, by omega⟩
          (Nat.add_lt_add_right hab 1) (Nat.add_lt_add_right hbc 1)
          (Nat.add_lt_add_right hxy 1) (Nat.add_lt_add_right hyz 1) ⟨h1, h2, h3⟩
      · intro a b c x y ha0 hab hbc hxy ⟨h1, h2⟩
        exact M.prop.2.1.emptyRow312 ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩
          ⟨x.val + 1, by omega⟩ ⟨y.val + 1, by omega⟩ (hrow_empty a ha0)
          (Nat.add_lt_add_right hab 1) (Nat.add_lt_add_right hbc 1)
          (Nat.add_lt_add_right hxy 1) ⟨h1, h2⟩
      · intro a b x y z hy0 hab hxy hyz ⟨h1, h2⟩
        rw [hcol_sum] at hy0
        exact M.prop.2.1.zeroCol312 ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩
          ⟨x.val + 1, by omega⟩ ⟨y.val + 1, by omega⟩ ⟨z.val + 1, by omega⟩ hy0
          (Nat.add_lt_add_right hab 1) (Nat.add_lt_add_right hxy 1)
          (Nat.add_lt_add_right hyz 1) ⟨h1, h2⟩
      · intro a b x y ha0 hy0 hab hxy h1
        rw [hcol_sum] at hy0
        exact M.prop.2.1.emptyZero312 ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩
          ⟨x.val + 1, by omega⟩ ⟨y.val + 1, by omega⟩ (hrow_empty a ha0) hy0
          (Nat.add_lt_add_right hab 1) (Nat.add_lt_add_right hxy 1) h1
    have hcard : (nzRows (drop00 M.val)).card = d - 1 := by
      have h0mem : (⟨0, by omega⟩ : Fin r) ∈ nzRows M.val := mem_nzRows.mpr ⟨⟨0, by omega⟩, by omega⟩
      have hEq_nz : {i : Fin (r - 1) // i ∈ nzRows (drop00 M.val)} ≃
          {i : Fin r // i ∈ (nzRows M.val).erase ⟨0, by omega⟩} :=
        { toFun := fun ⟨i, hi⟩ => ⟨⟨i.val + 1, by omega⟩, Finset.mem_erase.mpr
            ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
              by rcases mem_nzRows.mp hi with ⟨j, hj⟩; exact mem_nzRows.mpr ⟨⟨j.val + 1, by omega⟩, hj⟩⟩⟩
          invFun := fun ⟨i, hi⟩ => by
            have hi0 : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
            rcases mem_nzRows.mp (Finset.mem_erase.mp hi).2 with ⟨j, hj⟩
            have hj0 : j.val ≠ 0 := fun h0 => by
              have : j = ⟨0, by omega⟩ := Fin.ext h0; rw [this, hcol0 i hi0] at hj; exact hj rfl
            refine mem_nzRows.mpr ⟨⟨j.val - 1, by omega⟩, ?_⟩
            simpa [drop00, show i.val - 1 + 1 = i.val by omega, show j.val - 1 + 1 = j.val by omega] using hj
          left_inv := fun _ => by apply Subtype.ext; apply Fin.ext; simp
          right_inv := fun ⟨i, hi⟩ => by
            have hi0 : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            apply Subtype.ext; apply Fin.ext; dsimp; omega }
      rw [← Fintype.card_coe, Fintype.card_congr hEq_nz, Fintype.card_coe,
          Finset.card_erase_of_mem h0mem, M.prop.2.2]
    exact ⟨hrect, hint, hcard⟩
  have hadd : ∀ M : ASR (r - 1) (k - 1) (d - 1),
      IsRectangle (add00 M.val) ∧ Intrinsic312 (add00 M.val) ∧
      (nzRows (add00 M.val)).card = d ∧ add00 M.val ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
    intro M
    have h00 : add00 M.val ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by simp [add00]
    have hrow_psum : ∀ (i : Fin r) (hi0 : i.val ≠ 0) (m : ℕ), m ≤ k →
        (∑ j : Fin k, if j.val < m then add00 M.val i j else 0) =
        if m = 0 then 0 else psum (M.val ⟨i.val - 1, by omega⟩) (m - 1) := by
      intro i hi0 m hm
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [if_neg hm0]; unfold psum
        have hpos : (∑ j : Fin k, if j.val < m then add00 M.val i j else 0) =
            ∑ j : Fin k, if 0 < j.val ∧ j.val < m then add00 M.val i j else 0 := by
          apply Finset.sum_congr rfl; intro j _
          by_cases hj0 : j.val = 0
          · simp [add00, hi0, hj0]
          · have hgt : 0 < j.val := by omega
            simp [hgt]
        rw [hpos, ← Finset.sum_filter, ← Finset.sum_filter]
        symm
        apply Finset.sum_bij (fun j _ => ⟨j.val + 1, by omega⟩)
        · intro j hj; rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
        · intro j1 _ j2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro j hj; rw [Finset.mem_filter] at hj
          exact ⟨⟨j.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩
        · intro j _; simp [add00, hi0]
    have hcol_psum : ∀ (j : Fin k) (hj0 : j.val ≠ 0) (m : ℕ), m ≤ r →
        (∑ i : Fin r, if i.val < m then add00 M.val i j else 0) =
        if m = 0 then 0 else psum (fun i => M.val i ⟨j.val - 1, by omega⟩) (m - 1) := by
      intro j hj0 m hm
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [if_neg hm0]; unfold psum
        have hpos : (∑ i : Fin r, if i.val < m then add00 M.val i j else 0) =
            ∑ i : Fin r, if 0 < i.val ∧ i.val < m then add00 M.val i j else 0 := by
          apply Finset.sum_congr rfl; intro i _
          by_cases hi0 : i.val = 0
          · simp [add00, hi0, hj0]
          · have hgt : 0 < i.val := by omega
            simp [hgt]
        rw [hpos, ← Finset.sum_filter, ← Finset.sum_filter]
        symm
        apply Finset.sum_bij (fun i _ => ⟨i.val + 1, by omega⟩)
        · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
        · intro i1 _ i2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro i hi; rw [Finset.mem_filter] at hi
          exact ⟨⟨i.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩
        · intro i _; simp [add00, hj0]
    have hrow_sum : ∀ (i : Fin r) (hi0 : i.val ≠ 0),
        (∑ j : Fin k, add00 M.val i j) = ∑ j : Fin (k - 1), M.val ⟨i.val - 1, by omega⟩ j := by
      intro i hi0
      have h1 := hrow_psum i hi0 k (le_refl _)
      have hk0 : k ≠ 0 := by omega
      rw [if_neg hk0, psum_full] at h1
      simpa [Fin.is_lt] using h1
    have hcol_sum : ∀ (j : Fin k) (hj0 : j.val ≠ 0),
        (∑ i : Fin r, add00 M.val i j) = ∑ i : Fin (r - 1), M.val i ⟨j.val - 1, by omega⟩ := by
      intro j hj0
      have h1 := hcol_psum j hj0 r (le_refl _)
      have hr0 : r ≠ 0 := by omega
      rw [if_neg hr0, psum_full] at h1
      simpa [Fin.is_lt] using h1
    have hrect : IsRectangle (add00 M.val) := by
      refine ⟨fun i => ?_, fun j => ?_⟩
      · by_cases hi0 : i.val = 0
        · have heq : add00 M.val i = fun j => if j = ⟨0, by omega⟩ then (1 : ℤ) else 0 := by
            funext j; simp only [add00, hi0, ↓reduceDIte]
            by_cases hj0 : j.val = 0
            · have : j = ⟨0, by omega⟩ := Fin.ext hj0; simp [this]
            · have : j ≠ ⟨0, by omega⟩ := fun h => hj0 (congrArg Fin.val h); simp [hj0, this]
          rw [heq]; exact ⟨(alt_single_one _).1, Or.inr (alt_single_one _).2⟩
        · refine ⟨fun m hm => ?_, ?_⟩
          · rw [hrow_psum i hi0 m hm]; split_ifs with hm0
            · simp
            · exact (M.prop.1.1 ⟨i.val - 1, by omega⟩).1 (m - 1) (by omega)
          · rcases (M.prop.1.1 ⟨i.val - 1, by omega⟩).2 with hall | h1
            · left; intro j; simp only [add00, hi0, ↓reduceDIte]; split_ifs; rfl; exact hall _
            · right; rw [hrow_sum i hi0, h1]
      · by_cases hj0 : j.val = 0
        · have heq : (fun i => add00 M.val i j) = fun i => if i = ⟨0, by omega⟩ then (1 : ℤ) else 0 := by
            funext i; simp only [add00, hj0, ↓reduceDIte]
            by_cases hi0 : i.val = 0
            · have : i = ⟨0, by omega⟩ := Fin.ext hi0; simp [this]
            · have : i ≠ ⟨0, by omega⟩ := fun h => hi0 (congrArg Fin.val h); simp [hi0, this]
          rw [heq]; exact (alt_single_one _).1
        · intro m hm; rw [hcol_psum j hj0 m hm]; split_ifs with hm0
          · simp
          · exact M.prop.1.2 ⟨j.val - 1, by omega⟩ (m - 1) (by omega)
    have hcol0_sum1 : ∑ i : Fin r, add00 M.val i ⟨0, by omega⟩ = 1 := by
      have heq : (fun i : Fin r => add00 M.val i ⟨0, by omega⟩) =
          fun i => if i = ⟨0, by omega⟩ then (1 : ℤ) else 0 := by
        funext i; dsimp only [add00]; by_cases hi0 : i.val = 0
        · have : i = ⟨0, by omega⟩ := Fin.ext hi0; simp [this]
        · have : i ≠ ⟨0, by omega⟩ := fun h => hi0 (congrArg Fin.val h); simp [hi0, this]
      rw [heq]; simp
    have hrow_empty : ∀ a : Fin r, (∀ j : Fin k, add00 M.val a j = 0) →
        ∃ (ha0 : a.val ≠ 0), ∀ j : Fin (k - 1), M.val ⟨a.val - 1, by omega⟩ j = 0 := by
      intro a ha
      have ha0 : a.val ≠ 0 := by intro h0; have := ha ⟨0, by omega⟩; simp [add00, h0] at this
      exact ⟨ha0, fun j => by have := ha ⟨j.val + 1, by omega⟩; simpa [add00, ha0] using this⟩
    have hpos_pair : ∀ (i : Fin r) (j : Fin k), add00 M.val i j = 1 →
        (i.val = 0 ∧ j.val = 0) ∨
        ∃ (hi0 : i.val ≠ 0) (hj0 : j.val ≠ 0), M.val ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ = 1 := by
      intro i j h1; dsimp only [add00] at h1
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceDIte] at h1; split_ifs at h1 with hj0
        · exact Or.inl ⟨hi0, hj0⟩
        · omega
      · simp only [hi0, ↓reduceDIte] at h1; by_cases hj0 : j.val = 0
        · simp [hj0] at h1
        · simp only [hj0, ↓reduceDIte] at h1; exact Or.inr ⟨hi0, hj0, h1⟩
    have hint : Intrinsic312 (add00 M.val) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a b c x y z hab hbc hxy hyz ⟨haz, hbx, hcy⟩
        have hz0 : z.val ≠ 0 := by have : x.val < y.val := hxy; have : y.val < z.val := hyz; omega
        have hb0 : b.val ≠ 0 := by have : a.val < b.val := hab; omega
        have hc0 : c.val ≠ 0 := by have : a.val < b.val := hab; have : b.val < c.val := hbc; omega
        rcases hpos_pair a z haz with ⟨_, h⟩ | ⟨ha0, _, hazM⟩; · exact absurd h hz0
        rcases hpos_pair b x hbx with ⟨h, _⟩ | ⟨_, hx0, hbxM⟩; · exact absurd h hb0
        rcases hpos_pair c y hcy with ⟨h, _⟩ | ⟨_, hy0, hcyM⟩; · exact absurd h hc0
        exact M.prop.2.1.real312 ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩ ⟨c.val - 1, by omega⟩
          ⟨x.val - 1, by omega⟩ ⟨y.val - 1, by omega⟩ ⟨z.val - 1, by omega⟩
          (by change a.val - 1 < b.val - 1; have : a.val < b.val := hab; omega)
          (by change b.val - 1 < c.val - 1; have : b.val < c.val := hbc; omega)
          (by change x.val - 1 < y.val - 1; have : x.val < y.val := hxy; omega)
          (by change y.val - 1 < z.val - 1; have : y.val < z.val := hyz; omega) ⟨hazM, hbxM, hcyM⟩
      · intro a b c x y ha0 hab hbc hxy ⟨hbx, hcy⟩
        rcases hrow_empty a ha0 with ⟨ha_ne, haM⟩
        have hb0 : b.val ≠ 0 := by have : a.val < b.val := hab; omega
        have hc0 : c.val ≠ 0 := by have : a.val < b.val := hab; have : b.val < c.val := hbc; omega
        rcases hpos_pair b x hbx with ⟨h, _⟩ | ⟨_, hx0, hbxM⟩; · exact absurd h hb0
        rcases hpos_pair c y hcy with ⟨h, _⟩ | ⟨_, hy0, hcyM⟩; · exact absurd h hc0
        exact M.prop.2.1.emptyRow312 ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩ ⟨c.val - 1, by omega⟩
          ⟨x.val - 1, by omega⟩ ⟨y.val - 1, by omega⟩ haM
          (by change a.val - 1 < b.val - 1; have : a.val < b.val := hab; omega)
          (by change b.val - 1 < c.val - 1; have : b.val < c.val := hbc; omega)
          (by change x.val - 1 < y.val - 1; have : x.val < y.val := hxy; omega) ⟨hbxM, hcyM⟩
      · intro a b x y z hy0 hab hxy hyz ⟨haz, hbx⟩
        have hy_ne : y.val ≠ 0 := by intro h0; have : y = ⟨0, by omega⟩ := Fin.ext h0; rw [this, hcol0_sum1] at hy0; omega
        have hz0 : z.val ≠ 0 := by have : y.val < z.val := hyz; omega
        have hb0 : b.val ≠ 0 := by have : a.val < b.val := hab; omega
        rcases hpos_pair a z haz with ⟨_, h⟩ | ⟨ha0, _, hazM⟩; · exact absurd h hz0
        rcases hpos_pair b x hbx with ⟨h, _⟩ | ⟨_, hx0, hbxM⟩; · exact absurd h hb0
        rw [hcol_sum y hy_ne] at hy0
        exact M.prop.2.1.zeroCol312 ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩
          ⟨x.val - 1, by omega⟩ ⟨y.val - 1, by omega⟩ ⟨z.val - 1, by omega⟩ hy0
          (by change a.val - 1 < b.val - 1; have : a.val < b.val := hab; omega)
          (by change x.val - 1 < y.val - 1; have : x.val < y.val := hxy; omega)
          (by change y.val - 1 < z.val - 1; have : y.val < z.val := hyz; omega) ⟨hazM, hbxM⟩
      · intro a b x y ha0 hy0 hab hxy hbx
        rcases hrow_empty a ha0 with ⟨ha_ne, haM⟩
        have hb0 : b.val ≠ 0 := by have : a.val < b.val := hab; omega
        rcases hpos_pair b x hbx with ⟨h, _⟩ | ⟨_, hx0, hbxM⟩; · exact absurd h hb0
        have hy_ne : y.val ≠ 0 := by have : x.val < y.val := hxy; omega
        rw [hcol_sum y hy_ne] at hy0
        exact M.prop.2.1.emptyZero312 ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩
          ⟨x.val - 1, by omega⟩ ⟨y.val - 1, by omega⟩ haM hy0
          (by change a.val - 1 < b.val - 1; have : a.val < b.val := hab; omega)
          (by change x.val - 1 < y.val - 1; have : x.val < y.val := hxy; omega) hbxM
    have hcard : (nzRows (add00 M.val)).card = d := by
      have h0mem : (⟨0, by omega⟩ : Fin r) ∈ nzRows (add00 M.val) :=
        mem_nzRows.mpr ⟨⟨0, by omega⟩, by simp [add00]⟩
      have hEq_nz : {i : Fin (r - 1) // i ∈ nzRows M.val} ≃
          {i : Fin r // i ∈ (nzRows (add00 M.val)).erase ⟨0, by omega⟩} :=
        { toFun := fun ⟨i, hi⟩ => ⟨⟨i.val + 1, by omega⟩, Finset.mem_erase.mpr
            ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
              by rcases mem_nzRows.mp hi with ⟨j, hj⟩
                 exact mem_nzRows.mpr ⟨⟨j.val + 1, by omega⟩, by simpa [add00] using hj⟩⟩⟩
          invFun := fun ⟨i, hi⟩ => by
            have hi0 : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
            rcases mem_nzRows.mp (Finset.mem_erase.mp hi).2 with ⟨j, hj⟩
            dsimp only [add00] at hj; simp only [hi0, ↓reduceDIte] at hj
            split_ifs at hj with hj0
            · exact absurd rfl hj
            · exact mem_nzRows.mpr ⟨⟨j.val - 1, by omega⟩, hj⟩
          left_inv := fun _ => by apply Subtype.ext; apply Fin.ext; simp
          right_inv := fun ⟨i, hi⟩ => by
            have hi0 : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            apply Subtype.ext; apply Fin.ext; dsimp; omega }
      have h1 : (nzRows M.val).card = ((nzRows (add00 M.val)).erase ⟨0, by omega⟩).card := by
        rw [← Fintype.card_coe, Fintype.card_congr hEq_nz, Fintype.card_coe]
      rw [Finset.card_erase_of_mem h0mem, M.prop.2.2] at h1
      have hpos : 1 ≤ (nzRows (add00 M.val)).card := Finset.card_pos.mpr ⟨_, h0mem⟩
      omega
    exact ⟨hrect, hint, hcard, h00⟩
  have hEq : {M : ASR r k d // M.val ⟨0, by omega⟩ ⟨0, by omega⟩ = 1} ≃
      ASR (r - 1) (k - 1) (d - 1) :=
    { toFun := fun M => ⟨drop00 M.val.val, hdrop M⟩
      invFun := fun M => ⟨⟨add00 M.val, (hadd M).1, (hadd M).2.1, (hadd M).2.2.1⟩, (hadd M).2.2.2⟩
      left_inv := fun ⟨M, hM00⟩ => by
        apply Subtype.ext; apply Subtype.ext; ext i j
        change add00 (drop00 M.val) i j = M.val i j
        have hcol0 : ∀ i : Fin r, i.val ≠ 0 → M.val i ⟨0, by omega⟩ = 0 := fun i hi =>
          rect_col0_unique_one M.prop.1 hk hM00 i (fun h => hi (congrArg Fin.val h))
        have hrow0 : ∀ j : Fin k, j.val ≠ 0 → M.val ⟨0, by omega⟩ j = 0 := fun j hj =>
          rect_row0_unique_one M.prop.1 hr hM00 j (fun h => hj (congrArg Fin.val h))
        dsimp only [add00, drop00]
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceDIte]
          have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
          by_cases hj0 : j.val = 0
          · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
            simp only [hj0, ↓reduceIte]; rw [hieq, hjeq, hM00]
          · simp only [hj0, ↓reduceIte]; rw [hieq, hrow0 j hj0]
        · simp only [hi0, ↓reduceDIte]
          by_cases hj0 : j.val = 0
          · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
            simp only [hj0, ↓reduceDIte]; rw [hjeq, hcol0 i hi0]
          · simp only [hj0, ↓reduceDIte]
            have hi1 : (⟨i.val - 1 + 1, by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
            have hj1 : (⟨j.val - 1 + 1, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
            rw [hi1, hj1]
      right_inv := fun M => by
        apply Subtype.ext; ext i j
        change drop00 (add00 M.val) i j = M.val i j
        simp [drop00, add00] }
  rw [Nat.card_congr hEq]

lemma col0_one_above_nonzero {r k d : ℕ} (hk : 1 ≤ k) (hcase : d = r ∨ d < k)
    (M : ASR r k d) (m : Fin r) (hm : M.val m ⟨0, by omega⟩ = 1) :
    ∀ a : Fin r, a < m → ∃ j : Fin k, M.val a j ≠ 0 := by
  intro a ham
  by_contra hall; push Not at hall
  rcases hcase with rfl | hdk
  · have hcard := rect_empty_rows_card (M := M.val)
    rw [M.prop.2.2] at hcard
    have ha_mem : a ∈ emptyRows M.val := mem_emptyRows.mpr hall
    have hpos : 0 < (emptyRows M.val).card := Finset.card_pos.mpr ⟨a, ha_mem⟩
    omega
  · have hzc := rect_zero_cols_card M.prop.1
    rw [M.prop.2.2] at hzc
    have hne : (zeroCols M.val).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨y, hy⟩
    have hy0 : ∑ i : Fin r, M.val i y = 0 := mem_zeroCols.mp hy
    have hcol0_sum1 : ∑ i : Fin r, M.val i ⟨0, by omega⟩ = 1 := by
      have huniq := rect_col0_unique_one M.prop.1 hk hm
      have h1 : ∀ i : Fin r, M.val i ⟨0, by omega⟩ = if i = m then 1 else 0 := fun i => by
        by_cases him : i = m; subst him; simp [hm]; simp [him, huniq i him]
      simp [h1]
    have hy_pos : (⟨0, by omega⟩ : Fin k) < y := by
      change 0 < y.val
      by_contra hle; have heq : y = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq, hcol0_sum1] at hy0; omega
    exact M.prop.2.1.emptyZero312 a m ⟨0, by omega⟩ y hall hy0 ham hy_pos hm

lemma col0_one_implies_lt_d {r k d : ℕ} (hk : 1 ≤ k) (hcase : d = r ∨ d < k)
    (M : ASR r k d) (m : Fin r) (hm : M.val m ⟨0, by omega⟩ = 1) : m.val < d := by
  have hsub : Finset.univ.filter (fun i : Fin r => i.val ≤ m.val) ⊆ nzRows M.val := by
    intro i hi
    have him : i.val ≤ m.val := (Finset.mem_filter.mp hi).2
    rw [mem_nzRows]
    by_cases heq : i = m
    · subst heq; exact ⟨⟨0, by omega⟩, by omega⟩
    · exact col0_one_above_nonzero hk hcase M m hm i (lt_of_le_of_ne (Fin.le_def.mpr him) heq)
  have hle := Finset.card_le_card hsub
  have hcard : (Finset.univ.filter (fun i : Fin r => i.val ≤ m.val)).card = m.val + 1 := by
    have hEq : {i : Fin r // i ∈ Finset.univ.filter (fun i : Fin r => i.val ≤ m.val)} ≃ Fin (m.val + 1) :=
      { toFun := fun i => ⟨i.val.val, by have := (Finset.mem_filter.mp i.prop).2; omega⟩
        invFun := fun t => ⟨⟨t.val, by have := t.isLt; have := m.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := t.isLt; omega⟩⟩
        left_inv := fun _ => by apply Subtype.ext; apply Fin.ext; rfl
        right_inv := fun _ => by apply Fin.ext; rfl }
    rw [← Fintype.card_coe, Fintype.card_congr hEq, Fintype.card_fin]
  rw [hcard, M.prop.2.2] at hle
  omega

lemma alt_exists_neg_of_psum_drop {n : ℕ} {line : Fin n → ℤ} (h : AlternatesFromOne line)
    {j k : ℕ} (hjk : j ≤ k) (_hk : k ≤ n) (hj1 : psum line j = 1) (hk0 : psum line k = 0) :
    ∃ w : Fin n, j ≤ w.val ∧ w.val < k ∧ line w = -1 := by
  by_contra hall; push Not at hall
  have hle : psum line j ≤ psum line k := by
    unfold psum
    apply Finset.sum_le_sum; intro w _
    by_cases hwj : w.val < j
    · have hwk : w.val < k := by omega
      simp [hwj, hwk]
    · by_cases hwk : w.val < k
      · simp only [hwj, hwk, ↓reduceIte]
        rcases alt_entry_mem h w with hneg | h0 | h1
        · exact absurd hneg (hall w (by omega) hwk)
        · omega
        · omega
      · simp [hwj, hwk]
  omega

def extractU {r k m : ℕ} (hmr : m < r) (hmk : m < k) (M : Matrix (Fin r) (Fin k) ℤ) :
    Matrix (Fin m) (Fin m) ℤ :=
  fun i j => M ⟨i.val, by omega⟩ ⟨j.val + 1, by omega⟩

def extractR {r k m : ℕ} (hmr : m < r) (hmk : m < k) (M : Matrix (Fin r) (Fin k) ℤ) :
    Matrix (Fin (r - m)) (Fin (k - m)) ℤ :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then M ⟨m, hmr⟩ ⟨m, hmk⟩ + 1
    else M ⟨m + i.val, by omega⟩ ⟨m + j.val, by omega⟩

def glueUR {r k m : ℕ} (hmr : m < r) (hmk : m < k)
    (U : Matrix (Fin m) (Fin m) ℤ) (R : Matrix (Fin (r - m)) (Fin (k - m)) ℤ) :
    Matrix (Fin r) (Fin k) ℤ :=
  fun i j =>
    if hi : i.val < m then
      if hj0 : j.val = 0 then 0
      else if hjm : j.val ≤ m then U ⟨i.val, hi⟩ ⟨j.val - 1, by omega⟩
      else 0
    else
      if hj0 : j.val = 0 then if i.val = m then 1 else 0
      else if hjm : j.val < m then 0
      else if i.val = m ∧ j.val = m then R ⟨0, by omega⟩ ⟨0, by omega⟩ - 1
      else R ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩

lemma col0_one_struct {r k d m : ℕ} (hm1 : 1 ≤ m) (hmd : m < d) (hdr : d ≤ r) (hdk : d ≤ k)
    (hcase : d = r ∨ d < k) (M : ASR r k d) (hMm0 : M.val ⟨m, by omega⟩ ⟨0, by omega⟩ = 1) :
    (∀ i : Fin r, i.val ≠ m → M.val i ⟨0, by omega⟩ = 0) ∧
    (∀ i : Fin r, i.val < m → ∃ j : Fin k, M.val i j ≠ 0) ∧
    (∀ i : Fin r, i.val < m → ∀ j : Fin k, m < j.val → M.val i j = 0) ∧
    (∀ i : Fin r, m ≤ i.val → ∀ j : Fin k, 1 ≤ j.val → j.val < m → M.val i j = 0) ∧
    (∑ i : Fin m, M.val ⟨i.val, by omega⟩ ⟨m, by omega⟩ = 1) := by
  have hcol0 : ∀ i : Fin r, i.val ≠ m → M.val i ⟨0, by omega⟩ = 0 := fun i hi =>
    rect_col0_unique_one M.prop.1 (by omega) hMm0 i (fun h => hi (congrArg Fin.val h))
  have habove_nz : ∀ i : Fin r, i.val < m → ∃ j : Fin k, M.val i j ≠ 0 := fun i hi =>
    col0_one_above_nonzero (by omega) hcase M ⟨m, by omega⟩ hMm0 i hi
  let T_top : Matrix (Fin m) (Fin k) ℤ := fun i j => M.val ⟨i.val, by omega⟩ j
  have hT_psum : ∀ j : Fin k, ∀ t : ℕ, t ≤ m →
      (∑ i : Fin m, if i.val < t then T_top i j else 0) = psum (fun i => M.val i j) t := by
    intro j t ht; unfold psum
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    apply Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩)
    · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
    · intro i1 _ i2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro i hi; rw [Finset.mem_filter] at hi
      exact ⟨⟨i.val, lt_of_lt_of_le hi.2 ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩
    · intro _ _; rfl
  have hT_rect : IsRectangle T_top :=
    ⟨fun i => M.prop.1.1 ⟨i.val, by omega⟩, fun j t ht => by
      rw [hT_psum j t ht]; exact M.prop.1.2 j t (by omega)⟩
  have hT_one_card : (oneCols T_top).card = m := by
    rw [← rect_nonzero_rows_eq_sum_one_cols hT_rect]
    have huniv : nzRows T_top = Finset.univ := by
      ext i; simp only [mem_nzRows, Finset.mem_univ, iff_true]
      exact habove_nz ⟨i.val, by omega⟩ i.isLt
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  let S_ones : Finset (Fin k) := Finset.univ.filter (fun z : Fin k => ∃ a : Fin m, T_top a z = 1)
  have hS_ne : S_ones.Nonempty := by
    have h0nz : ∃ j : Fin k, T_top ⟨0, by omega⟩ j ≠ 0 := habove_nz ⟨0, by omega⟩ (by dsimp; omega)
    have hfull : psum (T_top ⟨0, by omega⟩) k = 1 := by rw [psum_full]; exact rect_row_sum_eq_one hT_rect h0nz
    rcases alt_exists_one_in_interval (hT_rect.1 ⟨0, by omega⟩).1 (Nat.zero_le k) (le_refl k)
      (psum_zero _) hfull with ⟨z, _, _, hz1⟩
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, by omega⟩, hz1⟩⟩
  set zmax := S_ones.max' hS_ne
  have hzmax_mem : zmax ∈ S_ones := Finset.max'_mem S_ones hS_ne
  rcases (Finset.mem_filter.mp hzmax_mem).2 with ⟨a0, ha0_one⟩
  have hzmax_pos : 1 ≤ zmax.val := by
    by_contra hlt; have hz0 : zmax = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hz0] at ha0_one; dsimp only [T_top] at ha0_one
    rw [hcol0 ⟨a0.val, by omega⟩ (by dsimp; have := a0.isLt; omega)] at ha0_one; omega
  have hzmax_no_neg : ∀ b : Fin m, T_top b zmax ≠ -1 := by
    intro b hneg
    have hsum1 : ∑ j : Fin k, T_top b j = 1 := rect_row_sum_eq_one hT_rect ⟨zmax, by omega⟩
    rcases alt_exists_one_after_neg (hT_rect.1 b).1 hsum1 hneg with ⟨z', hzz', hz'1⟩
    have hz'S : z' ∈ S_ones := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hz'1⟩
    have hle : z' ≤ zmax := Finset.le_max' S_ones z' hz'S
    exact absurd hle (not_le.mpr hzz')
  have hzmax_in_one : zmax ∈ oneCols T_top := by
    rw [mem_oneCols]
    rcases rect_col_sum_mem hT_rect zmax with h0 | h1
    · exfalso
      have hge1 : 1 ≤ ∑ i : Fin m, T_top i zmax := by
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => T_top i zmax)
          (Finset.subset_univ ({a0} : Finset (Fin m)))
          (fun i _ _ => by
            rcases rect_entry_mem hT_rect i zmax with hneg | h | h
            · exact absurd hneg (hzmax_no_neg i)
            · omega
            · omega)
        simpa [ha0_one] using hle
      omega
    · exact h1
  have hbelow_zero : ∀ y : Fin k, 1 ≤ y.val → y.val < zmax.val →
      ∀ i : Fin r, m ≤ i.val → M.val i y = 0 := by
    have hno_one_below : ∀ y : Fin k, 1 ≤ y.val → y.val < zmax.val →
        ∀ c : Fin r, m < c.val → M.val c y ≠ 1 := by
      intro y hy1 hyz c hcm hcy
      exact M.prop.2.1.real312 ⟨a0.val, by omega⟩ ⟨m, by omega⟩ c ⟨0, by omega⟩ y zmax
        (by change a0.val < m; exact a0.isLt) hcm (by change 0 < y.val; omega) hyz
        ⟨ha0_one, hMm0, hcy⟩
    have hcol_sum1 : ∀ y : Fin k, 1 ≤ y.val → y.val < zmax.val → ∑ i : Fin r, M.val i y = 1 := by
      intro y hy1 hyz
      rcases rect_col_sum_mem M.prop.1 y with h0 | h1
      · exfalso
        exact M.prop.2.1.zeroCol312 ⟨a0.val, by omega⟩ ⟨m, by omega⟩ ⟨0, by omega⟩ y zmax h0
          (by change a0.val < m; exact a0.isLt) (by change 0 < y.val; omega) hyz ⟨ha0_one, hMm0⟩
      · exact h1
    have hno_neg_ge : ∀ y : Fin k, 1 ≤ y.val → y.val < zmax.val →
        ∀ i : Fin r, m ≤ i.val → M.val i y ≠ -1 := by
      intro y hy1 hyz i him hneg
      rcases alt_exists_one_after_neg (M.prop.1.2 y) (hcol_sum1 y hy1 hyz) hneg with ⟨c, hic, hc1⟩
      exact hno_one_below y hy1 hyz c (by have : i.val < c.val := hic; omega) hc1
    intro y hy1 hyz i him
    rcases rect_entry_mem M.prop.1 i y with hneg | h0 | h1
    · exact absurd hneg (hno_neg_ge y hy1 hyz i him)
    · exact h0
    · exfalso
      by_cases hgt : m < i.val
      · exact hno_one_below y hy1 hyz i hgt h1
      · have him_eq : i = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [him_eq] at h1
        have hp1 : psum (M.val ⟨m, by omega⟩) 1 = 1 := by
          have hs := psum_succ (M.val ⟨m, by omega⟩) ⟨0, by omega⟩
          dsimp at hs; rw [psum_zero, zero_add, hMm0] at hs; exact hs
        have hpy : psum (M.val ⟨m, by omega⟩) y.val = 0 := by
          have hs := psum_succ (M.val ⟨m, by omega⟩) y
          have hp_a := alt_psum_mem (M.prop.1.1 ⟨m, by omega⟩).1 (by omega : y.val ≤ k)
          have hp_b := alt_psum_mem (M.prop.1.1 ⟨m, by omega⟩).1 (by omega : y.val + 1 ≤ k)
          rcases hp_a with ha | ha <;> rcases hp_b with hb | hb <;> omega
        rcases alt_exists_neg_of_psum_drop (M.prop.1.1 ⟨m, by omega⟩).1 hy1 (Nat.le_of_lt y.isLt)
          hp1 hpy with ⟨w, hw1, hwy, hwm⟩
        exact hno_neg_ge w hw1 (lt_trans hwy hyz) ⟨m, by omega⟩ (le_refl m) hwm
  have hone_eq : oneCols T_top = Finset.univ.filter (fun y : Fin k => 1 ≤ y.val ∧ y.val ≤ zmax.val) := by
    ext y; simp only [mem_oneCols, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hy1
      have hfull : psum (fun i => T_top i y) m = 1 := by rw [psum_full]; exact hy1
      rcases alt_exists_one_in_interval (hT_rect.2 y) (Nat.zero_le m) (le_refl m)
        (psum_zero _) hfull with ⟨a, _, _, ha1⟩
      have hyS : y ∈ S_ones := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha1⟩
      have hle : y.val ≤ zmax.val := Finset.le_max' S_ones y hyS
      have hy_pos : 1 ≤ y.val := by
        by_contra hlt; have hy0 : y = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hy0] at ha1; dsimp only [T_top] at ha1
        rw [hcol0 ⟨a.val, by omega⟩ (by dsimp; have := a.isLt; omega)] at ha1; omega
      exact ⟨hy_pos, hle⟩
    · rintro ⟨hy1, hyz⟩
      by_cases heq : y = zmax
      · subst heq; exact mem_oneCols.mp hzmax_in_one
      · have hlt : y.val < zmax.val := lt_of_le_of_ne hyz (fun h => heq (Fin.ext h))
        have hcol_sum1 : ∑ i : Fin r, M.val i y = 1 := by
          rcases rect_col_sum_mem M.prop.1 y with h0 | h1
          · exfalso
            exact M.prop.2.1.zeroCol312 ⟨a0.val, by omega⟩ ⟨m, by omega⟩ ⟨0, by omega⟩ y zmax h0
              (by change a0.val < m; exact a0.isLt) (by change 0 < y.val; omega) hlt ⟨ha0_one, hMm0⟩
          · exact h1
        have htop_eq : (∑ i : Fin m, T_top i y) = ∑ i : Fin r, M.val i y := by
          have ht := hT_psum y m (le_refl m)
          have ht' : (∑ i : Fin m, T_top i y) = ∑ i : Fin r, if i.val < m then M.val i y else 0 := by
            unfold psum at ht; simpa [Fin.is_lt] using ht
          rw [ht']; apply Finset.sum_congr rfl; intro i _
          split_ifs with him
          · rfl
          · exact (hbelow_zero y hy1 hlt i (by omega)).symm
        rw [htop_eq, hcol_sum1]
  have hzmax_val : zmax.val = m := by
    have hcard_flt : (Finset.univ.filter (fun y : Fin k => 1 ≤ y.val ∧ y.val ≤ zmax.val)).card = zmax.val := by
      have hEq : {y : Fin k // y ∈ Finset.univ.filter (fun y : Fin k => 1 ≤ y.val ∧ y.val ≤ zmax.val)} ≃
          Fin zmax.val :=
        { toFun := fun y => ⟨y.val.val - 1, by have := (Finset.mem_filter.mp y.prop).2; omega⟩
          invFun := fun t => ⟨⟨t.val + 1, by have := t.isLt; have := zmax.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; have := t.isLt; omega⟩⟩
          left_inv := fun y => by
            apply Subtype.ext; apply Fin.ext; have := (Finset.mem_filter.mp y.prop).2; dsimp; omega
          right_inv := fun _ => by apply Fin.ext; simp }
      rw [← Fintype.card_coe, Fintype.card_congr hEq, Fintype.card_fin]
    rw [← hT_one_card, hone_eq, hcard_flt]
  have htop_right : ∀ i : Fin r, i.val < m → ∀ j : Fin k, m < j.val → M.val i j = 0 := by
    intro i hi j hj
    have hno1 : ∀ j' : Fin k, m < j'.val → M.val i j' ≠ 1 := by
      intro j' hj' h1
      have hj'S : j' ∈ S_ones := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i.val, hi⟩, h1⟩
      have hle : j'.val ≤ zmax.val := Finset.le_max' S_ones j' hj'S
      omega
    rcases rect_entry_mem M.prop.1 i j with hneg | h0 | h1
    · exfalso
      have hsum1 : ∑ c : Fin k, M.val i c = 1 := rect_row_sum_eq_one M.prop.1 ⟨j, by omega⟩
      rcases alt_exists_one_after_neg (M.prop.1.1 i).1 hsum1 hneg with ⟨j', hjj', hj'1⟩
      exact hno1 j' (by have : j.val < j'.val := hjj'; omega) hj'1
    · exact h0
    · exact absurd h1 (hno1 j hj)
  have hcol_m_sum : ∑ i : Fin m, M.val ⟨i.val, by omega⟩ ⟨m, by omega⟩ = 1 := by
    have hz_eq : zmax = ⟨m, by omega⟩ := Fin.ext hzmax_val
    have h := mem_oneCols.mp hzmax_in_one
    rwa [hz_eq] at h
  refine ⟨hcol0, habove_nz, htop_right, ?_, hcol_m_sum⟩
  intro i him j hj1 hjm
  exact hbelow_zero j hj1 (by omega) i him

lemma col0_one_extract {r k d m : ℕ} (hm1 : 1 ≤ m) (hmd : m < d) (hdr : d ≤ r) (hdk : d ≤ k)
    (hcase : d = r ∨ d < k) (M : ASR r k d) (hMm0 : M.val ⟨m, by omega⟩ ⟨0, by omega⟩ = 1) :
    (IsRectangle (extractU (by omega : m < r) (by omega : m < k) M.val) ∧
      Intrinsic312 (extractU (by omega : m < r) (by omega : m < k) M.val) ∧
      (nzRows (extractU (by omega : m < r) (by omega : m < k) M.val)).card = m) ∧
    (IsRectangle (extractR (by omega : m < r) (by omega : m < k) M.val) ∧
      Intrinsic312 (extractR (by omega : m < r) (by omega : m < k) M.val) ∧
      (nzRows (extractR (by omega : m < r) (by omega : m < k) M.val)).card = d - m) ∧
    (∃ j : Fin (k - m), extractR (by omega : m < r) (by omega : m < k) M.val ⟨0, by omega⟩ j ≠ 0) := by
  rcases col0_one_struct hm1 hmd hdr hdk hcase M hMm0 with
    ⟨hcol0, habove_nz, htop_right, hbot_left, hcol_m_sum⟩
  set U := extractU (by omega : m < r) (by omega : m < k) M.val
  set R := extractR (by omega : m < r) (by omega : m < k) M.val
  have hU_row_psum : ∀ i : Fin m, ∀ t : ℕ, t ≤ m →
      (∑ j : Fin m, if j.val < t then U i j else 0) = psum (M.val ⟨i.val, by omega⟩) (t + 1) := by
    intro i t ht; unfold psum
    have h0 : (∑ j : Fin k, if j.val < t + 1 then M.val ⟨i.val, by omega⟩ j else 0) =
        ∑ j : Fin k, if 0 < j.val ∧ j.val < t + 1 then M.val ⟨i.val, by omega⟩ j else 0 := by
      apply Finset.sum_congr rfl; intro j _
      by_cases hj0 : j.val = 0
      · have heq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [heq, hcol0 _ (by dsimp; have := i.isLt; omega)]; split_ifs <;> rfl
      · have hpos : 0 < j.val := by omega
        simp [hpos]
    rw [h0, ← Finset.sum_filter, ← Finset.sum_filter]
    apply Finset.sum_bij (fun j _ => ⟨j.val + 1, by omega⟩)
    · intro j hj; rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
    · intro j1 _ j2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro j hj; rw [Finset.mem_filter] at hj
      exact ⟨⟨j.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩
    · intro _ _; rfl
  have hU_row_sum : ∀ i : Fin m, ∑ j : Fin m, U i j = 1 := by
    intro i
    have h1 := hU_row_psum i m (le_refl m)
    have h2 : psum (M.val ⟨i.val, by omega⟩) (m + 1) = ∑ j : Fin k, M.val ⟨i.val, by omega⟩ j := by
      unfold psum; apply Finset.sum_congr rfl; intro j _
      split_ifs with hj
      · rfl
      · exact (htop_right ⟨i.val, by omega⟩ i.isLt j (by omega)).symm
    rw [h2, rect_row_sum_eq_one M.prop.1 (habove_nz ⟨i.val, by omega⟩ i.isLt)] at h1
    simpa [Fin.is_lt] using h1
  have hU_col_psum : ∀ j : Fin m, ∀ t : ℕ, t ≤ m →
      (∑ i : Fin m, if i.val < t then U i j else 0) = psum (fun i => M.val i ⟨j.val + 1, by omega⟩) t := by
    intro j t ht; unfold psum
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    apply Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩)
    · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
    · intro i1 _ i2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro i hi; rw [Finset.mem_filter] at hi
      exact ⟨⟨i.val, lt_of_lt_of_le hi.2 ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩
    · intro _ _; rfl
  have hU_rect : IsRectangle U :=
    ⟨fun i => ⟨fun t ht => by rw [hU_row_psum i t ht]; exact (M.prop.1.1 _).1 (t + 1) (by omega),
        Or.inr (hU_row_sum i)⟩,
      fun j t ht => by rw [hU_col_psum j t ht]; exact M.prop.1.2 _ t (by omega)⟩
  have hU_nz : (nzRows U).card = m := by
    have huniv : nzRows U = Finset.univ := by
      ext i; simp only [mem_nzRows, Finset.mem_univ, iff_true]
      by_contra hall; push Not at hall
      have h0 := alt_sum_zero_of_all_zero hall
      rw [hU_row_sum i] at h0; omega
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hU_col_sum : ∀ j : Fin m, ∑ i : Fin m, U i j = 1 := by
    have hzc := rect_zero_cols_card hU_rect; rw [hU_nz] at hzc
    have hempty : zeroCols U = ∅ := Finset.card_eq_zero.mp (by omega)
    intro j; rcases rect_col_sum_mem hU_rect j with h0 | h1
    · exfalso; have := mem_zeroCols.mpr h0; rw [hempty] at this; exact Finset.notMem_empty j this
    · exact h1
  have hU_int : Intrinsic312 U := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b c x y z hab hbc hxy hyz ⟨h1, h2, h3⟩
      exact M.prop.2.1.real312 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val, by omega⟩
        ⟨x.val + 1, by omega⟩ ⟨y.val + 1, by omega⟩ ⟨z.val + 1, by omega⟩
        hab hbc (Nat.add_lt_add_right hxy 1) (Nat.add_lt_add_right hyz 1) ⟨h1, h2, h3⟩
    · intro a _ _ _ _ ha0; exfalso; have h0 := alt_sum_zero_of_all_zero ha0; rw [hU_row_sum a] at h0; omega
    · intro _ _ _ y _ hy0; rw [hU_col_sum y] at hy0; omega
    · intro _ _ _ y _ hy0; rw [hU_col_sum y] at hy0; omega
  have hR_row0_psum : ∀ t : ℕ, 1 ≤ t → t ≤ k - m →
      (∑ j : Fin (k - m), if j.val < t then R ⟨0, by omega⟩ j else 0) =
      psum (M.val ⟨m, by omega⟩) (m + t) := by
    intro t ht1 htk; unfold psum
    rw [sum_lt_split_at (by omega : m < k) (by omega : m < m + t),
        sum_lt_split_zero (by omega : 1 ≤ k - m) (fun j => R ⟨0, by omega⟩ j) ht1]
    have hleft : (∑ j : Fin k, if j.val < m then M.val ⟨m, by omega⟩ j else 0) = 1 := by
      have h1 : ∀ j : Fin k, (if j.val < m then M.val ⟨m, by omega⟩ j else 0) =
          if j = ⟨0, by omega⟩ then 1 else 0 := by
        intro j
        by_cases hj0 : j.val = 0
        · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
          have hlt : j.val < m := by omega
          rw [if_pos hlt, if_pos hjeq, hjeq, hMm0]
        · have hne : j ≠ ⟨0, by omega⟩ := fun h => hj0 (congrArg Fin.val h)
          rw [if_neg hne]
          by_cases hlt : j.val < m
          · rw [if_pos hlt, hbot_left ⟨m, by omega⟩ (le_refl m) j (by omega) hlt]
          · rw [if_neg hlt]
      simp [h1]
    have htail : (∑ j : Fin (k - m), if 0 < j.val ∧ j.val < t then R ⟨0, by omega⟩ j else 0) =
        ∑ j : Fin k, if m < j.val ∧ j.val < m + t then M.val ⟨m, by omega⟩ j else 0 := by
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      apply Finset.sum_bij (fun j _ => ⟨m + j.val, by omega⟩)
      · intro j hj; rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
      · intro j1 _ j2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro j hj; rw [Finset.mem_filter] at hj
        exact ⟨⟨j.val - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩
      · intro j hj
        have hj0 : j.val ≠ 0 := by have := (Finset.mem_filter.mp hj).2.1; omega
        simp [R, extractR, hj0]
    rw [hleft, htail]
    have hR00 : R ⟨0, by omega⟩ ⟨0, by omega⟩ = M.val ⟨m, by omega⟩ ⟨m, by omega⟩ + 1 := by
      simp [R, extractR]
    rw [hR00]; ring
  have hR_row0_sum : ∑ j : Fin (k - m), R ⟨0, by omega⟩ j = 1 := by
    have h1 := hR_row0_psum (k - m) (by omega) (le_refl _)
    rw [show m + (k - m) = k by omega, psum_full,
        rect_row_sum_eq_one M.prop.1 ⟨⟨0, by omega⟩, by rw [hMm0]; decide⟩] at h1
    simpa [Fin.is_lt] using h1
  have hR_rowpos_psum : ∀ i : Fin (r - m), i.val ≠ 0 → ∀ t : ℕ, t ≤ k - m →
      (∑ j : Fin (k - m), if j.val < t then R i j else 0) =
      psum (M.val ⟨m + i.val, by omega⟩) (m + t) := by
    intro i hi0 t ht; unfold psum
    have h0 : (∑ j : Fin k, if j.val < m + t then M.val ⟨m + i.val, by omega⟩ j else 0) =
        ∑ j : Fin k, if m ≤ j.val ∧ j.val < m + t then M.val ⟨m + i.val, by omega⟩ j else 0 := by
      apply Finset.sum_congr rfl; intro j _
      by_cases hjm : m ≤ j.val
      · simp [hjm]
      · have hzero : M.val ⟨m + i.val, by omega⟩ j = 0 := by
          by_cases hj0 : j.val = 0
          · have heq : j = ⟨0, by omega⟩ := Fin.ext hj0
            rw [heq, hcol0 _ (by dsimp; omega)]
          · exact hbot_left ⟨m + i.val, by omega⟩ (by dsimp; omega) j (by omega) (by omega)
        rw [hzero]; split_ifs <;> rfl
    rw [h0, ← Finset.sum_filter, ← Finset.sum_filter]
    apply Finset.sum_bij (fun j _ => ⟨m + j.val, by omega⟩)
    · intro j hj; rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
    · intro j1 _ j2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro j hj; rw [Finset.mem_filter] at hj
      exact ⟨⟨j.val - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩
    · intro j _; simp [R, extractR, hi0]
  have hR_col0_psum : ∀ t : ℕ, 1 ≤ t → t ≤ r - m →
      (∑ i : Fin (r - m), if i.val < t then R i ⟨0, by omega⟩ else 0) =
      psum (fun i => M.val i ⟨m, by omega⟩) (m + t) := by
    intro t ht1 htr; unfold psum
    rw [sum_lt_split_at (by omega : m < r) (by omega : m < m + t),
        sum_lt_split_zero (by omega : 1 ≤ r - m) (fun i => R i ⟨0, by omega⟩) ht1]
    have htop_sum : (∑ i : Fin r, if i.val < m then M.val i ⟨m, by omega⟩ else 0) = 1 := by
      trans (∑ i : Fin m, M.val ⟨i.val, by omega⟩ ⟨m, by omega⟩)
      · rw [← Finset.sum_filter]; symm
        apply Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩)
        · intro i _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, i.isLt⟩
        · intro i1 _ i2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro i hi; rw [Finset.mem_filter] at hi; exact ⟨⟨i.val, hi.2⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      · exact hcol_m_sum
    have htail : (∑ i : Fin (r - m), if 0 < i.val ∧ i.val < t then R i ⟨0, by omega⟩ else 0) =
        ∑ i : Fin r, if m < i.val ∧ i.val < m + t then M.val i ⟨m, by omega⟩ else 0 := by
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      apply Finset.sum_bij (fun i _ => ⟨m + i.val, by omega⟩)
      · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
      · intro i1 _ i2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro i hi; rw [Finset.mem_filter] at hi
        exact ⟨⟨i.val - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩
      · intro i hi
        have hi0 : i.val ≠ 0 := by have := (Finset.mem_filter.mp hi).2.1; omega
        simp [R, extractR, hi0]
    rw [htop_sum, htail]
    have hR00 : R ⟨0, by omega⟩ ⟨0, by omega⟩ = M.val ⟨m, by omega⟩ ⟨m, by omega⟩ + 1 := by
      simp [R, extractR]
    rw [hR00]; ring
  have hR_colpos_psum : ∀ j : Fin (k - m), j.val ≠ 0 → ∀ t : ℕ, t ≤ r - m →
      (∑ i : Fin (r - m), if i.val < t then R i j else 0) =
      psum (fun i => M.val i ⟨m + j.val, by omega⟩) (m + t) := by
    intro j hj0 t ht; unfold psum
    have h0 : (∑ i : Fin r, if i.val < m + t then M.val i ⟨m + j.val, by omega⟩ else 0) =
        ∑ i : Fin r, if m ≤ i.val ∧ i.val < m + t then M.val i ⟨m + j.val, by omega⟩ else 0 := by
      apply Finset.sum_congr rfl; intro i _
      by_cases him : m ≤ i.val
      · simp [him]
      · rw [htop_right i (by omega) ⟨m + j.val, by omega⟩ (by dsimp; omega)]; split_ifs <;> rfl
    rw [h0, ← Finset.sum_filter, ← Finset.sum_filter]
    apply Finset.sum_bij (fun i _ => ⟨m + i.val, by omega⟩)
    · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
    · intro i1 _ i2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro i hi; rw [Finset.mem_filter] at hi
      exact ⟨⟨i.val - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩
    · intro i _; simp [R, extractR, hj0]
  have hR_col_sum : ∀ j : Fin (k - m), (∑ i : Fin (r - m), R i j) =
      ∑ i : Fin r, M.val i ⟨m + j.val, by omega⟩ := by
    intro j
    by_cases hj0 : j.val = 0
    · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hjeq]
      have h1 := hR_col0_psum (r - m) (by omega) (le_refl _)
      rw [show m + (r - m) = r by omega, psum_full] at h1
      simpa [Fin.is_lt] using h1
    · have h1 := hR_colpos_psum j hj0 (r - m) (le_refl _)
      rw [show m + (r - m) = r by omega, psum_full] at h1
      simpa [Fin.is_lt] using h1
  have hR_rect : IsRectangle R := by
    refine ⟨fun i => ?_, fun j t ht => ?_⟩
    · by_cases hi0 : i.val = 0
      · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hieq]; refine ⟨fun t ht => ?_, Or.inr hR_row0_sum⟩
        by_cases ht0 : t = 0
        · subst ht0; simp
        · rw [hR_row0_psum t (by omega) ht]; exact (M.prop.1.1 _).1 (m + t) (by omega)
      · refine ⟨fun t ht => by rw [hR_rowpos_psum i hi0 t ht]; exact (M.prop.1.1 _).1 (m + t) (by omega), ?_⟩
        rcases (M.prop.1.1 ⟨m + i.val, by omega⟩).2 with hall | h1
        · left; intro j; simp [R, extractR, hi0, hall]
        · right
          have h := hR_rowpos_psum i hi0 (k - m) (le_refl _)
          rw [show m + (k - m) = k by omega, psum_full, h1] at h
          simpa [Fin.is_lt] using h
    · by_cases hj0 : j.val = 0
      · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hjeq]
        by_cases ht0 : t = 0
        · subst ht0; simp
        · rw [hR_col0_psum t (by omega) ht]; exact M.prop.1.2 _ (m + t) (by omega)
      · rw [hR_colpos_psum j hj0 t ht]; exact M.prop.1.2 _ (m + t) (by omega)
  have hR_row0_nz : ∃ j : Fin (k - m), R ⟨0, by omega⟩ j ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 := alt_sum_zero_of_all_zero hall
    rw [hR_row0_sum] at h0; omega
  have hR_nz : (nzRows R).card = d - m := by
    have hsplit_nz : (nzRows M.val).card =
        (nzRows M.val ∩ Finset.univ.filter (fun i : Fin r => i.val < m)).card +
        (nzRows M.val ∩ Finset.univ.filter (fun i : Fin r => m ≤ i.val)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro hi; by_cases h : i.val < m; exact Or.inl ⟨hi, h⟩; exact Or.inr ⟨hi, by omega⟩
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      · rw [Finset.disjoint_left]; intro i h1 h2
        have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
        have := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2; omega
    have htop_card : (nzRows M.val ∩ Finset.univ.filter (fun i : Fin r => i.val < m)).card = m := by
      have hEq_top : {i : Fin r // i ∈ nzRows M.val ∩ Finset.univ.filter (fun i : Fin r => i.val < m)} ≃
          Fin m :=
        { toFun := fun i => ⟨i.val.val, (Finset.mem_filter.mp (Finset.mem_inter.mp i.prop).2).2⟩
          invFun := fun t => ⟨⟨t.val, by omega⟩, Finset.mem_inter.mpr
            ⟨mem_nzRows.mpr (habove_nz ⟨t.val, by omega⟩ t.isLt),
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩⟩⟩
          left_inv := fun _ => by apply Subtype.ext; apply Fin.ext; rfl
          right_inv := fun _ => by apply Fin.ext; rfl }
      rw [← Fintype.card_coe, Fintype.card_congr hEq_top, Fintype.card_fin]
    have hbot_card : (nzRows R).card =
        (nzRows M.val ∩ Finset.univ.filter (fun i : Fin r => m ≤ i.val)).card := by
      have hEq_bot : {i : Fin (r - m) // i ∈ nzRows R} ≃
          {i : Fin r // i ∈ nzRows M.val ∩ Finset.univ.filter (fun i : Fin r => m ≤ i.val)} :=
        { toFun := fun ⟨i, hi⟩ => ⟨⟨m + i.val, by omega⟩, Finset.mem_inter.mpr
            ⟨by by_cases hi0 : i.val = 0
                · exact mem_nzRows.mpr ⟨⟨0, by omega⟩, by
                    have : (⟨m + i.val, by omega⟩ : Fin r) = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [this, hMm0]; decide⟩
                · rcases mem_nzRows.mp hi with ⟨j, hj⟩
                  simp only [R, extractR, hi0, false_and, ↓reduceIte] at hj
                  exact mem_nzRows.mpr ⟨⟨m + j.val, by omega⟩, hj⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩⟩
          invFun := fun ⟨i, hi⟩ => by
            have him : m ≤ i.val := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
            refine ⟨⟨i.val - m, by omega⟩, ?_⟩
            by_cases him_eq : i.val = m
            · have : (⟨i.val - m, by omega⟩ : Fin (r - m)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [this]; exact mem_nzRows.mpr hR_row0_nz
            · rcases mem_nzRows.mp (Finset.mem_inter.mp hi).1 with ⟨j, hj⟩
              have hjm : m ≤ j.val := by
                by_contra hlt
                by_cases hj0 : j.val = 0
                · have : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [this, hcol0 i him_eq] at hj; exact hj rfl
                · rw [hbot_left i him j (by omega) (by omega)] at hj; exact hj rfl
              refine mem_nzRows.mpr ⟨⟨j.val - m, by omega⟩, ?_⟩
              have hi_ne : i.val - m ≠ 0 := by omega
              simp only [R, extractR, hi_ne, false_and, ↓reduceIte]
              have hi1 : (⟨m + (i.val - m), by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
              have hj1 : (⟨m + (j.val - m), by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
              rwa [hi1, hj1]
          left_inv := fun _ => by apply Subtype.ext; apply Fin.ext; dsimp; omega
          right_inv := fun ⟨i, hi⟩ => by
            have him : m ≤ i.val := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
            apply Subtype.ext; apply Fin.ext; dsimp; omega }
      rw [← Fintype.card_coe, Fintype.card_congr hEq_bot, Fintype.card_coe]
    rw [M.prop.2.2, htop_card, ← hbot_card] at hsplit_nz
    omega
  have hR_empty_M : ∀ a : Fin (r - m), (∀ j : Fin (k - m), R a j = 0) →
      a.val ≠ 0 ∧ ∀ j : Fin k, M.val ⟨m + a.val, by omega⟩ j = 0 := by
    intro a ha
    have ha0 : a.val ≠ 0 := by
      intro h0; have : a = ⟨0, by omega⟩ := Fin.ext h0
      rcases hR_row0_nz with ⟨j, hj⟩; rw [← this] at hj; exact hj (ha j)
    refine ⟨ha0, fun j => ?_⟩
    by_cases hjm : m ≤ j.val
    · have := ha ⟨j.val - m, by omega⟩
      simp only [R, extractR, ha0, false_and, ↓reduceIte] at this
      have hj1 : (⟨m + (j.val - m), by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
      rwa [hj1] at this
    · by_cases hj0 : j.val = 0
      · have : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [this, hcol0 _ (by dsimp; omega)]
      · exact hbot_left ⟨m + a.val, by omega⟩ (by dsimp; omega) j (by omega) (by omega)
  have hR_int : Intrinsic312 R := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b c x y z hab hbc hxy hyz ⟨haz, hbx, hcy⟩
      have hz0 : z.val ≠ 0 := by have : x.val < y.val := hxy; have : y.val < z.val := hyz; omega
      have hb0 : b.val ≠ 0 := by have : a.val < b.val := hab; omega
      have hc0 : c.val ≠ 0 := by have : a.val < b.val := hab; have : b.val < c.val := hbc; omega
      simp only [R, extractR, hz0, hb0, hc0, and_false, false_and, ↓reduceIte] at haz hbx hcy
      exact M.prop.2.1.real312 ⟨m + a.val, by omega⟩ ⟨m + b.val, by omega⟩ ⟨m + c.val, by omega⟩
        ⟨m + x.val, by omega⟩ ⟨m + y.val, by omega⟩ ⟨m + z.val, by omega⟩
        (Nat.add_lt_add_left hab m) (Nat.add_lt_add_left hbc m)
        (Nat.add_lt_add_left hxy m) (Nat.add_lt_add_left hyz m) ⟨haz, hbx, hcy⟩
    · intro a b c x y ha0 hab hbc hxy ⟨hbx, hcy⟩
      rcases hR_empty_M a ha0 with ⟨_, haM⟩
      have hb0 : b.val ≠ 0 := by have : a.val < b.val := hab; omega
      have hc0 : c.val ≠ 0 := by have : a.val < b.val := hab; have : b.val < c.val := hbc; omega
      simp only [R, extractR, hb0, hc0, false_and, ↓reduceIte] at hbx hcy
      exact M.prop.2.1.emptyRow312 ⟨m + a.val, by omega⟩ ⟨m + b.val, by omega⟩ ⟨m + c.val, by omega⟩
        ⟨m + x.val, by omega⟩ ⟨m + y.val, by omega⟩ haM
        (Nat.add_lt_add_left hab m) (Nat.add_lt_add_left hbc m) (Nat.add_lt_add_left hxy m) ⟨hbx, hcy⟩
    · intro a b x y z hy0 hab hxy hyz ⟨haz, hbx⟩
      have hz0 : z.val ≠ 0 := by have : x.val < y.val := hxy; have : y.val < z.val := hyz; omega
      have hb0 : b.val ≠ 0 := by have : a.val < b.val := hab; omega
      simp only [R, extractR, hz0, hb0, and_false, false_and, ↓reduceIte] at haz hbx
      rw [hR_col_sum] at hy0
      exact M.prop.2.1.zeroCol312 ⟨m + a.val, by omega⟩ ⟨m + b.val, by omega⟩
        ⟨m + x.val, by omega⟩ ⟨m + y.val, by omega⟩ ⟨m + z.val, by omega⟩ hy0
        (Nat.add_lt_add_left hab m) (Nat.add_lt_add_left hxy m) (Nat.add_lt_add_left hyz m) ⟨haz, hbx⟩
    · intro a b x y ha0 hy0 hab hxy hbx
      rcases hR_empty_M a ha0 with ⟨_, haM⟩
      have hb0 : b.val ≠ 0 := by have : a.val < b.val := hab; omega
      simp only [R, extractR, hb0, false_and, ↓reduceIte] at hbx
      rw [hR_col_sum] at hy0
      exact M.prop.2.1.emptyZero312 ⟨m + a.val, by omega⟩ ⟨m + b.val, by omega⟩
        ⟨m + x.val, by omega⟩ ⟨m + y.val, by omega⟩ haM hy0
        (Nat.add_lt_add_left hab m) (Nat.add_lt_add_left hxy m) hbx
  exact ⟨⟨hU_rect, hU_int, hU_nz⟩, ⟨hR_rect, hR_int, hR_nz⟩, hR_row0_nz⟩

lemma col0_one_glue_rect {r k d m : ℕ} (hm1 : 1 ≤ m) (hmd : m < d) (hdr : d ≤ r) (hdk : d ≤ k)
    (U : ASR m m m) (R : ASR (r - m) (k - m) (d - m))
    (hR0nz : ∃ j : Fin (k - m), R.val ⟨0, by omega⟩ j ≠ 0) :
    IsRectangle (glueUR (by omega) (by omega) U.val R.val) ∧
    (nzRows (glueUR (by omega) (by omega) U.val R.val)).card = d ∧
    (∀ j : Fin k, (∑ i : Fin r, glueUR (by omega) (by omega) U.val R.val i j) =
      if j.val < m then 1 else ∑ i : Fin (r - m), R.val i ⟨j.val - m, by omega⟩) ∧
    glueUR (by omega) (by omega) U.val R.val ⟨m, by omega⟩ ⟨0, by omega⟩ = 1 := by
  set M := glueUR (by omega : m < r) (by omega : m < k) U.val R.val
  have hMm0 : M ⟨m, by omega⟩ ⟨0, by omega⟩ = 1 := by simp [M, glueUR]
  have hU_all_nz : ∀ i : Fin m, ∃ j : Fin m, U.val i j ≠ 0 := by
    have huniv : nzRows U.val = Finset.univ := Finset.eq_univ_of_card _ (by rw [U.prop.2.2, Fintype.card_fin])
    intro i; exact mem_nzRows.mp (by rw [huniv]; exact Finset.mem_univ i)
  have hU_row_sum : ∀ i : Fin m, ∑ j : Fin m, U.val i j = 1 := fun i =>
    rect_row_sum_eq_one U.prop.1 (hU_all_nz i)
  have hU_col_sum : ∀ j : Fin m, ∑ i : Fin m, U.val i j = 1 := by
    have hzc := rect_zero_cols_card U.prop.1; rw [U.prop.2.2] at hzc
    have hempty : zeroCols U.val = ∅ := Finset.card_eq_zero.mp (by omega)
    intro j; rcases rect_col_sum_mem U.prop.1 j with h0 | h1
    · exfalso; have := mem_zeroCols.mpr h0; rw [hempty] at this; exact Finset.notMem_empty j this
    · exact h1
  have hR0_sum1 : ∑ j : Fin (k - m), R.val ⟨0, by omega⟩ j = 1 := rect_row_sum_eq_one R.prop.1 hR0nz
  have hM_row_top : ∀ (i : Fin r) (hi : i.val < m) (t : ℕ), t ≤ k →
      (∑ j : Fin k, if j.val < t then M i j else 0) =
      if t = 0 then 0 else psum (U.val ⟨i.val, hi⟩) (min (t - 1) m) := by
    intro i hi t ht
    by_cases ht0 : t = 0
    · subst ht0; simp
    · rw [if_neg ht0]; unfold psum
      have hflt : (∑ j : Fin k, if j.val < t then M i j else 0) =
          ∑ j : Fin k, if 1 ≤ j.val ∧ j.val ≤ min (t - 1) m then M i j else 0 := by
        apply Finset.sum_congr rfl; intro j _
        by_cases hj0 : j.val = 0
        · simp [M, glueUR, hi, hj0]
        · by_cases hjm : j.val ≤ m
          · have hiff : j.val < t ↔ (1 ≤ j.val ∧ j.val ≤ min (t - 1) m) := by omega
            by_cases hlt : j.val < t
            · rw [if_pos hlt, if_pos (hiff.mp hlt)]
            · rw [if_neg hlt, if_neg (mt hiff.mpr hlt)]
          · simp [M, glueUR, hi, hj0, hjm]
      rw [hflt, ← Finset.sum_filter, ← Finset.sum_filter]
      symm
      apply Finset.sum_bij (fun j _ => ⟨j.val + 1, by omega⟩)
      · intro j hj; rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
      · intro j1 _ j2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro j hj; rw [Finset.mem_filter] at hj
        exact ⟨⟨j.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩
      · intro j _
        have h1 : j.val + 1 ≠ 0 := by omega
        have h2 : j.val + 1 ≤ m := j.isLt
        simp only [M, glueUR, hi, h1, h2, ↓reduceDIte]
        exact congrArg (fun x => U.val ⟨i.val, hi⟩ x) (Fin.ext (by simp))
  have hM_row_m : ∀ t : ℕ, t ≤ k →
      (∑ j : Fin k, if j.val < t then M ⟨m, by omega⟩ j else 0) =
      if t = 0 then 0 else if t ≤ m then 1 else psum (R.val ⟨0, by omega⟩) (t - m) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simp
    · rw [if_neg ht0]
      by_cases htm : t ≤ m
      · rw [if_pos htm]
        have h1 : ∀ j : Fin k, (if j.val < t then M ⟨m, by omega⟩ j else 0) =
            if j = ⟨0, by omega⟩ then 1 else 0 := by
          intro j
          by_cases hj0 : j.val = 0
          · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
            have hlt : j.val < t := by omega
            rw [if_pos hlt, if_pos hjeq, hjeq, hMm0]
          · have hne : j ≠ ⟨0, by omega⟩ := fun h => hj0 (congrArg Fin.val h)
            rw [if_neg hne]
            by_cases hlt : j.val < t
            · have hjm : j.val < m := by omega
              rw [if_pos hlt]; simp [M, glueUR, hj0, hjm]
            · rw [if_neg hlt]
        simp [h1]
      · rw [if_neg htm]; unfold psum
        rw [sum_lt_split_at (by omega : m < k) (by omega : m < t),
            sum_lt_split_zero (by omega : 1 ≤ k - m) (fun j => R.val ⟨0, by omega⟩ j) (by omega : 1 ≤ t - m)]
        have hleft : (∑ j : Fin k, if j.val < m then M ⟨m, by omega⟩ j else 0) = 1 := by
          have h1 : ∀ j : Fin k, (if j.val < m then M ⟨m, by omega⟩ j else 0) =
              if j = ⟨0, by omega⟩ then 1 else 0 := by
            intro j
            by_cases hj0 : j.val = 0
            · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
              have hlt : j.val < m := by omega
              rw [if_pos hlt, if_pos hjeq, hjeq, hMm0]
            · have hne : j ≠ ⟨0, by omega⟩ := fun h => hj0 (congrArg Fin.val h)
              rw [if_neg hne]
              by_cases hlt : j.val < m
              · rw [if_pos hlt]; simp [M, glueUR, hj0, hlt]
              · rw [if_neg hlt]
          simp [h1]
        have htail : (∑ j : Fin (k - m), if 0 < j.val ∧ j.val < t - m then R.val ⟨0, by omega⟩ j else 0) =
            ∑ j : Fin k, if m < j.val ∧ j.val < t then M ⟨m, by omega⟩ j else 0 := by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          apply Finset.sum_bij (fun j _ => ⟨m + j.val, by omega⟩)
          · intro j hj; rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
          · intro j1 _ j2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
          · intro j hj; rw [Finset.mem_filter] at hj
            exact ⟨⟨j.val - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
              Fin.ext (by dsimp; omega)⟩
          · intro j hj
            have hjpos : 0 < j.val := (Finset.mem_filter.mp hj).2.1
            have h1 : ¬ m < m := by omega
            have h2 : m + j.val ≠ 0 := by omega
            have h3 : ¬ m + j.val < m := by omega
            have h4 : m + j.val ≠ m := by omega
            simp only [M, glueUR, h1, h2, h3, h4, and_false, ↓reduceDIte, ↓reduceIte]
            have hi0 : (⟨m - m, by omega⟩ : Fin (r - m)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            have hj1 : (⟨m + j.val - m, by omega⟩ : Fin (k - m)) = j := Fin.ext (by dsimp; omega)
            rw [hi0, hj1]
        rw [hleft, ← htail]
        have hMmm : M ⟨m, by omega⟩ ⟨m, by omega⟩ = R.val ⟨0, by omega⟩ ⟨0, by omega⟩ - 1 := by
          have hm0 : m ≠ 0 := by omega
          simp [M, glueUR, hm0]
        rw [hMmm]; ring
  have hM_row_bot : ∀ (i : Fin r) (hi : m < i.val) (t : ℕ), t ≤ k →
      (∑ j : Fin k, if j.val < t then M i j else 0) =
      if t ≤ m then 0 else psum (R.val ⟨i.val - m, by omega⟩) (t - m) := by
    intro i hi t ht
    by_cases htm : t ≤ m
    · rw [if_pos htm]
      apply Finset.sum_eq_zero; intro j _
      split_ifs with hlt
      · have hjm : j.val < m := by omega
        have hni : ¬ i.val < m := by omega
        have hne : i.val ≠ m := by omega
        by_cases hj0 : j.val = 0 <;> simp [M, glueUR, hni, hj0, hne, hjm]
      · rfl
    · rw [if_neg htm]; unfold psum
      have hflt : (∑ j : Fin k, if j.val < t then M i j else 0) =
          ∑ j : Fin k, if m ≤ j.val ∧ j.val < t then M i j else 0 := by
        apply Finset.sum_congr rfl; intro j _
        by_cases hjm : m ≤ j.val
        · simp [hjm]
        · have hni : ¬ i.val < m := by omega
          have hne : i.val ≠ m := by omega
          have hltm : j.val < m := by omega
          have h0 : M i j = 0 := by by_cases hj0 : j.val = 0 <;> simp [M, glueUR, hni, hj0, hne, hltm]
          rw [h0]; split_ifs <;> rfl
      rw [hflt, ← Finset.sum_filter, ← Finset.sum_filter]
      symm
      apply Finset.sum_bij (fun j _ => ⟨m + j.val, by omega⟩)
      · intro j hj; rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
      · intro j1 _ j2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro j hj; rw [Finset.mem_filter] at hj
        exact ⟨⟨j.val - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩
      · intro j _
        have hni : ¬ i.val < m := by omega
        have hne : ¬ (i.val = m ∧ m + j.val = m) := by omega
        have hj0 : m + j.val ≠ 0 := by omega
        have hjm : ¬ m + j.val < m := by omega
        simp only [M, glueUR, hni, hj0, hjm, hne, ↓reduceDIte, ↓reduceIte]
        exact congrArg (fun x => R.val ⟨i.val - m, by omega⟩ x) (Fin.ext (by dsimp; omega))
  have hM_col_mid : ∀ (j : Fin k) (hj1 : 1 ≤ j.val) (hjm : j.val < m) (t : ℕ), t ≤ r →
      (∑ i : Fin r, if i.val < t then M i j else 0) = psum (fun i => U.val i ⟨j.val - 1, by omega⟩) (min t m) := by
    intro j hj1 hjm t ht; unfold psum
    have hflt : (∑ i : Fin r, if i.val < t then M i j else 0) =
        ∑ i : Fin r, if i.val < min t m then M i j else 0 := by
      apply Finset.sum_congr rfl; intro i _
      by_cases him : i.val < m
      · by_cases hit : i.val < t <;> simp [him, hit]
      · have hnot : ¬ i.val < min t m := by omega
        have hj0 : j.val ≠ 0 := by omega
        simp [hnot, M, glueUR, him, hj0, hjm]
    rw [hflt, ← Finset.sum_filter, ← Finset.sum_filter]
    symm
    apply Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩)
    · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
    · intro i1 _ i2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro i hi; rw [Finset.mem_filter] at hi
      exact ⟨⟨i.val, lt_of_lt_of_le hi.2 (min_le_right t m)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩
    · intro i _
      have hj0 : j.val ≠ 0 := by omega
      have hle : j.val ≤ m := by omega
      simp [M, glueUR, i.isLt, hj0, hle]
  have hM_col_m : ∀ t : ℕ, t ≤ r →
      (∑ i : Fin r, if i.val < t then M i ⟨m, by omega⟩ else 0) =
      if t ≤ m then psum (fun i => U.val i ⟨m - 1, by omega⟩) t
      else psum (fun i => R.val i ⟨0, by omega⟩) (t - m) := by
    intro t ht
    by_cases htm : t ≤ m
    · rw [if_pos htm]; unfold psum
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      symm
      apply Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩)
      · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
      · intro i1 _ i2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i hi; rw [Finset.mem_filter] at hi
        exact ⟨⟨i.val, lt_of_lt_of_le hi.2 htm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩
      · intro i _
        have hm0 : m ≠ 0 := by omega
        simp [M, glueUR, i.isLt, hm0]
    · rw [if_neg htm]; unfold psum
      rw [sum_lt_split_at (by omega : m < r) (by omega : m < t),
          sum_lt_split_zero (by omega : 1 ≤ r - m) (fun i => R.val i ⟨0, by omega⟩) (by omega : 1 ≤ t - m)]
      have htop_sum : (∑ i : Fin r, if i.val < m then M i ⟨m, by omega⟩ else 0) = 1 := by
        trans (∑ i : Fin m, U.val i ⟨m - 1, by omega⟩)
        · rw [← Finset.sum_filter]; symm
          apply Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩)
          · intro i _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, i.isLt⟩
          · intro i1 _ i2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro i hi; rw [Finset.mem_filter] at hi; exact ⟨⟨i.val, hi.2⟩, Finset.mem_univ _, rfl⟩
          · intro i _
            have hm0 : m ≠ 0 := by omega
            simp [M, glueUR, i.isLt, hm0]
        · exact hU_col_sum ⟨m - 1, by omega⟩
      have htail : (∑ i : Fin (r - m), if 0 < i.val ∧ i.val < t - m then R.val i ⟨0, by omega⟩ else 0) =
          ∑ i : Fin r, if m < i.val ∧ i.val < t then M i ⟨m, by omega⟩ else 0 := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        apply Finset.sum_bij (fun i _ => ⟨m + i.val, by omega⟩)
        · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
        · intro i1 _ i2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro i hi; rw [Finset.mem_filter] at hi
          exact ⟨⟨i.val - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩
        · intro i hi
          have hipos : 0 < i.val := (Finset.mem_filter.mp hi).2.1
          have h1 : ¬ m + i.val < m := by omega
          have h2 : m ≠ 0 := by omega
          have h3 : ¬ m < m := by omega
          have h4 : m + i.val ≠ m := by omega
          simp only [M, glueUR, h1, h2, h3, h4, false_and, ↓reduceDIte, ↓reduceIte]
          have hi1 : (⟨m + i.val - m, by omega⟩ : Fin (r - m)) = i := Fin.ext (by dsimp; omega)
          have hj0 : (⟨m - m, by omega⟩ : Fin (k - m)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi1, hj0]
      rw [htop_sum, ← htail]
      have hMmm : M ⟨m, by omega⟩ ⟨m, by omega⟩ = R.val ⟨0, by omega⟩ ⟨0, by omega⟩ - 1 := by
        have hm0 : m ≠ 0 := by omega
        simp [M, glueUR, hm0]
      rw [hMmm]; ring
  have hM_col_right : ∀ (j : Fin k) (hj : m < j.val) (t : ℕ), t ≤ r →
      (∑ i : Fin r, if i.val < t then M i j else 0) =
      if t ≤ m then 0 else psum (fun i => R.val i ⟨j.val - m, by omega⟩) (t - m) := by
    intro j hj t ht
    by_cases htm : t ≤ m
    · rw [if_pos htm]
      apply Finset.sum_eq_zero; intro i _
      split_ifs with hlt
      · have him : i.val < m := by omega
        have hj0 : j.val ≠ 0 := by omega
        have hjm : ¬ j.val ≤ m := by omega
        simp [M, glueUR, him, hj0, hjm]
      · rfl
    · rw [if_neg htm]; unfold psum
      have hflt : (∑ i : Fin r, if i.val < t then M i j else 0) =
          ∑ i : Fin r, if m ≤ i.val ∧ i.val < t then M i j else 0 := by
        apply Finset.sum_congr rfl; intro i _
        by_cases him : m ≤ i.val
        · simp [him]
        · have hlt : i.val < m := by omega
          have hj0 : j.val ≠ 0 := by omega
          have hjm : ¬ j.val ≤ m := by omega
          simp [M, glueUR, hlt, hj0, hjm]
      rw [hflt, ← Finset.sum_filter, ← Finset.sum_filter]
      symm
      apply Finset.sum_bij (fun i _ => ⟨m + i.val, by omega⟩)
      · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
      · intro i1 _ i2 _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro i hi; rw [Finset.mem_filter] at hi
        exact ⟨⟨i.val - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩
      · intro i _
        have h1 : ¬ m + i.val < m := by omega
        have h2 : j.val ≠ 0 := by omega
        have h3 : ¬ j.val < m := by omega
        have h4 : ¬ (m + i.val = m ∧ j.val = m) := by omega
        simp only [M, glueUR, h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte]
        exact congrArg (fun x => R.val x ⟨j.val - m, by omega⟩) (Fin.ext (by dsimp; omega))
  have hM_col_sum : ∀ j : Fin k,
      (∑ i : Fin r, M i j) =
      if j.val < m then 1 else ∑ i : Fin (r - m), R.val i ⟨j.val - m, by omega⟩ := by
    intro j
    have hfull : (∑ i : Fin r, M i j) = ∑ i : Fin r, if i.val < r then M i j else 0 := by
      apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
    by_cases hj0 : j.val = 0
    · have hjm : j.val < m := by omega
      rw [if_pos hjm]
      have heq : (fun i : Fin r => M i j) = fun i => if i = ⟨m, by omega⟩ then (1 : ℤ) else 0 := by
        funext i; dsimp only [M, glueUR]
        by_cases him : i.val < m
        · have hne : i ≠ ⟨m, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [him, hj0, hne]
        · by_cases heq : i.val = m
          · have hieq : i = ⟨m, by omega⟩ := Fin.ext heq; simp [hj0, hieq]
          · have hne : i ≠ ⟨m, by omega⟩ := fun h => heq (congrArg Fin.val h); simp [him, hj0, heq, hne]
      rw [heq]; simp
    · by_cases hjm : j.val < m
      · rw [if_pos hjm, hfull, hM_col_mid j (by omega) hjm r (le_refl r),
            show min r m = m by omega, psum_full, hU_col_sum]
      · rw [if_neg hjm, hfull]
        by_cases hjeq : j.val = m
        · have h1 : j = ⟨m, by omega⟩ := Fin.ext hjeq
          have h2 : (⟨j.val - m, by omega⟩ : Fin (k - m)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h2]
          have h3 : (∑ i : Fin r, if i.val < r then M i j else 0) =
              ∑ i : Fin r, if i.val < r then M i ⟨m, by omega⟩ else 0 :=
            Finset.sum_congr rfl fun i _ => congrArg (fun x => if i.val < r then M i x else 0) h1
          rw [h3, hM_col_m r (le_refl r), if_neg (by omega), psum_full]
        · rw [hM_col_right j (by omega) r (le_refl r), if_neg (by omega), psum_full]
  have hM_rect : IsRectangle M := by
    refine ⟨fun i => ?_, fun j => ?_⟩
    · by_cases him : i.val < m
      · refine ⟨fun t ht => ?_, Or.inr ?_⟩
        · rw [hM_row_top i him t ht]; split_ifs with ht0
          · simp
          · exact (U.prop.1.1 ⟨i.val, him⟩).1 (min (t - 1) m) (min_le_right _ _)
        · have hfull : (∑ j : Fin k, M i j) = ∑ j : Fin k, if j.val < k then M i j else 0 := by
            apply Finset.sum_congr rfl; intro j _; simp [j.isLt]
          rw [hfull, hM_row_top i him k (le_refl k), if_neg (by omega),
              show min (k - 1) m = m by omega, psum_full, hU_row_sum]
      · by_cases heq : i.val = m
        · have hieq : i = ⟨m, by omega⟩ := Fin.ext heq
          rw [hieq]; refine ⟨fun t ht => ?_, Or.inr ?_⟩
          · rw [hM_row_m t ht]; split_ifs with ht0 htm
            · simp
            · simp
            · exact (R.prop.1.1 ⟨0, by omega⟩).1 (t - m) (by omega)
          · have hfull : (∑ j : Fin k, M ⟨m, by omega⟩ j) =
                ∑ j : Fin k, if j.val < k then M ⟨m, by omega⟩ j else 0 := by
              apply Finset.sum_congr rfl; intro j _; simp [j.isLt]
            rw [hfull, hM_row_m k (le_refl k), if_neg (by omega), if_neg (by omega), psum_full, hR0_sum1]
        · have hgt : m < i.val := by omega
          refine ⟨fun t ht => ?_, ?_⟩
          · rw [hM_row_bot i hgt t ht]; split_ifs with htm
            · simp
            · exact (R.prop.1.1 ⟨i.val - m, by omega⟩).1 (t - m) (by omega)
          · rcases (R.prop.1.1 ⟨i.val - m, by omega⟩).2 with hall | h1
            · left; intro j
              have hni : ¬ i.val < m := by omega
              have hne : ¬ (i.val = m ∧ j.val = m) := by omega
              by_cases hj0 : j.val = 0
              · simp [M, glueUR, hni, hj0, heq]
              · by_cases hjm : j.val < m
                · simp [M, glueUR, hni, hj0, hjm]
                · simp [M, glueUR, hni, hj0, hjm, hne, hall]
            · right
              have hfull : (∑ j : Fin k, M i j) = ∑ j : Fin k, if j.val < k then M i j else 0 := by
                apply Finset.sum_congr rfl; intro j _; simp [j.isLt]
              rw [hfull, hM_row_bot i hgt k (le_refl k), if_neg (by omega), psum_full, h1]
    · by_cases hj0 : j.val = 0
      · have heq : (fun i : Fin r => M i j) = fun i => if i = ⟨m, by omega⟩ then (1 : ℤ) else 0 := by
          funext i; dsimp only [M, glueUR]
          by_cases him : i.val < m
          · have hne : i ≠ ⟨m, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            simp [him, hj0, hne]
          · by_cases heq : i.val = m
            · have hieq : i = ⟨m, by omega⟩ := Fin.ext heq; simp [hj0, hieq]
            · have hne : i ≠ ⟨m, by omega⟩ := fun h => heq (congrArg Fin.val h); simp [him, hj0, heq, hne]
        rw [heq]; exact (alt_single_one _).1
      · by_cases hjm : j.val < m
        · intro t ht; rw [hM_col_mid j (by omega) hjm t ht]; exact U.prop.1.2 _ _ (min_le_right _ _)
        · by_cases hjeq : j.val = m
          · have h1 : j = ⟨m, by omega⟩ := Fin.ext hjeq
            rw [h1]; intro t ht; rw [hM_col_m t ht]; split_ifs with htm
            · exact U.prop.1.2 _ t htm
            · exact R.prop.1.2 _ (t - m) (by omega)
          · intro t ht; rw [hM_col_right j (by omega) t ht]; split_ifs with htm
            · simp
            · exact R.prop.1.2 _ (t - m) (by omega)
  have hM_nz : (nzRows M).card = d := by
    rw [rect_nonzero_rows_eq_sum_one_cols hM_rect]
    have hsplit : (oneCols M).card =
        (oneCols M ∩ Finset.univ.filter (fun j : Fin k => j.val < m)).card +
        (oneCols M ∩ Finset.univ.filter (fun j : Fin k => m ≤ j.val)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro hj; by_cases h : j.val < m; exact Or.inl ⟨hj, h⟩; exact Or.inr ⟨hj, by omega⟩
        · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
      · rw [Finset.disjoint_left]; intro j h1 h2
        have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
        have := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2; omega
    have hleft_card : (oneCols M ∩ Finset.univ.filter (fun j : Fin k => j.val < m)).card = m := by
      have hEq : {j : Fin k // j ∈ oneCols M ∩ Finset.univ.filter (fun j : Fin k => j.val < m)} ≃ Fin m :=
        { toFun := fun j => ⟨j.val.val, (Finset.mem_filter.mp (Finset.mem_inter.mp j.prop).2).2⟩
          invFun := fun t => ⟨⟨t.val, by omega⟩, Finset.mem_inter.mpr
            ⟨by rw [mem_oneCols, hM_col_sum, if_pos t.isLt],
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩⟩⟩
          left_inv := fun _ => by apply Subtype.ext; apply Fin.ext; rfl
          right_inv := fun _ => by apply Fin.ext; rfl }
      rw [← Fintype.card_coe, Fintype.card_congr hEq, Fintype.card_fin]
    have hright_card : (oneCols M ∩ Finset.univ.filter (fun j : Fin k => m ≤ j.val)).card = (oneCols R.val).card := by
      have hEq : {j : Fin k // j ∈ oneCols M ∩ Finset.univ.filter (fun j : Fin k => m ≤ j.val)} ≃
          {j : Fin (k - m) // j ∈ oneCols R.val} :=
        { toFun := fun ⟨j, hj⟩ => by
            have hjm : m ≤ j.val := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
            refine ⟨⟨j.val - m, by omega⟩, ?_⟩
            have h1 := mem_oneCols.mp (Finset.mem_inter.mp hj).1
            rw [hM_col_sum j, if_neg (by omega)] at h1
            exact mem_oneCols.mpr h1
          invFun := fun ⟨j, hj⟩ => ⟨⟨m + j.val, by omega⟩, Finset.mem_inter.mpr
            ⟨by rw [mem_oneCols, hM_col_sum, if_neg (by dsimp; omega)]
                have h1 : (⟨m + j.val - m, by omega⟩ : Fin (k - m)) = j := Fin.ext (by dsimp; omega)
                rw [h1]; exact mem_oneCols.mp hj,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩⟩
          left_inv := fun ⟨j, hj⟩ => by
            have hjm : m ≤ j.val := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
            apply Subtype.ext; apply Fin.ext; dsimp; omega
          right_inv := fun _ => by apply Subtype.ext; apply Fin.ext; dsimp; omega }
      rw [← Fintype.card_coe, Fintype.card_congr hEq, Fintype.card_coe]
    rw [hsplit, hleft_card, hright_card, ← rect_nonzero_rows_eq_sum_one_cols R.prop.1, R.prop.2.2]
    omega
  exact ⟨hM_rect, hM_nz, hM_col_sum, hMm0⟩

lemma col0_one_glue_int {r k d m : ℕ} (hm1 : 1 ≤ m) (hmd : m < d) (hdr : d ≤ r) (hdk : d ≤ k)
    (U : ASR m m m) (R : ASR (r - m) (k - m) (d - m))
    (hM_col_sum : ∀ j : Fin k, (∑ i : Fin r, glueUR (by omega) (by omega) U.val R.val i j) =
      if j.val < m then 1 else ∑ i : Fin (r - m), R.val i ⟨j.val - m, by omega⟩) :
    Intrinsic312 (glueUR (by omega) (by omega) U.val R.val) := by
  set M := glueUR (by omega : m < r) (by omega : m < k) U.val R.val
  have hMm0 : M ⟨m, by omega⟩ ⟨0, by omega⟩ = 1 := by simp [M, glueUR]
  have hU_all_nz : ∀ i : Fin m, ∃ j : Fin m, U.val i j ≠ 0 := by
    have huniv : nzRows U.val = Finset.univ := Finset.eq_univ_of_card _ (by rw [U.prop.2.2, Fintype.card_fin])
    intro i; exact mem_nzRows.mp (by rw [huniv]; exact Finset.mem_univ i)
  have hR00_01 : R.val ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 ∨ R.val ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 :=
    alt_no_neg_at_zero (R.prop.1.1 ⟨0, by omega⟩).1 ⟨0, by omega⟩ rfl
  have hM_empty : ∀ a : Fin r, (∀ j : Fin k, M a j = 0) →
      m < a.val ∧ ∀ j : Fin (k - m), R.val ⟨a.val - m, by omega⟩ j = 0 := by
    intro a ha
    have ha_ge : m ≤ a.val := by
      by_contra hlt; push Not at hlt
      rcases hU_all_nz ⟨a.val, hlt⟩ with ⟨j, hj⟩
      have h1 := ha ⟨j.val + 1, by omega⟩
      have hj0 : j.val + 1 ≠ 0 := by omega
      have hjm : j.val + 1 ≤ m := j.isLt
      simp only [M, glueUR, hlt, hj0, hjm, ↓reduceDIte] at h1
      have : (⟨j.val + 1 - 1, by omega⟩ : Fin m) = j := Fin.ext (by simp)
      rw [this] at h1; exact hj h1
    have ha_gt : m < a.val := by
      by_contra hle
      have haeq : a = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
      have h1 : M ⟨m, by omega⟩ ⟨0, by omega⟩ = 0 := by rw [← haeq]; exact ha ⟨0, by omega⟩
      omega
    refine ⟨ha_gt, fun j => ?_⟩
    have h1 := ha ⟨m + j.val, by omega⟩
    have hni : ¬ a.val < m := by omega
    have hj0 : m + j.val ≠ 0 := by omega
    have hjm : ¬ m + j.val < m := by omega
    have hne : ¬ (a.val = m ∧ m + j.val = m) := by omega
    simp only [M, glueUR, hni, hj0, hjm, hne, ↓reduceDIte, ↓reduceIte] at h1
    have hj1 : (⟨m + j.val - m, by omega⟩ : Fin (k - m)) = j := Fin.ext (by dsimp; omega)
    rwa [hj1] at h1
  have hM_one_top : ∀ (i : Fin r) (j : Fin k) (hi : i.val < m), M i j = 1 →
      ∃ (hj1 : 1 ≤ j.val) (hjm : j.val ≤ m), U.val ⟨i.val, hi⟩ ⟨j.val - 1, by omega⟩ = 1 := by
    intro i j hi h1
    simp only [M, glueUR, hi, ↓reduceDIte] at h1
    by_cases hj0 : j.val = 0
    · simp [hj0] at h1
    · simp only [hj0, ↓reduceDIte] at h1
      by_cases hjm : j.val ≤ m
      · simp only [hjm, ↓reduceDIte] at h1; exact ⟨by omega, hjm, h1⟩
      · simp [hjm] at h1
  have hM_one_bot : ∀ (i : Fin r) (j : Fin k) (hi : m < i.val), M i j = 1 →
      m ≤ j.val ∧ R.val ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩ = 1 := by
    intro i j hi h1
    have hni : ¬ i.val < m := by omega
    have hne : i.val ≠ m := by omega
    simp only [M, glueUR, hni, ↓reduceDIte] at h1
    by_cases hj0 : j.val = 0
    · simp [hj0, hne] at h1
    · simp only [hj0, ↓reduceDIte] at h1
      by_cases hjm : j.val < m
      · simp [hjm] at h1
      · simp only [hjm, ↓reduceDIte, hne, false_and, ↓reduceIte] at h1
        exact ⟨by omega, h1⟩
  have hM_one_ge : ∀ (i : Fin r) (j : Fin k), m ≤ i.val → m ≤ j.val → M i j = 1 →
      R.val ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩ = 1 := by
    intro i j hi hj h1
    have hni : ¬ i.val < m := by omega
    have hj0 : j.val ≠ 0 := by omega
    have hnj : ¬ j.val < m := by omega
    simp only [M, glueUR, hni, hj0, hnj, ↓reduceDIte] at h1
    split_ifs at h1 with hboth
    · rcases hR00_01 with h | h <;> omega
    · exact h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c x y z hab hbc hxy hyz ⟨haz, hbx, hcy⟩
    by_cases ham : a.val < m
    · rcases hM_one_top a z ham haz with ⟨hz1, hzm, hazU⟩
      have hym : y.val < m := by have : y.val < z.val := hyz; omega
      have hy1 : 1 ≤ y.val := by have : x.val < y.val := hxy; omega
      have hcm : c.val < m := by
        by_contra hge
        have hcgt : m < c.val := by
          by_contra hle; have hj0 : y.val ≠ 0 := by omega
          simp [M, glueUR, hge, hj0, hym] at hcy
        rcases hM_one_bot c y hcgt hcy with ⟨hym', _⟩; omega
      have hbm : b.val < m := lt_trans hbc hcm
      rcases hM_one_top b x hbm hbx with ⟨hx1, hxm, hbxU⟩
      rcases hM_one_top c y hcm hcy with ⟨_, hym', hcyU⟩
      exact U.prop.2.1.real312 ⟨a.val, ham⟩ ⟨b.val, hbm⟩ ⟨c.val, hcm⟩
        ⟨x.val - 1, by omega⟩ ⟨y.val - 1, by omega⟩ ⟨z.val - 1, by omega⟩
        hab hbc (by change x.val - 1 < y.val - 1; have : x.val < y.val := hxy; omega)
        (by change y.val - 1 < z.val - 1; have : y.val < z.val := hyz; omega) ⟨hazU, hbxU, hcyU⟩
    · have hbm : m < b.val := by have : a.val < b.val := hab; omega
      have hcm : m < c.val := by have : b.val < c.val := hbc; omega
      rcases hM_one_bot b x hbm hbx with ⟨hxm, hbxR⟩
      have hym : m ≤ y.val := by have : x.val < y.val := hxy; omega
      have hzm : m ≤ z.val := by have : y.val < z.val := hyz; omega
      have hazR := hM_one_ge a z (by omega) hzm haz
      have hcyR := hM_one_ge c y (by omega) hym hcy
      exact R.prop.2.1.real312 ⟨a.val - m, by omega⟩ ⟨b.val - m, by omega⟩ ⟨c.val - m, by omega⟩
        ⟨x.val - m, by omega⟩ ⟨y.val - m, by omega⟩ ⟨z.val - m, by omega⟩
        (by change a.val - m < b.val - m; have : a.val < b.val := hab; omega)
        (by change b.val - m < c.val - m; have : b.val < c.val := hbc; omega)
        (by change x.val - m < y.val - m; have : x.val < y.val := hxy; omega)
        (by change y.val - m < z.val - m; have : y.val < z.val := hyz; omega) ⟨hazR, hbxR, hcyR⟩
  · intro a b c x y ha0 hab hbc hxy ⟨hbx, hcy⟩
    rcases hM_empty a ha0 with ⟨ham, haR⟩
    have hbm : m < b.val := by have : a.val < b.val := hab; omega
    have hcm : m < c.val := by have : b.val < c.val := hbc; omega
    rcases hM_one_bot b x hbm hbx with ⟨hxm, hbxR⟩
    rcases hM_one_bot c y hcm hcy with ⟨hym, hcyR⟩
    exact R.prop.2.1.emptyRow312 ⟨a.val - m, by omega⟩ ⟨b.val - m, by omega⟩ ⟨c.val - m, by omega⟩
      ⟨x.val - m, by omega⟩ ⟨y.val - m, by omega⟩ haR
      (by change a.val - m < b.val - m; have : a.val < b.val := hab; omega)
      (by change b.val - m < c.val - m; have : b.val < c.val := hbc; omega)
      (by change x.val - m < y.val - m; have : x.val < y.val := hxy; omega) ⟨hbxR, hcyR⟩
  · intro a b x y z hy0 hab hxy hyz ⟨haz, hbx⟩
    rw [hM_col_sum y] at hy0
    have hym : m ≤ y.val := by by_contra hlt; rw [if_pos (by omega)] at hy0; omega
    rw [if_neg (by omega)] at hy0
    have hzm : m < z.val := by have : y.val < z.val := hyz; omega
    have ham : m ≤ a.val := by
      by_contra hlt; rcases hM_one_top a z (by omega) haz with ⟨_, hle, _⟩; omega
    have hbm : m < b.val := by have : a.val < b.val := hab; omega
    rcases hM_one_bot b x hbm hbx with ⟨hxm, hbxR⟩
    have hazR := hM_one_ge a z ham (by omega) haz
    exact R.prop.2.1.zeroCol312 ⟨a.val - m, by omega⟩ ⟨b.val - m, by omega⟩
      ⟨x.val - m, by omega⟩ ⟨y.val - m, by omega⟩ ⟨z.val - m, by omega⟩ hy0
      (by change a.val - m < b.val - m; have : a.val < b.val := hab; omega)
      (by change x.val - m < y.val - m; have : x.val < y.val := hxy; omega)
      (by change y.val - m < z.val - m; have : y.val < z.val := hyz; omega) ⟨hazR, hbxR⟩
  · intro a b x y ha0 hy0 hab hxy hbx
    rcases hM_empty a ha0 with ⟨ham, haR⟩
    have hbm : m < b.val := by have : a.val < b.val := hab; omega
    rcases hM_one_bot b x hbm hbx with ⟨hxm, hbxR⟩
    have hym : m ≤ y.val := by have : x.val < y.val := hxy; omega
    rw [hM_col_sum y, if_neg (by omega)] at hy0
    exact R.prop.2.1.emptyZero312 ⟨a.val - m, by omega⟩ ⟨b.val - m, by omega⟩
      ⟨x.val - m, by omega⟩ ⟨y.val - m, by omega⟩ haR hy0
      (by change a.val - m < b.val - m; have : a.val < b.val := hab; omega)
      (by change x.val - m < y.val - m; have : x.val < y.val := hxy; omega) hbxR

lemma card_col0_one_at {r k d m : ℕ} (hm1 : 1 ≤ m) (hmd : m < d) (hdr : d ≤ r) (hdk : d ≤ k)
    (hcase : d = r ∨ d < k) :
    Nat.card {M : ASR r k d // M.val ⟨m, by omega⟩ ⟨0, by omega⟩ = 1} =
      countRectangles m m m *
        Nat.card {R : ASR (r - m) (k - m) (d - m) // ∃ j : Fin (k - m), R.val ⟨0, by omega⟩ j ≠ 0} := by
  rw [countRectangles_eq_card_ASR]
  have hEq : {M : ASR r k d // M.val ⟨m, by omega⟩ ⟨0, by omega⟩ = 1} ≃
      ASR m m m × {R : ASR (r - m) (k - m) (d - m) // ∃ j : Fin (k - m), R.val ⟨0, by omega⟩ j ≠ 0} :=
    { toFun := fun M =>
        let h := col0_one_extract hm1 hmd hdr hdk hcase M.val M.prop
        (⟨extractU (by omega) (by omega) M.val.val, h.1⟩,
         ⟨⟨extractR (by omega) (by omega) M.val.val, h.2.1⟩, h.2.2⟩)
      invFun := fun ⟨U, R⟩ =>
        let hr := col0_one_glue_rect hm1 hmd hdr hdk U R.val R.prop
        let hi := col0_one_glue_int hm1 hmd hdr hdk U R.val hr.2.2.1
        ⟨⟨glueUR (by omega) (by omega) U.val R.val.val, hr.1, hi, hr.2.1⟩, hr.2.2.2⟩
      left_inv := fun M => by
        apply Subtype.ext; apply Subtype.ext; ext i j
        change glueUR (by omega) (by omega) (extractU (by omega) (by omega) M.val.val)
          (extractR (by omega) (by omega) M.val.val) i j = M.val.val i j
        rcases col0_one_struct hm1 hmd hdr hdk hcase M.val M.prop with
          ⟨hcol0, _, htop_right, hbot_left, _⟩
        dsimp only [glueUR, extractU, extractR]
        by_cases hi : i.val < m
        · simp only [hi, ↓reduceDIte]
          by_cases hj0 : j.val = 0
          · simp only [hj0, ↓reduceDIte]
            have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
            rw [hjeq, hcol0 i (by omega)]
          · simp only [hj0, ↓reduceDIte]
            by_cases hjm : j.val ≤ m
            · simp only [hjm, ↓reduceDIte]
              exact congrArg (fun x => M.val.val i x) (Fin.ext (by dsimp; omega))
            · simp only [hjm, ↓reduceDIte]
              exact (htop_right i hi j (by omega)).symm
        · simp only [hi, ↓reduceDIte]
          by_cases hj0 : j.val = 0
          · simp only [hj0, ↓reduceDIte]
            have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
            by_cases him : i.val = m
            · simp only [him, ↓reduceIte]
              have hieq : i = ⟨m, by omega⟩ := Fin.ext him
              have heq : M.val.val i j = M.val.val ⟨m, by omega⟩ ⟨0, by omega⟩ :=
                congrArg₂ (fun x y => M.val.val x y) hieq hjeq
              rw [heq, M.prop]
            · simp only [him, ↓reduceIte]
              have heq : M.val.val i j = M.val.val i ⟨0, by omega⟩ := congrArg (M.val.val i) hjeq
              rw [heq, hcol0 i him]
          · simp only [hj0, ↓reduceDIte]
            by_cases hjm : j.val < m
            · simp only [hjm, ↓reduceDIte]
              exact (hbot_left i (by omega) j (by omega) hjm).symm
            · simp only [hjm, ↓reduceDIte]
              by_cases hboth : i.val = m ∧ j.val = m
              · rw [if_pos hboth]
                simp only [and_self, ↓reduceIte]
                have hieq : i = ⟨m, by omega⟩ := Fin.ext hboth.1
                have hjeq : j = ⟨m, by omega⟩ := Fin.ext hboth.2
                have heq : M.val.val i j = M.val.val ⟨m, by omega⟩ ⟨m, by omega⟩ :=
                  congrArg₂ (fun x y => M.val.val x y) hieq hjeq
                rw [heq]; ring
              · rw [if_neg hboth]
                have hnot : ¬ ((⟨i.val - m, by omega⟩ : Fin (r - m)).val = 0 ∧
                    (⟨j.val - m, by omega⟩ : Fin (k - m)).val = 0) := by dsimp; omega
                rw [if_neg hnot]
                have hi1 : (⟨m + (i.val - m), by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
                have hj1 : (⟨m + (j.val - m), by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
                exact congrArg₂ (fun x y => M.val.val x y) hi1 hj1
      right_inv := fun ⟨U, R⟩ => by
        apply Prod.ext
        · apply Subtype.ext; ext i j
          change extractU (by omega) (by omega) (glueUR (by omega) (by omega) U.val R.val.val) i j = U.val i j
          have h1 : j.val + 1 ≠ 0 := by omega
          have h2 : j.val + 1 ≤ m := j.isLt
          simp only [extractU, glueUR, i.isLt, h1, h2, ↓reduceDIte]
          exact congrArg (fun x => U.val i x) (Fin.ext (by simp))
        · apply Subtype.ext; apply Subtype.ext; ext i j
          change extractR (by omega) (by omega) (glueUR (by omega) (by omega) U.val R.val.val) i j = R.val.val i j
          dsimp only [extractR, glueUR]
          by_cases hboth : i.val = 0 ∧ j.val = 0
          · rw [if_pos hboth]
            have hm0 : m ≠ 0 := by omega
            have hni : ¬ m < m := by omega
            rw [dif_neg hni, dif_neg hm0, dif_neg hni, if_pos ⟨rfl, rfl⟩]
            have hi0 : i = ⟨0, by omega⟩ := Fin.ext hboth.1
            have hj0 : j = ⟨0, by omega⟩ := Fin.ext hboth.2
            have heq : R.val.val i j = R.val.val ⟨0, by omega⟩ ⟨0, by omega⟩ :=
              congrArg₂ (fun x y => R.val.val x y) hi0 hj0
            rw [heq]; ring
          · rw [if_neg hboth]
            have h1 : ¬ m + i.val < m := by omega
            have h2 : m + j.val ≠ 0 := by omega
            have h3 : ¬ m + j.val < m := by omega
            have h4 : ¬ (m + i.val = m ∧ m + j.val = m) := by omega
            rw [dif_neg h1, dif_neg h2, dif_neg h3, if_neg h4]
            have hi1 : (⟨m + i.val - m, by omega⟩ : Fin (r - m)) = i := Fin.ext (by dsimp; omega)
            have hj1 : (⟨m + j.val - m, by omega⟩ : Fin (k - m)) = j := Fin.ext (by dsimp; omega)
            exact congrArg₂ (fun x y => R.val.val x y) hi1 hj1 }
  rw [Nat.card_congr hEq, Nat.card_prod]

lemma count_first_col_decomp {r k d : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hdr : d ≤ r) (hdk : d ≤ k) (hcase : d = r ∨ d < k) :
    countRectangles r k d =
      countRectangles r (k - 1) d +
      countRectangles (r - 1) (k - 1) (d - 1) +
      ∑ m : Fin (d - 1),
        countRectangles (m.val + 1) (m.val + 1) (m.val + 1) *
          Nat.card {R : ASR (r - (m.val + 1)) (k - (m.val + 1)) (d - (m.val + 1)) //
            ∃ j : Fin (k - (m.val + 1)), R.val ⟨0, by omega⟩ j ≠ 0} := by
  rw [countRectangles_eq_card_ASR]
  have hcol0_cases : ∀ M : ASR r k d,
      (∀ i : Fin r, M.val i ⟨0, by omega⟩ = 0) ∨
      M.val ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 ∨
      ∃ m : Fin (d - 1), M.val ⟨m.val + 1, by omega⟩ ⟨0, by omega⟩ = 1 := by
    intro M
    have h01 : ∀ i : Fin r, M.val i ⟨0, by omega⟩ = 0 ∨ M.val i ⟨0, by omega⟩ = 1 := fun i =>
      alt_no_neg_at_zero (M.prop.1.1 i).1 ⟨0, by omega⟩ rfl
    rcases rect_col_sum_mem M.prop.1 ⟨0, by omega⟩ with h0 | h1
    · left; intro i
      rcases h01 i with hi0 | hi1
      · exact hi0
      · exfalso
        have hge1 : 1 ≤ ∑ x : Fin r, M.val x ⟨0, by omega⟩ := by
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => M.val x ⟨0, by omega⟩)
            (Finset.subset_univ ({i} : Finset (Fin r)))
            (fun x _ _ => by rcases h01 x with hx | hx <;> omega)
          simpa [hi1] using hle
        omega
    · right
      rcases (sum_eq_one_unique_of_zero_one h01 h1).exists with ⟨m, hm1⟩
      by_cases hm0 : m.val = 0
      · left; have : m = ⟨0, by omega⟩ := Fin.ext hm0; rwa [← this]
      · right
        have hmd : m.val < d := col0_one_implies_lt_d hk hcase M m hm1
        refine ⟨⟨m.val - 1, by omega⟩, ?_⟩
        have : (⟨m.val - 1 + 1, by omega⟩ : Fin r) = m := Fin.ext (by dsimp; omega)
        rwa [this]
  have hPart : ASR r k d ≃
      Sum (Sum {M : ASR r k d // ∀ i : Fin r, M.val i ⟨0, by omega⟩ = 0}
               {M : ASR r k d // M.val ⟨0, by omega⟩ ⟨0, by omega⟩ = 1})
          (Σ m : Fin (d - 1), {M : ASR r k d // M.val ⟨m.val + 1, by omega⟩ ⟨0, by omega⟩ = 1}) :=
    open scoped Classical in
    { toFun := fun M =>
        if h0 : ∀ i : Fin r, M.val i ⟨0, by omega⟩ = 0 then Sum.inl (Sum.inl ⟨M, h0⟩)
        else if h1 : M.val ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 then Sum.inl (Sum.inr ⟨M, h1⟩)
        else
          have hex : ∃ m : Fin (d - 1), M.val ⟨m.val + 1, by omega⟩ ⟨0, by omega⟩ = 1 := by
            rcases hcol0_cases M with ha | hb | hc
            · exact absurd ha h0
            · exact absurd hb h1
            · exact hc
          Sum.inr ⟨Classical.choose hex, ⟨M, Classical.choose_spec hex⟩⟩
      invFun := fun s =>
        match s with
        | Sum.inl (Sum.inl M) => M.val
        | Sum.inl (Sum.inr M) => M.val
        | Sum.inr ⟨_, M⟩ => M.val
      left_inv := fun M => by
        dsimp only
        split_ifs <;> rfl
      right_inv := fun s => by
        rcases s with (⟨M, h0⟩ | ⟨M, h1⟩) | ⟨m, ⟨M, hm⟩⟩
        · simp [h0]
        · have hnot0 : ¬ ∀ i : Fin r, M.val i ⟨0, by omega⟩ = 0 := fun h => by have := h ⟨0, by omega⟩; omega
          simp [hnot0, h1]
        · have hnot0 : ¬ ∀ i : Fin r, M.val i ⟨0, by omega⟩ = 0 := fun h => by
            have := h ⟨m.val + 1, by omega⟩; omega
          have hnot1 : ¬ M.val ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := fun h => by
            have := rect_col0_unique_one M.prop.1 hk hm ⟨0, by omega⟩
              (fun heq => by have := congrArg Fin.val heq; dsimp at this; omega)
            omega
          simp only [hnot0, hnot1, ↓reduceDIte]
          congr 1
          have hex : ∃ m' : Fin (d - 1), M.val ⟨m'.val + 1, by omega⟩ ⟨0, by omega⟩ = 1 := ⟨m, hm⟩
          have hmeq : Classical.choose hex = m := by
            by_contra hne
            have hspec := Classical.choose_spec hex
            have h0 := rect_col0_unique_one M.prop.1 hk hm ⟨(Classical.choose hex).val + 1, by omega⟩
              (fun heq => hne (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)))
            omega
          have hsig : ∀ (m1 m2 : Fin (d - 1)) (h : m1 = m2)
              (x1 : {M : ASR r k d // M.val ⟨m1.val + 1, by omega⟩ ⟨0, by omega⟩ = 1})
              (x2 : {M : ASR r k d // M.val ⟨m2.val + 1, by omega⟩ ⟨0, by omega⟩ = 1}),
              x1.val = x2.val →
              (⟨m1, x1⟩ : Σ m : Fin (d - 1), {M : ASR r k d // M.val ⟨m.val + 1, by omega⟩ ⟨0, by omega⟩ = 1}) =
              ⟨m2, x2⟩ := by
            rintro m0 _ rfl x1 x2 hx; have : x1 = x2 := Subtype.ext hx; subst this; rfl
          exact hsig _ m hmeq _ _ rfl }
  have hfin_sig : ∀ m : Fin (d - 1),
      Finite {M : ASR r k d // M.val ⟨m.val + 1, by omega⟩ ⟨0, by omega⟩ = 1} := fun _ => inferInstance
  let _ := Fintype.ofFinite {M : ASR r k d // ∀ i : Fin r, M.val i ⟨0, by omega⟩ = 0}
  let _ := Fintype.ofFinite {M : ASR r k d // M.val ⟨0, by omega⟩ ⟨0, by omega⟩ = 1}
  let _ : ∀ m : Fin (d - 1), Fintype {M : ASR r k d // M.val ⟨m.val + 1, by omega⟩ ⟨0, by omega⟩ = 1} :=
    fun _ => Fintype.ofFinite _
  rw [Nat.card_congr hPart, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      card_col0_zero hk, card_entry00_one hr hk hd, @nat_card_sigma_fin _ _ hfin_sig]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  exact card_col0_one_at (by omega) (by have := m.isLt; omega) hdr hdk hcase

lemma card_row0_nz_of_full {r k : ℕ} (hr : 1 ≤ r) :
    Nat.card {R : ASR r k r // ∃ j : Fin k, R.val ⟨0, by omega⟩ j ≠ 0} = countRectangles r k r := by
  rw [countRectangles_eq_card_ASR]
  have hEq : {R : ASR r k r // ∃ j : Fin k, R.val ⟨0, by omega⟩ j ≠ 0} ≃ ASR r k r :=
    { toFun := fun R => R.val
      invFun := fun R => ⟨R, by
        have huniv : nzRows R.val = Finset.univ := Finset.eq_univ_of_card _ (by rw [R.prop.2.2, Fintype.card_fin])
        exact mem_nzRows.mp (by rw [huniv]; exact Finset.mem_univ (⟨0, by omega⟩ : Fin r))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr hEq]

lemma count_diag {n : ℕ} (hn : 1 ≤ n) :
    countRectangles n n n =
      countRectangles (n - 1) (n - 1) (n - 1) +
      ∑ i ∈ Finset.Icc 2 n,
        countRectangles (i - 1) (i - 1) (i - 1) *
          countRectangles (n + 1 - i) (n + 1 - i) (n + 1 - i) := by
  have h := count_first_col_decomp (r := n) (k := n) (d := n) hn hn hn (le_refl n) (le_refl n) (Or.inl rfl)
  rw [countRectangles_eq_zero_of_gt_cols (by omega : n - 1 < n), zero_add] at h
  rw [h]; congr 1
  apply Finset.sum_bij (fun (m : Fin (n - 1)) _ => m.val + 2)
  · intro m _; rw [Finset.mem_Icc]; have := m.isLt; omega
  · intro m1 _ m2 _ heq; exact Fin.ext (by omega)
  · intro i hi; rw [Finset.mem_Icc] at hi; exact ⟨⟨i - 2, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro m _
    have hmlt := m.isLt
    rw [card_row0_nz_of_full (by omega : 1 ≤ n - (m.val + 1))]
    rw [show m.val + 2 - 1 = m.val + 1 by omega, show n + 1 - (m.val + 2) = n - (m.val + 1) by omega]

lemma count_prop42 {r k : ℕ} (hr : 1 ≤ r) (hrk : r < k) :
    countRectangles r k r =
      countRectangles r (k - 1) r +
      countRectangles (r - 1) (k - 1) (r - 1) +
      ∑ i ∈ Finset.Icc 2 r,
        countRectangles (i - 1) (i - 1) (i - 1) *
          countRectangles (r + 1 - i) (k + 1 - i) (r + 1 - i) := by
  have h := count_first_col_decomp (r := r) (k := k) (d := r) hr (by omega) hr (le_refl r) (by omega) (Or.inl rfl)
  rw [h]; congr 1
  apply Finset.sum_bij (fun (m : Fin (r - 1)) _ => m.val + 2)
  · intro m _; rw [Finset.mem_Icc]; have := m.isLt; omega
  · intro m1 _ m2 _ heq; exact Fin.ext (by omega)
  · intro i hi; rw [Finset.mem_Icc] at hi; exact ⟨⟨i - 2, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro m _
    have hmlt := m.isLt
    rw [card_row0_nz_of_full (by omega : 1 ≤ r - (m.val + 1))]
    rw [show m.val + 2 - 1 = m.val + 1 by omega, show r + 1 - (m.val + 2) = r - (m.val + 1) by omega,
        show k + 1 - (m.val + 2) = k - (m.val + 1) by omega]

lemma count_thm44 {r k d : ℕ} (hd : 1 ≤ d) (hdr : d < r) (hdk : d < k) :
    (countRectangles r k d : ℤ) =
      (countRectangles r (k - 1) d : ℤ) +
      (countRectangles (r - 1) (k - 1) (d - 1) : ℤ) +
      ∑ i ∈ Finset.Icc 2 d,
        (countRectangles (i - 1) (i - 1) (i - 1) : ℤ) *
          ((countRectangles (r + 1 - i) (k + 1 - i) (d + 1 - i) : ℤ) -
            ((r - i).choose (d + 1 - i) : ℤ)) := by
  have h := count_first_col_decomp (r := r) (k := k) (d := d) (by omega) (by omega) hd (by omega) (by omega) (Or.inr hdk)
  have hZ : (countRectangles r k d : ℤ) =
      (countRectangles r (k - 1) d : ℤ) +
      (countRectangles (r - 1) (k - 1) (d - 1) : ℤ) +
      ∑ m : Fin (d - 1),
        (countRectangles (m.val + 1) (m.val + 1) (m.val + 1) : ℤ) *
          (Nat.card {R : ASR (r - (m.val + 1)) (k - (m.val + 1)) (d - (m.val + 1)) //
            ∃ j : Fin (k - (m.val + 1)), R.val ⟨0, by omega⟩ j ≠ 0} : ℤ) := by
    exact_mod_cast h
  rw [hZ]; congr 1
  apply Finset.sum_bij (fun (m : Fin (d - 1)) _ => m.val + 2)
  · intro m _; rw [Finset.mem_Icc]; have := m.isLt; omega
  · intro m1 _ m2 _ heq; exact Fin.ext (by omega)
  · intro i hi; rw [Finset.mem_Icc] at hi; exact ⟨⟨i - 2, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro m _
    have hmlt := m.isLt
    rw [show m.val + 2 - 1 = m.val + 1 by omega, show r + 1 - (m.val + 2) = r - (m.val + 1) by omega,
        show k + 1 - (m.val + 2) = k - (m.val + 1) by omega, show d + 1 - (m.val + 2) = d - (m.val + 1) by omega,
        show r - (m.val + 2) = r - (m.val + 1) - 1 by omega]
    congr 1
    have hadd := nat_card_subtype_add_compl (α := ASR (r - (m.val + 1)) (k - (m.val + 1)) (d - (m.val + 1)))
      (fun R => ∃ j : Fin (k - (m.val + 1)), R.val ⟨0, by omega⟩ j ≠ 0)
    have hcompl_eq :
        Nat.card {R : ASR (r - (m.val + 1)) (k - (m.val + 1)) (d - (m.val + 1)) //
          ¬ ∃ j : Fin (k - (m.val + 1)), R.val ⟨0, by omega⟩ j ≠ 0} =
        (r - (m.val + 1) - 1).choose (d - (m.val + 1)) := by
      have hEq : {R : ASR (r - (m.val + 1)) (k - (m.val + 1)) (d - (m.val + 1)) //
            ¬ ∃ j : Fin (k - (m.val + 1)), R.val ⟨0, by omega⟩ j ≠ 0} ≃
          {R : ASR (r - (m.val + 1)) (k - (m.val + 1)) (d - (m.val + 1)) //
            ∀ j : Fin (k - (m.val + 1)), R.val ⟨0, by omega⟩ j = 0} :=
        Equiv.subtypeEquivRight (fun _ => by simp)
      rw [Nat.card_congr hEq, count_empty_first_row (by omega) (by omega)]
    rw [hcompl_eq, ← countRectangles_eq_card_ASR] at hadd
    omega

end Comb

/-! ### Final unification: strong induction on `r + k` -/

open OMA.S_arxiv_2610_07442

private lemma count_diag_eq_Sch : ∀ n : ℕ, 1 ≤ n →
    countRectangles n n n = Alg.Sch (n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        rw [Comb.countRectangles_r1 1]
        simp [Alg.Sch_zero]
      | succ m =>
        have hrec := Comb.count_diag (n := m + 2) (by omega)
        rw [hrec, show m + 2 - 1 = m + 1 by omega, Alg.Sch_succ, ih (m + 1) (by omega) (by omega)]
        simp only [Nat.add_sub_cancel]
        congr 1
        symm
        apply Finset.sum_bij (fun j _ => j + 2)
        · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
        · intro j1 _ j2 _ heq; omega
        · intro i hi; rw [Finset.mem_Icc] at hi; exact ⟨i - 2, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj
          have hjlt : j < m + 1 := Finset.mem_range.mp hj
          rw [show j + 2 - 1 = j + 1 by omega, show m + 2 + 1 - (j + 2) = m - j + 1 by omega]
          rw [ih (j + 1) (by omega) (by omega), ih (m - j + 1) (by omega) (by omega)]
          simp only [Nat.add_sub_cancel]

private lemma count_eq_F_lean_aux :
    ∀ s r k d : ℕ, r + k = s → d ≤ r → d ≤ k →
      (countRectangles r k d : ℤ) = Alg.F_lean r k d := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro r k d hs hdr hdk
    by_cases hd0 : d = 0
    · subst hd0
      rw [Comb.countRectangles_d0, Alg.F_d0]
      rfl
    have hd1 : 1 ≤ d := by omega
    by_cases hrr : d = r
    · subst hrr
      by_cases hrk : d = k
      · subst hrk
        rw [count_diag_eq_Sch d hd1, Alg.F_diag d hd1]
      · have hlt : d < k := by omega
        rw [Comb.count_prop42 hd1 hlt, Alg.F_prop42 d k hd1 hlt]
        push_cast
        rw [ih (d + (k - 1)) (by omega) d (k - 1) d rfl (le_refl d) (by omega),
            ih ((d - 1) + (k - 1)) (by omega) (d - 1) (k - 1) (d - 1) rfl (le_refl _) (by omega)]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        have hi1 : 2 ≤ i ∧ i ≤ d := Finset.mem_Icc.mp hi
        rw [count_diag_eq_Sch (i - 1) (by omega), show i - 1 - 1 = i - 2 by omega,
            ih ((d + 1 - i) + (k + 1 - i)) (by omega) (d + 1 - i) (k + 1 - i) (d + 1 - i) rfl
              (le_refl _) (by omega)]
    · have hdr_lt : d < r := by omega
      by_cases hdk_eq : d = k
      · subst hdk_eq
        rw [Comb.count_prop43 hd1 hdr_lt, Alg.F_prop43 r d hd1 hdr_lt]
        push_cast
        apply Finset.sum_congr rfl
        intro j hj
        have hjlt : j < d + 1 := Finset.mem_range.mp hj
        rw [ih (j + d) (by omega) j d j rfl (le_refl j) (by omega)]
      · have hdk_lt : d < k := by omega
        rw [Comb.count_thm44 hd1 hdr_lt hdk_lt, Alg.F_thm44 r k d hd1 hdr_lt hdk_lt]
        rw [ih (r + (k - 1)) (by omega) r (k - 1) d rfl hdr (by omega),
            ih ((r - 1) + (k - 1)) (by omega) (r - 1) (k - 1) (d - 1) rfl (by omega) (by omega)]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        have hi1 : 2 ≤ i ∧ i ≤ d := Finset.mem_Icc.mp hi
        rw [count_diag_eq_Sch (i - 1) (by omega), show i - 1 - 1 = i - 2 by omega,
            ih ((r + 1 - i) + (k + 1 - i)) (by omega) (r + 1 - i) (k + 1 - i) (d + 1 - i) rfl
              (by omega) (by omega)]

theorem main_proof : type_of% @OMA.S_arxiv_2610_07442.main := by
  intro r k d hdr hdk
  exact count_eq_F_lean_aux (r + k) r k d rfl hdr hdk

end Arxiv261007442Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_07442.main :=
  Arxiv261007442Proof.main_proof
