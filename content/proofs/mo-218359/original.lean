import OMAStatements.S_mo_218359

open OMA.S_mo_218359 Finset

namespace AveragingAlgorithm

/-! ### Part 1: Weight sums and algebraic identities -/

lemma sites_zero : sites 0 = ∅ := by
  ext x; simp [sites]

lemma sites_one : sites 1 = ∅ := by
  ext x; simp [sites]; omega

lemma sites_succ {n : ℕ} (hn : 1 ≤ n) :
    sites (n + 1) = insert (n : ℤ) (sites n) := by
  ext x
  simp only [sites, Finset.mem_Ioo, Finset.mem_insert]
  omega

lemma mem_sites_iff {n : ℕ} {i : ℤ} : i ∈ sites n ↔ 0 < i ∧ i < (n : ℤ) := by
  simp [sites]

lemma not_mem_sites_self (n : ℕ) : (n : ℤ) ∉ sites n := by
  simp [sites]

lemma sum_Ioo_id (n : ℕ) :
    2 * ∑ i ∈ sites n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp [sites_zero]
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simp [sites_one]
    · rw [sites_succ hn, Finset.sum_insert (not_mem_sites_self n)]
      push_cast
      linarith

lemma sum_Ioo_sq (n : ℕ) :
    6 * ∑ i ∈ sites n, (i : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp [sites_zero]
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simp [sites_one]
    · rw [sites_succ hn, Finset.sum_insert (not_mem_sites_self n)]
      push_cast
      linarith

lemma sum_Ioo_cube (n : ℕ) :
    4 * ∑ i ∈ sites n, (i : ℝ) ^ 3 = ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 := by
  induction n with
  | zero => simp [sites_zero]
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simp [sites_one]
    · rw [sites_succ hn, Finset.sum_insert (not_mem_sites_self n)]
      push_cast
      linarith

lemma sum_Ioo_four (n : ℕ) :
    30 * ∑ i ∈ sites n, (i : ℝ) ^ 4 =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) * (3 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp [sites_zero]
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simp [sites_one]
    · rw [sites_succ hn, Finset.sum_insert (not_mem_sites_self n)]
      push_cast
      linarith

lemma six_mul_totalWeight (n : ℕ) :
    6 * totalWeight n = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1) := by
  unfold totalWeight weight
  have h1 := sum_Ioo_id n
  have h2 := sum_Ioo_sq n
  have hsplit : ∑ i ∈ sites n, (i : ℝ) * ((n : ℝ) - (i : ℝ)) =
      (n : ℝ) * (∑ i ∈ sites n, (i : ℝ)) - ∑ i ∈ sites n, (i : ℝ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit]
  linear_combination 3 * (n : ℝ) * h1 - h2

lemma totalWeight_pos {n : ℕ} (hn : 3 ≤ n) : 0 < totalWeight n := by
  have h := six_mul_totalWeight n
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (0 : ℝ) < (n : ℝ) := by linarith
  have h2 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h3 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hprod : 0 < (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1) := mul_pos (mul_pos h1 h2) h3
  linarith

lemma sum_weight_sq (n : ℕ) :
    30 * ∑ i ∈ sites n, weight n i ^ 2 =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 + 1) := by
  have h2 := sum_Ioo_sq n
  have h3 := sum_Ioo_cube n
  have h4 := sum_Ioo_four n
  have hsplit : ∑ i ∈ sites n, weight n i ^ 2 =
      (n : ℝ) ^ 2 * (∑ i ∈ sites n, (i : ℝ) ^ 2) -
        2 * (n : ℝ) * (∑ i ∈ sites n, (i : ℝ) ^ 3) +
        ∑ i ∈ sites n, (i : ℝ) ^ 4 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by unfold weight; ring
  rw [hsplit]
  linear_combination 5 * (n : ℝ) ^ 2 * h2 - 15 * (n : ℝ) * h3 + h4

def piWeight (n : ℕ) (i : ℤ) : ℝ := 2 * weight n i * (weight n i - 1)

lemma sum_piWeight (n : ℕ) :
    5 * ∑ i ∈ sites n, piWeight n i = 2 * ((n : ℝ) ^ 2 - 4) * totalWeight n := by
  have h1 := six_mul_totalWeight n
  have h2 := sum_weight_sq n
  have hsplit : ∑ i ∈ sites n, piWeight n i =
      2 * (∑ i ∈ sites n, weight n i ^ 2) - 2 * totalWeight n := by
    unfold piWeight totalWeight
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit]
  linear_combination (1 / 3 : ℝ) * h2 - (1 / 3 : ℝ) * ((n : ℝ) ^ 2 + 1) * h1

lemma sum_Ico_diff_sq (n : ℕ) :
    ∑ a ∈ Finset.Ico (0 : ℤ) n, ∑ b ∈ Finset.Ico (0 : ℤ) n, ((a : ℝ) - (b : ℝ)) ^ 2 =
      (n : ℝ) * totalWeight n := by
  have h1 : ∑ k ∈ Finset.Ico (0 : ℤ) n, (k : ℝ) = ∑ k ∈ sites n, (k : ℝ) := by
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simp [sites_zero]
    · have hset : Finset.Ico (0 : ℤ) n = insert (0 : ℤ) (sites n) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert, sites, Finset.mem_Ioo]; omega
      rw [hset, Finset.sum_insert (by simp [sites])]
      simp
  have h2 : ∑ k ∈ Finset.Ico (0 : ℤ) n, (k : ℝ) ^ 2 = ∑ k ∈ sites n, (k : ℝ) ^ 2 := by
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simp [sites_zero]
    · have hset : Finset.Ico (0 : ℤ) n = insert (0 : ℤ) (sites n) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert, sites, Finset.mem_Ioo]; omega
      rw [hset, Finset.sum_insert (by simp [sites])]
      simp
  have hcard : (Finset.Ico (0 : ℤ) n).card = n := by
    simp
  have hexp : ∑ a ∈ Finset.Ico (0 : ℤ) n, ∑ b ∈ Finset.Ico (0 : ℤ) n, ((a : ℝ) - (b : ℝ)) ^ 2 =
      2 * (n : ℝ) * (∑ k ∈ Finset.Ico (0 : ℤ) n, (k : ℝ) ^ 2) -
        2 * (∑ k ∈ Finset.Ico (0 : ℤ) n, (k : ℝ)) ^ 2 := by
    have hinner : ∀ a ∈ Finset.Ico (0 : ℤ) n,
        ∑ b ∈ Finset.Ico (0 : ℤ) n, ((a : ℝ) - (b : ℝ)) ^ 2 =
          (n : ℝ) * (a : ℝ) ^ 2 - 2 * (a : ℝ) * (∑ b ∈ Finset.Ico (0 : ℤ) n, (b : ℝ)) +
            ∑ b ∈ Finset.Ico (0 : ℤ) n, (b : ℝ) ^ 2 := fun a _ ↦ by
      have hsub : ∀ b : ℤ, ((a : ℝ) - (b : ℝ)) ^ 2 =
          (a : ℝ) ^ 2 - 2 * (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := fun b ↦ by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, hcard,
        nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, hcard, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  rw [hexp, h1, h2]
  have hs1 := sum_Ioo_id n
  have hs2 := sum_Ioo_sq n
  have hw := six_mul_totalWeight n
  have hs1_sq : 4 * (∑ k ∈ sites n, (k : ℝ)) ^ 2 = ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 := by
    rw [← hs1]; ring
  linear_combination (n : ℝ) / 3 * hs2 - (1 / 2 : ℝ) * hs1_sq - (n : ℝ) / 6 * hw

lemma sum_Ico_center_sq (n : ℕ) :
    2 * ∑ k ∈ Finset.Ico (0 : ℤ) n, ((k : ℝ) - ((n : ℝ) - 1) / 2) ^ 2 = totalWeight n := by
  have h1 : ∑ k ∈ Finset.Ico (0 : ℤ) n, (k : ℝ) = ∑ k ∈ sites n, (k : ℝ) := by
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simp [sites_zero]
    · have hset : Finset.Ico (0 : ℤ) n = insert (0 : ℤ) (sites n) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert, sites, Finset.mem_Ioo]; omega
      rw [hset, Finset.sum_insert (by simp [sites])]; simp
  have h2 : ∑ k ∈ Finset.Ico (0 : ℤ) n, (k : ℝ) ^ 2 = ∑ k ∈ sites n, (k : ℝ) ^ 2 := by
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simp [sites_zero]
    · have hset : Finset.Ico (0 : ℤ) n = insert (0 : ℤ) (sites n) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert, sites, Finset.mem_Ioo]; omega
      rw [hset, Finset.sum_insert (by simp [sites])]; simp
  have hcard : (Finset.Ico (0 : ℤ) n).card = n := by
    simp
  have hexp : ∑ k ∈ Finset.Ico (0 : ℤ) n, ((k : ℝ) - ((n : ℝ) - 1) / 2) ^ 2 =
      (∑ k ∈ Finset.Ico (0 : ℤ) n, (k : ℝ) ^ 2) -
        ((n : ℝ) - 1) * (∑ k ∈ Finset.Ico (0 : ℤ) n, (k : ℝ)) +
        (n : ℝ) * (((n : ℝ) - 1) / 2) ^ 2 := by
    have ht : ∀ k : ℤ, ((k : ℝ) - ((n : ℝ) - 1) / 2) ^ 2 =
        (k : ℝ) ^ 2 - ((n : ℝ) - 1) * (k : ℝ) + (((n : ℝ) - 1) / 2) ^ 2 := fun k ↦ by ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hexp, h1, h2]
  have hs1 := sum_Ioo_id n
  have hs2 := sum_Ioo_sq n
  have hw := six_mul_totalWeight n
  linear_combination (1 / 3 : ℝ) * hs2 - ((n : ℝ) - 1) * hs1 - (1 / 6 : ℝ) * hw

/-! ### Part 2: Shifted coordinates `v u k = u k - k` -/

def shift (u : State) (k : ℤ) : ℝ := u k - (k : ℝ)

lemma gap_eq_shift (u : State) (i : ℤ) : gap u i = shift u (i - 1) - shift u i := by
  unfold gap shift
  push_cast
  ring

lemma shift_step (u : State) (i j : ℤ) :
    shift (step u i) j =
      if j = i - 1 ∨ j = i then (shift u (i - 1) + shift u i) / 2 else shift u j := by
  unfold shift step
  by_cases h1 : j = i - 1
  · subst h1; simp only [↓reduceIte, true_or]; push_cast; ring
  · by_cases h2 : j = i
    · subst h2; simp only [h1, ↓reduceIte, or_true]; push_cast; ring
    · simp [h1, h2]

/-! ### Part 3: Upper bound via squared `ℓ²` distance to the nondecreasing cone -/

def IsNondecreasing (n : ℕ) (y : ℤ → ℝ) : Prop :=
  ∀ i ∈ sites n, y (i - 1) ≤ y i

noncomputable def energy (n : ℕ) (u : State) : ℝ :=
  sInf {e : ℝ | ∃ y : ℤ → ℝ, IsNondecreasing n y ∧
    e = ∑ k ∈ Finset.Ico (0 : ℤ) n, (shift u k - y k) ^ 2}

lemma energy_nonneg (n : ℕ) (u : State) : 0 ≤ energy n u := by
  unfold energy
  refine Real.sInf_nonneg ?_
  rintro e ⟨y, _, rfl⟩
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma energy_le (n : ℕ) (u : State) {y : ℤ → ℝ} (hy : IsNondecreasing n y) :
    energy n u ≤ ∑ k ∈ Finset.Ico (0 : ℤ) n, (shift u k - y k) ^ 2 := by
  unfold energy
  refine csInf_le ⟨0, ?_⟩ ⟨y, hy, rfl⟩
  rintro e ⟨z, _, rfl⟩
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma energy_step_le {n : ℕ} {u : State} {i : ℤ} (hleg : legal n u i) :
    energy n (step u i) ≤ energy n u - (gap u i) ^ 2 / 2 := by
  have hi_mem : i ∈ sites n := hleg.1
  have hgap_pos : 0 < gap u i := by linarith [hleg.2]
  have h1_mem : i - 1 ∈ Finset.Ico (0 : ℤ) n := by
    rw [mem_sites_iff] at hi_mem; simp only [Finset.mem_Ico]; omega
  have h2_mem : i ∈ Finset.Ico (0 : ℤ) n := by
    rw [mem_sites_iff] at hi_mem; simp only [Finset.mem_Ico]; omega
  have hne : i - 1 ≠ i := by omega
  suffices h : energy n (step u i) + (gap u i) ^ 2 / 2 ≤ energy n u by linarith
  unfold energy
  refine le_csInf ⟨∑ k ∈ Finset.Ico (0 : ℤ) n, (shift u k - 0) ^ 2, fun _ ↦ 0,
    fun _ _ ↦ le_rfl, rfl⟩ ?_
  rintro e ⟨y, hy, rfl⟩
  have hdiff : ∑ k ∈ Finset.Ico (0 : ℤ) n, (shift (step u i) k - y k) ^ 2 -
      ∑ k ∈ Finset.Ico (0 : ℤ) n, (shift u k - y k) ^ 2 =
      -(gap u i) ^ 2 / 2 + gap u i * (y (i - 1) - y i) := by
    rw [← Finset.sum_sub_distrib]
    have hsub : {i - 1, i} ⊆ Finset.Ico (0 : ℤ) n := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hne, shift_step, shift_step, if_pos (Or.inl rfl),
        if_pos (Or.inr rfl), gap_eq_shift]
      ring
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [shift_step, if_neg (by tauto)]
      ring
  have hy_le : y (i - 1) - y i ≤ 0 := sub_nonpos.mpr (hy i hi_mem)
  have hmul_np : gap u i * (y (i - 1) - y i) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hgap_pos.le hy_le
  have hstep_le : ∑ k ∈ Finset.Ico (0 : ℤ) n, (shift (step u i) k - y k) ^ 2 ≤
      ∑ k ∈ Finset.Ico (0 : ℤ) n, (shift u k - y k) ^ 2 - (gap u i) ^ 2 / 2 := by
    linarith
  have he_le : energy n (step u i) ≤
      ∑ k ∈ Finset.Ico (0 : ℤ) n, (shift (step u i) k - y k) ^ 2 :=
    energy_le n (step u i) hy
  unfold energy at he_le
  linarith

lemma energy_le_half_totalWeight_mul_sq {n : ℕ} (hn : 1 ≤ n) (u : State) {gmax : ℝ}
    (hgmax_nn : 0 ≤ gmax) (hgmax : ∀ i ∈ sites n, gap u i ≤ gmax) :
    energy n u ≤ (totalWeight n / 2) * gmax ^ 2 := by
  let d : ℤ → ℝ := fun k ↦ ∑ j ∈ Finset.Ioc (0 : ℤ) k, max (gap u j) 0
  let dbar : ℝ := (∑ k ∈ Finset.Ico (0 : ℤ) n, d k) / (n : ℝ)
  let y : ℤ → ℝ := fun k ↦ shift u k + d k - dbar
  have hy : IsNondecreasing n y := by
    intro i hi
    have hi_pos : (0 : ℤ) < i := (mem_sites_iff.mp hi).1
    have hIoc : Finset.Ioc (0 : ℤ) i = insert i (Finset.Ioc (0 : ℤ) (i - 1)) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hdi : d i = max (gap u i) 0 + d (i - 1) := by
      dsimp only [d]
      rw [hIoc, Finset.sum_insert (by simp)]
    have hgap := gap_eq_shift u i
    have hmax : gap u i ≤ max (gap u i) 0 := le_max_left _ _
    dsimp only [y]
    linarith
  have he_le := energy_le n u hy
  have hterm : ∀ k : ℤ, (shift u k - y k) ^ 2 = (d k - dbar) ^ 2 := fun k ↦ by
    dsimp only [y]; ring
  simp_rw [hterm] at he_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcard : (Finset.Ico (0 : ℤ) n).card = n := by
    simp
  have hvar : 2 * (n : ℝ) * ∑ k ∈ Finset.Ico (0 : ℤ) n, (d k - dbar) ^ 2 =
      ∑ a ∈ Finset.Ico (0 : ℤ) n, ∑ b ∈ Finset.Ico (0 : ℤ) n, (d a - d b) ^ 2 := by
    have hS : ∑ k ∈ Finset.Ico (0 : ℤ) n, d k = (n : ℝ) * dbar := by
      dsimp only [dbar]; field_simp [hn_pos.ne']
    have hL : ∑ k ∈ Finset.Ico (0 : ℤ) n, (d k - dbar) ^ 2 =
        (∑ k ∈ Finset.Ico (0 : ℤ) n, d k ^ 2) - (n : ℝ) * dbar ^ 2 := by
      have ht : ∀ k : ℤ, (d k - dbar) ^ 2 = d k ^ 2 - 2 * dbar * d k + dbar ^ 2 := fun k ↦ by ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, hcard, nsmul_eq_mul, hS]
      ring
    have hR : ∑ a ∈ Finset.Ico (0 : ℤ) n, ∑ b ∈ Finset.Ico (0 : ℤ) n, (d a - d b) ^ 2 =
        2 * (n : ℝ) * (∑ k ∈ Finset.Ico (0 : ℤ) n, d k ^ 2) -
          2 * (∑ k ∈ Finset.Ico (0 : ℤ) n, d k) ^ 2 := by
      have hin : ∀ a ∈ Finset.Ico (0 : ℤ) n,
          ∑ b ∈ Finset.Ico (0 : ℤ) n, (d a - d b) ^ 2 =
            (n : ℝ) * d a ^ 2 - 2 * d a * (∑ b ∈ Finset.Ico (0 : ℤ) n, d b) +
              ∑ b ∈ Finset.Ico (0 : ℤ) n, d b ^ 2 := fun a _ ↦ by
        have ht : ∀ b : ℤ, (d a - d b) ^ 2 = d a ^ 2 - 2 * d a * d b + d b ^ 2 := fun b ↦ by ring
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, hcard,
          nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hin, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, hcard, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring
    rw [hL, hR, hS]
    ring
  have hlip : ∀ a ∈ Finset.Ico (0 : ℤ) n, ∀ b ∈ Finset.Ico (0 : ℤ) n,
      (d a - d b) ^ 2 ≤ ((a : ℝ) - (b : ℝ)) ^ 2 * gmax ^ 2 := by
    have hstep_le : ∀ a b : ℤ, 0 ≤ a → a ≤ b → b < (n : ℤ) →
        0 ≤ d b - d a ∧ d b - d a ≤ ((b : ℝ) - (a : ℝ)) * gmax := by
      intro a b ha hab hbn
      have hsub : Finset.Ioc (0 : ℤ) a ⊆ Finset.Ioc (0 : ℤ) b := by
        intro x hx; simp only [Finset.mem_Ioc] at hx ⊢; omega
      have hsdiff : Finset.Ioc (0 : ℤ) b \ Finset.Ioc (0 : ℤ) a = Finset.Ioc a b := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_Ioc]; omega
      have hdiff_eq : d b - d a = ∑ j ∈ Finset.Ioc a b, max (gap u j) 0 := by
        dsimp only [d]
        rw [← Finset.sum_sdiff hsub, hsdiff]
        ring
      rw [hdiff_eq]
      refine ⟨Finset.sum_nonneg fun _ _ ↦ le_max_right _ _, ?_⟩
      calc
        ∑ j ∈ Finset.Ioc a b, max (gap u j) 0
            ≤ ∑ _j ∈ Finset.Ioc a b, gmax := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_site : j ∈ sites n := by
            simp only [Finset.mem_Ioc] at hj
            rw [mem_sites_iff]; omega
          exact max_le (hgmax j hj_site) hgmax_nn
        _ = ((Finset.Ioc a b).card : ℝ) * gmax := by simp
        _ = ((b : ℝ) - (a : ℝ)) * gmax := by
          congr 1
          have hc : (Finset.Ioc a b).card = (b - a).toNat := Int.card_Ioc a b
          rw [hc]
          have hba : 0 ≤ b - a := by omega
          exact_mod_cast Int.toNat_of_nonneg hba
    intro a ha b hb
    simp only [Finset.mem_Ico] at ha hb
    rcases le_total a b with hab | hba
    · obtain ⟨h0, hle⟩ := hstep_le a b ha.1 hab hb.2
      have hsq : (d b - d a) ^ 2 ≤ (((b : ℝ) - (a : ℝ)) * gmax) ^ 2 := by nlinarith only [h0, hle]
      rw [mul_pow] at hsq
      have h1 : (d a - d b) ^ 2 = (d b - d a) ^ 2 := by ring
      have h2 : ((a : ℝ) - (b : ℝ)) ^ 2 = ((b : ℝ) - (a : ℝ)) ^ 2 := by ring
      linarith
    · obtain ⟨h0, hle⟩ := hstep_le b a hb.1 hba ha.2
      have hsq : (d a - d b) ^ 2 ≤ (((a : ℝ) - (b : ℝ)) * gmax) ^ 2 := by nlinarith only [h0, hle]
      rw [mul_pow] at hsq
      exact hsq
  have hsum_le : ∑ a ∈ Finset.Ico (0 : ℤ) n, ∑ b ∈ Finset.Ico (0 : ℤ) n, (d a - d b) ^ 2 ≤
      (n : ℝ) * totalWeight n * gmax ^ 2 := by
    calc
      ∑ a ∈ Finset.Ico (0 : ℤ) n, ∑ b ∈ Finset.Ico (0 : ℤ) n, (d a - d b) ^ 2
          ≤ ∑ a ∈ Finset.Ico (0 : ℤ) n, ∑ b ∈ Finset.Ico (0 : ℤ) n,
              ((a : ℝ) - (b : ℝ)) ^ 2 * gmax ^ 2 :=
        Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ hlip a ha b hb
      _ = (∑ a ∈ Finset.Ico (0 : ℤ) n, ∑ b ∈ Finset.Ico (0 : ℤ) n, ((a : ℝ) - (b : ℝ)) ^ 2) *
            gmax ^ 2 := by
        simp_rw [← Finset.sum_mul]
      _ = (n : ℝ) * totalWeight n * gmax ^ 2 := by rw [sum_Ico_diff_sq]
  have hfinal : ∑ k ∈ Finset.Ico (0 : ℤ) n, (d k - dbar) ^ 2 ≤ (totalWeight n / 2) * gmax ^ 2 := by
    have hmul : 2 * (n : ℝ) * ∑ k ∈ Finset.Ico (0 : ℤ) n, (d k - dbar) ^ 2 ≤
        2 * (n : ℝ) * ((totalWeight n / 2) * gmax ^ 2) := by linarith
    exact le_of_mul_le_mul_left hmul (by linarith)
  exact he_le.trans hfinal

lemma exists_greedy_of_not_sorted {n : ℕ} {u : State} (hns : ¬ sorted n u) :
    ∃ i : ℤ, greedy n u i := by
  unfold sorted at hns
  push Not at hns
  obtain ⟨i0, hi0, hgt0⟩ := hns
  have hne : (sites n).Nonempty := ⟨i0, hi0⟩
  let M : ℝ := (sites n).sup' hne (gap u)
  have hM_ge : gap u i0 ≤ M := Finset.le_sup' (gap u) hi0
  let T : Finset ℤ := (sites n).filter fun j ↦ gap u j = M
  have hT_ne : T.Nonempty := by
    obtain ⟨j, hj, hMj⟩ := Finset.exists_mem_eq_sup' hne (gap u)
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hMj.symm⟩⟩
  let i : ℤ := T.min' hT_ne
  have hi_T : i ∈ T := Finset.min'_mem T hT_ne
  have hi_site : i ∈ sites n := (Finset.mem_filter.mp hi_T).1
  have hi_gap : gap u i = M := (Finset.mem_filter.mp hi_T).2
  refine ⟨i, ⟨hi_site, by linarith⟩, fun j hj ↦ ⟨?_, fun heq ↦ ?_⟩⟩
  · rw [hi_gap]; exact Finset.le_sup' (gap u) hj
  · exact Finset.min'_le T j (Finset.mem_filter.mpr ⟨hj, by rw [heq, hi_gap]⟩)

lemma greedy_phase2 {n : ℕ} :
    ∀ (N : ℕ) (u : State), energy n u ≤ (N : ℝ) / 2 →
      ∃ l : List ℤ, follows (greedy n) u l ∧ sorted n (run u l) ∧ l.length ≤ N := by
  intro N
  induction N with
  | zero =>
    intro u he
    by_cases hs : sorted n u
    · exact ⟨[], trivial, hs, le_rfl⟩
    · obtain ⟨i, hgr⟩ := exists_greedy_of_not_sorted hs
      have hdrop := energy_step_le hgr.1
      have hnn := energy_nonneg n (step u i)
      have hgt : 1 < gap u i := hgr.1.2
      nlinarith
  | succ N ih =>
    intro u he
    by_cases hs : sorted n u
    · exact ⟨[], trivial, hs, Nat.zero_le _⟩
    · obtain ⟨i, hgr⟩ := exists_greedy_of_not_sorted hs
      have hdrop := energy_step_le hgr.1
      have hgt : 1 < gap u i := hgr.1.2
      have hnext : energy n (step u i) ≤ (N : ℝ) / 2 := by
        push_cast at he
        nlinarith
      obtain ⟨l, hfol, hsort, hlen⟩ := ih (step u i) hnext
      exact ⟨i :: l, ⟨hgr, hfol⟩, hsort, by simp; omega⟩

lemma greedy_phase1 {n : ℕ} (hn : 3 ≤ n) :
    ∀ (K : ℕ) (u : State),
      energy n u ≤ (totalWeight n / 2) * Real.exp ((K : ℝ) / totalWeight n) →
      ∃ l : List ℤ, follows (greedy n) u l ∧
        (sorted n (run u l) ∨ energy n (run u l) ≤ totalWeight n / 2) ∧
        l.length ≤ K := by
  intro K
  induction K with
  | zero =>
    intro u he
    simp only [Nat.cast_zero, zero_div, Real.exp_zero, mul_one] at he
    exact ⟨[], trivial, Or.inr he, le_rfl⟩
  | succ K ih =>
    intro u he
    by_cases hs : sorted n u
    · exact ⟨[], trivial, Or.inl hs, Nat.zero_le _⟩
    · by_cases hsmall : energy n u ≤ totalWeight n / 2
      · exact ⟨[], trivial, Or.inr hsmall, Nat.zero_le _⟩
      · obtain ⟨i, hgr⟩ := exists_greedy_of_not_sorted hs
        have hdrop := energy_step_le hgr.1
        have hgap_pos : 0 < gap u i := by linarith [hgr.1.2]
        have hbound := energy_le_half_totalWeight_mul_sq (by omega : 1 ≤ n) u hgap_pos.le
          (fun j hj ↦ (hgr.2 j hj).1)
        have hW_pos : 0 < totalWeight n := totalWeight_pos hn
        have hmul : energy n (step u i) ≤ (1 - 1 / totalWeight n) * energy n u := by
          have h1 : energy n u / totalWeight n ≤ (gap u i) ^ 2 / 2 := by
            rw [div_le_iff₀ hW_pos]; linarith
          have hrew : (1 - 1 / totalWeight n) * energy n u =
              energy n u - energy n u / totalWeight n := by ring
          linarith
        have hexp_le : 1 - 1 / totalWeight n ≤ Real.exp (-(1 / totalWeight n)) := by
          have h := Real.add_one_le_exp (-(1 / totalWeight n))
          linarith
        have hnext : energy n (step u i) ≤
            (totalWeight n / 2) * Real.exp ((K : ℝ) / totalWeight n) := by
          calc
            energy n (step u i)
                ≤ (1 - 1 / totalWeight n) * energy n u := hmul
            _ ≤ Real.exp (-(1 / totalWeight n)) *
                  ((totalWeight n / 2) * Real.exp (((K + 1 : ℕ) : ℝ) / totalWeight n)) := by
              refine mul_le_mul hexp_le he (energy_nonneg n u) (Real.exp_pos _).le
            _ = (totalWeight n / 2) *
                  (Real.exp (-(1 / totalWeight n)) * Real.exp (((K + 1 : ℕ) : ℝ) / totalWeight n)) := by
              ring
            _ = (totalWeight n / 2) * Real.exp ((K : ℝ) / totalWeight n) := by
              rw [← Real.exp_add]
              congr 2
              push_cast
              ring
        obtain ⟨l, hfol, hdone, hlen⟩ := ih (step u i) hnext
        exact ⟨i :: l, ⟨hgr, hfol⟩, hdone, by simp; omega⟩

lemma follows_append {rule : State → ℤ → Prop} {u : State} {l₁ l₂ : List ℤ}
    (h1 : follows rule u l₁) (h2 : follows rule (run u l₁) l₂) :
    follows rule u (l₁ ++ l₂) := by
  induction l₁ generalizing u with
  | nil => exact h2
  | cons a l₁ ih =>
    exact ⟨h1.1, ih h1.2 h2⟩

lemma run_append (u : State) (l₁ l₂ : List ℤ) :
    run u (l₁ ++ l₂) = run (run u l₁) l₂ := by
  induction l₁ generalizing u with
  | nil => rfl
  | cons a l₁ ih => exact ih (step u a)

lemma greedy_upper_of_energy {n : ℕ} (hn : 3 ≤ n) {u : State} {B : ℝ}
    (hB_ge : 2 ≤ B) (he : energy n u ≤ (totalWeight n / 2) * (27 * B ^ 2)) :
    ∃ l : List ℤ, follows (greedy n) u l ∧ sorted n (run u l) ∧
      (l.length : ℝ) ≤ 2 * (n : ℝ) ^ 3 + 2 * totalWeight n * Real.log B := by
  have hW_pos : 0 < totalWeight n := totalWeight_pos hn
  let r : ℝ := totalWeight n * Real.log (27 * B ^ 2)
  have h27B : 1 ≤ 27 * B ^ 2 := by nlinarith
  have hr_nn : 0 ≤ r := mul_nonneg hW_pos.le (Real.log_nonneg h27B)
  let K : ℕ := Nat.ceil r
  have hr_le_K : r ≤ (K : ℝ) := Nat.le_ceil r
  have hK_lt : (K : ℝ) < r + 1 := Nat.ceil_lt_add_one hr_nn
  have hhe : energy n u ≤ (totalWeight n / 2) * Real.exp ((K : ℝ) / totalWeight n) := by
    refine he.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hlog_le : Real.log (27 * B ^ 2) ≤ (K : ℝ) / totalWeight n := by
      rw [le_div_iff₀ hW_pos, mul_comm]; exact hr_le_K
    calc
      27 * B ^ 2 = Real.exp (Real.log (27 * B ^ 2)) :=
        (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((K : ℝ) / totalWeight n) := Real.exp_le_exp.mpr hlog_le
  obtain ⟨l₁, hfol₁, hdone₁, hlen₁⟩ := greedy_phase1 hn K u hhe
  have hlog27 : Real.log 27 ≤ 5 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have h32 : (27 : ℝ) ≤ Real.exp 5 := by
      have hpow : (2 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h2 5
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      linarith
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr h32
  have hr_bound : r ≤ 5 * totalWeight n + 2 * totalWeight n * Real.log B := by
    dsimp only [r]
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith only [hW_pos, hlog27]
  have hW_le : 6 * totalWeight n ≤ (n : ℝ) ^ 3 := by
    have h := six_mul_totalWeight n
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [h, hn3]
  have h2_le : (2 : ℝ) ≤ (n : ℝ) ^ 3 := by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq : (9 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn3]
    nlinarith only [hn3, hsq]
  rcases hdone₁ with hsort₁ | hsmall₁
  · refine ⟨l₁, hfol₁, hsort₁, ?_⟩
    have hl1 : (l₁.length : ℝ) ≤ (K : ℝ) := by exact_mod_cast hlen₁
    linarith
  · let N : ℕ := Nat.ceil (totalWeight n)
    have hW_le_N : totalWeight n ≤ (N : ℝ) := Nat.le_ceil _
    have hN_lt : (N : ℝ) < totalWeight n + 1 := Nat.ceil_lt_add_one hW_pos.le
    obtain ⟨l₂, hfol₂, hsort₂, hlen₂⟩ := greedy_phase2 (n := n) N (run u l₁) (by linarith)
    refine ⟨l₁ ++ l₂, follows_append hfol₁ hfol₂, by rw [run_append]; exact hsort₂, ?_⟩
    rw [List.length_append, Nat.cast_add]
    have hl1 : (l₁.length : ℝ) ≤ (K : ℝ) := by exact_mod_cast hlen₁
    have hl2 : (l₂.length : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlen₂
    linarith

lemma greedy_upper_uniform {n : ℕ} (hn : 3 ≤ n) {s : ℝ} (hs : 0 ≤ s) {u : State}
    (hu : uniformInput n s u) :
    ∃ l : List ℤ, follows (greedy n) u l ∧ sorted n (run u l) ∧
      (l.length : ℝ) ≤ 2 * (n : ℝ) ^ 3 + 2 * totalWeight n * Real.log (2 + s / (n : ℝ)) := by
  let y : ℤ → ℝ := fun _ ↦ -((n : ℝ) - 1) / 2
  have hy : IsNondecreasing n y := fun _ _ ↦ le_rfl
  have he_le := energy_le n u hy
  have hcard : (Finset.Ico (0 : ℤ) n).card = n := by
    simp
  have hsq_bound : ∑ k ∈ Finset.Ico (0 : ℤ) n, (shift u k - y k) ^ 2 ≤
      2 * (n : ℝ) * s ^ 2 + totalWeight n := by
    have hpt : ∀ k ∈ Finset.Ico (0 : ℤ) n,
        (shift u k - y k) ^ 2 ≤ 2 * s ^ 2 + 2 * ((k : ℝ) - ((n : ℝ) - 1) / 2) ^ 2 := fun k hk ↦ by
      have huk : |u k| ≤ s := hu k hk
      have huk2 : u k ^ 2 ≤ s ^ 2 := by
        nlinarith only [sq_abs (u k), abs_nonneg (u k), huk]
      have hid : shift u k - y k = u k - ((k : ℝ) - ((n : ℝ) - 1) / 2) := by
        unfold shift; dsimp only [y]; ring
      rw [hid]
      nlinarith [sq_nonneg (u k + ((k : ℝ) - ((n : ℝ) - 1) / 2))]
    calc
      ∑ k ∈ Finset.Ico (0 : ℤ) n, (shift u k - y k) ^ 2
          ≤ ∑ k ∈ Finset.Ico (0 : ℤ) n, (2 * s ^ 2 + 2 * ((k : ℝ) - ((n : ℝ) - 1) / 2) ^ 2) :=
        Finset.sum_le_sum hpt
      _ = 2 * (n : ℝ) * s ^ 2 + 2 * ∑ k ∈ Finset.Ico (0 : ℤ) n, ((k : ℝ) - ((n : ℝ) - 1) / 2) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul, ← Finset.mul_sum]; ring
      _ = 2 * (n : ℝ) * s ^ 2 + totalWeight n := by rw [sum_Ico_center_sq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h6W := six_mul_totalWeight n
  have hfinal : energy n u ≤ (totalWeight n / 2) * (27 * (2 + s / (n : ℝ)) ^ 2) := by
    have h1 : 2 * (n : ℝ) * s ^ 2 + totalWeight n ≤
        (totalWeight n / 2) * (27 * (2 + s / (n : ℝ)) ^ 2) := by
      have hsn : 0 ≤ s / (n : ℝ) := div_nonneg hs hn_pos.le
      have hns : (n : ℝ) * (s / (n : ℝ)) = s := mul_div_cancel₀ s hn_pos.ne'
      have hkey : 2 * (n : ℝ) * s ^ 2 ≤ (totalWeight n / 2) * (27 * (s / (n : ℝ)) ^ 2) := by
        have h9 : 8 * (n : ℝ) ^ 2 ≤ 9 * ((n : ℝ) ^ 2 - 1) := by nlinarith only [hn3]
        have hW_lb : 8 * (n : ℝ) ^ 3 ≤ 54 * totalWeight n := by
          have h9n : 8 * (n : ℝ) ^ 3 ≤ 9 * (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
            nlinarith only [h9, hn_pos]
          linarith
        have hmul : 8 * (n : ℝ) ^ 3 * (s / (n : ℝ)) ^ 2 ≤ 54 * totalWeight n * (s / (n : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hW_lb (sq_nonneg _)
        have hlhs : (n : ℝ) ^ 3 * (s / (n : ℝ)) ^ 2 = (n : ℝ) * s ^ 2 := by
          field_simp [hn_pos.ne']
        rw [mul_assoc, hlhs] at hmul
        linarith
      have hW_pos := totalWeight_pos hn
      nlinarith only [hkey, hW_pos, hsn]
    exact he_le.trans (hsq_bound.trans h1)
  exact greedy_upper_of_energy hn (by have : 0 ≤ s / (n : ℝ) := div_nonneg hs hn_pos.le; linarith) hfinal

lemma greedy_upper_growing {n : ℕ} (hn : 3 ≤ n) {s : ℝ} (hs : 0 ≤ s) {u : State}
    (hu : growingInput n s u) :
    ∃ l : List ℤ, follows (greedy n) u l ∧ sorted n (run u l) ∧
      (l.length : ℝ) ≤ 2 * (n : ℝ) ^ 3 + 2 * totalWeight n * Real.log (2 + s) := by
  let y : ℤ → ℝ := fun _ ↦ -((n : ℝ) - 1) / 2
  have hy : IsNondecreasing n y := fun _ _ ↦ le_rfl
  have he_le := energy_le n u hy
  have hsum_k1_sq : 6 * ∑ k ∈ Finset.Ico (0 : ℤ) n, ((k : ℝ) + 1) ^ 2 =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by
    have hshift : ∑ k ∈ Finset.Ico (0 : ℤ) n, ((k : ℝ) + 1) ^ 2 =
        ∑ j ∈ sites (n + 1), (j : ℝ) ^ 2 := by
      refine Finset.sum_nbij' (fun k ↦ k + 1) (fun j ↦ j - 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico] at hk; rw [mem_sites_iff]; omega
      · intro j hj; rw [mem_sites_iff] at hj; simp only [Finset.mem_Ico]; omega
      · intro k _; omega
      · intro j _; omega
      · intro k _; push_cast; rfl
    rw [hshift]
    have h := sum_Ioo_sq (n + 1)
    push_cast at h
    linarith
  have hsq_bound : ∑ k ∈ Finset.Ico (0 : ℤ) n, (shift u k - y k) ^ 2 ≤
      8 * totalWeight n * s ^ 2 + totalWeight n := by
    have hpt : ∀ k ∈ Finset.Ico (0 : ℤ) n,
        (shift u k - y k) ^ 2 ≤
          2 * s ^ 2 * ((k : ℝ) + 1) ^ 2 + 2 * ((k : ℝ) - ((n : ℝ) - 1) / 2) ^ 2 := fun k hk ↦ by
      have huk : |u k| ≤ ((k : ℝ) + 1) * s := hu k hk
      have huk2 : u k ^ 2 ≤ s ^ 2 * ((k : ℝ) + 1) ^ 2 := by
        have hsq : u k ^ 2 ≤ (((k : ℝ) + 1) * s) ^ 2 := by
          nlinarith only [sq_abs (u k), abs_nonneg (u k), huk]
        linarith [show (((k : ℝ) + 1) * s) ^ 2 = s ^ 2 * ((k : ℝ) + 1) ^ 2 by ring]
      have hid : shift u k - y k = u k - ((k : ℝ) - ((n : ℝ) - 1) / 2) := by
        unfold shift; dsimp only [y]; ring
      rw [hid]
      nlinarith only [huk2, sq_nonneg (u k + ((k : ℝ) - ((n : ℝ) - 1) / 2))]
    calc
      ∑ k ∈ Finset.Ico (0 : ℤ) n, (shift u k - y k) ^ 2
          ≤ ∑ k ∈ Finset.Ico (0 : ℤ) n,
              (2 * s ^ 2 * ((k : ℝ) + 1) ^ 2 + 2 * ((k : ℝ) - ((n : ℝ) - 1) / 2) ^ 2) :=
        Finset.sum_le_sum hpt
      _ = 2 * s ^ 2 * (∑ k ∈ Finset.Ico (0 : ℤ) n, ((k : ℝ) + 1) ^ 2) +
            2 * ∑ k ∈ Finset.Ico (0 : ℤ) n, ((k : ℝ) - ((n : ℝ) - 1) / 2) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 8 * totalWeight n * s ^ 2 + totalWeight n := by
        rw [sum_Ico_center_sq]
        have h6W := six_mul_totalWeight n
        have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hlin : 2 * (n : ℝ) + 1 ≤ 4 * ((n : ℝ) - 1) := by linarith
        have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) + 1) := by positivity
        have hcmp : (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) ≤
            4 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1)) := by nlinarith only [hlin, hnn]
        have hle4 : ∑ k ∈ Finset.Ico (0 : ℤ) n, ((k : ℝ) + 1) ^ 2 ≤ 4 * totalWeight n := by
          linarith
        nlinarith only [hle4, sq_nonneg s]
  have hW_pos := totalWeight_pos hn
  have hfinal : energy n u ≤ (totalWeight n / 2) * (27 * (2 + s) ^ 2) := by
    have h1 : 8 * totalWeight n * s ^ 2 + totalWeight n ≤
        (totalWeight n / 2) * (27 * (2 + s) ^ 2) := by nlinarith only [hW_pos, hs]
    exact he_le.trans (hsq_bound.trans h1)
  exact greedy_upper_of_energy hn (by linarith) hfinal

/-! ### Part 4: Lower bound via partial sums `S_j`, Jensen, and `(L, D)` Lyapunov bound -/

noncomputable def avgShift (n : ℕ) (u : State) : ℝ :=
  (∑ k ∈ Finset.Ico (0 : ℤ) n, shift u k) / (n : ℝ)

noncomputable def partSum (n : ℕ) (u : State) (j : ℤ) : ℝ :=
  ∑ k ∈ Finset.Ico (0 : ℤ) j, (shift u k - avgShift n u)

lemma partSum_zero (n : ℕ) (u : State) : partSum n u 0 = 0 := by
  simp [partSum]

lemma partSum_n {n : ℕ} (hn : 1 ≤ n) (u : State) : partSum n u n = 0 := by
  unfold partSum avgShift
  have hcard : (Finset.Ico (0 : ℤ) n).card = n := by
    simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
  field_simp [hn_pos.ne']
  ring

lemma partSum_laplacian {n : ℕ} (u : State) {i : ℤ} (hi : i ∈ sites n) :
    2 * partSum n u i - partSum n u (i - 1) - partSum n u (i + 1) = gap u i := by
  have hi_pos : (0 : ℤ) < i := (mem_sites_iff.mp hi).1
  have h1 : Finset.Ico (0 : ℤ) i = insert (i - 1) (Finset.Ico (0 : ℤ) (i - 1)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have h2 : Finset.Ico (0 : ℤ) (i + 1) = insert i (Finset.Ico (0 : ℤ) i) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hp1 : partSum n u i = (shift u (i - 1) - avgShift n u) + partSum n u (i - 1) := by
    unfold partSum
    rw [h1, Finset.sum_insert (by simp)]
  have hp2 : partSum n u (i + 1) = (shift u i - avgShift n u) + partSum n u i := by
    unfold partSum
    rw [h2, Finset.sum_insert (by simp)]
  rw [gap_eq_shift]
  linarith

lemma avgShift_step {n : ℕ} (u : State) {i : ℤ} (hi : i ∈ sites n) :
    avgShift n (step u i) = avgShift n u := by
  unfold avgShift
  congr 1
  have h1 : i - 1 ∈ Finset.Ico (0 : ℤ) n := by
    rw [mem_sites_iff] at hi; simp only [Finset.mem_Ico]; omega
  have h2 : i ∈ Finset.Ico (0 : ℤ) n := by
    rw [mem_sites_iff] at hi; simp only [Finset.mem_Ico]; omega
  have hsub : {i - 1, i} ⊆ Finset.Ico (0 : ℤ) n := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hne : i - 1 ≠ i := by omega
  suffices h : ∑ k ∈ Finset.Ico (0 : ℤ) n, shift (step u i) k -
      ∑ k ∈ Finset.Ico (0 : ℤ) n, shift u k = 0 by linarith
  rw [← Finset.sum_sub_distrib, ← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne, shift_step, shift_step, if_pos (Or.inl rfl), if_pos (Or.inr rfl)]
    ring
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [shift_step, if_neg (by tauto), sub_self]

lemma partSum_step {n : ℕ} (u : State) {i j : ℤ} (hi : i ∈ sites n)
    (hj : j ∈ Finset.Icc (0 : ℤ) n) :
    partSum n (step u i) j =
      if j = i then (partSum n u (i - 1) + partSum n u (i + 1)) / 2 else partSum n u j := by
  have havg := avgShift_step u hi
  have hi_bounds := mem_sites_iff.mp hi
  simp only [Finset.mem_Icc] at hj
  by_cases hji : j = i
  · subst hji
    rw [if_pos rfl]
    have hlap := partSum_laplacian u hi
    have hdiff : partSum n (step u j) j - partSum n u j = -(gap u j) / 2 := by
      unfold partSum
      rw [havg, ← Finset.sum_sub_distrib]
      have hmem : j - 1 ∈ Finset.Ico (0 : ℤ) j := by simp only [Finset.mem_Ico]; omega
      rw [Finset.sum_eq_single (j - 1)]
      · rw [shift_step, if_pos (Or.inl rfl), gap_eq_shift]; ring
      · intro k hk hkne
        simp only [Finset.mem_Ico] at hk
        have hkj : k ≠ j := by omega
        rw [shift_step, if_neg (by tauto)]; ring
      · intro h; exact absurd hmem h
    linarith
  · rw [if_neg hji]
    unfold partSum
    rw [havg]
    by_cases hlt : j < i
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_Ico] at hk
      rw [shift_step, if_neg (by omega)]
    · have hgt : i < j := by omega
      suffices h : ∑ k ∈ Finset.Ico (0 : ℤ) j, (shift (step u i) k - avgShift n u) -
          ∑ k ∈ Finset.Ico (0 : ℤ) j, (shift u k - avgShift n u) = 0 by linarith
      rw [← Finset.sum_sub_distrib]
      have hsub : {i - 1, i} ⊆ Finset.Ico (0 : ℤ) j := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp only [Finset.mem_Ico] <;> omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by omega : i - 1 ≠ i), shift_step, shift_step,
          if_pos (Or.inl rfl), if_pos (Or.inr rfl)]
        ring
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [shift_step, if_neg (by tauto)]; ring

lemma discrete_max_principle {n : ℕ} {f : ℤ → ℝ}
    (hf0 : f 0 = 0) (hfn : f n = 0)
    (hsub : ∀ i ∈ sites n, 2 * f i ≤ f (i - 1) + f (i + 1)) :
    ∀ j ∈ Finset.Icc (0 : ℤ) n, f j ≤ 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨j0, hj0, hpos0⟩ := hnot
  have hne : (Finset.Icc (0 : ℤ) n).Nonempty := ⟨j0, hj0⟩
  let M : ℝ := (Finset.Icc (0 : ℤ) n).sup' hne f
  have hM_pos : 0 < M := lt_of_lt_of_le hpos0 (Finset.le_sup' f hj0)
  let T : Finset ℤ := (Finset.Icc (0 : ℤ) n).filter fun j ↦ f j = M
  have hT_ne : T.Nonempty := by
    obtain ⟨j, hj, hMj⟩ := Finset.exists_mem_eq_sup' hne f
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hMj.symm⟩⟩
  let i : ℤ := T.min' hT_ne
  have hi_T : i ∈ T := Finset.min'_mem T hT_ne
  have hi_Icc : i ∈ Finset.Icc (0 : ℤ) n := (Finset.mem_filter.mp hi_T).1
  have hi_eq : f i = M := (Finset.mem_filter.mp hi_T).2
  have hi_ne0 : i ≠ 0 := by intro h; rw [h, hf0] at hi_eq; linarith
  have hi_nen : i ≠ n := by intro h; rw [h, hfn] at hi_eq; linarith
  have hi_site : i ∈ sites n := by
    simp only [Finset.mem_Icc] at hi_Icc
    rw [mem_sites_iff]; omega
  have hprev_Icc : i - 1 ∈ Finset.Icc (0 : ℤ) n := by
    rw [mem_sites_iff] at hi_site; simp only [Finset.mem_Icc]; omega
  have hnext_Icc : i + 1 ∈ Finset.Icc (0 : ℤ) n := by
    rw [mem_sites_iff] at hi_site; simp only [Finset.mem_Icc]; omega
  have hprev_le : f (i - 1) ≤ M := Finset.le_sup' f hprev_Icc
  have hprev_ne : f (i - 1) ≠ M := by
    intro heq
    have hmem : i - 1 ∈ T := Finset.mem_filter.mpr ⟨hprev_Icc, heq⟩
    have hle := Finset.min'_le T (i - 1) hmem
    omega
  have hprev_lt : f (i - 1) < M := lt_of_le_of_ne hprev_le hprev_ne
  have hnext_le : f (i + 1) ≤ M := Finset.le_sup' f hnext_Icc
  have hsub_i := hsub i hi_site
  linarith

lemma partSum_le_half_weight_of_sorted {n : ℕ} (hn : 1 ≤ n) {u : State} (hs : sorted n u) :
    ∀ j ∈ Finset.Icc (0 : ℤ) n, partSum n u j ≤ weight n j / 2 := by
  let f : ℤ → ℝ := fun j ↦ partSum n u j - weight n j / 2
  have hf0 : f 0 = 0 := by simp [f, partSum_zero, weight]
  have hfn : f n = 0 := by simp [f, partSum_n hn, weight]
  have hsub : ∀ i ∈ sites n, 2 * f i ≤ f (i - 1) + f (i + 1) := by
    intro i hi
    have hlap := partSum_laplacian u hi
    have hgap : gap u i ≤ 1 := hs i hi
    have hw : 2 * weight n i - weight n (i - 1) - weight n (i + 1) = 2 := by
      unfold weight; push_cast; ring
    dsimp only [f]
    linarith
  intro j hj
  have hle := discrete_max_principle hf0 hfn hsub j hj
  dsimp only [f] at hle
  linarith

def linearInit (M : ℕ) : State := fun k ↦ -(k : ℝ) * (M : ℝ)

lemma partSum_linearInit {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    ∀ j ∈ Finset.Icc (0 : ℤ) n,
      partSum n (linearInit M) j = ((M : ℝ) + 1) / 2 * weight n j := by
  let f : ℤ → ℝ := fun j ↦ partSum n (linearInit M) j - ((M : ℝ) + 1) / 2 * weight n j
  have hf0 : f 0 = 0 := by simp [f, partSum_zero, weight]
  have hfn : f n = 0 := by simp [f, partSum_n hn, weight]
  have hgap : ∀ i : ℤ, gap (linearInit M) i = (M : ℝ) + 1 := fun i ↦ by
    unfold gap linearInit; push_cast; ring
  have hlap_eq : ∀ i ∈ sites n, 2 * f i = f (i - 1) + f (i + 1) := fun i hi ↦ by
    have hlap := partSum_laplacian (linearInit M) hi
    rw [hgap i] at hlap
    have hw : 2 * weight n i - weight n (i - 1) - weight n (i + 1) = 2 := by
      unfold weight; push_cast; ring
    dsimp only [f]
    linear_combination hlap - ((M : ℝ) + 1) / 2 * hw
  have hle1 := discrete_max_principle (n := n) hf0 hfn (fun i hi ↦ le_of_eq (hlap_eq i hi))
  have hle2 := discrete_max_principle (n := n) (f := fun j ↦ -f j) (by simp [hf0]) (by simp [hfn])
    (fun i hi ↦ by linarith [hlap_eq i hi])
  intro j hj
  have h1 := hle1 j hj
  have h2 := hle2 j hj
  dsimp only [f] at h1 h2
  linarith

lemma partSum_pos_step {n : ℕ} (hn : 3 ≤ n) {u : State} {i : ℤ} (hi : i ∈ sites n)
    (hpos : ∀ j ∈ sites n, 0 < partSum n u j) :
    ∀ j ∈ sites n, 0 < partSum n (step u i) j := by
  intro j hj
  have hj_Icc : j ∈ Finset.Icc (0 : ℤ) n := by
    rw [mem_sites_iff] at hj; simp only [Finset.mem_Icc]; omega
  rw [partSum_step u hi hj_Icc]
  by_cases hji : j = i
  · subst hji
    rw [if_pos rfl]
    have hi_b := mem_sites_iff.mp hi
    by_cases h1 : j = 1
    · subst h1
      have hp0 : partSum n u 0 = 0 := partSum_zero n u
      have hp2 : 0 < partSum n u 2 := hpos 2 (by rw [mem_sites_iff]; omega)
      norm_num at hp0 ⊢
      linarith
    · have hp_prev : 0 < partSum n u (j - 1) := hpos (j - 1) (by rw [mem_sites_iff]; omega)
      have hp_next : 0 ≤ partSum n u (j + 1) := by
        by_cases hlast : j + 1 = (n : ℤ)
        · rw [hlast, partSum_n (by omega : 1 ≤ n)]
        · exact (hpos (j + 1) (by rw [mem_sites_iff]; omega)).le
      linarith
  · rw [if_neg hji]
    exact hpos j hj

/-! ### Auxiliary `z`-recurrence and `(L, D)` Lyapunov bound -/

noncomputable def delta (n : ℕ) (i : ℤ) : ℝ :=
  Real.log (weight n i / (weight n i - 1))

noncomputable def zBar (n : ℕ) (z : ℤ → ℝ) (i : ℤ) : ℝ :=
  (weight n (i - 1) * z (i - 1) + weight n (i + 1) * z (i + 1)) /
    (weight n (i - 1) + weight n (i + 1))

noncomputable def stepZ (n : ℕ) (z : ℤ → ℝ) (i : ℤ) : ℤ → ℝ :=
  Function.update z i (zBar n z i + delta n i)

noncomputable def runZ (n : ℕ) (z : ℤ → ℝ) : List ℤ → (ℤ → ℝ)
  | [] => z
  | i :: l => runZ n (stepZ n z i) l

lemma weight_ge_two {n : ℕ} (hn : 3 ≤ n) {i : ℤ} (hi : i ∈ sites n) :
    2 ≤ weight n i := by
  have hb := mem_sites_iff.mp hi
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ i)
  have hni1 : (1 : ℝ) ≤ (n : ℝ) - (i : ℝ) := by
    have : (1 : ℤ) ≤ (n : ℤ) - i := by omega
    exact_mod_cast this
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold weight
  nlinarith

lemma weight_neighbors_sum (n : ℕ) (i : ℤ) :
    weight n (i - 1) + weight n (i + 1) = 2 * (weight n i - 1) := by
  unfold weight; push_cast; ring

lemma weight_pos_of_mem {n : ℕ} {i : ℤ} (hi : i ∈ sites n) : 0 < weight n i := by
  have hb := mem_sites_iff.mp hi
  have h1 : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hb.1
  have h2 : (0 : ℝ) < (n : ℝ) - (i : ℝ) := by
    have : (0 : ℤ) < (n : ℤ) - i := by omega
    exact_mod_cast this
  unfold weight; positivity

lemma log_step_jensen {n : ℕ} (hn : 3 ≤ n) {u : State} {i : ℤ} (hi : i ∈ sites n)
    (hpos : ∀ j ∈ sites n, 0 < partSum n u j)
    {z : ℤ → ℝ} {C : ℝ} (hinv : ∀ j ∈ sites n, C - z j ≤ Real.log (partSum n u j / weight n j)) :
    ∀ j ∈ sites n, C - stepZ n z i j ≤ Real.log (partSum n (step u i) j / weight n j) := by
  intro j hj
  have hj_Icc : j ∈ Finset.Icc (0 : ℤ) n := by
    rw [mem_sites_iff] at hj; simp only [Finset.mem_Icc]; omega
  rw [partSum_step u hi hj_Icc]
  by_cases hji : j = i
  · subst hji
    rw [if_pos rfl]
    unfold stepZ
    rw [Function.update_self]
    have hw_ge2 := weight_ge_two hn hi
    have hw_pos : 0 < weight n j := by linarith
    have hw_m1_pos : 0 < weight n j - 1 := by linarith
    have hnb_sum : weight n (j - 1) + weight n (j + 1) = 2 * (weight n j - 1) :=
      weight_neighbors_sum n j
    have hnb_pos : 0 < weight n (j - 1) + weight n (j + 1) := by linarith
    let a : ℝ := weight n (j - 1) / (weight n (j - 1) + weight n (j + 1))
    let b : ℝ := weight n (j + 1) / (weight n (j - 1) + weight n (j + 1))
    have hab : a + b = 1 := by
      dsimp only [a, b]; rw [← add_div, div_self hnb_pos.ne']
    have ha_nn : 0 ≤ a := by
      have h1 : 0 ≤ weight n (j - 1) := by
        have hb := mem_sites_iff.mp hi
        have hlo : (0 : ℝ) ≤ (j : ℝ) - 1 := by
          have : (0 : ℤ) ≤ j - 1 := by omega
          exact_mod_cast this
        have hhi : (0 : ℝ) ≤ (n : ℝ) - ((j : ℝ) - 1) := by
          have : (0 : ℤ) ≤ (n : ℤ) - (j - 1) := by omega
          exact_mod_cast this
        unfold weight; push_cast; positivity
      exact div_nonneg h1 hnb_pos.le
    have hb_nn : 0 ≤ b := by
      have h1 : 0 ≤ weight n (j + 1) := by
        have hb := mem_sites_iff.mp hi
        have hlo : (0 : ℝ) ≤ (j : ℝ) + 1 := by
          have : (0 : ℤ) ≤ j + 1 := by omega
          exact_mod_cast this
        have hhi : (0 : ℝ) ≤ (n : ℝ) - ((j : ℝ) + 1) := by
          have : (0 : ℤ) ≤ (n : ℤ) - (j + 1) := by omega
          exact_mod_cast this
        unfold weight; push_cast; positivity
      exact div_nonneg h1 hnb_pos.le
    have hratio_eq : (partSum n u (j - 1) + partSum n u (j + 1)) / 2 / weight n j =
        ((weight n j - 1) / weight n j) *
          (a * (if j - 1 ∈ sites n then partSum n u (j - 1) / weight n (j - 1) else 1) +
           b * (if j + 1 ∈ sites n then partSum n u (j + 1) / weight n (j + 1) else 1)) := by
      have hL : a * (if j - 1 ∈ sites n then partSum n u (j - 1) / weight n (j - 1) else 1) =
          partSum n u (j - 1) / (2 * (weight n j - 1)) := by
        dsimp only [a]
        rw [hnb_sum]
        by_cases hm : j - 1 ∈ sites n
        · rw [if_pos hm]
          have hwp := weight_pos_of_mem hm
          field_simp [hwp.ne', hw_m1_pos.ne']
        · rw [if_neg hm]
          have hb := mem_sites_iff.mp hi
          have hj1 : j - 1 = 0 := by rw [mem_sites_iff] at hm; omega
          rw [hj1, partSum_zero]
          simp [weight]
      have hR : b * (if j + 1 ∈ sites n then partSum n u (j + 1) / weight n (j + 1) else 1) =
          partSum n u (j + 1) / (2 * (weight n j - 1)) := by
        dsimp only [b]
        rw [hnb_sum]
        by_cases hm : j + 1 ∈ sites n
        · rw [if_pos hm]
          have hwp := weight_pos_of_mem hm
          field_simp [hwp.ne', hw_m1_pos.ne']
        · rw [if_neg hm]
          have hb := mem_sites_iff.mp hi
          have hjn : j + 1 = (n : ℤ) := by rw [mem_sites_iff] at hm; omega
          rw [hjn, partSum_n (by omega : 1 ≤ n)]
          simp [weight]
      rw [hL, hR]
      field_simp [hw_pos.ne', hw_m1_pos.ne']
    let xL : ℝ := if j - 1 ∈ sites n then partSum n u (j - 1) / weight n (j - 1) else 1
    let xR : ℝ := if j + 1 ∈ sites n then partSum n u (j + 1) / weight n (j + 1) else 1
    have hxL_pos : 0 < xL := by
      dsimp only [xL]
      split_ifs with hm
      · exact div_pos (hpos _ hm) (weight_pos_of_mem hm)
      · exact zero_lt_one
    have hxR_pos : 0 < xR := by
      dsimp only [xR]
      split_ifs with hm
      · exact div_pos (hpos _ hm) (weight_pos_of_mem hm)
      · exact zero_lt_one
    have hcomb_pos : 0 < a * xL + b * xR := by
      rcases lt_or_eq_of_le ha_nn with ha_pos | ha_zero
      · have : 0 ≤ b * xR := mul_nonneg hb_nn hxR_pos.le
        nlinarith
      · have hb1 : b = 1 := by linarith
        rw [← ha_zero, hb1, zero_mul, one_mul, zero_add]; exact hxR_pos
    have hjensen : a * Real.log xL + b * Real.log xR ≤ Real.log (a * xL + b * xR) := by
      have h := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr hxL_pos)
        (Set.mem_Ioi.mpr hxR_pos) ha_nn hb_nn hab
      simpa [smul_eq_mul] using h
    have htermL : a * (C - z (j - 1)) ≤ a * Real.log xL := by
      by_cases hm : j - 1 ∈ sites n
      · refine mul_le_mul_of_nonneg_left ?_ ha_nn
        dsimp only [xL]; rw [if_pos hm]; exact hinv (j - 1) hm
      · have hb := mem_sites_iff.mp hi
        have hj1 : j - 1 = 0 := by rw [mem_sites_iff] at hm; omega
        have ha0 : a = 0 := by dsimp only [a]; rw [hj1]; simp [weight]
        rw [ha0]; simp
    have htermR : b * (C - z (j + 1)) ≤ b * Real.log xR := by
      by_cases hm : j + 1 ∈ sites n
      · refine mul_le_mul_of_nonneg_left ?_ hb_nn
        dsimp only [xR]; rw [if_pos hm]; exact hinv (j + 1) hm
      · have hb := mem_sites_iff.mp hi
        have hjn : j + 1 = (n : ℤ) := by rw [mem_sites_iff] at hm; omega
        have hb0 : b = 0 := by dsimp only [b]; rw [hjn]; simp [weight]
        rw [hb0]; simp
    have hlin : C - zBar n z j = a * (C - z (j - 1)) + b * (C - z (j + 1)) := by
      unfold zBar
      dsimp only [a, b]
      field_simp [hnb_pos.ne']
      ring
    have hdelta_eq : Real.log ((weight n j - 1) / weight n j) = -delta n j := by
      unfold delta
      rw [← Real.log_inv, inv_div]
    rw [hratio_eq, Real.log_mul (by positivity) hcomb_pos.ne', hdelta_eq]
    linarith
  · rw [if_neg hji]
    unfold stepZ
    rw [Function.update_of_ne hji]
    exact hinv j hj

noncomputable def lyapL (n : ℕ) (z : ℤ → ℝ) : ℝ :=
  ∑ j ∈ sites n, piWeight n j * z j

noncomputable def lyapD (n : ℕ) (z : ℤ → ℝ) : ℝ :=
  ∑ j ∈ Finset.Ioo (0 : ℤ) ((n : ℤ) - 1),
    weight n j * weight n (j + 1) * (z j - z (j + 1)) ^ 2

lemma lyapL_stepZ {n : ℕ} (z : ℤ → ℝ) {i : ℤ} (hi : i ∈ sites n) :
    lyapL n (stepZ n z i) - lyapL n z =
      piWeight n i * (zBar n z i - z i) + piWeight n i * delta n i := by
  unfold lyapL
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · unfold stepZ
    rw [Function.update_self]
    ring
  · intro j _ hji
    unfold stepZ
    rw [Function.update_of_ne hji]
    ring
  · intro h; exact absurd hi h

lemma lyapD_stepZ {n : ℕ} (hn : 3 ≤ n) (z : ℤ → ℝ) {i : ℤ} (hi : i ∈ sites n) :
    lyapD n (stepZ n z i) - lyapD n z =
      -piWeight n i * (zBar n z i - z i) ^ 2 + piWeight n i * (delta n i) ^ 2 := by
  have hi_b := mem_sites_iff.mp hi
  have hw_ge2 := weight_ge_two hn hi
  have hnb_sum : weight n (i - 1) + weight n (i + 1) = 2 * (weight n i - 1) :=
    weight_neighbors_sum n i
  have hnb_pos : 0 < weight n (i - 1) + weight n (i + 1) := by linarith
  have hpi : piWeight n i = weight n i * (weight n (i - 1) + weight n (i + 1)) := by
    unfold piWeight; rw [hnb_sum]; ring
  let vnew : ℝ := zBar n z i + delta n i
  have hleft_diff : ∀ t : ℝ,
      weight n (i - 1) * weight n i * (z (i - 1) - t) ^ 2 -
        weight n (i - 1) * weight n i * (z (i - 1) - z i) ^ 2 =
      weight n (i - 1) * weight n i * ((t - z (i - 1)) ^ 2 - (z i - z (i - 1)) ^ 2) := fun t ↦ by ring
  have hkey :
      weight n (i - 1) * weight n i * ((vnew - z (i - 1)) ^ 2 - (z i - z (i - 1)) ^ 2) +
      weight n i * weight n (i + 1) * ((vnew - z (i + 1)) ^ 2 - (z i - z (i + 1)) ^ 2) =
      -piWeight n i * (zBar n z i - z i) ^ 2 + piWeight n i * (delta n i) ^ 2 := by
    rw [hpi]
    have hzb : (weight n (i - 1) + weight n (i + 1)) * zBar n z i =
        weight n (i - 1) * z (i - 1) + weight n (i + 1) * z (i + 1) := by
      unfold zBar; exact mul_div_cancel₀ _ hnb_pos.ne'
    dsimp only [vnew]
    linear_combination 2 * weight n i * (zBar n z i + delta n i - z i) * hzb
  unfold lyapD
  rw [← Finset.sum_sub_distrib]
  -- Split off at most the two edges `i - 1` and `i` that contain vertex `i`
  have hterm_other : ∀ j ∈ Finset.Ioo (0 : ℤ) ((n : ℤ) - 1), j ≠ i - 1 → j ≠ i →
      weight n j * weight n (j + 1) * (stepZ n z i j - stepZ n z i (j + 1)) ^ 2 -
        weight n j * weight n (j + 1) * (z j - z (j + 1)) ^ 2 = 0 := by
    intro j _ h1 h2
    have h3 : j + 1 ≠ i := by omega
    unfold stepZ
    rw [Function.update_of_ne h2, Function.update_of_ne h3, sub_self]
  have hterm_prev :
      (if i - 1 ∈ Finset.Ioo (0 : ℤ) ((n : ℤ) - 1) then
        weight n (i - 1) * weight n ((i - 1) + 1) *
          (stepZ n z i (i - 1) - stepZ n z i ((i - 1) + 1)) ^ 2 -
        weight n (i - 1) * weight n ((i - 1) + 1) * (z (i - 1) - z ((i - 1) + 1)) ^ 2
      else 0) =
      weight n (i - 1) * weight n i * ((vnew - z (i - 1)) ^ 2 - (z i - z (i - 1)) ^ 2) := by
    by_cases hm : i - 1 ∈ Finset.Ioo (0 : ℤ) ((n : ℤ) - 1)
    · rw [if_pos hm]
      have h1 : (i - 1) + 1 = i := by omega
      rw [h1]
      unfold stepZ
      rw [Function.update_of_ne (by omega : i - 1 ≠ i), Function.update_self]
      dsimp only [vnew]; ring
    · rw [if_neg hm]
      have hi1 : i - 1 = 0 := by simp only [Finset.mem_Ioo] at hm; omega
      rw [hi1]; simp [weight]
  have hterm_cur :
      (if i ∈ Finset.Ioo (0 : ℤ) ((n : ℤ) - 1) then
        weight n i * weight n (i + 1) * (stepZ n z i i - stepZ n z i (i + 1)) ^ 2 -
        weight n i * weight n (i + 1) * (z i - z (i + 1)) ^ 2
      else 0) =
      weight n i * weight n (i + 1) * ((vnew - z (i + 1)) ^ 2 - (z i - z (i + 1)) ^ 2) := by
    by_cases hm : i ∈ Finset.Ioo (0 : ℤ) ((n : ℤ) - 1)
    · rw [if_pos hm]
      unfold stepZ
      rw [Function.update_self, Function.update_of_ne (by omega : i + 1 ≠ i)]
      dsimp only [vnew]; ring
    · rw [if_neg hm]
      have hin : i + 1 = (n : ℤ) := by simp only [Finset.mem_Ioo] at hm; omega
      rw [hin]; simp [weight]
  let g : ℤ → ℝ := fun j ↦
    weight n j * weight n (j + 1) * (stepZ n z i j - stepZ n z i (j + 1)) ^ 2 -
      weight n j * weight n (j + 1) * (z j - z (j + 1)) ^ 2
  have hsum_eq : ∑ j ∈ Finset.Ioo (0 : ℤ) ((n : ℤ) - 1), g j =
      (if i - 1 ∈ Finset.Ioo (0 : ℤ) ((n : ℤ) - 1) then g (i - 1) else 0) +
      (if i ∈ Finset.Ioo (0 : ℤ) ((n : ℤ) - 1) then g i else 0) := by
    have hsplit : ∑ j ∈ Finset.Ioo (0 : ℤ) ((n : ℤ) - 1), g j =
        ∑ j ∈ (Finset.Ioo (0 : ℤ) ((n : ℤ) - 1)) ∩ ({i - 1, i} : Finset ℤ), g j := by
      refine (Finset.sum_subset Finset.inter_subset_left fun j hj hnot ↦ ?_).symm
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, not_and, not_or] at hnot
      exact hterm_other j hj (hnot hj).1 (hnot hj).2
    rw [hsplit]
    have hpair : ∑ j ∈ ({i - 1, i} : Finset ℤ),
        (if j ∈ Finset.Ioo (0 : ℤ) ((n : ℤ) - 1) then g j else 0) =
        ∑ j ∈ (Finset.Ioo (0 : ℤ) ((n : ℤ) - 1)) ∩ ({i - 1, i} : Finset ℤ), g j := by
      rw [Finset.sum_ite_mem, Finset.inter_comm]
    rw [← hpair, Finset.sum_pair (by omega : i - 1 ≠ i)]
  change ∑ j ∈ Finset.Ioo (0 : ℤ) ((n : ℤ) - 1), g j = _
  rw [hsum_eq]
  dsimp only [g]
  rw [hterm_prev, hterm_cur, hkey]

lemma delta_le_inv {n : ℕ} (hn : 3 ≤ n) {i : ℤ} (hi : i ∈ sites n) :
    0 ≤ delta n i ∧ delta n i ≤ 1 / (weight n i - 1) := by
  have hw := weight_ge_two hn hi
  have h1 : 0 < weight n i - 1 := by linarith
  have h2 : 1 ≤ weight n i / (weight n i - 1) := by
    rw [one_le_div h1]; linarith
  refine ⟨Real.log_nonneg h2, ?_⟩
  unfold delta
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < weight n i / (weight n i - 1))
  have hsub : weight n i / (weight n i - 1) - 1 = 1 / (weight n i - 1) := by
    field_simp [h1.ne']; ring
  linarith

lemma lyap_step_bound {n : ℕ} (hn : 3 ≤ n) (z : ℤ → ℝ) {i : ℤ} (hi : i ∈ sites n) :
    let lam : ℝ := ((n : ℝ) ^ 2 - 4) / 10
    (lyapL n (stepZ n z i) + lam * lyapD n (stepZ n z i)) -
      (lyapL n z + lam * lyapD n z) ≤ 8 * ((n : ℝ) ^ 2 - 4) / 5 := by
  intro lam
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlam_pos : 0 < lam := by dsimp only [lam]; nlinarith
  have hw_ge2 := weight_ge_two hn hi
  have hw_m1_pos : 0 < weight n i - 1 := by linarith
  have hw_le : weight n i ≤ (n : ℝ) ^ 2 / 4 := by
    unfold weight
    nlinarith [sq_nonneg ((i : ℝ) - (n : ℝ) / 2)]
  have hpi_nn : 0 ≤ piWeight n i := by unfold piWeight; nlinarith
  have ⟨hd_nn, hd_le⟩ := delta_le_inv hn hi
  have hdL := lyapL_stepZ z hi
  have hdD := lyapD_stepZ hn z hi
  have hdiff : (lyapL n (stepZ n z i) + lam * lyapD n (stepZ n z i)) -
      (lyapL n z + lam * lyapD n z) =
      piWeight n i * ((zBar n z i - z i) - lam * (zBar n z i - z i) ^ 2) +
        piWeight n i * delta n i + lam * piWeight n i * (delta n i) ^ 2 := by
    linear_combination hdL + lam * hdD
  have hquad : (zBar n z i - z i) - lam * (zBar n z i - z i) ^ 2 ≤ 1 / (4 * lam) := by
    have hsq : 0 ≤ lam * ((zBar n z i - z i) - 1 / (2 * lam)) ^ 2 :=
      mul_nonneg hlam_pos.le (sq_nonneg _)
    have hid : 1 / (4 * lam) - ((zBar n z i - z i) - lam * (zBar n z i - z i) ^ 2) =
        lam * ((zBar n z i - z i) - 1 / (2 * lam)) ^ 2 := by
      field_simp [hlam_pos.ne']; ring
    linarith
  have h1 : piWeight n i * ((zBar n z i - z i) - lam * (zBar n z i - z i) ^ 2) ≤
      piWeight n i / (4 * lam) := by
    rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left hquad hpi_nn
  have h2 : piWeight n i * delta n i ≤ 2 * weight n i := by
    calc
      piWeight n i * delta n i ≤ piWeight n i * (1 / (weight n i - 1)) :=
        mul_le_mul_of_nonneg_left hd_le hpi_nn
      _ = 2 * weight n i := by
        unfold piWeight; field_simp [hw_m1_pos.ne']
  have h3 : lam * piWeight n i * (delta n i) ^ 2 ≤ 2 * lam * (weight n i / (weight n i - 1)) := by
    have hd2 : (delta n i) ^ 2 ≤ (1 / (weight n i - 1)) ^ 2 := by nlinarith only [hd_nn, hd_le]
    calc
      lam * piWeight n i * (delta n i) ^ 2
          ≤ lam * piWeight n i * (1 / (weight n i - 1)) ^ 2 :=
        mul_le_mul_of_nonneg_left hd2 (mul_nonneg hlam_pos.le hpi_nn)
      _ = 2 * lam * (weight n i / (weight n i - 1)) := by
        unfold piWeight; field_simp [hw_m1_pos.ne']
  have h4 : piWeight n i / (4 * lam) ≤ 5 * (n : ℝ) ^ 2 / 16 := by
    have hn4 : 0 < (n : ℝ) ^ 2 - 4 := by nlinarith only [hn3]
    have hpi_le : piWeight n i ≤ 2 * ((n : ℝ) ^ 2 / 4) * ((n : ℝ) ^ 2 / 4 - 1) := by
      unfold piWeight; nlinarith only [hw_ge2, hw_le]
    have hident : 2 * ((n : ℝ) ^ 2 / 4) * ((n : ℝ) ^ 2 / 4 - 1) =
        (5 * (n : ℝ) ^ 2 / 16) * (4 * lam) := by
      dsimp only [lam]; ring
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsum_terms :
      piWeight n i / (4 * lam) + 2 * weight n i + 2 * lam * (weight n i / (weight n i - 1)) ≤
        8 * ((n : ℝ) ^ 2 - 4) / 5 := by
    by_cases hn_eq3 : n = 3
    · subst hn_eq3
      have hi12 : i = 1 ∨ i = 2 := by rw [mem_sites_iff] at hi; omega
      rcases hi12 with rfl | rfl <;>
        (dsimp only [lam]; unfold piWeight weight; norm_num)
    · have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
      have hw_ge3 : 3 ≤ weight n i := by
        have hb := mem_sites_iff.mp hi
        have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ i)
        have hni1 : (1 : ℝ) ≤ (n : ℝ) - (i : ℝ) := by
          have : (1 : ℤ) ≤ (n : ℤ) - i := by omega
          exact_mod_cast this
        unfold weight; nlinarith only [hi1, hni1, hn4]
      have hfrac : weight n i / (weight n i - 1) ≤ 3 / 2 := by
        rw [div_le_iff₀ hw_m1_pos]; linarith
      have h32 : 2 * lam * (weight n i / (weight n i - 1)) ≤ 3 * lam := by
        nlinarith only [hlam_pos, hfrac]
      dsimp only [lam] at h32 ⊢
      nlinarith only [h4, hw_le, h32, hn4]
  linarith

lemma lower_bound_linearInit {n : ℕ} (hn : 3 ≤ n) (M : ℕ) {l : List ℤ}
    (hfol : follows (legal n) (linearInit M) l) (hsort : sorted n (run (linearInit M) l)) :
    totalWeight n * Real.log (1 + (M : ℝ)) / 4 ≤ (l.length : ℝ) := by
  let C : ℝ := Real.log (((M : ℝ) + 1) / 2)
  have hpos0 : ∀ j ∈ sites n, 0 < partSum n (linearInit M) j := fun j hj ↦ by
    have hj_Icc : j ∈ Finset.Icc (0 : ℤ) n := by
      rw [mem_sites_iff] at hj; simp only [Finset.mem_Icc]; omega
    rw [partSum_linearInit (by omega : 1 ≤ n) M j hj_Icc]
    have hw := weight_pos_of_mem hj
    positivity
  have hinv0 : ∀ j ∈ sites n,
      C - (0 : ℤ → ℝ) j ≤ Real.log (partSum n (linearInit M) j / weight n j) := fun j hj ↦ by
    have hj_Icc : j ∈ Finset.Icc (0 : ℤ) n := by
      rw [mem_sites_iff] at hj; simp only [Finset.mem_Icc]; omega
    rw [partSum_linearInit (by omega : 1 ≤ n) M j hj_Icc]
    have hw := weight_pos_of_mem hj
    rw [mul_div_cancel_right₀ _ hw.ne']
    simp [C]
  -- Joint induction over the list `l` tracking positivity, `C - z ≤ log(S/w)`, and the Lyapunov bound
  let lam : ℝ := ((n : ℝ) ^ 2 - 4) / 10
  have hlam_pos : 0 < lam := by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [lam]; nlinarith
  have hind : ∀ (ls : List ℤ) (u : State) (z : ℤ → ℝ),
      follows (legal n) u ls →
      (∀ j ∈ sites n, 0 < partSum n u j) →
      (∀ j ∈ sites n, C - z j ≤ Real.log (partSum n u j / weight n j)) →
      (∀ j ∈ sites n, C - runZ n z ls j ≤ Real.log (partSum n (run u ls) j / weight n j)) ∧
      (lyapL n (runZ n z ls) + lam * lyapD n (runZ n z ls)) - (lyapL n z + lam * lyapD n z) ≤
        (ls.length : ℝ) * (8 * ((n : ℝ) ^ 2 - 4) / 5) := by
    intro ls
    induction ls with
    | nil =>
      intro u z _ _ hinv
      exact ⟨hinv, by simp [runZ]⟩
    | cons i ls ih =>
      intro u z hfl hp hi_inv
      have hpos' := partSum_pos_step hn hfl.1.1 hp
      have hinv' := log_step_jensen hn hfl.1.1 hp hi_inv
      obtain ⟨hinv_end, hlyap_tail⟩ := ih (step u i) (stepZ n z i) hfl.2 hpos' hinv'
      have hlyap_one := lyap_step_bound hn z hfl.1.1
      refine ⟨hinv_end, ?_⟩
      simp only [runZ, List.length_cons, Nat.cast_add, Nat.cast_one]
      dsimp only [lam] at hlyap_tail ⊢
      linarith
  obtain ⟨hinv_end, hlyap_end⟩ := hind l (linearInit M) (fun _ ↦ 0) hfol hpos0 hinv0
  let zT : ℤ → ℝ := runZ n (fun _ ↦ 0) l
  have hzT_ge : ∀ j ∈ sites n, Real.log (1 + (M : ℝ)) ≤ zT j := by
    intro j hj
    have hj_Icc : j ∈ Finset.Icc (0 : ℤ) n := by
      rw [mem_sites_iff] at hj; simp only [Finset.mem_Icc]; omega
    have h1 := hinv_end j hj
    have h2 : partSum n (run (linearInit M) l) j / weight n j ≤ 1 / 2 := by
      have hw := weight_pos_of_mem hj
      have hle := partSum_le_half_weight_of_sorted (by omega : 1 ≤ n) hsort j hj_Icc
      rw [div_le_iff₀ hw]; linarith
    have hpos_end : 0 < partSum n (run (linearInit M) l) j / weight n j := by
      have hpos_all : ∀ (ls : List ℤ) (u : State), follows (legal n) u ls →
          (∀ j ∈ sites n, 0 < partSum n u j) →
          ∀ j ∈ sites n, 0 < partSum n (run u ls) j := by
        intro ls
        induction ls with
        | nil => intro u _ hp; exact hp
        | cons a ls ih => intro u hfl hp; exact ih _ hfl.2 (partSum_pos_step hn hfl.1.1 hp)
      exact div_pos (hpos_all l (linearInit M) hfol hpos0 j hj) (weight_pos_of_mem hj)
    have hlog_le : Real.log (partSum n (run (linearInit M) l) j / weight n j) ≤ Real.log (1 / 2) :=
      Real.log_le_log hpos_end h2
    have hC_sub : C - Real.log (1 / 2) = Real.log (1 + (M : ℝ)) := by
      dsimp only [C]
      rw [← Real.log_div (by positivity) (by norm_num)]
      congr 1; ring
    change C - zT j ≤ _ at h1
    linarith
  have hL0 : lyapL n (fun _ ↦ 0) = 0 := by simp [lyapL]
  have hD0 : lyapD n (fun _ ↦ 0) = 0 := by simp [lyapD]
  have hDT_nn : 0 ≤ lyapD n zT := by
    unfold lyapD
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have hj1 : j ∈ sites n := by
      simp only [Finset.mem_Ioo] at hj; rw [mem_sites_iff]; omega
    have hj2 : j + 1 ∈ sites n := by
      simp only [Finset.mem_Ioo] at hj; rw [mem_sites_iff]; omega
    exact mul_nonneg (mul_nonneg (weight_pos_of_mem hj1).le (weight_pos_of_mem hj2).le)
      (sq_nonneg _)
  have hLT_ge : (∑ j ∈ sites n, piWeight n j) * Real.log (1 + (M : ℝ)) ≤ lyapL n zT := by
    unfold lyapL
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hpi_nn : 0 ≤ piWeight n j := by
      have hw := weight_ge_two hn hj
      unfold piWeight; nlinarith
    exact mul_le_mul_of_nonneg_left (hzT_ge j hj) hpi_nn
  have hsum_pi := sum_piWeight n
  have hLT_le : lyapL n zT ≤ (l.length : ℝ) * (8 * ((n : ℝ) ^ 2 - 4) / 5) := by
    change (lyapL n zT + lam * lyapD n zT) - (lyapL n (fun _ ↦ 0) + lam * lyapD n (fun _ ↦ 0)) ≤ _
      at hlyap_end
    rw [hL0, hD0] at hlyap_end
    nlinarith only [hlyap_end, hlam_pos, hDT_nn]
  have hn4 : 0 < (n : ℝ) ^ 2 - 4 := by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hn3]
  have hcomb : 2 * ((n : ℝ) ^ 2 - 4) * totalWeight n * Real.log (1 + (M : ℝ)) ≤
      8 * ((n : ℝ) ^ 2 - 4) * (l.length : ℝ) := by
    have h1 : 5 * (∑ j ∈ sites n, piWeight n j) * Real.log (1 + (M : ℝ)) ≤
        5 * ((l.length : ℝ) * (8 * ((n : ℝ) ^ 2 - 4) / 5)) := by linarith
    rw [hsum_pi] at h1
    linarith
  nlinarith only [hcomb, hn4]

/-! ### Part 5: Conjunct 3 (`n ≤ 2`) and Conjunct 4 (`n = 4` witness) -/

lemma small_n_bound {n : ℕ} (hn : n ≤ 2) (u : State) :
    ∃ l : List ℤ, follows (greedy n) u l ∧ sorted n (run u l) ∧ l.length ≤ 1 := by
  interval_cases n
  · exact ⟨[], trivial, fun i hi ↦ by simp [sites_zero] at hi, Nat.zero_le _⟩
  · exact ⟨[], trivial, fun i hi ↦ by simp [sites_one] at hi, Nat.zero_le _⟩
  · by_cases h : gap u 1 ≤ 1
    · refine ⟨[], trivial, fun i hi ↦ ?_, Nat.zero_le _⟩
      have hi1 : i = 1 := by rw [mem_sites_iff] at hi; omega
      subst hi1; exact h
    · push Not at h
      refine ⟨[1], ⟨?_, trivial⟩, ?_, le_rfl⟩
      · refine ⟨⟨by rw [mem_sites_iff]; omega, h⟩, fun j hj ↦ ?_⟩
        have hj1 : j = 1 := by rw [mem_sites_iff] at hj; omega
        subst hj1; exact ⟨le_rfl, fun _ ↦ le_rfl⟩
      · intro i hi
        have hi1 : i = 1 := by rw [mem_sites_iff] at hi; omega
        subst hi1
        simp only [run, gap, step]
        norm_num
        linarith

def mk4 (a b c d : ℝ) : State := fun k ↦
  if k = 0 then a else if k = 1 then b else if k = 2 then c else if k = 3 then d else 0

lemma step_mk4_1 (a b c d : ℝ) :
    step (mk4 a b c d) 1 = mk4 ((a + b - 1) / 2) ((a + b + 1) / 2) c d := by
  ext k
  by_cases h0 : k = 0
  · subst h0; simp [step, mk4]
  · by_cases h1 : k = 1
    · subst h1; simp [step, mk4]
    · by_cases h2 : k = 2
      · subst h2; simp [step, mk4]
      · by_cases h3 : k = 3
        · subst h3; simp [step, mk4]
        · simp [step, mk4, h0, h1, h2, h3]

lemma step_mk4_2 (a b c d : ℝ) :
    step (mk4 a b c d) 2 = mk4 a ((b + c - 1) / 2) ((b + c + 1) / 2) d := by
  ext k
  by_cases h0 : k = 0
  · subst h0; simp [step, mk4]
  · by_cases h1 : k = 1
    · subst h1; simp [step, mk4]
    · by_cases h2 : k = 2
      · subst h2; simp [step, mk4]
      · by_cases h3 : k = 3
        · subst h3; simp [step, mk4]
        · simp [step, mk4, h0, h1, h2, h3]

lemma step_mk4_3 (a b c d : ℝ) :
    step (mk4 a b c d) 3 = mk4 a b ((c + d - 1) / 2) ((c + d + 1) / 2) := by
  ext k
  by_cases h0 : k = 0
  · subst h0; simp [step, mk4]
  · by_cases h1 : k = 1
    · subst h1; simp [step, mk4]
    · by_cases h2 : k = 2
      · subst h2; simp [step, mk4]
      · by_cases h3 : k = 3
        · subst h3; simp [step, mk4]
        · simp [step, mk4, h0, h1, h2, h3]

lemma greedy_not_optimal_four :
    ∃ u : State, ∃ g l : List ℤ, (∀ k, ∃ z : ℤ, u k = z) ∧
      follows (greedy 4) u g ∧ sorted 4 (run u g) ∧
      follows (legal 4) u l ∧ sorted 4 (run u l) ∧ l.length < g.length := by
  let u : State := mk4 0 (-1) (-2) (-1)
  have hsite4 : ∀ j : ℤ, j ∈ sites 4 ↔ j = 1 ∨ j = 2 ∨ j = 3 := fun j ↦ by
    rw [mem_sites_iff]; omega
  have hg1 : step u 1 = mk4 (-1) 0 (-2) (-1) := by
    dsimp only [u]; rw [step_mk4_1]; congr 1 <;> norm_num
  have hg2 : step (mk4 (-1) 0 (-2) (-1)) 2 = mk4 (-1) (-3/2) (-1/2) (-1) := by
    rw [step_mk4_2]; congr 1 <;> norm_num
  have hg3 : step (mk4 (-1) (-3/2) (-1/2) (-1)) 1 = mk4 (-7/4) (-3/4) (-1/2) (-1) := by
    rw [step_mk4_1]; congr 1 <;> norm_num
  have hg4 : step (mk4 (-7/4) (-3/4) (-1/2) (-1)) 3 = mk4 (-7/4) (-3/4) (-5/4) (-1/4) := by
    rw [step_mk4_3]; congr 1 <;> norm_num
  have hg5 : step (mk4 (-7/4) (-3/4) (-5/4) (-1/4)) 2 = mk4 (-7/4) (-3/2) (-1/2) (-1/4) := by
    rw [step_mk4_2]; congr 1 <;> norm_num
  have hl1 : step u 2 = mk4 0 (-2) (-1) (-1) := by
    dsimp only [u]; rw [step_mk4_2]; congr 1 <;> norm_num
  have hl2 : step (mk4 0 (-2) (-1) (-1)) 1 = mk4 (-3/2) (-1/2) (-1) (-1) := by
    rw [step_mk4_1]; congr 1 <;> norm_num
  have hl3 : step (mk4 (-3/2) (-1/2) (-1) (-1)) 2 = mk4 (-3/2) (-5/4) (-1/4) (-1) := by
    rw [step_mk4_2]; congr 1 <;> norm_num
  have hl4 : step (mk4 (-3/2) (-5/4) (-1/4) (-1)) 3 = mk4 (-3/2) (-5/4) (-9/8) (-1/8) := by
    rw [step_mk4_3]; congr 1 <;> norm_num
  refine ⟨u, [1, 2, 1, 3, 2], [2, 1, 2, 3], ?_, ?_, ?_, ?_, ?_, by decide⟩
  · intro k
    dsimp only [u, mk4]
    split_ifs
    · exact ⟨0, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
    · exact ⟨-2, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
    · refine ⟨⟨by rw [hsite4]; omega, by dsimp [u, mk4, gap]; norm_num⟩, fun j hj ↦ ?_⟩
      rw [hsite4] at hj; rcases hj with rfl | rfl | rfl <;> (dsimp [u, mk4, gap]; norm_num)
    · rw [hg1]
      refine ⟨⟨by rw [hsite4]; omega, by dsimp [mk4, gap]; norm_num⟩, fun j hj ↦ ?_⟩
      rw [hsite4] at hj; rcases hj with rfl | rfl | rfl <;> (dsimp [mk4, gap]; norm_num)
    · rw [hg1, hg2]
      refine ⟨⟨by rw [hsite4]; omega, by dsimp [mk4, gap]; norm_num⟩, fun j hj ↦ ?_⟩
      rw [hsite4] at hj; rcases hj with rfl | rfl | rfl <;> (dsimp [mk4, gap]; norm_num)
    · rw [hg1, hg2, hg3]
      refine ⟨⟨by rw [hsite4]; omega, by dsimp [mk4, gap]; norm_num⟩, fun j hj ↦ ?_⟩
      rw [hsite4] at hj; rcases hj with rfl | rfl | rfl <;> (dsimp [mk4, gap]; norm_num)
    · rw [hg1, hg2, hg3, hg4]
      refine ⟨⟨by rw [hsite4]; omega, by dsimp [mk4, gap]; norm_num⟩, fun j hj ↦ ?_⟩
      rw [hsite4] at hj; rcases hj with rfl | rfl | rfl <;> (dsimp [mk4, gap]; norm_num)
  · intro j hj
    simp only [run, hg1, hg2, hg3, hg4, hg5]
    rw [hsite4] at hj; rcases hj with rfl | rfl | rfl <;> (dsimp [mk4, gap]; norm_num)
  · refine ⟨⟨by rw [hsite4]; omega, by dsimp [u, mk4, gap]; norm_num⟩,
      ⟨by rw [hsite4]; omega, by rw [hl1]; dsimp [mk4, gap]; norm_num⟩,
      ⟨by rw [hsite4]; omega, by rw [hl1, hl2]; dsimp [mk4, gap]; norm_num⟩,
      ⟨by rw [hsite4]; omega, by rw [hl1, hl2, hl3]; dsimp [mk4, gap]; norm_num⟩, trivial⟩
  · intro j hj
    simp only [run, hl1, hl2, hl3, hl4]
    rw [hsite4] at hj; rcases hj with rfl | rfl | rfl <;> (dsimp [mk4, gap]; norm_num)

end AveragingAlgorithm

theorem OMA.solution : type_of% @OMA.S_mo_218359.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn s hs
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    refine ⟨⟨fun u hu ↦ AveragingAlgorithm.greedy_upper_uniform hn hs hu, ?_⟩,
      ⟨fun u hu ↦ AveragingAlgorithm.greedy_upper_growing hn hs hu, ?_⟩⟩
    · let M : ℕ := ⌊s / (n : ℝ)⌋₊
      refine ⟨AveragingAlgorithm.linearInit M, ?_, ?_, fun l hfol hsort ↦
        AveragingAlgorithm.lower_bound_linearInit hn M hfol hsort⟩
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        unfold AveragingAlgorithm.linearInit
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
        have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k ≤ (n : ℤ))
        have hM : (M : ℝ) ≤ s / (n : ℝ) := Nat.floor_le (div_nonneg hs hn_pos.le)
        rw [abs_mul, abs_neg, abs_of_nonneg hk0, abs_of_nonneg (Nat.cast_nonneg M)]
        calc
          (k : ℝ) * (M : ℝ) ≤ (n : ℝ) * (s / (n : ℝ)) :=
            mul_le_mul hkn hM (Nat.cast_nonneg M) hn_pos.le
          _ = s := mul_div_cancel₀ s hn_pos.ne'
      · intro k
        exact ⟨-k * (M : ℤ), by unfold AveragingAlgorithm.linearInit; push_cast; ring⟩
    · let M : ℕ := ⌊s⌋₊
      refine ⟨AveragingAlgorithm.linearInit M, ?_, ?_, fun l hfol hsort ↦
        AveragingAlgorithm.lower_bound_linearInit hn M hfol hsort⟩
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        unfold AveragingAlgorithm.linearInit
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
        have hM : (M : ℝ) ≤ s := Nat.floor_le hs
        rw [abs_mul, abs_neg, abs_of_nonneg hk0, abs_of_nonneg (Nat.cast_nonneg M)]
        nlinarith
      · intro k
        exact ⟨-k * (M : ℤ), by unfold AveragingAlgorithm.linearInit; push_cast; ring⟩
  · exact AveragingAlgorithm.six_mul_totalWeight
  · exact fun n hn u ↦ AveragingAlgorithm.small_n_bound hn u
  · exact AveragingAlgorithm.greedy_not_optimal_four
