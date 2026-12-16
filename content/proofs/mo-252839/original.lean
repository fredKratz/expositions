import OMAStatements.S_mo_252839

namespace DoublingDigits

open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology

abbrev q1 := Fin 4
abbrev q2 (n : ℕ) := Fin n → q1
abbrev q3 := ℕ → q1

private noncomputable def q4 (d : q1) : ℝ≥0 :=
  if d.val = 0 ∨ d.val = 3 then 1 / 10 else 7 / 10

private theorem q5 (d : q1) : 1 / 10 ≤ q4 d ∧ q4 d ≤ 7 / 10 := by
  fin_cases d <;> norm_num [q4, ← NNReal.coe_le_coe]

private theorem q6 : (∑ d : q1, q4 d) = 8 / 5 := by
  apply NNReal.coe_injective
  push_cast
  norm_num [Fin.sum_univ_succ, q4]

private theorem q7 : (∑ d : q1, (q4 d : ℝ≥0∞)^2) = 1 := by
  have h : (∑ d : q1, (q4 d : ℝ≥0)^2) = 1 := by
    apply NNReal.coe_injective
    push_cast
    norm_num [Fin.sum_univ_succ, q4]
  exact_mod_cast h

private noncomputable def q8 : Measure q1 :=
  (PMF.ofFintype (fun d => (q4 d : ℝ≥0∞)^2) q7).toMeasure

private instance : IsProbabilityMeasure q8 := by
  unfold q8
  infer_instance

private theorem q9 (d : q1) :
    q8 {d} = (q4 d : ℝ≥0∞)^2 := by
  exact PMF.toMeasure_apply_singleton _ d (measurableSet_singleton d)

private noncomputable def q10 : Measure q3 :=
  Measure.infinitePi (fun _ : ℕ => q8)

private instance : IsProbabilityMeasure q10 := by
  unfold q10
  infer_instance

private def q11 : (n : ℕ) → q2 n ≃ Fin (4^n)
  | 0 => (Equiv.ofUnique (q2 0) (Fin 1)).trans (finCongr (pow_zero 4).symm)
  | n + 1 =>
    (Fin.snocEquiv (fun _ => q1)).symm.trans
      ((Equiv.prodComm _ _).trans
        (((q11 n).prodCongr (Equiv.refl _)).trans
          (finProdFinEquiv.trans (finCongr (pow_succ 4 n).symm))))

private theorem q12 (n : ℕ) (w : q2 (n + 1)) :
    (q11 (n + 1) w).val =
      4 * (q11 n (fun i => w i.castSucc)).val + (w (Fin.last n)).val := by
  simp [q11, Fin.snocEquiv, add_comm]
  rfl

private def q13 (a : q3) (n : ℕ) : q2 n :=
  fun i => a i.val

private theorem q14 (a : q3) (n : ℕ) :
    (∑ i ∈ Finset.range n, Real.ofDigitsTerm a i) =
      ((q11 n (q13 a n)).val : ℝ) / 4^n := by
  induction n with
  | zero =>
    have hz := (q11 0 (q13 a 0)).isLt
    norm_num at hz
    norm_num [show (q11 0 (q13 a 0)).val = 0 by omega]
  | succ n ih =>
    have hprefix : (fun i : Fin n => q13 a (n + 1) i.castSucc) = q13 a n := rfl
    rw [Finset.sum_range_succ, ih, q12, hprefix]
    simp only [q13, Fin.val_last, Real.ofDigitsTerm, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    field_simp

private noncomputable def q15 (n : ℕ) (k : ℤ) : Set ℝ :=
  Icc ((k : ℝ) / 4^n) (((k : ℝ) + 1) / 4^n)

private theorem q16 (a : q3) (n : ℕ) :
    Real.ofDigits a ∈ q15 n ((q11 n (q13 a n)).val : ℤ) := by
  rw [Real.ofDigits_eq_sum_add_ofDigits a n, q14]
  simp only [q15, Nat.cast_ofNat, Int.cast_natCast, Set.mem_Icc]
  have hlo := Real.ofDigits_nonneg (fun i => a (i + n))
  have hhi := Real.ofDigits_le_one (fun i => a (i + n))
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · rw [add_div]
    apply add_le_add le_rfl
    simpa only [one_div] using mul_le_of_le_one_right (by positivity) hhi

private noncomputable def q17 {n : ℕ} (w : q2 n) : ℝ≥0 := ∏ i, q4 (w i)

private theorem q18 (n : ℕ) :
    (∑ w : q2 n, q17 w) = (8 / 5)^n := by
  simp only [q17]
  rw [← Fintype.prod_sum]
  simp [q6, div_pow]

private theorem q19 {n : ℕ} (w : q2 n) : 0 < q17 w := by
  refine Finset.prod_pos fun i _ => ?_
  exact lt_of_lt_of_le (by norm_num) (q5 (w i)).1

private theorem q20 {n : ℕ} (w : q2 n) : q17 w ≤ (7 / 10)^n := by
  calc
    _ ≤ ∏ _ : Fin n, (7 / 10 : ℝ≥0) :=
      Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => (q5 (w i)).2)
    _ = _ := by simp [div_pow]

private def q21 {n : ℕ} (w : q2 n) : Set q3 :=
  {a | q13 a n = w}

private theorem q22 {n : ℕ} (w : q2 n) :
    q10 (q21 w) = (q17 w : ℝ≥0∞)^2 := by
  let t (i : ℕ) : Set q1 := if hi : i < n then {w ⟨i, hi⟩} else ∅
  have ht {i : ℕ} (hi : i ∈ Finset.range n) : t i = {w ⟨i, Finset.mem_range.mp hi⟩} :=
    dif_pos _
  have hC : q21 w = (↑(Finset.range n) : Set ℕ).pi t := by
    ext a
    constructor
    · intro ha i hi
      have h := congrFun (show q13 a n = w from ha) ⟨i, Finset.mem_range.mp hi⟩
      simpa only [ht hi, Set.mem_singleton_iff, q13] using h
    · intro ha
      change q13 a n = w
      funext i
      have hi : i.val ∈ Finset.range n := Finset.mem_range.mpr i.isLt
      simpa only [ht hi, Set.mem_singleton_iff, q13] using ha i.val hi
  rw [hC, q10, Measure.infinitePi_pi (μ := fun _ : ℕ => q8)
    (s := Finset.range n) (t := t) (fun _ hi => ht hi ▸ measurableSet_singleton _)]
  rw [q17, ENNReal.ofNNReal_finsetProd, ← Finset.prod_pow]
  refine Finset.prod_bij (fun i hi => (⟨i, Finset.mem_range.mp hi⟩ : Fin n)) ?_ ?_ ?_ ?_
  · simp
  · exact fun _ _ _ _ h => congrArg Fin.val h
  · intro j _
    exact ⟨j, Finset.mem_range.mpr j.isLt, rfl⟩
  · intro i hi
    rw [ht hi, q9]

-- Push the weighted digit product to the unit q83.
private noncomputable def q23 : Measure ℝ :=
  q10.map (Real.ofDigits (b := 4))

private instance : IsProbabilityMeasure q23 :=
  Measure.isProbabilityMeasure_map Real.continuous_ofDigits.aemeasurable

private theorem q24 (n : ℕ) (k : ℤ) :
    q10 {a | ((q11 n (q13 a n)).val : ℤ) = k} ≤
      (((7 / 10 : ℝ≥0) : ℝ≥0∞)^2)^n := by
  let S : Set q3 := {a | ((q11 n (q13 a n)).val : ℤ) = k}
  rcases Set.eq_empty_or_nonempty S with hempty | ⟨a, ha⟩
  · change q10 S ≤ _
    rw [hempty, measure_empty]
    exact bot_le
  · have hS : S = q21 (q13 a n) := by
      ext b
      change (((q11 n (q13 b n)).val : ℤ) = k) ↔ q13 b n = q13 a n
      change ((q11 n (q13 a n)).val : ℤ) = k at ha
      rw [← ha]
      exact ⟨fun h => (q11 n).injective (Fin.ext (Int.ofNat.inj h)),
        fun h => congrArg (fun w => ((q11 n w).val : ℤ)) h⟩
    change q10 S ≤ _
    rw [hS, q22]
    calc
      _ ≤ ((↑((7 / 10 : ℝ≥0)^n) : ℝ≥0∞))^2 := by
        gcongr
        exact q20 _
      _ = _ := by rw [ENNReal.coe_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 2]

private theorem q25 {x : ℝ} {n : ℕ} {k : ℤ} (hx : x ∈ q15 n k) :
    k ≤ ⌊(4 : ℝ)^n * x⌋ ∧ ⌊(4 : ℝ)^n * x⌋ ≤ k + 1 := by
  have hp : (0 : ℝ) < 4^n := by positivity
  constructor
  · apply Int.le_floor.mpr
    have hh := (div_le_iff₀ hp).mp hx.1
    simpa [mul_comm x] using hh
  · have h : x * 4^n ≤ ((k + 1 : ℤ) : ℝ) := by
      simpa using (le_div_iff₀ hp).mp hx.2
    simpa [mul_comm x] using Int.floor_mono h

private instance : NullSingletonClass q23 := by
  constructor
  intro x
  have hle (n : ℕ) : q23 {x} ≤ 2 * (((7 / 10 : ℝ≥0) : ℝ≥0∞)^2)^n := by
    let k : ℤ := ⌊(4 : ℝ)^n * x⌋
    let S (j : ℤ) : Set q3 := {a | ((q11 n (q13 a n)).val : ℤ) = j}
    have hpre : (Real.ofDigits (b := 4)) ⁻¹' {x} ⊆ S k ∪ S (k - 1) := by
      intro a ha
      have hx : Real.ofDigits a = x := ha
      have hmem := q16 a n
      rw [hx] at hmem
      obtain ⟨hl, hr⟩ := q25 hmem
      change ((q11 n (q13 a n)).val : ℤ) ≤ k at hl
      change k ≤ (q11 n (q13 a n)).val + 1 at hr
      have hh : ((q11 n (q13 a n)).val : ℤ) = k ∨
          ((q11 n (q13 a n)).val : ℤ) = k - 1 := by omega
      exact hh
    rw [q23, Measure.map_apply Real.continuous_ofDigits.measurable (measurableSet_singleton x)]
    apply (measure_mono hpre).trans
    apply (measure_union_le _ _).trans
    rw [two_mul]
    exact add_le_add (q24 n k) (q24 n (k - 1))
  have hlt : (((7 / 10 : ℝ≥0) : ℝ≥0∞)^2) < 1 := by
    rw [← ENNReal.coe_pow, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
    norm_num
  have hlim : Tendsto (fun n : ℕ => 2 * (((7 / 10 : ℝ≥0) : ℝ≥0∞)^2)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) (by norm_num)
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hle))
    bot_le

private theorem q26 {n : ℕ} (w : q2 n) :
    q23 (q15 n ((q11 n w).val : ℤ)) = (q17 w : ℝ≥0∞)^2 := by
  let k := (q11 n w).val
  let l : ℝ := (k : ℝ) / 4^n
  let r : ℝ := ((k : ℝ) + 1) / 4^n
  have hc : q15 n (k : ℤ) = Icc l r := by simp [q15, l, r]
  rw [← q22]
  apply le_antisymm
  · have heq : q23 (Icc l r) = q23 (Ioo l r) :=
      (measure_congr Ioo_ae_eq_Icc).symm
    rw [hc, heq]
    rw [q23, Measure.map_apply Real.continuous_ofDigits.measurable measurableSet_Ioo]
    apply measure_mono
    intro a ha
    change Real.ofDigits a ∈ Ioo l r at ha
    have hoa := q16 a n
    let j := (q11 n (q13 a n)).val
    change Real.ofDigits a ∈ q15 n (j : ℤ) at hoa
    have hp : (0 : ℝ) < 4^n := by positivity
    have hleft : (k : ℝ) < (j : ℝ) + 1 := by
      apply (div_lt_div_iff_of_pos_right hp).mp
      have hh := ha.1.trans_le hoa.2
      simpa [l] using hh
    have hright : (j : ℝ) < (k : ℝ) + 1 := by
      apply (div_lt_div_iff_of_pos_right hp).mp
      have hh := hoa.1.trans_lt ha.2
      simpa [r] using hh
    have hj : j = k := by
      norm_cast at hleft hright
      omega
    exact (q11 n).injective (Fin.ext hj)
  · rw [hc, q23, Measure.map_apply Real.continuous_ofDigits.measurable measurableSet_Icc]
    apply measure_mono
    intro a ha
    have hw : q13 a n = w := ha
    have hh := q16 a n
    rw [hw, hc] at hh
    exact hh

-- Translate to the whole line and compute the mass of every grid q15.
private abbrev q27 (z : ℤ) : ℝ → ℝ := fun x => (z : ℝ) + x

private noncomputable def q28 : Measure ℝ :=
  Measure.sum (fun z : ℤ => q23.map (q27 z))

private theorem q29 (z : ℤ) : Measurable (q27 z) :=
  measurable_const.add measurable_id

private instance : NullSingletonClass q28 := by
  constructor
  intro x
  rw [q28, Measure.sum_apply _ (measurableSet_singleton x)]
  have hz (z : ℤ) : (q23.map (q27 z)) {x} = 0 := by
    rw [Measure.map_apply (q29 z) (measurableSet_singleton x)]
    have hpre : (q27 z) ⁻¹' {x} = {x - (z : ℝ)} := by
      ext y
      change ((z : ℝ) + y = x) ↔ y = x - (z : ℝ)
      constructor <;> intro h <;> linarith
    rw [hpre, measure_singleton]
  simp [hz]

private theorem q30 : q23 (Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [q23, Measure.map_apply Real.continuous_ofDigits.measurable measurableSet_Icc.compl]
  have hempty : Real.ofDigits (b := 4) ⁻¹' (Icc (0 : ℝ) 1)ᶜ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact ha ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩
  rw [hempty, measure_empty]

private theorem q31 {l r : ℝ} {z : ℤ}
    (hl : (z : ℝ) ≤ l) (hr : r ≤ (z : ℝ) + 1) :
    q28 (Icc l r) = q23 (Icc (l - (z : ℝ)) (r - (z : ℝ))) := by
  have hleft : q28 (Icc l r) = q28 (Ioo l r) :=
    (measure_congr Ioo_ae_eq_Icc).symm
  have hright : q23 (Ioo (l - (z : ℝ)) (r - (z : ℝ))) =
      q23 (Icc (l - (z : ℝ)) (r - (z : ℝ))) := measure_congr Ioo_ae_eq_Icc
  rw [hleft, ← hright, q28, Measure.sum_apply _ measurableSet_Ioo]
  rw [tsum_eq_single z]
  · rw [Measure.map_apply (q29 z) measurableSet_Ioo]
    congr 1
    ext x
    change ((l < (z : ℝ) + x ∧ (z : ℝ) + x < r) ↔
      (l - (z : ℝ) < x ∧ x < r - (z : ℝ)))
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro j hj
    rw [Measure.map_apply (q29 j) measurableSet_Ioo]
    apply measure_mono_null _ q30
    intro x hx hy
    change l < (j : ℝ) + x ∧ (j : ℝ) + x < r at hx
    change 0 ≤ x ∧ x ≤ 1 at hy
    rcases lt_or_gt_of_ne hj with h | h
    · have hjz : ((j : ℝ) + 1) ≤ (z : ℝ) := by exact_mod_cast (show j + 1 ≤ z by omega)
      linarith [hx.1, hy.2]
    · have hjz : ((z : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast (show z + 1 ≤ j by omega)
      linarith [hx.2, hy.1]

private theorem q32 (n : ℕ) (z : ℤ) (w : q2 n) :
    q28 (q15 n (z * 4^n + ((q11 n w).val : ℤ))) =
      (q17 w : ℝ≥0∞)^2 := by
  let k := (q11 n w).val
  let l : ℝ := (z : ℝ) + (k : ℝ) / 4^n
  let r : ℝ := (z : ℝ) + ((k : ℝ) + 1) / 4^n
  have hp : (0 : ℝ) < 4^n := by positivity
  have hcell : q15 n (z * 4^n + (k : ℤ)) = Icc l r := by
    have hl : ((z * 4^n + (k : ℤ) : ℤ) : ℝ) / 4^n = l := by
      push_cast
      dsimp only [l]
      rw [add_div, mul_div_cancel_right₀ _ hp.ne']
    have hr : (((z * 4^n + (k : ℤ) : ℤ) : ℝ) + 1) / 4^n = r := by
      push_cast
      dsimp only [r]
      rw [add_assoc, add_div, mul_div_cancel_right₀ _ hp.ne']
    unfold q15
    rw [hl, hr]
  rw [hcell, q31 (z := z)]
  · have heq : Icc (l - (z : ℝ)) (r - (z : ℝ)) = q15 n (k : ℤ) := by
      simp [l, r, q15]
    rw [heq]
    exact q26 w
  · dsimp only [l]
    exact le_add_of_nonneg_right (by positivity)
  · dsimp only [r]
    have hk : ((k : ℝ) + 1) ≤ (4 : ℝ)^n := by
      exact_mod_cast (show k + 1 ≤ 4^n from (q11 n w).isLt)
    linarith [(div_le_one hp).mpr hk]

private def q33 (k : ℤ) : q1 :=
  ⟨(k % 4).toNat, by omega⟩

private noncomputable def q34 : ℕ → ℤ → ℝ≥0
  | 0, _ => 1
  | n + 1, k => q34 n (k / 4) * q4 (q33 k)

private theorem q35 (n : ℕ) (k q : ℤ) :
    q34 n (k + q * 4^n) = q34 n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    simp only [q34, Int.add_mul_ediv_right _ _ (by decide : (4 : ℤ) ≠ 0),
      q33, Int.add_mul_emod_self_right, ih]

private theorem q36 {n : ℕ} (w : q2 n) :
    q34 n ((q11 n w).val : ℤ) = q17 w := by
  induction n with
  | zero => simp [q34, q17]
  | succ n ih =>
    let p : q2 n := fun i => w i.castSucc
    let d := w (Fin.last n)
    have hstep : ((q11 (n + 1) w).val : ℤ) =
        4 * ((q11 n p).val : ℤ) + (d.val : ℤ) := by
      exact_mod_cast q12 n w
    have hd := d.isLt
    have hdiv : (4 * ((q11 n p).val : ℤ) + (d.val : ℤ)) / 4 =
        ((q11 n p).val : ℤ) := by omega
    have hmod : q33 (4 * ((q11 n p).val : ℤ) + (d.val : ℤ)) = d := by
      apply Fin.ext
      change ((4 * ((q11 n p).val : ℤ) + (d.val : ℤ)) % 4).toNat = d.val
      omega
    rw [hstep, q34, hdiv, hmod, ih]
    unfold q17
    rw [Fin.prod_univ_castSucc]

private theorem q37 (n : ℕ) (k : ℤ) :
    q28 (q15 n k) = (q34 n k : ℝ≥0∞)^2 := by
  let m : ℤ := 4^n
  let j : ℤ := k % m
  let q : ℤ := k / m
  have hm : 0 < m := by positivity
  have hj0 : 0 ≤ j := Int.emod_nonneg _ hm.ne'
  have hj1 : j < m := Int.emod_lt_of_pos _ hm
  let i : Fin (4^n) := ⟨j.toNat, by
    have hj := Int.toNat_of_nonneg hj0
    have hm' : m = ((4^n : ℕ) : ℤ) := by simp [m]
    have hj' : (j.toNat : ℤ) < ((4^n : ℕ) : ℤ) := by rwa [hj, ← hm']
    exact_mod_cast hj' ⟩
  let w := (q11 n).symm i
  have hval : ((q11 n w).val : ℤ) = j := by
    change ((q11 n ((q11 n).symm i)).val : ℤ) = j
    rw [Equiv.apply_symm_apply]
    exact Int.toNat_of_nonneg hj0
  have hk : k = j + q * 4^n := by
    have he := Int.ediv_mul_add_emod k m
    change q * 4^n + j = k at he
    linarith
  calc
    _ = (q17 w : ℝ≥0∞)^2 := by
      simpa only [hval, add_comm (q * 4^n) j, ← hk] using q32 n q w
    _ = _ := by
      rw [← q36, hval, hk, q35]

-- Equal endpoint weights cancel through base-four carries.
private theorem q38 (n : ℕ) (k : ℤ) :
    q34 n (k + 1) ≤ 7 * q34 n k ∧
      q34 n k ≤ 7 * q34 n (k + 1) := by
  induction n generalizing k with
  | zero => norm_num [q34]
  | succ n ih =>
    have hd (a b : q1) : q4 a ≤ 7 * q4 b := by
      calc
        _ ≤ 7 / 10 := (q5 _).2
        _ = 7 * (1 / 10) := by ring
        _ ≤ _ := by gcongr; exact (q5 _).1
    by_cases h : k % 4 = 3
    · have hdiv : (k + 1) / 4 = k / 4 + 1 := by omega
      have hmod : (k + 1) % 4 = 0 := by omega
      have heq : q4 (q33 (k + 1)) = q4 (q33 k) := by
        simp [q4, q33, h, hmod]
      rw [q34, q34, hdiv, heq]
      constructor
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ih (k / 4)).1 bot_le
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ih (k / 4)).2 bot_le
    · have hdiv : (k + 1) / 4 = k / 4 := by omega
      rw [q34, q34, hdiv]
      constructor
      · rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hd _ _) bot_le
      · rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hd _ _) bot_le

private theorem q39 (n : ℕ) (k : ℤ) :
    q28 (q15 n (k + 1)) ≤ 49 * q28 (q15 n k) ∧
      q28 (q15 n k) ≤ 49 * q28 (q15 n (k + 1)) := by
  have conv {x y : ℝ≥0} (h : x ≤ 7 * y) : (x : ℝ≥0∞)^2 ≤ 49 * (y : ℝ≥0∞)^2 := by
    rw [show (49 : ℝ≥0∞) = 7 ^ 2 by norm_num, ← mul_pow]
    gcongr
    exact_mod_cast h
  rw [q37, q37]
  exact ⟨conv (q38 n k).1, conv (q38 n k).2⟩

private theorem q40 (n : ℕ) {k l : ℤ} (N : ℕ) (h : |l - k| ≤ (N : ℤ)) :
    q28 (q15 n l) ≤ 49^N * q28 (q15 n k) := by
  induction N generalizing l with
  | zero =>
    have he : l - k = 0 := by simpa using h
    have : l = k := by omega
    simp [this]
  | succ N ih =>
    rcases lt_trichotomy l k with hl | he | hl
    · have hl' : |(l + 1) - k| ≤ (N : ℤ) := by
        rw [abs_le] at h ⊢
        omega
      calc
        _ ≤ 49 * q28 (q15 n (l + 1)) := (q39 _ _).2
        _ ≤ _ := by
          rw [pow_succ', mul_assoc]
          gcongr
          exact ih hl'
    · rw [he]
      calc
        _ = 1 * q28 (q15 n k) := (one_mul _).symm
        _ ≤ _ := by
          gcongr
          exact one_le_pow₀ (by norm_num)
    · have hl' : |(l - 1) - k| ≤ (N : ℤ) := by
        rw [abs_le] at h ⊢
        omega
      calc
        _ ≤ 49 * q28 (q15 n (l - 1)) := by
          simpa using (q39 n (l - 1)).1
        _ ≤ _ := by
          rw [pow_succ', mul_assoc]
          gcongr
          exact ih hl'

private noncomputable def q41 (n : ℕ) (x : ℝ) : ℤ := ⌊(4 : ℝ)^n * x⌋

private theorem q42 (n : ℕ) (x : ℝ) : x ∈ q15 n (q41 n x) := by
  have hp : (0 : ℝ) < 4^n := by positivity
  constructor
  · apply (div_le_iff₀ hp).mpr
    simpa only [q41, mul_comm x] using Int.floor_le ((4 : ℝ)^n * x)
  · apply (le_div_iff₀ hp).mpr
    simpa only [q41, mul_comm x] using (Int.lt_floor_add_one ((4 : ℝ)^n * x)).le

private theorem q43 {n : ℕ} {a r : ℝ} (hr : 1 / (4 : ℝ)^n ≤ r) :
    q15 n (q41 n a) ⊆ Icc (a - r) (a + r) := by
  intro x hx
  have ha := q42 n a
  have hwidth : (((q41 n a : ℤ) : ℝ) + 1) / 4^n -
      ((q41 n a : ℤ) : ℝ) / 4^n = 1 / 4^n := by ring
  exact ⟨by linarith [ha.2, hx.1], by linarith [ha.1, hx.2]⟩

private theorem q44 {n : ℕ} {a r x : ℝ} (N : ℕ) (hr : r * (4 : ℝ)^n ≤ N)
    (hx : x ∈ Icc (a - r) (a + r)) :
    |q41 n x - q41 n a| ≤ ((N : ℤ) + 1) := by
  have hp : (0 : ℝ) ≤ 4^n := by positivity
  have ha := Int.floor_le ((4 : ℝ)^n * a)
  have ha' := Int.lt_floor_add_one ((4 : ℝ)^n * a)
  have hx₁ := Int.floor_le ((4 : ℝ)^n * x)
  have hx₂ := Int.lt_floor_add_one ((4 : ℝ)^n * x)
  have hlo := mul_le_mul_of_nonneg_left hx.1 hp
  have hhi := mul_le_mul_of_nonneg_left hx.2 hp
  rw [abs_le]
  constructor
  · have hlow : -((N : ℝ) + 1) ≤ (q41 n x : ℝ) - (q41 n a : ℝ) := by
      unfold q41
      nlinarith
    exact_mod_cast hlow
  · have hhigh : (q41 n x : ℝ) - (q41 n a : ℝ) ≤ (N : ℝ) + 1 := by
      unfold q41
      nlinarith
    exact_mod_cast hhigh

private def q45 (a : ℤ) {N : ℕ} (i : Fin (2*N+3)) : ℤ :=
  a - ((N : ℤ) + 1) + (i.val : ℤ)

private theorem q46 {a : ℤ} {N : ℕ} (i : Fin (2*N+3)) :
    |q45 a i - a| ≤ ((N : ℤ) + 1) := by
  rw [abs_le]
  have hi := i.isLt
  unfold q45
  omega

private theorem q47 (n : ℕ) (a r : ℝ) (N : ℕ) (hr : r * (4 : ℝ)^n ≤ N) :
    q28 (Icc (a - r) (a + r)) ≤
      ∑ i : Fin (2*N+3), q28 (q15 n (q45 (q41 n a) i)) := by
  apply (measure_mono ?_).trans (measure_iUnion_fintype_le _ _)
  intro x hx
  have hdist := abs_le.mp (q44 N hr hx)
  let j : ℤ := q41 n x - q41 n a + ((N : ℤ) + 1)
  have hj : 0 ≤ j := by dsimp [j]; omega
  let i : Fin (2*N+3) := ⟨j.toNat, by dsimp [j]; omega⟩
  have hi : q45 (q41 n a) i = q41 n x := by
    have heq : (i.val : ℤ) = j := Int.toNat_of_nonneg hj
    simp only [q45, heq, j]
    omega
  exact Set.mem_iUnion.mpr ⟨i, hi ▸ q42 n x⟩

private theorem q48 (a r : ℝ) :
    q28 (Icc (a - r) (a + r)) < ⊤ := by
  have hr : r * (4 : ℝ)^0 ≤ (⌈r⌉₊ : ℝ) := by simpa using Nat.le_ceil r
  apply (q47 0 a r ⌈r⌉₊ hr).trans_lt
  simp [q37, q34]
  exact ENNReal.mul_lt_top (by norm_num) (ENNReal.natCast_lt_top _)

private instance : IsLocallyFiniteMeasure q28 := by
  constructor
  intro x
  exact ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith),
    q48 x 1⟩

private theorem q49 (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) :
    ∃ n : ℕ, 1 / (4 : ℝ)^n ≤ r ∧ r * (4 : ℝ)^n ≤ 4 := by
  have hs : ∃ n : ℕ, 1 / (4 : ℝ)^n ≤ r := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (4 : ℝ)⁻¹ < 1)
    exact ⟨n, by simpa only [one_div, inv_pow] using hn.le⟩
  refine ⟨Nat.find hs, Nat.find_spec hs, ?_⟩
  cases h : Nat.find hs with
  | zero => norm_num; linarith
  | succ n =>
    have hprev : ¬ 1 / (4 : ℝ)^n ≤ r := Nat.find_min hs (by omega)
    have hn : r * (4 : ℝ)^n < 1 :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 4^n)).mp (lt_of_not_ge hprev)
    rw [pow_succ, ← mul_assoc]
    linarith

private theorem q50 (n : ℕ) (k : ℤ) : 0 < q34 n k := by
  induction n generalizing k with
  | zero => simp [q34]
  | succ n ih =>
    rw [q34]
    exact mul_pos (ih _) (lt_of_lt_of_le (by norm_num) (q5 _).1)

private theorem q51 (a r : ℝ) (hr : 0 < r) :
    0 < q28 (Icc (a - r) (a + r)) := by
  obtain ⟨n, hn, _⟩ := q49 (min r 1) (lt_min hr zero_lt_one) (min_le_right _ _)
  apply lt_of_lt_of_le ?_ (measure_mono (q43 (hn.trans (min_le_left _ _))))
  rw [q37]
  exact ENNReal.pow_pos (by exact_mod_cast q50 n (q41 n a)) _

private noncomputable def q52 : ℝ≥0∞ := 19 * 49^9

set_option maxHeartbeats 800000 in
private theorem q53 (n : ℕ) (a r : ℝ) (hr : 2 * r * (4 : ℝ)^n ≤ 8) :
    q28 (Icc (a - 2*r) (a + 2*r)) ≤
      q52 * q28 (q15 n (q41 n a)) := by
  calc
    _ ≤ ∑ i : Fin 19, q28 (q15 n (q45 (q41 n a) (N := 8) i)) :=
      q47 n a (2*r) 8 (by exact_mod_cast hr)
    _ ≤ ∑ _ : Fin 19, 49^9 * q28 (q15 n (q41 n a)) :=
      Finset.sum_le_sum fun i _ => q40 n 9 (q46 (N := 8) i)
    _ = _ := by simp [q52, nsmul_eq_mul, mul_assoc]

private theorem q54 (k : ℤ) (n : ℕ) :
    q28 (Ico (k : ℝ) ((k : ℝ) + (n : ℝ))) = (n : ℝ≥0∞) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let l : ℝ := (k : ℝ)
    let m : ℝ := l + n
    let r : ℝ := m + 1
    have htarget : (k : ℝ) + ((n+1 : ℕ) : ℝ) = r := by simp [m, r, l, add_assoc]
    have hdisj : Disjoint (Ico l m) (Ico m r) :=
      Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hy.1) hx.2
    have hcell : Icc m r = q15 0 (k + (n : ℤ)) := by simp [q15, l, m, r]
    have hm : q28 (Ico m r) = 1 := by
      rw [measure_congr (μ := q28) Ico_ae_eq_Icc, hcell,
        q37, q34]
      simp
    rw [htarget, ← Set.Ico_union_Ico_eq_Ico (show l ≤ m by dsimp only [m]; linarith [Nat.cast_nonneg (α := ℝ) n])
      (show m ≤ r by dsimp only [r]; linarith), measure_union hdisj measurableSet_Ico, hm]
    change q28 (Ico (k : ℝ) ((k : ℝ) + (n : ℝ))) + 1 = _
    simpa only [Nat.cast_succ] using congrArg (fun x : ℝ≥0∞ => x + 1) ih

private theorem q55 (a r : ℝ) (hr : 0 < r) :
    q28 (Icc (a - 2*r) (a + 2*r)) ≤
      q52 * q28 (Icc (a - r) (a + r)) := by
  by_cases hs : r ≤ 1
  · obtain ⟨n, hn, hn'⟩ := q49 r hr hs
    exact (q53 n a r (by linarith)).trans
      (by gcongr; exact q43 hn)
  · have hr₁ : 1 ≤ r := (lt_of_not_ge hs).le
    let m := ⌊r⌋₊
    let k := ⌊a⌋
    have hm : 1 ≤ m := Nat.le_floor (by exact_mod_cast hr₁)
    have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hbelow : (m : ℝ) ≤ r := Nat.floor_le hr.le
    have habove : r < (m : ℝ) + 1 := Nat.lt_floor_add_one r
    have hμlower : (m : ℝ≥0∞) ≤ q28 (Icc (a - r) (a + r)) := by
      rw [← q54 k m]
      apply measure_mono
      intro x hx
      have hk := Int.floor_le a
      have hk' := Int.lt_floor_add_one a
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hrad : 2 * r * (4 : ℝ)^0 ≤ ((4*m : ℕ) : ℝ) := by
      push_cast
      norm_num
      linarith
    have hcount : (2*(4*m)+3 : ℕ) ≤ 11 * m := by omega
    have hD : (11 : ℝ≥0∞) ≤ q52 := by norm_num [q52]
    calc
      _ ≤ ∑ i : Fin (2*(4*m)+3),
            q28 (q15 0 (q45 (q41 0 a) i)) :=
        q47 0 a (2*r) (4*m) hrad
      _ = ((2*(4*m)+3 : ℕ) : ℝ≥0∞) := by simp [q37, q34]
      _ ≤ 11 * (m : ℝ≥0∞) := by exact_mod_cast hcount
      _ ≤ _ := by gcongr

-- Discard a small open neighborhood of cells of excessive q86.
private noncomputable def q56 {n : ℕ} (w : q2 n) : Set ℝ :=
  if (9 / 20 : ℝ≥0)^n < q17 w then
    Ioo (((q11 n w).val - (1 : ℝ)) / 4^n)
      (((q11 n w).val + (2 : ℝ)) / 4^n)
  else ∅

private noncomputable def q57 (n : ℕ) : Set ℝ :=
  ⋃ w : q2 n, q56 w

private theorem q58 (n : ℕ) : IsOpen (q57 n) := by
  apply isOpen_iUnion
  intro w
  unfold q56
  split
  · exact isOpen_Ioo
  · exact isOpen_empty

private theorem q59 {n : ℕ} (w : q2 n) :
    volume (q56 w) ≤ (((3 * (5 / 9)^n * q17 w : ℝ≥0)) : ℝ≥0∞) := by
  unfold q56
  split
  · rename_i hbad
    rw [Real.volume_Ioo]
    have hlen :
        ((q11 n w).val + (2 : ℝ)) / 4^n -
          ((q11 n w).val - (1 : ℝ)) / 4^n = 3 / 4^n := by ring
    rw [hlen, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    have ha : (9 / 20 : ℝ)^n ≤ (q17 w : ℝ) := by exact_mod_cast hbad.le
    push_cast
    calc
      (3 : ℝ) / 4^n = 3 * (5 / 9)^n * (9 / 20)^n := by
        rw [mul_assoc, ← mul_pow, show (5 / 9 : ℝ) * (9 / 20) = 1 / 4 by norm_num,
          div_pow, one_pow, mul_one_div]
      _ ≤ _ := by gcongr
  · simp

private theorem q60 (n : ℕ) :
    volume (q57 n) ≤ (((3 * (8 / 9)^n : ℝ≥0)) : ℝ≥0∞) := by
  calc
    _ ≤ ∑ w : q2 n, volume (q56 w) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ w : q2 n, ((3 * (5 / 9)^n * q17 w : ℝ≥0) : ℝ≥0∞) :=
      Finset.sum_le_sum fun w _ => q59 w
    _ = _ := by
      rw [← ENNReal.ofNNReal_finsetSum, ← Finset.mul_sum, q18,
        mul_assoc, ← mul_pow]
      congr 3
      norm_num

private noncomputable def q61 (N : ℕ) : Set ℝ :=
  Icc (1 / 4 : ℝ) (3 / 4) \ ⋃ n : ℕ, q57 (n + N)

private theorem q62 (N : ℕ) : IsCompact (q61 N) :=
  isCompact_Icc.diff (isOpen_iUnion fun n => q58 (n + N))

private theorem q63 : ∃ N : ℕ, 0 < volume (q61 N) := by
  let b : ℝ≥0∞ := ((8 / 9 : ℝ≥0) : ℝ≥0∞)
  have hb : b < 1 := by
    change ((8 / 9 : ℝ≥0) : ℝ≥0∞) < 1
    exact_mod_cast (show (8 / 9 : ℝ≥0) < 1 by norm_num)
  have hl : Tendsto (fun n : ℕ => b^n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hb
  have htail : (∑' n : ℕ, b^n) = 9 := by
    rw [ENNReal.tsum_geometric]
    have hsub : (1 - (8 / 9 : ℝ≥0)) = 1 / 9 := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub (by exact_mod_cast (show (8 / 9 : ℝ) ≤ 1 by norm_num))]
      push_cast
      norm_num
    change (1 - ((8 / 9 : ℝ≥0) : ℝ≥0∞))⁻¹ = 9
    rw [← ENNReal.coe_one, ← ENNReal.coe_sub, hsub, ENNReal.coe_div] <;> norm_num
  have hlim : Tendsto (fun n : ℕ => 27 * b^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hl (by norm_num : (0 : ℝ≥0∞) ≠ 0 ∨
      (27 : ℝ≥0∞) ≠ ⊤)
  obtain ⟨N, hN⟩ := (hlim.eventually_lt_const (show (0 : ℝ≥0∞) < 1 / 2 by norm_num)).exists
  have hsmall : volume (⋃ n : ℕ, q57 (n + N)) < (1 / 2 : ℝ≥0∞) := by
    calc
      _ ≤ ∑' n : ℕ, volume (q57 (n + N)) := measure_iUnion_le _
      _ ≤ ∑' n : ℕ, 3 * b^(n + N) := ENNReal.tsum_le_tsum (fun n => by
        exact_mod_cast q60 (n + N))
      _ = 27 * b^N := by
        simp_rw [pow_add, ← mul_assoc]
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, htail]
        norm_num
      _ < _ := hN
  refine ⟨N, ?_⟩
  by_contra! hz
  have hcover : Icc (1 / 4 : ℝ) (3 / 4) ⊆ q61 N ∪ ⋃ n : ℕ, q57 (n + N) := by
    intro x hx
    by_cases h : x ∈ ⋃ n : ℕ, q57 (n + N)
    · exact Or.inr h
    · exact Or.inl ⟨hx, h⟩
  have hvol := (measure_mono (μ := volume) hcover).trans (measure_union_le _ _)
  have ha : volume (Icc (1 / 4 : ℝ) (3 / 4)) = (1 / 2 : ℝ≥0∞) := by
    rw [Real.volume_Icc, show (3 / 4 : ℝ) - 1 / 4 = 2⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [ha, le_antisymm hz bot_le, zero_add] at hvol
  exact (not_lt_of_ge hvol) hsmall

private theorem q64 {N n : ℕ} (hn : N ≤ n) {x : ℝ} (hx : x ∈ q61 N)
    {w : q2 n} (hcell : x ∈ q15 n ((q11 n w).val : ℤ)) :
    q17 w ≤ (9 / 20 : ℝ≥0)^n := by
  by_contra! hbad
  apply hx.2
  apply Set.mem_iUnion.mpr
  refine ⟨n - N, ?_⟩
  rw [Nat.sub_add_cancel hn]
  apply Set.mem_iUnion.mpr
  refine ⟨w, ?_⟩
  rw [q56, if_pos hbad]
  have hp : (0 : ℝ) < 4^n := by positivity
  have hlo := hcell.1
  have hhi := hcell.2
  simp only [Int.cast_natCast] at hlo hhi
  exact ⟨(div_lt_div_iff_of_pos_right hp).mpr (by linarith) |>.trans_le hlo,
    hhi.trans_lt ((div_lt_div_iff_of_pos_right hp).mpr (by linarith))⟩

private theorem q65 {N n : ℕ} {x : ℝ} (hx : x ∈ q61 N) :
    ∃ w : q2 n, ((q11 n w).val : ℤ) = q41 n x := by
  have hx₀ : 0 ≤ x := by linarith [hx.1.1]
  have hx₁ : x < 1 := by linarith [hx.1.2]
  let k : ℤ := q41 n x
  have hk₀ : 0 ≤ k := Int.le_floor.mpr (by simpa using mul_nonneg (by positivity : (0 : ℝ) ≤ 4^n) hx₀)
  have hk₁ : k < (4 : ℤ)^n := Int.floor_lt.mpr (by
    have h := mul_lt_mul_of_pos_left hx₁ (by positivity : (0 : ℝ) < 4^n)
    simpa using h)
  let i : Fin (4^n) := ⟨k.toNat, by
    have hk : (k.toNat : ℤ) < ((4^n : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hk₀]
      simpa using hk₁
    exact_mod_cast hk⟩
  refine ⟨(q11 n).symm i, ?_⟩
  rw [Equiv.apply_symm_apply]
  exact Int.toNat_of_nonneg hk₀

private theorem q66 {n : ℕ} (w : q2 n) :
    q28 (q15 n ((q11 n w).val : ℤ)) =
      (q17 w : ℝ≥0∞)^2 := by
  simpa only [zero_mul, zero_add] using q32 n 0 w

private noncomputable def q67 {n : ℕ} (w : q2 n) : Set ℝ :=
  if q17 w ≤ (9 / 20 : ℝ≥0)^n then q15 n ((q11 n w).val : ℤ) else ∅

private theorem q68 {N n : ℕ} (hn : N ≤ n) :
    q28 (q61 N) ≤ (((81 / 100 : ℝ≥0)^n) : ℝ≥0∞) := by
  have hcover : q61 N ⊆ ⋃ w : q2 n, q67 w := by
    intro x hx
    obtain ⟨w, hw⟩ := q65 (n := n) hx
    have hcell : x ∈ q15 n ((q11 n w).val : ℤ) := hw ▸ q42 n x
    exact Set.mem_iUnion.mpr ⟨w, by simpa only [q67, if_pos (q64 hn hx hcell)] using hcell⟩
  calc
    _ ≤ ∑ w : q2 n, q28 (q67 w) :=
      (measure_mono hcover).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _ : q2 n, (((9 / 20 : ℝ≥0)^n) : ℝ≥0∞)^2 := by
      apply Finset.sum_le_sum
      intro w _
      unfold q67
      split
      · rename_i h
        rw [q66]
        gcongr
        exact_mod_cast h
      · simp
    _ = _ := by
      have hcard : Fintype.card (q2 n) = 4^n := by
        rw [Fintype.card_congr (q11 n), Fintype.card_fin]
      simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, ← pow_mul]
      rw [Nat.mul_comm n 2, pow_mul, ← mul_pow, ← ENNReal.coe_pow]
      congr 1
      have hnum : (4 : ℝ≥0) * (9 / 20)^2 = 81 / 100 := by
        apply NNReal.coe_injective
        push_cast
        norm_num
      rw [← ENNReal.coe_ofNat 4, ← ENNReal.coe_mul, hnum]

private theorem q69 (N : ℕ) : q28 (q61 N) = 0 := by
  have hlim : Tendsto (fun n : ℕ => (((81 / 100 : ℝ≥0)^n) : ℝ≥0∞)) atTop (𝓝 0) := by
    apply ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    exact_mod_cast (show (81 / 100 : ℝ≥0) < 1 by norm_num)
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (eventually_atTop.mpr ⟨N, fun n hn => q68 hn⟩)) bot_le

private theorem q70 : q52 ≠ ⊤ := by
  simp [q52, ENNReal.mul_ne_top]

private theorem q71 (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ q61 N, ∀ r : ℝ, 0 < r → r < δ →
      (q28 (Icc (x - r) (x + r))).toReal ≤ ε * r := by
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one
    (div_pos hε (show 0 < q52.toReal + 1 by positivity))
    (by norm_num : (81 / 100 : ℝ) < 1)
  let L := max M N
  let δ : ℝ := 1 / (4 : ℝ)^L
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by
    dsimp [δ]
    apply (div_le_one (by positivity)).mpr
    exact one_le_pow₀ (by norm_num)
  refine ⟨δ, hδ, ?_⟩
  intro x hx r hr hrδ
  obtain ⟨n, hscale, hscale'⟩ := q49 (r / 2) (by linarith) (by linarith)
  have hLn : L ≤ n := by
    by_contra! h
    have hh : (4 : ℝ)^n ≤ 4^L := pow_le_pow_right₀ (by norm_num) h.le
    have hδ' : δ ≤ 1 / (4 : ℝ)^n := by
      dsimp [δ]
      exact one_div_le_one_div_of_le (by positivity) hh
    linarith
  have hnN : N ≤ n := (le_max_right M N).trans hLn
  have hnM : M ≤ n := (le_max_left M N).trans hLn
  obtain ⟨w, hw⟩ := q65 (n := n) hx
  have hcell : x ∈ q15 n ((q11 n w).val : ℤ) := hw ▸ q42 n x
  have ha := q64 hnN hx hcell
  have hμ : q28 (Icc (x - r) (x + r)) ≤
      q52 * ((q17 w : ℝ≥0∞)^2) := by
    have h := q53 n x (r / 2) (by nlinarith [hscale'])
    rw [← hw, q66] at h
    simpa only [show (2 * (r / 2) : ℝ) = r by ring] using h
  have hmass := ENNReal.toReal_mono
    (ENNReal.mul_ne_top q70 (ENNReal.pow_ne_top ENNReal.coe_ne_top)) hμ
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal] at hmass
  have ha' : (q17 w : ℝ) ≤ (9 / 20 : ℝ)^n := by exact_mod_cast ha
  have hnle : (81 / 100 : ℝ)^n ≤ (81 / 100)^M :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hnM
  have hfactor : (((9 / 20 : ℝ)^n)^2) = (81 / 100 : ℝ)^n / 4^n := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul, ← div_pow]
    norm_num
  calc
    _ ≤ q52.toReal * (q17 w : ℝ)^2 := hmass
    _ ≤ q52.toReal * ((9 / 20 : ℝ)^n)^2 := by gcongr
    _ = (q52.toReal * (81 / 100 : ℝ)^n) * (1 / (4 : ℝ)^n) := by
      rw [hfactor]
      ring
    _ ≤ ε * r := by
      gcongr
      · calc
          _ ≤ (q52.toReal + 1) * (81 / 100 : ℝ)^n := by gcongr; linarith
          _ ≤ (q52.toReal + 1) * (81 / 100 : ℝ)^M := by gcongr
          _ ≤ _ := by
            have hh := (lt_div_iff₀ (show 0 < q52.toReal + 1 by positivity)).mp hM
            nlinarith
      · linarith

end DoublingDigits

namespace DoublingSmoothing

open MeasureTheory Set
open scoped ENNReal NNReal Topology

noncomputable def q72 (s : ℝ → ℝ) (x y : ℝ) : ℝ≥0∞ :=
  if 0 < s x ∧ |x - y| ≤ s x then (ENNReal.ofReal (2 * s x))⁻¹ else 0

lemma q73 {s : ℝ → ℝ} (hs : Continuous s) :
    Measurable (Function.uncurry (q72 s)) := by
  change Measurable (fun xy : ℝ × ℝ ↦
    if 0 < s xy.1 ∧ |xy.1 - xy.2| ≤ s xy.1 then (ENNReal.ofReal (2 * s xy.1))⁻¹ else 0)
  exact Measurable.ite
    ((measurableSet_lt measurable_const (hs.measurable.comp measurable_fst)).inter
      (measurableSet_le (by fun_prop) (hs.measurable.comp measurable_fst)))
    (by fun_prop) measurable_const

lemma q74 {s : ℝ → ℝ} {x : ℝ} (hx : 0 < s x) (μ : Measure ℝ) :
    (∫⁻ y, q72 s x y ∂μ) =
      (ENNReal.ofReal (2 * s x))⁻¹ * μ (Icc (x - s x) (x + s x)) := by
  have heq : q72 s x = (Icc (x - s x) (x + s x)).indicator
      (fun _ ↦ (ENNReal.ofReal (2 * s x))⁻¹) := by
    funext y
    have hh : |x - y| ≤ s x ↔ y ∈ Icc (x - s x) (x + s x) := by
      rw [abs_le, mem_Icc]
      constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
    by_cases hy : y ∈ Icc (x - s x) (x + s x)
    · rw [q72, if_pos ⟨hx, hh.mpr hy⟩, indicator_of_mem hy]
    · rw [q72, if_neg (fun h ↦ hy (hh.mp h.2)), indicator_of_notMem hy]
  rw [heq, lintegral_indicator_const measurableSet_Icc]

lemma q75 {s : ℝ → ℝ} {x : ℝ} (hx : s x ≤ 0) (y : ℝ) : q72 s x y = 0 :=
  if_neg (fun h ↦ (not_lt_of_ge hx) h.1)

noncomputable def q76 (s : ℝ → ℝ) (μ : Measure ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ∫⁻ y, q72 s x y ∂μ)

lemma q77 {s : ℝ → ℝ} (hs : Continuous s) {μ : Measure ℝ} [SFinite μ]
    {I : Set ℝ} (hI : MeasurableSet I) :
    q76 s μ I = ∫⁻ y, ∫⁻ x in I, q72 s x y ∂volume ∂μ := by
  unfold q76
  rw [withDensity_apply _ hI]
  exact lintegral_lintegral_swap (q73 hs).aemeasurable

variable {s : ℝ → ℝ}

lemma q78 (hl : ∀ x y, |s x - s y| ≤ |x - y| / 8) {x y : ℝ}
    (h : |x - y| ≤ s x) : s x / 2 ≤ s y ∧ s y ≤ 2 * s x := by
  have h' := abs_le.mp (hl x y)
  exact ⟨by linarith [h'.2], by linarith [h'.1]⟩

lemma q79 (hl : ∀ x y, |s x - s y| ≤ |x - y| / 8) {x y : ℝ}
    (hy : 0 < s y) (h : |x - y| ≤ s y / 2) :
    0 < s x ∧ |x - y| ≤ s x ∧ s x ≤ 2 * s y := by
  have h' := abs_le.mp (hl x y)
  exact ⟨by linarith [h'.1], by linarith [h'.1], by linarith [h'.2]⟩

lemma q80 (hl : ∀ x y, |s x - s y| ≤ |x - y| / 8) (y : ℝ) :
    (∫⁻ x, q72 s x y ∂volume) ≤ 4 := by
  by_cases hy : 0 < s y
  · let I := Icc (y - 2 * s y) (y + 2 * s y)
    have hpoint : ∀ x, q72 s x y ≤ I.indicator (fun _ ↦ (ENNReal.ofReal (s y))⁻¹) x := by
      intro x
      unfold q72
      split
      · rename_i h
        have hxy := q78 (s := s) hl h.2
        have hxx := abs_le.mp h.2
        have hxI : x ∈ I := ⟨by linarith [hxy.1, hxx.1], by linarith [hxy.1, hxx.2]⟩
        rw [indicator_of_mem hxI]
        exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hxy.2)
      · exact bot_le
    calc
      _ ≤ ∫⁻ x, I.indicator (fun _ ↦ (ENNReal.ofReal (s y))⁻¹) x ∂volume :=
        lintegral_mono hpoint
      _ = 4 := by
        rw [lintegral_indicator_const measurableSet_Icc]
        simp only [Real.volume_Icc]
        rw [show y + 2 * s y - (y - 2 * s y) = 4 * s y by ring,
          ENNReal.ofReal_mul (by norm_num), mul_left_comm,
          ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, mul_one]
        norm_num
  · have heq : ∀ x, q72 s x y = 0 := by
      intro x
      unfold q72
      apply if_neg
      intro h
      have := (q78 (s := s) hl h.2).1
      linarith [h.1, not_lt.mp hy]
    simp only [heq, lintegral_zero]
    exact bot_le

lemma q81 (hl : ∀ x y, |s x - s y| ≤ |x - y| / 8)
    {x y : ℝ} (hy : 0 < s y) (h : |x - y| ≤ s y / 2) :
    (ENNReal.ofReal (4 * s y))⁻¹ ≤ q72 s x y := by
  obtain ⟨hx, hxy, hcomp⟩ := q79 hl hy h
  rw [q72, if_pos ⟨hx, hxy⟩]
  exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (by linarith))

lemma q82 (hl : ∀ x y, |s x - s y| ≤ |x - y| / 8)
    {y : ℝ} (hy : 0 < s y) :
    (1 / 4 : ℝ≥0∞) ≤ ∫⁻ x in Icc (y - s y / 2) (y + s y / 2), q72 s x y ∂volume := by
  let I := Icc (y - s y / 2) (y + s y / 2)
  calc
    (1 / 4 : ℝ≥0∞) = ∫⁻ _ in I, (ENNReal.ofReal (4 * s y))⁻¹ ∂volume := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      simp only [I, Real.volume_Icc]
      rw [show y + s y / 2 - (y - s y / 2) = s y by ring,
        ENNReal.ofReal_mul (by norm_num),
        ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
        mul_assoc, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, mul_one]
      norm_num [div_eq_mul_inv]
    _ ≤ ∫⁻ x in I, q72 s x y ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := y - s y / 2)
        (b := y + s y / 2))] with x hx
      exact q81 hl hy (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)

private abbrev q83 (a r : ℝ) : Set ℝ := Icc (a - r) (a + r)

private theorem q84 {a r x : ℝ} : x ∈ q83 a r ↔ |x - a| ≤ r := by
  rw [Set.mem_Icc, abs_le]
  constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem q85 {x y r R : ℝ} (h : |x - y| + r ≤ R) :
    q83 x r ⊆ q83 y R := by
  intro z hz
  apply q84.mpr
  have htri := abs_sub_le z x y
  linarith [q84.mp hz]

private noncomputable def q86 (s : ℝ → ℝ) (μ : Measure ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, q72 s x y ∂μ

private theorem q87 {s : ℝ → ℝ} {μ : Measure ℝ} (a r : ℝ) :
    q76 s μ (q83 a r) = ∫⁻ x in q83 a r, q86 s μ x ∂volume :=
  withDensity_apply _ measurableSet_Icc

private theorem q88 (a r : ℝ) : volume (q83 a r) = ENNReal.ofReal (2*r) := by
  rw [Real.volume_Icc, show a + r - (a - r) = 2*r by ring]

private theorem q89 {μ : Measure ℝ} {C : ℝ≥0∞}
    (hd : ∀ a r : ℝ, 0 < r → μ (q83 a (2*r)) ≤ C * μ (q83 a r))
    (n : ℕ) (a r : ℝ) (hr : 0 < r) :
    μ (q83 a ((2:ℝ)^n*r)) ≤ C^n * μ (q83 a r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = μ (q83 a (2 * ((2:ℝ)^n*r))) := by rw [pow_succ', mul_assoc]
      _ ≤ C * μ (q83 a ((2:ℝ)^n*r)) := hd _ _ (by positivity)
      _ ≤ _ := by rw [pow_succ', mul_assoc]; gcongr

private theorem q90 {s : ℝ → ℝ} {μ : Measure ℝ} [SFinite μ] (hs : Continuous s)
    (hl : ∀ x y, |s x - s y| ≤ |x - y| / 8) {a r : ℝ} (ha : s a ≤ r / 2) :
    q76 s μ (q83 a (2*r)) ≤ 4 * μ (q83 a (3*r)) := by
  rw [q77 hs (measurableSet_Icc : MeasurableSet (q83 a (2*r)))]
  calc
    _ ≤ ∫⁻ y, (q83 a (3*r)).indicator (fun _ => (4 : ℝ≥0∞)) y ∂μ := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ q83 a (3*r)
      · rw [indicator_of_mem hy]
        exact (setLIntegral_le_lintegral _ _).trans (q80 hl y)
      · rw [indicator_of_notMem hy]
        have hzero : ∫⁻ x in q83 a (2*r), q72 s x y ∂volume = 0 := by
          apply lintegral_eq_zero_of_ae_eq_zero
          filter_upwards [ae_restrict_mem (μ := volume)
            (measurableSet_Icc : MeasurableSet (q83 a (2*r)))] with x hx
          unfold q72
          apply if_neg
          intro hk
          have hx' := q84.mp hx
          have hsx := (abs_le.mp (hl x a)).2
          have hxy : |y - x| ≤ s x := by simpa only [abs_sub_comm y x] using hk.2
          apply hy
          apply q84.mpr
          have htri := abs_sub_le y x a
          linarith
        exact hzero.le
    _ = _ := lintegral_indicator_const measurableSet_Icc 4

private theorem q91 {s : ℝ → ℝ} {μ : Measure ℝ} [SFinite μ] (hs : Continuous s)
    (hl : ∀ x y, |s x - s y| ≤ |x - y| / 8) {E : Set ℝ} (hE : MeasurableSet E)
    (hnull : μ E = 0) (hpos : ∀ y ∉ E, 0 < s y) {a r : ℝ} (ha : s a ≤ r / 2) :
    (1 / 4 : ℝ≥0∞) * μ (q83 a (r / 2)) ≤ q76 s μ (q83 a r) := by
  let J := q83 a (r / 2) \ E
  have hJ : MeasurableSet J := measurableSet_Icc.diff hE
  rw [q77 hs (measurableSet_Icc : MeasurableSet (q83 a r))]
  calc
    _ = ∫⁻ y, J.indicator (fun _ => (1 / 4 : ℝ≥0∞)) y ∂μ := by
      rw [lintegral_indicator_const hJ, show μ J = μ (q83 a (r / 2)) from measure_sdiff_null hnull]
    _ ≤ _ := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ J
      · rw [indicator_of_mem hy]
        have hy' := q84.mp hy.1
        have hsy := (abs_le.mp (hl y a)).2
        have hsub : q83 y (s y / 2) ⊆ q83 a r := q85 (by linarith [abs_nonneg (y - a)])
        exact (q82 hl (hpos y hy.2)).trans (lintegral_mono_set hsub)
      · rw [indicator_of_notMem hy]
        exact bot_le

private theorem q92 {s : ℝ → ℝ} {μ : Measure ℝ} [SFinite μ] (hs : Continuous s)
    (hl : ∀ x y, |s x - s y| ≤ |x - y| / 8)
    {E : Set ℝ} (hE : MeasurableSet E) (hnull : μ E = 0) (hpos : ∀ y ∉ E, 0 < s y)
    {C : ℝ≥0∞} (hd : ∀ a r : ℝ, 0 < r → μ (q83 a (2*r)) ≤ C * μ (q83 a r))
    {a r : ℝ} (hr : 0 < r) (ha : s a ≤ r / 2) :
    q76 s μ (q83 a (2*r)) ≤ (16 * C^3) * q76 s μ (q83 a r) := by
  have hupper := q90 (μ := μ) hs hl ha
  have hlower := q91 hs hl hE hnull hpos ha
  have h3 : μ (q83 a (3*r)) ≤ C^3 * μ (q83 a (r/2)) := by
    apply (measure_mono (q85 (x := a) (y := a) (r := 3*r)
      (R := (2:ℝ)^3*(r/2)) (by norm_num; linarith))).trans
    exact q89 hd 3 a (r/2) (by positivity)
  have hm : μ (q83 a (r/2)) ≤ 4 * q76 s μ (q83 a r) := by
    calc
      _ = 4 * ((1/4 : ℝ≥0∞) * μ (q83 a (r/2))) := by
        rw [← mul_assoc, show (4 : ℝ≥0∞) * (1/4) = 1 by rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)], one_mul]
      _ ≤ _ := by gcongr
  calc
    _ ≤ 4 * μ (q83 a (3*r)) := hupper
    _ ≤ 4 * (C^3 * μ (q83 a (r/2))) := by gcongr
    _ ≤ 4 * (C^3 * (4 * q76 s μ (q83 a r))) := by gcongr
    _ = _ := by ring

private theorem q93 {x y : ℝ} (hxy : y ≤ 2 * x) :
    (ENNReal.ofReal x)⁻¹ ≤ 2 * (ENNReal.ofReal y)⁻¹ := by
  calc
    _ ≤ (ENNReal.ofReal (y / 2))⁻¹ :=
      ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (by linarith))
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
          (Or.inl (by norm_num : ENNReal.ofReal 2 ≠ 0))]
      norm_num [div_eq_mul_inv]

private theorem q94 {s : ℝ → ℝ} {μ : Measure ℝ}
    (hl : ∀ x y, |s x - s y| ≤ |x - y| / 8)
    {C : ℝ≥0∞} (hd : ∀ a r : ℝ, 0 < r → μ (q83 a (2*r)) ≤ C * μ (q83 a r))
    {a r x : ℝ} (hr : 0 < r) (ha : r / 2 < s a) (hx : x ∈ q83 a (2*r)) :
    q86 s μ x ≤ (2 * C^3) * q86 s μ a ∧
      q86 s μ a ≤ (2 * C^4) * q86 s μ x := by
  have hx' := q84.mp hx
  obtain ⟨hl₁, hl₂⟩ := abs_le.mp (hl x a)
  have hsa : 0 < s a := by linarith
  have hsx : 0 < s x := by linarith
  have h₁ : μ (q83 x (s x)) ≤ C^3 * μ (q83 a (s a)) := by
    apply (measure_mono (q85 (x := x) (y := a)
      (r := s x) (R := (2:ℝ)^3*s a) (by norm_num; linarith))).trans
    exact q89 hd 3 a (s a) hsa
  have h₂ : μ (q83 a (s a)) ≤ C^4 * μ (q83 x (s x)) := by
    apply (measure_mono (q85 (x := a) (y := x)
      (r := s a) (R := (2:ℝ)^4*s x) (by rw [abs_sub_comm a x]; norm_num; linarith))).trans
    exact q89 hd 4 x (s x) hsx
  have hinv₁ := q93 (x := 2*s x) (y := 2*s a) (by linarith)
  have hinv₂ := q93 (x := 2*s a) (y := 2*s x) (by linarith)
  unfold q86
  rw [q74 hsx μ, q74 hsa μ]
  constructor
  · calc
      _ ≤ (2 * (ENNReal.ofReal (2*s a))⁻¹) * (C^3 * μ (q83 a (s a))) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ (2 * (ENNReal.ofReal (2*s x))⁻¹) * (C^4 * μ (q83 x (s x))) := by gcongr
      _ = _ := by ring

private theorem q95 {s : ℝ → ℝ} {μ : Measure ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hl : ∀ x y, |s x - s y| ≤ |x - y| / 8)
    (hd : ∀ a r : ℝ, 0 < r → μ (q83 a (2*r)) ≤ C * μ (q83 a r))
    {a r : ℝ} (hr : 0 < r) (ha : r / 2 < s a) :
    q76 s μ (q83 a (2*r)) ≤ (8 * C^7) * q76 s μ (q83 a r) := by
  have hsmall : q86 s μ a * ENNReal.ofReal (2*r) ≤
      (2 * C^4) * q76 s μ (q83 a r) := by
    calc
      _ = ∫⁻ _ in q83 a r, q86 s μ a ∂volume := by
        rw [lintegral_const, Measure.restrict_apply_univ, q88]
      _ ≤ ∫⁻ x in q83 a r, (2*C^4) * q86 s μ x ∂volume := by
        apply setLIntegral_mono' measurableSet_Icc
        intro x hx
        exact (q94 hl hd hr ha
          (q85 (x := a) (y := a) (r := r) (R := 2*r)
            (by simp; linarith) hx)).2
      _ = _ := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hC)),
          q87]
  calc
    _ = ∫⁻ x in q83 a (2*r), q86 s μ x ∂volume := q87 a (2*r)
    _ ≤ ∫⁻ _ in q83 a (2*r), (2*C^3) * q86 s μ a ∂volume := by
      apply setLIntegral_mono' measurableSet_Icc
      intro x hx
      exact (q94 hl hd hr ha hx).1
    _ = (4*C^3) * (q86 s μ a * ENNReal.ofReal (2*r)) := by
      rw [lintegral_const, Measure.restrict_apply_univ, q88, ← mul_assoc (2:ℝ) 2 r,
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
      ring
    _ ≤ (4*C^3) * ((2*C^4) * q76 s μ (q83 a r)) := by gcongr
    _ = _ := by ring

private theorem q96 {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    [NullSingletonClass μ] {s : ℝ → ℝ} (hs : Continuous s) (hs₀ : ∀ x, 0 ≤ s x) :
    Continuous (fun x => (μ (q83 x (s x))).toReal) := by
  let F : ℝ → ℝ := fun t => ∫ _ in 0..t, (1 : ℝ) ∂μ
  have hint (a b : ℝ) : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) μ a b :=
    intervalIntegrable_const
  have hF : Continuous F := intervalIntegral.continuous_primitive hint 0
  have hmass (a b : ℝ) (hab : a ≤ b) : (μ (Icc a b)).toReal = F b - F a := by
    change (μ (Icc a b)).toReal = (∫ _ in 0..b, (1 : ℝ) ∂μ) - ∫ _ in 0..a, (1 : ℝ) ∂μ
    rw [intervalIntegral.integral_interval_sub_left (hint 0 b) (hint 0 a),
      intervalIntegral.integral_const']
    have hI : Ioc b a = ∅ := Set.Ioc_eq_empty_of_le hab
    simp only [hI, measureReal_empty, sub_zero, smul_eq_mul, mul_one]
    rw [measureReal_def, measure_congr (μ := μ) Ioc_ae_eq_Icc]
  convert (hF.comp (continuous_id.add hs)).sub (hF.comp (continuous_id.sub hs)) using 1
  funext x
  exact hmass _ _ (by linarith [hs₀ x])

private theorem q97 {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (s : ℝ → ℝ) (x : ℝ) : q86 s μ x ≠ ⊤ := by
  by_cases hx : 0 < s x
  · unfold q86
    rw [q74 hx]
    apply ENNReal.mul_ne_top
    · exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
    · exact (isCompact_Icc.measure_lt_top (μ := μ)).ne
  · simp [q86, q75 (le_of_not_gt hx)]

private theorem q98 {μ : Measure ℝ} {s : ℝ → ℝ}
    {x : ℝ} (hx : 0 < s x) :
    (q86 s μ x).toReal = (μ (q83 x (s x))).toReal / (2*s x) := by
  unfold q86
  rw [q74 hx, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * s x), div_eq_inv_mul]

private theorem q99 {μ : Measure ℝ} {s : ℝ → ℝ} {x : ℝ} (hx : s x = 0) :
    q86 s μ x = 0 := by
  simp [q86, q75 hx.le]

private theorem q100 {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    [NullSingletonClass μ] {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hd : ∀ a r : ℝ, 0 < r → μ (q83 a (2*r)) ≤ C * μ (q83 a r))
    (hfull : ∀ a r : ℝ, 0 < r → 0 < μ (q83 a r))
    {E : Set ℝ} (hEc : IsCompact E) (hEv : 0 < volume E) (hEμ : μ E = 0)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ E, ∀ r : ℝ, 0 < r → r < δ →
      (μ (q83 x r)).toReal ≤ ε*r) :
    ∃ (w : ℝ → ℝ≥0) (K : ℝ≥0), Continuous w ∧
      (volume.withDensity (fun x => (w x : ℝ≥0∞))) ≠ 0 ∧
      (∀ a r : ℝ, 0 < r →
        (volume.withDensity (fun x => (w x : ℝ≥0∞))) (q83 a (2*r)) ≤
          (K : ℝ≥0∞) * (volume.withDensity (fun x => (w x : ℝ≥0∞))) (q83 a r)) ∧
      0 < volume {x : ℝ | w x = 0} := by
  let s : ℝ → ℝ := fun x => Metric.infDist x E / 8
  let ρ : ℝ → ℝ≥0∞ := q86 s μ
  let w : ℝ → ℝ≥0 := fun x => (ρ x).toNNReal
  let K : ℝ≥0 := (16 * C^3 + 8 * C^7).toNNReal
  have hK : (K : ℝ≥0∞) = 16 * C^3 + 8 * C^7 := by
    apply ENNReal.coe_toNNReal
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hC),
        ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hC)⟩
  have hne : E.Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro h
    simp [h] at hEv
  have hslip := Metric.lipschitz_infDist_pt E
  have hs : Continuous s := hslip.continuous.div_const 8
  have hs₀ (x : ℝ) : 0 ≤ s x := by
    dsimp [s]
    exact div_nonneg Metric.infDist_nonneg (by norm_num)
  have hl (x y : ℝ) : |s x - s y| ≤ |x - y| / 8 := by
    have h := hslip.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h
    dsimp only [s]
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    gcongr
  have hszero {x : ℝ} (hx : x ∈ E) : s x = 0 := by
    simp [s, Metric.infDist_zero_of_mem hx]
  have hspos (x : ℝ) (hx : x ∉ E) : 0 < s x :=
    div_pos ((hEc.isClosed.notMem_iff_infDist_pos hne).mp hx) (by norm_num)
  have hρzero {x : ℝ} (hx : x ∈ E) : ρ x = 0 := q99 (hszero hx)
  have hρfinite (x : ℝ) : ρ x ≠ ⊤ := q97 s x
  have hcast (x : ℝ) : ((w x : ℝ≥0) : ℝ≥0∞) = ρ x := ENNReal.coe_toNNReal (hρfinite x)
  have hν : (volume.withDensity (fun x => (w x : ℝ≥0∞))) = q76 s μ := by
    change volume.withDensity (fun x => ((w x : ℝ≥0) : ℝ≥0∞)) = volume.withDensity ρ
    exact congrArg (fun f => volume.withDensity f) (funext hcast)
  have hcont : Continuous (fun x => (ρ x).toReal) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ E
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hbound⟩ := hu (ε / 9) (by positivity)
      refine ⟨δ / 2, by positivity, ?_⟩
      intro y hy
      rw [hρzero hx, ENNReal.toReal_zero, Real.dist_eq, sub_zero,
        abs_of_nonneg ENNReal.toReal_nonneg]
      by_cases hyE : y ∈ E
      · simpa only [hρzero hyE, ENNReal.toReal_zero] using hε
      · have hsy := hspos y hyE
        have hsy_upper : s y ≤ |y - x| / 8 := by
          dsimp only [s]
          gcongr
          simpa only [Real.dist_eq] using Metric.infDist_le_dist_of_mem (x := y) hx
        have hyr : 9 * s y < δ := by
          rw [Real.dist_eq] at hy
          linarith
        obtain ⟨e, heE, he⟩ := hEc.exists_infDist_eq_dist hne y
        have hdye : |y - e| = 8 * s y := by
          dsimp only [s]
          rw [he, Real.dist_eq]
          ring
        have hincl : q83 y (s y) ⊆ q83 e (9*s y) :=
          q85 (by rw [hdye]; linarith)
        have hm := ENNReal.toReal_mono (isCompact_Icc.measure_lt_top (μ := μ)).ne
          (measure_mono (μ := μ) hincl)
        have he' := hbound e heE (9*s y) (by positivity) hyr
        rw [q98 hsy]
        apply (div_lt_iff₀ (by positivity : 0 < 2*s y)).mpr
        nlinarith
    · have hsx := hspos x hx
      have h₁ := q96 (μ := μ) hs hs₀
      have h₂ : ContinuousAt (fun y => (μ (q83 y (s y))).toReal / (2*s y)) x :=
        h₁.continuousAt.div (continuous_const.mul hs).continuousAt (by positivity : 2*s x ≠ 0)
      apply h₂.congr
      have hnear : ∀ᶠ y in 𝓝 x, s y ∈ Ioi 0 :=
        (hs.continuousAt : ContinuousAt s x) (Ioi_mem_nhds hsx)
      filter_upwards [hnear] with y hy
      exact (q98 hy).symm
  have hw : Continuous w := continuous_induced_rng.mpr hcont
  refine ⟨w, K, hw, ?_, ?_, ?_⟩
  · rw [hν]
    intro hz
    obtain ⟨a, ha⟩ := hne
    have h := q91 hs hl hEc.measurableSet hEμ hspos
      (a := a) (r := 1) (by rw [hszero ha]; norm_num)
    rw [hz] at h
    simp only [Measure.coe_zero, Pi.zero_apply] at h
    have hp : 0 < (1/4 : ℝ≥0∞) * μ (q83 a (1/2)) :=
      ENNReal.mul_pos (by norm_num) (hfull a (1/2) (by norm_num)).ne'
    exact (not_le_of_gt hp) h
  · intro a r hr
    rw [hν, hK]
    by_cases ha : s a ≤ r/2
    · exact (q92 hs hl hEc.measurableSet hEμ hspos hd hr ha).trans
        (by gcongr; exact le_add_right le_rfl)
    · exact (q95 hC hl hd hr (lt_of_not_ge ha)).trans
        (by gcongr; exact le_add_left le_rfl)
  · apply hEv.trans_le
    apply measure_mono
    intro x hx
    change (ρ x).toNNReal = 0
    rw [hρzero hx, ENNReal.toNNReal_zero]

end DoublingSmoothing

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_252839.main := by
  obtain ⟨N, hN⟩ := DoublingDigits.q63
  obtain ⟨w, K, hw, hnonzero, hdoubling, hzero⟩ :=
    DoublingSmoothing.q100 (μ := DoublingDigits.q28)
      DoublingDigits.q70 DoublingDigits.q55
      DoublingDigits.q51 (DoublingDigits.q62 N) hN
      (DoublingDigits.q69 N) (DoublingDigits.q71 N)
  refine ⟨w, hw, ⟨hnonzero, ?_, K, hdoubling⟩, hzero⟩
  exact IsLocallyFiniteMeasure.withDensity_coe (μ := volume) hw
