import OMAStatements.S_arxiv_2601_17541

-- Crux: for every type Ω with a measurable space, every probability measure μ
-- on Ω, every rate λ : NNReal, every N : ℝ → Ω → ℕ and initial : Ω → Bool,
-- if PoissonSwitches μ λ N initial, then for all s, r : ℝ with 0 ≤ s and
-- 0 ≤ r, the μ-integral of direction N initial s ω * direction N initial r ω
-- over ω equals Real.exp (-2 * (λ : ℝ) * |r - s|).

open Filter MeasureTheory ProbabilityTheory Set OMA.S_arxiv_2601_17541
open scoped Topology ENNReal NNReal

private theorem signPow_norm (n : ℕ) : ‖(-1 : ℝ) ^ n‖ = 1 := by
  simp [Real.norm_eq_abs, abs_pow]

private theorem poissonSign (rate : NNReal) :
    (∫ n, (-1 : ℝ) ^ n ∂poissonMeasure rate) = Real.exp (-2 * (rate : ℝ)) := by
  have hm : Measurable (fun n : ℕ ↦ (-1 : ℝ) ^ n) := Measurable.of_discrete
  have hi := Integrable.of_bound (μ := poissonMeasure rate) hm.aestronglyMeasurable 1
    (Eventually.of_forall fun n ↦ (signPow_norm n).le)
  rw [integral_countable hi]
  have hs : (∑' n : ℕ, (-(rate : ℝ)) ^ n / (n.factorial : ℝ)) =
      Real.exp (-(rate : ℝ)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  calc
    (∑' n : ℕ, (poissonMeasure rate).real {n} • (-1 : ℝ) ^ n) =
        ∑' n : ℕ, Real.exp (-(rate : ℝ)) *
          ((-(rate : ℝ)) ^ n / (n.factorial : ℝ)) := by
      congr 1
      funext n
      rw [Measure.real, poissonMeasure_singleton, ENNReal.toReal_ofReal]
      · rw [smul_eq_mul, ← neg_one_mul (rate : ℝ), mul_pow]
        ring
      · positivity
    _ = _ := by
      rw [tsum_mul_left, hs, ← Real.exp_add]
      congr 1
      ring

private theorem direction_norm {Ω : Type} (N : ℝ → Ω → ℕ)
    (initial : Ω → Bool) (s : ℝ) (ω : Ω) :
    ‖direction N initial s ω‖ = 1 := by
  simp only [direction, norm_mul, signPow_norm, mul_one]
  cases initial ω <;> norm_num

private theorem directionCorrOrdered {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {rate : NNReal} {N : ℝ → Ω → ℕ} {initial : Ω → Bool}
    (h : PoissonSwitches μ rate N initial) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) :
    (∫ ω, direction N initial s ω * direction N initial r ω ∂μ) =
      Real.exp (-2 * (rate : ℝ) * (r - s)) := by
  have hN (u : ℝ) : Measurable (N u) :=
    h.joint.comp (measurable_const.prodMk measurable_id)
  have hinc : Measurable (fun ω ↦ N r ω - N s ω) := (hN r).sub (hN s)
  have hp : Measurable (fun n : ℕ ↦ (-1 : ℝ) ^ n) := Measurable.of_discrete
  calc
    (∫ ω, direction N initial s ω * direction N initial r ω ∂μ) =
        ∫ ω, (-1 : ℝ) ^ (N r ω - N s ω) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      have hn := h.monotone ω hsr
      have he : ((-1 : ℝ) ^ N s ω) * (-1 : ℝ) ^ (N r ω - N s ω) =
          (-1 : ℝ) ^ N r ω := by
        rw [← pow_add, Nat.add_sub_of_le hn]
      have hsq : direction N initial s ω ^ 2 = 1 := by
        have ha : |direction N initial s ω| = 1 := direction_norm N initial s ω
        rw [← sq_abs, ha, one_pow]
      calc
        direction N initial s ω * direction N initial r ω =
            direction N initial s ω ^ 2 * (-1 : ℝ) ^ (N r ω - N s ω) := by
          rw [direction, direction, ← he]
          ring
        _ = _ := by rw [hsq, one_mul]
    _ = ∫ n, (-1 : ℝ) ^ n ∂poissonMeasure (rate * Real.toNNReal (r - s)) := by
      rw [← h.poisson s r hs hsr, integral_map hinc.aemeasurable hp.aestronglyMeasurable]
    _ = _ := by
      rw [poissonSign, NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.mpr hsr)]
      ring_nf

private theorem directionCorr {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {rate : NNReal} {N : ℝ → Ω → ℕ} {initial : Ω → Bool}
    (h : PoissonSwitches μ rate N initial) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    (∫ ω, direction N initial s ω * direction N initial r ω ∂μ) =
      Real.exp (-2 * (rate : ℝ) * |r - s|) := by
  rcases le_total s r with hsr | hrs
  · rw [abs_of_nonneg (sub_nonneg.mpr hsr)]
    exact directionCorrOrdered h hs hsr
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hrs)]
    simp_rw [mul_comm (direction N initial s _) (direction N initial r _)]
    exact directionCorrOrdered h hr hrs

private theorem integral_expSlope (m d a b : ℝ) (hab : a ≤ b) :
    (∫ x in Ioc a b, m * Real.exp (m * (x - d))) =
      Real.exp (m * (b - d)) - Real.exp (m * (a - d)) := by
  rw [← intervalIntegral.integral_of_le hab]
  have hcont : Continuous (fun x : ℝ ↦ m * Real.exp (m * (x - d))) := by fun_prop
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ Real.exp (m * (x - d))) (fun x _ ↦ ?_)
    (hcont.intervalIntegrable a b)
  simpa [mul_comm] using (((hasDerivAt_id x).sub_const d).const_mul m).exp

private noncomputable def weight (c t s : ℝ) : ℝ :=
  c * Real.exp (-c * (t - s))

private theorem weightContinuous (c t : ℝ) : Continuous (weight c t) := by
  unfold weight
  fun_prop

private theorem weight_nonneg {c : ℝ} (hc : 0 ≤ c) (t s : ℝ) : 0 ≤ weight c t s :=
  mul_nonneg hc (Real.exp_pos _).le

private theorem weight_le {c t s : ℝ} (hc : 0 ≤ c) (hs : s ≤ t) :
    weight c t s ≤ c := by
  unfold weight
  exact mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sub_nonneg.mpr hs)))

private theorem weight_integral_le (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in Ioc 0 t, weight c t s) ≤ 1 := by
  simp only [weight, show ∀ s : ℝ, -c * (t - s) = c * (s - t) by intro s; ring]
  rw [integral_expSlope c t 0 t ht, sub_self, mul_zero, Real.exp_zero]
  exact sub_le_self _ (Real.exp_pos _).le

private theorem expDistance_integral_le {q s t : ℝ} (hq : 0 < q)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ r in Ioc 0 t, Real.exp (-q * |r - s|)) ≤ 2 / q := by
  let f (r : ℝ) := q * Real.exp (-q * |r - s|)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hsplit : (∫ r in Ioc 0 t, f r) =
      (∫ r in Ioc 0 s, f r) + ∫ r in Ioc s t, f r := by
    rw [← intervalIntegral.integral_of_le (hs.trans hst),
      ← intervalIntegral.integral_of_le hs, ← intervalIntegral.integral_of_le hst]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 s) (hf.intervalIntegrable s t)).symm
  have hleft : (∫ r in Ioc 0 s, f r) ≤ 1 := by
    calc
      _ = ∫ r in Ioc 0 s, q * Real.exp (q * (r - s)) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro r hr
        dsimp [f]
        rw [abs_of_nonpos (sub_nonpos.mpr hr.2), neg_mul_neg]
      _ = _ := integral_expSlope q s 0 s hs
      _ ≤ 1 := by
        rw [sub_self, mul_zero, Real.exp_zero]
        exact sub_le_self _ (Real.exp_pos _).le
  have hright : (∫ r in Ioc s t, f r) ≤ 1 := by
    calc
      _ = ∫ r in Ioc s t, -((-q) * Real.exp (-q * (r - s))) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro r hr
        dsimp [f]
        rw [abs_of_nonneg (sub_nonneg.mpr hr.1.le)]
        ring
      _ = _ := by rw [integral_neg, integral_expSlope (-q) s s t hst]
      _ ≤ 1 := by
        rw [sub_self, mul_zero, Real.exp_zero, neg_sub]
        exact sub_le_self _ (Real.exp_pos _).le
  apply (le_div_iff₀ hq).mpr
  rw [mul_comm, ← integral_const_mul]
  change (∫ r in Ioc 0 t, f r) ≤ 2
  rw [hsplit]
  linarith

private theorem weight_expDistance_le {c q s t : ℝ} (hc : 0 ≤ c) (hq : 0 < q)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ r in Ioc 0 t, weight c t r * Real.exp (-q * |r - s|)) ≤ c * (2 / q) := by
  have hf : Continuous (fun r ↦ weight c t r * Real.exp (-q * |r - s|)) :=
    (weightContinuous c t).mul (by fun_prop)
  have hg : Continuous (fun r ↦ c * Real.exp (-q * |r - s|)) := by fun_prop
  calc
    _ ≤ ∫ r in Ioc 0 t, c * Real.exp (-q * |r - s|) := by
      apply integral_mono_ae (hf.intervalIntegrable 0 t).1 (hg.intervalIntegrable 0 t).1
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))]
        with r hr
      exact mul_le_mul_of_nonneg_right (weight_le hc hr.2) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (expDistance_integral_le hq hs hst) hc

private noncomputable def response {Ω : Type} (c : ℝ) (N : ℝ → Ω → ℕ)
    (initial : Ω → Bool) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ s in Ioc 0 t, weight c t s * direction N initial s ω

private theorem response_secondMoment {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {rate : NNReal} {N : ℝ → Ω → ℕ} {initial : Ω → Bool}
    (h : PoissonSwitches μ rate N initial) {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hrate : 0 < (rate : ℝ)) :
    Integrable (fun ω ↦ response c N initial t ω ^ 2) μ ∧
      (∫ ω, response c N initial t ω ^ 2 ∂μ) ≤ c / (rate : ℝ) := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 t)
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let F (s : ℝ) (ω : Ω) := weight c t s * direction N initial s ω
  let H (p : ℝ × ℝ) (ω : Ω) := F p.1 ω * F p.2 ω
  have hD : Measurable (Function.uncurry (direction N initial)) := by
    have hsign : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else -1) :=
      Measurable.of_discrete
    have hp : Measurable (fun n : ℕ ↦ (-1 : ℝ) ^ n) := Measurable.of_discrete
    exact (hsign.comp (h.initialMeasurable.comp measurable_snd)).mul (hp.comp h.joint)
  have hF : Measurable (Function.uncurry F) :=
    ((weightContinuous c t).measurable.comp measurable_fst).mul hD
  have hH : Measurable (Function.uncurry H) :=
    (hF.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hF.comp (measurable_fst.snd.prodMk measurable_snd))
  have hsupp : ∀ᵐ p ∂((ν.prod ν).prod μ), p.1 ∈ Ioc 0 t ×ˢ Ioc 0 t := by
    have heq : (ν.prod ν).prod μ = ((volume.prod volume).prod μ).restrict
        ((Ioc 0 t ×ˢ Ioc 0 t) ×ˢ univ) := by
      calc
        _ = ((volume.prod volume).restrict (Ioc 0 t ×ˢ Ioc 0 t)).prod
            (μ.restrict univ) := by rw [Measure.restrict_univ, ← Measure.prod_restrict]
        _ = _ := Measure.prod_restrict _ _
    rw [heq]
    filter_upwards [ae_restrict_mem
      ((measurableSet_Ioc.prod measurableSet_Ioc).prod MeasurableSet.univ)] with p hp
    exact hp.1
  have hFbound {s : ℝ} (hs : s ≤ t) (ω : Ω) : ‖F s ω‖ ≤ c := by
    change |weight c t s * direction N initial s ω| ≤ c
    have hd : |direction N initial s ω| = 1 := direction_norm N initial s ω
    rw [abs_mul, hd, mul_one, abs_of_nonneg (weight_nonneg hc.le t s)]
    exact weight_le hc.le hs
  have hHint : Integrable (Function.uncurry H) ((ν.prod ν).prod μ) := by
    refine Integrable.of_bound hH.aestronglyMeasurable (c * c) ?_
    filter_upwards [hsupp] with p hp
    change ‖F p.1.1 p.2 * F p.1.2 p.2‖ ≤ c * c
    rw [norm_mul]
    exact mul_le_mul (hFbound hp.1.2 p.2) (hFbound hp.2.2 p.2) (norm_nonneg _) hc.le
  have hpoint (ω : Ω) : (∫ p, H p ω ∂ν.prod ν) = response c N initial t ω ^ 2 := by
    rw [pow_two]
    exact integral_prod_mul (fun s ↦ F s ω) (fun r ↦ F r ω)
  refine ⟨?_, ?_⟩
  · have hi : Integrable (fun ω ↦ ∫ p, H p ω ∂ν.prod ν) μ := hHint.integral_prod_right
    simpa only [hpoint] using hi
  let q : ℝ := 2 * (rate : ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hmean : Integrable (fun p ↦ ∫ ω, H p ω ∂μ) (ν.prod ν) := hHint.integral_prod_left
  have hinner {s : ℝ} (hs : s ∈ Ioc 0 t) :
      (∫ r, ∫ ω, H (s, r) ω ∂μ ∂ν) ≤ weight c t s * (c * (2 / q)) := by
    calc
      _ = ∫ r in Ioc 0 t, weight c t s * (weight c t r * Real.exp (-q * |r - s|)) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro r hr
        calc
          _ = ∫ ω, (weight c t s * weight c t r) *
                  (direction N initial s ω * direction N initial r ω) ∂μ := by
            apply integral_congr_ae
            filter_upwards [] with ω
            dsimp [H, F]
            ring
          _ = _ := by
            rw [integral_const_mul, directionCorr h hs.1.le hr.1.le]
            simp only [q, neg_mul, mul_assoc]
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (weight_expDistance_le hc.le hq hs.1.le hs.2)
          (weight_nonneg hc.le t s)
  calc
    (∫ ω, response c N initial t ω ^ 2 ∂μ) = ∫ ω, ∫ p, H p ω ∂ν.prod ν ∂μ := by
      simp only [hpoint]
    _ = ∫ p, ∫ ω, H p ω ∂μ ∂ν.prod ν := (integral_integral_swap hHint).symm
    _ = ∫ s, ∫ r, ∫ ω, H (s, r) ω ∂μ ∂ν ∂ν := integral_prod _ hmean
    _ ≤ (∫ s, weight c t s ∂ν) * (c * (2 / q)) := by
      rw [← integral_mul_const]
      have hw : Continuous (fun s ↦ weight c t s * (c * (2 / q))) :=
        (weightContinuous c t).mul continuous_const
      apply integral_mono_ae hmean.integral_prod_left (hw.intervalIntegrable 0 t).1
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))]
        with s hs using hinner hs
    _ ≤ 1 * (c * (2 / q)) :=
      mul_le_mul_of_nonneg_right (weight_integral_le c ht) (by positivity)
    _ = c / (rate : ℝ) := by
      dsimp [q]
      field_simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_17541.main := by
  intro Ω _ μ _ x₀ _ c rate N initial h hc _ hbounded t ht
  obtain ⟨bound, hbound⟩ := hbounded
  have hcpos (k : ℕ) : 0 < c k := (h k).1
  have hratepos (k : ℕ) : 0 < (rate k : ℝ) := NNReal.coe_pos.mpr (h k).2.1
  let Y (k : ℕ) := response (c k) (N k) (initial k) t
  have hY (k : ℕ) := response_secondMoment (h k).2.2 (hcpos k) ht.le (hratepos k)
  have hscale : Tendsto (fun k ↦ bound / c k) atTop (𝓝 0) := by
    simpa [Function.comp_def, div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp hc).const_mul bound
  have hrat : ∀ᶠ k in atTop, c k / (rate k : ℝ) ≤ bound / c k := by
    filter_upwards [hbound] with k hk
    apply (le_div_iff₀ (hcpos k)).mpr
    calc
      c k / (rate k : ℝ) * c k = c k ^ 2 / (rate k : ℝ) := by
        simp only [div_eq_mul_inv]
        ring
      _ ≤ bound := hk
  let d (k : ℕ) := (x₀ - 1 / 2) * Real.exp (-c k * t)
  have hd : Tendsto d atTop (𝓝 0) := by
    have hexp := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (hc.atTop_mul_const ht))
    simpa [d, Function.comp_def, neg_mul] using hexp.const_mul (x₀ - 1 / 2)
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hdsmall : ∀ᶠ k in atTop, ‖d k‖ < ε / 2 :=
    hd.norm.eventually_lt_const (by simpa using (show 0 < ε / 2 by positivity))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
    (by simpa using hscale.div_const (ε ^ 2))
  filter_upwards [hdsmall, hrat] with k hk hkr
  have hsub : {ω | ε ≤ ‖position (c k) x₀ (N k) (initial k) t ω - 1 / 2‖} ⊆
      {ω | ε ^ 2 ≤ Y k ω ^ 2} := by
    intro ω hω
    change ε ≤ ‖position (c k) x₀ (N k) (initial k) t ω - 1 / 2‖ at hω
    have he : position (c k) x₀ (N k) (initial k) t ω - 1 / 2 =
        d k + Y k ω / 2 := by
      unfold position d Y response weight
      ring
    rw [he] at hω
    have htri := norm_add_le (d k) (Y k ω / 2)
    rw [norm_div, Real.norm_eq_abs (Y k ω), Real.norm_eq_abs (2 : ℝ),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
    have hle : ε ≤ |Y k ω| := by linarith
    change ε ^ 2 ≤ Y k ω ^ 2
    rw [← sq_abs (Y k ω)]
    gcongr
  calc
    _ ≤ μ.real {ω | ε ^ 2 ≤ Y k ω ^ 2} := measureReal_mono hsub
    _ ≤ (bound / c k) / ε ^ 2 := by
      apply (le_div_iff₀ (by positivity : 0 < ε ^ 2)).mpr
      rw [mul_comm]
      exact (mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun ω ↦ sq_nonneg (Y k ω)) (hY k).1 (ε ^ 2)).trans
          ((hY k).2.trans hkr)
