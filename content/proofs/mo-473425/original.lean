import OMAStatements.S_mo_473425

-- Problem: Looking for a counterexample: Conditioning increases regularity?
-- Upstream: formal-conjectures statements/mo-473425.lean:0 (declaration OMA.S_mo_473425.main)
-- Credit: @marcusbuffett

/-!
The construction: `p x y z ∝ 1[x ∈ [0,1]] · 1[z ∈ [0,1]] · β(y) · z / √((y - 1/2)² + z²)`,
with `β` a smooth bump supported in `(0,1)` and equal to `1` near `1/2`.
For fixed `z > 0` the conditional density in `y` is smooth with compact support, so it is
differentiable with Lipschitz derivative. Integrating over `z ∈ [0,1]` gives
`β(y) · (√((y - 1/2)² + 1) - |y - 1/2|)`, which is Lipschitz with a cusp at `y = 1/2`.
-/

open MeasureTheory

namespace OMA.M473425

open OMA.S_mo_473425 Set

noncomputable section

/-- A smooth bump on `ℝ`, equal to `1` near `1/2` and supported in `(0, 1)`. -/
def bump : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The kernel `z / √(t² + z²)`. -/
def ψ (t z : ℝ) : ℝ := z / Real.sqrt (t ^ 2 + z ^ 2)

/-- The mixture of the kernels over `z ∈ [0,1]`: it has a cusp at `0`. -/
def g (t : ℝ) : ℝ := Real.sqrt (t ^ 2 + 1) - |t|

abbrev I01 : Set ℝ := Icc 0 1

/-- The unnormalized density. -/
def q (x y z : ℝ) : ℝ := I01.indicator 1 x * I01.indicator 1 z * (bump y * ψ (y - 1 / 2) z)

def qj (w : ℝ × ℝ × ℝ) : ℝ := q w.1 w.2.1 w.2.2

def K : ℝ := ∫ w, qj w

def p (x y z : ℝ) : ℝ := q x y z / K

lemma ind_nonneg (x : ℝ) : 0 ≤ I01.indicator (1 : ℝ → ℝ) x := by
  unfold Set.indicator; split_ifs <;> simp

lemma ind_le_one (x : ℝ) : I01.indicator (1 : ℝ → ℝ) x ≤ 1 := by
  unfold Set.indicator; split_ifs <;> simp

lemma ψ_nonneg {t z : ℝ} (hz : 0 ≤ z) : 0 ≤ ψ t z := div_nonneg hz (Real.sqrt_nonneg _)

lemma ψ_le_one {t z : ℝ} (hz : 0 ≤ z) : ψ t z ≤ 1 := by
  unfold ψ
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (t ^ 2 + z ^ 2)) with h | h
  · rw [← h, div_zero]; norm_num
  · rw [div_le_one h]
    calc z = Real.sqrt (z ^ 2) := (Real.sqrt_sq hz).symm
      _ ≤ Real.sqrt (t ^ 2 + z ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])

lemma ψ_pos {t z : ℝ} (hz : 0 < z) : 0 < ψ t z :=
  div_pos hz (Real.sqrt_pos.2 (by positivity))

lemma ψ_zero (t : ℝ) : ψ t 0 = 0 := by simp [ψ]

lemma q_nonneg (x y z : ℝ) : 0 ≤ q x y z := by
  unfold q
  by_cases hz : z ∈ I01
  · have : 0 ≤ z := hz.1
    exact mul_nonneg (mul_nonneg (ind_nonneg x) (ind_nonneg z))
      (mul_nonneg bump.nonneg (ψ_nonneg this))
  · simp [Set.indicator_of_notMem hz]

lemma q_le (x y z : ℝ) : q x y z ≤ I01.indicator 1 x * I01.indicator 1 z := by
  unfold q
  by_cases hz : z ∈ I01
  · have h0 : 0 ≤ z := hz.1
    have h1 : bump y * ψ (y - 1 / 2) z ≤ 1 :=
      mul_le_one₀ bump.le_one (ψ_nonneg h0) (ψ_le_one h0)
    have h2 : 0 ≤ I01.indicator (1 : ℝ → ℝ) x * I01.indicator 1 z :=
      mul_nonneg (ind_nonneg x) (ind_nonneg z)
    calc _ ≤ I01.indicator (1 : ℝ → ℝ) x * I01.indicator 1 z * 1 :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = _ := mul_one _
  · simp [Set.indicator_of_notMem hz]

lemma bump_support {y : ℝ} (h : bump y ≠ 0) : y ∈ I01 := by
  have : y ∈ Function.support bump := h
  rw [bump.support_eq] at this
  have h' : dist y (1 / 2) < 1 / 2 := by simpa [bump] using this
  rw [Real.dist_eq, abs_lt] at h'
  constructor <;> linarith

lemma q_support {x y z : ℝ} (h : q x y z ≠ 0) : x ∈ I01 ∧ y ∈ I01 ∧ z ∈ I01 := by
  unfold q at h
  refine ⟨?_, ?_, ?_⟩
  · by_contra hx; apply h; simp [Set.indicator_of_notMem hx]
  · apply bump_support; intro hb; apply h; simp [hb]
  · by_contra hz; apply h; simp [Set.indicator_of_notMem hz]


lemma ψ_measurable : Measurable (fun w : ℝ × ℝ => ψ w.1 w.2) := by
  unfold ψ; fun_prop

lemma qj_measurable : Measurable qj := by
  unfold qj q
  have h1 : Measurable (fun w : ℝ × ℝ × ℝ => I01.indicator (1 : ℝ → ℝ) w.1) :=
    (measurable_const.indicator measurableSet_Icc).comp measurable_fst
  have h2 : Measurable (fun w : ℝ × ℝ × ℝ => I01.indicator (1 : ℝ → ℝ) w.2.2) :=
    (measurable_const.indicator measurableSet_Icc).comp (measurable_snd.comp measurable_snd)
  have h3 : Measurable (fun w : ℝ × ℝ × ℝ => bump w.2.1) :=
    bump.continuous.measurable.comp (measurable_fst.comp measurable_snd)
  have h4 : Measurable (fun w : ℝ × ℝ × ℝ => ψ (w.2.1 - 1 / 2) w.2.2) := by
    unfold ψ; fun_prop
  exact (h1.mul h2).mul (h3.mul h4)

def box : Set (ℝ × ℝ × ℝ) := I01 ×ˢ (I01 ×ˢ I01)

lemma q_le_one (x y z : ℝ) : q x y z ≤ 1 :=
  (q_le x y z).trans (mul_le_one₀ (ind_le_one x) (ind_nonneg z) (ind_le_one z))

lemma qj_le_box (w : ℝ × ℝ × ℝ) : qj w ≤ box.indicator 1 w := by
  by_cases h : qj w = 0
  · rw [h]; unfold Set.indicator; split_ifs <;> simp
  · obtain ⟨hx, hy, hz⟩ := q_support h
    have hw : w ∈ box := ⟨hx, hy, hz⟩
    rw [Set.indicator_of_mem hw]
    exact q_le_one _ _ _

lemma box_compact : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

lemma qj_integrable : Integrable qj := by
  have hg : Integrable (box.indicator (1 : ℝ × ℝ × ℝ → ℝ)) :=
    (integrableOn_const box_compact.measure_lt_top.ne).integrable_indicator
      box_compact.isClosed.measurableSet
  refine Integrable.mono' hg qj_measurable.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ qj w from q_nonneg _ _ _)]
  exact qj_le_box w

lemma qj_pos_on {w : ℝ × ℝ × ℝ} (hw : w ∈ Ioo (0:ℝ) 1 ×ˢ (Ioo (1/4 : ℝ) (3/4) ×ˢ Ioo (0:ℝ) 1)) :
    0 < qj w := by
  obtain ⟨hx, hy, hz⟩ := hw
  unfold qj q
  have hx' : w.1 ∈ I01 := Ioo_subset_Icc_self hx
  have hz' : w.2.2 ∈ I01 := Ioo_subset_Icc_self hz
  rw [Set.indicator_of_mem hx', Set.indicator_of_mem hz']
  simp only [Pi.one_apply, one_mul]
  refine mul_pos (bump.pos_of_mem_ball ?_) (ψ_pos hz.1)
  simp only [bump, Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hy.1, hy.2]

lemma K_pos : 0 < K := by
  unfold K
  rw [integral_pos_iff_support_of_nonneg (f := qj) (fun w => q_nonneg _ _ _) qj_integrable]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo (0:ℝ) 1 ×ˢ (Ioo (1/4 : ℝ) (3/4) ×ˢ Ioo (0:ℝ) 1))
    (fun w hw => (qj_pos_on hw).ne'))
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
  simp only [Real.volume_Ioo]
  norm_num

lemma ψ_hasDerivAt (t : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun z => Real.sqrt (t ^ 2 + z ^ 2)) (ψ t z) z := by
  have hpos : t ^ 2 + z ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun z : ℝ => t ^ 2 + z ^ 2) (2 * z) z := by
    simpa using ((hasDerivAt_id z).pow 2).const_add (t ^ 2)
  have := h1.sqrt hpos
  convert this using 1
  unfold ψ
  field_simp

lemma ψ_integral (t : ℝ) : ∫ z in (0:ℝ)..1, ψ t z = g t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f := fun z => Real.sqrt (t ^ 2 + z ^ 2))]
  · simp [g, Real.sqrt_sq_eq_abs]
  · exact (by fun_prop : Continuous fun z : ℝ => Real.sqrt (t ^ 2 + z ^ 2)).continuousOn
  · intro z hz; exact ψ_hasDerivAt t hz.1
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Measure.integrableOn_of_bounded (M := 1) (by simp) ?_ ?_
    · exact (by unfold ψ; fun_prop : Measurable fun z => ψ t z).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun z hz => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (ψ_nonneg hz.1.le)]
      exact ψ_le_one hz.1.le

lemma inner_z (x y : ℝ) (hx : x ∈ I01) : ∫ z, q x y z = bump y * g (y - 1 / 2) := by
  have h : (fun z => q x y z) = I01.indicator (fun z => bump y * ψ (y - 1 / 2) z) := by
    funext z; unfold q; rw [Set.indicator_of_mem hx]
    by_cases hz : z ∈ I01
    · simp [Set.indicator_of_mem hz]
    · simp [Set.indicator_of_notMem hz]
  rw [h, integral_indicator measurableSet_Icc, integral_const_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, ψ_integral]

lemma lip_mul {f h : ℝ → ℝ} {Lf Lh : NNReal} (hf : LipschitzWith Lf f) (hh : LipschitzWith Lh h)
    (hf1 : ∀ y, |f y| ≤ 1) (hh1 : ∀ y, |h y| ≤ 1) :
    LipschitzWith (Lf + Lh) (fun y => f y * h y) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [Real.dist_eq]
  have e : f a * h a - f b * h b = f a * (h a - h b) + h b * (f a - f b) := by ring
  have h1 := hf.dist_le_mul a b
  have h2 := hh.dist_le_mul a b
  rw [Real.dist_eq] at h1 h2
  have hd : 0 ≤ dist a b := dist_nonneg
  calc |f a * h a - f b * h b| ≤ |f a| * |h a - h b| + |h b| * |f a - f b| := by
        rw [e]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ 1 * (Lh * dist a b) + 1 * (Lf * dist a b) := by
        gcongr
        · exact hf1 a
        · exact hh1 b
    _ = ((Lf + Lh : NNReal) : ℝ) * dist a b := by push_cast; ring

lemma sqrt_lip : LipschitzWith 1 (fun t : ℝ => Real.sqrt (t ^ 2 + 1)) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + 1)) (t / Real.sqrt (t ^ 2 + 1)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + 1) (2 * t) t := by
      simpa using ((hasDerivAt_id t).pow 2).add_const 1
    have := h1.sqrt (by positivity)
    convert this using 1
    field_simp
  refine lipschitzWith_of_nnnorm_deriv_le (fun t => (hd t).differentiableAt) fun t => ?_
  rw [(hd t).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_one, abs_div,
    abs_of_pos (Real.sqrt_pos.2 (by positivity : (0:ℝ) < t ^ 2 + 1))]
  rw [div_le_one (Real.sqrt_pos.2 (by positivity))]
  calc |t| = Real.sqrt (t ^ 2) := (Real.sqrt_sq_eq_abs t).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by linarith)

lemma g_lip : LipschitzWith 2 g := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  have h1 := sqrt_lip.dist_le_mul a b
  rw [Real.dist_eq] at h1 ⊢
  simp only [NNReal.coe_one, one_mul] at h1
  have h2 : |(|a| - |b|)| ≤ |a - b| := abs_abs_sub_abs_le_abs_sub a b
  unfold g
  have e : Real.sqrt (a ^ 2 + 1) - |a| - (Real.sqrt (b ^ 2 + 1) - |b|) =
      (Real.sqrt (a ^ 2 + 1) - Real.sqrt (b ^ 2 + 1)) - (|a| - |b|) := by ring
  rw [e]
  calc _ ≤ |Real.sqrt (a ^ 2 + 1) - Real.sqrt (b ^ 2 + 1)| + |(|a| - |b|)| := abs_sub _ _
    _ ≤ dist a b + |a - b| := add_le_add h1 h2
    _ = ((2 : NNReal) : ℝ) * |a - b| := by rw [Real.dist_eq]; push_cast; ring

lemma gshift_lip : LipschitzWith 2 (fun y => g (y - 1 / 2)) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  have := g_lip.dist_le_mul (a - 1 / 2) (b - 1 / 2)
  have e : dist (a - 1 / 2) (b - 1 / 2) = dist a b := by
    rw [Real.dist_eq, Real.dist_eq]; ring_nf
  rwa [e] at this

lemma g_bounds (t : ℝ) : |g t| ≤ 1 := by
  unfold g
  have h1 : |t| ≤ Real.sqrt (t ^ 2 + 1) := by
    calc |t| = Real.sqrt (t ^ 2) := (Real.sqrt_sq_eq_abs t).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.sqrt (t ^ 2 + 1) ≤ |t| + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [abs_nonneg t, sq_abs t]
  rw [abs_le]; constructor <;> linarith

lemma bump_lip : ∃ L, LipschitzWith L (fun y : ℝ => bump y) :=
  ContDiff.lipschitzWith_of_hasCompactSupport (n := 1) bump.hasCompactSupport bump.contDiff
    one_ne_zero

lemma bg_lip : ∃ L, LipschitzWith L (fun y => bump y * g (y - 1 / 2)) := by
  obtain ⟨L, hL⟩ := bump_lip
  refine ⟨L + 2, lip_mul hL ?_ ?_ ?_⟩
  · exact gshift_lip
  · intro y; rw [abs_of_nonneg bump.nonneg]; exact bump.le_one
  · intro y; exact g_bounds _

lemma bg_not_diff : ¬ DifferentiableAt ℝ (fun y => bump y * g (y - 1 / 2)) (1 / 2) := by
  intro hd
  have h1 : (fun y => bump y * g (y - 1 / 2)) =ᶠ[nhds (1 / 2)] (fun y => g (y - 1 / 2)) := by
    filter_upwards [bump.eventuallyEq_one] with y hy
    simp [hy]
  have h2 : DifferentiableAt ℝ (fun y => g (y - 1 / 2)) (1 / 2) := hd.congr_of_eventuallyEq h1.symm
  have h3 : DifferentiableAt ℝ g 0 := by
    have : DifferentiableAt ℝ (fun t => (fun y => g (y - 1 / 2)) (t + 1 / 2)) 0 := by
      refine DifferentiableAt.comp (𝕜 := ℝ) (g := fun y => g (y - 1 / 2)) (f := fun t => t + 1 / 2)
        0 ?_ (by fun_prop)
      simpa using h2
    simpa using this
  have h4 : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (t ^ 2 + 1)) 0 := by
    refine DifferentiableAt.sqrt (by fun_prop) (by norm_num)
  have h5 : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (t ^ 2 + 1) - g t) 0 := h4.sub h3
  apply not_differentiableAt_abs_zero
  convert h5 using 1
  funext t; simp [g]

lemma h_contDiff {z : ℝ} (hz : 0 < z) :
    ContDiff ℝ 2 (fun y => bump y * ψ (y - 1 / 2) z) := by
  refine bump.contDiff.mul ?_
  unfold ψ
  have hpos : ∀ y : ℝ, 0 < (y - 1 / 2) ^ 2 + z ^ 2 := fun y => by positivity
  refine contDiff_const.div ?_ fun y => (Real.sqrt_pos.2 (hpos y)).ne'
  exact ContDiff.sqrt (by fun_prop) fun y => (hpos y).ne'

lemma h_support (z : ℝ) : HasCompactSupport (fun y => bump y * ψ (y - 1 / 2) z) :=
  bump.hasCompactSupport.mul_right

lemma joint_eq : (fun w : ℝ × ℝ × ℝ => p w.1 w.2.1 w.2.2) = fun w => qj w / K := rfl

lemma p_eq_zero_of_x {x : ℝ} (hx : x ∉ I01) (y z : ℝ) : p x y z = 0 := by
  simp [p, q, Set.indicator_of_notMem hx]

lemma p_eq_zero_of_z {z : ℝ} (hz : z ∉ I01 ∨ z = 0) (x y : ℝ) : p x y z = 0 := by
  rcases hz with hz | rfl
  · simp [p, q, Set.indicator_of_notMem hz]
  · simp [p, q, ψ_zero]

lemma inner_z_p (x y : ℝ) (hx : x ∈ I01) : ∫ z, p x y z = bump y * g (y - 1 / 2) / K := by
  unfold p; rw [integral_div, inner_z x y hx]

lemma p_eq_of {x z : ℝ} (hx : x ∈ I01) (hz : z ∈ I01) (y : ℝ) :
    p x y z = bump y * ψ (y - 1 / 2) z / K := by
  simp [p, q, Set.indicator_of_mem hx, Set.indicator_of_mem hz]

theorem solution : type_of% @OMA.S_mo_473425.main := by
  refine ⟨p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact qj_measurable.div_const K
  · exact qj_integrable.div_const K
  · intro x y z; exact div_nonneg (q_nonneg x y z) K_pos.le
  · intro x y z h
    apply q_support
    intro hq; apply h; simp [p, hq]
  · show ∫ w, qj w / K = 1
    rw [integral_div]; exact div_self K_pos.ne'
  · intro x hm
    have hx : x ∈ I01 := by
      by_contra hx
      have : xMarginal p x = 0 := by simp [xMarginal, p_eq_zero_of_x hx]
      linarith
    have hfun : yGivenX p x = fun y => (1 / (K * xMarginal p x)) * (bump y * g (y - 1 / 2)) := by
      funext y; unfold yGivenX; rw [inner_z_p x y hx]; field_simp
    have hc : (1 / (K * xMarginal p x)) ≠ 0 := by
      have := K_pos; positivity
    rw [hfun]
    refine ⟨?_, ?_⟩
    · obtain ⟨L, hL⟩ := bg_lip
      exact ⟨_, (lipschitzWith_smul (1 / (K * xMarginal p x))).comp hL⟩
    · intro hd
      apply bg_not_diff
      have h1 := hd.const_mul (K * xMarginal p x)
      have hne : K * xMarginal p x ≠ 0 := by have := K_pos; positivity
      have heq : (fun y => bump y * g (y - 1 / 2)) =
          fun y => K * xMarginal p x * (1 / (K * xMarginal p x) * (bump y * g (y - 1 / 2))) := by
        funext y; rw [← mul_assoc, mul_one_div_cancel hne, one_mul]
      rw [heq]; exact h1
  · intro x z hm
    have hx : x ∈ I01 := by
      by_contra hx
      have : xzMarginal p x z = 0 := by simp [xzMarginal, p_eq_zero_of_x hx]
      linarith
    have hz : z ∈ I01 ∧ z ≠ 0 := by
      by_contra hz
      have hz' : z ∉ I01 ∨ z = 0 := by tauto
      have : xzMarginal p x z = 0 := by simp [xzMarginal, p_eq_zero_of_z hz']
      linarith
    have hz0 : 0 < z := lt_of_le_of_ne hz.1.1 (Ne.symm hz.2)
    set c := 1 / (K * xzMarginal p x z) with hc
    have hfun : yGivenXZ p x z = fun y => c * (bump y * ψ (y - 1 / 2) z) := by
      funext y; unfold yGivenXZ; rw [p_eq_of hx hz.1 y, hc]; field_simp
    rw [hfun]
    have hC := h_contDiff hz0
    have hD : Differentiable ℝ (fun y => bump y * ψ (y - 1 / 2) z) :=
      hC.differentiable (by norm_num)
    refine ⟨fun y => (hD y).const_mul c, ?_⟩
    have hderiv : deriv (fun y => c * (bump y * ψ (y - 1 / 2) z)) =
        fun y => c * deriv (fun y => bump y * ψ (y - 1 / 2) z) y := by
      funext y; exact deriv_const_mul c (hD y)
    rw [hderiv]
    have hC1 : ContDiff ℝ 1 (deriv (fun y => bump y * ψ (y - 1 / 2) z)) :=
      (contDiff_succ_iff_deriv.1 (by norm_num; exact hC)).2.2
    obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (n := 1)
      (h_support z).deriv hC1 one_ne_zero
    exact ⟨_, (lipschitzWith_smul c).comp hL⟩

end

end OMA.M473425

theorem OMA.solution : type_of% @OMA.S_mo_473425.main := OMA.M473425.solution
