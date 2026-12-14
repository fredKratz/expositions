import OMAStatements.S_mo_288563
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace MO288563

/-! ### Section 1: 1D Gaussian density, CDF, inverse, isoperimetric profile, and Stein lemma -/

noncomputable def phi (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

noncomputable def Phi (x : ℝ) : ℝ := ∫ t in Set.Iic x, phi t

lemma phi_eq (x : ℝ) : phi x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [phi, gaussianPDFReal_def]

lemma phi_pos (x : ℝ) : 0 < phi x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

lemma phi_nonneg (x : ℝ) : 0 ≤ phi x :=
  (phi_pos x).le

lemma phi_neg (x : ℝ) : phi (-x) = phi x := by
  simp [phi_eq]

lemma continuous_phi : Continuous phi := by
  have h : phi = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := funext phi_eq
  rw [h]
  fun_prop

lemma measurable_phi : Measurable phi := continuous_phi.measurable

lemma integrable_phi : Integrable phi volume :=
  integrable_gaussianPDFReal 0 1

lemma integral_phi : ∫ x, phi x = 1 :=
  integral_gaussianPDFReal_eq_one 0 one_ne_zero

lemma hasDerivAt_phi (x : ℝ) : HasDerivAt phi (-x * phi x) x := by
  have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
    have h : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-((2 : ℕ) * x ^ (2 - 1)) / 2) x :=
      ((hasDerivAt_pow 2 x).neg).div_const 2
    have heq : -((2 : ℕ) * x ^ (2 - 1)) / 2 = -x := by push_cast; ring
    rwa [heq] at h
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (Real.exp (-x ^ 2 / 2) * -x) x :=
    (Real.hasDerivAt_exp _).comp x h1
  have h3 := h2.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  have heq : (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) = phi :=
    (funext phi_eq).symm
  rw [heq] at h3
  have hd : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-x ^ 2 / 2) * -x) = -x * phi x := by
    rw [phi_eq]; ring
  rwa [hd] at h3

lemma phi_le_one (x : ℝ) : phi x ≤ 1 := by
  rw [phi_eq]
  have h1 : Real.exp (-x ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg x]
  have h2 : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.one_le_sqrt]
    linarith [Real.pi_gt_three]
  have h3 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2
  nlinarith [Real.exp_pos (-x ^ 2 / 2)]

lemma tendsto_phi_atTop : Tendsto phi atTop (𝓝 0) := by
  have heq : phi = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) :=
    funext phi_eq
  rw [heq]
  have h1 : Tendsto (fun x : ℝ => -x ^ 2 / 2) atTop atBot := by
    rw [tendsto_atBot]
    intro B
    let M := Real.sqrt (max 0 (-2 * B))
    filter_upwards [Ici_mem_atTop M] with x hx
    have hM : 0 ≤ M := Real.sqrt_nonneg _
    have hxM : M ≤ x := hx
    have hsq : max 0 (-2 * B) ≤ x ^ 2 := by
      calc max 0 (-2 * B) = M ^ 2 := (Real.sq_sqrt (le_max_left _ _)).symm
        _ ≤ x ^ 2 := by nlinarith
    linarith [le_max_right (0 : ℝ) (-2 * B)]
  simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (Real.sqrt (2 * Real.pi))⁻¹

lemma tendsto_phi_atBot : Tendsto phi atBot (𝓝 0) := by
  have h : phi = fun x => phi (-x) := funext fun x => (phi_neg x).symm
  rw [h]
  exact tendsto_phi_atTop.comp tendsto_neg_atBot_atTop

lemma gaussianReal_Iic_eq_Phi (x : ℝ) :
    (gaussianReal 0 1 (Set.Iic x)).toReal = Phi x := by
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero, Phi]
  exact ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun _ _ => phi_nonneg _)

lemma Phi_sub_Phi (a b : ℝ) : Phi b - Phi a = ∫ t in a..b, phi t := by
  have hi : Integrable phi volume := integrable_phi
  have hsub : ∀ x y : ℝ, x ≤ y → Phi y - Phi x = ∫ t in x..y, phi t := by
    intro x y hxy
    rw [intervalIntegral.integral_of_le hxy]
    have hIic : Set.Iic y = Set.Iic x ∪ Set.Ioc x y := (Set.Iic_union_Ioc_eq_Iic hxy).symm
    have hdisj : Disjoint (Set.Iic x) (Set.Ioc x y) := Set.Iic_disjoint_Ioc le_rfl
    have hadd : ∫ t in Set.Iic y, phi t =
        (∫ t in Set.Iic x, phi t) + ∫ t in Set.Ioc x y, phi t := by
      rw [hIic, setIntegral_union hdisj measurableSet_Ioc hi.integrableOn hi.integrableOn]
    unfold Phi
    linarith
  rcases le_total a b with hab | hba
  · exact hsub a b hab
  · rw [intervalIntegral.integral_symm, ← hsub b a hba]
    ring

lemma hasDerivAt_Phi (x : ℝ) : HasDerivAt Phi (phi x) x := by
  have h1 : HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..y, phi t) (phi x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (continuous_phi.intervalIntegrable 0 x)
      (continuous_phi.stronglyMeasurableAtFilter volume (𝓝 x))
      continuous_phi.continuousAt
  have h2 := h1.const_add (Phi 0)
  have heq : (fun y : ℝ => Phi 0 + ∫ t in (0 : ℝ)..y, phi t) = Phi := by
    ext y
    rw [← Phi_sub_Phi 0 y]
    ring
  rw [heq] at h2
  exact h2

lemma continuous_Phi : Continuous Phi :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Phi x).continuousAt

lemma strictMono_Phi : StrictMono Phi :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_Phi x).deriv]
    exact phi_pos x

lemma tendsto_Phi_atTop : Tendsto Phi atTop (𝓝 1) := by
  have hunion : (⋃ n : ℕ, Set.Iic (n : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
    exact exists_nat_ge x
  have hnat : Tendsto (fun n : ℕ => Phi (n : ℝ)) atTop (𝓝 1) := by
    rw [← integral_phi, ← setIntegral_univ, ← hunion]
    exact MeasureTheory.tendsto_setIntegral_of_monotone
      (fun _ => measurableSet_Iic)
      (fun a b hab => Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hab))
      (by rw [hunion]; exact integrable_phi.integrableOn)
  rw [Metric.tendsto_atTop] at hnat ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hnat ε hε
  refine ⟨(N : ℝ), fun x hx => ?_⟩
  have hle1 : Phi x ≤ 1 := by
    rw [← integral_phi, ← setIntegral_univ]
    exact setIntegral_mono_set integrable_phi.integrableOn
      (Eventually.of_forall phi_nonneg) (Eventually.of_forall fun _ _ => trivial)
  have hgeN : Phi (N : ℝ) ≤ Phi x := strictMono_Phi.monotone hx
  have hdistN := hN N le_rfl
  rw [Real.dist_eq] at hdistN ⊢
  rw [abs_lt] at hdistN ⊢
  constructor <;> linarith

lemma Phi_neg (x : ℝ) : Phi (-x) = 1 - Phi x := by
  have hdiff : ∀ y : ℝ, HasDerivAt (fun t => Phi (-t) + Phi t) 0 y := by
    intro y
    have h1 : HasDerivAt (fun t => Phi (-t)) (phi (-y) * -1) y :=
      (hasDerivAt_Phi (-y)).comp y (hasDerivAt_neg y)
    have h2 : HasDerivAt Phi (phi y) y := hasDerivAt_Phi y
    have h3 : HasDerivAt (fun t => Phi (-t) + Phi t) (phi (-y) * -1 + phi y) y := h1.add h2
    have hzero : phi (-y) * -1 + phi y = 0 := by rw [phi_neg]; ring
    rwa [hzero] at h3
  have hconst : ∀ y : ℝ, Phi (-y) + Phi y = Phi (-0) + Phi 0 := fun y =>
    is_const_of_deriv_eq_zero (fun t => (hdiff t).differentiableAt)
      (fun t => (hdiff t).deriv) y 0
  have h0 : Phi 0 + Phi 0 = 1 := by
    have hmp : MeasurePreserving (fun t : ℝ => -t) volume volume :=
      Measure.measurePreserving_neg volume
    have hpos : ∫ t in Set.Ici (0 : ℝ), phi t = ∫ t in Set.Iic (0 : ℝ), phi t := by
      have hpre : (fun t : ℝ => -t) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by
        ext t; simp
      rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Iic]
      rw [← hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun t => (Set.Iic (0 : ℝ)).indicator phi t)]
      congr 1
      ext t
      by_cases ht : 0 ≤ t
      · have ht' : -t ≤ 0 := by linarith
        simp [Set.indicator_of_mem (Set.mem_Ici.mpr ht),
          Set.indicator_of_mem (Set.mem_Iic.mpr ht'), phi_neg]
      · have ht' : ¬ (-t ≤ 0) := by linarith
        simp [Set.indicator_of_notMem (show t ∉ Set.Ici (0 : ℝ) from ht),
          Set.indicator_of_notMem (show -t ∉ Set.Iic (0 : ℝ) from ht')]
    have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ) = Set.univ := Set.Iic_union_Ioi
    have h1 : (∫ t in Set.Iic (0 : ℝ), phi t) + (∫ t in Set.Ioi (0 : ℝ), phi t) = 1 := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        integrable_phi.integrableOn integrable_phi.integrableOn, hunion, setIntegral_univ,
        integral_phi]
    have hIci : ∫ t in Set.Ici (0 : ℝ), phi t = ∫ t in Set.Ioi (0 : ℝ), phi t :=
      integral_Ici_eq_integral_Ioi
    unfold Phi
    linarith
  have hx := hconst x
  simp only [neg_zero] at hx
  linarith

lemma tendsto_Phi_atBot : Tendsto Phi atBot (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => 1 - Phi (-x)) atBot (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub (tendsto_Phi_atTop.comp tendsto_neg_atBot_atTop)
  simp only [sub_self] at h1
  convert h1 using 1
  ext x
  rw [Phi_neg x]
  ring

lemma Phi_zero : Phi 0 = 1 / 2 := by
  have := Phi_neg 0
  simp at this
  linarith

lemma Phi_nonneg (x : ℝ) : 0 ≤ Phi x :=
  setIntegral_nonneg measurableSet_Iic fun _ _ => phi_nonneg _

lemma Phi_pos (x : ℝ) : 0 < Phi x := by
  have hlt : Phi (x - 1) < Phi x := strictMono_Phi (by linarith)
  linarith [Phi_nonneg (x - 1)]

lemma Phi_lt_one (x : ℝ) : Phi x < 1 := by
  have := Phi_pos (-x)
  rw [Phi_neg] at this
  linarith

lemma range_Phi : Set.range Phi = Set.Ioo 0 1 := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Phi_pos x, Phi_lt_one x⟩
  · rintro ⟨hp0, hp1⟩
    obtain ⟨a, ha⟩ : ∃ a, Phi a < p := (tendsto_Phi_atBot.eventually (gt_mem_nhds hp0)).exists
    obtain ⟨b, hb⟩ : ∃ b, p < Phi b := (tendsto_Phi_atTop.eventually (lt_mem_nhds hp1)).exists
    have hab : a ≤ b := by
      by_contra h
      have hba : b < a := lt_of_not_ge h
      linarith [strictMono_Phi hba]
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab continuous_Phi.continuousOn ⟨ha.le, hb.le⟩
    exact ⟨x, hx⟩

noncomputable def PhiInv (p : ℝ) : ℝ := Function.invFun Phi p

lemma Phi_PhiInv {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) : Phi (PhiInv p) = p := by
  have hmem : p ∈ Set.range Phi := by rw [range_Phi]; exact hp
  exact Function.invFun_eq hmem

lemma PhiInv_Phi (x : ℝ) : PhiInv (Phi x) = x :=
  Function.leftInverse_invFun strictMono_Phi.injective x

lemma strictMonoOn_PhiInv : StrictMonoOn PhiInv (Set.Ioo 0 1) := by
  intro a ha b hb hab
  by_contra h
  have hle : PhiInv b ≤ PhiInv a := le_of_not_gt h
  have := strictMono_Phi.monotone hle
  rw [Phi_PhiInv ha, Phi_PhiInv hb] at this
  linarith

lemma PhiInv_one_sub {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) : PhiInv (1 - p) = -PhiInv p := by
  apply strictMono_Phi.injective
  have h1p : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  rw [Phi_PhiInv h1p, Phi_neg, Phi_PhiInv hp]

lemma PhiInv_half : PhiInv (1 / 2) = 0 := by
  rw [← Phi_zero, PhiInv_Phi]

lemma continuousOn_PhiInv : ContinuousOn PhiInv (Set.Ioo 0 1) := by
  intro p hp
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let a := Phi (PhiInv p - ε / 2)
  let b := Phi (PhiInv p + ε / 2)
  have hap : a < p := by
    calc a < Phi (PhiInv p) := strictMono_Phi (by linarith)
      _ = p := Phi_PhiInv hp
  have hpb : p < b := by
    calc p = Phi (PhiInv p) := (Phi_PhiInv hp).symm
      _ < b := strictMono_Phi (by linarith)
  refine ⟨min (p - a) (b - p), lt_min (by linarith) (by linarith), fun q hq hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hqa : a < q := by linarith [(abs_lt.mp hdist).1, min_le_left (p - a) (b - p)]
  have hqb : q < b := by linarith [(abs_lt.mp hdist).2, min_le_right (p - a) (b - p)]
  have h1 : PhiInv p - ε / 2 < PhiInv q := by
    rw [← PhiInv_Phi (PhiInv p - ε / 2)]
    exact strictMonoOn_PhiInv ⟨Phi_pos _, Phi_lt_one _⟩ hq hqa
  have h2 : PhiInv q < PhiInv p + ε / 2 := by
    rw [← PhiInv_Phi (PhiInv p + ε / 2)]
    exact strictMonoOn_PhiInv hq ⟨Phi_pos _, Phi_lt_one _⟩ hqb
  rw [abs_lt]
  constructor <;> linarith

lemma hasDerivAt_PhiInv {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt PhiInv (phi (PhiInv p))⁻¹ p := by
  have hcont : ContinuousAt PhiInv p :=
    continuousOn_PhiInv.continuousAt (isOpen_Ioo.mem_nhds hp)
  have hphi : HasDerivAt Phi (phi (PhiInv p)) (PhiInv p) := hasDerivAt_Phi (PhiInv p)
  have hne : phi (PhiInv p) ≠ 0 := (phi_pos _).ne'
  exact HasDerivAt.of_local_left_inverse hcont hphi hne
    (by
      filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq
      exact Phi_PhiInv hq)

noncomputable def Iprof (p : ℝ) : ℝ := phi (PhiInv p)

lemma Iprof_pos (p : ℝ) : 0 < Iprof p := phi_pos _

lemma Iprof_le_one (p : ℝ) : Iprof p ≤ 1 := phi_le_one _

lemma Iprof_Phi (x : ℝ) : Iprof (Phi x) = phi x := by
  simp [Iprof, PhiInv_Phi]

lemma hasDerivAt_Iprof {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt Iprof (-PhiInv p) p := by
  have h1 : HasDerivAt (fun q => phi (PhiInv q))
      ((-PhiInv p * phi (PhiInv p)) * (phi (PhiInv p))⁻¹) p :=
    (hasDerivAt_phi (PhiInv p)).comp p (hasDerivAt_PhiInv hp)
  have hne : phi (PhiInv p) ≠ 0 := (phi_pos _).ne'
  have hval : (-PhiInv p * phi (PhiInv p)) * (phi (PhiInv p))⁻¹ = -PhiInv p := by
    field_simp [hne]
  rw [hval] at h1
  exact h1

lemma hasDerivAt_neg_PhiInv {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun q => -PhiInv q) (-(Iprof p)⁻¹) p :=
  (hasDerivAt_PhiInv hp).neg

lemma concaveOn_Iprof : ConcaveOn ℝ (Set.Ioo 0 1) Iprof := by
  apply concaveOn_of_deriv2_nonpos (convex_Ioo 0 1)
  · intro p hp
    exact (hasDerivAt_Iprof hp).continuousAt.continuousWithinAt
  · intro p hp
    rw [isOpen_Ioo.interior_eq] at hp
    exact (hasDerivAt_Iprof hp).differentiableAt.differentiableWithinAt
  · intro p hp
    rw [isOpen_Ioo.interior_eq] at hp
    have hderiv : deriv Iprof =ᶠ[𝓝 p] fun q => -PhiInv q := by
      filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq
      exact (hasDerivAt_Iprof hq).deriv
    exact ((hasDerivAt_neg_PhiInv hp).congr_of_eventuallyEq hderiv).differentiableAt.differentiableWithinAt
  · intro p hp
    rw [isOpen_Ioo.interior_eq] at hp
    have hderiv : deriv Iprof =ᶠ[𝓝 p] fun q => -PhiInv q := by
      filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq
      exact (hasDerivAt_Iprof hq).deriv
    have h2 : deriv (deriv Iprof) p = -(Iprof p)⁻¹ :=
      ((hasDerivAt_neg_PhiInv hp).congr_of_eventuallyEq hderiv).deriv
    show deriv (deriv Iprof) p ≤ 0
    rw [h2]
    exact neg_nonpos.mpr (inv_nonneg.mpr (Iprof_pos p).le)

lemma tendsto_Iprof_zero : Tendsto Iprof (𝓝[>] 0) (𝓝 0) := by
  have hPhiInv : Tendsto PhiInv (𝓝[>] 0) atBot := by
    rw [tendsto_atBot]
    intro M
    have hpos : 0 < Phi M := Phi_pos M
    filter_upwards [Ioo_mem_nhdsGT hpos] with p hp
    have h1 : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, lt_trans hp.2 (Phi_lt_one M)⟩
    have h2 := strictMonoOn_PhiInv h1 ⟨Phi_pos M, Phi_lt_one M⟩ hp.2
    rw [PhiInv_Phi] at h2
    exact h2.le
  exact tendsto_phi_atBot.comp hPhiInv

lemma tendsto_Iprof_one : Tendsto Iprof (𝓝[<] 1) (𝓝 0) := by
  have hsymm : ∀ p ∈ Set.Ioo (0 : ℝ) 1, Iprof (1 - p) = Iprof p := by
    intro p hp
    simp [Iprof, PhiInv_one_sub hp, phi_neg]
  have h1 : Tendsto (fun p : ℝ => 1 - p) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hsub : Tendsto (fun p : ℝ => (1 : ℝ) - p) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub tendsto_id
      simpa using hsub.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p hp
      simp only [Set.mem_Ioi]
      linarith [Set.mem_Iio.mp hp]
  have h2 := tendsto_Iprof_zero.comp h1
  apply h2.congr'
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with p hp
  exact hsymm p hp

/-- 1D Stein integration by parts: if f' is bounded and f'' - x f' is integrable against phi,
then ∫ (f''(x) - x f'(x)) dγ₁(x) = 0. -/
lemma stein_1d {f' f'' : ℝ → ℝ}
    (hf'' : ∀ x, HasDerivAt f' (f'' x) x)
    (hcont : Continuous f'')
    (hbdd : ∃ C : ℝ, ∀ x, |f' x| ≤ C)
    (hint : Integrable (fun x => (f'' x - x * f' x) * phi x) volume) :
    ∫ x, (f'' x - x * f' x) * phi x = 0 := by
  obtain ⟨C, hC⟩ := hbdd
  have hF : ∀ x : ℝ, HasDerivAt (fun t => f' t * phi t) ((f'' x - x * f' x) * phi x) x := by
    intro x
    have hmul : HasDerivAt (fun t => f' t * phi t) (f'' x * phi x + f' x * (-x * phi x)) x :=
      (hf'' x).mul (hasDerivAt_phi x)
    have heq : f'' x * phi x + f' x * (-x * phi x) = (f'' x - x * f' x) * phi x := by ring
    rwa [heq] at hmul
  have hcont_d : Continuous (fun x => (f'' x - x * f' x) * phi x) := by
    have hcf' : Continuous f' := continuous_iff_continuousAt.mpr fun x => (hf'' x).continuousAt
    exact (hcont.sub (continuous_id.mul hcf')).mul continuous_phi
  have hlim_top : Tendsto (fun M : ℝ => f' M * phi M) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun M => C * phi M) (fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (phi_nonneg x)]
      exact mul_le_mul_of_nonneg_right (hC x) (phi_nonneg x))
      (by simpa using tendsto_phi_atTop.const_mul C)
  have hlim_bot : Tendsto (fun M : ℝ => f' (-M) * phi (-M)) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun M => C * phi M) (fun x => by
      rw [Real.norm_eq_abs, abs_mul, phi_neg, abs_of_nonneg (phi_nonneg x)]
      exact mul_le_mul_of_nonneg_right (hC (-x)) (phi_nonneg x))
      (by simpa using tendsto_phi_atTop.const_mul C)
  have hI : ∀ M : ℝ, ∫ x in -M..M, (f'' x - x * f' x) * phi x =
      f' M * phi M - f' (-M) * phi (-M) := fun M =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
      (hcont_d.intervalIntegrable (-M) M)
  have ht1 : Tendsto (fun M : ℝ => ∫ x in -M..M, (f'' x - x * f' x) * phi x) atTop
      (𝓝 (∫ x, (f'' x - x * f' x) * phi x)) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have ht2 : Tendsto (fun M : ℝ => ∫ x in -M..M, (f'' x - x * f' x) * phi x) atTop (𝓝 0) := by
    simp_rw [hI]
    simpa using hlim_top.sub hlim_bot
  exact tendsto_nhds_unique ht1 ht2

/-! ### Section 2: Ornstein-Uhlenbeck semigroup and Bobkov inequality on PiSpace -/

abbrev PiSpace (n : ℕ) := Fin (n + 1) → ℝ

noncomputable def γPi (n : ℕ) : Measure (PiSpace n) :=
  Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)

instance isProbabilityMeasure_γPi (n : ℕ) : IsProbabilityMeasure (γPi n) := by
  unfold γPi
  infer_instance

lemma integrable_abs_pow_mul_exp_neg_sq (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => |x| ^ k * Real.exp (-b * x ^ 2)) volume := by
  have hint : Integrable (fun x : ℝ => Real.exp (-(b / 2) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by linarith)
  have hC : ∃ C : ℝ, ∀ x : ℝ, |x| ^ k * Real.exp (-(b / 2) * x ^ 2) ≤ C := by
    have hlim : Tendsto (fun x : ℝ => |x| ^ k * Real.exp (-(b / 2) * x ^ 2)) atTop (𝓝 0) := by
      have h1 : ∀ x : ℝ, 0 ≤ x → |x| ^ k * Real.exp (-(b / 2) * x ^ 2) ≤
          (x ^ k * Real.exp (-(b / 2) * x ^ 2)) := fun x hx => by simp [abs_of_nonneg hx]
      have h2 : Tendsto (fun y : ℝ => y ^ k * Real.exp (-y)) atTop (𝓝 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using
          Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
      have h3 : Tendsto (fun x : ℝ => ((b / 2) * x ^ 2) ^ k * Real.exp (-((b / 2) * x ^ 2)))
          atTop (𝓝 0) := by
        have hq : Tendsto (fun x : ℝ => (b / 2) * x ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by linarith)
        exact h2.comp hq
      have hpos : 0 < (b / 2) ^ k := pow_pos (by linarith) k
      have h4 : Tendsto (fun x : ℝ => ((b / 2) ^ k)⁻¹ *
          (((b / 2) * x ^ 2) ^ k * Real.exp (-((b / 2) * x ^ 2)))) atTop (𝓝 0) := by
        simpa using h3.const_mul ((b / 2) ^ k)⁻¹
      refine squeeze_zero' (Eventually.of_forall fun x => by positivity) ?_ h4
      filter_upwards [Ici_mem_atTop (1 : ℝ)] with x hx
      have hx1 : (1 : ℝ) ≤ x := hx
      have hx0 : 0 ≤ x := by linarith
      have hxle : x ≤ x ^ 2 := by nlinarith
      have hpow : x ^ k ≤ (x ^ 2) ^ k := pow_le_pow_left₀ hx0 hxle k
      rw [abs_of_nonneg hx0, mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      have hexp : -((b / 2) * x ^ 2) = -(b / 2) * x ^ 2 := by ring
      rw [hexp]
      exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨R, hR⟩ := hlim 1 zero_lt_one
    let R' := max R 0
    have hcont : Continuous (fun x : ℝ => |x| ^ k * Real.exp (-(b / 2) * x ^ 2)) := by fun_prop
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R') (b := R')).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max M 1, fun x => ?_⟩
    by_cases hx : |x| ≤ R'
    · have hmem : x ∈ Set.Icc (-R') R' := abs_le.mp hx
      have hbnd := hM x hmem
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hbnd
      exact le_trans hbnd (le_max_left _ _)
    · have hgt : R' < |x| := lt_of_not_ge hx
      have hge : R ≤ |x| := le_trans (le_max_left _ _) hgt.le
      have h1 := hR |x| hge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      have heq : |(|x|)| ^ k * Real.exp (-(b / 2) * |x| ^ 2) =
          |x| ^ k * Real.exp (-(b / 2) * x ^ 2) := by simp [sq_abs]
      rw [heq] at h1
      exact le_trans h1.le (le_max_right _ _)
  obtain ⟨C, hC⟩ := hC
  refine (hint.const_mul C).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hexp : Real.exp (-b * x ^ 2) = Real.exp (-(b / 2) * x ^ 2) * Real.exp (-(b / 2) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC x) (Real.exp_pos _).le

lemma integrable_abs_pow_mul_phi (k : ℕ) :
    Integrable (fun x : ℝ => |x| ^ k * phi x) volume := by
  have heq : (fun x : ℝ => |x| ^ k * phi x) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * (|x| ^ k * Real.exp (-(1 / 2) * x ^ 2)) := by
    ext x; rw [phi_eq]; ring_nf
  rw [heq]
  exact (integrable_abs_pow_mul_exp_neg_sq k (by norm_num)).const_mul _

lemma γPi_eq_withDensity (n : ℕ) :
    γPi n = volume.withDensity (fun x : PiSpace n => ENNReal.ofReal (∏ i, phi (x i))) := by
  unfold γPi
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hint_prod : Integrable (fun x : PiSpace n => ∏ i, phi (x i)) volume :=
    Integrable.fintype_prod (f := fun (_ : Fin (n + 1)) (u : ℝ) => phi u) (fun _ => integrable_phi)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod.integrableOn
    (Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => phi_nonneg (x i))]
  have hvol : (volume : Measure (PiSpace n)) = Measure.pi (fun _ : Fin (n + 1) => volume) := rfl
  rw [hvol, Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin (n + 1)) (t : ℝ) => phi t)]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ =>
    setIntegral_nonneg (hs i) fun _ _ => phi_nonneg _]
  congr 1
  ext i
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
  rfl

lemma integral_γPi_eq {n : ℕ} (F : PiSpace n → ℝ) :
    ∫ x, F x ∂(γPi n) = ∫ x, (∏ i, phi (x i)) * F x := by
  have hof_m : Measurable (fun x : PiSpace n => ENNReal.ofReal (∏ i, phi (x i))) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ => measurable_phi.comp (measurable_pi_apply i))
  rw [γPi_eq_withDensity, integral_withDensity_eq_integral_toReal_smul hof_m
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  congr 1
  ext x
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => phi_nonneg (x i)), smul_eq_mul]

lemma integrable_γPi_iff {n : ℕ} {F : PiSpace n → ℝ} :
    Integrable F (γPi n) ↔ Integrable (fun x => (∏ i, phi (x i)) * F x) volume := by
  let gNN : PiSpace n → ℝ≥0 := fun x => Real.toNNReal (∏ i, phi (x i))
  have hgNN : Measurable gNN :=
    measurable_real_toNNReal.comp (Finset.measurable_prod _ fun i _ => measurable_phi.comp (measurable_pi_apply i))
  have hdens : (fun x : PiSpace n => ENNReal.ofReal (∏ i, phi (x i))) = fun x => (gNN x : ℝ≥0∞) := by
    ext x; rfl
  rw [γPi_eq_withDensity, hdens, integrable_withDensity_iff_integrable_smul₀ hgNN.aemeasurable]
  have heq : (fun x : PiSpace n => gNN x • F x) = fun x => (∏ i, phi (x i)) * F x := by
    ext x
    change (gNN x : ℝ) * F x = (∏ i, phi (x i)) * F x
    rw [Real.coe_toNNReal _ (Finset.prod_nonneg fun i _ => phi_nonneg (x i))]
  rw [heq]

/-! #### 1D Ornstein-Uhlenbeck kernel and exact derivatives -/

noncomputable def ouA (t : ℝ) : ℝ := Real.exp (-t)

noncomputable def ouS (t : ℝ) : ℝ := Real.sqrt (1 - Real.exp (-2 * t))

noncomputable def ouR (t : ℝ) : ℝ := ouA t / ouS t

noncomputable def ouW (t x z : ℝ) : ℝ := (z - ouA t * x) / ouS t

noncomputable def k1 (t x z : ℝ) : ℝ := (ouS t)⁻¹ * phi (ouW t x z)

noncomputable def k1_x (t x z : ℝ) : ℝ := ouR t * ouW t x z * k1 t x z

noncomputable def k1_xx (t x z : ℝ) : ℝ := ouR t ^ 2 * (ouW t x z ^ 2 - 1) * k1 t x z

noncomputable def k1_xxx (t x z : ℝ) : ℝ :=
  ouR t ^ 3 * (ouW t x z ^ 3 - 3 * ouW t x z) * k1 t x z

noncomputable def k1_t (t x z : ℝ) : ℝ := k1_xx t x z - x * k1_x t x z

noncomputable def k1_tx (t x z : ℝ) : ℝ := k1_xxx t x z - x * k1_xx t x z - k1_x t x z

lemma ouA_pos (t : ℝ) : 0 < ouA t := Real.exp_pos (-t)

lemma ouA_le_one {t : ℝ} (ht : 0 ≤ t) : ouA t ≤ 1 := by
  unfold ouA
  rw [Real.exp_le_one_iff]
  linarith

lemma one_sub_exp_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - Real.exp (-2 * t) := by
  have h : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

lemma ouS_pos {t : ℝ} (ht : 0 < t) : 0 < ouS t :=
  Real.sqrt_pos.mpr (one_sub_exp_pos ht)

lemma ouS_sq {t : ℝ} (ht : 0 < t) : ouS t ^ 2 = 1 - ouA t ^ 2 := by
  unfold ouS ouA
  rw [Real.sq_sqrt (one_sub_exp_pos ht).le, ← Real.exp_nat_mul]
  congr 2; ring

lemma ouA_sq_add_ouS_sq {t : ℝ} (ht : 0 < t) : ouA t ^ 2 + ouS t ^ 2 = 1 := by
  linarith [ouS_sq ht]

lemma ouS_le_one (t : ℝ) : ouS t ≤ 1 := by
  unfold ouS
  rw [Real.sqrt_le_one]
  linarith [Real.exp_pos (-2 * t)]

lemma hasDerivAt_ouA (t : ℝ) : HasDerivAt ouA (-ouA t) t := by
  have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  have heq : Real.exp (-t) * -1 = -ouA t := by unfold ouA; ring
  rwa [heq] at h

lemma hasDerivAt_ouS {t : ℝ} (ht : 0 < t) : HasDerivAt ouS (ouA t ^ 2 / ouS t) t := by
  have h1 : HasDerivAt (fun τ => 1 - Real.exp (-2 * τ)) (2 * ouA t ^ 2) t := by
    have hlin : HasDerivAt (fun τ : ℝ => -2 * τ) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    have hexp := (Real.hasDerivAt_exp (-2 * t)).comp t hlin
    have hsub := (hasDerivAt_const t (1 : ℝ)).sub hexp
    have heq : 0 - Real.exp (-2 * t) * -2 = 2 * ouA t ^ 2 := by
      unfold ouA
      rw [← Real.exp_nat_mul]
      have : (2 : ℕ) * (-t) = -2 * t := by push_cast; ring
      rw [this]; ring
    rwa [heq] at hsub
  have h2 := h1.sqrt (one_sub_exp_pos ht).ne'
  have heq : 2 * ouA t ^ 2 / (2 * Real.sqrt (1 - Real.exp (-2 * t))) = ouA t ^ 2 / ouS t := by
    unfold ouS; field_simp
  rwa [heq] at h2

lemma hasDerivAt_ouR {t : ℝ} (ht : 0 < t) : HasDerivAt ouR (-(ouA t / ouS t ^ 3)) t := by
  have hs : ouS t ≠ 0 := (ouS_pos ht).ne'
  have h : HasDerivAt (fun τ => ouA τ / ouS τ)
      ((-ouA t * ouS t - ouA t * (ouA t ^ 2 / ouS t)) / ouS t ^ 2) t :=
    (hasDerivAt_ouA t).div (hasDerivAt_ouS ht) hs
  have heq : (-ouA t * ouS t - ouA t * (ouA t ^ 2 / ouS t)) / ouS t ^ 2 = -(ouA t / ouS t ^ 3) := by
    have hsum := ouA_sq_add_ouS_sq ht
    field_simp [hs]
    have hm : ouA t * (ouA t ^ 2 + ouS t ^ 2) = ouA t := by rw [hsum, mul_one]
    linarith
  rwa [heq] at h

lemma hasDerivAt_ouW_x (t x z : ℝ) :
    HasDerivAt (fun ξ => ouW t ξ z) (-ouR t) x := by
  have h1 : HasDerivAt (fun ξ => z - ouA t * ξ) (-ouA t) x := by
    have h := (hasDerivAt_const x z).sub ((hasDerivAt_id x).const_mul (ouA t))
    have heq : 0 - ouA t * 1 = -ouA t := by ring
    rwa [heq] at h
  have h2 := h1.div_const (ouS t)
  have heq : -ouA t / ouS t = -ouR t := by unfold ouR; ring
  rwa [heq] at h2

lemma hasDerivAt_ouW_t {t : ℝ} (ht : 0 < t) (x z : ℝ) :
    HasDerivAt (fun τ => ouW τ x z) (ouR t * x - ouR t ^ 2 * ouW t x z) t := by
  have hs : ouS t ≠ 0 := (ouS_pos ht).ne'
  have hnum : HasDerivAt (fun τ => z - ouA τ * x) (ouA t * x) t := by
    have h := (hasDerivAt_const t z).sub ((hasDerivAt_ouA t).mul_const x)
    have heq : 0 - -ouA t * x = ouA t * x := by ring
    rwa [heq] at h
  have h := hnum.div (hasDerivAt_ouS ht) hs
  have heq : (ouA t * x * ouS t - (z - ouA t * x) * (ouA t ^ 2 / ouS t)) / ouS t ^ 2 =
      ouR t * x - ouR t ^ 2 * ouW t x z := by
    unfold ouR ouW
    field_simp [hs]
  rwa [heq] at h

lemma hasDerivAt_k1_x (t x z : ℝ) :
    HasDerivAt (fun ξ => k1 t ξ z) (k1_x t x z) x := by
  have h1 := (hasDerivAt_phi (ouW t x z)).comp x (hasDerivAt_ouW_x t x z)
  have h2 := h1.const_mul (ouS t)⁻¹
  have heq : (ouS t)⁻¹ * (-ouW t x z * phi (ouW t x z) * -ouR t) = k1_x t x z := by
    unfold k1_x k1; ring
  rwa [heq] at h2

lemma hasDerivAt_k1_xx (t x z : ℝ) :
    HasDerivAt (fun ξ => k1_x t ξ z) (k1_xx t x z) x := by
  have h1 : HasDerivAt (fun ξ => (ouR t * ouW t ξ z) * k1 t ξ z)
      (ouR t * -ouR t * k1 t x z + ouR t * ouW t x z * k1_x t x z) x :=
    ((hasDerivAt_ouW_x t x z).const_mul (ouR t)).mul (hasDerivAt_k1_x t x z)
  have heq : ouR t * -ouR t * k1 t x z + ouR t * ouW t x z * k1_x t x z = k1_xx t x z := by
    unfold k1_xx k1_x; ring
  rwa [heq] at h1

lemma hasDerivAt_k1_xxx (t x z : ℝ) :
    HasDerivAt (fun ξ => k1_xx t ξ z) (k1_xxx t x z) x := by
  have hw2 : HasDerivAt (fun ξ => ouW t ξ z ^ 2 - 1) (2 * ouW t x z * -ouR t) x := by
    have h : HasDerivAt (fun ξ => ouW t ξ z ^ 2 - 1)
        ((2 : ℕ) * ouW t x z ^ (2 - 1) * -ouR t) x :=
      ((hasDerivAt_ouW_x t x z).pow 2).sub_const 1
    have heq : (2 : ℕ) * ouW t x z ^ (2 - 1) * -ouR t = 2 * ouW t x z * -ouR t := by
      push_cast; ring
    rwa [heq] at h
  have h1 : HasDerivAt (fun ξ => (ouR t ^ 2 * (ouW t ξ z ^ 2 - 1)) * k1 t ξ z)
      (ouR t ^ 2 * (2 * ouW t x z * -ouR t) * k1 t x z +
       ouR t ^ 2 * (ouW t x z ^ 2 - 1) * k1_x t x z) x :=
    (hw2.const_mul (ouR t ^ 2)).mul (hasDerivAt_k1_x t x z)
  have heq : ouR t ^ 2 * (2 * ouW t x z * -ouR t) * k1 t x z +
      ouR t ^ 2 * (ouW t x z ^ 2 - 1) * k1_x t x z = k1_xxx t x z := by
    unfold k1_xxx k1_x; ring
  rwa [heq] at h1

lemma hasDerivAt_k1_t {t : ℝ} (ht : 0 < t) (x z : ℝ) :
    HasDerivAt (fun τ => k1 τ x z) (k1_t t x z) t := by
  have hs : ouS t ≠ 0 := (ouS_pos ht).ne'
  have hinv : HasDerivAt (fun τ => (ouS τ)⁻¹) (-(ouA t ^ 2 / ouS t) / ouS t ^ 2) t :=
    (hasDerivAt_ouS ht).inv hs
  have hphi : HasDerivAt (fun τ => phi (ouW τ x z))
      (-ouW t x z * phi (ouW t x z) * (ouR t * x - ouR t ^ 2 * ouW t x z)) t :=
    (hasDerivAt_phi (ouW t x z)).comp t (hasDerivAt_ouW_t ht x z)
  have h : HasDerivAt (fun τ => (ouS τ)⁻¹ * phi (ouW τ x z))
      (-(ouA t ^ 2 / ouS t) / ouS t ^ 2 * phi (ouW t x z) +
       (ouS t)⁻¹ * (-ouW t x z * phi (ouW t x z) * (ouR t * x - ouR t ^ 2 * ouW t x z))) t :=
    hinv.mul hphi
  have heq : -(ouA t ^ 2 / ouS t) / ouS t ^ 2 * phi (ouW t x z) +
      (ouS t)⁻¹ * (-ouW t x z * phi (ouW t x z) * (ouR t * x - ouR t ^ 2 * ouW t x z)) =
      k1_t t x z := by
    unfold k1_t k1_xx k1_x k1 ouR
    field_simp [hs]
    ring
  rwa [heq] at h

lemma hasDerivAt_k1_tx {t : ℝ} (ht : 0 < t) (x z : ℝ) :
    HasDerivAt (fun τ => k1_x τ x z) (k1_tx t x z) t := by
  have hs : ouS t ≠ 0 := (ouS_pos ht).ne'
  have h1 : HasDerivAt (fun τ => ouR τ * ouW τ x z)
      (-(ouA t / ouS t ^ 3) * ouW t x z + ouR t * (ouR t * x - ouR t ^ 2 * ouW t x z)) t :=
    (hasDerivAt_ouR ht).mul (hasDerivAt_ouW_t ht x z)
  have h2 : HasDerivAt (fun τ => (ouR τ * ouW τ x z) * k1 τ x z)
      ((-(ouA t / ouS t ^ 3) * ouW t x z + ouR t * (ouR t * x - ouR t ^ 2 * ouW t x z)) * k1 t x z +
       (ouR t * ouW t x z) * k1_t t x z) t :=
    h1.mul (hasDerivAt_k1_t ht x z)
  have heq : (-(ouA t / ouS t ^ 3) * ouW t x z +
      ouR t * (ouR t * x - ouR t ^ 2 * ouW t x z)) * k1 t x z +
      (ouR t * ouW t x z) * k1_t t x z = k1_tx t x z := by
    unfold k1_tx k1_t k1_xxx k1_xx k1_x ouR
    have hsq : ouS t ^ 2 = 1 - ouA t ^ 2 := ouS_sq ht
    field_simp [hs]
    rw [hsq]
    ring
  rwa [heq] at h2

private lemma k1_basic_bound {t0 t1 M : ℝ} (ht0 : 0 < t0) {t x z : ℝ}
    (ht : t ∈ Set.Icc t0 t1) (hx : |x| ≤ M) :
    0 ≤ k1 t x z ∧
    k1 t x z ≤ (ouS t0)⁻¹ * Real.exp (M ^ 2 / 2) * Real.exp (-z ^ 2 / 4) ∧
    |ouW t x z| ≤ (ouS t0)⁻¹ * (|z| + M) ∧
    ouR t ≤ (ouS t0)⁻¹ := by
  have hs0 : 0 < ouS t0 := ouS_pos ht0
  have hB : 0 < (ouS t0)⁻¹ := inv_pos.mpr hs0
  have ht_pos : 0 < t := lt_of_lt_of_le ht0 ht.1
  have hs_ge : ouS t0 ≤ ouS t := by
    unfold ouS
    apply Real.sqrt_le_sqrt
    have : Real.exp (-2 * t) ≤ Real.exp (-2 * t0) :=
      Real.exp_le_exp.mpr (by linarith [ht.1])
    linarith
  have ha_le : ouA t ≤ 1 := ouA_le_one ht_pos.le
  have ha_pos : 0 < ouA t := ouA_pos t
  have hs_inv : (ouS t)⁻¹ ≤ (ouS t0)⁻¹ := inv_anti₀ hs0 hs_ge
  have hR : ouR t ≤ (ouS t0)⁻¹ := by
    unfold ouR
    rw [div_eq_mul_inv]
    calc ouA t * (ouS t)⁻¹ ≤ 1 * (ouS t0)⁻¹ :=
          mul_le_mul ha_le hs_inv (inv_nonneg.mpr (ouS_pos ht_pos).le) zero_le_one
      _ = (ouS t0)⁻¹ := one_mul _
  have hW : |ouW t x z| ≤ (ouS t0)⁻¹ * (|z| + M) := by
    unfold ouW
    rw [abs_div, abs_of_pos (ouS_pos ht_pos), div_eq_mul_inv, mul_comm]
    have hnum : |z - ouA t * x| ≤ |z| + M := by
      calc |z - ouA t * x| ≤ |z| + |ouA t * x| := abs_sub _ _
        _ = |z| + ouA t * |x| := by rw [abs_mul, abs_of_pos ha_pos]
        _ ≤ |z| + 1 * M := by gcongr
        _ = |z| + M := by ring
    exact mul_le_mul hs_inv hnum (abs_nonneg _) hB.le
  have hexp : Real.exp (-ouW t x z ^ 2 / 2) ≤ Real.exp (M ^ 2 / 2) * Real.exp (-z ^ 2 / 4) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : (z - ouA t * x) ^ 2 ≤ ouW t x z ^ 2 := by
      unfold ouW
      rw [div_pow]
      have hsq : ouS t ^ 2 ≤ 1 := by nlinarith [ouS_pos ht_pos, ouS_le_one t]
      exact (le_div_iff₀ (sq_pos_of_pos (ouS_pos ht_pos))).mpr
        (by nlinarith [sq_nonneg (z - ouA t * x)])
    have h2 : (ouA t * x) ^ 2 ≤ M ^ 2 := by
      have hax : |ouA t * x| ≤ M := by
        rw [abs_mul, abs_of_pos ha_pos]
        calc ouA t * |x| ≤ 1 * M := mul_le_mul ha_le hx (abs_nonneg _) zero_le_one
          _ = M := one_mul M
      calc (ouA t * x) ^ 2 = |ouA t * x| ^ 2 := (sq_abs _).symm
        _ ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hax 2
    have h3 : z ^ 2 / 2 - (ouA t * x) ^ 2 ≤ (z - ouA t * x) ^ 2 := by
      nlinarith [sq_nonneg (z - 2 * (ouA t * x))]
    linarith
  have hphi_le : phi (ouW t x z) ≤ Real.exp (M ^ 2 / 2) * Real.exp (-z ^ 2 / 4) := by
    rw [phi_eq]
    have hpi : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
      apply inv_le_one_of_one_le₀
      rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ouW t x z ^ 2 / 2)
        ≤ 1 * (Real.exp (M ^ 2 / 2) * Real.exp (-z ^ 2 / 4)) :=
          mul_le_mul hpi hexp (Real.exp_pos _).le zero_le_one
      _ = Real.exp (M ^ 2 / 2) * Real.exp (-z ^ 2 / 4) := one_mul _
  refine ⟨mul_nonneg (inv_nonneg.mpr (ouS_pos ht_pos).le) (phi_nonneg _), ?_, hW, hR⟩
  unfold k1
  calc (ouS t)⁻¹ * phi (ouW t x z)
      ≤ (ouS t0)⁻¹ * (Real.exp (M ^ 2 / 2) * Real.exp (-z ^ 2 / 4)) :=
        mul_le_mul hs_inv hphi_le (phi_nonneg _) hB.le
    _ = (ouS t0)⁻¹ * Real.exp (M ^ 2 / 2) * Real.exp (-z ^ 2 / 4) := by ring

/-- Uniform 1D domination bound on k1 and its derivatives for t ∈ [t0, t1], |x| ≤ M. -/
lemma k1_dom_bound {t0 t1 M : ℝ} (ht0 : 0 < t0) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x z : ℝ, t ∈ Set.Icc t0 t1 → |x| ≤ M →
      |k1 t x z| ≤ C * (1 + |z| ^ 3) * Real.exp (-z ^ 2 / 4) ∧
      |k1_x t x z| ≤ C * (1 + |z| ^ 3) * Real.exp (-z ^ 2 / 4) ∧
      |k1_xx t x z| ≤ C * (1 + |z| ^ 3) * Real.exp (-z ^ 2 / 4) ∧
      |k1_xxx t x z| ≤ C * (1 + |z| ^ 3) * Real.exp (-z ^ 2 / 4) ∧
      |k1_t t x z| ≤ C * (1 + |z| ^ 3) * Real.exp (-z ^ 2 / 4) ∧
      |k1_tx t x z| ≤ C * (1 + |z| ^ 3) * Real.exp (-z ^ 2 / 4) := by
  let B := max 1 (ouS t0)⁻¹
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB0 : 0 ≤ B := by linarith
  let P := B * (1 + M)
  have hP1 : 1 ≤ P := by nlinarith
  let K0 := (ouS t0)⁻¹ * Real.exp (M ^ 2 / 2)
  have hK0 : 0 ≤ K0 := mul_nonneg (inv_nonneg.mpr (ouS_pos ht0).le) (Real.exp_pos _).le
  let C1 := 14 * B ^ 3 * P ^ 3 * K0
  have hC1 : 0 ≤ C1 := by positivity
  let C := (2 + M) * C1
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun t x z ht hx => ?_⟩
  obtain ⟨hk0, hk_le, hW_le, hR_le⟩ := k1_basic_bound ht0 (z := z) ht hx
  have ht_pos : 0 < t := lt_of_lt_of_le ht0 ht.1
  have hR0 : 0 ≤ ouR t := div_nonneg (ouA_pos t).le (ouS_pos ht_pos).le
  have hRB : ouR t ≤ B := le_trans hR_le (le_max_right _ _)
  have hz : 0 ≤ |z| := abs_nonneg z
  have hz3_pos : 1 ≤ 1 + |z| ^ 3 := by linarith [pow_nonneg hz 3]
  have h1z : 1 + |z| ≤ 2 * (1 + |z| ^ 3) := by
    by_cases h : |z| ≤ 1
    · linarith [pow_nonneg hz 3]
    · have h1 : 1 < |z| := lt_of_not_ge h
      have h2 : |z| ≤ |z| ^ 3 := by
        calc |z| = |z| * 1 := (mul_one _).symm
          _ ≤ |z| * (|z| * |z|) := mul_le_mul_of_nonneg_left (by nlinarith) hz
          _ = |z| ^ 3 := by ring
      linarith
  have h1z2 : (1 + |z|) ^ 2 ≤ 4 * (1 + |z| ^ 3) := by
    by_cases h : |z| ≤ 1
    · nlinarith [pow_nonneg hz 3]
    · have h1 : 1 < |z| := lt_of_not_ge h
      have h2 : |z| ^ 2 ≤ |z| ^ 3 := by
        calc |z| ^ 2 = |z| ^ 2 * 1 := (mul_one _).symm
          _ ≤ |z| ^ 2 * |z| := mul_le_mul_of_nonneg_left h1.le (sq_nonneg _)
          _ = |z| ^ 3 := by ring
      nlinarith
  have h1z3 : (1 + |z|) ^ 3 ≤ 8 * (1 + |z| ^ 3) := by
    have hsq : 0 ≤ (|z| - 1) ^ 2 * (|z| + 1) := by positivity
    have h3 : 0 ≤ |z| ^ 3 := by positivity
    linarith [show (1 + |z|) ^ 3 = 1 + |z| ^ 3 + 3 * |z| * (|z| + 1) by ring]
  have hW_poly : |ouW t x z| ≤ P * (1 + |z|) := by
    have h1 : |z| + M ≤ (1 + M) * (1 + |z|) := by nlinarith
    calc |ouW t x z| ≤ (ouS t0)⁻¹ * (|z| + M) := hW_le
      _ ≤ B * (|z| + M) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
      _ ≤ B * ((1 + M) * (1 + |z|)) := mul_le_mul_of_nonneg_left h1 hB0
      _ = P * (1 + |z|) := by unfold P; ring
  have hW1 : |ouW t x z| ≤ 2 * P * (1 + |z| ^ 3) := by
    calc |ouW t x z| ≤ P * (1 + |z|) := hW_poly
      _ ≤ P * (2 * (1 + |z| ^ 3)) := mul_le_mul_of_nonneg_left h1z (by linarith)
      _ = 2 * P * (1 + |z| ^ 3) := by ring
  have hW2 : |ouW t x z ^ 2 - 1| ≤ 5 * P ^ 2 * (1 + |z| ^ 3) := by
    have hsq : ouW t x z ^ 2 ≤ 4 * P ^ 2 * (1 + |z| ^ 3) := by
      calc ouW t x z ^ 2 = |ouW t x z| ^ 2 := (sq_abs _).symm
        _ ≤ (P * (1 + |z|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hW_poly 2
        _ = P ^ 2 * (1 + |z|) ^ 2 := mul_pow _ _ 2
        _ ≤ P ^ 2 * (4 * (1 + |z| ^ 3)) := mul_le_mul_of_nonneg_left h1z2 (sq_nonneg _)
        _ = 4 * P ^ 2 * (1 + |z| ^ 3) := by ring
    have h1 : (1 : ℝ) ≤ P ^ 2 * (1 + |z| ^ 3) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) hz3_pos
    calc |ouW t x z ^ 2 - 1| ≤ |ouW t x z ^ 2| + |1| := abs_sub _ _
      _ = ouW t x z ^ 2 + 1 := by rw [abs_of_nonneg (sq_nonneg _), abs_one]
      _ ≤ 5 * P ^ 2 * (1 + |z| ^ 3) := by linarith
  have hP13 : P ≤ P ^ 3 := by
    calc P = P * 1 := (mul_one P).symm
      _ ≤ P * P ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hP1) (by linarith)
      _ = P ^ 3 := by ring
  have hW3 : |ouW t x z ^ 3 - 3 * ouW t x z| ≤ 14 * P ^ 3 * (1 + |z| ^ 3) := by
    have hcu : |ouW t x z| ^ 3 ≤ 8 * P ^ 3 * (1 + |z| ^ 3) := by
      calc |ouW t x z| ^ 3 ≤ (P * (1 + |z|)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hW_poly 3
        _ = P ^ 3 * (1 + |z|) ^ 3 := mul_pow _ _ 3
        _ ≤ P ^ 3 * (8 * (1 + |z| ^ 3)) := mul_le_mul_of_nonneg_left h1z3 (by positivity)
        _ = 8 * P ^ 3 * (1 + |z| ^ 3) := by ring
    have hmul : 6 * P * (1 + |z| ^ 3) ≤ 6 * P ^ 3 * (1 + |z| ^ 3) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc |ouW t x z ^ 3 - 3 * ouW t x z|
        ≤ |ouW t x z ^ 3| + |3 * ouW t x z| := abs_sub _ _
      _ = |ouW t x z| ^ 3 + 3 * |ouW t x z| := by
          rw [abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ 8 * P ^ 3 * (1 + |z| ^ 3) + 3 * (2 * P * (1 + |z| ^ 3)) := by linarith
      _ ≤ 14 * P ^ 3 * (1 + |z| ^ 3) := by linarith
  have hB13 : B ≤ B ^ 3 := by
    calc B = B * 1 := (mul_one B).symm
      _ ≤ B * B ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hB1) hB0
      _ = B ^ 3 := by ring
  have hB23 : B ^ 2 ≤ B ^ 3 := by
    calc B ^ 2 = B ^ 2 * 1 := (mul_one _).symm
      _ ≤ B ^ 2 * B := mul_le_mul_of_nonneg_left hB1 (sq_nonneg _)
      _ = B ^ 3 := by ring
  have hP23 : P ^ 2 ≤ P ^ 3 := by
    calc P ^ 2 = P ^ 2 * 1 := (mul_one _).symm
      _ ≤ P ^ 2 * P := mul_le_mul_of_nonneg_left hP1 (sq_nonneg _)
      _ = P ^ 3 := by ring
  have h1BP : 1 ≤ B ^ 3 * P ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB1) (one_le_pow₀ hP1)
  have hBP1 : B * P ≤ B ^ 3 * P ^ 3 := mul_le_mul hB13 hP13 (by linarith) (by positivity)
  have hBP2 : B ^ 2 * P ^ 2 ≤ B ^ 3 * P ^ 3 := mul_le_mul hB23 hP23 (by positivity) (by positivity)
  have hC1_le_C : C1 ≤ C := by
    unfold C
    calc C1 = 1 * C1 := (one_mul C1).symm
      _ ≤ (2 + M) * C1 := mul_le_mul_of_nonneg_right (by linarith) hC1
  have hscale1 : ∀ u : ℝ, 0 ≤ u → u ≤ 14 * B ^ 3 * P ^ 3 * (1 + |z| ^ 3) →
      u * k1 t x z ≤ C1 * (1 + |z| ^ 3) * Real.exp (-z ^ 2 / 4) := by
    intro u hu0 hu
    calc u * k1 t x z
        ≤ (14 * B ^ 3 * P ^ 3 * (1 + |z| ^ 3)) * (K0 * Real.exp (-z ^ 2 / 4)) :=
          mul_le_mul hu hk_le hk0 (by positivity)
      _ = C1 * (1 + |z| ^ 3) * Real.exp (-z ^ 2 / 4) := by unfold C1; ring
  have h0' : |k1 t x z| ≤ C1 * (1 + |z| ^ 3) * Real.exp (-z ^ 2 / 4) := by
    rw [abs_of_nonneg hk0]
    have h1u : (1 : ℝ) ≤ 14 * B ^ 3 * P ^ 3 * (1 + |z| ^ 3) :=
      one_le_mul_of_one_le_of_one_le (by linarith) hz3_pos
    simpa using hscale1 1 zero_le_one h1u
  have h1' : |k1_x t x z| ≤ C1 * (1 + |z| ^ 3) * Real.exp (-z ^ 2 / 4) := by
    unfold k1_x
    rw [abs_mul, abs_mul, abs_of_nonneg hR0, abs_of_nonneg hk0]
    refine hscale1 _ (by positivity) ?_
    calc ouR t * |ouW t x z| ≤ B * (2 * P * (1 + |z| ^ 3)) :=
          mul_le_mul hRB hW1 (abs_nonneg _) hB0
      _ = 2 * (B * P) * (1 + |z| ^ 3) := by ring
      _ ≤ 14 * B ^ 3 * P ^ 3 * (1 + |z| ^ 3) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2' : |k1_xx t x z| ≤ C1 * (1 + |z| ^ 3) * Real.exp (-z ^ 2 / 4) := by
    unfold k1_xx
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hk0]
    refine hscale1 _ (by positivity) ?_
    calc ouR t ^ 2 * |ouW t x z ^ 2 - 1| ≤ B ^ 2 * (5 * P ^ 2 * (1 + |z| ^ 3)) :=
          mul_le_mul (pow_le_pow_left₀ hR0 hRB 2) hW2 (abs_nonneg _) (sq_nonneg _)
      _ = 5 * (B ^ 2 * P ^ 2) * (1 + |z| ^ 3) := by ring
      _ ≤ 14 * B ^ 3 * P ^ 3 * (1 + |z| ^ 3) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h3' : |k1_xxx t x z| ≤ C1 * (1 + |z| ^ 3) * Real.exp (-z ^ 2 / 4) := by
    unfold k1_xxx
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hR0 3), abs_of_nonneg hk0]
    refine hscale1 _ (by positivity) ?_
    calc ouR t ^ 3 * |ouW t x z ^ 3 - 3 * ouW t x z| ≤ B ^ 3 * (14 * P ^ 3 * (1 + |z| ^ 3)) :=
          mul_le_mul (pow_le_pow_left₀ hR0 hRB 3) hW3 (abs_nonneg _) (by positivity)
      _ = 14 * B ^ 3 * P ^ 3 * (1 + |z| ^ 3) := by ring
  let Wz := (1 + |z| ^ 3) * Real.exp (-z ^ 2 / 4)
  have hWz : 0 ≤ Wz := by positivity
  have hC1W : C1 * Wz ≤ C * Wz := mul_le_mul_of_nonneg_right hC1_le_C hWz
  have hbt : |k1_t t x z| ≤ C * Wz := by
    unfold k1_t
    have htri : |k1_xx t x z - x * k1_x t x z| ≤ |k1_xx t x z| + M * |k1_x t x z| := by
      calc |k1_xx t x z - x * k1_x t x z|
          ≤ |k1_xx t x z| + |x * k1_x t x z| := abs_sub _ _
        _ = |k1_xx t x z| + |x| * |k1_x t x z| := by rw [abs_mul]
        _ ≤ |k1_xx t x z| + M * |k1_x t x z| := by gcongr
    have hsum : |k1_xx t x z| + M * |k1_x t x z| ≤ (1 + M) * (C1 * Wz) := by
      have hm : M * |k1_x t x z| ≤ M * (C1 * Wz) :=
        mul_le_mul_of_nonneg_left (by simpa only [Wz, mul_assoc] using h1') hM
      have h2'' : |k1_xx t x z| ≤ C1 * Wz := by simpa only [Wz, mul_assoc] using h2'
      linarith
    have hle : (1 + M) * (C1 * Wz) ≤ C * Wz := by
      have : (1 + M) * (C1 * Wz) = (1 + M) * C1 * Wz := by ring
      rw [this]; unfold C
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hC1) hWz
    exact le_trans (le_trans htri hsum) hle
  have hbtx : |k1_tx t x z| ≤ C * Wz := by
    unfold k1_tx
    have htri : |k1_xxx t x z - x * k1_xx t x z - k1_x t x z| ≤
        |k1_xxx t x z| + M * |k1_xx t x z| + |k1_x t x z| := by
      calc |k1_xxx t x z - x * k1_xx t x z - k1_x t x z|
          ≤ |k1_xxx t x z - x * k1_xx t x z| + |k1_x t x z| := abs_sub _ _
        _ ≤ |k1_xxx t x z| + |x * k1_xx t x z| + |k1_x t x z| := by
            linarith [abs_sub (k1_xxx t x z) (x * k1_xx t x z)]
        _ = |k1_xxx t x z| + |x| * |k1_xx t x z| + |k1_x t x z| := by rw [abs_mul]
        _ ≤ |k1_xxx t x z| + M * |k1_xx t x z| + |k1_x t x z| := by gcongr
    have h1'' : |k1_x t x z| ≤ C1 * Wz := by simpa only [Wz, mul_assoc] using h1'
    have h2'' : |k1_xx t x z| ≤ C1 * Wz := by simpa only [Wz, mul_assoc] using h2'
    have h3'' : |k1_xxx t x z| ≤ C1 * Wz := by simpa only [Wz, mul_assoc] using h3'
    have hm : M * |k1_xx t x z| ≤ M * (C1 * Wz) := mul_le_mul_of_nonneg_left h2'' hM
    have hsum : |k1_xxx t x z| + M * |k1_xx t x z| + |k1_x t x z| ≤ (2 + M) * (C1 * Wz) := by
      linarith
    have heq : (2 + M) * (C1 * Wz) = C * Wz := by unfold C; ring
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans h0' (by simpa only [Wz, mul_assoc] using hC1W)
  · exact le_trans h1' (by simpa only [Wz, mul_assoc] using hC1W)
  · exact le_trans h2' (by simpa only [Wz, mul_assoc] using hC1W)
  · exact le_trans h3' (by simpa only [Wz, mul_assoc] using hC1W)
  · simpa only [Wz, mul_assoc] using hbt
  · simpa only [Wz, mul_assoc] using hbtx

/-! #### Multi-dimensional Ornstein-Uhlenbeck kernel, PDE, and Bobkov inequality -/

noncomputable def ouK {n : ℕ} (t : ℝ) (x z : PiSpace n) : ℝ :=
  ∏ j : Fin (n + 1), k1 t (x j) (z j)

noncomputable def ouK_x {n : ℕ} (t : ℝ) (x z : PiSpace n) (i : Fin (n + 1)) : ℝ :=
  k1_x t (x i) (z i) * ∏ j ∈ Finset.univ.erase i, k1 t (x j) (z j)

noncomputable def ouK_xx {n : ℕ} (t : ℝ) (x z : PiSpace n) (i j : Fin (n + 1)) : ℝ :=
  if i = j then
    k1_xx t (x i) (z i) * ∏ l ∈ Finset.univ.erase i, k1 t (x l) (z l)
  else
    k1_x t (x i) (z i) * k1_x t (x j) (z j) *
      ∏ l ∈ (Finset.univ.erase i).erase j, k1 t (x l) (z l)

noncomputable def ouK_xxx_diag {n : ℕ} (t : ℝ) (x z : PiSpace n) (i j : Fin (n + 1)) : ℝ :=
  if i = j then
    k1_xxx t (x i) (z i) * ∏ l ∈ Finset.univ.erase i, k1 t (x l) (z l)
  else
    k1_x t (x i) (z i) * k1_xx t (x j) (z j) *
      ∏ l ∈ (Finset.univ.erase i).erase j, k1 t (x l) (z l)

noncomputable def ouK_t {n : ℕ} (t : ℝ) (x z : PiSpace n) : ℝ :=
  ∑ j : Fin (n + 1), k1_t t (x j) (z j) * ∏ l ∈ Finset.univ.erase j, k1 t (x l) (z l)

noncomputable def ouK_tx {n : ℕ} (t : ℝ) (x z : PiSpace n) (i : Fin (n + 1)) : ℝ :=
  k1_tx t (x i) (z i) * ∏ l ∈ Finset.univ.erase i, k1 t (x l) (z l) +
    k1_x t (x i) (z i) *
      ∑ j ∈ Finset.univ.erase i,
        k1_t t (x j) (z j) * ∏ l ∈ (Finset.univ.erase i).erase j, k1 t (x l) (z l)

lemma ouK_t_eq_pde {n : ℕ} (t : ℝ) (x z : PiSpace n) :
    ouK_t t x z = ∑ j : Fin (n + 1), (ouK_xx t x z j j - x j * ouK_x t x z j) := by
  unfold ouK_t ouK_xx ouK_x k1_t
  congr 1; ext j; simp; ring

lemma ouK_tx_eq_pde {n : ℕ} (t : ℝ) (x z : PiSpace n) (i : Fin (n + 1)) :
    ouK_tx t x z i =
      (∑ j : Fin (n + 1), (ouK_xxx_diag t x z i j - x j * ouK_xx t x z i j)) -
        ouK_x t x z i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  unfold ouK_tx ouK_xxx_diag ouK_xx ouK_x k1_tx k1_t
  simp only [↓reduceIte]
  rw [Finset.mul_sum]
  have hsum :
      ∑ j ∈ Finset.univ.erase i,
        ((if i = j then k1_xxx t (x i) (z i) * ∏ l ∈ Finset.univ.erase i, k1 t (x l) (z l)
          else k1_x t (x i) (z i) * k1_xx t (x j) (z j) *
            ∏ l ∈ (Finset.univ.erase i).erase j, k1 t (x l) (z l)) -
          x j *
            if i = j then k1_xx t (x i) (z i) * ∏ l ∈ Finset.univ.erase i, k1 t (x l) (z l)
            else k1_x t (x i) (z i) * k1_x t (x j) (z j) *
              ∏ l ∈ (Finset.univ.erase i).erase j, k1 t (x l) (z l)) =
      ∑ j ∈ Finset.univ.erase i,
        k1_x t (x i) (z i) *
          ((k1_xx t (x j) (z j) - x j * k1_x t (x j) (z j)) *
            ∏ l ∈ (Finset.univ.erase i).erase j, k1 t (x l) (z l)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp only [hne, ↓reduceIte]
    ring
  rw [hsum]
  ring

lemma ouK_x_eq_mul {n : ℕ} (t : ℝ) (x z : PiSpace n) (i : Fin (n + 1)) :
    ouK_x t x z i = ouR t * ouW t (x i) (z i) * ouK t x z := by
  unfold ouK_x k1_x ouK
  rw [← Finset.mul_prod_erase Finset.univ (fun l => k1 t (x l) (z l)) (Finset.mem_univ i)]
  ring

lemma ouK_xx_eq_mul {n : ℕ} (t : ℝ) (x z : PiSpace n) (i j : Fin (n + 1)) :
    ouK_xx t x z i j =
      (if i = j then ouR t ^ 2 * (ouW t (x i) (z i) ^ 2 - 1)
       else ouR t ^ 2 * ouW t (x i) (z i) * ouW t (x j) (z j)) * ouK t x z := by
  unfold ouK_xx ouK
  split_ifs with h
  · unfold k1_xx
    rw [← Finset.mul_prod_erase Finset.univ (fun l => k1 t (x l) (z l)) (Finset.mem_univ i)]
    ring
  · unfold k1_x
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun l => k1 t (x l) (z l)) (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun l => k1 t (x l) (z l)) hj]
    ring

lemma ouK_xxx_diag_eq_mul {n : ℕ} (t : ℝ) (x z : PiSpace n) (i j : Fin (n + 1)) :
    ouK_xxx_diag t x z i j =
      (if i = j then ouR t ^ 3 * (ouW t (x i) (z i) ^ 3 - 3 * ouW t (x i) (z i))
       else ouR t ^ 3 * ouW t (x i) (z i) * (ouW t (x j) (z j) ^ 2 - 1)) * ouK t x z := by
  unfold ouK_xxx_diag ouK
  split_ifs with h
  · unfold k1_xxx
    rw [← Finset.mul_prod_erase Finset.univ (fun l => k1 t (x l) (z l)) (Finset.mem_univ i)]
    ring
  · unfold k1_x k1_xx
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun l => k1 t (x l) (z l)) (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun l => k1 t (x l) (z l)) hj]
    ring

lemma hasDerivAt_ouK_x {n : ℕ} (t : ℝ) (x z : PiSpace n) (i : Fin (n + 1)) :
    HasDerivAt (fun ξ => ouK t (Function.update x i ξ) z) (ouK_x t x z i) (x i) := by
  have heq : (fun ξ => ouK t (Function.update x i ξ) z) =
      fun ξ => k1 t ξ (z i) * ∏ j ∈ Finset.univ.erase i, k1 t (x j) (z j) := by
    ext ξ
    unfold ouK
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [heq]
  exact (hasDerivAt_k1_x t (x i) (z i)).mul_const _

lemma hasDerivAt_ouK_xx {n : ℕ} (t : ℝ) (x z : PiSpace n) (i j : Fin (n + 1)) :
    HasDerivAt (fun ξ => ouK_x t (Function.update x j ξ) z i) (ouK_xx t x z i j) (x j) := by
  by_cases h : i = j
  · subst h
    have heq : (fun ξ => ouK_x t (Function.update x i ξ) z i) =
        fun ξ => k1_x t ξ (z i) * ∏ l ∈ Finset.univ.erase i, k1 t (x l) (z l) := by
      ext ξ
      unfold ouK_x
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun l hl => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [heq]
    unfold ouK_xx
    simp only [↓reduceIte]
    exact (hasDerivAt_k1_xx t (x i) (z i)).mul_const _
  · have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ j⟩
    have heq : (fun ξ => ouK_x t (Function.update x j ξ) z i) =
        fun ξ => k1_x t (x i) (z i) *
          (k1 t ξ (z j) * ∏ l ∈ (Finset.univ.erase i).erase j, k1 t (x l) (z l)) := by
      ext ξ
      unfold ouK_x
      rw [Function.update_of_ne h]
      congr 1
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun l hl => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [heq]
    unfold ouK_xx
    simp only [h, ↓reduceIte]
    have hd := ((hasDerivAt_k1_x t (x j) (z j)).mul_const
      (∏ l ∈ (Finset.univ.erase i).erase j, k1 t (x l) (z l))).const_mul (k1_x t (x i) (z i))
    have hval : k1_x t (x i) (z i) *
        (k1_x t (x j) (z j) * ∏ l ∈ (Finset.univ.erase i).erase j, k1 t (x l) (z l)) =
        k1_x t (x i) (z i) * k1_x t (x j) (z j) *
        ∏ l ∈ (Finset.univ.erase i).erase j, k1 t (x l) (z l) := by ring
    rwa [hval] at hd

lemma hasDerivAt_ouK_xxx_diag {n : ℕ} (t : ℝ) (x z : PiSpace n) (i j : Fin (n + 1)) :
    HasDerivAt (fun ξ => ouK_xx t (Function.update x j ξ) z i j)
      (ouK_xxx_diag t x z i j) (x j) := by
  by_cases h : i = j
  · subst h
    have heq : (fun ξ => ouK_xx t (Function.update x i ξ) z i i) =
        fun ξ => k1_xx t ξ (z i) * ∏ l ∈ Finset.univ.erase i, k1 t (x l) (z l) := by
      ext ξ
      unfold ouK_xx
      simp only [↓reduceIte, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun l hl => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [heq]
    unfold ouK_xxx_diag
    simp only [↓reduceIte]
    exact (hasDerivAt_k1_xxx t (x i) (z i)).mul_const _
  · have heq : (fun ξ => ouK_xx t (Function.update x j ξ) z i j) =
        fun ξ => k1_x t (x i) (z i) * k1_x t ξ (z j) *
          ∏ l ∈ (Finset.univ.erase i).erase j, k1 t (x l) (z l) := by
      ext ξ
      unfold ouK_xx
      simp only [h, ↓reduceIte, Function.update_of_ne h, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun l hl => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [heq]
    unfold ouK_xxx_diag
    simp only [h, ↓reduceIte]
    exact ((hasDerivAt_k1_xx t (x j) (z j)).const_mul (k1_x t (x i) (z i))).mul_const _

lemma hasDerivAt_ouK_t {n : ℕ} {t : ℝ} (ht : 0 < t) (x z : PiSpace n) :
    HasDerivAt (fun τ => ouK τ x z) (ouK_t t x z) t := by
  unfold ouK ouK_t
  have h0 := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin (n + 1))))
    (f := fun j τ => k1 τ (x j) (z j)) (f' := fun j => k1_t t (x j) (z j))
    (fun j _ => hasDerivAt_k1_t ht (x j) (z j))
  have hfn : (∏ j : Fin (n + 1), fun τ => k1 τ (x j) (z j)) =
      fun τ => ∏ j : Fin (n + 1), k1 τ (x j) (z j) := by
    ext τ; simp [Finset.prod_apply]
  rw [hfn] at h0
  have heq : (∑ j : Fin (n + 1), (∏ l ∈ Finset.univ.erase j, k1 t (x l) (z l)) • k1_t t (x j) (z j)) =
      ∑ j : Fin (n + 1), k1_t t (x j) (z j) * ∏ l ∈ Finset.univ.erase j, k1 t (x l) (z l) :=
    Finset.sum_congr rfl fun j _ => by rw [smul_eq_mul, mul_comm]
  rwa [heq] at h0

lemma hasDerivAt_ouK_tx {n : ℕ} {t : ℝ} (ht : 0 < t) (x z : PiSpace n) (i : Fin (n + 1)) :
    HasDerivAt (fun τ => ouK_x τ x z i) (ouK_tx t x z i) t := by
  unfold ouK_x ouK_tx
  have hprod0 := HasDerivAt.finsetProd (u := Finset.univ.erase i)
    (f := fun j τ => k1 τ (x j) (z j)) (f' := fun j => k1_t t (x j) (z j))
    (fun j _ => hasDerivAt_k1_t ht (x j) (z j))
  have hfn : (∏ j ∈ Finset.univ.erase i, fun τ => k1 τ (x j) (z j)) =
      fun τ => ∏ j ∈ Finset.univ.erase i, k1 τ (x j) (z j) := by
    ext τ; simp [Finset.prod_apply]
  rw [hfn] at hprod0
  have heq : (∑ j ∈ Finset.univ.erase i,
      (∏ l ∈ (Finset.univ.erase i).erase j, k1 t (x l) (z l)) • k1_t t (x j) (z j)) =
      ∑ j ∈ Finset.univ.erase i,
        k1_t t (x j) (z j) * ∏ l ∈ (Finset.univ.erase i).erase j, k1 t (x l) (z l) :=
    Finset.sum_congr rfl fun j _ => by rw [smul_eq_mul, mul_comm]
  rw [heq] at hprod0
  exact (hasDerivAt_k1_tx ht (x i) (z i)).mul hprod0

noncomputable def domZ {n : ℕ} (z : PiSpace n) : ℝ :=
  ∏ l : Fin (n + 1), (1 + |z l| ^ 3) * Real.exp (-(z l) ^ 2 / 4)

lemma domZ_nonneg {n : ℕ} (z : PiSpace n) : 0 ≤ domZ z :=
  Finset.prod_nonneg fun l _ => by positivity

lemma integrable_domZ (n : ℕ) : Integrable (domZ (n := n)) volume := by
  have h1 : Integrable (fun u : ℝ => (1 + |u| ^ 3) * Real.exp (-u ^ 2 / 4)) volume := by
    have ha : Integrable (fun u : ℝ => Real.exp (-(1 / 4) * u ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by norm_num)
    have hb : Integrable (fun u : ℝ => |u| ^ 3 * Real.exp (-(1 / 4) * u ^ 2)) volume :=
      integrable_abs_pow_mul_exp_neg_sq 3 (by norm_num)
    have heq : (fun u : ℝ => (1 + |u| ^ 3) * Real.exp (-u ^ 2 / 4)) =
        fun u => Real.exp (-(1 / 4) * u ^ 2) + |u| ^ 3 * Real.exp (-(1 / 4) * u ^ 2) := by
      ext u; ring_nf
    rw [heq]
    exact ha.add hb
  exact Integrable.fintype_prod (f := fun (_ : Fin (n + 1)) (u : ℝ) =>
    (1 + |u| ^ 3) * Real.exp (-u ^ 2 / 4)) (fun _ => h1)

lemma ouK_dom_bound {n : ℕ} {t0 t1 M : ℝ} (ht0 : 0 < t0) (hM : 0 ≤ M) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, ∀ x z : PiSpace n, t ∈ Set.Icc t0 t1 → (∀ l, |x l| ≤ M) →
      |ouK t x z| ≤ D * domZ z ∧
      (∀ i, |ouK_x t x z i| ≤ D * domZ z) ∧
      (∀ i j, |ouK_xx t x z i j| ≤ D * domZ z) ∧
      (∀ i j, |ouK_xxx_diag t x z i j| ≤ D * domZ z) ∧
      |ouK_t t x z| ≤ D * domZ z ∧
      (∀ i, |ouK_tx t x z i| ≤ D * domZ z) := by
  obtain ⟨C, hC0, hC⟩ := k1_dom_bound ht0 hM
  let D := ((n + 1 : ℕ) : ℝ) * C ^ (n + 1)
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D, hD0, fun t x z ht hx => ?_⟩
  let w : Fin (n + 1) → ℝ := fun l => (1 + |z l| ^ 3) * Real.exp (-(z l) ^ 2 / 4)
  have hw0 : ∀ l, 0 ≤ w l := fun l => by positivity
  have hcard : (Finset.univ : Finset (Fin (n + 1))).card = n + 1 := Fintype.card_fin (n + 1)
  have hprod_le : ∀ (f : Fin (n + 1) → ℝ), (∀ l, |f l| ≤ C * w l) →
      |∏ l, f l| ≤ C ^ (n + 1) * domZ z := by
    intro f hf
    rw [Finset.abs_prod]
    calc ∏ l, |f l| ≤ ∏ l, (C * w l) :=
          Finset.prod_le_prod (fun l _ => abs_nonneg _) (fun l _ => hf l)
      _ = C ^ (n + 1) * domZ z := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]; rfl
  have hC1 : C ^ (n + 1) * domZ z ≤ D * domZ z := by
    unfold D
    have hge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hnn : 0 ≤ C ^ (n + 1) * domZ z := mul_nonneg (pow_nonneg hC0 _) (domZ_nonneg z)
    calc C ^ (n + 1) * domZ z = 1 * (C ^ (n + 1) * domZ z) := (one_mul _).symm
      _ ≤ ((n + 1 : ℕ) : ℝ) * (C ^ (n + 1) * domZ z) := mul_le_mul_of_nonneg_right hge hnn
      _ = ((n + 1 : ℕ) : ℝ) * C ^ (n + 1) * domZ z := by ring
  have hk_all : ∀ l, |k1 t (x l) (z l)| ≤ C * w l ∧ |k1_x t (x l) (z l)| ≤ C * w l ∧
      |k1_xx t (x l) (z l)| ≤ C * w l ∧ |k1_xxx t (x l) (z l)| ≤ C * w l ∧
      |k1_t t (x l) (z l)| ≤ C * w l ∧ |k1_tx t (x l) (z l)| ≤ C * w l := by
    intro l
    have h := hC t (x l) (z l) ht (hx l)
    simpa only [w, mul_assoc] using h
  have h0 : |ouK t x z| ≤ D * domZ z :=
    le_trans (hprod_le _ fun l => (hk_all l).1) hC1
  have h1 : ∀ i, |ouK_x t x z i| ≤ D * domZ z := by
    intro i
    have heq : ouK_x t x z i = ∏ l, (if l = i then k1_x t (x l) (z l) else k1 t (x l) (z l)) := by
      unfold ouK_x
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun l hl => by simp [Finset.ne_of_mem_erase hl]
    rw [heq]
    refine le_trans (hprod_le _ fun l => ?_) hC1
    split_ifs
    · exact (hk_all l).2.1
    · exact (hk_all l).1
  have h2 : ∀ i j, |ouK_xx t x z i j| ≤ D * domZ z := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have heq : ouK_xx t x z i i =
          ∏ l, (if l = i then k1_xx t (x l) (z l) else k1 t (x l) (z l)) := by
        unfold ouK_xx
        simp only [↓reduceIte]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun l hl => by simp [Finset.ne_of_mem_erase hl]
      rw [heq]
      refine le_trans (hprod_le _ fun l => ?_) hC1
      split_ifs
      · exact (hk_all l).2.2.1
      · exact (hk_all l).1
    · have heq : ouK_xx t x z i j =
          ∏ l, (if l = i ∨ l = j then k1_x t (x l) (z l) else k1 t (x l) (z l)) := by
        unfold ouK_xx
        simp only [hij, ↓reduceIte]
        have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj]
        simp only [true_or, or_true, ↓reduceIte]
        rw [← mul_assoc]
        congr 1
        refine Finset.prod_congr rfl fun l hl => ?_
        have hlj : l ≠ j := Finset.ne_of_mem_erase hl
        have hli : l ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
        simp [hli, hlj]
      rw [heq]
      refine le_trans (hprod_le _ fun l => ?_) hC1
      split_ifs
      · exact (hk_all l).2.1
      · exact (hk_all l).1
  have h3 : ∀ i j, |ouK_xxx_diag t x z i j| ≤ D * domZ z := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have heq : ouK_xxx_diag t x z i i =
          ∏ l, (if l = i then k1_xxx t (x l) (z l) else k1 t (x l) (z l)) := by
        unfold ouK_xxx_diag
        simp only [↓reduceIte]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun l hl => by simp [Finset.ne_of_mem_erase hl]
      rw [heq]
      refine le_trans (hprod_le _ fun l => ?_) hC1
      split_ifs
      · exact (hk_all l).2.2.2.1
      · exact (hk_all l).1
    · have heq : ouK_xxx_diag t x z i j =
          ∏ l, (if l = i then k1_x t (x l) (z l) else
                if l = j then k1_xx t (x l) (z l) else k1 t (x l) (z l)) := by
        unfold ouK_xxx_diag
        simp only [hij, ↓reduceIte]
        have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj]
        simp only [↓reduceIte, Ne.symm hij]
        rw [← mul_assoc]
        congr 1
        refine Finset.prod_congr rfl fun l hl => ?_
        have hlj : l ≠ j := Finset.ne_of_mem_erase hl
        have hli : l ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
        simp [hli, hlj]
      rw [heq]
      refine le_trans (hprod_le _ fun l => ?_) hC1
      split_ifs
      · exact (hk_all l).2.1
      · exact (hk_all l).2.2.1
      · exact (hk_all l).1
  have ht_b : |ouK_t t x z| ≤ D * domZ z := by
    unfold ouK_t
    calc |∑ j, k1_t t (x j) (z j) * ∏ l ∈ Finset.univ.erase j, k1 t (x l) (z l)|
        ≤ ∑ j : Fin (n + 1),
          |k1_t t (x j) (z j) * ∏ l ∈ Finset.univ.erase j, k1 t (x l) (z l)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (n + 1), C ^ (n + 1) * domZ z := by
          refine Finset.sum_le_sum fun j _ => ?_
          have heq : k1_t t (x j) (z j) * ∏ l ∈ Finset.univ.erase j, k1 t (x l) (z l) =
              ∏ l, (if l = j then k1_t t (x l) (z l) else k1 t (x l) (z l)) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
            simp only [↓reduceIte]
            congr 1
            refine Finset.prod_congr rfl fun l hl => by simp [Finset.ne_of_mem_erase hl]
          rw [heq]
          exact hprod_le _ fun l => by split_ifs; exact (hk_all l).2.2.2.2.1; exact (hk_all l).1
      _ = D * domZ z := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; unfold D; ring
  have htx_b : ∀ i, |ouK_tx t x z i| ≤ D * domZ z := by
    intro i
    unfold ouK_tx
    rw [Finset.mul_sum]
    have hfirst : |k1_tx t (x i) (z i) * ∏ l ∈ Finset.univ.erase i, k1 t (x l) (z l)| ≤
        C ^ (n + 1) * domZ z := by
      have heq : k1_tx t (x i) (z i) * ∏ l ∈ Finset.univ.erase i, k1 t (x l) (z l) =
          ∏ l, (if l = i then k1_tx t (x l) (z l) else k1 t (x l) (z l)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun l hl => by simp [Finset.ne_of_mem_erase hl]
      rw [heq]
      exact hprod_le _ fun l => by split_ifs; exact (hk_all l).2.2.2.2.2; exact (hk_all l).1
    have hrest : |∑ j ∈ Finset.univ.erase i,
        k1_x t (x i) (z i) *
          (k1_t t (x j) (z j) * ∏ l ∈ (Finset.univ.erase i).erase j, k1 t (x l) (z l))| ≤
        ∑ _j ∈ Finset.univ.erase i, C ^ (n + 1) * domZ z := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j hj => ?_)
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have heq : k1_x t (x i) (z i) *
          (k1_t t (x j) (z j) * ∏ l ∈ (Finset.univ.erase i).erase j, k1 t (x l) (z l)) =
          ∏ l, (if l = i then k1_x t (x l) (z l) else
                if l = j then k1_t t (x l) (z l) else k1 t (x l) (z l)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj]
        simp only [↓reduceIte, hji]
        congr 2
        refine Finset.prod_congr rfl fun l hl => ?_
        have hlj : l ≠ j := Finset.ne_of_mem_erase hl
        have hli : l ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
        simp [hli, hlj]
      rw [heq]
      refine hprod_le _ fun l => ?_
      split_ifs
      · exact (hk_all l).2.1
      · exact (hk_all l).2.2.2.2.1
      · exact (hk_all l).1
    calc |k1_tx t (x i) (z i) * ∏ l ∈ Finset.univ.erase i, k1 t (x l) (z l) +
            ∑ j ∈ Finset.univ.erase i, k1_x t (x i) (z i) *
              (k1_t t (x j) (z j) * ∏ l ∈ (Finset.univ.erase i).erase j, k1 t (x l) (z l))|
        ≤ |k1_tx t (x i) (z i) * ∏ l ∈ Finset.univ.erase i, k1 t (x l) (z l)| +
          |∑ j ∈ Finset.univ.erase i, k1_x t (x i) (z i) *
            (k1_t t (x j) (z j) * ∏ l ∈ (Finset.univ.erase i).erase j, k1 t (x l) (z l))| :=
          abs_add_le _ _
      _ ≤ C ^ (n + 1) * domZ z + ∑ _j ∈ Finset.univ.erase i, C ^ (n + 1) * domZ z :=
          add_le_add hfirst hrest
      _ = ∑ _j : Fin (n + 1), C ^ (n + 1) * domZ z :=
          Finset.add_sum_erase Finset.univ (fun _ => C ^ (n + 1) * domZ z) (Finset.mem_univ i)
      _ = D * domZ z := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; unfold D; ring
  exact ⟨h0, h1, h2, h3, ht_b, htx_b⟩

/-- Change of variables from z-space (Lebesgue with OU kernel) to y-space (γPi). -/
lemma integral_ou_change_of_var {n : ℕ} {t : ℝ} (ht : 0 < t) (x : PiSpace n)
    (F : PiSpace n → ℝ) :
    ∫ z : PiSpace n, F (fun l => ouW t (x l) (z l)) * ouK t x z =
      ∫ y : PiSpace n, F y ∂(γPi n) := by
  have hs : 0 < ouS t := ouS_pos ht
  rw [integral_γPi_eq]
  let G : PiSpace n → ℝ := fun z => F (fun l => ouW t (x l) (z l)) * ouK t x z
  have h1 : ∫ y : PiSpace n, G (ouA t • x + ouS t • y) =
      ((ouS t) ^ (n + 1))⁻¹ * ∫ z : PiSpace n, G z := by
    have hsmul := MeasureTheory.Measure.integral_comp_smul_of_nonneg (E := PiSpace n) volume
      (fun u => G (ouA t • x + u)) (ouS t) (hR := hs.le)
    rw [Module.finrank_fin_fun] at hsmul
    rw [hsmul, MeasureTheory.integral_add_left_eq_self G (ouA t • x)]
    simp [smul_eq_mul]
  have hG : (fun y : PiSpace n => G (ouA t • x + ouS t • y)) =
      fun y => ((ouS t) ^ (n + 1))⁻¹ * ((∏ l, phi (y l)) * F y) := by
    ext y
    have hW : (fun l => ouW t (x l) ((ouA t • x + ouS t • y) l)) = y := by
      ext l
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ouW]
      field_simp [hs.ne']
      ring
    have hK : ouK t x (ouA t • x + ouS t • y) = ((ouS t) ^ (n + 1))⁻¹ * ∏ l, phi (y l) := by
      unfold ouK k1
      have hW' : ∀ l, ouW t (x l) ((ouA t • x + ouS t • y) l) = y l := fun l => congrFun hW l
      simp_rw [hW', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        inv_pow]
    dsimp only [G]
    rw [hW, hK]
    ring
  rw [hG, integral_const_mul] at h1
  exact mul_left_cancel₀ (inv_pos.mpr (pow_pos hs _)).ne' h1.symm

/-! #### Ornstein-Uhlenbeck semigroup derivatives, Stein identity, and Bobkov inequality -/

noncomputable def ouU {n : ℕ} (g : PiSpace n → ℝ) (t : ℝ) (x : PiSpace n) : ℝ :=
  ∫ z : PiSpace n, g z * ouK t x z

noncomputable def ouUx {n : ℕ} (g : PiSpace n → ℝ) (t : ℝ) (x : PiSpace n) (i : Fin (n + 1)) : ℝ :=
  ∫ z : PiSpace n, g z * ouK_x t x z i

noncomputable def ouUxx {n : ℕ} (g : PiSpace n → ℝ) (t : ℝ) (x : PiSpace n)
    (i j : Fin (n + 1)) : ℝ :=
  ∫ z : PiSpace n, g z * ouK_xx t x z i j

noncomputable def ouUxxx {n : ℕ} (g : PiSpace n → ℝ) (t : ℝ) (x : PiSpace n)
    (i j : Fin (n + 1)) : ℝ :=
  ∫ z : PiSpace n, g z * ouK_xxx_diag t x z i j

noncomputable def ouUt {n : ℕ} (g : PiSpace n → ℝ) (t : ℝ) (x : PiSpace n) : ℝ :=
  ∫ z : PiSpace n, g z * ouK_t t x z

noncomputable def ouUtx {n : ℕ} (g : PiSpace n → ℝ) (t : ℝ) (x : PiSpace n) (i : Fin (n + 1)) : ℝ :=
  ∫ z : PiSpace n, g z * ouK_tx t x z i

lemma integrable_γPi_coord_pow {n : ℕ} (i : Fin (n + 1)) (k : ℕ) :
    Integrable (fun y : PiSpace n => |y i| ^ k) (γPi n) := by
  rw [integrable_γPi_iff]
  have heq : (fun y : PiSpace n => (∏ l, phi (y l)) * |y i| ^ k) =
      fun y => ∏ l : Fin (n + 1), (if l = i then |y l| ^ k * phi (y l) else phi (y l)) := by
    ext y
    rw [← Finset.mul_prod_erase Finset.univ (fun l => phi (y l)) (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun l => if l = i then |y l| ^ k * phi (y l) else phi (y l)) (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : ∏ l ∈ Finset.univ.erase i, (if l = i then |y l| ^ k * phi (y l) else phi (y l)) =
        ∏ l ∈ Finset.univ.erase i, phi (y l) :=
      Finset.prod_congr rfl fun l hl => by simp [Finset.ne_of_mem_erase hl]
    rw [hrest]; ring
  rw [heq]
  refine Integrable.fintype_prod (f := fun l u => if l = i then |u| ^ k * phi u else phi u) fun l => ?_
  split_ifs
  · exact integrable_abs_pow_mul_phi k
  · exact integrable_phi

lemma integrable_γPi_coord_mul {n : ℕ} (i j : Fin (n + 1)) (a b : ℕ) :
    Integrable (fun y : PiSpace n => |y i| ^ a * |y j| ^ b) (γPi n) := by
  by_cases h : i = j
  · subst h
    have heq : (fun y : PiSpace n => |y i| ^ a * |y i| ^ b) = fun y => |y i| ^ (a + b) := by
      ext y; rw [pow_add]
    rw [heq]
    exact integrable_γPi_coord_pow i (a + b)
  · rw [integrable_γPi_iff]
    have heq : (fun y : PiSpace n => (∏ l, phi (y l)) * (|y i| ^ a * |y j| ^ b)) =
        fun y => ∏ l : Fin (n + 1),
          (if l = i then |y l| ^ a * phi (y l) else
           if l = j then |y l| ^ b * phi (y l) else phi (y l)) := by
      ext y
      have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun l => phi (y l)) (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun l => phi (y l)) hj]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun l => if l = i then |y l| ^ a * phi (y l) else
          if l = j then |y l| ^ b * phi (y l) else phi (y l)) (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i)
        (fun l => if l = i then |y l| ^ a * phi (y l) else
          if l = j then |y l| ^ b * phi (y l) else phi (y l)) hj]
      simp only [↓reduceIte, Ne.symm h]
      have hrest : ∏ l ∈ (Finset.univ.erase i).erase j,
          (if l = i then |y l| ^ a * phi (y l) else
           if l = j then |y l| ^ b * phi (y l) else phi (y l)) =
          ∏ l ∈ (Finset.univ.erase i).erase j, phi (y l) := by
        refine Finset.prod_congr rfl fun l hl => ?_
        have hlj : l ≠ j := Finset.ne_of_mem_erase hl
        have hli : l ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
        simp [hli, hlj]
      rw [hrest]; ring
    rw [heq]
    refine Integrable.fintype_prod
      (f := fun l u => if l = i then |u| ^ a * phi u else
        if l = j then |u| ^ b * phi u else phi u) fun l => ?_
    split_ifs
    · exact integrable_abs_pow_mul_phi a
    · exact integrable_abs_pow_mul_phi b
    · exact integrable_phi

lemma ouU_eq_expectation {n : ℕ} (g : PiSpace n → ℝ) {t : ℝ} (ht : 0 < t) (x : PiSpace n) :
    ouU g t x = ∫ y : PiSpace n, g (ouA t • x + ouS t • y) ∂(γPi n) := by
  have hs : ouS t ≠ 0 := (ouS_pos ht).ne'
  have h := integral_ou_change_of_var ht x (fun y => g (ouA t • x + ouS t • y))
  rw [← h]
  unfold ouU
  congr 1; ext z
  have hz : ouA t • x + ouS t • (fun l => ouW t (x l) (z l)) = z := by
    ext l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ouW]
    field_simp [hs]
    ring
  rw [hz]

lemma ouUx_eq_expectation {n : ℕ} (g : PiSpace n → ℝ) {t : ℝ} (ht : 0 < t)
    (x : PiSpace n) (i : Fin (n + 1)) :
    ouUx g t x i = ouR t * ∫ y : PiSpace n, y i * g (ouA t • x + ouS t • y) ∂(γPi n) := by
  have hs : ouS t ≠ 0 := (ouS_pos ht).ne'
  rw [← integral_const_mul]
  have h := integral_ou_change_of_var ht x (fun y => ouR t * (y i * g (ouA t • x + ouS t • y)))
  rw [← h]
  unfold ouUx
  congr 1; ext z
  have hz : ouA t • x + ouS t • (fun l => ouW t (x l) (z l)) = z := by
    ext l; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ouW]; field_simp [hs]; ring
  rw [hz, ouK_x_eq_mul]
  ring

lemma ouUxx_eq_expectation {n : ℕ} (g : PiSpace n → ℝ) {t : ℝ} (ht : 0 < t)
    (x : PiSpace n) (i j : Fin (n + 1)) :
    ouUxx g t x i j = ouR t ^ 2 *
      ∫ y : PiSpace n,
        (if i = j then y i ^ 2 - 1 else y i * y j) * g (ouA t • x + ouS t • y) ∂(γPi n) := by
  have hs : ouS t ≠ 0 := (ouS_pos ht).ne'
  rw [← integral_const_mul]
  have h := integral_ou_change_of_var ht x
    (fun y => ouR t ^ 2 * ((if i = j then y i ^ 2 - 1 else y i * y j) * g (ouA t • x + ouS t • y)))
  rw [← h]
  unfold ouUxx
  congr 1; ext z
  have hz : ouA t • x + ouS t • (fun l => ouW t (x l) (z l)) = z := by
    ext l; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ouW]; field_simp [hs]; ring
  rw [hz, ouK_xx_eq_mul]
  split_ifs <;> ring

lemma ouUxxx_eq_expectation {n : ℕ} (g : PiSpace n → ℝ) {t : ℝ} (ht : 0 < t)
    (x : PiSpace n) (i j : Fin (n + 1)) :
    ouUxxx g t x i j = ouR t ^ 3 *
      ∫ y : PiSpace n,
        (if i = j then y i ^ 3 - 3 * y i else y i * (y j ^ 2 - 1)) *
          g (ouA t • x + ouS t • y) ∂(γPi n) := by
  have hs : ouS t ≠ 0 := (ouS_pos ht).ne'
  rw [← integral_const_mul]
  have h := integral_ou_change_of_var ht x
    (fun y => ouR t ^ 3 *
      ((if i = j then y i ^ 3 - 3 * y i else y i * (y j ^ 2 - 1)) * g (ouA t • x + ouS t • y)))
  rw [← h]
  unfold ouUxxx
  congr 1; ext z
  have hz : ouA t • x + ouS t • (fun l => ouW t (x l) (z l)) = z := by
    ext l; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ouW]; field_simp [hs]; ring
  rw [hz, ouK_xxx_diag_eq_mul]
  split_ifs <;> ring

lemma ou_integrable_z {n : ℕ} {g : PiSpace n → ℝ} (hg_m : Measurable g)
    (hg_b : ∀ z, |g z| ≤ 1) {t : ℝ} (ht : 0 < t) (x : PiSpace n) :
    Integrable (fun z => g z * ouK t x z) volume ∧
    (∀ i, Integrable (fun z => g z * ouK_x t x z i) volume) ∧
    (∀ i j, Integrable (fun z => g z * ouK_xx t x z i j) volume) ∧
    (∀ i j, Integrable (fun z => g z * ouK_xxx_diag t x z i j) volume) ∧
    Integrable (fun z => g z * ouK_t t x z) volume ∧
    (∀ i, Integrable (fun z => g z * ouK_tx t x z i) volume) := by
  let M : ℝ := ∑ l : Fin (n + 1), |x l|
  have hM : 0 ≤ M := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hxM : ∀ l, |x l| ≤ M := fun l =>
    Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ l)
  obtain ⟨D, hD0, hD⟩ := ouK_dom_bound (n := n) (t0 := t) (t1 := t) ht hM
  have hintD : Integrable (fun z : PiSpace n => D * domZ z) volume :=
    (integrable_domZ n).const_mul D
  have hmk : ∀ (K : PiSpace n → ℝ), Measurable K → (∀ z, |K z| ≤ D * domZ z) →
      Integrable (fun z => g z * K z) volume := by
    intro K hKm hKb
    refine hintD.mono' (hg_m.mul hKm).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |g z| * |K z| ≤ 1 * (D * domZ z) := mul_le_mul (hg_b z) (hKb z) (abs_nonneg _) zero_le_one
      _ = D * domZ z := one_mul _
  have hwm : ∀ l, Measurable (fun z : PiSpace n => ouW t (x l) (z l)) := fun l => by
    unfold ouW; fun_prop
  have hk1m : ∀ l, Measurable (fun z : PiSpace n => k1 t (x l) (z l)) := fun l =>
    (measurable_phi.comp (hwm l)).const_mul _
  have hk1xm : ∀ l, Measurable (fun z : PiSpace n => k1_x t (x l) (z l)) := fun l =>
    ((hwm l).const_mul _).mul (hk1m l)
  have hk1xxm : ∀ l, Measurable (fun z : PiSpace n => k1_xx t (x l) (z l)) := fun l =>
    ((((hwm l).pow_const 2).sub measurable_const).const_mul _).mul (hk1m l)
  have hk1xxxm : ∀ l, Measurable (fun z : PiSpace n => k1_xxx t (x l) (z l)) := fun l =>
    ((((hwm l).pow_const 3).sub ((hwm l).const_mul _)).const_mul _).mul (hk1m l)
  have hk1tm : ∀ l, Measurable (fun z : PiSpace n => k1_t t (x l) (z l)) := fun l => by
    unfold k1_t; exact (hk1xxm l).sub ((hk1xm l).const_mul _)
  have hk1txm : ∀ l, Measurable (fun z : PiSpace n => k1_tx t (x l) (z l)) := fun l => by
    unfold k1_tx; exact ((hk1xxxm l).sub ((hk1xxm l).const_mul _)).sub (hk1xm l)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hmk _ (Finset.measurable_prod _ fun l _ => hk1m l) fun z => (hD t x z ⟨le_rfl, le_rfl⟩ hxM).1
  · intro i
    exact hmk _ ((hk1xm i).mul (Finset.measurable_prod _ fun l _ => hk1m l))
      fun z => (hD t x z ⟨le_rfl, le_rfl⟩ hxM).2.1 i
  · intro i j
    refine hmk _ ?_ fun z => (hD t x z ⟨le_rfl, le_rfl⟩ hxM).2.2.1 i j
    unfold ouK_xx
    split_ifs
    · exact (hk1xxm i).mul (Finset.measurable_prod _ fun l _ => hk1m l)
    · exact ((hk1xm i).mul (hk1xm j)).mul (Finset.measurable_prod _ fun l _ => hk1m l)
  · intro i j
    refine hmk _ ?_ fun z => (hD t x z ⟨le_rfl, le_rfl⟩ hxM).2.2.2.1 i j
    unfold ouK_xxx_diag
    split_ifs
    · exact (hk1xxxm i).mul (Finset.measurable_prod _ fun l _ => hk1m l)
    · exact ((hk1xm i).mul (hk1xxm j)).mul (Finset.measurable_prod _ fun l _ => hk1m l)
  · exact hmk _ (Finset.measurable_sum _ fun j _ =>
      (hk1tm j).mul (Finset.measurable_prod _ fun l _ => hk1m l))
      fun z => (hD t x z ⟨le_rfl, le_rfl⟩ hxM).2.2.2.2.1
  · intro i
    exact hmk _ (((hk1txm i).mul (Finset.measurable_prod _ fun l _ => hk1m l)).add
      ((hk1xm i).mul (Finset.measurable_sum _ fun j _ =>
        (hk1tm j).mul (Finset.measurable_prod _ fun l _ => hk1m l))))
      fun z => (hD t x z ⟨le_rfl, le_rfl⟩ hxM).2.2.2.2.2 i

lemma ouUt_eq_pde {n : ℕ} {g : PiSpace n → ℝ} (hg_m : Measurable g) (hg_b : ∀ z, |g z| ≤ 1)
    {t : ℝ} (ht : 0 < t) (x : PiSpace n) :
    ouUt g t x = ∑ j : Fin (n + 1), (ouUxx g t x j j - x j * ouUx g t x j) := by
  have hint := ou_integrable_z hg_m hg_b ht x
  unfold ouUt
  simp_rw [ouK_t_eq_pde, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have heq : (fun z => g z * (ouK_xx t x z j j - x j * ouK_x t x z j)) =
        fun z => g z * ouK_xx t x z j j - x j * (g z * ouK_x t x z j) := by ext z; ring
    rw [heq, integral_sub (hint.2.2.1 j j) ((hint.2.1 j).const_mul (x j)), integral_const_mul]
    rfl
  · intro j _
    have heq : (fun z => g z * (ouK_xx t x z j j - x j * ouK_x t x z j)) =
        fun z => g z * ouK_xx t x z j j - x j * (g z * ouK_x t x z j) := by ext z; ring
    rw [heq]
    exact (hint.2.2.1 j j).sub ((hint.2.1 j).const_mul (x j))

lemma ouUtx_eq_pde {n : ℕ} {g : PiSpace n → ℝ} (hg_m : Measurable g) (hg_b : ∀ z, |g z| ≤ 1)
    {t : ℝ} (ht : 0 < t) (x : PiSpace n) (i : Fin (n + 1)) :
    ouUtx g t x i =
      (∑ j : Fin (n + 1), (ouUxxx g t x i j - x j * ouUxx g t x i j)) - ouUx g t x i := by
  have hint := ou_integrable_z hg_m hg_b ht x
  unfold ouUtx
  simp_rw [ouK_tx_eq_pde, mul_sub, Finset.mul_sum]
  have hsum_int : Integrable (fun z => ∑ j : Fin (n + 1),
      g z * (ouK_xxx_diag t x z i j - x j * ouK_xx t x z i j)) volume := by
    refine integrable_finsetSum _ fun j _ => ?_
    have heq : (fun z => g z * (ouK_xxx_diag t x z i j - x j * ouK_xx t x z i j)) =
        fun z => g z * ouK_xxx_diag t x z i j - x j * (g z * ouK_xx t x z i j) := by ext z; ring
    rw [heq]
    exact (hint.2.2.2.1 i j).sub ((hint.2.2.1 i j).const_mul (x j))
  rw [integral_sub hsum_int (hint.2.1 i), integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq : (fun z => g z * (ouK_xxx_diag t x z i j - x j * ouK_xx t x z i j)) =
        fun z => g z * ouK_xxx_diag t x z i j - x j * (g z * ouK_xx t x z i j) := by ext z; ring
    rw [heq, integral_sub (hint.2.2.2.1 i j) ((hint.2.2.1 i j).const_mul (x j)), integral_const_mul]
    rfl
  · intro j _
    have heq : (fun z => g z * (ouK_xxx_diag t x z i j - x j * ouK_xx t x z i j)) =
        fun z => g z * ouK_xxx_diag t x z i j - x j * (g z * ouK_xx t x z i j) := by ext z; ring
    rw [heq]
    exact (hint.2.2.2.1 i j).sub ((hint.2.2.1 i j).const_mul (x j))

lemma hasDerivAt_ouU_t {n : ℕ} {g : PiSpace n → ℝ} (hg_m : Measurable g) (hg_b : ∀ z, |g z| ≤ 1)
    {t : ℝ} (ht : 0 < t) (x : PiSpace n) :
    HasDerivAt (fun τ => ouU g τ x) (ouUt g t x) t := by
  let M : ℝ := ∑ l : Fin (n + 1), |x l|
  have hM : 0 ≤ M := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hxM : ∀ l, |x l| ≤ M := fun l =>
    Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ l)
  obtain ⟨D, hD0, hD⟩ := ouK_dom_bound (n := n) (t0 := t / 2) (t1 := 2 * t) (by linarith) hM
  have hs : Set.Icc (t / 2) (2 * t) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hint := ou_integrable_z hg_m hg_b ht x
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun τ z => g z * ouK τ x z) (F' := fun τ z => g z * ouK_t τ x z)
    (bound := fun z => D * domZ z) hs ?_ hint.1 hint.2.2.2.2.1.aestronglyMeasurable ?_
    ((integrable_domZ n).const_mul D) ?_).2
  · filter_upwards [Ioi_mem_nhds ht] with τ hτ
    exact (ou_integrable_z hg_m hg_b hτ x).1.aestronglyMeasurable
  · refine Eventually.of_forall fun z τ hτ => ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |g z| * |ouK_t τ x z| ≤ 1 * (D * domZ z) :=
          mul_le_mul (hg_b z) (hD τ x z hτ hxM).2.2.2.2.1 (abs_nonneg _) zero_le_one
      _ = D * domZ z := one_mul _
  · refine Eventually.of_forall fun z τ hτ => ?_
    exact (hasDerivAt_ouK_t (lt_of_lt_of_le (by linarith) hτ.1) x z).const_mul (g z)

lemma hasDerivAt_ouUx_t {n : ℕ} {g : PiSpace n → ℝ} (hg_m : Measurable g) (hg_b : ∀ z, |g z| ≤ 1)
    {t : ℝ} (ht : 0 < t) (x : PiSpace n) (i : Fin (n + 1)) :
    HasDerivAt (fun τ => ouUx g τ x i) (ouUtx g t x i) t := by
  let M : ℝ := ∑ l : Fin (n + 1), |x l|
  have hM : 0 ≤ M := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hxM : ∀ l, |x l| ≤ M := fun l =>
    Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ l)
  obtain ⟨D, hD0, hD⟩ := ouK_dom_bound (n := n) (t0 := t / 2) (t1 := 2 * t) (by linarith) hM
  have hs : Set.Icc (t / 2) (2 * t) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hint := ou_integrable_z hg_m hg_b ht x
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun τ z => g z * ouK_x τ x z i) (F' := fun τ z => g z * ouK_tx τ x z i)
    (bound := fun z => D * domZ z) hs ?_ (hint.2.1 i) (hint.2.2.2.2.2 i).aestronglyMeasurable ?_
    ((integrable_domZ n).const_mul D) ?_).2
  · filter_upwards [Ioi_mem_nhds ht] with τ hτ
    exact ((ou_integrable_z hg_m hg_b hτ x).2.1 i).aestronglyMeasurable
  · refine Eventually.of_forall fun z τ hτ => ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |g z| * |ouK_tx τ x z i| ≤ 1 * (D * domZ z) :=
          mul_le_mul (hg_b z) ((hD τ x z hτ hxM).2.2.2.2.2 i) (abs_nonneg _) zero_le_one
      _ = D * domZ z := one_mul _
  · refine Eventually.of_forall fun z τ hτ => ?_
    exact (hasDerivAt_ouK_tx (lt_of_lt_of_le (by linarith) hτ.1) x z i).const_mul (g z)

lemma hasDerivAt_ouU_x {n : ℕ} {g : PiSpace n → ℝ} (hg_m : Measurable g) (hg_b : ∀ z, |g z| ≤ 1)
    {t : ℝ} (ht : 0 < t) (x : PiSpace n) (j : Fin (n + 1)) :
    HasDerivAt (fun ξ => ouU g t (Function.update x j ξ)) (ouUx g t x j) (x j) := by
  let M : ℝ := (∑ l : Fin (n + 1), |x l|) + 1
  have hM : 0 ≤ M := by positivity
  obtain ⟨D, hD0, hD⟩ := ouK_dom_bound (n := n) (t0 := t) (t1 := t) ht hM
  have hs : Set.Icc (x j - 1) (x j + 1) ∈ 𝓝 (x j) := Icc_mem_nhds (by linarith) (by linarith)
  have hint := ou_integrable_z hg_m hg_b ht x
  have hupd_le : ∀ ξ ∈ Set.Icc (x j - 1) (x j + 1), ∀ l, |Function.update x j ξ l| ≤ M := by
    intro ξ hξ l
    by_cases hl : l = j
    · subst hl
      rw [Function.update_self]
      have hxj : |x l| ≤ ∑ k : Fin (n + 1), |x k| :=
        Finset.single_le_sum (fun k _ => abs_nonneg (x k)) (Finset.mem_univ l)
      have hξ' : |ξ| ≤ |x l| + 1 := by
        rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2, neg_abs_le (x l), le_abs_self (x l)]
      unfold M; linarith
    · rw [Function.update_of_ne hl]
      have hxl : |x l| ≤ ∑ k : Fin (n + 1), |x k| :=
        Finset.single_le_sum (fun k _ => abs_nonneg (x k)) (Finset.mem_univ l)
      unfold M; linarith
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun ξ z => g z * ouK t (Function.update x j ξ) z)
    (F' := fun ξ z => g z * ouK_x t (Function.update x j ξ) z j)
    (bound := fun z => D * domZ z) hs
    (Eventually.of_forall fun ξ => (ou_integrable_z hg_m hg_b ht (Function.update x j ξ)).1.aestronglyMeasurable)
    (by simpa [Function.update_eq_self] using hint.1)
    (by simpa [Function.update_eq_self] using (hint.2.1 j).aestronglyMeasurable)
    (Eventually.of_forall fun z ξ hξ => by
      rw [Real.norm_eq_abs, abs_mul]
      calc |g z| * |ouK_x t (Function.update x j ξ) z j|
          ≤ 1 * (D * domZ z) :=
            mul_le_mul (hg_b z) ((hD t (Function.update x j ξ) z ⟨le_rfl, le_rfl⟩ (hupd_le ξ hξ)).2.1 j)
              (abs_nonneg _) zero_le_one
        _ = D * domZ z := one_mul _)
    ((integrable_domZ n).const_mul D)
    (Eventually.of_forall fun z ξ _ => by
      have hd := (hasDerivAt_ouK_x t (Function.update x j ξ) z j).const_mul (g z)
      have hfn : (fun s => g z * ouK t (Function.update (Function.update x j ξ) j s) z) =
          fun s => g z * ouK t (Function.update x j s) z := by
        ext s; simp [Function.update_idem]
      rw [Function.update_self, hfn] at hd
      exact hd)).2
  simpa [Function.update_eq_self, ouU, ouUx] using hres

lemma hasDerivAt_ouUx_x {n : ℕ} {g : PiSpace n → ℝ} (hg_m : Measurable g) (hg_b : ∀ z, |g z| ≤ 1)
    {t : ℝ} (ht : 0 < t) (x : PiSpace n) (i j : Fin (n + 1)) :
    HasDerivAt (fun ξ => ouUx g t (Function.update x j ξ) i) (ouUxx g t x i j) (x j) := by
  let M : ℝ := (∑ l : Fin (n + 1), |x l|) + 1
  have hM : 0 ≤ M := by positivity
  obtain ⟨D, hD0, hD⟩ := ouK_dom_bound (n := n) (t0 := t) (t1 := t) ht hM
  have hs : Set.Icc (x j - 1) (x j + 1) ∈ 𝓝 (x j) := Icc_mem_nhds (by linarith) (by linarith)
  have hint := ou_integrable_z hg_m hg_b ht x
  have hupd_le : ∀ ξ ∈ Set.Icc (x j - 1) (x j + 1), ∀ l, |Function.update x j ξ l| ≤ M := by
    intro ξ hξ l
    by_cases hl : l = j
    · subst hl
      rw [Function.update_self]
      have hxj : |x l| ≤ ∑ k : Fin (n + 1), |x k| :=
        Finset.single_le_sum (fun k _ => abs_nonneg (x k)) (Finset.mem_univ l)
      have hξ' : |ξ| ≤ |x l| + 1 := by
        rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2, neg_abs_le (x l), le_abs_self (x l)]
      unfold M; linarith
    · rw [Function.update_of_ne hl]
      have hxl : |x l| ≤ ∑ k : Fin (n + 1), |x k| :=
        Finset.single_le_sum (fun k _ => abs_nonneg (x k)) (Finset.mem_univ l)
      unfold M; linarith
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun ξ z => g z * ouK_x t (Function.update x j ξ) z i)
    (F' := fun ξ z => g z * ouK_xx t (Function.update x j ξ) z i j)
    (bound := fun z => D * domZ z) hs
    (Eventually.of_forall fun ξ => ((ou_integrable_z hg_m hg_b ht (Function.update x j ξ)).2.1 i).aestronglyMeasurable)
    (by simpa [Function.update_eq_self] using hint.2.1 i)
    (by simpa [Function.update_eq_self] using (hint.2.2.1 i j).aestronglyMeasurable)
    (Eventually.of_forall fun z ξ hξ => by
      rw [Real.norm_eq_abs, abs_mul]
      calc |g z| * |ouK_xx t (Function.update x j ξ) z i j|
          ≤ 1 * (D * domZ z) :=
            mul_le_mul (hg_b z) ((hD t (Function.update x j ξ) z ⟨le_rfl, le_rfl⟩ (hupd_le ξ hξ)).2.2.1 i j)
              (abs_nonneg _) zero_le_one
        _ = D * domZ z := one_mul _)
    ((integrable_domZ n).const_mul D)
    (Eventually.of_forall fun z ξ _ => by
      have hd := (hasDerivAt_ouK_xx t (Function.update x j ξ) z i j).const_mul (g z)
      have hfn : (fun s => g z * ouK_x t (Function.update (Function.update x j ξ) j s) z i) =
          fun s => g z * ouK_x t (Function.update x j s) z i := by
        ext s; simp [Function.update_idem]
      rw [Function.update_self, hfn] at hd
      exact hd)).2
  simpa [Function.update_eq_self, ouUx, ouUxx] using hres

lemma hasDerivAt_ouUxx_x {n : ℕ} {g : PiSpace n → ℝ} (hg_m : Measurable g) (hg_b : ∀ z, |g z| ≤ 1)
    {t : ℝ} (ht : 0 < t) (x : PiSpace n) (i j : Fin (n + 1)) :
    HasDerivAt (fun ξ => ouUxx g t (Function.update x j ξ) i j) (ouUxxx g t x i j) (x j) := by
  let M : ℝ := (∑ l : Fin (n + 1), |x l|) + 1
  have hM : 0 ≤ M := by positivity
  obtain ⟨D, hD0, hD⟩ := ouK_dom_bound (n := n) (t0 := t) (t1 := t) ht hM
  have hs : Set.Icc (x j - 1) (x j + 1) ∈ 𝓝 (x j) := Icc_mem_nhds (by linarith) (by linarith)
  have hint := ou_integrable_z hg_m hg_b ht x
  have hupd_le : ∀ ξ ∈ Set.Icc (x j - 1) (x j + 1), ∀ l, |Function.update x j ξ l| ≤ M := by
    intro ξ hξ l
    by_cases hl : l = j
    · subst hl
      rw [Function.update_self]
      have hxj : |x l| ≤ ∑ k : Fin (n + 1), |x k| :=
        Finset.single_le_sum (fun k _ => abs_nonneg (x k)) (Finset.mem_univ l)
      have hξ' : |ξ| ≤ |x l| + 1 := by
        rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2, neg_abs_le (x l), le_abs_self (x l)]
      unfold M; linarith
    · rw [Function.update_of_ne hl]
      have hxl : |x l| ≤ ∑ k : Fin (n + 1), |x k| :=
        Finset.single_le_sum (fun k _ => abs_nonneg (x k)) (Finset.mem_univ l)
      unfold M; linarith
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun ξ z => g z * ouK_xx t (Function.update x j ξ) z i j)
    (F' := fun ξ z => g z * ouK_xxx_diag t (Function.update x j ξ) z i j)
    (bound := fun z => D * domZ z) hs
    (Eventually.of_forall fun ξ => ((ou_integrable_z hg_m hg_b ht (Function.update x j ξ)).2.2.1 i j).aestronglyMeasurable)
    (by simpa [Function.update_eq_self] using hint.2.2.1 i j)
    (by simpa [Function.update_eq_self] using (hint.2.2.2.1 i j).aestronglyMeasurable)
    (Eventually.of_forall fun z ξ hξ => by
      rw [Real.norm_eq_abs, abs_mul]
      calc |g z| * |ouK_xxx_diag t (Function.update x j ξ) z i j|
          ≤ 1 * (D * domZ z) :=
            mul_le_mul (hg_b z) ((hD t (Function.update x j ξ) z ⟨le_rfl, le_rfl⟩ (hupd_le ξ hξ)).2.2.2.1 i j)
              (abs_nonneg _) zero_le_one
        _ = D * domZ z := one_mul _)
    ((integrable_domZ n).const_mul D)
    (Eventually.of_forall fun z ξ _ => by
      have hd := (hasDerivAt_ouK_xxx_diag t (Function.update x j ξ) z i j).const_mul (g z)
      have hfn : (fun s => g z * ouK_xx t (Function.update (Function.update x j ξ) j s) z i j) =
          fun s => g z * ouK_xx t (Function.update x j s) z i j := by
        ext s; simp [Function.update_idem]
      rw [Function.update_self, hfn] at hd
      exact hd)).2
  simpa [Function.update_eq_self, ouUxx, ouUxxx] using hres

/-! #### Bobkov integrand R, pointwise Bakry-Ledoux inequality, and monotonicity -/

noncomputable def bobkovR {n : ℕ} (g : PiSpace n → ℝ) (t : ℝ) (x : PiSpace n) : ℝ :=
  Real.sqrt (Iprof (ouU g t x) ^ 2 + ∑ i : Fin (n + 1), ouUx g t x i ^ 2)

noncomputable def bobkovRt {n : ℕ} (g : PiSpace n → ℝ) (t : ℝ) (x : PiSpace n) : ℝ :=
  (Iprof (ouU g t x) * (-PhiInv (ouU g t x)) * ouUt g t x +
    ∑ i : Fin (n + 1), ouUx g t x i * ouUtx g t x i) / bobkovR g t x

noncomputable def bobkovRx {n : ℕ} (g : PiSpace n → ℝ) (t : ℝ) (x : PiSpace n)
    (j : Fin (n + 1)) : ℝ :=
  (Iprof (ouU g t x) * (-PhiInv (ouU g t x)) * ouUx g t x j +
    ∑ i : Fin (n + 1), ouUx g t x i * ouUxx g t x i j) / bobkovR g t x

noncomputable def bobkovRxx {n : ℕ} (g : PiSpace n → ℝ) (t : ℝ) (x : PiSpace n)
    (j : Fin (n + 1)) : ℝ :=
  (((-PhiInv (ouU g t x)) ^ 2 - 1) * ouUx g t x j ^ 2 +
    Iprof (ouU g t x) * (-PhiInv (ouU g t x)) * ouUxx g t x j j +
    (∑ i : Fin (n + 1), (ouUxx g t x i j ^ 2 + ouUx g t x i * ouUxxx g t x i j)) -
    bobkovRx g t x j ^ 2) / bobkovR g t x

lemma bobkovR_pos {n : ℕ} (g : PiSpace n → ℝ) (t : ℝ) (x : PiSpace n) :
    0 < bobkovR g t x := by
  unfold bobkovR
  apply Real.sqrt_pos.mpr
  have h1 : 0 < Iprof (ouU g t x) ^ 2 := sq_pos_of_pos (Iprof_pos _)
  have h2 : 0 ≤ ∑ i : Fin (n + 1), ouUx g t x i ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

lemma bobkovR_sq {n : ℕ} (g : PiSpace n → ℝ) (t : ℝ) (x : PiSpace n) :
    bobkovR g t x ^ 2 = Iprof (ouU g t x) ^ 2 + ∑ i : Fin (n + 1), ouUx g t x i ^ 2 := by
  unfold bobkovR
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _))

/-- Pointwise Bakry-Ledoux differential inequality: ∂_t R ≤ ∑_j (∂_j^2 R - x_j ∂_j R). -/
lemma bobkov_pointwise_pde {n : ℕ} {g : PiSpace n → ℝ} (hg_m : Measurable g) (hg_b : ∀ z, |g z| ≤ 1)
    {t : ℝ} (ht : 0 < t) (x : PiSpace n) :
    bobkovRt g t x ≤ ∑ j : Fin (n + 1), (bobkovRxx g t x j - x j * bobkovRx g t x j) := by
  have hRpos : 0 < bobkovR g t x := bobkovR_pos g t x
  rw [← sub_nonneg]
  have hmul : 0 ≤ bobkovR g t x *
      ((∑ j : Fin (n + 1), (bobkovRxx g t x j - x j * bobkovRx g t x j)) - bobkovRt g t x) := by
    let R := bobkovR g t x
    let Iu := Iprof (ouU g t x)
    let Ip := -PhiInv (ouU g t x)
    have hRne : R ≠ 0 := hRpos.ne'
    have hRsq : R ^ 2 = Iu ^ 2 + ∑ i : Fin (n + 1), ouUx g t x i ^ 2 := bobkovR_sq g t x
    have hCS : ∀ j : Fin (n + 1),
        bobkovRx g t x j ^ 2 ≤ Ip ^ 2 * ouUx g t x j ^ 2 + ∑ i : Fin (n + 1), ouUxx g t x i j ^ 2 := by
      intro j
      have hsq_le : (R * bobkovRx g t x j) ^ 2 ≤
          R ^ 2 * (Ip ^ 2 * ouUx g t x j ^ 2 + ∑ i : Fin (n + 1), ouUxx g t x i j ^ 2) := by
        have hLHS : R * bobkovRx g t x j =
            Iu * (Ip * ouUx g t x j) + ∑ i : Fin (n + 1), ouUx g t x i * ouUxx g t x i j := by
          unfold bobkovRx; field_simp [hRne]; ring
        rw [hLHS, hRsq]
        have hsum_cs : (∑ i : Fin (n + 1), ouUx g t x i * ouUxx g t x i j) ^ 2 ≤
            (∑ i : Fin (n + 1), ouUx g t x i ^ 2) * (∑ i : Fin (n + 1), ouUxx g t x i j ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        let a := Iu
        let b := Ip * ouUx g t x j
        let S := ∑ i : Fin (n + 1), ouUx g t x i ^ 2
        let T := ∑ i : Fin (n + 1), ouUxx g t x i j ^ 2
        let P := ∑ i : Fin (n + 1), ouUx g t x i * ouUxx g t x i j
        have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
        have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => sq_nonneg _
        have hP : |P| ≤ Real.sqrt S * Real.sqrt T := by
          rw [← Real.sqrt_mul hS0, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt hsum_cs
        have h2ab : 2 * (a * b) * P ≤ a ^ 2 * T + b ^ 2 * S := by
          have h1 : 2 * (a * b) * P ≤ 2 * |a * b| * |P| := by
            have := le_abs_self (2 * (a * b) * P)
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
            exact this
          have h2 : 2 * |a * b| * |P| ≤ 2 * (|a| * Real.sqrt T) * (|b| * Real.sqrt S) := by
            rw [abs_mul]
            have : 2 * (|a| * |b|) * |P| ≤ 2 * (|a| * |b|) * (Real.sqrt S * Real.sqrt T) :=
              mul_le_mul_of_nonneg_left hP (by positivity)
            linarith
          have h3 : 0 ≤ (|a| * Real.sqrt T - |b| * Real.sqrt S) ^ 2 := sq_nonneg _
          have hsqT : (|a| * Real.sqrt T) ^ 2 = a ^ 2 * T := by
            rw [mul_pow, sq_abs, Real.sq_sqrt hT0]
          have hsqS : (|b| * Real.sqrt S) ^ 2 = b ^ 2 * S := by
            rw [mul_pow, sq_abs, Real.sq_sqrt hS0]
          linarith
        have hgoal : (a * b + P) ^ 2 ≤ (a ^ 2 + S) * (b ^ 2 + T) := by
          nlinarith [hsum_cs, h2ab]
        simpa only [a, b, S, T, P, mul_pow] using hgoal
      have hdiv : R ^ 2 * bobkovRx g t x j ^ 2 ≤
          R ^ 2 * (Ip ^ 2 * ouUx g t x j ^ 2 + ∑ i : Fin (n + 1), ouUxx g t x i j ^ 2) := by
        simpa [mul_pow] using hsq_le
      exact le_of_mul_le_mul_left hdiv (sq_pos_of_pos hRpos)
    have hident : R * ((∑ j : Fin (n + 1), (bobkovRxx g t x j - x j * bobkovRx g t x j)) -
          bobkovRt g t x) =
        ∑ j : Fin (n + 1),
          (Ip ^ 2 * ouUx g t x j ^ 2 + (∑ i : Fin (n + 1), ouUxx g t x i j ^ 2) -
            bobkovRx g t x j ^ 2) := by
      have hRt : R * bobkovRt g t x =
          Iu * Ip * ouUt g t x + ∑ i : Fin (n + 1), ouUx g t x i * ouUtx g t x i := by
        exact mul_div_cancel₀ _ hRne
      have hRx : ∀ j : Fin (n + 1), R * bobkovRx g t x j =
          Iu * Ip * ouUx g t x j + ∑ i : Fin (n + 1), ouUx g t x i * ouUxx g t x i j := fun j =>
        mul_div_cancel₀ _ hRne
      have hRxx : ∀ j : Fin (n + 1), R * bobkovRxx g t x j =
          (Ip ^ 2 - 1) * ouUx g t x j ^ 2 +
          Iu * Ip * ouUxx g t x j j +
          (∑ i : Fin (n + 1), (ouUxx g t x i j ^ 2 + ouUx g t x i * ouUxxx g t x i j)) -
          bobkovRx g t x j ^ 2 := fun j =>
        mul_div_cancel₀ _ hRne
      have hRterm : ∀ j : Fin (n + 1), R * (bobkovRxx g t x j - x j * bobkovRx g t x j) =
          (Ip ^ 2 - 1) * ouUx g t x j ^ 2 +
          Iu * Ip * (ouUxx g t x j j - x j * ouUx g t x j) +
          (∑ i : Fin (n + 1), (ouUxx g t x i j ^ 2 +
            ouUx g t x i * (ouUxxx g t x i j - x j * ouUxx g t x i j))) -
          bobkovRx g t x j ^ 2 := by
        intro j
        have h1 : R * (bobkovRxx g t x j - x j * bobkovRx g t x j) =
            R * bobkovRxx g t x j - x j * (R * bobkovRx g t x j) := by ring
        rw [h1, hRxx j, hRx j, mul_add, Finset.mul_sum]
        have hsum_sub :
            (∑ i : Fin (n + 1), (ouUxx g t x i j ^ 2 + ouUx g t x i * ouUxxx g t x i j)) -
              ∑ i : Fin (n + 1), x j * (ouUx g t x i * ouUxx g t x i j) =
            ∑ i : Fin (n + 1), (ouUxx g t x i j ^ 2 +
              ouUx g t x i * (ouUxxx g t x i j - x j * ouUxx g t x i j)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        linarith
      rw [mul_sub, Finset.mul_sum, hRt]
      simp_rw [hRterm]
      rw [ouUt_eq_pde hg_m hg_b ht x]
      simp_rw [ouUtx_eq_pde hg_m hg_b ht x]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_sub]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun j i => ouUx g t x i * ouUxxx g t x i j)]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun j i => ouUx g t x i * (x j * ouUxx g t x i j))]
      have hsplit : (∑ j : Fin (n + 1), (Ip ^ 2 - 1) * ouUx g t x j ^ 2) =
          (∑ j : Fin (n + 1), Ip ^ 2 * ouUx g t x j ^ 2) - ∑ j : Fin (n + 1), ouUx g t x j ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hsq : (∑ i : Fin (n + 1), ouUx g t x i * ouUx g t x i) =
          ∑ i : Fin (n + 1), ouUx g t x i ^ 2 :=
        Finset.sum_congr rfl fun i _ => (sq _).symm
      rw [hsplit, hsq]
      ring
    rw [hident]
    exact Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hCS j)
  exact nonneg_of_mul_nonneg_right hmul hRpos

lemma ouU_mem_Icc {n : ℕ} {g : PiSpace n → ℝ} {ε : ℝ}
    (hg_m : Measurable g) (hg_lo : ∀ z, ε ≤ g z) (hg_hi : ∀ z, g z ≤ 1 - ε)
    {t : ℝ} (ht : 0 < t) (x : PiSpace n) :
    ouU g t x ∈ Set.Icc ε (1 - ε) := by
  rw [ouU_eq_expectation g ht x]
  have hint : Integrable (fun y : PiSpace n => g (ouA t • x + ouS t • y)) (γPi n) := by
    refine Integrable.of_bound (hg_m.comp (by fun_prop)).aestronglyMeasurable
      (max |ε| |1 - ε|) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le ε, le_max_left |ε| |1 - ε|, hg_lo (ouA t • x + ouS t • y)]
    · linarith [le_abs_self (1 - ε), le_max_right |ε| |1 - ε|, hg_hi (ouA t • x + ouS t • y)]
  constructor
  · calc ε = ∫ _ : PiSpace n, ε ∂(γPi n) := by simp
      _ ≤ ∫ y : PiSpace n, g (ouA t • x + ouS t • y) ∂(γPi n) :=
          integral_mono (integrable_const ε) hint fun y => hg_lo _
  · calc ∫ y : PiSpace n, g (ouA t • x + ouS t • y) ∂(γPi n)
        ≤ ∫ _ : PiSpace n, (1 - ε) ∂(γPi n) :=
          integral_mono hint (integrable_const (1 - ε)) fun y => hg_hi _
      _ = 1 - ε := by simp

lemma Iprof_ge_on_Icc {ε p : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hp : p ∈ Set.Icc ε (1 - ε)) :
    Iprof ε ≤ Iprof p := by
  have h1 : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε0, by linarith⟩
  have h2 : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hsymm : Iprof (1 - ε) = Iprof ε := by simp [Iprof, PhiInv_one_sub h1, phi_neg]
  have hden : 0 < 1 - 2 * ε := by linarith
  let a := (1 - ε - p) / (1 - 2 * ε)
  let b := (p - ε) / (1 - 2 * ε)
  have ha : 0 ≤ a := div_nonneg (by linarith [hp.2]) hden.le
  have hb : 0 ≤ b := div_nonneg (by linarith [hp.1]) hden.le
  have hab : a + b = 1 := by
    calc a + b = ((1 - ε - p) + (p - ε)) / (1 - 2 * ε) := (add_div _ _ _).symm
      _ = (1 - 2 * ε) / (1 - 2 * ε) := by ring
      _ = 1 := div_self hden.ne'
  have hcomb : a • ε + b • (1 - ε) = p := by
    simp only [smul_eq_mul]
    calc a * ε + b * (1 - ε) = ((1 - ε - p) * ε + (p - ε) * (1 - ε)) / (1 - 2 * ε) := by
          unfold a b; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      _ = p * (1 - 2 * ε) / (1 - 2 * ε) := by ring
      _ = p := mul_div_cancel_right₀ p hden.ne'
  have hconc := concaveOn_Iprof.2 h1 h2 ha hb hab
  rw [hcomb, smul_eq_mul, smul_eq_mul, hsymm] at hconc
  linarith [show a * Iprof ε + b * Iprof ε = (a + b) * Iprof ε by ring,
    show (a + b) * Iprof ε = Iprof ε by rw [hab, one_mul]]

lemma hasDerivAt_bobkovR_t {n : ℕ} {g : PiSpace n → ℝ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hg_m : Measurable g) (hg_lo : ∀ z, ε ≤ g z) (hg_hi : ∀ z, g z ≤ 1 - ε)
    {t : ℝ} (ht : 0 < t) (x : PiSpace n) :
    HasDerivAt (fun τ => bobkovR g τ x) (bobkovRt g t x) t := by
  have hg_b : ∀ z, |g z| ≤ 1 := fun z => abs_le.mpr ⟨by linarith [hg_lo z], by linarith [hg_hi z]⟩
  have hu_mem : ouU g t x ∈ Set.Ioo (0 : ℝ) 1 := by
    have h := ouU_mem_Icc hg_m hg_lo hg_hi ht x
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hI : HasDerivAt (fun τ => Iprof (ouU g τ x))
      (-PhiInv (ouU g t x) * ouUt g t x) t :=
    HasDerivAt.comp (h₂ := Iprof) t (hasDerivAt_Iprof hu_mem) (hasDerivAt_ouU_t hg_m hg_b ht x)
  have hI2 : HasDerivAt (fun τ => Iprof (ouU g τ x) ^ 2)
      (2 * Iprof (ouU g t x) * (-PhiInv (ouU g t x) * ouUt g t x)) t := by
    have h := hI.pow 2
    have heq : (2 : ℕ) * Iprof (ouU g t x) ^ (2 - 1) * (-PhiInv (ouU g t x) * ouUt g t x) =
        2 * Iprof (ouU g t x) * (-PhiInv (ouU g t x) * ouUt g t x) := by push_cast; ring
    rwa [heq] at h
  have hS : HasDerivAt (fun τ => ∑ i : Fin (n + 1), ouUx g τ x i ^ 2)
      (∑ i : Fin (n + 1), 2 * ouUx g t x i * ouUtx g t x i) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h := (hasDerivAt_ouUx_t hg_m hg_b ht x i).pow 2
    have heq : (2 : ℕ) * ouUx g t x i ^ (2 - 1) * ouUtx g t x i =
        2 * ouUx g t x i * ouUtx g t x i := by push_cast; ring
    rwa [heq] at h
  have hsum_pos : Iprof (ouU g t x) ^ 2 + ∑ i : Fin (n + 1), ouUx g t x i ^ 2 ≠ 0 := by
    have h1 : 0 < Iprof (ouU g t x) ^ 2 := sq_pos_of_pos (Iprof_pos _)
    have h2 : 0 ≤ ∑ i : Fin (n + 1), ouUx g t x i ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  have hadd : HasDerivAt (fun τ => Iprof (ouU g τ x) ^ 2 + ∑ i : Fin (n + 1), ouUx g τ x i ^ 2)
      (2 * Iprof (ouU g t x) * (-PhiInv (ouU g t x) * ouUt g t x) +
        ∑ i : Fin (n + 1), 2 * ouUx g t x i * ouUtx g t x i) t := hI2.add hS
  have hsqrt := hadd.sqrt hsum_pos
  have heq : (2 * Iprof (ouU g t x) * (-PhiInv (ouU g t x) * ouUt g t x) +
      ∑ i : Fin (n + 1), 2 * ouUx g t x i * ouUtx g t x i) /
      (2 * Real.sqrt (Iprof (ouU g t x) ^ 2 + ∑ i : Fin (n + 1), ouUx g t x i ^ 2)) =
      bobkovRt g t x := by
    have hpull : (∑ i : Fin (n + 1), 2 * ouUx g t x i * ouUtx g t x i) =
        2 * ∑ i : Fin (n + 1), ouUx g t x i * ouUtx g t x i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hpull]
    unfold bobkovRt bobkovR
    have hRne : Real.sqrt (Iprof (ouU g t x) ^ 2 + ∑ i : Fin (n + 1), ouUx g t x i ^ 2) ≠ 0 :=
      (bobkovR_pos g t x).ne'
    field_simp [hRne]
  rwa [heq] at hsqrt

lemma hasDerivAt_bobkovR_x {n : ℕ} {g : PiSpace n → ℝ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hg_m : Measurable g) (hg_lo : ∀ z, ε ≤ g z) (hg_hi : ∀ z, g z ≤ 1 - ε)
    {t : ℝ} (ht : 0 < t) (x : PiSpace n) (j : Fin (n + 1)) :
    HasDerivAt (fun ξ => bobkovR g t (Function.update x j ξ)) (bobkovRx g t x j) (x j) := by
  have hg_b : ∀ z, |g z| ≤ 1 := fun z => abs_le.mpr ⟨by linarith [hg_lo z], by linarith [hg_hi z]⟩
  have hu_mem : ouU g t x ∈ Set.Ioo (0 : ℝ) 1 := by
    have h := ouU_mem_Icc hg_m hg_lo hg_hi ht x
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hu_mem' : ouU g t (Function.update x j (x j)) ∈ Set.Ioo (0 : ℝ) 1 := by
    simpa [Function.update_eq_self] using hu_mem
  have hI : HasDerivAt (fun ξ => Iprof (ouU g t (Function.update x j ξ)))
      (-PhiInv (ouU g t x) * ouUx g t x j) (x j) := by
    have h := HasDerivAt.comp (h₂ := Iprof) (x j) (hasDerivAt_Iprof hu_mem')
      (hasDerivAt_ouU_x hg_m hg_b ht x j)
    rw [Function.update_eq_self] at h
    exact h
  have hI2 : HasDerivAt (fun ξ => Iprof (ouU g t (Function.update x j ξ)) ^ 2)
      (2 * Iprof (ouU g t x) * (-PhiInv (ouU g t x) * ouUx g t x j)) (x j) := by
    have h := hI.pow 2
    rw [Function.update_eq_self] at h
    have heq : (2 : ℕ) * Iprof (ouU g t x) ^ (2 - 1) * (-PhiInv (ouU g t x) * ouUx g t x j) =
        2 * Iprof (ouU g t x) * (-PhiInv (ouU g t x) * ouUx g t x j) := by push_cast; ring
    rwa [heq] at h
  have hS : HasDerivAt (fun ξ => ∑ i : Fin (n + 1), ouUx g t (Function.update x j ξ) i ^ 2)
      (∑ i : Fin (n + 1), 2 * ouUx g t x i * ouUxx g t x i j) (x j) := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h := (hasDerivAt_ouUx_x hg_m hg_b ht x i j).pow 2
    rw [Function.update_eq_self] at h
    have heq : (2 : ℕ) * ouUx g t x i ^ (2 - 1) * ouUxx g t x i j =
        2 * ouUx g t x i * ouUxx g t x i j := by push_cast; ring
    rwa [heq] at h
  have hsum_pos : Iprof (ouU g t (Function.update x j (x j))) ^ 2 +
      ∑ i : Fin (n + 1), ouUx g t (Function.update x j (x j)) i ^ 2 ≠ 0 := by
    rw [Function.update_eq_self]
    have h1 : 0 < Iprof (ouU g t x) ^ 2 := sq_pos_of_pos (Iprof_pos _)
    have h2 : 0 ≤ ∑ i : Fin (n + 1), ouUx g t x i ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  have hadd : HasDerivAt
      (fun ξ => Iprof (ouU g t (Function.update x j ξ)) ^ 2 +
        ∑ i : Fin (n + 1), ouUx g t (Function.update x j ξ) i ^ 2)
      (2 * Iprof (ouU g t x) * (-PhiInv (ouU g t x) * ouUx g t x j) +
        ∑ i : Fin (n + 1), 2 * ouUx g t x i * ouUxx g t x i j) (x j) := hI2.add hS
  have hsqrt := hadd.sqrt hsum_pos
  rw [Function.update_eq_self] at hsqrt
  have heq : (2 * Iprof (ouU g t x) * (-PhiInv (ouU g t x) * ouUx g t x j) +
      ∑ i : Fin (n + 1), 2 * ouUx g t x i * ouUxx g t x i j) /
      (2 * Real.sqrt (Iprof (ouU g t x) ^ 2 + ∑ i : Fin (n + 1), ouUx g t x i ^ 2)) =
      bobkovRx g t x j := by
    have hpull : (∑ i : Fin (n + 1), 2 * ouUx g t x i * ouUxx g t x i j) =
        2 * ∑ i : Fin (n + 1), ouUx g t x i * ouUxx g t x i j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hpull]
    unfold bobkovRx bobkovR
    have hRne : Real.sqrt (Iprof (ouU g t x) ^ 2 + ∑ i : Fin (n + 1), ouUx g t x i ^ 2) ≠ 0 :=
      (bobkovR_pos g t x).ne'
    field_simp [hRne]
  rwa [heq] at hsqrt

lemma hasDerivAt_bobkovRx_x {n : ℕ} {g : PiSpace n → ℝ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hg_m : Measurable g) (hg_lo : ∀ z, ε ≤ g z) (hg_hi : ∀ z, g z ≤ 1 - ε)
    {t : ℝ} (ht : 0 < t) (x : PiSpace n) (j : Fin (n + 1)) :
    HasDerivAt (fun ξ => bobkovRx g t (Function.update x j ξ) j) (bobkovRxx g t x j) (x j) := by
  have hg_b : ∀ z, |g z| ≤ 1 := fun z => abs_le.mpr ⟨by linarith [hg_lo z], by linarith [hg_hi z]⟩
  have hu_mem : ouU g t x ∈ Set.Ioo (0 : ℝ) 1 := by
    have h := ouU_mem_Icc hg_m hg_lo hg_hi ht x
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hU := hasDerivAt_ouU_x hg_m hg_b ht x j
  have hu_mem' : ouU g t (Function.update x j (x j)) ∈ Set.Ioo (0 : ℝ) 1 := by
    simpa [Function.update_eq_self] using hu_mem
  have hI : HasDerivAt (fun ξ => Iprof (ouU g t (Function.update x j ξ)))
      (-PhiInv (ouU g t x) * ouUx g t x j) (x j) := by
    have h := HasDerivAt.comp (h₂ := Iprof) (x j) (hasDerivAt_Iprof hu_mem') hU
    rw [Function.update_eq_self] at h
    exact h
  have hIp : HasDerivAt (fun ξ => -PhiInv (ouU g t (Function.update x j ξ)))
      (-(Iprof (ouU g t x))⁻¹ * ouUx g t x j) (x j) := by
    have h := HasDerivAt.comp (h₂ := fun q => -PhiInv q) (x j) (hasDerivAt_neg_PhiInv hu_mem') hU
    rw [Function.update_eq_self] at h
    exact h
  have hIIp : HasDerivAt (fun ξ => Iprof (ouU g t (Function.update x j ξ)) *
      (-PhiInv (ouU g t (Function.update x j ξ))))
      (((-PhiInv (ouU g t x)) ^ 2 - 1) * ouUx g t x j) (x j) := by
    have h := hI.mul hIp
    rw [Function.update_eq_self] at h
    have hIne : Iprof (ouU g t x) ≠ 0 := (Iprof_pos _).ne'
    have heq : -PhiInv (ouU g t x) * ouUx g t x j * -PhiInv (ouU g t x) +
        Iprof (ouU g t x) * (-(Iprof (ouU g t x))⁻¹ * ouUx g t x j) =
        ((-PhiInv (ouU g t x)) ^ 2 - 1) * ouUx g t x j := by
      field_simp [hIne]; ring
    rwa [heq] at h
  have hterm1 : HasDerivAt
      (fun ξ => Iprof (ouU g t (Function.update x j ξ)) *
        (-PhiInv (ouU g t (Function.update x j ξ))) *
        ouUx g t (Function.update x j ξ) j)
      (((-PhiInv (ouU g t x)) ^ 2 - 1) * ouUx g t x j ^ 2 +
        Iprof (ouU g t x) * (-PhiInv (ouU g t x)) * ouUxx g t x j j) (x j) := by
    have h := hIIp.mul (hasDerivAt_ouUx_x hg_m hg_b ht x j j)
    rw [Function.update_eq_self] at h
    have heq : ((-PhiInv (ouU g t x)) ^ 2 - 1) * ouUx g t x j * ouUx g t x j +
        Iprof (ouU g t x) * -PhiInv (ouU g t x) * ouUxx g t x j j =
        ((-PhiInv (ouU g t x)) ^ 2 - 1) * ouUx g t x j ^ 2 +
        Iprof (ouU g t x) * (-PhiInv (ouU g t x)) * ouUxx g t x j j := by ring
    rwa [heq] at h
  have hterm2 : HasDerivAt
      (fun ξ => ∑ i : Fin (n + 1),
        ouUx g t (Function.update x j ξ) i * ouUxx g t (Function.update x j ξ) i j)
      (∑ i : Fin (n + 1), (ouUxx g t x i j ^ 2 + ouUx g t x i * ouUxxx g t x i j)) (x j) := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h := (hasDerivAt_ouUx_x hg_m hg_b ht x i j).mul
      (hasDerivAt_ouUxx_x hg_m hg_b ht x i j)
    rw [Function.update_eq_self] at h
    have heq : ouUxx g t x i j * ouUxx g t x i j + ouUx g t x i * ouUxxx g t x i j =
        ouUxx g t x i j ^ 2 + ouUx g t x i * ouUxxx g t x i j := by ring
    rwa [heq] at h
  have hnum : HasDerivAt
      (fun ξ => Iprof (ouU g t (Function.update x j ξ)) *
        (-PhiInv (ouU g t (Function.update x j ξ))) *
        ouUx g t (Function.update x j ξ) j +
        ∑ i : Fin (n + 1),
          ouUx g t (Function.update x j ξ) i * ouUxx g t (Function.update x j ξ) i j)
      (((-PhiInv (ouU g t x)) ^ 2 - 1) * ouUx g t x j ^ 2 +
        Iprof (ouU g t x) * (-PhiInv (ouU g t x)) * ouUxx g t x j j +
        ∑ i : Fin (n + 1), (ouUxx g t x i j ^ 2 + ouUx g t x i * ouUxxx g t x i j)) (x j) :=
    hterm1.add hterm2
  have hden := hasDerivAt_bobkovR_x hε0 hε1 hg_m hg_lo hg_hi ht x j
  have hRne : bobkovR g t x ≠ 0 := (bobkovR_pos g t x).ne'
  have hdiv : HasDerivAt
      (fun ξ => (Iprof (ouU g t (Function.update x j ξ)) *
        (-PhiInv (ouU g t (Function.update x j ξ))) *
        ouUx g t (Function.update x j ξ) j +
        ∑ i : Fin (n + 1),
          ouUx g t (Function.update x j ξ) i * ouUxx g t (Function.update x j ξ) i j) /
        bobkovR g t (Function.update x j ξ))
      (((((-PhiInv (ouU g t x)) ^ 2 - 1) * ouUx g t x j ^ 2 +
          Iprof (ouU g t x) * (-PhiInv (ouU g t x)) * ouUxx g t x j j +
          ∑ i : Fin (n + 1), (ouUxx g t x i j ^ 2 + ouUx g t x i * ouUxxx g t x i j)) *
          bobkovR g t (Function.update x j (x j)) -
        (Iprof (ouU g t (Function.update x j (x j))) *
          (-PhiInv (ouU g t (Function.update x j (x j)))) *
          ouUx g t (Function.update x j (x j)) j +
          ∑ i : Fin (n + 1),
            ouUx g t (Function.update x j (x j)) i * ouUxx g t (Function.update x j (x j)) i j) *
          bobkovRx g t x j) /
        bobkovR g t (Function.update x j (x j)) ^ 2) (x j) :=
    hnum.div hden (by simpa [Function.update_eq_self] using hRne)
  rw [Function.update_eq_self] at hdiv
  have hN_eq : Iprof (ouU g t x) * (-PhiInv (ouU g t x)) * ouUx g t x j +
      ∑ i : Fin (n + 1), ouUx g t x i * ouUxx g t x i j =
      bobkovR g t x * bobkovRx g t x j := (mul_div_cancel₀ _ hRne).symm
  have heq : (((( -PhiInv (ouU g t x)) ^ 2 - 1) * ouUx g t x j ^ 2 +
      Iprof (ouU g t x) * (-PhiInv (ouU g t x)) * ouUxx g t x j j +
      ∑ i : Fin (n + 1), (ouUxx g t x i j ^ 2 + ouUx g t x i * ouUxxx g t x i j)) *
        bobkovR g t x -
      (Iprof (ouU g t x) * (-PhiInv (ouU g t x)) * ouUx g t x j +
        ∑ i : Fin (n + 1), ouUx g t x i * ouUxx g t x i j) * bobkovRx g t x j) /
      bobkovR g t x ^ 2 = bobkovRxx g t x j := by
    rw [hN_eq]
    unfold bobkovRxx
    field_simp [hRne]
  rwa [heq] at hdiv

/-- Uniform spatial bounds on ouUx, ouUxx, ouUxxx for t ≥ t0 > 0. -/
lemma ou_spatial_bounds {n : ℕ} {g : PiSpace n → ℝ} {t0 : ℝ}
    (ht0 : 0 < t0) (hg_m : Measurable g) (hg_b : ∀ z, |g z| ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, t0 ≤ t → ∀ x : PiSpace n,
      (∀ i, |ouUx g t x i| ≤ K) ∧
      (∀ i j, |ouUxx g t x i j| ≤ K) ∧
      (∀ i j, |ouUxxx g t x i j| ≤ K) := by
  have hR_le : ∀ t : ℝ, t0 ≤ t → ouR t ≤ (ouS t0)⁻¹ := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht0 ht
    have hs_ge : ouS t0 ≤ ouS t := by
      unfold ouS
      exact Real.sqrt_le_sqrt (by linarith [Real.exp_le_exp.mpr (show -2 * t ≤ -2 * t0 by linarith)])
    unfold ouR
    rw [div_eq_mul_inv]
    calc ouA t * (ouS t)⁻¹ ≤ 1 * (ouS t0)⁻¹ :=
          mul_le_mul (ouA_le_one ht_pos.le) (inv_anti₀ (ouS_pos ht0) hs_ge)
            (inv_nonneg.mpr (ouS_pos ht_pos).le) zero_le_one
      _ = (ouS t0)⁻¹ := one_mul _
  let B := max 1 (ouS t0)⁻¹
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB0 : 0 ≤ B := by linarith
  have hB13 : B ≤ 4 * B ^ 3 := by
    have : B ≤ B ^ 3 := by
      calc B = B * 1 := (mul_one B).symm
        _ ≤ B * B ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hB1) hB0
        _ = B ^ 3 := by ring
    linarith
  have hB23 : B ^ 2 ≤ 4 * B ^ 3 := by
    have : B ^ 2 ≤ B ^ 3 := by
      calc B ^ 2 = B ^ 2 * 1 := (mul_one _).symm
        _ ≤ B ^ 2 * B := mul_le_mul_of_nonneg_left hB1 (sq_nonneg _)
        _ = B ^ 3 := by ring
    linarith [sq_nonneg B]
  -- Helper: bound |∫ H(y) * g(ouA t • x + ouS t • y)| by ∫ |H(y)|
  have hint_abs : ∀ (t : ℝ) (x : PiSpace n) (H : PiSpace n → ℝ),
      Measurable H → Integrable (fun y => |H y|) (γPi n) →
      |∫ y : PiSpace n, H y * g (ouA t • x + ouS t • y) ∂(γPi n)| ≤
        ∫ y : PiSpace n, |H y| ∂(γPi n) := by
    intro t x H hHm hHi
    refine le_trans abs_integral_le_integral_abs (integral_mono ?_ hHi fun y => ?_)
    · exact hHi.mono' ((hHm.mul (hg_m.comp (by fun_prop))).abs.aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_abs, abs_mul]
          calc |H y| * |g _| ≤ |H y| * 1 := mul_le_mul_of_nonneg_left (hg_b _) (abs_nonneg _)
            _ = |H y| := mul_one _)
    · rw [abs_mul]
      calc |H y| * |g _| ≤ |H y| * 1 := mul_le_mul_of_nonneg_left (hg_b _) (abs_nonneg _)
        _ = |H y| := mul_one _
  let m1 : Fin (n + 1) → ℝ := fun i => ∫ y : PiSpace n, |y i| ∂(γPi n)
  let m2 : Fin (n + 1) → ℝ := fun i => ∫ y : PiSpace n, |y i| ^ 2 ∂(γPi n)
  let m3 : Fin (n + 1) → ℝ := fun i => ∫ y : PiSpace n, |y i| ^ 3 ∂(γPi n)
  let m11 : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j => ∫ y : PiSpace n, |y i| * |y j| ∂(γPi n)
  let m12 : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j => ∫ y : PiSpace n, |y i| * |y j| ^ 2 ∂(γPi n)
  have hm1_0 : ∀ i, 0 ≤ m1 i := fun i => integral_nonneg fun y => abs_nonneg _
  have hm2_0 : ∀ i, 0 ≤ m2 i := fun i => integral_nonneg fun y => sq_nonneg _
  have hm3_0 : ∀ i, 0 ≤ m3 i := fun i => integral_nonneg fun y => pow_nonneg (abs_nonneg _) 3
  have hm11_0 : ∀ i j, 0 ≤ m11 i j := fun i j => integral_nonneg fun y => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hm12_0 : ∀ i j, 0 ≤ m12 i j := fun i j => integral_nonneg fun y => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  let Mom := 1 + (∑ i, m1 i) + (∑ i, m2 i) + (∑ i, m3 i) +
    (∑ i, ∑ j, m11 i j) + (∑ i, ∑ j, m12 i j)
  have hMom0 : 1 ≤ Mom := by
    have s1 : 0 ≤ ∑ i, m1 i := Finset.sum_nonneg fun i _ => hm1_0 i
    have s2 : 0 ≤ ∑ i, m2 i := Finset.sum_nonneg fun i _ => hm2_0 i
    have s3 : 0 ≤ ∑ i, m3 i := Finset.sum_nonneg fun i _ => hm3_0 i
    have s4 : 0 ≤ ∑ i, ∑ j, m11 i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hm11_0 i j
    have s5 : 0 ≤ ∑ i, ∑ j, m12 i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hm12_0 i j
    unfold Mom; linarith
  have hm1_le : ∀ i, m1 i ≤ Mom := fun i => by
    have h := Finset.single_le_sum (fun k _ => hm1_0 k) (Finset.mem_univ i)
    have s2 : 0 ≤ ∑ k, m2 k := Finset.sum_nonneg fun k _ => hm2_0 k
    have s3 : 0 ≤ ∑ k, m3 k := Finset.sum_nonneg fun k _ => hm3_0 k
    have s4 : 0 ≤ ∑ k, ∑ j, m11 k j := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => hm11_0 k j
    have s5 : 0 ≤ ∑ k, ∑ j, m12 k j := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => hm12_0 k j
    unfold Mom; linarith
  have hm2_le : ∀ i, m2 i + 1 ≤ Mom := fun i => by
    have h := Finset.single_le_sum (fun k _ => hm2_0 k) (Finset.mem_univ i)
    have s1 : 0 ≤ ∑ k, m1 k := Finset.sum_nonneg fun k _ => hm1_0 k
    have s3 : 0 ≤ ∑ k, m3 k := Finset.sum_nonneg fun k _ => hm3_0 k
    have s4 : 0 ≤ ∑ k, ∑ j, m11 k j := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => hm11_0 k j
    have s5 : 0 ≤ ∑ k, ∑ j, m12 k j := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => hm12_0 k j
    unfold Mom; linarith
  have hm3_le : ∀ i, m3 i + 3 * m1 i ≤ 4 * Mom := fun i => by
    have h1 := hm1_le i
    have h3 : m3 i ≤ Mom := by
      have h := Finset.single_le_sum (fun k _ => hm3_0 k) (Finset.mem_univ i)
      have s1 : 0 ≤ ∑ k, m1 k := Finset.sum_nonneg fun k _ => hm1_0 k
      have s2 : 0 ≤ ∑ k, m2 k := Finset.sum_nonneg fun k _ => hm2_0 k
      have s4 : 0 ≤ ∑ k, ∑ j, m11 k j := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => hm11_0 k j
      have s5 : 0 ≤ ∑ k, ∑ j, m12 k j := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => hm12_0 k j
      unfold Mom; linarith
    linarith
  have hm11_le : ∀ i j, m11 i j ≤ Mom := fun i j => by
    have hj := Finset.single_le_sum (fun k _ => hm11_0 i k) (Finset.mem_univ j)
    have hi := Finset.single_le_sum (f := fun k => ∑ l, m11 k l)
      (fun k _ => Finset.sum_nonneg fun l _ => hm11_0 k l) (Finset.mem_univ i)
    have s1 : 0 ≤ ∑ k, m1 k := Finset.sum_nonneg fun k _ => hm1_0 k
    have s2 : 0 ≤ ∑ k, m2 k := Finset.sum_nonneg fun k _ => hm2_0 k
    have s3 : 0 ≤ ∑ k, m3 k := Finset.sum_nonneg fun k _ => hm3_0 k
    have s5 : 0 ≤ ∑ k, ∑ l, m12 k l := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => hm12_0 k l
    unfold Mom; linarith
  have hm12_le : ∀ i j, m12 i j + m1 i ≤ 4 * Mom := fun i j => by
    have h1 := hm1_le i
    have hj := Finset.single_le_sum (fun k _ => hm12_0 i k) (Finset.mem_univ j)
    have hi := Finset.single_le_sum (f := fun k => ∑ l, m12 k l)
      (fun k _ => Finset.sum_nonneg fun l _ => hm12_0 k l) (Finset.mem_univ i)
    have s1 : 0 ≤ ∑ k, m1 k := Finset.sum_nonneg fun k _ => hm1_0 k
    have s2 : 0 ≤ ∑ k, m2 k := Finset.sum_nonneg fun k _ => hm2_0 k
    have s3 : 0 ≤ ∑ k, m3 k := Finset.sum_nonneg fun k _ => hm3_0 k
    have s4 : 0 ≤ ∑ k, ∑ l, m11 k l := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => hm11_0 k l
    have h12 : m12 i j ≤ Mom := by unfold Mom; linarith
    linarith
  refine ⟨4 * B ^ 3 * Mom, by positivity, fun t ht x => ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ht0 ht
  have hR0 : 0 ≤ ouR t := div_nonneg (ouA_pos t).le (ouS_pos ht_pos).le
  have hRB : ouR t ≤ B := le_trans (hR_le t ht) (le_max_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [ouUx_eq_expectation g ht_pos x i, abs_mul, abs_of_nonneg hR0]
    have hi1 : Integrable (fun y : PiSpace n => |y i|) (γPi n) := by
      simpa using integrable_γPi_coord_pow (n := n) i 1
    have h1 := hint_abs t x (fun y => y i) (continuous_apply i).measurable hi1
    calc ouR t * |∫ y : PiSpace n, y i * g (ouA t • x + ouS t • y) ∂(γPi n)|
        ≤ B * Mom := mul_le_mul hRB (le_trans h1 (hm1_le i)) (abs_nonneg _) hB0
      _ ≤ (4 * B ^ 3) * Mom := mul_le_mul_of_nonneg_right hB13 (by linarith)
      _ = 4 * B ^ 3 * Mom := rfl
  · intro i j
    rw [ouUxx_eq_expectation g ht_pos x i j, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hle : |∫ y : PiSpace n,
        (if i = j then y i ^ 2 - 1 else y i * y j) * g (ouA t • x + ouS t • y) ∂(γPi n)| ≤ Mom := by
      split_ifs
      · have hdom : Integrable (fun y : PiSpace n => |y i| ^ 2 + 1) (γPi n) :=
          (integrable_γPi_coord_pow i 2).add (integrable_const 1)
        have hi : Integrable (fun y : PiSpace n => |y i ^ 2 - 1|) (γPi n) :=
          hdom.mono' ((((continuous_apply i).pow 2).sub continuous_const).abs.aestronglyMeasurable)
            (Eventually.of_forall fun y => by
              rw [Real.norm_eq_abs, abs_abs]
              calc |y i ^ 2 - 1| ≤ |y i ^ 2| + |1| := abs_sub _ _
                _ = |y i| ^ 2 + 1 := by rw [abs_pow, abs_one])
        have h1 := hint_abs t x (fun y => y i ^ 2 - 1)
          (((continuous_apply i).pow 2).sub continuous_const).measurable hi
        have h2 : ∫ y : PiSpace n, |y i ^ 2 - 1| ∂(γPi n) ≤ m2 i + 1 := by
          have h := integral_mono hi hdom fun y => by
            calc |y i ^ 2 - 1| ≤ |y i ^ 2| + |1| := abs_sub _ _
              _ = |y i| ^ 2 + 1 := by rw [abs_pow, abs_one]
          rw [integral_add (integrable_γPi_coord_pow i 2) (integrable_const 1)] at h
          simpa [m2] using h
        exact le_trans (le_trans h1 h2) (hm2_le i)
      · have hi : Integrable (fun y : PiSpace n => |y i * y j|) (γPi n) := by
          simpa [abs_mul] using integrable_γPi_coord_mul i j 1 1
        have h1 := hint_abs t x (fun y => y i * y j)
          ((continuous_apply i).mul (continuous_apply j)).measurable hi
        simpa [abs_mul, m11] using le_trans h1 (by simpa [abs_mul, m11] using hm11_le i j)
    calc ouR t ^ 2 * |∫ y : PiSpace n,
          (if i = j then y i ^ 2 - 1 else y i * y j) * g (ouA t • x + ouS t • y) ∂(γPi n)|
        ≤ B ^ 2 * Mom := mul_le_mul (pow_le_pow_left₀ hR0 hRB 2) hle (abs_nonneg _) (sq_nonneg _)
      _ ≤ (4 * B ^ 3) * Mom := mul_le_mul_of_nonneg_right hB23 (by linarith)
      _ = 4 * B ^ 3 * Mom := rfl
  · intro i j
    rw [ouUxxx_eq_expectation g ht_pos x i j, abs_mul, abs_of_nonneg (pow_nonneg hR0 3)]
    have hle : |∫ y : PiSpace n,
        (if i = j then y i ^ 3 - 3 * y i else y i * (y j ^ 2 - 1)) *
          g (ouA t • x + ouS t • y) ∂(γPi n)| ≤ 4 * Mom := by
      split_ifs
      · have hi1 : Integrable (fun y : PiSpace n => |y i|) (γPi n) := by
          simpa using integrable_γPi_coord_pow i 1
        have hdom : Integrable (fun y : PiSpace n => |y i| ^ 3 + 3 * |y i|) (γPi n) :=
          (integrable_γPi_coord_pow i 3).add (hi1.const_mul 3)
        have hi : Integrable (fun y : PiSpace n => |y i ^ 3 - 3 * y i|) (γPi n) :=
          hdom.mono' ((((continuous_apply i).pow 3).sub ((continuous_apply i).const_mul 3)).abs.aestronglyMeasurable)
            (Eventually.of_forall fun y => by
              rw [Real.norm_eq_abs, abs_abs]
              calc |y i ^ 3 - 3 * y i| ≤ |y i ^ 3| + |3 * y i| := abs_sub _ _
                _ = |y i| ^ 3 + 3 * |y i| := by
                    rw [abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)])
        have h1 := hint_abs t x (fun y => y i ^ 3 - 3 * y i)
          (((continuous_apply i).pow 3).sub ((continuous_apply i).const_mul 3)).measurable hi
        have h2 : ∫ y : PiSpace n, |y i ^ 3 - 3 * y i| ∂(γPi n) ≤ m3 i + 3 * m1 i := by
          have h := integral_mono hi hdom fun y => by
            calc |y i ^ 3 - 3 * y i| ≤ |y i ^ 3| + |3 * y i| := abs_sub _ _
              _ = |y i| ^ 3 + 3 * |y i| := by
                  rw [abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          rw [integral_add (integrable_γPi_coord_pow i 3) (hi1.const_mul 3), integral_const_mul] at h
          exact h
        exact le_trans (le_trans h1 h2) (hm3_le i)
      · have hi12 : Integrable (fun y : PiSpace n => |y i| * |y j| ^ 2) (γPi n) := by
          simpa using integrable_γPi_coord_mul i j 1 2
        have hi1 : Integrable (fun y : PiSpace n => |y i|) (γPi n) := by
          simpa using integrable_γPi_coord_pow i 1
        have hdom : Integrable (fun y : PiSpace n => |y i| * |y j| ^ 2 + |y i|) (γPi n) :=
          hi12.add hi1
        have hi : Integrable (fun y : PiSpace n => |y i * (y j ^ 2 - 1)|) (γPi n) :=
          hdom.mono' (((continuous_apply i).mul (((continuous_apply j).pow 2).sub continuous_const)).abs.aestronglyMeasurable)
            (Eventually.of_forall fun y => by
              rw [Real.norm_eq_abs, abs_abs, abs_mul]
              have htri : |y j ^ 2 - 1| ≤ |y j| ^ 2 + 1 := by
                calc |y j ^ 2 - 1| ≤ |y j ^ 2| + |1| := abs_sub _ _
                  _ = |y j| ^ 2 + 1 := by rw [abs_pow, abs_one]
              calc |y i| * |y j ^ 2 - 1| ≤ |y i| * (|y j| ^ 2 + 1) :=
                    mul_le_mul_of_nonneg_left htri (abs_nonneg _)
                _ = |y i| * |y j| ^ 2 + |y i| := by ring)
        have h1 := hint_abs t x (fun y => y i * (y j ^ 2 - 1))
          ((continuous_apply i).mul (((continuous_apply j).pow 2).sub continuous_const)).measurable hi
        have h2 : ∫ y : PiSpace n, |y i * (y j ^ 2 - 1)| ∂(γPi n) ≤ m12 i j + m1 i := by
          have h := integral_mono hi hdom fun y => by
            rw [abs_mul]
            have htri : |y j ^ 2 - 1| ≤ |y j| ^ 2 + 1 := by
              calc |y j ^ 2 - 1| ≤ |y j ^ 2| + |1| := abs_sub _ _
                _ = |y j| ^ 2 + 1 := by rw [abs_pow, abs_one]
            calc |y i| * |y j ^ 2 - 1| ≤ |y i| * (|y j| ^ 2 + 1) :=
                  mul_le_mul_of_nonneg_left htri (abs_nonneg _)
              _ = |y i| * |y j| ^ 2 + |y i| := by ring
          rw [integral_add hi12 hi1] at h
          exact h
        exact le_trans (le_trans h1 h2) (hm12_le i j)
    calc ouR t ^ 3 * |∫ y : PiSpace n,
          (if i = j then y i ^ 3 - 3 * y i else y i * (y j ^ 2 - 1)) *
            g (ouA t • x + ouS t • y) ∂(γPi n)|
        ≤ B ^ 3 * (4 * Mom) :=
          mul_le_mul (pow_le_pow_left₀ hR0 hRB 3) hle (abs_nonneg _) (by positivity)
      _ = 4 * B ^ 3 * Mom := by ring

/-- Uniform spatial and linear-growth bounds on Bobkov quantities for t ≥ t0 > 0. -/
lemma bobkov_bounds {n : ℕ} {g : PiSpace n → ℝ} {ε t0 : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (ht0 : 0 < t0)
    (hg_m : Measurable g) (hg_lo : ∀ z, ε ≤ g z) (hg_hi : ∀ z, g z ≤ 1 - ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, t0 ≤ t → ∀ x : PiSpace n,
      bobkovR g t x ≤ M ∧
      (∀ j, |bobkovRx g t x j| ≤ M) ∧
      (∀ j, |bobkovRxx g t x j| ≤ M) ∧
      |bobkovRt g t x| ≤ M * (1 + ∑ l : Fin (n + 1), |x l|) := by
  have hg_b : ∀ z, |g z| ≤ 1 := fun z => abs_le.mpr ⟨by linarith [hg_lo z], by linarith [hg_hi z]⟩
  obtain ⟨K, hK0, hK⟩ := ou_spatial_bounds ht0 hg_m hg_b
  have hK_ux : ∀ t : ℝ, t0 ≤ t → ∀ x : PiSpace n, ∀ i, |ouUx g t x i| ≤ K :=
    fun t ht x i => (hK t ht x).1 i
  have hK_uxx : ∀ t : ℝ, t0 ≤ t → ∀ x : PiSpace n, ∀ i j, |ouUxx g t x i j| ≤ K :=
    fun t ht x i j => (hK t ht x).2.1 i j
  have hK_uxxx : ∀ t : ℝ, t0 ≤ t → ∀ x : PiSpace n, ∀ i j, |ouUxxx g t x i j| ≤ K :=
    fun t ht x i j => (hK t ht x).2.2 i j
  -- Now bound bobkovR, bobkovRx, bobkovRxx, bobkovRt using Iprof ε ≤ bobkovR and |PhiInv u| ≤ |PhiInv ε|
  let I0 := Iprof ε
  have hI0 : 0 < I0 := Iprof_pos ε
  let Q := |PhiInv ε|
  have hQ0 : 0 ≤ Q := abs_nonneg _
  have hPhiInv_le : ∀ t : ℝ, t0 ≤ t → ∀ x : PiSpace n, |PhiInv (ouU g t x)| ≤ Q := by
    intro t ht x
    have ht_pos : 0 < t := lt_of_lt_of_le ht0 ht
    have hmem := ouU_mem_Icc hg_m hg_lo hg_hi ht_pos x
    have hε_mem : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε0, by linarith⟩
    have h1ε_mem : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hu_mem : ouU g t x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hlo : PhiInv ε ≤ PhiInv (ouU g t x) := by
      rcases eq_or_lt_of_le hmem.1 with h | h
      · rw [h]
      · exact (strictMonoOn_PhiInv hε_mem hu_mem h).le
    have hhi : PhiInv (ouU g t x) ≤ PhiInv (1 - ε) := by
      rcases eq_or_lt_of_le hmem.2 with h | h
      · rw [h]
      · exact (strictMonoOn_PhiInv hu_mem h1ε_mem h).le
    rw [PhiInv_one_sub hε_mem] at hhi
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (PhiInv ε), le_abs_self (PhiInv ε)]
  have hR_ge : ∀ t : ℝ, t0 ≤ t → ∀ x : PiSpace n, I0 ≤ bobkovR g t x := by
    intro t ht x
    have ht_pos : 0 < t := lt_of_lt_of_le ht0 ht
    have hmem := ouU_mem_Icc hg_m hg_lo hg_hi ht_pos x
    have hIge := Iprof_ge_on_Icc hε0 hε1 hmem
    unfold bobkovR
    have hsum0 : 0 ≤ ∑ i : Fin (n + 1), ouUx g t x i ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    calc I0 ≤ Iprof (ouU g t x) := hIge
      _ = Real.sqrt (Iprof (ouU g t x) ^ 2) := (Real.sqrt_sq (Iprof_pos _).le).symm
      _ ≤ Real.sqrt (Iprof (ouU g t x) ^ 2 + ∑ i : Fin (n + 1), ouUx g t x i ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
  let N : ℝ := (n + 1 : ℕ)
  have hN1 : 1 ≤ N := by unfold N; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  let M1 := 1 + N * K
  let M2 := (Q * K + N * K ^ 2) / I0
  let M3 := ((Q ^ 2 + 1) * K ^ 2 + Q * K + 2 * N * K ^ 2 + M2 ^ 2) / I0
  let M4 := (Q * (N * K) + N * K * ((N + 1) * K)) / I0
  let M := max (max M1 M2) (max M3 M4)
  have hM1 : 0 ≤ M1 := by positivity
  refine ⟨M, le_trans hM1 (le_trans (le_max_left _ _) (le_max_left _ _)), fun t ht x => ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ht0 ht
  have hRge := hR_ge t ht x
  have hQ := hPhiInv_le t ht x
  have hIu : Iprof (ouU g t x) ≤ 1 := Iprof_le_one _
  have hIu0 : 0 ≤ Iprof (ouU g t x) := (Iprof_pos _).le
  have hR_le_M1 : bobkovR g t x ≤ M1 := by
    unfold bobkovR
    have hsum : ∑ i : Fin (n + 1), ouUx g t x i ^ 2 ≤ N * K ^ 2 := by
      calc ∑ i : Fin (n + 1), ouUx g t x i ^ 2
          ≤ ∑ _i : Fin (n + 1), K ^ 2 := Finset.sum_le_sum fun i _ => by
              rw [← sq_abs (ouUx g t x i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hK_ux t ht x i) 2
        _ = N * K ^ 2 := by simp [N]
    have hsq : Iprof (ouU g t x) ^ 2 + ∑ i : Fin (n + 1), ouUx g t x i ^ 2 ≤ M1 ^ 2 := by
      have h1 : Iprof (ouU g t x) ^ 2 ≤ 1 := by nlinarith
      have hNK : N * K ^ 2 ≤ (N * K) ^ 2 := by
        rw [mul_pow]
        have hNN : N ≤ N ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right hNN (sq_nonneg K)
      unfold M1; nlinarith [show 0 ≤ N * K by positivity]
    exact Real.sqrt_le_iff.mpr ⟨hM1, hsq⟩
  have hRx_le_M2 : ∀ j, |bobkovRx g t x j| ≤ M2 := by
    intro j
    unfold bobkovRx
    rw [abs_div, abs_of_pos (bobkovR_pos g t x)]
    have hnum : |Iprof (ouU g t x) * (-PhiInv (ouU g t x)) * ouUx g t x j +
        ∑ i : Fin (n + 1), ouUx g t x i * ouUxx g t x i j| ≤ Q * K + N * K ^ 2 := by
      have h1 : |Iprof (ouU g t x) * (-PhiInv (ouU g t x)) * ouUx g t x j| ≤ Q * K := by
        rw [abs_mul, abs_mul, abs_of_nonneg hIu0, abs_neg]
        calc Iprof (ouU g t x) * |PhiInv (ouU g t x)| * |ouUx g t x j|
            ≤ 1 * Q * K := mul_le_mul (mul_le_mul hIu hQ (abs_nonneg _) zero_le_one)
              (hK_ux t ht x j) (abs_nonneg _) (by positivity)
          _ = Q * K := by ring
      have h2 : |∑ i : Fin (n + 1), ouUx g t x i * ouUxx g t x i j| ≤ N * K ^ 2 := by
        calc |∑ i : Fin (n + 1), ouUx g t x i * ouUxx g t x i j|
            ≤ ∑ i : Fin (n + 1), |ouUx g t x i * ouUxx g t x i j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin (n + 1), K ^ 2 := Finset.sum_le_sum fun i _ => by
              rw [abs_mul, sq]; exact mul_le_mul (hK_ux t ht x i) (hK_uxx t ht x i j) (abs_nonneg _) hK0
          _ = N * K ^ 2 := by simp [N]
      exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
    exact div_le_div₀ (by positivity) hnum hI0 hRge
  have hRxx_le_M3 : ∀ j, |bobkovRxx g t x j| ≤ M3 := by
    intro j
    unfold bobkovRxx
    rw [abs_div, abs_of_pos (bobkovR_pos g t x)]
    have h1 : |((-PhiInv (ouU g t x)) ^ 2 - 1) * ouUx g t x j ^ 2| ≤ (Q ^ 2 + 1) * K ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (ouUx g t x j))]
      have ha : |(-PhiInv (ouU g t x)) ^ 2 - 1| ≤ Q ^ 2 + 1 := by
        calc |(-PhiInv (ouU g t x)) ^ 2 - 1|
            ≤ |(-PhiInv (ouU g t x)) ^ 2| + |1| := abs_sub _ _
          _ = |PhiInv (ouU g t x)| ^ 2 + 1 := by rw [abs_pow, abs_neg, abs_one]
          _ ≤ Q ^ 2 + 1 := by gcongr
      have hb : ouUx g t x j ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs (ouUx g t x j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hK_ux t ht x j) 2
      exact mul_le_mul ha hb (sq_nonneg _) (by positivity)
    have h2 : |Iprof (ouU g t x) * (-PhiInv (ouU g t x)) * ouUxx g t x j j| ≤ Q * K := by
      rw [abs_mul, abs_mul, abs_of_nonneg hIu0, abs_neg]
      calc Iprof (ouU g t x) * |PhiInv (ouU g t x)| * |ouUxx g t x j j|
          ≤ 1 * Q * K := mul_le_mul (mul_le_mul hIu hQ (abs_nonneg _) zero_le_one)
            (hK_uxx t ht x j j) (abs_nonneg _) (by positivity)
        _ = Q * K := by ring
    have h3 : |∑ i : Fin (n + 1), (ouUxx g t x i j ^ 2 + ouUx g t x i * ouUxxx g t x i j)| ≤
        2 * N * K ^ 2 := by
      calc |∑ i : Fin (n + 1), (ouUxx g t x i j ^ 2 + ouUx g t x i * ouUxxx g t x i j)|
          ≤ ∑ i : Fin (n + 1), |ouUxx g t x i j ^ 2 + ouUx g t x i * ouUxxx g t x i j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (n + 1), (2 * K ^ 2) := Finset.sum_le_sum fun i _ => by
            have ha : |ouUxx g t x i j ^ 2| ≤ K ^ 2 := by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hK_uxx t ht x i j) 2
            have hb : |ouUx g t x i * ouUxxx g t x i j| ≤ K ^ 2 := by
              rw [abs_mul, sq]; exact mul_le_mul (hK_ux t ht x i) (hK_uxxx t ht x i j) (abs_nonneg _) hK0
            linarith [abs_add_le (ouUxx g t x i j ^ 2) (ouUx g t x i * ouUxxx g t x i j)]
        _ = 2 * N * K ^ 2 := by simp [N]; ring
    have h4 : |bobkovRx g t x j ^ 2| ≤ M2 ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hRx_le_M2 j) 2
    have hnum : |((-PhiInv (ouU g t x)) ^ 2 - 1) * ouUx g t x j ^ 2 +
        Iprof (ouU g t x) * (-PhiInv (ouU g t x)) * ouUxx g t x j j +
        (∑ i : Fin (n + 1), (ouUxx g t x i j ^ 2 + ouUx g t x i * ouUxxx g t x i j)) -
        bobkovRx g t x j ^ 2| ≤ (Q ^ 2 + 1) * K ^ 2 + Q * K + 2 * N * K ^ 2 + M2 ^ 2 := by
      have s1 := abs_sub
        (((-PhiInv (ouU g t x)) ^ 2 - 1) * ouUx g t x j ^ 2 +
          Iprof (ouU g t x) * (-PhiInv (ouU g t x)) * ouUxx g t x j j +
          ∑ i : Fin (n + 1), (ouUxx g t x i j ^ 2 + ouUx g t x i * ouUxxx g t x i j))
        (bobkovRx g t x j ^ 2)
      have s2 := abs_add_le
        (((-PhiInv (ouU g t x)) ^ 2 - 1) * ouUx g t x j ^ 2 +
          Iprof (ouU g t x) * (-PhiInv (ouU g t x)) * ouUxx g t x j j)
        (∑ i : Fin (n + 1), (ouUxx g t x i j ^ 2 + ouUx g t x i * ouUxxx g t x i j))
      have s3 := abs_add_le
        (((-PhiInv (ouU g t x)) ^ 2 - 1) * ouUx g t x j ^ 2)
        (Iprof (ouU g t x) * (-PhiInv (ouU g t x)) * ouUxx g t x j j)
      linarith
    exact div_le_div₀ (by positivity) hnum hI0 hRge
  have hRt_le_M4 : |bobkovRt g t x| ≤ M4 * (1 + ∑ l : Fin (n + 1), |x l|) := by
    let Sx := ∑ l : Fin (n + 1), |x l|
    have hSx0 : 0 ≤ Sx := Finset.sum_nonneg fun l _ => abs_nonneg _
    have hut : |ouUt g t x| ≤ N * K * (1 + Sx) := by
      rw [ouUt_eq_pde hg_m hg_b ht_pos x]
      calc |∑ j : Fin (n + 1), (ouUxx g t x j j - x j * ouUx g t x j)|
          ≤ ∑ j : Fin (n + 1), |ouUxx g t x j j - x j * ouUx g t x j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin (n + 1), (K + |x j| * K) := Finset.sum_le_sum fun j _ => by
            have h1 := abs_sub (ouUxx g t x j j) (x j * ouUx g t x j)
            rw [abs_mul] at h1
            have h2 : |x j| * |ouUx g t x j| ≤ |x j| * K :=
              mul_le_mul_of_nonneg_left (hK_ux t ht x j) (abs_nonneg _)
            linarith [hK_uxx t ht x j j]
        _ = N * K + Sx * K := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.sum_mul]
        _ ≤ N * K * (1 + Sx) := by
            have : Sx * K ≤ N * K * Sx := by
              have : Sx ≤ N * Sx := le_mul_of_one_le_left hSx0 hN1
              calc Sx * K ≤ (N * Sx) * K := mul_le_mul_of_nonneg_right this hK0
                _ = N * K * Sx := by ring
            linarith
    have hutx : ∀ i, |ouUtx g t x i| ≤ (N + 1) * K * (1 + Sx) := by
      intro i
      rw [ouUtx_eq_pde hg_m hg_b ht_pos x i]
      have hsum : |∑ j : Fin (n + 1), (ouUxxx g t x i j - x j * ouUxx g t x i j)| ≤ N * K + Sx * K := by
        calc |∑ j : Fin (n + 1), (ouUxxx g t x i j - x j * ouUxx g t x i j)|
            ≤ ∑ j : Fin (n + 1), |ouUxxx g t x i j - x j * ouUxx g t x i j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin (n + 1), (K + |x j| * K) := Finset.sum_le_sum fun j _ => by
              have h1 := abs_sub (ouUxxx g t x i j) (x j * ouUxx g t x i j)
              rw [abs_mul] at h1
              have h2 : |x j| * |ouUxx g t x i j| ≤ |x j| * K :=
                mul_le_mul_of_nonneg_left (hK_uxx t ht x i j) (abs_nonneg _)
              linarith [hK_uxxx t ht x i j]
          _ = N * K + Sx * K := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, ← Finset.sum_mul]
      have htri := abs_sub (∑ j : Fin (n + 1), (ouUxxx g t x i j - x j * ouUxx g t x i j)) (ouUx g t x i)
      have hK_le : K * Sx ≤ (N + 1) * K * Sx := by
        have : (1 : ℝ) ≤ N + 1 := by linarith
        calc K * Sx = 1 * (K * Sx) := (one_mul _).symm
          _ ≤ (N + 1) * (K * Sx) := mul_le_mul_of_nonneg_right this (by positivity)
          _ = (N + 1) * K * Sx := by ring
      linarith [hK_ux t ht x i]
    unfold bobkovRt
    rw [abs_div, abs_of_pos (bobkovR_pos g t x)]
    have h1 : |Iprof (ouU g t x) * (-PhiInv (ouU g t x)) * ouUt g t x| ≤ Q * (N * K) * (1 + Sx) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hIu0, abs_neg]
      calc Iprof (ouU g t x) * |PhiInv (ouU g t x)| * |ouUt g t x|
          ≤ 1 * Q * (N * K * (1 + Sx)) :=
            mul_le_mul (mul_le_mul hIu hQ (abs_nonneg _) zero_le_one) hut (abs_nonneg _) (by positivity)
        _ = Q * (N * K) * (1 + Sx) := by ring
    have h2 : |∑ i : Fin (n + 1), ouUx g t x i * ouUtx g t x i| ≤
        N * K * ((N + 1) * K) * (1 + Sx) := by
      calc |∑ i : Fin (n + 1), ouUx g t x i * ouUtx g t x i|
          ≤ ∑ i : Fin (n + 1), |ouUx g t x i * ouUtx g t x i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (n + 1), (K * ((N + 1) * K * (1 + Sx))) := Finset.sum_le_sum fun i _ => by
            rw [abs_mul]; exact mul_le_mul (hK_ux t ht x i) (hutx i) (abs_nonneg _) hK0
        _ = N * K * ((N + 1) * K) * (1 + Sx) := by simp [N]; ring
    have hnum : |Iprof (ouU g t x) * (-PhiInv (ouU g t x)) * ouUt g t x +
        ∑ i : Fin (n + 1), ouUx g t x i * ouUtx g t x i| ≤
        (Q * (N * K) + N * K * ((N + 1) * K)) * (1 + Sx) := by
      linarith [abs_add_le (Iprof (ouU g t x) * (-PhiInv (ouU g t x)) * ouUt g t x)
        (∑ i : Fin (n + 1), ouUx g t x i * ouUtx g t x i)]
    calc |Iprof (ouU g t x) * (-PhiInv (ouU g t x)) * ouUt g t x +
          ∑ i : Fin (n + 1), ouUx g t x i * ouUtx g t x i| / bobkovR g t x
        ≤ ((Q * (N * K) + N * K * ((N + 1) * K)) * (1 + Sx)) / I0 :=
          div_le_div₀ (by positivity) hnum hI0 hRge
      _ = M4 * (1 + Sx) := by unfold M4; ring
  refine ⟨le_trans hR_le_M1 (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun j => le_trans (hRx_le_M2 j) (le_trans (le_max_right _ _) (le_max_left _ _)),
    fun j => le_trans (hRxx_le_M3 j) (le_trans (le_max_left _ _) (le_max_right _ _)),
    le_trans hRt_le_M4 (mul_le_mul_of_nonneg_right
      (le_trans (le_max_right _ _) (le_max_right _ _))
      (add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => abs_nonneg _)))⟩

/-- Multi-dimensional Stein lemma for coordinate j under γPi n. -/
lemma stein_γPi_coord {n : ℕ} (j : Fin (n + 1)) {F' F'' : PiSpace n → ℝ}
    (hF'' : ∀ x, HasDerivAt (fun ξ => F' (Function.update x j ξ)) (F'' x) (x j))
    (hcont_slice : ∀ x, Continuous (fun ξ => F'' (Function.update x j ξ)))
    (hbdd : ∃ C : ℝ, ∀ x, |F' x| ≤ C)
    (hint : Integrable (fun x : PiSpace n => F'' x - x j * F' x) (γPi n)) :
    ∫ x : PiSpace n, (F'' x - x j * F' x) ∂(γPi n) = 0 := by
  let p : Fin (n + 1) → Prop := fun l => l = j
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (n + 1) => ℝ) p
  have hmp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin (n + 1) => gaussianReal 0 1) p
  let G : PiSpace n → ℝ := fun x => F'' x - x j * F' x
  have hGe : (fun x : PiSpace n => G (e.symm (e x))) = G :=
    funext fun x => congrArg G (e.symm_apply_apply x)
  have hcomp := hmp.integral_comp e.measurableEmbedding (fun q => G (e.symm q))
  rw [hGe] at hcomp
  have hint_p := (hmp.integrable_comp_emb e.measurableEmbedding (g := fun q => G (e.symm q))).mp
    (by change Integrable (fun x : PiSpace n => G (e.symm (e x))) (γPi n); rwa [hGe])
  change integral (Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1)) G = 0
  rw [hcomp, integral_prod_symm _ hint_p]
  refine integral_eq_zero_of_ae ?_
  have hae_int := hint_p.prod_left_ae
  filter_upwards [hae_int] with y hy
  let hU : Unique {l : Fin (n + 1) // p l} :=
    { default := ⟨j, rfl⟩
      uniq := fun ⟨l, hl⟩ => Subtype.ext hl }
  let e1 : ℝ ≃ᵐ ({l : Fin (n + 1) // p l} → ℝ) :=
    (@MeasurableEquiv.funUnique {l : Fin (n + 1) // p l} ℝ hU _).symm
  let μj : Measure ({l : Fin (n + 1) // p l} → ℝ) :=
    @Measure.pi {l : Fin (n + 1) // p l} (fun _ => ℝ) (Subtype.fintype p) _
      (fun _ => gaussianReal 0 1)
  have hmp1 : MeasurePreserving e1 (gaussianReal 0 1) μj := by
    refine ⟨e1.measurable, ?_⟩
    symm
    refine @Measure.pi_eq _ _ (Subtype.fintype p) _ _ _ _ fun s hs => ?_
    rw [Measure.map_apply e1.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e1 ⁻¹' Set.univ.pi s = s ⟨j, rfl⟩ := by
      ext r
      simp only [Set.mem_preimage, Set.mem_univ_pi, e1, MeasurableEquiv.funUnique_symm_apply]
      constructor
      · intro h; exact h ⟨j, rfl⟩
      · intro hr ⟨l, hl⟩; cases hl; exact hr
    rw [hpre, Finset.prod_eq_single ⟨j, rfl⟩]
    · intro ⟨l, hl⟩ _ hne; exfalso; cases hl; exact hne rfl
    · intro h; exact absurd (@Finset.mem_univ _ (Subtype.fintype p) _) h
  change (∫ (x : {l : Fin (n + 1) // p l} → ℝ), G (e.symm (x, y)) ∂μj) = 0
  rw [← hmp1.integral_comp e1.measurableEmbedding]
  have hint1 : Integrable (fun r : ℝ => G (e.symm (e1 r, y))) (gaussianReal 0 1) :=
    (hmp1.integrable_comp_emb e1.measurableEmbedding).mpr hy
  let x0 : PiSpace n := e.symm (e1 0, y)
  have he_upd : ∀ r : ℝ, e.symm (e1 r, y) = Function.update x0 j r := by
    intro r
    ext l
    by_cases hl : l = j
    · subst hl
      simp [e, e1, x0, p, MeasurableEquiv.piEquivPiSubtypeProd]
    · simp [e, e1, x0, p, hl, MeasurableEquiv.piEquivPiSubtypeProd]
  have hG_eq : (fun r : ℝ => G (e.symm (e1 r, y))) =
      fun r => F'' (Function.update x0 j r) - r * F' (Function.update x0 j r) := by
    ext r; rw [he_upd r]; simp [G]
  rw [hG_eq] at hint1 ⊢
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero] at hint1 ⊢
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
    (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  have htoReal : ∀ r : ℝ, (gaussianPDF 0 1 r).toReal = phi r := fun r =>
    ENNReal.toReal_ofReal (phi_nonneg r)
  simp_rw [htoReal, smul_eq_mul, mul_comm (phi _)]
  have hint_vol : Integrable (fun r : ℝ =>
      (F'' (Function.update x0 j r) - r * F' (Function.update x0 j r)) * phi r) volume := by
    let pNN : ℝ → ℝ≥0 := fun r => Real.toNNReal (phi r)
    have hpNN : Measurable pNN := measurable_real_toNNReal.comp measurable_phi
    have hdens : gaussianPDF 0 1 = fun r => (pNN r : ℝ≥0∞) := by ext r; rfl
    rw [hdens, integrable_withDensity_iff_integrable_smul₀ hpNN.aemeasurable] at hint1
    have heq : (fun r : ℝ => pNN r • (F'' (Function.update x0 j r) - r * F' (Function.update x0 j r))) =
        fun r => (F'' (Function.update x0 j r) - r * F' (Function.update x0 j r)) * phi r := by
      ext r
      change (pNN r : ℝ) * _ = _
      rw [Real.coe_toNNReal _ (phi_nonneg r), mul_comm]
    rwa [heq] at hint1
  obtain ⟨C, hC⟩ := hbdd
  refine stein_1d (f' := fun r => F' (Function.update x0 j r))
    (f'' := fun r => F'' (Function.update x0 j r))
    (fun r => by
      have hd := hF'' (Function.update x0 j r)
      have hfn : (fun ξ => F' (Function.update (Function.update x0 j r) j ξ)) =
          fun ξ => F' (Function.update x0 j ξ) := by ext ξ; simp [Function.update_idem]
      rw [Function.update_self, hfn] at hd
      exact hd)
    (hcont_slice x0) ⟨C, fun r => hC _⟩ hint_vol

/-- Bobkov's Gaussian isoperimetric inequality in semigroup form:
for continuous g : PiSpace n → [ε, 1 - ε] and any t > 0,
I(∫ g ∂γ) ≤ ∫ √(I(P_t g)² + ‖∇ P_t g‖²) ∂γ. -/
theorem bobkov_semigroup {n : ℕ} {g : PiSpace n → ℝ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hg_c : Continuous g) (hg_lo : ∀ z, ε ≤ g z) (hg_hi : ∀ z, g z ≤ 1 - ε)
    {t : ℝ} (ht : 0 < t) :
    Iprof (∫ y : PiSpace n, g y ∂(γPi n)) ≤ ∫ x : PiSpace n, bobkovR g t x ∂(γPi n) := by
  have hg_m : Measurable g := hg_c.measurable
  have hg_b : ∀ z, |g z| ≤ 1 := fun z => abs_le.mpr ⟨by linarith [hg_lo z], by linarith [hg_hi z]⟩
  -- Helper: measurability of bobkovR, bobkovRx, bobkovRxx, bobkovRt in x (for fixed τ > 0)
  have hcont_ou : ∀ τ : ℝ, 0 < τ → Continuous (fun x : PiSpace n => ouU g τ x) ∧
      (∀ i, Continuous (fun x : PiSpace n => ouUx g τ x i)) ∧
      (∀ i j, Continuous (fun x : PiSpace n => ouUxx g τ x i j)) ∧
      (∀ i j, Continuous (fun x : PiSpace n => ouUxxx g τ x i j)) := by
    intro τ hτ
    have hcont_y : ∀ (H : PiSpace n → ℝ), Continuous H → Integrable (fun y => |H y|) (γPi n) →
        Continuous (fun x : PiSpace n => ∫ y : PiSpace n, H y * g (ouA τ • x + ouS τ • y) ∂(γPi n)) := by
      intro H hHc hHi
      refine continuous_of_dominated
        (fun x => (hHc.measurable.mul (hg_m.comp (by fun_prop))).aestronglyMeasurable)
        (fun x => Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul]
          calc |H y| * |g _| ≤ |H y| * 1 := mul_le_mul_of_nonneg_left (hg_b _) (abs_nonneg _)
            _ = |H y| := mul_one _)
        hHi (Eventually.of_forall fun y => Continuous.mul continuous_const
          (hg_c.comp ((continuous_id.const_smul (ouA τ)).add continuous_const)))
    refine ⟨?_, ?_, ?_, ?_⟩
    · have heq : (fun x : PiSpace n => ouU g τ x) =
          fun x => ∫ y : PiSpace n, (1 : ℝ) * g (ouA τ • x + ouS τ • y) ∂(γPi n) := by
        ext x; simp [ouU_eq_expectation g hτ x]
      rw [heq]
      exact hcont_y (fun _ => 1) continuous_const (by simp)
    · intro i
      have heq : (fun x : PiSpace n => ouUx g τ x i) =
          fun x => ouR τ * ∫ y : PiSpace n, y i * g (ouA τ • x + ouS τ • y) ∂(γPi n) := by
        ext x; exact ouUx_eq_expectation g hτ x i
      rw [heq]
      exact (hcont_y (fun y => y i) (continuous_apply i)
        (by simpa using integrable_γPi_coord_pow i 1)).const_mul _
    · intro i j
      have heq : (fun x : PiSpace n => ouUxx g τ x i j) =
          fun x => ouR τ ^ 2 * ∫ y : PiSpace n,
            (if i = j then y i ^ 2 - 1 else y i * y j) * g (ouA τ • x + ouS τ • y) ∂(γPi n) := by
        ext x; exact ouUxx_eq_expectation g hτ x i j
      rw [heq]
      refine Continuous.const_mul ?_ _
      split_ifs
      · refine hcont_y (fun y => y i ^ 2 - 1) (by fun_prop) ?_
        have hc : Continuous (fun y : PiSpace n => |y i ^ 2 - 1|) :=
          (((continuous_apply i).pow 2).sub continuous_const).abs
        refine ((integrable_γPi_coord_pow i 2).add (integrable_const 1)).mono'
          hc.aestronglyMeasurable (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_abs]
            calc |y i ^ 2 - 1| ≤ |y i ^ 2| + |1| := abs_sub _ _
              _ = |y i| ^ 2 + 1 := by rw [abs_pow, abs_one])
      · exact hcont_y (fun y => y i * y j) (by fun_prop)
          (by simpa [abs_mul] using integrable_γPi_coord_mul i j 1 1)
    · intro i j
      have heq : (fun x : PiSpace n => ouUxxx g τ x i j) =
          fun x => ouR τ ^ 3 * ∫ y : PiSpace n,
            (if i = j then y i ^ 3 - 3 * y i else y i * (y j ^ 2 - 1)) *
              g (ouA τ • x + ouS τ • y) ∂(γPi n) := by
        ext x; exact ouUxxx_eq_expectation g hτ x i j
      rw [heq]
      refine Continuous.const_mul ?_ _
      split_ifs
      · refine hcont_y (fun y => y i ^ 3 - 3 * y i) (by fun_prop) ?_
        have h1 : Integrable (fun y : PiSpace n => |y i|) (γPi n) := by
          simpa using integrable_γPi_coord_pow i 1
        have hc : Continuous (fun y : PiSpace n => |y i ^ 3 - 3 * y i|) :=
          (((continuous_apply i).pow 3).sub ((continuous_apply i).const_mul 3)).abs
        refine ((integrable_γPi_coord_pow i 3).add (h1.const_mul 3)).mono'
          hc.aestronglyMeasurable (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_abs]
            calc |y i ^ 3 - 3 * y i| ≤ |y i ^ 3| + |3 * y i| := abs_sub _ _
              _ = |y i| ^ 3 + 3 * |y i| := by
                  rw [abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)])
      · refine hcont_y (fun y => y i * (y j ^ 2 - 1)) (by fun_prop) ?_
        have h12 : Integrable (fun y : PiSpace n => |y i| * |y j| ^ 2) (γPi n) := by
          simpa using integrable_γPi_coord_mul i j 1 2
        have h1 : Integrable (fun y : PiSpace n => |y i|) (γPi n) := by
          simpa using integrable_γPi_coord_pow i 1
        have hc : Continuous (fun y : PiSpace n => |y i * (y j ^ 2 - 1)|) :=
          ((continuous_apply i).mul (((continuous_apply j).pow 2).sub continuous_const)).abs
        refine (h12.add h1).mono' hc.aestronglyMeasurable (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_abs, abs_mul]
            have htri : |y j ^ 2 - 1| ≤ |y j| ^ 2 + 1 := by
              calc |y j ^ 2 - 1| ≤ |y j ^ 2| + |1| := abs_sub _ _
                _ = |y j| ^ 2 + 1 := by rw [abs_pow, abs_one]
            calc |y i| * |y j ^ 2 - 1| ≤ |y i| * (|y j| ^ 2 + 1) :=
                  mul_le_mul_of_nonneg_left htri (abs_nonneg _)
              _ = |y i| * |y j| ^ 2 + |y i| := by ring)
  have hcont_bob : ∀ τ : ℝ, 0 < τ →
      Continuous (fun x : PiSpace n => bobkovR g τ x) ∧
      (∀ j, Continuous (fun x : PiSpace n => bobkovRx g τ x j)) ∧
      (∀ j, Continuous (fun x : PiSpace n => bobkovRxx g τ x j)) ∧
      Continuous (fun x : PiSpace n => bobkovRt g τ x) := by
    intro τ hτ
    obtain ⟨hcU, hcUx, hcUxx, hcUxxx⟩ := hcont_ou τ hτ
    have hcPhiInv : Continuous (fun x : PiSpace n => PhiInv (ouU g τ x)) := by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      have hmem := ouU_mem_Icc hg_m hg_lo hg_hi hτ x
      have hoo : ouU g τ x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      exact (continuousOn_PhiInv.continuousAt (isOpen_Ioo.mem_nhds hoo)).comp hcU.continuousAt
    have hcI : Continuous (fun x : PiSpace n => Iprof (ouU g τ x)) := continuous_phi.comp hcPhiInv
    have hcR : Continuous (fun x : PiSpace n => bobkovR g τ x) := by
      unfold bobkovR
      exact Continuous.sqrt ((hcI.pow 2).add (continuous_finsetSum _ fun i _ => (hcUx i).pow 2))
    have hcRx : ∀ j, Continuous (fun x : PiSpace n => bobkovRx g τ x j) := fun j => by
      unfold bobkovRx
      exact (((hcI.mul hcPhiInv.neg).mul (hcUx j)).add
        (continuous_finsetSum _ fun i _ => (hcUx i).mul (hcUxx i j))).div hcR
        fun x => (bobkovR_pos g τ x).ne'
    have hcRxx : ∀ j, Continuous (fun x : PiSpace n => bobkovRxx g τ x j) := fun j => by
      unfold bobkovRxx
      exact (((((hcPhiInv.neg.pow 2).sub continuous_const).mul ((hcUx j).pow 2)).add
        ((hcI.mul hcPhiInv.neg).mul (hcUxx j j))).add
        (continuous_finsetSum _ fun i _ => ((hcUxx i j).pow 2).add
          ((hcUx i).mul (hcUxxx i j))) |>.sub ((hcRx j).pow 2)).div hcR
        fun x => (bobkovR_pos g τ x).ne'
    have hcUt : Continuous (fun x : PiSpace n => ouUt g τ x) := by
      have heq : (fun x : PiSpace n => ouUt g τ x) =
          fun x => ∑ j : Fin (n + 1), (ouUxx g τ x j j - x j * ouUx g τ x j) :=
        funext fun x => ouUt_eq_pde hg_m hg_b hτ x
      rw [heq]
      exact continuous_finsetSum _ fun j _ => (hcUxx j j).sub ((continuous_apply j).mul (hcUx j))
    have hcUtx : ∀ i, Continuous (fun x : PiSpace n => ouUtx g τ x i) := fun i => by
      have heq : (fun x : PiSpace n => ouUtx g τ x i) =
          fun x => (∑ j : Fin (n + 1), (ouUxxx g τ x i j - x j * ouUxx g τ x i j)) - ouUx g τ x i :=
        funext fun x => ouUtx_eq_pde hg_m hg_b hτ x i
      rw [heq]
      exact (continuous_finsetSum _ fun j _ =>
        (hcUxxx i j).sub ((continuous_apply j).mul (hcUxx i j))).sub (hcUx i)
    have hcRt : Continuous (fun x : PiSpace n => bobkovRt g τ x) := by
      unfold bobkovRt
      exact (((hcI.mul hcPhiInv.neg).mul hcUt).add
        (continuous_finsetSum _ fun i _ => (hcUx i).mul (hcUtx i))).div hcR
        fun x => (bobkovR_pos g τ x).ne'
    exact ⟨hcR, hcRx, hcRxx, hcRt⟩
  -- Derivative of Φ_R(τ) = ∫ x, bobkovR g τ x ∂(γPi n) is ≤ 0 on (0, ∞)
  let F : ℝ → ℝ := fun τ => ∫ x : PiSpace n, bobkovR g τ x ∂(γPi n)
  have hderiv_nonpos : ∀ τ ∈ Set.Ioi (0 : ℝ), HasDerivAt F (∫ x : PiSpace n, bobkovRt g τ x ∂(γPi n)) τ ∧
      ∫ x : PiSpace n, bobkovRt g τ x ∂(γPi n) ≤ 0 := by
    intro τ hτ
    have hτ_pos : 0 < τ := hτ
    obtain ⟨M, hM0, hM⟩ := bobkov_bounds hε0 hε1 (t0 := τ / 2) (by linarith) hg_m hg_lo hg_hi
    have hint_lin : Integrable (fun x : PiSpace n => M * (1 + ∑ l : Fin (n + 1), |x l|)) (γPi n) :=
      ((integrable_const 1).add (integrable_finsetSum _ fun l _ =>
        by simpa using integrable_γPi_coord_pow l 1)).const_mul M
    have hR_int : Integrable (fun x : PiSpace n => bobkovR g τ x) (γPi n) :=
      Integrable.of_bound (hcont_bob τ hτ_pos).1.aestronglyMeasurable M
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_pos (bobkovR_pos g τ x)]
          exact (hM τ (by linarith) x).1)
    have hRt_int : Integrable (fun x : PiSpace n => bobkovRt g τ x) (γPi n) :=
      hint_lin.mono' (hcont_bob τ hτ_pos).2.2.2.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          exact (hM τ (by linarith) x).2.2.2)
    have hd : HasDerivAt F (∫ x : PiSpace n, bobkovRt g τ x ∂(γPi n)) τ := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γPi n)
        (F := fun s x => bobkovR g s x) (F' := fun s x => bobkovRt g s x)
        (bound := fun x => M * (1 + ∑ l : Fin (n + 1), |x l|))
        (Ici_mem_nhds (by linarith : τ / 2 < τ))
        (by
          filter_upwards [Ioi_mem_nhds hτ_pos] with s hs
          exact (hcont_bob s hs).1.aestronglyMeasurable)
        hR_int hRt_int.aestronglyMeasurable
        (Eventually.of_forall fun x s hs => by
          rw [Real.norm_eq_abs]
          exact (hM s hs x).2.2.2)
        hint_lin
        (Eventually.of_forall fun x s hs =>
          hasDerivAt_bobkovR_t hε0 hε1 hg_m hg_lo hg_hi
            (lt_of_lt_of_le (by linarith) hs) x)).2
    have hstein_int : ∀ j : Fin (n + 1),
        Integrable (fun x : PiSpace n => bobkovRxx g τ x j - x j * bobkovRx g τ x j) (γPi n) := by
      intro j
      have hj1 : Integrable (fun x : PiSpace n => |x j|) (γPi n) := by
        simpa using integrable_γPi_coord_pow j 1
      have hdom : Integrable (fun x : PiSpace n => M + M * |x j|) (γPi n) :=
        (integrable_const M).add (hj1.const_mul M)
      refine hdom.mono'
        (((hcont_bob τ hτ_pos).2.2.1 j).sub ((continuous_apply j).mul ((hcont_bob τ hτ_pos).2.1 j))).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          have htri := abs_sub (bobkovRxx g τ x j) (x j * bobkovRx g τ x j)
          rw [abs_mul] at htri
          have h1 := (hM τ (by linarith) x).2.2.1 j
          have h2 : |x j| * |bobkovRx g τ x j| ≤ M * |x j| := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right ((hM τ (by linarith) x).2.1 j) (abs_nonneg _)
          linarith)
    have hstein_zero : ∀ j : Fin (n + 1),
        ∫ x : PiSpace n, (bobkovRxx g τ x j - x j * bobkovRx g τ x j) ∂(γPi n) = 0 := by
      intro j
      exact stein_γPi_coord j (F' := fun x => bobkovRx g τ x j)
        (F'' := fun x => bobkovRxx g τ x j)
        (fun x => hasDerivAt_bobkovRx_x hε0 hε1 hg_m hg_lo hg_hi hτ_pos x j)
        (fun x => ((hcont_bob τ hτ_pos).2.2.1 j).comp (continuous_const.update j continuous_id))
        ⟨M, fun x => (hM τ (by linarith) x).2.1 j⟩ (hstein_int j)
    have hle0 : ∫ x : PiSpace n, bobkovRt g τ x ∂(γPi n) ≤ 0 := by
      calc ∫ x : PiSpace n, bobkovRt g τ x ∂(γPi n)
          ≤ ∫ x : PiSpace n, ∑ j : Fin (n + 1),
              (bobkovRxx g τ x j - x j * bobkovRx g τ x j) ∂(γPi n) :=
            integral_mono hRt_int (integrable_finsetSum _ fun j _ => hstein_int j)
              (fun x => bobkov_pointwise_pde hg_m hg_b hτ_pos x)
        _ = ∑ j : Fin (n + 1),
              ∫ x : PiSpace n, (bobkovRxx g τ x j - x j * bobkovRx g τ x j) ∂(γPi n) :=
            integral_finsetSum _ fun j _ => hstein_int j
        _ = 0 := by simp [hstein_zero]
    exact ⟨hd, hle0⟩
  have hanti : AntitoneOn F (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
    · exact continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun ⟨τ, hτ⟩ =>
        ((hderiv_nonpos τ hτ).1.continuousAt.comp continuous_subtype_val.continuousAt))
    · intro τ hτ
      rw [interior_Ioi] at hτ
      exact (hderiv_nonpos τ hτ).1.differentiableAt.differentiableWithinAt
    · intro τ hτ
      rw [interior_Ioi] at hτ
      rw [(hderiv_nonpos τ hτ).1.deriv]
      exact (hderiv_nonpos τ hτ).2
  -- Limit as T → ∞: F T → Iprof (∫ g ∂γPi)
  have hlim : Tendsto F atTop (𝓝 (Iprof (∫ y : PiSpace n, g y ∂(γPi n)))) := by
    have houA_lim : Tendsto ouA atTop (𝓝 0) := by
      unfold ouA
      exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have houS_lim : Tendsto ouS atTop (𝓝 1) := by
      unfold ouS
      have h1 : Tendsto (fun T : ℝ => 1 - Real.exp (-2 * T)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)))
      simpa using h1.sqrt
    have houR_lim : Tendsto ouR atTop (𝓝 0) := by
      have hdiv : Tendsto (fun T : ℝ => ouA T / ouS T) atTop (𝓝 (0 / 1)) :=
        houA_lim.div houS_lim one_ne_zero
      rw [zero_div] at hdiv
      exact hdiv
    have hpt : ∀ x : PiSpace n,
        Tendsto (fun T : ℝ => bobkovR g T x) atTop (𝓝 (Iprof (∫ y : PiSpace n, g y ∂(γPi n)))) := by
      intro x
      have hU_lim : Tendsto (fun T : ℝ => ouU g T x) atTop (𝓝 (∫ y : PiSpace n, g y ∂(γPi n))) := by
        have h_ev : (fun T : ℝ => ouU g T x) =ᶠ[atTop]
            fun T => ∫ y : PiSpace n, g (ouA T • x + ouS T • y) ∂(γPi n) := by
          filter_upwards [Ioi_mem_atTop (0 : ℝ)] with T hT
          exact ouU_eq_expectation g hT x
        rw [tendsto_congr' h_ev]
        refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
          (Eventually.of_forall fun T => (hg_m.comp (by fun_prop)).aestronglyMeasurable)
          (Eventually.of_forall fun T => Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs]; exact hg_b _)
          (integrable_const 1) (Eventually.of_forall fun y => ?_)
        have harg : Tendsto (fun T : ℝ => ouA T • x + ouS T • y) atTop (𝓝 y) := by
          simpa using (houA_lim.smul_const x).add (houS_lim.smul_const y)
        exact hg_c.continuousAt.tendsto.comp harg
      have hUx_lim : ∀ i : Fin (n + 1), Tendsto (fun T : ℝ => ouUx g T x i) atTop (𝓝 0) := by
        intro i
        let Ci := ∫ y : PiSpace n, |y i| ∂(γPi n)
        refine squeeze_zero_norm' (a := fun T => ouR T * Ci) ?_ (by simpa using houR_lim.mul_const Ci)
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with T hT
        have hR0 : 0 ≤ ouR T := div_nonneg (ouA_pos T).le (ouS_pos hT).le
        rw [Real.norm_eq_abs, ouUx_eq_expectation g hT x i, abs_mul, abs_of_nonneg hR0]
        refine mul_le_mul_of_nonneg_left ?_ hR0
        have hint1 : Integrable (fun y : PiSpace n => |y i|) (γPi n) := by
          simpa using integrable_γPi_coord_pow i 1
        refine le_trans abs_integral_le_integral_abs (integral_mono ?_ hint1 fun y => ?_)
        · exact hint1.mono' (((continuous_apply i).measurable.mul
            (hg_m.comp (by fun_prop))).abs.aestronglyMeasurable)
            (Eventually.of_forall fun y => by
              rw [Real.norm_eq_abs, abs_abs, abs_mul]
              calc |y i| * |g _| ≤ |y i| * 1 := mul_le_mul_of_nonneg_left (hg_b _) (abs_nonneg _)
                _ = |y i| := mul_one _)
        · rw [abs_mul]
          calc |y i| * |g _| ≤ |y i| * 1 := mul_le_mul_of_nonneg_left (hg_b _) (abs_nonneg _)
            _ = |y i| := mul_one _
      have hint_mem : (∫ y : PiSpace n, g y ∂(γPi n)) ∈ Set.Ioo (0 : ℝ) 1 := by
        have hintg : Integrable g (γPi n) :=
          Integrable.of_bound hg_c.aestronglyMeasurable 1 (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs]; exact hg_b y)
        have hlo : ε ≤ ∫ y : PiSpace n, g y ∂(γPi n) := by
          calc ε = ∫ _ : PiSpace n, ε ∂(γPi n) := by simp
            _ ≤ ∫ y : PiSpace n, g y ∂(γPi n) := integral_mono (integrable_const ε) hintg hg_lo
        have hhi : ∫ y : PiSpace n, g y ∂(γPi n) ≤ 1 - ε := by
          calc ∫ y : PiSpace n, g y ∂(γPi n) ≤ ∫ _ : PiSpace n, (1 - ε) ∂(γPi n) :=
                integral_mono hintg (integrable_const (1 - ε)) hg_hi
            _ = 1 - ε := by simp
        exact ⟨by linarith, by linarith⟩
      have hI_lim : Tendsto (fun T : ℝ => Iprof (ouU g T x) ^ 2) atTop
          (𝓝 (Iprof (∫ y : PiSpace n, g y ∂(γPi n)) ^ 2)) :=
        (((continuous_phi.continuousAt.comp
          (continuousOn_PhiInv.continuousAt (isOpen_Ioo.mem_nhds hint_mem))).tendsto).comp hU_lim).pow 2
      have hS_lim : Tendsto (fun T : ℝ => ∑ i : Fin (n + 1), ouUx g T x i ^ 2) atTop (𝓝 0) := by
        have hs := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) => by
          simpa using (hUx_lim i).pow 2
        simpa using hs
      have hrad := (hI_lim.add hS_lim).sqrt
      have hrad' : Tendsto (fun T : ℝ => Real.sqrt (Iprof (ouU g T x) ^ 2 +
          ∑ i : Fin (n + 1), ouUx g T x i ^ 2)) atTop
          (𝓝 (Iprof (∫ y : PiSpace n, g y ∂(γPi n)))) := by
        simpa only [add_zero, Real.sqrt_sq (Iprof_pos _).le] using hrad
      exact hrad'
    obtain ⟨M, hM0, hM⟩ := bobkov_bounds hε0 hε1 (t0 := 1) zero_lt_one hg_m hg_lo hg_hi
    have hconst : ∫ _ : PiSpace n, Iprof (∫ y : PiSpace n, g y ∂(γPi n)) ∂(γPi n) =
        Iprof (∫ y : PiSpace n, g y ∂(γPi n)) := by simp
    rw [← hconst]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_ (integrable_const M)
      (Eventually.of_forall hpt)
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with T hT
      exact (hcont_bob T hT).1.aestronglyMeasurable
    · filter_upwards [Ici_mem_atTop (1 : ℝ)] with T hT
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_pos (bobkovR_pos g T x)]
      exact (hM T hT x).1
  exact le_of_tendsto hlim (by
    filter_upwards [Ici_mem_atTop t] with T hT
    exact hanti ht (lt_of_lt_of_le ht hT) hT)

/-! ### Section 3: Gaussian Isoperimetric Enlargement Theorem -/

lemma integral_γPi_coord_eq_zero {n : ℕ} (i : Fin (n + 1)) :
    ∫ y : PiSpace n, y i ∂(γPi n) = 0 := by
  have h1 : ∫ u : ℝ, u * phi u = 0 := by
    have hint : Integrable (fun u : ℝ => (0 - u * 1) * phi u) volume := by
      have heq : (fun u : ℝ => (0 - u * 1) * phi u) = fun u => -(u * phi u) := by ext u; ring
      rw [heq]
      refine ((integrable_abs_pow_mul_phi 1).mono'
        ((continuous_id.mul continuous_phi).aestronglyMeasurable)
        (Eventually.of_forall fun u => by
          change |u * phi u| ≤ |u| ^ 1 * phi u
          rw [abs_mul, abs_of_nonneg (phi_nonneg u), pow_one])).neg
    have hs := stein_1d (f' := fun _ => (1 : ℝ)) (f'' := fun _ => (0 : ℝ))
      (fun x => hasDerivAt_const x (1 : ℝ)) continuous_const ⟨1, fun _ => by simp⟩ hint
    have heq : (fun x : ℝ => (0 - x * 1) * phi x) = fun x => -(x * phi x) := by ext x; ring
    rw [heq, integral_neg] at hs
    linarith
  rw [integral_γPi_eq]
  have heq : (fun y : PiSpace n => (∏ l, phi (y l)) * y i) =
      fun y => ∏ l : Fin (n + 1), (if l = i then y l * phi (y l) else phi (y l)) := by
    ext y
    rw [← Finset.mul_prod_erase Finset.univ (fun l => phi (y l)) (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun l => if l = i then y l * phi (y l) else phi (y l)) (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : ∏ l ∈ Finset.univ.erase i, (if l = i then y l * phi (y l) else phi (y l)) =
        ∏ l ∈ Finset.univ.erase i, phi (y l) :=
      Finset.prod_congr rfl fun l hl => by simp [Finset.ne_of_mem_erase hl]
    rw [hrest]; ring
  rw [heq]
  have hvol : (volume : Measure (PiSpace n)) = Measure.pi (fun _ : Fin (n + 1) => volume) := rfl
  rw [hvol]
  rw [integral_fintype_prod_eq_prod (f := fun l u => if l = i then u * phi u else phi u)]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [h1]

lemma euDist_toLp {n : ℕ} (x y : PiSpace n) :
    dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) = Real.sqrt (∑ i : Fin (n + 1), (x i - y i) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.dist_eq]

/-- Gradient norm bound for OU semigroup of a Euclidean L-Lipschitz bounded function. -/
lemma ouUx_sq_sum_le_of_lip {n : ℕ} {g : PiSpace n → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg_b : ∀ z, |g z| ≤ 1)
    (hg_lip : ∀ x y : PiSpace n, |g x - g y| ≤ L * Real.sqrt (∑ i : Fin (n + 1), (x i - y i) ^ 2))
    {s : ℝ} (hs : 0 < s) (x : PiSpace n) :
    ∑ i : Fin (n + 1), ouUx g s x i ^ 2 ≤ (ouA s * L) ^ 2 := by
  have hg_c : Continuous g := by
    rw [Metric.continuous_iff]
    intro a ε hε
    let K : ℝ := L * Real.sqrt (n + 1 : ℕ) + 1
    have hK : 0 < K := by positivity
    refine ⟨ε / K, div_pos hε hK, fun b hb => ?_⟩
    rw [Real.dist_eq]
    have hdist : Real.sqrt (∑ i : Fin (n + 1), (b i - a i) ^ 2) ≤
        Real.sqrt (n + 1 : ℕ) * dist b a := by
      have hsq : ∑ i : Fin (n + 1), (b i - a i) ^ 2 ≤ (n + 1 : ℕ) * dist b a ^ 2 := by
        calc ∑ i : Fin (n + 1), (b i - a i) ^ 2
            ≤ ∑ _i : Fin (n + 1), dist b a ^ 2 := Finset.sum_le_sum fun i _ => by
                rw [← sq_abs (b i - a i)]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  (by simpa [Real.dist_eq] using dist_le_pi_dist b a i) 2
          _ = (n + 1 : ℕ) * dist b a ^ 2 := by simp
      calc Real.sqrt (∑ i : Fin (n + 1), (b i - a i) ^ 2)
          ≤ Real.sqrt ((n + 1 : ℕ) * dist b a ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (n + 1 : ℕ) * dist b a := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq dist_nonneg]
    have h1 : |g b - g a| ≤ L * (Real.sqrt (n + 1 : ℕ) * dist b a) :=
      le_trans (hg_lip b a) (mul_le_mul_of_nonneg_left hdist hL)
    have h2 : L * (Real.sqrt (n + 1 : ℕ) * dist b a) ≤ K * dist b a := by
      have : L * Real.sqrt (n + 1 : ℕ) ≤ K := by unfold K; linarith
      calc L * (Real.sqrt (n + 1 : ℕ) * dist b a) = (L * Real.sqrt (n + 1 : ℕ)) * dist b a := by ring
        _ ≤ K * dist b a := mul_le_mul_of_nonneg_right this dist_nonneg
    have h3 : K * dist b a < K * (ε / K) := mul_lt_mul_of_pos_left hb hK
    rw [mul_div_cancel₀ _ hK.ne'] at h3
    linarith
  have hg_m : Measurable g := hg_c.measurable
  -- Directional derivative of h ↦ ouU g s (x + h • v) at h = 0 equals ∑ i, v i * ouUx g s x i
  have hdir : ∀ v : PiSpace n,
      HasDerivAt (fun h : ℝ => ouU g s (x + h • v)) (∑ i : Fin (n + 1), v i * ouUx g s x i) 0 := by
    intro v
    let M : ℝ := (∑ l : Fin (n + 1), |x l|) + (∑ l : Fin (n + 1), |v l|) + 1
    have hM : 0 ≤ M := by positivity
    obtain ⟨D, hD0, hD⟩ := ouK_dom_bound (n := n) (t0 := s) (t1 := s) hs hM
    have hxv_le : ∀ h ∈ Set.Icc (-1 : ℝ) 1, ∀ l : Fin (n + 1), |(x + h • v) l| ≤ M := by
      intro h hh l
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hx_l : |x l| ≤ ∑ k : Fin (n + 1), |x k| :=
        Finset.single_le_sum (f := fun k : Fin (n + 1) => |x k|) (fun k _ => abs_nonneg _) (Finset.mem_univ l)
      have hv_l : |v l| ≤ ∑ k : Fin (n + 1), |v k| :=
        Finset.single_le_sum (f := fun k : Fin (n + 1) => |v k|) (fun k _ => abs_nonneg _) (Finset.mem_univ l)
      have hh1 : |h| ≤ 1 := abs_le.mpr hh
      have hhv : |h * v l| ≤ |v l| := by
        rw [abs_mul]
        calc |h| * |v l| ≤ 1 * |v l| := mul_le_mul_of_nonneg_right hh1 (abs_nonneg _)
          _ = |v l| := one_mul _
      calc |x l + h * v l| ≤ |x l| + |h * v l| := abs_add_le _ _
        _ ≤ M := by unfold M; linarith
    have hint0 := ou_integrable_z hg_m hg_b hs x
    have hF'_int : Integrable (fun z : PiSpace n =>
        ∑ i : Fin (n + 1), v i * (g z * ouK_x s x z i)) volume :=
      integrable_finsetSum _ fun i _ => (hint0.2.1 i).const_mul (v i)
    let Cdom : ℝ := (∑ i : Fin (n + 1), |v i|) * D
    have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun h z => g z * ouK s (x + h • v) z)
      (F' := fun h z => ∑ i : Fin (n + 1), v i * (g z * ouK_x s (x + h • v) z i))
      (bound := fun z => Cdom * domZ z)
      (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
      (Eventually.of_forall fun h => (ou_integrable_z hg_m hg_b hs (x + h • v)).1.aestronglyMeasurable)
      (by simpa using hint0.1)
      (by simpa using hF'_int.aestronglyMeasurable)
      (Eventually.of_forall fun z h hh => by
        rw [Real.norm_eq_abs]
        calc |∑ i : Fin (n + 1), v i * (g z * ouK_x s (x + h • v) z i)|
            ≤ ∑ i : Fin (n + 1), |v i * (g z * ouK_x s (x + h • v) z i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin (n + 1), |v i| * (D * domZ z) := Finset.sum_le_sum fun i _ => by
              rw [abs_mul, abs_mul]
              have h1 : |g z| * |ouK_x s (x + h • v) z i| ≤ D * domZ z := by
                calc |g z| * |ouK_x s (x + h • v) z i|
                    ≤ 1 * (D * domZ z) :=
                      mul_le_mul (hg_b z) ((hD s (x + h • v) z ⟨le_rfl, le_rfl⟩ (hxv_le h hh)).2.1 i)
                        (abs_nonneg _) zero_le_one
                  _ = D * domZ z := one_mul _
              exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = Cdom * domZ z := by rw [← Finset.sum_mul]; unfold Cdom; ring)
      ((integrable_domZ n).const_mul Cdom)
      (Eventually.of_forall fun z h _ => by
        have hprod := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin (n + 1))))
          (f := fun i ξ => k1 s (x i + ξ * v i) (z i))
          (f' := fun i => k1_x s (x i + h * v i) (z i) * v i)
          (fun i _ => by
            have hlin : HasDerivAt (fun ξ : ℝ => x i + ξ * v i) (v i) h := by
              have h1 : HasDerivAt (fun ξ : ℝ => x i + ξ * v i) (0 + 1 * v i) h :=
                (hasDerivAt_const h (x i)).add ((hasDerivAt_id h).mul_const (v i))
              have hval : (0 : ℝ) + 1 * v i = v i := by ring
              rwa [hval] at h1
            exact HasDerivAt.comp (h₂ := fun u => k1 s u (z i)) h
              (hasDerivAt_k1_x s (x i + h * v i) (z i)) hlin)
        have hfn : (∏ i : Fin (n + 1), fun ξ => k1 s (x i + ξ * v i) (z i)) =
            fun ξ => ouK s (x + ξ • v) z := by
          ext ξ; simp [ouK, Finset.prod_apply]
        rw [hfn] at hprod
        have hmul := hprod.const_mul (g z)
        have hd_eq : g z * ∑ i : Fin (n + 1),
            (∏ j ∈ Finset.univ.erase i, k1 s (x j + h * v j) (z j)) •
              (k1_x s (x i + h * v i) (z i) * v i) =
            ∑ i : Fin (n + 1), v i * (g z * ouK_x s (x + h • v) z i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [smul_eq_mul, ouK_x, Pi.add_apply, Pi.smul_apply]
          ring
        rwa [hd_eq] at hmul)).2
    have hint_eq : ∫ z : PiSpace n, (∑ i : Fin (n + 1), v i * (g z * ouK_x s x z i)) =
        ∑ i : Fin (n + 1), v i * ouUx g s x i := by
      rw [integral_finsetSum _ fun i _ => (hint0.2.1 i).const_mul (v i)]
      refine Finset.sum_congr rfl fun i _ => by rw [integral_const_mul]; rfl
    rw [zero_smul, add_zero, hint_eq] at hres
    exact hres
  -- Lipschitz bound on ouU g s (x + h • v)
  let v : PiSpace n := fun i => ouUx g s x i
  let S : ℝ := ∑ i : Fin (n + 1), v i ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hlip_h : ∀ h : ℝ, |ouU g s (x + h • v) - ouU g s x| ≤
      ouA s * L * |h| * Real.sqrt S := by
    intro h
    rw [ouU_eq_expectation g hs (x + h • v), ouU_eq_expectation g hs x]
    have hint1 : Integrable (fun y : PiSpace n => g (ouA s • (x + h • v) + ouS s • y)) (γPi n) :=
      Integrable.of_bound (hg_m.comp (by fun_prop)).aestronglyMeasurable 1
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hg_b _)
    have hint2 : Integrable (fun y : PiSpace n => g (ouA s • x + ouS s • y)) (γPi n) :=
      Integrable.of_bound (hg_m.comp (by fun_prop)).aestronglyMeasurable 1
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hg_b _)
    rw [← integral_sub hint1 hint2]
    refine le_trans abs_integral_le_integral_abs ?_
    calc ∫ y : PiSpace n, |g (ouA s • (x + h • v) + ouS s • y) - g (ouA s • x + ouS s • y)| ∂(γPi n)
        ≤ ∫ _y : PiSpace n, (ouA s * L * |h| * Real.sqrt S) ∂(γPi n) := by
          refine integral_mono (hint1.sub hint2).abs (integrable_const _) fun y => ?_
          have hdiff := hg_lip (ouA s • (x + h • v) + ouS s • y) (ouA s • x + ouS s • y)
          have hsum : ∑ i : Fin (n + 1),
              ((ouA s • (x + h • v) + ouS s • y) i - (ouA s • x + ouS s • y) i) ^ 2 =
              (ouA s * |h|) ^ 2 * S := by
            have h1 : ∀ i : Fin (n + 1),
                ((ouA s • (x + h • v) + ouS s • y) i - (ouA s • x + ouS s • y) i) ^ 2 =
                (ouA s * |h|) ^ 2 * v i ^ 2 := fun i => by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              rw [mul_pow, sq_abs]; ring
            simp_rw [h1, ← Finset.mul_sum]
            rfl
          rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (ouA_pos s).le (abs_nonneg h))] at hdiff
          linarith
      _ = ouA s * L * |h| * Real.sqrt S := by simp
  have hd0 := hdir v
  have hS_eq : ∑ i : Fin (n + 1), v i * ouUx g s x i = S :=
    Finset.sum_congr rfl fun i _ => (sq (v i)).symm
  rw [hS_eq] at hd0
  -- Using hasDerivAt_iff_tendsto_slope: |S| ≤ ouA s * L * √S
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd0
  have hlim_abs : Tendsto (fun h : ℝ => |h⁻¹ * (ouU g s (x + h • v) - ouU g s x)|) (𝓝[≠] 0) (𝓝 |S|) := by
    have h1 := hslope.norm
    simpa [slope, vsub_eq_sub, Real.norm_eq_abs, smul_eq_mul] using h1
  have hS_le : |S| ≤ ouA s * L * Real.sqrt S := by
    refine le_of_tendsto hlim_abs ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hne : h ≠ 0 := hh
    rw [abs_mul, abs_inv]
    calc |h|⁻¹ * |ouU g s (x + h • v) - ouU g s x|
        ≤ |h|⁻¹ * (ouA s * L * |h| * Real.sqrt S) :=
          mul_le_mul_of_nonneg_left (hlip_h h) (inv_nonneg.mpr (abs_nonneg h))
      _ = ouA s * L * Real.sqrt S := by
          have habs : |h| ≠ 0 := abs_ne_zero.mpr hne
          field_simp [habs]
  rw [abs_of_nonneg hS0] at hS_le
  change S ≤ (ouA s * L) ^ 2
  by_cases hSzero : S = 0
  · rw [hSzero]; exact sq_nonneg _
  · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hSzero)
    have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hSpos
    have hsqrt_le : Real.sqrt S ≤ ouA s * L := by
      have : Real.sqrt S * Real.sqrt S ≤ Real.sqrt S * (ouA s * L) := by
        rw [Real.mul_self_sqrt hS0]; linarith
      exact le_of_mul_le_mul_left this hsqrt_pos
    calc S = Real.sqrt S ^ 2 := (Real.sq_sqrt hS0).symm
      _ ≤ (ouA s * L) ^ 2 := pow_le_pow_left₀ hsqrt_pos.le hsqrt_le 2

/-- If g is constant on a Euclidean ball around x, then ouUx g s x i → 0 as s → 0⁺. -/
lemma tendsto_ouUx_zero_of_const_nhds {n : ℕ} {g : PiSpace n → ℝ}
    (hg_m : Measurable g) (hg_b : ∀ z, |g z| ≤ 1)
    {x : PiSpace n} {ρ : ℝ} (hρ : 0 < ρ)
    (hconst : ∀ y : PiSpace n, Real.sqrt (∑ l : Fin (n + 1), (y l - x l) ^ 2) < ρ → g y = g x)
    (i : Fin (n + 1)) :
    Tendsto (fun s : ℝ => ouUx g s x i) (𝓝[>] 0) (𝓝 0) := by
  let nx : ℝ := Real.sqrt (∑ l : Fin (n + 1), x l ^ 2)
  have hnx0 : 0 ≤ nx := Real.sqrt_nonneg _
  let C : ℝ := (8 / ρ ^ 2) * ∑ l : Fin (n + 1), ∫ y : PiSpace n, |y i| * |y l| ^ 2 ∂(γPi n)
  have houA_0 : Tendsto ouA (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h : Continuous ouA := by unfold ouA; fun_prop
    simpa [ouA] using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have houS_0 : Tendsto ouS (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Continuous ouS := by unfold ouS; fun_prop
    simpa [ouS] using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ (1 - ouA s) * nx < ρ / 2 := by
    have h1 : Tendsto (fun s : ℝ => (1 - ouA s) * nx) (𝓝[>] 0) (𝓝 0) := by
      have hsub : Tendsto (fun s : ℝ => (1 : ℝ) - ouA s) (𝓝[>] 0) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub houA_0
      simpa using hsub.mul_const nx
    have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
    exact hpos.and (h1.eventually (gt_mem_nhds (by linarith)))
  refine squeeze_zero_norm' (a := fun s => ouS s * C) ?_ (by simpa using houS_0.mul_const C)
  filter_upwards [hsmall] with s ⟨hs, hnx_s⟩
  have hR0 : 0 ≤ ouR s := div_nonneg (ouA_pos s).le (ouS_pos hs).le
  have hsub_zero : ouUx g s x i =
      ouR s * ∫ y : PiSpace n, y i * (g (ouA s • x + ouS s • y) - g x) ∂(γPi n) := by
    rw [ouUx_eq_expectation g hs x i]
    congr 1
    have hi1 : Integrable (fun y : PiSpace n => y i) (γPi n) := by
      have hi := integrable_γPi_coord_pow (n := n) i 1
      refine hi.mono' (continuous_apply i).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      simp
    have hprod_int : Integrable (fun y : PiSpace n => y i * g (ouA s • x + ouS s • y)) (γPi n) := by
      have hi := integrable_γPi_coord_pow (n := n) i 1
      refine hi.mono' ((continuous_apply i).measurable.mul (hg_m.comp (by fun_prop))).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, pow_one]
          calc |y i| * |g _| ≤ |y i| * 1 := mul_le_mul_of_nonneg_left (hg_b _) (abs_nonneg _)
            _ = |y i| := mul_one _)
    have hsub : (fun y : PiSpace n => y i * (g (ouA s • x + ouS s • y) - g x)) =
        fun y => y i * g (ouA s • x + ouS s • y) - g x * y i := by ext y; ring
    rw [hsub, integral_sub hprod_int (hi1.const_mul (g x)), integral_const_mul,
      integral_γPi_coord_eq_zero i, mul_zero, sub_zero]
  rw [Real.norm_eq_abs, hsub_zero, abs_mul, abs_of_nonneg hR0]
  have hdom_int : Integrable (fun y : PiSpace n =>
      (8 * ouS s ^ 2 / ρ ^ 2) * ∑ l : Fin (n + 1), |y i| * |y l| ^ 2) (γPi n) :=
    (integrable_finsetSum _ fun l _ => by simpa using integrable_γPi_coord_mul i l 1 2).const_mul _
  have hpt_le : ∀ y : PiSpace n, |y i * (g (ouA s • x + ouS s • y) - g x)| ≤
      (8 * ouS s ^ 2 / ρ ^ 2) * ∑ l : Fin (n + 1), |y i| * |y l| ^ 2 := by
    intro y
    let ny : ℝ := Real.sqrt (∑ l : Fin (n + 1), y l ^ 2)
    have hny0 : 0 ≤ ny := Real.sqrt_nonneg _
    by_cases hny : ouS s * ny < ρ / 2
    · have hdist : Real.sqrt (∑ l : Fin (n + 1), ((ouA s • x + ouS s • y) l - x l) ^ 2) < ρ := by
        have htri : dist (WithLp.toLp 2 (ouA s • x + ouS s • y)) (WithLp.toLp 2 x) ≤
            (1 - ouA s) * nx + ouS s * ny := by
          have hsub_lp : WithLp.toLp 2 (ouA s • x + ouS s • y) - WithLp.toLp 2 x =
              (-(1 - ouA s)) • WithLp.toLp 2 x + ouS s • WithLp.toLp 2 y := by
            ext l; simp; ring
          rw [dist_eq_norm, hsub_lp]
          calc ‖(-(1 - ouA s)) • WithLp.toLp 2 x + ouS s • WithLp.toLp 2 y‖
              ≤ ‖(-(1 - ouA s)) • WithLp.toLp 2 x‖ + ‖ouS s • WithLp.toLp 2 y‖ := norm_add_le _ _
            _ = |-(1 - ouA s)| * ‖WithLp.toLp 2 x‖ + |ouS s| * ‖WithLp.toLp 2 y‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            _ = (1 - ouA s) * nx + ouS s * ny := by
                rw [abs_neg, abs_of_nonneg (by linarith [ouA_le_one hs.le]), abs_of_pos (ouS_pos hs)]
                have hx_n : ‖WithLp.toLp 2 x‖ = nx := by
                  rw [EuclideanSpace.norm_eq]; congr 1; refine Finset.sum_congr rfl fun l _ => by simp
                have hy_n : ‖WithLp.toLp 2 y‖ = ny := by
                  rw [EuclideanSpace.norm_eq]; congr 1; refine Finset.sum_congr rfl fun l _ => by simp
                rw [hx_n, hy_n]
        rw [euDist_toLp] at htri
        linarith
      rw [hconst _ hdist, sub_self, mul_zero, abs_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => by positivity)
    · have hge : ρ / 2 ≤ ouS s * ny := le_of_not_gt hny
      have hsq : ρ ^ 2 / 4 ≤ ouS s ^ 2 * (∑ l : Fin (n + 1), y l ^ 2) := by
        have h1 : (ρ / 2) ^ 2 ≤ (ouS s * ny) ^ 2 := pow_le_pow_left₀ (by linarith) hge 2
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun l _ => sq_nonneg _)] at h1
        linarith
      have hone : (1 : ℝ) ≤ (4 * ouS s ^ 2 / ρ ^ 2) * ∑ l : Fin (n + 1), y l ^ 2 := by
        rw [div_mul_eq_mul_div, one_le_div (sq_pos_of_pos hρ)]
        linarith
      have hg2 : |g (ouA s • x + ouS s • y) - g x| ≤ 2 := by
        linarith [abs_sub (g (ouA s • x + ouS s • y)) (g x), hg_b (ouA s • x + ouS s • y), hg_b x]
      rw [abs_mul]
      calc |y i| * |g (ouA s • x + ouS s • y) - g x|
          ≤ |y i| * 2 := mul_le_mul_of_nonneg_left hg2 (abs_nonneg _)
        _ ≤ |y i| * (2 * ((4 * ouS s ^ 2 / ρ ^ 2) * ∑ l : Fin (n + 1), y l ^ 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = (8 * ouS s ^ 2 / ρ ^ 2) * ∑ l : Fin (n + 1), |y i| * |y l| ^ 2 := by
            rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by rw [sq_abs]; ring
  have hint_le : |∫ y : PiSpace n, y i * (g (ouA s • x + ouS s • y) - g x) ∂(γPi n)| ≤
      (8 * ouS s ^ 2 / ρ ^ 2) * ∑ l : Fin (n + 1), ∫ y : PiSpace n, |y i| * |y l| ^ 2 ∂(γPi n) := by
    refine le_trans abs_integral_le_integral_abs ?_
    have h1 := integral_mono
      (hdom_int.mono' (((continuous_apply i).measurable.mul
        ((hg_m.comp (by fun_prop)).sub measurable_const)).abs.aestronglyMeasurable)
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_abs]; exact hpt_le y))
      hdom_int hpt_le
    rw [integral_const_mul, integral_finsetSum _ fun l _ => by simpa using integrable_γPi_coord_mul i l 1 2] at h1
    exact h1
  have hstep : ouR s * |∫ y : PiSpace n, y i * (g (ouA s • x + ouS s • y) - g x) ∂(γPi n)| ≤
      ouA s * ouS s * C := by
    calc ouR s * |∫ y : PiSpace n, y i * (g (ouA s • x + ouS s • y) - g x) ∂(γPi n)|
        ≤ ouR s * ((8 * ouS s ^ 2 / ρ ^ 2) *
            ∑ l : Fin (n + 1), ∫ y : PiSpace n, |y i| * |y l| ^ 2 ∂(γPi n)) :=
          mul_le_mul_of_nonneg_left hint_le hR0
      _ = ouA s * ouS s * C := by
          unfold ouR C
          field_simp [(ouS_pos hs).ne', hρ.ne']
  have hC0 : 0 ≤ C := mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ =>
    integral_nonneg fun y => mul_nonneg (abs_nonneg _) (sq_nonneg _))
  calc ouR s * |∫ y : PiSpace n, y i * (g (ouA s • x + ouS s • y) - g x) ∂(γPi n)|
      ≤ ouA s * ouS s * C := hstep
    _ ≤ 1 * ouS s * C := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (ouA_le_one hs.le) (ouS_pos hs).le) hC0
    _ = ouS s * C := by ring

/-- Shell bound from Bobkov's inequality: for any measurable A ⊆ Space n with A.Nonempty,
t > 0, δ > 0, and 0 < γ(A^t) ≤ γ(A^{t+δ}) < 1,
min(I(γ(A^t)), I(γ(A^{t+δ}))) ≤ (1 + 1/δ) * (γ(A^{t+δ}) - γ(A^t)). -/
lemma gaussian_shell_bound {n : ℕ} (A : Set (OMA.S_mo_288563.Space n)) (hAne : A.Nonempty)
    {t δ : ℝ} (_ht : 0 < t) (hδ : 0 < δ)
    (hp0 : 0 < (stdGaussian (OMA.S_mo_288563.Space n) {z | ∃ a ∈ A, dist z a < t}).toReal)
    (hp1 : (stdGaussian (OMA.S_mo_288563.Space n) {z | ∃ a ∈ A, dist z a < t + δ}).toReal < 1) :
    min (Iprof (stdGaussian (OMA.S_mo_288563.Space n) {z | ∃ a ∈ A, dist z a < t}).toReal)
        (Iprof (stdGaussian (OMA.S_mo_288563.Space n) {z | ∃ a ∈ A, dist z a < t + δ}).toReal) ≤
      (1 + 1 / δ) *
        ((stdGaussian (OMA.S_mo_288563.Space n) {z | ∃ a ∈ A, dist z a < t + δ}).toReal -
         (stdGaussian (OMA.S_mo_288563.Space n) {z | ∃ a ∈ A, dist z a < t}).toReal) := by
  let dA : PiSpace n → ℝ := fun x => Metric.infDist (WithLp.toLp 2 x) A
  let St : Set (PiSpace n) := {x | dA x < t}
  let Stδ : Set (PiSpace n) := {x | dA x < t + δ}
  have hAt_open : IsOpen {z : OMA.S_mo_288563.Space n | ∃ a ∈ A, dist z a < t} := by
    have : {z : OMA.S_mo_288563.Space n | ∃ a ∈ A, dist z a < t} = ⋃ a ∈ A, Metric.ball a t := by
      ext z; simp [Metric.mem_ball]
    rw [this]; exact isOpen_biUnion fun a _ => Metric.isOpen_ball
  have hAtδ_open : IsOpen {z : OMA.S_mo_288563.Space n | ∃ a ∈ A, dist z a < t + δ} := by
    have : {z : OMA.S_mo_288563.Space n | ∃ a ∈ A, dist z a < t + δ} =
        ⋃ a ∈ A, Metric.ball a (t + δ) := by
      ext z; simp [Metric.mem_ball]
    rw [this]; exact isOpen_biUnion fun a _ => Metric.isOpen_ball
  have hpre_t : (WithLp.toLp 2 : PiSpace n → OMA.S_mo_288563.Space n) ⁻¹'
      {z | ∃ a ∈ A, dist z a < t} = St := by
    ext x; simp [St, dA, Metric.infDist_lt_iff hAne]
  have hpre_tδ : (WithLp.toLp 2 : PiSpace n → OMA.S_mo_288563.Space n) ⁻¹'
      {z | ∃ a ∈ A, dist z a < t + δ} = Stδ := by
    ext x; simp [Stδ, dA, Metric.infDist_lt_iff hAne]
  have hmeas_toLp : Measurable (WithLp.toLp 2 : PiSpace n → OMA.S_mo_288563.Space n) :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.measurable
  have hpt_eq : (stdGaussian (OMA.S_mo_288563.Space n) {z | ∃ a ∈ A, dist z a < t}).toReal =
      (γPi n St).toReal := by
    rw [← ProbabilityTheory.map_pi_eq_stdGaussian, Measure.map_apply hmeas_toLp hAt_open.measurableSet,
      hpre_t]; rfl
  have hptδ_eq : (stdGaussian (OMA.S_mo_288563.Space n) {z | ∃ a ∈ A, dist z a < t + δ}).toReal =
      (γPi n Stδ).toReal := by
    rw [← ProbabilityTheory.map_pi_eq_stdGaussian, Measure.map_apply hmeas_toLp hAtδ_open.measurableSet,
      hpre_tδ]; rfl
  rw [hpt_eq] at hp0 ⊢
  rw [hptδ_eq] at hp1 ⊢
  have hdA_lip : ∀ x y : PiSpace n, |dA x - dA y| ≤ Real.sqrt (∑ i : Fin (n + 1), (x i - y i) ^ 2) := by
    intro x y
    rw [← euDist_toLp]
    simpa [dA, Real.dist_eq] using Metric.infDist_le_infDist_add_dist (x := WithLp.toLp 2 x)
      (y := WithLp.toLp 2 y) (s := A) |> fun h1 =>
      abs_sub_le_iff.mpr ⟨by linarith, by
        have h2 := Metric.infDist_le_infDist_add_dist (x := WithLp.toLp 2 y)
          (y := WithLp.toLp 2 x) (s := A)
        rw [dist_comm] at h2; linarith⟩
  have hdA_cont : Continuous dA :=
    Metric.continuous_infDist_pt A |>.comp (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous
  have hSt_meas : MeasurableSet St := isOpen_lt hdA_cont continuous_const |>.measurableSet
  have hStδ_meas : MeasurableSet Stδ := isOpen_lt hdA_cont continuous_const |>.measurableSet
  have hSt_sub : St ⊆ Stδ := fun x hx => by
    show dA x < t + δ
    linarith [show dA x < t from hx]
  -- First prove for every η ∈ (0, 1) with Lη = 1 / ((1 - η) * δ), then send η → 0⁺
  have h_eta : ∀ η : ℝ, 0 < η → η < 1 →
      min (Iprof (γPi n St).toReal) (Iprof (γPi n Stδ).toReal) ≤
        (1 + 1 / ((1 - η) * δ)) * ((γPi n Stδ).toReal - (γPi n St).toReal) := by
    intro η hη0 hη1
    let d1 : ℝ := (1 - η) * δ
    have hd1 : 0 < d1 := mul_pos (by linarith) hδ
    let g0 : PiSpace n → ℝ := fun x => max 0 (min 1 ((t + d1 - dA x) / d1))
    have hg0_cont : Continuous g0 := by unfold g0; fun_prop
    have hg0_01 : ∀ x, 0 ≤ g0 x ∧ g0 x ≤ 1 := fun x =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hg0_lip : ∀ x y : PiSpace n,
        |g0 x - g0 y| ≤ d1⁻¹ * Real.sqrt (∑ i : Fin (n + 1), (x i - y i) ^ 2) := by
      intro x y
      have hclip : ∀ a b : ℝ, |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
        intro a b
        have hmin : |min 1 a - min 1 b| ≤ |a - b| := by
          rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
          · simp [min_eq_left ha, min_eq_left hb]
          · rw [min_eq_left ha, min_eq_right hb, abs_le]
            constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
          · rw [min_eq_right ha, min_eq_left hb, abs_le]
            constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
          · simp [min_eq_right ha, min_eq_right hb]
        rcases le_total 0 (min 1 a) with ha | ha <;> rcases le_total 0 (min 1 b) with hb | hb
        · simpa [max_eq_right ha, max_eq_right hb] using hmin
        · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
          calc min 1 a ≤ min 1 a - min 1 b := by linarith
            _ ≤ |min 1 a - min 1 b| := le_abs_self _
            _ ≤ |a - b| := hmin
        · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
          calc min 1 b ≤ -(min 1 a - min 1 b) := by linarith
            _ ≤ |min 1 a - min 1 b| := neg_le_abs _
            _ ≤ |a - b| := hmin
        · simp [max_eq_left ha, max_eq_left hb]
      calc |g0 x - g0 y| ≤ |(t + d1 - dA x) / d1 - (t + d1 - dA y) / d1| := hclip _ _
        _ = d1⁻¹ * |dA y - dA x| := by
            rw [← sub_div, abs_div, abs_of_pos hd1, div_eq_inv_mul]
            congr 1; ring_nf
        _ = d1⁻¹ * |dA x - dA y| := by rw [abs_sub_comm]
        _ ≤ d1⁻¹ * Real.sqrt (∑ i : Fin (n + 1), (x i - y i) ^ 2) :=
            mul_le_mul_of_nonneg_left (hdA_lip x y) (inv_nonneg.mpr hd1.le)
    -- Bound ∫ g0 between γPi(St) and γPi(Stδ)
    have hint_g0 : Integrable g0 (γPi n) :=
      Integrable.of_bound hg0_cont.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg0_01 x).1]; exact (hg0_01 x).2)
    have hIg0_ge : (γPi n St).toReal ≤ ∫ x : PiSpace n, g0 x ∂(γPi n) := by
      have hind_eq : (γPi n St).toReal = ∫ x : PiSpace n, St.indicator (fun _ => (1 : ℝ)) x ∂(γPi n) := by
        rw [integral_indicator_const _ hSt_meas]; simp [Measure.real]
      rw [hind_eq]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hSt_meas) hint_g0 fun x => ?_
      by_cases hx : x ∈ St
      · rw [Set.indicator_of_mem hx]
        have h1 : 1 ≤ (t + d1 - dA x) / d1 := by
          rw [one_le_div hd1]; linarith [show dA x < t from hx]
        simp [g0, min_eq_left h1]
      · rw [Set.indicator_of_notMem hx]
        exact (hg0_01 x).1
    have hIg0_le : ∫ x : PiSpace n, g0 x ∂(γPi n) ≤ (γPi n Stδ).toReal := by
      have hind_eq : (γPi n Stδ).toReal = ∫ x : PiSpace n, Stδ.indicator (fun _ => (1 : ℝ)) x ∂(γPi n) := by
        rw [integral_indicator_const _ hStδ_meas]; simp [Measure.real]
      rw [hind_eq]
      refine integral_mono hint_g0 ((integrable_const (1 : ℝ)).indicator hStδ_meas) fun x => ?_
      by_cases hx : x ∈ Stδ
      · rw [Set.indicator_of_mem hx]; exact (hg0_01 x).2
      · rw [Set.indicator_of_notMem hx]
        have hge : t + δ ≤ dA x := le_of_not_gt hx
        have h0 : (t + d1 - dA x) / d1 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by unfold d1; nlinarith) hd1.le
        have hmin : min 1 ((t + d1 - dA x) / d1) ≤ 0 := le_trans (min_le_right _ _) h0
        simp [g0, max_eq_left hmin]
    -- Apply bobkov_semigroup to gε = ε + (1 - 2ε) * g0, send s → 0⁺, then ε → 0⁺
    have h_eps : ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
        Iprof (ε + (1 - 2 * ε) * ∫ x : PiSpace n, g0 x ∂(γPi n)) ≤
          Iprof ε + (1 + d1⁻¹) * ((γPi n Stδ).toReal - (γPi n St).toReal) := by
      intro ε hε0 hε4
      have hε1 : ε < 1 / 2 := by linarith
      let gε : PiSpace n → ℝ := fun x => ε + (1 - 2 * ε) * g0 x
      have hgε_c : Continuous gε := continuous_const.add (continuous_const.mul hg0_cont)
      have hgε_lo : ∀ x, ε ≤ gε x := fun x => by
        unfold gε; nlinarith [(hg0_01 x).1]
      have hgε_hi : ∀ x, gε x ≤ 1 - ε := fun x => by
        unfold gε; nlinarith [(hg0_01 x).2]
      have hgε_b : ∀ x, |gε x| ≤ 1 := fun x => abs_le.mpr ⟨by linarith [hgε_lo x], by linarith [hgε_hi x]⟩
      have hgε_lip : ∀ x y : PiSpace n,
          |gε x - gε y| ≤ d1⁻¹ * Real.sqrt (∑ i : Fin (n + 1), (x i - y i) ^ 2) := by
        intro x y
        have hdiff : gε x - gε y = (1 - 2 * ε) * (g0 x - g0 y) := by unfold gε; ring
        rw [hdiff, abs_mul, abs_of_pos (by linarith)]
        calc (1 - 2 * ε) * |g0 x - g0 y| ≤ 1 * |g0 x - g0 y| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ = |g0 x - g0 y| := one_mul _
          _ ≤ d1⁻¹ * Real.sqrt (∑ i : Fin (n + 1), (x i - y i) ^ 2) := hg0_lip x y
      have hint_gε : ∫ y : PiSpace n, gε y ∂(γPi n) =
          ε + (1 - 2 * ε) * ∫ y : PiSpace n, g0 y ∂(γPi n) := by
        unfold gε
        rw [integral_add (integrable_const ε) (hint_g0.const_mul _), integral_const_mul]
        simp
      have hbob : ∀ s : ℝ, 0 < s →
          Iprof (ε + (1 - 2 * ε) * ∫ y : PiSpace n, g0 y ∂(γPi n)) ≤
            ∫ x : PiSpace n, bobkovR gε s x ∂(γPi n) := by
        intro s hs
        rw [← hint_gε]
        exact bobkov_semigroup hε0 hε1 hgε_c hgε_lo hgε_hi hs
      -- Pointwise upper bound as s → 0⁺:
      -- on St ∪ Stδᶜ, bobkovR gε s x → Iprof ε; everywhere, bobkovR gε s x ≤ 1 + d1⁻¹
      have hR_ub : ∀ s : ℝ, 0 < s → ∀ x : PiSpace n, bobkovR gε s x ≤ 1 + d1⁻¹ := by
        intro s hs x
        have hI : Iprof (ouU gε s x) ^ 2 ≤ 1 := by
          have := Iprof_le_one (ouU gε s x)
          have h0 := (Iprof_pos (ouU gε s x)).le
          nlinarith
        have hG := ouUx_sq_sum_le_of_lip (inv_nonneg.mpr hd1.le) hgε_b hgε_lip hs x
        have hA1 : ouA s * d1⁻¹ ≤ d1⁻¹ := by
          calc ouA s * d1⁻¹ ≤ 1 * d1⁻¹ := mul_le_mul_of_nonneg_right (ouA_le_one hs.le) (inv_nonneg.mpr hd1.le)
            _ = d1⁻¹ := one_mul _
        have hG' : ∑ i : Fin (n + 1), ouUx gε s x i ^ 2 ≤ (d1⁻¹) ^ 2 :=
          le_trans hG (pow_le_pow_left₀ (mul_nonneg (ouA_pos s).le (inv_nonneg.mpr hd1.le)) hA1 2)
        unfold bobkovR
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        nlinarith [inv_nonneg.mpr hd1.le]
      let H : PiSpace n → ℝ := fun x =>
        if x ∈ Stδ \ St then 1 + d1⁻¹ else Iprof ε
      have hH_int : Integrable H (γPi n) := by
        have heq : H = fun x => Iprof ε + (Stδ \ St).indicator (fun _ => 1 + d1⁻¹ - Iprof ε) x := by
          ext x; unfold H; by_cases hx : x ∈ Stδ \ St <;> simp [hx]
        rw [heq]
        exact (integrable_const _).add ((integrable_const _).indicator (hStδ_meas.diff hSt_meas))
      have hH_val : ∫ x : PiSpace n, H x ∂(γPi n) ≤
          Iprof ε + (1 + d1⁻¹) * ((γPi n Stδ).toReal - (γPi n St).toReal) := by
        have heq : H = fun x => Iprof ε + (Stδ \ St).indicator (fun _ => 1 + d1⁻¹ - Iprof ε) x := by
          ext x; unfold H; by_cases hx : x ∈ Stδ \ St <;> simp [hx]
        rw [heq, integral_add (integrable_const _) ((integrable_const _).indicator (hStδ_meas.diff hSt_meas)),
          integral_indicator_const _ (hStδ_meas.diff hSt_meas)]
        simp only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one]
        have hdiff_m : (γPi n (Stδ \ St)).toReal = (γPi n Stδ).toReal - (γPi n St).toReal := by
          rw [measure_sdiff hSt_sub hSt_meas.nullMeasurableSet (measure_ne_top _ _),
            ENNReal.toReal_sub_of_le (measure_mono hSt_sub) (measure_ne_top _ _)]
        rw [hdiff_m]
        have hnn : 0 ≤ (γPi n Stδ).toReal - (γPi n St).toReal :=
          sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hSt_sub))
        nlinarith [Iprof_pos ε]
      -- Limit of bobkovR gε s x as s → 0⁺ on (Stδ \ St)ᶜ is Iprof ε
      have hlim_off : ∀ x : PiSpace n, x ∉ Stδ \ St →
          Tendsto (fun s : ℝ => bobkovR gε s x) (𝓝[>] 0) (𝓝 (Iprof ε)) := by
        intro x hx
        have houA_0 : Tendsto ouA (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          have h : Continuous ouA := by unfold ouA; fun_prop
          simpa [ouA] using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        have houS_0 : Tendsto ouS (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have h : Continuous ouS := by unfold ouS; fun_prop
          simpa [ouS] using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        have hU_0 : Tendsto (fun s : ℝ => ouU gε s x) (𝓝[>] 0) (𝓝 (gε x)) := by
          have hev : (fun s : ℝ => ouU gε s x) =ᶠ[𝓝[>] 0]
              fun s => ∫ y : PiSpace n, gε (ouA s • x + ouS s • y) ∂(γPi n) := by
            filter_upwards [self_mem_nhdsWithin] with s hs
            exact ouU_eq_expectation gε hs x
          rw [tendsto_congr' hev]
          have hconst_int : gε x = ∫ _y : PiSpace n, gε x ∂(γPi n) := by simp
          rw [hconst_int]
          refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
            (Eventually.of_forall fun s => (hgε_c.measurable.comp (by fun_prop)).aestronglyMeasurable)
            (Eventually.of_forall fun s => Eventually.of_forall fun y => by
              rw [Real.norm_eq_abs]; exact hgε_b _)
            (integrable_const 1) (Eventually.of_forall fun y => ?_)
          have harg : Tendsto (fun s : ℝ => ouA s • x + ouS s • y) (𝓝[>] 0) (𝓝 x) := by
            simpa using (houA_0.smul_const x).add (houS_0.smul_const y)
          exact hgε_c.continuousAt.tendsto.comp harg
        have hconst_nhds : ∃ ρ : ℝ, 0 < ρ ∧
            ∀ y : PiSpace n, Real.sqrt (∑ l : Fin (n + 1), (y l - x l) ^ 2) < ρ → gε y = gε x := by
          by_cases hxt : x ∈ St
          · refine ⟨t - dA x, by linarith [show dA x < t from hxt], fun y hy => ?_⟩
            have hy_t : dA y < t := by
              have := hdA_lip y x
              linarith [(abs_le.mp (le_trans (le_refl _) this)).2]
            have hx1 : 1 ≤ (t + d1 - dA x) / d1 := (one_le_div hd1).mpr (by linarith [show dA x < t from hxt])
            have hy1 : 1 ≤ (t + d1 - dA y) / d1 := (one_le_div hd1).mpr (by linarith)
            simp [gε, g0, min_eq_left hx1, min_eq_left hy1]
          · have hxtδ : x ∉ Stδ := fun h => hx ⟨h, hxt⟩
            have hx_ge : t + δ ≤ dA x := le_of_not_gt hxtδ
            refine ⟨η * δ, mul_pos hη0 hδ, fun y hy => ?_⟩
            have hy_ge : t + d1 ≤ dA y := by
              have := hdA_lip x y
              have : dA x - dA y ≤ Real.sqrt (∑ l : Fin (n + 1), (x l - y l) ^ 2) :=
                le_trans (le_abs_self _) this
              have hsymm : Real.sqrt (∑ l : Fin (n + 1), (x l - y l) ^ 2) =
                  Real.sqrt (∑ l : Fin (n + 1), (y l - x l) ^ 2) := by
                congr 1; refine Finset.sum_congr rfl fun l _ => by ring
              rw [hsymm] at this
              unfold d1; nlinarith
            have hx0 : (t + d1 - dA x) / d1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by unfold d1; nlinarith) hd1.le
            have hy0 : (t + d1 - dA y) / d1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd1.le
            simp [gε, g0, max_eq_left (le_trans (min_le_right _ _) hx0),
              max_eq_left (le_trans (min_le_right _ _) hy0)]
        obtain ⟨ρ, hρ, hconst⟩ := hconst_nhds
        have hUx_0 : ∀ i : Fin (n + 1), Tendsto (fun s : ℝ => ouUx gε s x i) (𝓝[>] 0) (𝓝 0) :=
          fun i => tendsto_ouUx_zero_of_const_nhds hgε_c.measurable hgε_b hρ hconst i
        have hgε_val : Iprof (gε x) = Iprof ε := by
          by_cases hxt : x ∈ St
          · have hx1 : 1 ≤ (t + d1 - dA x) / d1 := (one_le_div hd1).mpr (by linarith [show dA x < t from hxt])
            have hg1 : gε x = 1 - ε := by simp [gε, g0, min_eq_left hx1]; ring
            rw [hg1]
            exact by simp [Iprof, PhiInv_one_sub ⟨hε0, by linarith⟩, phi_neg]
          · have hxtδ : x ∉ Stδ := fun h => hx ⟨h, hxt⟩
            have hx_ge : t + δ ≤ dA x := le_of_not_gt hxtδ
            have hx0 : (t + d1 - dA x) / d1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by unfold d1; nlinarith) hd1.le
            have hg0' : gε x = ε := by simp [gε, g0, max_eq_left (le_trans (min_le_right _ _) hx0)]
            rw [hg0']
        have hgε_oo : gε x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hgε_lo x], by linarith [hgε_hi x]⟩
        have hI_lim : Tendsto (fun s : ℝ => Iprof (ouU gε s x) ^ 2) (𝓝[>] 0) (𝓝 (Iprof ε ^ 2)) := by
          rw [← hgε_val]
          exact (((continuous_phi.continuousAt.comp
            (continuousOn_PhiInv.continuousAt (isOpen_Ioo.mem_nhds hgε_oo))).tendsto).comp hU_0).pow 2
        have hS_lim : Tendsto (fun s : ℝ => ∑ i : Fin (n + 1), ouUx gε s x i ^ 2) (𝓝[>] 0) (𝓝 0) := by
          have hs := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) => by
            simpa using (hUx_0 i).pow 2
          simpa using hs
        have hrad := (hI_lim.add hS_lim).sqrt
        have hrad' : Tendsto (fun s : ℝ => Real.sqrt (Iprof (ouU gε s x) ^ 2 +
            ∑ i : Fin (n + 1), ouUx gε s x i ^ 2)) (𝓝[>] 0) (𝓝 (Iprof ε)) := by
          simpa only [add_zero, Real.sqrt_sq (Iprof_pos ε).le] using hrad
        exact hrad'
      -- Continuity of x ↦ bobkovR gε s x for s > 0
      have hcont_bob_s : ∀ s : ℝ, 0 < s → Continuous (fun x : PiSpace n => bobkovR gε s x) := by
        intro s hs
        have h1 : ∀ i, Continuous (fun x : PiSpace n => ouUx gε s x i) := fun i => by
          have heq : (fun x : PiSpace n => ouUx gε s x i) =
              fun x => ouR s * ∫ y : PiSpace n, y i * gε (ouA s • x + ouS s • y) ∂(γPi n) :=
            funext fun x => ouUx_eq_expectation gε hs x i
          rw [heq]
          refine Continuous.const_mul ?_ _
          refine continuous_of_dominated
            (F := fun x y => y i * gε (ouA s • x + ouS s • y)) (bound := fun y => |y i|)
            (fun x => ((continuous_apply i).measurable.mul
              (hgε_c.measurable.comp (by fun_prop))).aestronglyMeasurable)
            (fun x => Eventually.of_forall fun y => by
              rw [Real.norm_eq_abs, abs_mul]
              calc |y i| * |gε _| ≤ |y i| * 1 := mul_le_mul_of_nonneg_left (hgε_b _) (abs_nonneg _)
                _ = |y i| := mul_one _)
            (by simpa using integrable_γPi_coord_pow i 1)
            (Eventually.of_forall fun y => continuous_const.mul
              (hgε_c.comp ((continuous_id.const_smul (ouA s)).add continuous_const)))
        have h0 : Continuous (fun x : PiSpace n => ouU gε s x) := by
          have heq : (fun x : PiSpace n => ouU gε s x) =
              fun x => ∫ y : PiSpace n, gε (ouA s • x + ouS s • y) ∂(γPi n) :=
            funext fun x => ouU_eq_expectation gε hs x
          rw [heq]
          exact continuous_of_dominated
            (F := fun x y => gε (ouA s • x + ouS s • y)) (bound := fun _ => (1 : ℝ))
            (fun x => (hgε_c.measurable.comp (by fun_prop)).aestronglyMeasurable)
            (fun x => Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hgε_b _)
            (integrable_const 1)
            (Eventually.of_forall fun y =>
              hgε_c.comp ((continuous_id.const_smul (ouA s)).add continuous_const))
        have hcI : Continuous (fun x : PiSpace n => Iprof (ouU gε s x)) := by
          refine continuous_phi.comp (continuous_iff_continuousAt.mpr fun x => ?_)
          have hmem := ouU_mem_Icc hgε_c.measurable hgε_lo hgε_hi hs x
          exact (continuousOn_PhiInv.continuousAt
            (isOpen_Ioo.mem_nhds ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)).comp h0.continuousAt
        unfold bobkovR
        exact ((hcI.pow 2).add (continuous_finsetSum _ fun i _ => (h1 i).pow 2)).sqrt
      -- Bound ∫ bobkovR gε s ≤ ∫ Mfun s → ∫ H as s → 0⁺!
      let Mfun : ℝ → PiSpace n → ℝ := fun s x =>
        if x ∈ Stδ \ St then 1 + d1⁻¹ else bobkovR gε s x
      have hM_lim : Tendsto (fun s : ℝ => ∫ x : PiSpace n, Mfun s x ∂(γPi n)) (𝓝[>] 0)
          (𝓝 (∫ x : PiSpace n, H x ∂(γPi n))) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1 + d1⁻¹) ?_ ?_
          (integrable_const _) (Eventually.of_forall fun x => ?_)
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact (Measurable.ite (hStδ_meas.diff hSt_meas) measurable_const
            (hcont_bob_s s hs).measurable).aestronglyMeasurable
        · filter_upwards [self_mem_nhdsWithin] with s hs
          filter_upwards with x
          rw [Real.norm_eq_abs]
          unfold Mfun
          split_ifs
          · rw [abs_of_nonneg (by positivity)]
          · rw [abs_of_pos (bobkovR_pos gε s x)]; exact hR_ub s hs x
        · by_cases hx : x ∈ Stδ \ St
          · simp only [Mfun, H, hx, ↓reduceIte]
            exact tendsto_const_nhds
          · simp only [Mfun, H, hx, ↓reduceIte]
            exact hlim_off x hx
      have hle_M : ∀ s : ℝ, 0 < s →
          Iprof (ε + (1 - 2 * ε) * ∫ y : PiSpace n, g0 y ∂(γPi n)) ≤
            ∫ x : PiSpace n, Mfun s x ∂(γPi n) := by
        intro s hs
        refine le_trans (hbob s hs) (integral_mono ?_ ?_ fun x => ?_)
        · obtain ⟨M, _, hM⟩ := bobkov_bounds hε0 hε1 (t0 := s) hs hgε_c.measurable hgε_lo hgε_hi
          exact Integrable.of_bound (hcont_bob_s s hs).aestronglyMeasurable M
            (Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_of_pos (bobkovR_pos gε s x)]; exact (hM s le_rfl x).1)
        · exact Integrable.of_bound
            (Measurable.ite (hStδ_meas.diff hSt_meas) measurable_const
              (hcont_bob_s s hs).measurable).aestronglyMeasurable (1 + d1⁻¹)
            (Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs]; unfold Mfun; split_ifs
              · rw [abs_of_nonneg (by positivity)]
              · rw [abs_of_pos (bobkovR_pos gε s x)]; exact hR_ub s hs x)
        · unfold Mfun; split_ifs
          · exact hR_ub s hs x
          · exact le_rfl
      have hge := ge_of_tendsto hM_lim (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact hle_M s hs)
      exact le_trans hge hH_val
    -- Send ε → 0⁺
    have hIg0_oo : (∫ x : PiSpace n, g0 x ∂(γPi n)) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le hp0 hIg0_ge, lt_of_le_of_lt hIg0_le hp1⟩
    have hlhs_lim : Tendsto (fun ε : ℝ => Iprof (ε + (1 - 2 * ε) * ∫ x : PiSpace n, g0 x ∂(γPi n)))
        (𝓝[>] 0) (𝓝 (Iprof (∫ x : PiSpace n, g0 x ∂(γPi n)))) := by
      have harg : Tendsto (fun ε : ℝ => ε + (1 - 2 * ε) * ∫ x : PiSpace n, g0 x ∂(γPi n))
          (𝓝[>] 0) (𝓝 (∫ x : PiSpace n, g0 x ∂(γPi n))) := by
        have h : Continuous (fun ε : ℝ => ε + (1 - 2 * ε) * ∫ x : PiSpace n, g0 x ∂(γPi n)) := by fun_prop
        simpa using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      exact ((continuous_phi.continuousAt.comp
        (continuousOn_PhiInv.continuousAt (isOpen_Ioo.mem_nhds hIg0_oo))).tendsto).comp harg
    have hrhs_lim : Tendsto (fun ε : ℝ => Iprof ε + (1 + d1⁻¹) * ((γPi n Stδ).toReal - (γPi n St).toReal))
        (𝓝[>] 0) (𝓝 ((1 + d1⁻¹) * ((γPi n Stδ).toReal - (γPi n St).toReal))) := by
      simpa using tendsto_Iprof_zero.add tendsto_const_nhds
    have hIg0_bound : Iprof (∫ x : PiSpace n, g0 x ∂(γPi n)) ≤
        (1 + d1⁻¹) * ((γPi n Stδ).toReal - (γPi n St).toReal) :=
      le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
        exact h_eps ε hε.1 hε.2)
    -- By concavity of Iprof on (0, 1), min(Iprof(γ(St)), Iprof(γ(Stδ))) ≤ Iprof(∫ g0)
    have hmin_le : min (Iprof (γPi n St).toReal) (Iprof (γPi n Stδ).toReal) ≤
        Iprof (∫ x : PiSpace n, g0 x ∂(γPi n)) := by
      let p := (γPi n St).toReal
      let q := (γPi n Stδ).toReal
      let r := ∫ x : PiSpace n, g0 x ∂(γPi n)
      change min (Iprof p) (Iprof q) ≤ Iprof r
      by_cases hpq : p = q
      · have hrp : r = p := by linarith
        rw [hrp]; exact min_le_left _ _
      · have hlt : p < q := lt_of_le_of_ne (le_trans hIg0_ge hIg0_le) hpq
        have hp_oo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp0, lt_trans hlt hp1⟩
        have hq_oo : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hp0 hlt, hp1⟩
        let a := (q - r) / (q - p)
        let b := (r - p) / (q - p)
        have ha : 0 ≤ a := div_nonneg (by linarith) (by linarith)
        have hb : 0 ≤ b := div_nonneg (by linarith) (by linarith)
        have hab : a + b = 1 := by
          calc a + b = ((q - r) + (r - p)) / (q - p) := (add_div _ _ _).symm
            _ = (q - p) / (q - p) := by ring
            _ = 1 := div_self (by linarith)
        have hcomb : a • p + b • q = r := by
          simp only [smul_eq_mul]
          calc a * p + b * q = ((q - r) * p + (r - p) * q) / (q - p) := by
                unfold a b; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
            _ = r * (q - p) / (q - p) := by ring
            _ = r := mul_div_cancel_right₀ r (by linarith)
        have hconc := concaveOn_Iprof.2 hp_oo hq_oo ha hb hab
        rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
        have h1 : a * min (Iprof p) (Iprof q) ≤ a * Iprof p :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) ha
        have h2 : b * min (Iprof p) (Iprof q) ≤ b * Iprof q :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hb
        have hsum : (a + b) * min (Iprof p) (Iprof q) = min (Iprof p) (Iprof q) := by
          rw [hab, one_mul]
        linarith
    have hdiv_eq : 1 / ((1 - η) * δ) = d1⁻¹ := by unfold d1; rw [one_div]
    rw [hdiv_eq]
    exact le_trans hmin_le hIg0_bound
  -- Send η → 0⁺
  have hrhs : Tendsto (fun η : ℝ => (1 + 1 / ((1 - η) * δ)) * ((γPi n Stδ).toReal - (γPi n St).toReal))
      (𝓝[>] 0) (𝓝 ((1 + 1 / δ) * ((γPi n Stδ).toReal - (γPi n St).toReal))) := by
    have hden : Tendsto (fun η : ℝ => (1 - η) * δ) (𝓝[>] 0) (𝓝 δ) := by
      have h : Continuous (fun η : ℝ => (1 - η) * δ) := by fun_prop
      simpa using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact (tendsto_const_nhds.add (tendsto_const_nhds.div hden hδ.ne')).mul_const _
  exact ge_of_tendsto hrhs (by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with η hη
    exact h_eta η hη.1 hη.2)

/-- Gaussian isoperimetric enlargement theorem on EuclideanSpace ℝ (Fin (n + 1)):
for any measurable A with 0 < γ(A) < 1 and r > 0,
Φ(Φ⁻¹(γ(A)) + r) ≤ γ(A^r). -/
theorem gaussian_isoperimetry {n : ℕ} (A : Set (OMA.S_mo_288563.Space n))
    (hA0 : 0 < stdGaussian (OMA.S_mo_288563.Space n) A)
    (hA1 : stdGaussian (OMA.S_mo_288563.Space n) A < 1) {r : ℝ} (hr : 0 < r) :
    Phi (PhiInv (stdGaussian (OMA.S_mo_288563.Space n) A).toReal + r) ≤
      (stdGaussian (OMA.S_mo_288563.Space n) {z | ∃ a ∈ A, dist z a < r}).toReal := by
  let γ := stdGaussian (OMA.S_mo_288563.Space n)
  let E : ℝ → Set (OMA.S_mo_288563.Space n) := fun s => {z | ∃ a ∈ A, dist z a < s}
  have hAne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty] at hA0
    exact lt_irrefl 0 hA0
  have hA_sub : ∀ s : ℝ, 0 < s → A ⊆ E s := fun s hs a ha => ⟨a, ha, by simp [hs]⟩
  have hE_mono : ∀ {s1 s2 : ℝ}, s1 ≤ s2 → E s1 ⊆ E s2 := fun h z ⟨a, ha, hz⟩ =>
    ⟨a, ha, lt_of_lt_of_le hz h⟩
  have hγ_le1 : ∀ S : Set (OMA.S_mo_288563.Space n), (γ S).toReal ≤ 1 := fun S => by
    have h1 : γ S ≤ 1 := by simpa using measure_mono (μ := γ) (Set.subset_univ S)
    have h2 := (ENNReal.toReal_le_toReal (measure_ne_top γ S) ENNReal.one_ne_top).mpr h1
    simpa using h2
  by_cases hEr1 : 1 ≤ (γ (E r)).toReal
  · exact le_trans (Phi_lt_one _).le hEr1
  have hEr_lt1 : (γ (E r)).toReal < 1 := lt_of_not_ge hEr1
  have hpA0 : 0 < (γ A).toReal := ENNReal.toReal_pos hA0.ne' (measure_ne_top γ A)
  have hpA1 : (γ A).toReal < 1 := by
    have h2 := (ENNReal.toReal_lt_toReal (measure_ne_top γ A) ENNReal.one_ne_top).mpr hA1
    simpa using h2
  -- Prove PhiInv (γ (E r)).toReal ≥ PhiInv (γ A).toReal + (r - t0) for every 0 < t0 < r
  have ht0_bound : ∀ t0 : ℝ, 0 < t0 → t0 < r →
      PhiInv (γ A).toReal + (r - t0) ≤ PhiInv (γ (E r)).toReal := by
    intro t0 ht0 htr
    have hEt0_ge : (γ A).toReal ≤ (γ (E t0)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hA_sub t0 ht0))
    have hEr_ge : (γ (E t0)).toReal ≤ (γ (E r)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hE_mono htr.le))
    have hp0_oo : (γ (E t0)).toReal ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hpA0 hEt0_ge, lt_of_le_of_lt hEr_ge hEr_lt1⟩
    have hpr_oo : (γ (E r)).toReal ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hp0_oo.1 hEr_ge, hEr_lt1⟩
    let M : ℝ := max |PhiInv (γ (E t0)).toReal| |PhiInv (γ (E r)).toReal|
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
    -- Telescoping over N equal steps of width δ = (r - t0) / N
    have hN_bound : ∀ N : ℕ, 0 < N →
        let δ := (r - t0) / (N : ℝ)
        (r - t0) / (1 + δ) * Real.exp (-M * δ) ≤
          PhiInv (γ (E r)).toReal - PhiInv (γ (E t0)).toReal := by
      intro N hNpos
      dsimp only
      let δ := (r - t0) / (N : ℝ)
      have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
      have hδ : 0 < δ := div_pos (by linarith) hNposR
      let u : ℕ → ℝ := fun k => PhiInv (γ (E (t0 + (k : ℝ) * δ))).toReal
      have hstep : ∀ k : ℕ, k < N →
          δ / (1 + δ) * Real.exp (-M * δ) ≤ u (k + 1) - u k := by
        intro k hk
        let tk := t0 + (k : ℝ) * δ
        have htk : 0 < tk := by unfold tk; positivity
        have htk1_le : tk + δ ≤ r := by
          have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
          have : tk + δ = t0 + ((k + 1 : ℕ) : ℝ) * δ := by unfold tk; push_cast; ring
          rw [this]
          have hmul : ((k + 1 : ℕ) : ℝ) * δ ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_right hk1 hδ.le
          have hNδ : (N : ℝ) * δ = r - t0 := mul_div_cancel₀ _ hNposR.ne'
          linarith
        have htk_ge : t0 ≤ tk := by unfold tk; linarith [mul_nonneg (Nat.cast_nonneg k) hδ.le]
        have hpk_ge : (γ (E t0)).toReal ≤ (γ (E tk)).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hE_mono htk_ge))
        have hpk1_le : (γ (E (tk + δ))).toReal ≤ (γ (E r)).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hE_mono htk1_le))
        have hpk_le1 : (γ (E tk)).toReal ≤ (γ (E (tk + δ))).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hE_mono (by linarith)))
        have hpk_oo : (γ (E tk)).toReal ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_lt_of_le hp0_oo.1 hpk_ge, lt_of_le_of_lt (le_trans hpk_le1 hpk1_le) hEr_lt1⟩
        have hpk1_oo : (γ (E (tk + δ))).toReal ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_lt_of_le hpk_oo.1 hpk_le1, lt_of_le_of_lt hpk1_le hEr_lt1⟩
        have huk_eq : u k = PhiInv (γ (E tk)).toReal := rfl
        have huk1_eq : u (k + 1) = PhiInv (γ (E (tk + δ))).toReal := by
          unfold u tk; push_cast; congr 3; ring
        rw [huk_eq, huk1_eq]
        have hu_le : PhiInv (γ (E tk)).toReal ≤ PhiInv (γ (E (tk + δ))).toReal := by
          rcases eq_or_lt_of_le hpk_le1 with h | h
          · rw [h]
          · exact (strictMonoOn_PhiInv hpk_oo hpk1_oo h).le
        have hu_lo : -M ≤ PhiInv (γ (E tk)).toReal := by
          have h1 : PhiInv (γ (E t0)).toReal ≤ PhiInv (γ (E tk)).toReal := by
            rcases eq_or_lt_of_le hpk_ge with h | h
            · rw [h]
            · exact (strictMonoOn_PhiInv hp0_oo hpk_oo h).le
          linarith [neg_abs_le (PhiInv (γ (E t0)).toReal), le_max_left |PhiInv (γ (E t0)).toReal| |PhiInv (γ (E r)).toReal|]
        have hu_hi : PhiInv (γ (E (tk + δ))).toReal ≤ M := by
          have h1 : PhiInv (γ (E (tk + δ))).toReal ≤ PhiInv (γ (E r)).toReal := by
            rcases eq_or_lt_of_le hpk1_le with h | h
            · rw [h]
            · exact (strictMonoOn_PhiInv hpk1_oo hpr_oo h).le
          linarith [le_abs_self (PhiInv (γ (E r)).toReal), le_max_right |PhiInv (γ (E t0)).toReal| |PhiInv (γ (E r)).toReal|]
        by_cases hbig : δ ≤ PhiInv (γ (E (tk + δ))).toReal - PhiInv (γ (E tk)).toReal
        · have h1 : δ / (1 + δ) ≤ δ := div_le_self hδ.le (by linarith)
          have h2 : Real.exp (-M * δ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          have h3 : δ / (1 + δ) * Real.exp (-M * δ) ≤ δ := by
            calc δ / (1 + δ) * Real.exp (-M * δ) ≤ δ * 1 :=
                  mul_le_mul h1 h2 (Real.exp_pos _).le hδ.le
              _ = δ := mul_one δ
          linarith
        · have hsmall : PhiInv (γ (E (tk + δ))).toReal - PhiInv (γ (E tk)).toReal < δ :=
            lt_of_not_ge hbig
          have hshell := gaussian_shell_bound A hAne htk hδ hpk_oo.1 hpk1_oo.2
          -- By MVT on Phi, p_{k+1} - p_k = (u_{k+1} - u_k) * phi ξ
          let uk := PhiInv (γ (E tk)).toReal
          let uk1 := PhiInv (γ (E (tk + δ))).toReal
          have hdp : (γ (E (tk + δ))).toReal - (γ (E tk)).toReal = Phi uk1 - Phi uk := by
            rw [Phi_PhiInv hpk1_oo, Phi_PhiInv hpk_oo]
          have hdp_le : Phi uk1 - Phi uk ≤ (uk1 - uk) * (Real.exp (M * δ) * min (phi uk) (phi uk1)) := by
            have hu_le' : uk ≤ uk1 := hu_le
            rcases eq_or_lt_of_le hu_le' with h | h
            · rw [h, sub_self, sub_self, zero_mul]
            · obtain ⟨ξ, hξ, hderiv⟩ := exists_hasDerivAt_eq_slope Phi (fun x => phi x) h
                continuous_Phi.continuousOn (fun x _ => hasDerivAt_Phi x)
              have hphi_ξ : phi ξ ≤ Real.exp (M * δ) * min (phi uk) (phi uk1) := by
                have hle_both : ∀ w ∈ ({uk, uk1} : Set ℝ), phi ξ ≤ Real.exp (M * δ) * phi w := by
                  intro w hw
                  have hξM : |ξ| ≤ M := abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
                  have hwM : |w| ≤ M := by
                    rcases hw with rfl | rfl
                    · exact abs_le.mpr ⟨hu_lo, by linarith⟩
                    · exact abs_le.mpr ⟨by linarith, hu_hi⟩
                  have hdiff : |w - ξ| ≤ δ := by
                    rcases hw with rfl | rfl
                    · rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2]
                    · rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2]
                  have hsq_diff : (w ^ 2 - ξ ^ 2) / 2 ≤ M * δ := by
                    have h1 : |w ^ 2 - ξ ^ 2| = |w + ξ| * |w - ξ| := by
                      rw [← abs_mul]; congr 1; ring
                    have h2 : |w + ξ| ≤ 2 * M := by linarith [abs_add_le w ξ]
                    have h3 : |w ^ 2 - ξ ^ 2| ≤ 2 * M * δ := by
                      rw [h1]; exact mul_le_mul h2 hdiff (abs_nonneg _) (by linarith)
                    linarith [le_abs_self (w ^ 2 - ξ ^ 2)]
                  rw [phi_eq, phi_eq]
                  have hrew : Real.exp (M * δ) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-w ^ 2 / 2)) =
                      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (M * δ - w ^ 2 / 2) := by
                    rw [sub_eq_add_neg, Real.exp_add]; ring
                  rw [hrew]
                  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
                    (inv_nonneg.mpr (Real.sqrt_nonneg _))
                rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le]
                exact le_min (hle_both uk (by simp)) (hle_both uk1 (by simp))
              have hmul : Phi uk1 - Phi uk = phi ξ * (uk1 - uk) := by
                rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at hderiv
                linarith
              rw [hmul]
              calc phi ξ * (uk1 - uk) = (uk1 - uk) * phi ξ := mul_comm _ _
                _ ≤ (uk1 - uk) * (Real.exp (M * δ) * min (phi uk) (phi uk1)) :=
                    mul_le_mul_of_nonneg_left hphi_ξ (sub_nonneg.mpr hu_le')
          have hmin_pos : 0 < min (phi uk) (phi uk1) := lt_min (phi_pos uk) (phi_pos uk1)
          have h1δ : 0 < 1 + 1 / δ := by positivity
          have hcomb : min (phi uk) (phi uk1) ≤
              (1 + 1 / δ) * ((uk1 - uk) * (Real.exp (M * δ) * min (phi uk) (phi uk1))) := by
            have hshell' : min (phi uk) (phi uk1) ≤ (1 + 1 / δ) * (Phi uk1 - Phi uk) := by
              change min (phi uk) (phi uk1) ≤
                (1 + 1 / δ) * ((γ (E (tk + δ))).toReal - (γ (E tk)).toReal) at hshell
              rwa [hdp] at hshell
            exact le_trans hshell' (mul_le_mul_of_nonneg_left hdp_le h1δ.le)
          have hcancel : 1 ≤ (1 + 1 / δ) * (uk1 - uk) * Real.exp (M * δ) := by
            have : 1 * min (phi uk) (phi uk1) ≤
                ((1 + 1 / δ) * (uk1 - uk) * Real.exp (M * δ)) * min (phi uk) (phi uk1) := by
              linarith
            exact le_of_mul_le_mul_right this hmin_pos
          have hinv : δ / (1 + δ) = (1 + 1 / δ)⁻¹ := by field_simp [hδ.ne']; ring
          rw [hinv]
          have hpos_den : 0 < (1 + 1 / δ) * Real.exp (M * δ) := mul_pos h1δ (Real.exp_pos _)
          have hdiv : ((1 + 1 / δ) * Real.exp (M * δ))⁻¹ ≤ uk1 - uk :=
            (inv_le_iff_one_le_mul₀' hpos_den).mpr (by linarith)
          have hrew : ((1 + 1 / δ) * Real.exp (M * δ))⁻¹ = (1 + 1 / δ)⁻¹ * Real.exp (-M * δ) := by
            rw [mul_inv, ← Real.exp_neg]; congr 2; ring
          rw [← hrew]
          exact hdiv
      have htel : ∑ k ∈ Finset.range N, (u (k + 1) - u k) = u N - u 0 :=
        Finset.sum_range_sub u N
      have hsum_le : ∑ _k ∈ Finset.range N, (δ / (1 + δ) * Real.exp (-M * δ)) ≤ u N - u 0 := by
        rw [← htel]
        exact Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.mp hk)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
      have hu0 : u 0 = PhiInv (γ (E t0)).toReal := by simp [u]
      have huN : u N = PhiInv (γ (E r)).toReal := by
        unfold u δ
        have : t0 + (N : ℝ) * ((r - t0) / (N : ℝ)) = r := by
          rw [mul_div_cancel₀ _ hNposR.ne']; ring
        rw [this]
      rw [hu0, huN] at hsum_le
      have hlhs : (N : ℝ) * (δ / (1 + δ) * Real.exp (-M * δ)) = (r - t0) / (1 + δ) * Real.exp (-M * δ) := by
        unfold δ; field_simp [hNposR.ne']
      linarith
    -- Send N → ∞
    have hlim_N : Tendsto (fun N : ℕ =>
        (r - t0) / (1 + (r - t0) / (N : ℝ)) * Real.exp (-M * ((r - t0) / (N : ℝ))))
        atTop (𝓝 (r - t0)) := by
      have hδ0 : Tendsto (fun N : ℕ => (r - t0) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h1 : Tendsto (fun N : ℕ => (r - t0) / (1 + (r - t0) / (N : ℝ))) atTop (𝓝 (r - t0)) := by
        have hden : Tendsto (fun N : ℕ => (1 : ℝ) + (r - t0) / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add hδ0
        rw [add_zero] at hden
        have hdiv := (tendsto_const_nhds (x := r - t0)).div hden one_ne_zero
        rw [div_one] at hdiv
        exact hdiv
      have h2 : Tendsto (fun N : ℕ => Real.exp (-M * ((r - t0) / (N : ℝ)))) atTop (𝓝 1) := by
        have harg : Tendsto (fun N : ℕ => -M * ((r - t0) / (N : ℝ))) atTop (𝓝 0) := by
          simpa using hδ0.const_mul (-M)
        have hexp : Tendsto (fun N : ℕ => Real.exp (-M * ((r - t0) / (N : ℝ)))) atTop (𝓝 (Real.exp 0)) :=
          (Real.continuous_exp.tendsto 0).comp harg
        rwa [Real.exp_zero] at hexp
      simpa using h1.mul h2
    have hge_t0 : r - t0 ≤ PhiInv (γ (E r)).toReal - PhiInv (γ (E t0)).toReal :=
      le_of_tendsto hlim_N (by
        filter_upwards [Ioi_mem_atTop 0] with N hN
        exact hN_bound N hN)
    have hPhi_A_t0 : PhiInv (γ A).toReal ≤ PhiInv (γ (E t0)).toReal := by
      rcases eq_or_lt_of_le hEt0_ge with h | h
      · rw [h]
      · exact (strictMonoOn_PhiInv ⟨hpA0, hpA1⟩ hp0_oo h).le
    linarith
  -- Send t0 → 0⁺
  have hPhiInv_ge : PhiInv (γ A).toReal + r ≤ PhiInv (γ (E r)).toReal := by
    have hlim : Tendsto (fun t0 : ℝ => PhiInv (γ A).toReal + (r - t0)) (𝓝[>] 0)
        (𝓝 (PhiInv (γ A).toReal + r)) := by
      have h : Continuous (fun t0 : ℝ => PhiInv (γ A).toReal + (r - t0)) := by fun_prop
      simpa using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto hlim (by
      filter_upwards [Ioo_mem_nhdsGT hr] with t0 ht0
      exact ht0_bound t0 ht0.1 ht0.2)
  have hEr_oo : (γ (E r)).toReal ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hpA0 (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hA_sub r hr))), hEr_lt1⟩
  calc Phi (PhiInv (γ A).toReal + r) ≤ Phi (PhiInv (γ (E r)).toReal) :=
        strictMono_Phi.monotone hPhiInv_ge
    _ = (γ (E r)).toReal := Phi_PhiInv hEr_oo

/-! ### Section 4: Finite LP duality, coupling lift, quantile bound, and upper bound on transportCost -/

/-- Optimal Gaussian half-space squared 2-Wasserstein constant. -/
noncomputable def optConst : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, (PhiInv ((1 + t) / 2) - PhiInv (t / 2)) ^ 2

lemma integrableOn_PhiInv_half_sq :
    IntegrableOn (fun t : ℝ => PhiInv (t / 2) ^ 2) (Set.Ioo (0 : ℝ) 1) volume := by
  -- Change of variables t = 2 * Phi x on (-∞, 0)
  have hf : ∀ x ∈ Set.Iio (0 : ℝ), HasDerivWithinAt (fun s => 2 * Phi s) (2 * phi x) (Set.Iio 0) x :=
    fun x _ => ((hasDerivAt_Phi x).const_mul 2).hasDerivWithinAt
  have hinj : Set.InjOn (fun s => 2 * Phi s) (Set.Iio (0 : ℝ)) := fun x _ y _ h =>
    strictMono_Phi.injective (by linarith)
  have himg : (fun s => 2 * Phi s) '' Set.Iio (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h0 : 0 < Phi x := Phi_pos x
      have h1 : Phi x < Phi 0 := strictMono_Phi hx
      rw [Phi_zero] at h1
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨ht0, ht1⟩
      have ht_oo : t / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine ⟨PhiInv (t / 2), ?_, by dsimp; rw [Phi_PhiInv ht_oo]; ring⟩
      have hlt : PhiInv (t / 2) < PhiInv (1 / 2) :=
        strictMonoOn_PhiInv ht_oo (by constructor <;> norm_num) (by linarith)
      rwa [PhiInv_half] at hlt
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Iio hf hinj]
  have hint_all : Integrable (fun x : ℝ => (2 * phi x) * x ^ 2) volume := by
    have heq : (fun x : ℝ => (2 * phi x) * x ^ 2) = fun x => 2 * (|x| ^ 2 * phi x) := by
      ext x; rw [sq_abs]; ring
    rw [heq]
    exact (integrable_abs_pow_mul_phi 2).const_mul 2
  refine hint_all.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Iio
  simp only [smul_eq_mul, abs_of_pos (mul_pos two_pos (phi_pos x))]
  have hhalf : 2 * Phi x / 2 = Phi x := by ring
  rw [hhalf, PhiInv_Phi]

lemma integrableOn_PhiInv_one_add_half_sq :
    IntegrableOn (fun t : ℝ => PhiInv ((1 + t) / 2) ^ 2) (Set.Ioo (0 : ℝ) 1) volume := by
  have h1 := integrableOn_PhiInv_half_sq
  have hmp : MeasurePreserving (fun t : ℝ => 1 - t) volume volume :=
    (measurePreserving_add_left volume (1 : ℝ)).comp (Measure.measurePreserving_neg volume)
  have hpre : (fun t : ℝ => 1 - t) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
  have hcomp : IntegrableOn (fun t : ℝ => PhiInv ((1 - t) / 2) ^ 2) (Set.Ioo (0 : ℝ) 1) volume := by
    let he : MeasurableEquiv ℝ ℝ :=
      (MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addLeft (1 : ℝ))
    have hhe_eq : (he : ℝ → ℝ) = fun t : ℝ => 1 - t := by
      ext t; simp [he, sub_eq_add_neg]
    have hmp' : MeasurePreserving he volume volume := by
      rw [hhe_eq]; exact hmp
    have hres := (hmp'.integrableOn_comp_preimage he.measurableEmbedding (s := Set.Ioo (0 : ℝ) 1)
      (f := fun t => PhiInv (t / 2) ^ 2)).mpr h1
    rw [hhe_eq, hpre] at hres
    exact hres
  refine hcomp.congr_fun (fun t ht => ?_) measurableSet_Ioo
  have ht_oo : (1 - t) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have heq : (1 + t) / 2 = 1 - (1 - t) / 2 := by ring
  rw [heq, PhiInv_one_sub ht_oo, neg_sq]

lemma integrableOn_opt_integrand (d : ℝ) :
    IntegrableOn (fun t : ℝ => (PhiInv ((1 + t) / 2) - PhiInv (t / 2) + 2 * d) ^ 2)
      (Set.Ioo (0 : ℝ) 1) volume := by
  have h1 := integrableOn_PhiInv_one_add_half_sq
  have h2 := integrableOn_PhiInv_half_sq
  have h3 : IntegrableOn (fun _ : ℝ => (2 * d) ^ 2) (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_const (by simp)
  have hdom : IntegrableOn (fun t : ℝ =>
      3 * (PhiInv ((1 + t) / 2) ^ 2 + PhiInv (t / 2) ^ 2 + (2 * d) ^ 2))
      (Set.Ioo (0 : ℝ) 1) volume := ((h1.add h2).add h3).const_mul 3
  have hcont : ContinuousOn (fun t : ℝ => (PhiInv ((1 + t) / 2) - PhiInv (t / 2) + 2 * d) ^ 2)
      (Set.Ioo (0 : ℝ) 1) := by
    have hc1 : ContinuousOn (fun t : ℝ => PhiInv ((1 + t) / 2)) (Set.Ioo (0 : ℝ) 1) :=
      continuousOn_PhiInv.comp (by fun_prop) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hc2 : ContinuousOn (fun t : ℝ => PhiInv (t / 2)) (Set.Ioo (0 : ℝ) 1) :=
      continuousOn_PhiInv.comp (by fun_prop) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact ((hc1.sub hc2).add continuousOn_const).pow 2
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  let a := PhiInv ((1 + t) / 2)
  let b := -PhiInv (t / 2)
  let c := 2 * d
  have hsq : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  simpa only [a, b, c, neg_sq, sub_eq_add_neg] using hsq

lemma tendsto_opt_perturbed :
    Tendsto (fun d : ℝ => ∫ t in Set.Ioo (0 : ℝ) 1,
        (PhiInv ((1 + t) / 2) - PhiInv (t / 2) + 2 * d) ^ 2)
      (𝓝[>] 0) (𝓝 optConst) := by
  have hdom : IntegrableOn (fun t : ℝ =>
      3 * (PhiInv ((1 + t) / 2) ^ 2 + PhiInv (t / 2) ^ 2 + 4))
      (Set.Ioo (0 : ℝ) 1) volume :=
    ((integrableOn_PhiInv_one_add_half_sq.add integrableOn_PhiInv_half_sq).add
      (integrableOn_const (by simp))).const_mul 3
  unfold optConst
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => 3 * (PhiInv ((1 + t) / 2) ^ 2 + PhiInv (t / 2) ^ 2 + 4))
    (Eventually.of_forall fun d => (integrableOn_opt_integrand d).aestronglyMeasurable)
    ?_ hdom ?_
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with d hd
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    let a := PhiInv ((1 + t) / 2)
    let b := -PhiInv (t / 2)
    let c := 2 * d
    have hc2 : c ^ 2 ≤ 4 := by unfold c; nlinarith [hd.1, hd.2]
    have hsq : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    have : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + 4) := by linarith
    simpa only [a, b, c, neg_sq, sub_eq_add_neg] using this
  · filter_upwards with t
    have h : Continuous (fun d : ℝ => (PhiInv ((1 + t) / 2) - PhiInv (t / 2) + 2 * d) ^ 2) := by
      fun_prop
    simpa using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

/-- Finite-dimensional Kantorovich duality (ε-version via geometric Hahn-Banach on a compact simplex). -/
lemma finite_transport_duality {m : ℕ} (p q : Fin m → ℝ) (c : Fin m → Fin m → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ j, 0 ≤ q j)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (π : Fin m → Fin m → ℝ) (u v : Fin m → ℝ),
      (∀ i j, 0 ≤ π i j) ∧
      (∀ i, ∑ j, π i j = p i) ∧
      (∀ j, ∑ i, π i j = q j) ∧
      (∀ i j, u i + v j ≤ c i j) ∧
      (∑ i, ∑ j, π i j * c i j) - ε ≤ (∑ i, u i * p i) + ∑ j, v j * q j := by
  -- 1. Set of couplings P is compact and nonempty, so cost attains its minimum V at π*
  let P : Set (Fin m × Fin m → ℝ) :=
    {π | (∀ x, 0 ≤ π x) ∧ (∀ i, ∑ j, π (i, j) = p i) ∧ (∀ j, ∑ i, π (i, j) = q j)}
  have hP_ne : P.Nonempty := by
    refine ⟨fun x => p x.1 * q x.2, fun x => mul_nonneg (hp0 x.1) (hq0 x.2), fun i => ?_, fun j => ?_⟩
    · dsimp only; rw [← Finset.mul_sum, hq1, mul_one]
    · dsimp only; rw [← Finset.sum_mul, hp1, one_mul]
  have hP_closed : IsClosed P := by
    have h1 : IsClosed {π : Fin m × Fin m → ℝ | ∀ x, 0 ≤ π x} := by
      have heq : {π : Fin m × Fin m → ℝ | ∀ x, 0 ≤ π x} = ⋂ x, {π : Fin m × Fin m → ℝ | 0 ≤ π x} := by
        ext π; simp
      rw [heq]
      exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
    have h2 : IsClosed {π : Fin m × Fin m → ℝ | ∀ i, ∑ j, π (i, j) = p i} := by
      have heq : {π : Fin m × Fin m → ℝ | ∀ i, ∑ j, π (i, j) = p i} =
          ⋂ i, {π : Fin m × Fin m → ℝ | ∑ j, π (i, j) = p i} := by ext π; simp
      rw [heq]
      exact isClosed_iInter fun i =>
        isClosed_eq (continuous_finsetSum Finset.univ fun j _ => continuous_apply (i, j)) continuous_const
    have h3 : IsClosed {π : Fin m × Fin m → ℝ | ∀ j, ∑ i, π (i, j) = q j} := by
      have heq : {π : Fin m × Fin m → ℝ | ∀ j, ∑ i, π (i, j) = q j} =
          ⋂ j, {π : Fin m × Fin m → ℝ | ∑ i, π (i, j) = q j} := by ext π; simp
      rw [heq]
      exact isClosed_iInter fun j =>
        isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply (i, j)) continuous_const
    exact h1.inter (h2.inter h3)
  have hP_sub : P ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro π hπ x _
    refine ⟨hπ.1 x, ?_⟩
    have hle1 : π x ≤ ∑ j, π (x.1, j) :=
      Finset.single_le_sum (f := fun j => π (x.1, j)) (fun j _ => hπ.1 (x.1, j)) (Finset.mem_univ x.2)
    have hp_le1 : p x.1 ≤ 1 := by
      rw [← hp1]; exact Finset.single_le_sum (fun i _ => hp0 i) (Finset.mem_univ x.1)
    linarith [hπ.2.1 x.1]
  have hP_comp : IsCompact P :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hP_closed hP_sub
  let costFn : (Fin m × Fin m → ℝ) → ℝ := fun π => ∑ i, ∑ j, π (i, j) * c i j
  have hcost_cont : Continuous costFn :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_apply (i, j)).mul continuous_const
  obtain ⟨πstar, hπstar_mem, hπstar_min⟩ := hP_comp.exists_isMinOn hP_ne hcost_cont.continuousOn
  let V : ℝ := costFn πstar
  -- 2. Simplex Δ and its compact convex image K under Φ
  let Δ : Set (Fin m × Fin m → ℝ) := {π | (∀ x, 0 ≤ π x) ∧ ∑ x, π x = 1}
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed {π : Fin m × Fin m → ℝ | ∀ x, 0 ≤ π x} := by
      have heq : {π : Fin m × Fin m → ℝ | ∀ x, 0 ≤ π x} = ⋂ x, {π : Fin m × Fin m → ℝ | 0 ≤ π x} := by
        ext π; simp
      rw [heq]
      exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
    exact h1.inter (isClosed_eq (continuous_finsetSum Finset.univ fun x _ => continuous_apply x) continuous_const)
  have hΔ_sub : Δ ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro π hπ x _
    refine ⟨hπ.1 x, ?_⟩
    have := Finset.single_le_sum (f := fun y => π y) (fun y _ => hπ.1 y) (Finset.mem_univ x)
    linarith [hπ.2]
  have hΔ_comp : IsCompact Δ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub
  have hΔ_conv : Convex ℝ Δ := by
    intro π1 h1 π2 h2 a b ha hb hab
    refine ⟨fun x => add_nonneg (mul_nonneg ha (h1.1 x)) (mul_nonneg hb (h2.1 x)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1.2, h2.2]; linarith
  let Φ : (Fin m × Fin m → ℝ) →ₗ[ℝ] ((Fin m → ℝ) × (Fin m → ℝ) × ℝ) :=
    { toFun := fun π => (fun i => ∑ j, π (i, j), fun j => ∑ i, π (i, j), costFn π)
      map_add' := fun π1 π2 => by
        ext <;> simp [costFn, Finset.sum_add_distrib, add_mul]
      map_smul' := fun r π => by
        ext <;> simp [costFn, Finset.mul_sum, mul_assoc] }
  have hΦ_cont : Continuous Φ := by
    refine Continuous.prodMk (continuous_pi fun i => continuous_finsetSum _ fun j _ => continuous_apply (i, j))
      (Continuous.prodMk (continuous_pi fun j => continuous_finsetSum _ fun i _ => continuous_apply (i, j))
        hcost_cont)
  let K : Set ((Fin m → ℝ) × (Fin m → ℝ) × ℝ) := Φ '' Δ
  have hK_closed : IsClosed K := (hΔ_comp.image hΦ_cont).isClosed
  have hK_conv : Convex ℝ K := hΔ_conv.linear_image Φ
  -- 3. Point (p, q, V - ε) ∉ K
  let Pε : (Fin m → ℝ) × (Fin m → ℝ) × ℝ := (p, q, V - ε)
  have hPε_not : Pε ∉ K := by
    rintro ⟨π, hπΔ, hΦπ⟩
    have hπ_p : ∀ i, ∑ j, π (i, j) = p i := fun i => congrFun (congrArg Prod.fst hΦπ) i
    have hπ_q : ∀ j, ∑ i, π (i, j) = q j := fun j => congrFun (congrArg (fun z => z.2.1) hΦπ) j
    have hπ_c : costFn π = V - ε := congrArg (fun z => z.2.2) hΦπ
    have hπ_mem : π ∈ P := ⟨hπΔ.1, hπ_p, hπ_q⟩
    have hle : V ≤ costFn π := hπstar_min hπ_mem
    linarith
  -- 4. Hahn-Banach separation
  obtain ⟨L, r, hKL, hrP⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hPε_not
  -- Decompose L(x, y, z) = ∑ i, a i * x i + ∑ j, b j * y j + α * z
  let a : Fin m → ℝ := fun i => L (Pi.single i 1, 0, 0)
  let b : Fin m → ℝ := fun j => L (0, Pi.single j 1, 0)
  let α : ℝ := L (0, 0, 1)
  have hL_eq : ∀ (x y : Fin m → ℝ) (z : ℝ),
      L (x, y, z) = (∑ i, a i * x i) + (∑ j, b j * y j) + α * z := by
    intro x y z
    have hdecomp : (x, y, z) =
        (∑ i : Fin m, x i • ((Pi.single i 1 : Fin m → ℝ), (0 : Fin m → ℝ), (0 : ℝ))) +
        (∑ j : Fin m, y j • ((0 : Fin m → ℝ), (Pi.single j 1 : Fin m → ℝ), (0 : ℝ))) +
        z • ((0 : Fin m → ℝ), (0 : Fin m → ℝ), (1 : ℝ)) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · ext i; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · ext j; simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    conv_lhs => rw [hdecomp]
    rw [map_add, map_add, map_sum, map_sum, map_smul]
    simp only [map_smul, smul_eq_mul]
    change (∑ i, x i * a i) + (∑ j, y j * b j) + z * α = (∑ i, a i * x i) + (∑ j, b j * y j) + α * z
    simp only [mul_comm]
  have hπstar_Δ : πstar ∈ Δ := by
    refine ⟨hπstar_mem.1, ?_⟩
    rw [Fintype.sum_prod_type]
    simp_rw [hπstar_mem.2.1]
    exact hp1
  have hsep_star : L (Φ πstar) < L Pε := lt_trans (hKL _ ⟨πstar, hπstar_Δ, rfl⟩) hrP
  have hΦstar : Φ πstar = (p, q, V) := by
    refine Prod.ext (funext hπstar_mem.2.1) (Prod.ext (funext hπstar_mem.2.2) rfl)
  rw [hΦstar, hL_eq p q V, hL_eq p q (V - ε)] at hsep_star
  have hα_neg : α < 0 := by
    have : 0 < (-α) * ε := by linarith
    have : 0 < -α := pos_of_mul_pos_left this hε.le
    linarith
  let β := -α
  have hβ : 0 < β := by unfold β; linarith
  let u0 : Fin m → ℝ := fun i => a i / β
  let v0 : Fin m → ℝ := fun j => b j / β
  let δ0 : ℝ := ((∑ i, u0 i * p i) + ∑ j, v0 j * q j) - (V - ε)
  refine ⟨fun i j => πstar (i, j), fun i => u0 i - δ0, v0,
    fun i j => hπstar_mem.1 (i, j), hπstar_mem.2.1, hπstar_mem.2.2, ?_, ?_⟩
  · intro i j
    let eij : Fin m × Fin m → ℝ := Pi.single (i, j) 1
    have heij_Δ : eij ∈ Δ := by
      refine ⟨fun x => ?_, ?_⟩
      · unfold eij; by_cases h : x = (i, j) <;> simp [h]
      · unfold eij; simp
    have hsep := lt_trans (hKL _ ⟨eij, heij_Δ, rfl⟩) hrP
    have hΦeij : Φ eij = (Pi.single i 1, Pi.single j 1, c i j) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · ext i'
        dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, eij]
        rw [Finset.sum_eq_single j]
        · by_cases hi' : i' = i <;> simp [hi']
        · intro j' _ hj'; simp [hj']
        · intro h; exact absurd (Finset.mem_univ j) h
      · ext j'
        dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, eij]
        rw [Finset.sum_eq_single i]
        · by_cases hj' : j' = j <;> simp [hj']
        · intro i' _ hi'; simp [hi']
        · intro h; exact absurd (Finset.mem_univ i) h
      · simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, costFn, eij]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hj'; simp [hj']
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun j' _ => by simp [hi']
        · intro h; exact absurd (Finset.mem_univ i) h
    rw [hΦeij, hL_eq _ _ (c i j), hL_eq p q (V - ε)] at hsep
    have hs1 : ∑ i' : Fin m, a i' * Pi.single (M := fun _ : Fin m => ℝ) i (1 : ℝ) i' = a i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [hi']
      · intro h; exact absurd (Finset.mem_univ i) h
    have hs2 : ∑ j' : Fin m, b j' * Pi.single (M := fun _ : Fin m => ℝ) j (1 : ℝ) j' = b j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [hj']
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hs1, hs2] at hsep
    have hdiv : (a i + b j - β * c i j) / β <
        ((∑ i', a i' * p i') + (∑ j', b j' * q j') - β * (V - ε)) / β :=
      div_lt_div_of_pos_right (by unfold β; linarith) hβ
    have hrew1 : (a i + b j - β * c i j) / β = u0 i + v0 j - c i j := by
      unfold u0 v0; field_simp [hβ.ne']
    have hrew2 : ((∑ i', a i' * p i') + (∑ j', b j' * q j') - β * (V - ε)) / β = δ0 := by
      unfold δ0 u0 v0
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      field_simp [hβ.ne']
    rw [hrew1, hrew2] at hdiv
    linarith
  · have hsum_u : ∑ i : Fin m, (u0 i - δ0) * p i = (∑ i, u0 i * p i) - δ0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1, mul_one]
    rw [hsum_u]
    unfold δ0 V costFn
    linarith

/-- Lift a discrete coupling on a finite measurable partition to a continuous coupling of (μ, ν). -/
lemma lift_discrete_coupling {n m : ℕ} {μ ν : Measure (OMA.S_mo_288563.Space n)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Q : Fin m → Set (OMA.S_mo_288563.Space n))
    (hQm : ∀ i, MeasurableSet (Q i))
    (hQd : Pairwise (Function.onFun Disjoint Q))
    (hQu : (⋃ i, Q i) = Set.univ)
    (πd : Fin m → Fin m → ℝ)
    (hπ0 : ∀ i j, 0 ≤ πd i j)
    (hπp : ∀ i, ∑ j, πd i j = (μ (Q i)).toReal)
    (hπq : ∀ j, ∑ i, πd i j = (ν (Q j)).toReal) :
    ∃ π : Measure (OMA.S_mo_288563.Space n × OMA.S_mo_288563.Space n),
      π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧
      ∀ (f : OMA.S_mo_288563.Space n × OMA.S_mo_288563.Space n → ℝ≥0∞), Measurable f →
        ∫⁻ z, f z ∂π =
          ∑ i : Fin m, ∑ j : Fin m,
            ENNReal.ofReal (πd i j / ((μ (Q i)).toReal * (ν (Q j)).toReal)) *
              ∫⁻ z, f z ∂((μ.restrict (Q i)).prod (ν.restrict (Q j))) := by
  let w : Fin m → Fin m → ℝ≥0∞ := fun i j =>
    ENNReal.ofReal (πd i j / ((μ (Q i)).toReal * (ν (Q j)).toReal))
  let π : Measure (OMA.S_mo_288563.Space n × OMA.S_mo_288563.Space n) :=
    ∑ i : Fin m, ∑ j : Fin m, w i j • ((μ.restrict (Q i)).prod (ν.restrict (Q j)))
  have hsum_restrict : ∀ (ρ : Measure (OMA.S_mo_288563.Space n)),
      (∑ i : Fin m, ρ.restrict (Q i)) = ρ := by
    intro ρ
    ext s hs
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.restrict_apply hs]
    have hdisj : Pairwise (Function.onFun Disjoint fun i : Fin m => s ∩ Q i) :=
      fun i j hij => (hQd hij).mono Set.inter_subset_right Set.inter_subset_right
    have hu : (⋃ i ∈ (Finset.univ : Finset (Fin m)), s ∩ Q i) = s := by
      simp only [Finset.mem_univ, Set.iUnion_true, ← Set.inter_iUnion, hQu, Set.inter_univ]
    rw [← measure_biUnion_finset (fun i _ j _ hij => hdisj hij) (fun i _ => hs.inter (hQm i)), hu]
  have hpi_zero_of_p : ∀ i j, (μ (Q i)).toReal = 0 → πd i j = 0 := fun i j hi => by
    have hle : πd i j ≤ ∑ k, πd i k :=
      Finset.single_le_sum (fun k _ => hπ0 i k) (Finset.mem_univ j)
    linarith [hπ0 i j, hπp i]
  have hpi_zero_of_q : ∀ i j, (ν (Q j)).toReal = 0 → πd i j = 0 := fun i j hj => by
    have hle : πd i j ≤ ∑ k, πd k j :=
      Finset.single_le_sum (fun k _ => hπ0 k j) (Finset.mem_univ i)
    linarith [hπ0 i j, hπq j]
  refine ⟨π, ?_, ?_, ?_⟩
  · -- First marginal = μ
    have hmap : π.map Prod.fst =
        ∑ i : Fin m, (∑ j : Fin m, w i j * ν (Q j)) • μ.restrict (Q i) := by
      unfold π
      rw [Measure.map_finset_sum measurable_fst.aemeasurable]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Measure.map_finset_sum measurable_fst.aemeasurable, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Measure.map_smul, Measure.map_fst_prod, Measure.restrict_apply_univ, smul_smul, mul_comm]
    rw [hmap]
    conv_rhs => rw [← hsum_restrict μ]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hpi : (μ (Q i)).toReal = 0
    · have hμ0 : μ (Q i) = 0 := (ENNReal.toReal_eq_zero_iff (μ (Q i))).mp hpi |>.resolve_right (measure_ne_top _ _)
      have hres0 : μ.restrict (Q i) = 0 := Measure.restrict_eq_zero.mpr hμ0
      simp [hres0]
    · have hpi_pos : 0 < (μ (Q i)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpi)
      have hsum_one : (∑ j : Fin m, w i j * ν (Q j)) = 1 := by
        have hterm : ∀ j : Fin m, w i j * ν (Q j) = ENNReal.ofReal (πd i j / (μ (Q i)).toReal) := by
          intro j
          by_cases hqj : (ν (Q j)).toReal = 0
          · have hν0 : ν (Q j) = 0 := (ENNReal.toReal_eq_zero_iff (ν (Q j))).mp hqj |>.resolve_right (measure_ne_top _ _)
            rw [hν0, mul_zero, hpi_zero_of_q i j hqj, zero_div, ENNReal.ofReal_zero]
          · have hqj_pos : 0 < (ν (Q j)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hqj)
            rw [← ENNReal.ofReal_toReal (measure_ne_top ν (Q j))]
            unfold w
            rw [← ENNReal.ofReal_mul (div_nonneg (hπ0 i j) (mul_nonneg hpi_pos.le hqj_pos.le))]
            congr 1
            field_simp [hpi_pos.ne', hqj_pos.ne']
        simp_rw [hterm]
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => div_nonneg (hπ0 i j) hpi_pos.le,
          ← Finset.sum_div, hπp i, div_self hpi_pos.ne', ENNReal.ofReal_one]
      rw [hsum_one, one_smul]
  · -- Second marginal = ν
    have hmap : π.map Prod.snd =
        ∑ j : Fin m, (∑ i : Fin m, w i j * μ (Q i)) • ν.restrict (Q j) := by
      unfold π
      rw [Measure.map_finset_sum measurable_snd.aemeasurable]
      simp_rw [Measure.map_finset_sum measurable_snd.aemeasurable]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Measure.map_smul, Measure.map_snd_prod, Measure.restrict_apply_univ, smul_smul, mul_comm]
    rw [hmap]
    conv_rhs => rw [← hsum_restrict ν]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hqj : (ν (Q j)).toReal = 0
    · have hν0 : ν (Q j) = 0 := (ENNReal.toReal_eq_zero_iff (ν (Q j))).mp hqj |>.resolve_right (measure_ne_top _ _)
      have hres0 : ν.restrict (Q j) = 0 := Measure.restrict_eq_zero.mpr hν0
      simp [hres0]
    · have hqj_pos : 0 < (ν (Q j)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hqj)
      have hsum_one : (∑ i : Fin m, w i j * μ (Q i)) = 1 := by
        have hterm : ∀ i : Fin m, w i j * μ (Q i) = ENNReal.ofReal (πd i j / (ν (Q j)).toReal) := by
          intro i
          by_cases hpi : (μ (Q i)).toReal = 0
          · have hμ0 : μ (Q i) = 0 := (ENNReal.toReal_eq_zero_iff (μ (Q i))).mp hpi |>.resolve_right (measure_ne_top _ _)
            rw [hμ0, mul_zero, hpi_zero_of_p i j hpi, zero_div, ENNReal.ofReal_zero]
          · have hpi_pos : 0 < (μ (Q i)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpi)
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Q i))]
            unfold w
            rw [← ENNReal.ofReal_mul (div_nonneg (hπ0 i j) (mul_nonneg hpi_pos.le hqj_pos.le))]
            congr 1
            field_simp [hpi_pos.ne', hqj_pos.ne']
        simp_rw [hterm]
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => div_nonneg (hπ0 i j) hqj_pos.le,
          ← Finset.sum_div, hπq j, div_self hqj_pos.ne', ENNReal.ofReal_one]
      rw [hsum_one, one_smul]
  · intro f _
    unfold π
    rw [lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_smul_measure]
    rfl

/-- Decreasing step quantile function of a finite-valued random variable (u, p) on (0, 1). -/
noncomputable def finQuantile {m : ℕ} (u p : Fin m → ℝ) (t : ℝ) : ℝ :=
  if h : (Finset.univ.image u |>.filter fun s => t ≤ ∑ i, if s ≤ u i then p i else 0).Nonempty then
    (Finset.univ.image u |>.filter fun s => t ≤ ∑ i, if s ≤ u i then p i else 0).max' h
  else 0

lemma finQuantile_spec {m : ℕ} {u p : Fin m → ℝ}
    (hm : 0 < m) (_hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {t : ℝ} (ht1 : t ≤ 1) :
    finQuantile u p t ∈ Finset.univ.image u ∧
    t ≤ ∑ i : Fin m, (if finQuantile u p t ≤ u i then p i else 0) := by
  have hne_u : (Finset.univ.image u).Nonempty :=
    ⟨u ⟨0, hm⟩, Finset.mem_image.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩⟩
  let smin := (Finset.univ.image u).min' hne_u
  have hsmin_mem : smin ∈ (Finset.univ.image u).filter (fun s => t ≤ ∑ i, if s ≤ u i then p i else 0) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.min'_mem _ hne_u, ?_⟩
    have hall : ∀ i : Fin m, smin ≤ u i := fun i =>
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    simp only [hall, ↓reduceIte]
    linarith [hp1]
  have hne : ((Finset.univ.image u).filter (fun s => t ≤ ∑ i, if s ≤ u i then p i else 0)).Nonempty :=
    ⟨smin, hsmin_mem⟩
  unfold finQuantile
  rw [dif_pos hne]
  have hmem := Finset.max'_mem _ hne
  rw [Finset.mem_filter] at hmem
  exact hmem

lemma integral_finQuantile {m : ℕ} (u p : Fin m → ℝ)
    (_hm : 0 < m) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    IntegrableOn (finQuantile u p) (Set.Ioo (0 : ℝ) 1) volume ∧
    ∫ t in Set.Ioo (0 : ℝ) 1, finQuantile u p t = ∑ i : Fin m, u i * p i := by
  -- Sort the distinct values of u in decreasing order: a 0 > a 1 > ... > a (k - 1)
  let S : Finset ℝ := Finset.univ.image u
  let k : ℕ := S.card
  let emb : Fin k ↪o ℝ := S.orderEmbOfFin rfl
  let a : Fin k → ℝ := fun r => emb ⟨k - 1 - r.val, by omega⟩
  have ha_anti : StrictAnti a := fun r1 r2 hr =>
    emb.strictMono (show (⟨k - 1 - r2.val, _⟩ : Fin k) < ⟨k - 1 - r1.val, _⟩ by
      simp [Fin.lt_def]; omega)
  have ha_mem : ∀ r : Fin k, a r ∈ S := fun r => Finset.orderEmbOfFin_mem S rfl _
  have hmem_a : ∀ s ∈ S, ∃ r : Fin k, a r = s := by
    intro s hs
    have hrange : s ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hs
    obtain ⟨j, rfl⟩ := hrange
    refine ⟨⟨k - 1 - j.val, by omega⟩, ?_⟩
    unfold a; congr 1; ext; dsimp; omega
  -- Cumulative masses F 0 = 0 ≤ F 1 ≤ ... ≤ F k = 1 where F r = ∑_{l < r} w l
  let w : Fin k → ℝ := fun r => ∑ i : Fin m, if u i = a r then p i else 0
  have hw0 : ∀ r : Fin k, 0 ≤ w r := fun r =>
    Finset.sum_nonneg fun i _ => by split_ifs; exact hp0 i; exact le_rfl
  have hw_sum : ∑ r : Fin k, w r = 1 := by
    unfold w
    rw [Finset.sum_comm]
    have h1 : ∀ i : Fin m, (∑ r : Fin k, if u i = a r then p i else 0) = p i := by
      intro i
      obtain ⟨r0, hr0⟩ := hmem_a (u i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      rw [Finset.sum_eq_single r0]
      · simp [hr0]
      · intro r _ hne
        have hne_val : u i ≠ a r := by
          rw [← hr0]; exact fun heq => hne (ha_anti.injective heq.symm)
        simp [hne_val]
      · intro h; exact absurd (Finset.mem_univ r0) h
    simp_rw [h1]
    exact hp1
  let F : ℕ → ℝ := fun j => ∑ r : Fin k, if r.val < j then w r else 0
  have hF0 : F 0 = 0 := by simp [F]
  have hFk : F k = 1 := by
    unfold F
    have : ∀ r : Fin k, r.val < k := fun r => r.isLt
    simp only [this, ↓reduceIte]
    exact hw_sum
  have hF_succ : ∀ r : Fin k, F (r.val + 1) = F r.val + w r := by
    intro r
    unfold F
    have hstep : ∀ l : Fin k, (if l.val < r.val + 1 then w l else 0) =
        (if l.val < r.val then w l else 0) + (if l = r then w l else 0) := by
      intro l
      by_cases h1 : l.val < r.val
      · have hne : l ≠ r := fun h => by subst h; exact lt_irrefl _ h1
        have h2 : l.val < r.val + 1 := by omega
        simp [h1, h2, hne]
      · by_cases h2 : l = r
        · subst h2; simp
        · have h3 : ¬ (l.val < r.val + 1) := by
            intro hlt; exact h2 (Fin.ext (by omega))
          simp [h1, h2, h3]
    simp_rw [hstep, Finset.sum_add_distrib]
    simp
  have hF_mono : Monotone F := by
    intro i j hij
    refine Finset.sum_le_sum fun r _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact hw0 r
    · exact le_rfl
  have htail_eq : ∀ r : Fin k, (∑ i : Fin m, if a r ≤ u i then p i else 0) = F (r.val + 1) := by
    intro r
    have hsplit : ∀ i : Fin m, (if a r ≤ u i then p i else 0) =
        ∑ l : Fin k, if l.val < r.val + 1 then (if u i = a l then p i else 0) else 0 := by
      intro i
      obtain ⟨l0, hl0⟩ := hmem_a (u i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      rw [Finset.sum_eq_single l0]
      · by_cases hlt : l0.val < r.val + 1
        · have hle : a r ≤ u i := by
            rw [← hl0]
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with heq | hlt'
            · rw [Fin.ext heq]
            · exact (ha_anti hlt').le
          simp [hlt, hl0, hle]
        · have hgt : r < l0 := Fin.lt_def.mpr (by omega)
          have hnot : ¬ (a r ≤ u i) := by rw [← hl0]; exact not_le_of_gt (ha_anti hgt)
          simp [hlt, hnot]
      · intro l _ hne
        have hne_val : u i ≠ a l := by
          rw [← hl0]; exact fun heq => hne (ha_anti.injective heq.symm)
        simp [hne_val]
      · intro h; exact absurd (Finset.mem_univ l0) h
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · rfl
    · simp
  -- On Set.Ioc (F r.val) (F (r.val + 1)), finQuantile u p t = a r
  have hq_on_Ioc : ∀ r : Fin k, ∀ t ∈ Set.Ioc (F r.val) (F (r.val + 1)),
      finQuantile u p t = a r := by
    intro r t ht
    have hmem_filt : a r ∈ S.filter (fun s => t ≤ ∑ i, if s ≤ u i then p i else 0) := by
      rw [Finset.mem_filter]
      exact ⟨ha_mem r, by rw [htail_eq r]; exact ht.2⟩
    have hne : (S.filter (fun s => t ≤ ∑ i, if s ≤ u i then p i else 0)).Nonempty := ⟨a r, hmem_filt⟩
    unfold finQuantile
    change (if h : (S.filter fun s => t ≤ ∑ i, if s ≤ u i then p i else 0).Nonempty then
      (S.filter fun s => t ≤ ∑ i, if s ≤ u i then p i else 0).max' h else 0) = a r
    rw [dif_pos hne]
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun s hs => ?_
      rw [Finset.mem_filter] at hs
      obtain ⟨l, rfl⟩ := hmem_a s hs.1
      by_contra hnot
      have hgt : a r < a l := lt_of_not_ge hnot
      have hlr : l < r := by
        by_contra hge
        have hrl : r ≤ l := le_of_not_gt hge
        rcases eq_or_lt_of_le hrl with rfl | hlt
        · exact lt_irrefl _ hgt
        · exact not_lt_of_ge (ha_anti hlt).le hgt
      have hle_F : F (l.val + 1) ≤ F r.val := hF_mono (Nat.succ_le_of_lt hlr)
      rw [htail_eq l] at hs
      linarith [ht.1]
    · exact Finset.le_max' _ _ hmem_filt
  -- Partition (0, 1] into ⋃ r, Set.Ioc (F r.val) (F (r.val + 1))
  have hunion : (⋃ r : Fin k, Set.Ioc (F r.val) (F (r.val + 1))) = Set.Ioc (0 : ℝ) 1 := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · rintro ⟨r, h1, h2⟩
      exact ⟨lt_of_le_of_lt (hF0 ▸ hF_mono (Nat.zero_le r.val)) h1,
             le_trans h2 (hFk ▸ hF_mono (Nat.succ_le_of_lt r.isLt))⟩
    · rintro ⟨ht0, ht1⟩
      -- Least j with t ≤ F j
      have hex : ∃ j : ℕ, j ≤ k ∧ t ≤ F j := ⟨k, le_rfl, by rw [hFk]; exact ht1⟩
      let j := Nat.find hex
      have hj_spec : j ≤ k ∧ t ≤ F j := Nat.find_spec hex
      have hj_pos : 0 < j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        have : t ≤ F 0 := hj0 ▸ hj_spec.2
        rw [hF0] at this; linarith
      let r : Fin k := ⟨j - 1, by omega⟩
      refine ⟨r, ?_, ?_⟩
      · by_contra hle
        have h1 : t ≤ F (j - 1) := le_of_not_gt hle
        have := Nat.find_min hex (show j - 1 < j by omega)
        exact this ⟨by omega, h1⟩
      · have : r.val + 1 = j := by simp [r]; omega
        rw [this]; exact hj_spec.2
  have hdisj : Pairwise (Function.onFun Disjoint fun r : Fin k => Set.Ioc (F r.val) (F (r.val + 1))) := by
    intro r1 r2 hne
    rw [Function.onFun, Set.disjoint_left]
    intro t ht1 ht2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : F (r1.val + 1) ≤ F r2.val := hF_mono (Nat.succ_le_of_lt hlt)
      linarith [ht1.2, ht2.1]
    · have : F (r2.val + 1) ≤ F r1.val := hF_mono (Nat.succ_le_of_lt hgt)
      linarith [ht2.2, ht1.1]
  have hint_piece : ∀ r : Fin k,
      IntegrableOn (finQuantile u p) (Set.Ioc (F r.val) (F (r.val + 1))) volume := by
    intro r
    exact (integrableOn_const (by simp : volume (Set.Ioc (F r.val) (F (r.val + 1))) ≠ ⊤)).congr_fun
      (fun t ht => (hq_on_Ioc r t ht).symm) measurableSet_Ioc
  have hint_Ioc : IntegrableOn (finQuantile u p) (Set.Ioc (0 : ℝ) 1) volume := by
    rw [← hunion]
    have hfin : (⋃ r ∈ (Finset.univ : Finset (Fin k)), Set.Ioc (F r.val) (F (r.val + 1))) =
        ⋃ r : Fin k, Set.Ioc (F r.val) (F (r.val + 1)) := by simp
    rw [← hfin]
    exact (Finset.univ : Finset (Fin k)).induction_on (by simp)
      (fun r s _ ih => by rw [Finset.set_biUnion_insert]; exact (hint_piece r).union ih)
  have hint_Ioo : IntegrableOn (finQuantile u p) (Set.Ioo (0 : ℝ) 1) volume :=
    hint_Ioc.mono_set Set.Ioo_subset_Ioc_self
  refine ⟨hint_Ioo, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← hunion]
  have hfin : (⋃ r ∈ (Finset.univ : Finset (Fin k)), Set.Ioc (F r.val) (F (r.val + 1))) =
      ⋃ r : Fin k, Set.Ioc (F r.val) (F (r.val + 1)) := by simp
  rw [← hfin, integral_biUnion_finset _ (fun r _ => measurableSet_Ioc)
    (fun r1 _ r2 _ hne => hdisj hne) (fun r _ => hint_piece r)]
  have hpiece_val : ∀ r : Fin k,
      ∫ t in Set.Ioc (F r.val) (F (r.val + 1)), finQuantile u p t = a r * w r := by
    intro r
    rw [setIntegral_congr_fun measurableSet_Ioc (hq_on_Ioc r), setIntegral_const,
      smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hF_mono (Nat.le_succ _))),
      hF_succ r, add_sub_cancel_left, mul_comm]
  simp_rw [hpiece_val]
  unfold w
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨r0, hr0⟩ := hmem_a (u i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  rw [Finset.sum_eq_single r0]
  · simp [hr0]
  · intro r _ hne
    have hne_val : u i ≠ a r := by
      rw [← hr0]; exact fun heq => hne (ha_anti.injective heq.symm)
    simp [hne_val]
  · intro h; exact absurd (Finset.mem_univ r0) h

/-- Dual sum bound from Gaussian isoperimetry: for finite partition Q and potentials u, v
satisfying u i + v j ≤ (dist x y + 2 d)² on Q i × Q j,
∑ u i μ(Q i) + ∑ v j ν(Q j) ≤ ∫₀¹ (Φ⁻¹((1+t)/2) - Φ⁻¹(t/2) + 2 d)² dt. -/
lemma dual_sum_le_quantile_integral {n m : ℕ} (hm : 0 < m)
    {μ ν : Measure (OMA.S_mo_288563.Space n)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hsum : μ + ν = (2 : ℝ≥0∞) • stdGaussian (OMA.S_mo_288563.Space n))
    (Q : Fin m → Set (OMA.S_mo_288563.Space n))
    (hQm : ∀ i, MeasurableSet (Q i))
    (hQd : Pairwise (Function.onFun Disjoint Q))
    (hQu : (⋃ i, Q i) = Set.univ)
    {d : ℝ} (hd : 0 ≤ d) (u v : Fin m → ℝ)
    (huv : ∀ i j, ∀ x ∈ Q i, ∀ y ∈ Q j, u i + v j ≤ (dist x y + 2 * d) ^ 2) :
    (∑ i : Fin m, u i * (μ (Q i)).toReal) + (∑ j : Fin m, v j * (ν (Q j)).toReal) ≤
      ∫ t in Set.Ioo (0 : ℝ) 1, (PhiInv ((1 + t) / 2) - PhiInv (t / 2) + 2 * d) ^ 2 := by
  let γ := stdGaussian (OMA.S_mo_288563.Space n)
  let p : Fin m → ℝ := fun i => (μ (Q i)).toReal
  let q : Fin m → ℝ := fun j => (ν (Q j)).toReal
  have hp0 : ∀ i, 0 ≤ p i := fun i => ENNReal.toReal_nonneg
  have hq0 : ∀ j, 0 ≤ q j := fun j => ENNReal.toReal_nonneg
  have hQu' : (⋃ i ∈ (Finset.univ : Finset (Fin m)), Q i) = Set.univ := by simpa using hQu
  have hp1 : ∑ i : Fin m, p i = 1 := by
    unfold p
    rw [← ENNReal.toReal_sum fun i _ => measure_ne_top μ (Q i),
      ← measure_biUnion_finset (fun i _ j _ hne => hQd hne) (fun i _ => hQm i), hQu',
      measure_univ, ENNReal.toReal_one]
  have hq1 : ∑ j : Fin m, q j = 1 := by
    unfold q
    rw [← ENNReal.toReal_sum fun j _ => measure_ne_top ν (Q j),
      ← measure_biUnion_finset (fun i _ j _ hne => hQd hne) (fun j _ => hQm j), hQu',
      measure_univ, ENNReal.toReal_one]
  have hμ_le_2γ : ∀ S : Set (OMA.S_mo_288563.Space n), μ S ≤ (2 : ℝ≥0∞) * γ S := fun S => by
    have h := congrArg (fun ρ : Measure (OMA.S_mo_288563.Space n) => ρ S) hsum
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul] at h
    calc μ S ≤ μ S + ν S := le_self_add
      _ = 2 * γ S := h
  have hν_le_2γ : ∀ S : Set (OMA.S_mo_288563.Space n), ν S ≤ (2 : ℝ≥0∞) * γ S := fun S => by
    have h := congrArg (fun ρ : Measure (OMA.S_mo_288563.Space n) => ρ S) hsum
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul] at h
    calc ν S ≤ μ S + ν S := le_add_self
      _ = 2 * γ S := h
  -- Pointwise quantile bound on (0, 1)
  have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      finQuantile u p t + finQuantile v q (1 - t) ≤
        (PhiInv ((1 + t) / 2) - PhiInv (t / 2) + 2 * d) ^ 2 := by
    intro t ht
    obtain ⟨_, htu⟩ := finQuantile_spec (u := u) hm hp0 hp1 ht.2.le
    obtain ⟨_, htv⟩ := finQuantile_spec (u := v) hm hq0 hq1 (show 1 - t ≤ 1 by linarith [ht.1])
    let s := finQuantile u p t
    let s' := finQuantile v q (1 - t)
    let A : Set (OMA.S_mo_288563.Space n) := ⋃ i ∈ Finset.univ.filter (fun i => s ≤ u i), Q i
    let B : Set (OMA.S_mo_288563.Space n) := ⋃ j ∈ Finset.univ.filter (fun j => s' ≤ v j), Q j
    have hμA : t ≤ (μ A).toReal := by
      have hrew : (μ A).toReal = ∑ i : Fin m, if s ≤ u i then p i else 0 := by
        unfold A p
        rw [measure_biUnion_finset (fun i _ j _ hne => hQd hne) (fun i _ => hQm i),
          ENNReal.toReal_sum fun i _ => measure_ne_top μ (Q i), Finset.sum_filter]
      rw [hrew]; exact htu
    have hνB : 1 - t ≤ (ν B).toReal := by
      have hrew : (ν B).toReal = ∑ j : Fin m, if s' ≤ v j then q j else 0 := by
        unfold B q
        rw [measure_biUnion_finset (fun i _ j _ hne => hQd hne) (fun j _ => hQm j),
          ENNReal.toReal_sum fun j _ => measure_ne_top ν (Q j), Finset.sum_filter]
      rw [hrew]; exact htv
    have hγA : t / 2 ≤ (γ A).toReal := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top γ A)) (hμ_le_2γ A)
      rw [ENNReal.toReal_mul] at h1
      simp only [ENNReal.toReal_ofNat] at h1
      linarith
    have hγB : (1 - t) / 2 ≤ (γ B).toReal := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top γ B)) (hν_le_2γ B)
      rw [ENNReal.toReal_mul] at h1
      simp only [ENNReal.toReal_ofNat] at h1
      linarith
    by_contra hgt
    have hstrict : (PhiInv ((1 + t) / 2) - PhiInv (t / 2) + 2 * d) ^ 2 < s + s' := lt_of_not_ge hgt
    let D : ℝ := PhiInv ((1 + t) / 2) - PhiInv (t / 2)
    have hD_pos : 0 < D := by
      unfold D
      have hlt : PhiInv (t / 2) < PhiInv ((1 + t) / 2) :=
        strictMonoOn_PhiInv ⟨by linarith [ht.1], by linarith [ht.2]⟩
          ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith)
      linarith
    have hss_pos : 0 < s + s' := lt_of_le_of_lt (sq_nonneg _) hstrict
    have hsqrt_gt : D + 2 * d < Real.sqrt (s + s') := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ D + 2 * d)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hstrict
    let r : ℝ := (D + (Real.sqrt (s + s') - 2 * d)) / 2
    have hr_gt_D : D < r := by unfold r; linarith
    have hr_pos : 0 < r := lt_trans hD_pos hr_gt_D
    have hr_lt : (r + 2 * d) ^ 2 < s + s' := by
      have h1 : r + 2 * d < Real.sqrt (s + s') := by unfold r; linarith
      calc (r + 2 * d) ^ 2 < Real.sqrt (s + s') ^ 2 := by
            exact pow_lt_pow_left₀ h1 (by linarith) (by norm_num)
        _ = s + s' := Real.sq_sqrt hss_pos.le
    -- Every a ∈ A and b ∈ B satisfy dist a b ≥ r, hence enlarge A r is disjoint from B
    have hdisj_AB : Disjoint {z : OMA.S_mo_288563.Space n | ∃ a ∈ A, dist z a < r} B := by
      rw [Set.disjoint_left]
      rintro z ⟨a, haA, hza⟩ hzB
      rw [Set.mem_iUnion₂] at haA hzB
      obtain ⟨i, hi, hai⟩ := haA
      obtain ⟨j, hj, hzj⟩ := hzB
      rw [Finset.mem_filter] at hi hj
      have huv_le := huv i j a hai z hzj
      have hdist_le : dist a z + 2 * d < r + 2 * d := by rw [dist_comm]; linarith
      have hsq_lt : (dist a z + 2 * d) ^ 2 < (r + 2 * d) ^ 2 :=
        pow_lt_pow_left₀ hdist_le (add_nonneg dist_nonneg (by linarith)) (by norm_num)
      linarith [hi.2, hj.2]
    have hEr_open : IsOpen {z : OMA.S_mo_288563.Space n | ∃ a ∈ A, dist z a < r} := by
      have : {z : OMA.S_mo_288563.Space n | ∃ a ∈ A, dist z a < r} = ⋃ a ∈ A, Metric.ball a r := by
        ext z; simp [Metric.mem_ball]
      rw [this]; exact isOpen_biUnion fun a _ => Metric.isOpen_ball
    have hB_meas : MeasurableSet B :=
      MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ => hQm j
    have hγA_pos : 0 < γ A := by
      by_contra h0
      have hzero : γ A = 0 := le_antisymm (le_of_not_gt h0) bot_le
      rw [hzero, ENNReal.toReal_zero] at hγA
      linarith [ht.1]
    have hγB_pos : 0 < γ B := by
      by_contra h0
      have hzero : γ B = 0 := le_antisymm (le_of_not_gt h0) bot_le
      rw [hzero, ENNReal.toReal_zero] at hγB
      linarith [ht.2]
    have hγEr_le : (γ {z | ∃ a ∈ A, dist z a < r}).toReal + (γ B).toReal ≤ 1 := by
      have hadd := measure_union hdisj_AB hB_meas (μ := γ)
      have hle1 : γ ({z | ∃ a ∈ A, dist z a < r} ∪ B) ≤ 1 := by
        simpa using measure_mono (μ := γ) (Set.subset_univ _)
      rw [hadd] at hle1
      have hto := (ENNReal.toReal_le_toReal
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top γ _, measure_ne_top γ _⟩)
        ENNReal.one_ne_top).mpr hle1
      rw [ENNReal.toReal_add (measure_ne_top γ _) (measure_ne_top γ _), ENNReal.toReal_one] at hto
      exact hto
    have hγA_lt1 : γ A < 1 := by
      have hsub : A ⊆ {z | ∃ a ∈ A, dist z a < r} := fun a ha => ⟨a, ha, by simp [hr_pos]⟩
      have hle : (γ A).toReal ≤ (γ {z | ∃ a ∈ A, dist z a < r}).toReal :=
        ENNReal.toReal_mono (measure_ne_top γ _) (measure_mono hsub)
      have hlt : (γ A).toReal < 1 := by linarith [ht.2]
      exact (ENNReal.toReal_lt_toReal (measure_ne_top γ A) ENNReal.one_ne_top).mp (by simpa using hlt)
    have hiso := gaussian_isoperimetry A hγA_pos hγA_lt1 hr_pos
    have hγA_oo : (γ A).toReal ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [ht.1], by
        have h := (ENNReal.toReal_lt_toReal (measure_ne_top γ A) ENNReal.one_ne_top).mpr hγA_lt1
        simpa using h⟩
    have hPhi_ge : PhiInv (t / 2) ≤ PhiInv (γ A).toReal := by
      rcases eq_or_lt_of_le hγA with h | h
      · rw [h]
      · exact (strictMonoOn_PhiInv ⟨by linarith [ht.1], by linarith [ht.2]⟩ hγA_oo h).le
    have hPhi_gt : (1 + t) / 2 < Phi (PhiInv (γ A).toReal + r) := by
      have h1 : PhiInv ((1 + t) / 2) < PhiInv (γ A).toReal + r := by unfold D at hr_gt_D; linarith
      calc (1 + t) / 2 = Phi (PhiInv ((1 + t) / 2)) :=
            (Phi_PhiInv ⟨by linarith [ht.1], by linarith [ht.2]⟩).symm
        _ < Phi (PhiInv (γ A).toReal + r) := strictMono_Phi h1
    linarith
  obtain ⟨hint_u, heq_u⟩ := integral_finQuantile u p hm hp0 hp1
  obtain ⟨hint_v, heq_v⟩ := integral_finQuantile v q hm hq0 hq1
  -- ∫_0^1 finQuantile v q (1 - t) dt = ∫_0^1 finQuantile v q t dt
  have hmp : MeasurePreserving (fun t : ℝ => 1 - t) volume volume :=
    (measurePreserving_add_left volume (1 : ℝ)).comp (Measure.measurePreserving_neg volume)
  let eflip : ℝ ≃ᵐ ℝ := (MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addLeft (1 : ℝ))
  have heflip_eq : (eflip : ℝ → ℝ) = fun t : ℝ => 1 - t := by
    ext t; simp [eflip, sub_eq_add_neg]
  have hpre : eflip ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    rw [heflip_eq]; ext t; simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
  have hmp_e : MeasurePreserving eflip volume volume := by rw [heflip_eq]; exact hmp
  have hint_v' : IntegrableOn (fun t => finQuantile v q (1 - t)) (Set.Ioo (0 : ℝ) 1) volume := by
    have h := (hmp_e.integrableOn_comp_preimage eflip.measurableEmbedding (s := Set.Ioo (0 : ℝ) 1)
      (f := finQuantile v q)).mpr hint_v
    rw [hpre, heflip_eq] at h
    exact h
  have heq_v' : ∫ t in Set.Ioo (0 : ℝ) 1, finQuantile v q (1 - t) = ∑ j : Fin m, v j * q j := by
    have h := hmp_e.setIntegral_preimage_emb eflip.measurableEmbedding (finQuantile v q) (Set.Ioo (0 : ℝ) 1)
    rw [hpre, heq_v, heflip_eq] at h
    exact h
  rw [← heq_u, ← heq_v', ← integral_add hint_u hint_v']
  exact setIntegral_mono_on (hint_u.add hint_v') (integrableOn_opt_integrand d) measurableSet_Ioo hpt

/-- Tail bound for the lifted discrete coupling when one cell is the tail cell Q k0 = Kᶜ. -/
lemma discrete_tail_bound {n m : ℕ} {μ ν : Measure (OMA.S_mo_288563.Space n)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hsum : μ + ν = (2 : ℝ≥0∞) • stdGaussian (OMA.S_mo_288563.Space n))
    (Q : Fin m → Set (OMA.S_mo_288563.Space n)) (hQm : ∀ k, MeasurableSet (Q k))
    (k0 : Fin m) {R : ℝ} (hR_pos : 0 < R)
    (hnorm_Q : ∀ k : Fin m, k ≠ k0 → ∀ x ∈ Q k, ‖x‖ ^ 2 ≤ (n + 1 : ℕ) * R ^ 2)
    (hnorm2_int : Integrable (fun x : OMA.S_mo_288563.Space n => ‖x‖ ^ 2) (stdGaussian (OMA.S_mo_288563.Space n)))
    (w : Fin m → Fin m → ℝ≥0∞)
    (hsum_wν : ∀ k1, ∑ k2 : Fin m, w k1 k2 * ν (Q k2) ≤ 1)
    (hsum_wμ : ∀ k2, ∑ k1 : Fin m, w k1 k2 * μ (Q k1) ≤ 1) :
    (∑ k1 : Fin m, ∑ k2 : Fin m,
      if k1 = k0 ∨ k2 = k0 then
        w k1 k2 * ∫⁻ z, (ENNReal.ofReal (2 * ‖z.1‖ ^ 2) + ENNReal.ofReal (2 * ‖z.2‖ ^ 2))
          ∂((μ.restrict (Q k1)).prod (ν.restrict (Q k2)))
      else 0) ≤
    ENNReal.ofReal (8 * ∫ x in Q k0, (‖x‖ ^ 2 + (n + 1 : ℕ) * R ^ 2)
      ∂(stdGaussian (OMA.S_mo_288563.Space n))) := by
  let γ := stdGaussian (OMA.S_mo_288563.Space n)
  let F : Fin m → Fin m → ℝ≥0∞ := fun k1 k2 =>
    w k1 k2 * ∫⁻ z, (ENNReal.ofReal (2 * ‖z.1‖ ^ 2) + ENNReal.ofReal (2 * ‖z.2‖ ^ 2))
      ∂((μ.restrict (Q k1)).prod (ν.restrict (Q k2)))
  change (∑ k1 : Fin m, ∑ k2 : Fin m, if k1 = k0 ∨ k2 = k0 then F k1 k2 else 0) ≤ _
  have hle_AB : ∀ k1 k2 : Fin m,
      (if k1 = k0 ∨ k2 = k0 then F k1 k2 else 0) ≤
      (if k1 = k0 then F k1 k2 else 0) + (if k2 = k0 then F k1 k2 else 0) := by
    intro k1 k2
    by_cases h1 : k1 = k0 <;> by_cases h2 : k2 = k0 <;> simp [h1, h2]
  have hprod_eval : ∀ k1 k2 : Fin m,
      ∫⁻ z, (ENNReal.ofReal (2 * ‖z.1‖ ^ 2) + ENNReal.ofReal (2 * ‖z.2‖ ^ 2))
        ∂((μ.restrict (Q k1)).prod (ν.restrict (Q k2))) =
      ν (Q k2) * (∫⁻ x in Q k1, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂μ) +
      μ (Q k1) * (∫⁻ y in Q k2, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν) := by
    intro k1 k2
    have hm1 : Measurable (fun x : OMA.S_mo_288563.Space n => ENNReal.ofReal (2 * ‖x‖ ^ 2)) := by fun_prop
    have hm1_fst : Measurable (fun z : OMA.S_mo_288563.Space n × OMA.S_mo_288563.Space n =>
        ENNReal.ofReal (2 * ‖z.1‖ ^ 2)) := hm1.comp measurable_fst
    have hm1_snd : Measurable (fun z : OMA.S_mo_288563.Space n × OMA.S_mo_288563.Space n =>
        ENNReal.ofReal (2 * ‖z.2‖ ^ 2)) := hm1.comp measurable_snd
    rw [lintegral_add_left hm1_fst, lintegral_prod _ hm1_fst.aemeasurable, lintegral_prod _ hm1_snd.aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply_univ]
    rw [lintegral_mul_const _ hm1, mul_comm (∫⁻ x in Q k1, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂μ),
      mul_comm (∫⁻ y in Q k2, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν)]
  have hA_bound :
      (∑ k2 : Fin m, F k0 k2) ≤
      (∫⁻ x in Q k0, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂μ) +
      (∫⁻ y in Q k0, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν) +
      ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * μ (Q k0) := by
    unfold F
    simp_rw [hprod_eval, mul_add, Finset.sum_add_distrib]
    have hA1 : (∑ k2 : Fin m, w k0 k2 * (ν (Q k2) * ∫⁻ x in Q k0, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂μ)) ≤
        ∫⁻ x in Q k0, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂μ := by
      simp_rw [← mul_assoc, ← Finset.sum_mul]
      calc (∑ k2 : Fin m, w k0 k2 * ν (Q k2)) * ∫⁻ x in Q k0, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂μ
          ≤ 1 * ∫⁻ x in Q k0, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂μ := mul_le_mul' (hsum_wν k0) le_rfl
        _ = ∫⁻ x in Q k0, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂μ := one_mul _
    have hA2 : (∑ k2 : Fin m, w k0 k2 * (μ (Q k0) * ∫⁻ y in Q k2, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν)) ≤
        (∫⁻ y in Q k0, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν) +
        ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * μ (Q k0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
      refine add_le_add ?_ ?_
      · have hw0 : w k0 k0 * μ (Q k0) ≤ 1 :=
          le_trans (Finset.single_le_sum (f := fun k1 => w k1 k0 * μ (Q k1))
            (fun _ _ => bot_le) (Finset.mem_univ k0)) (hsum_wμ k0)
        rw [← mul_assoc]
        calc (w k0 k0 * μ (Q k0)) * ∫⁻ y in Q k0, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν
            ≤ 1 * ∫⁻ y in Q k0, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν := mul_le_mul' hw0 le_rfl
          _ = ∫⁻ y in Q k0, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν := one_mul _
      · have hne_term : ∀ k2 ∈ Finset.univ.erase k0,
            w k0 k2 * (μ (Q k0) * ∫⁻ y in Q k2, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν) ≤
            (w k0 k2 * ν (Q k2)) * (ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * μ (Q k0)) := by
          intro k2 hk2
          have hk2_ne : k2 ≠ k0 := Finset.ne_of_mem_erase hk2
          have hle_int : ∫⁻ y in Q k2, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν ≤
              ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * ν (Q k2) := by
            calc ∫⁻ y in Q k2, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν
                ≤ ∫⁻ _y in Q k2, ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) ∂ν := by
                  refine lintegral_mono_ae ?_
                  filter_upwards [ae_restrict_mem (hQm k2)] with y hy
                  exact ENNReal.ofReal_le_ofReal (by linarith [hnorm_Q k2 hk2_ne y hy])
              _ = ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * ν (Q k2) := by
                  rw [lintegral_const, Measure.restrict_apply_univ]
          calc w k0 k2 * (μ (Q k0) * ∫⁻ y in Q k2, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν)
              ≤ w k0 k2 * (μ (Q k0) * (ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * ν (Q k2))) :=
                mul_le_mul' le_rfl (mul_le_mul' le_rfl hle_int)
            _ = (w k0 k2 * ν (Q k2)) * (ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * μ (Q k0)) := by ring
        calc ∑ k2 ∈ Finset.univ.erase k0,
              w k0 k2 * (μ (Q k0) * ∫⁻ y in Q k2, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν)
            ≤ ∑ k2 ∈ Finset.univ.erase k0,
              (w k0 k2 * ν (Q k2)) * (ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * μ (Q k0)) :=
              Finset.sum_le_sum hne_term
          _ = (∑ k2 ∈ Finset.univ.erase k0, w k0 k2 * ν (Q k2)) *
                (ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * μ (Q k0)) := (Finset.sum_mul ..).symm
          _ ≤ 1 * (ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * μ (Q k0)) :=
              mul_le_mul' (le_trans (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)) (hsum_wν k0)) le_rfl
          _ = ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * μ (Q k0) := one_mul _
    calc _ ≤ (∫⁻ x in Q k0, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂μ) +
            ((∫⁻ y in Q k0, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν) +
              ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * μ (Q k0)) := add_le_add hA1 hA2
      _ = _ := by ring
  have hB_bound :
      (∑ k1 : Fin m, F k1 k0) ≤
      (∫⁻ y in Q k0, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν) +
      (∫⁻ x in Q k0, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂μ) +
      ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * ν (Q k0) := by
    unfold F
    simp_rw [hprod_eval, mul_add, Finset.sum_add_distrib]
    have hB2 : (∑ k1 : Fin m, w k1 k0 * (μ (Q k1) * ∫⁻ y in Q k0, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν)) ≤
        ∫⁻ y in Q k0, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν := by
      simp_rw [← mul_assoc, ← Finset.sum_mul]
      calc (∑ k1 : Fin m, w k1 k0 * μ (Q k1)) * ∫⁻ y in Q k0, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν
          ≤ 1 * ∫⁻ y in Q k0, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν := mul_le_mul' (hsum_wμ k0) le_rfl
        _ = ∫⁻ y in Q k0, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν := one_mul _
    have hB1 : (∑ k1 : Fin m, w k1 k0 * (ν (Q k0) * ∫⁻ x in Q k1, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂μ)) ≤
        (∫⁻ x in Q k0, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂μ) +
        ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * ν (Q k0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
      refine add_le_add ?_ ?_
      · have hw0 : w k0 k0 * ν (Q k0) ≤ 1 :=
          le_trans (Finset.single_le_sum (f := fun k2 => w k0 k2 * ν (Q k2))
            (fun _ _ => bot_le) (Finset.mem_univ k0)) (hsum_wν k0)
        rw [← mul_assoc]
        calc (w k0 k0 * ν (Q k0)) * ∫⁻ x in Q k0, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂μ
            ≤ 1 * ∫⁻ x in Q k0, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂μ := mul_le_mul' hw0 le_rfl
          _ = ∫⁻ x in Q k0, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂μ := one_mul _
      · have hne_term : ∀ k1 ∈ Finset.univ.erase k0,
            w k1 k0 * (ν (Q k0) * ∫⁻ x in Q k1, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂μ) ≤
            (w k1 k0 * μ (Q k1)) * (ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * ν (Q k0)) := by
          intro k1 hk1
          have hk1_ne : k1 ≠ k0 := Finset.ne_of_mem_erase hk1
          have hle_int : ∫⁻ x in Q k1, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂μ ≤
              ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * μ (Q k1) := by
            calc ∫⁻ x in Q k1, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂μ
                ≤ ∫⁻ _x in Q k1, ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) ∂μ := by
                  refine lintegral_mono_ae ?_
                  filter_upwards [ae_restrict_mem (hQm k1)] with x hx
                  exact ENNReal.ofReal_le_ofReal (by linarith [hnorm_Q k1 hk1_ne x hx])
              _ = ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * μ (Q k1) := by
                  rw [lintegral_const, Measure.restrict_apply_univ]
          calc w k1 k0 * (ν (Q k0) * ∫⁻ x in Q k1, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂μ)
              ≤ w k1 k0 * (ν (Q k0) * (ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * μ (Q k1))) :=
                mul_le_mul' le_rfl (mul_le_mul' le_rfl hle_int)
            _ = (w k1 k0 * μ (Q k1)) * (ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * ν (Q k0)) := by ring
        calc ∑ k1 ∈ Finset.univ.erase k0,
              w k1 k0 * (ν (Q k0) * ∫⁻ x in Q k1, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂μ)
            ≤ ∑ k1 ∈ Finset.univ.erase k0,
              (w k1 k0 * μ (Q k1)) * (ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * ν (Q k0)) :=
              Finset.sum_le_sum hne_term
          _ = (∑ k1 ∈ Finset.univ.erase k0, w k1 k0 * μ (Q k1)) *
                (ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * ν (Q k0)) := (Finset.sum_mul ..).symm
          _ ≤ 1 * (ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * ν (Q k0)) :=
              mul_le_mul' (le_trans (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)) (hsum_wμ k0)) le_rfl
          _ = ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * ν (Q k0) := one_mul _
    calc _ ≤ ((∫⁻ x in Q k0, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂μ) +
              ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * ν (Q k0)) +
            (∫⁻ y in Q k0, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν) := add_le_add hB1 hB2
      _ = _ := by ring
  have h1 : (∑ k1 : Fin m, ∑ k2 : Fin m, if k1 = k0 ∨ k2 = k0 then F k1 k2 else 0) ≤
      (∑ k2 : Fin m, F k0 k2) + (∑ k1 : Fin m, F k1 k0) := by
    calc _ ≤ ∑ k1 : Fin m, ∑ k2 : Fin m,
          ((if k1 = k0 then F k1 k2 else 0) + (if k2 = k0 then F k1 k2 else 0)) :=
          Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => hle_AB k1 k2
      _ = (∑ k1 : Fin m, ∑ k2 : Fin m, if k1 = k0 then F k1 k2 else 0) +
          (∑ k1 : Fin m, ∑ k2 : Fin m, if k2 = k0 then F k1 k2 else 0) := by
          simp_rw [Finset.sum_add_distrib]
      _ = (∑ k2 : Fin m, F k0 k2) + (∑ k1 : Fin m, F k1 k0) := by
          congr 1
          · rw [Finset.sum_eq_single k0]
            · simp
            · intro k1 _ hk1; simp [hk1]
            · intro h; exact absurd (Finset.mem_univ k0) h
          · refine Finset.sum_congr rfl fun k1 _ => ?_
            rw [Finset.sum_eq_single k0]
            · simp
            · intro k2 _ hk2; simp [hk2]
            · intro h; exact absurd (Finset.mem_univ k0) h
  have hμν_int : (∫⁻ x in Q k0, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂μ) +
      (∫⁻ y in Q k0, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν) =
      2 * ∫⁻ x in Q k0, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂γ := by
    have hres : μ.restrict (Q k0) + ν.restrict (Q k0) = (2 : ℝ≥0∞) • γ.restrict (Q k0) := by
      rw [← Measure.restrict_add, hsum, Measure.restrict_smul]
    rw [← lintegral_add_measure, hres, lintegral_smul_measure]; rfl
  have hμν_m : μ (Q k0) + ν (Q k0) = 2 * γ (Q k0) := by
    have h := congrArg (fun ρ : Measure (OMA.S_mo_288563.Space n) => ρ (Q k0)) hsum
    simpa only [Measure.add_apply, Measure.smul_apply, smul_eq_mul] using h
  have hsum_AB : (∑ k1 : Fin m, ∑ k2 : Fin m, if k1 = k0 ∨ k2 = k0 then F k1 k2 else 0) ≤
      2 * (2 * ∫⁻ x in Q k0, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂γ) +
      ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * (2 * γ (Q k0)) := by
    rw [← hμν_int, ← hμν_m]
    calc _ ≤ (∑ k2 : Fin m, F k0 k2) + (∑ k1 : Fin m, F k1 k0) := h1
      _ ≤ ((∫⁻ x in Q k0, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂μ) +
            (∫⁻ y in Q k0, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν) +
            ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * μ (Q k0)) +
          ((∫⁻ y in Q k0, ENNReal.ofReal (2 * ‖y‖ ^ 2) ∂ν) +
            (∫⁻ x in Q k0, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂μ) +
            ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * ν (Q k0)) := add_le_add hA_bound hB_bound
      _ = _ := by ring
  have htail_enn : 2 * (2 * ∫⁻ x in Q k0, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂γ) +
      ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * (2 * γ (Q k0)) ≤
      ENNReal.ofReal (8 * ∫ x in Q k0, (‖x‖ ^ 2 + (n + 1 : ℕ) * R ^ 2) ∂γ) := by
    have hint_tail : IntegrableOn (fun x : OMA.S_mo_288563.Space n => ‖x‖ ^ 2 + (n + 1 : ℕ) * R ^ 2)
        (Q k0) γ :=
      hnorm2_int.integrableOn.add (integrableOn_const (measure_ne_top γ _))
    rw [← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hint_tail.const_mul 8)
        (Eventually.of_forall fun _ => by positivity)]
    have hl1 : 2 * (2 * ∫⁻ x in Q k0, ENNReal.ofReal (2 * ‖x‖ ^ 2) ∂γ) =
        ∫⁻ x in Q k0, ENNReal.ofReal (8 * ‖x‖ ^ 2) ∂γ := by
      rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun x => ?_
      have h4 : (2 : ℝ≥0∞) * (2 * ENNReal.ofReal (2 * ‖x‖ ^ 2)) =
          ENNReal.ofReal 4 * ENNReal.ofReal (2 * ‖x‖ ^ 2) := by
        rw [← mul_assoc]; norm_num
      rw [h4, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    have hl2 : ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * (2 * γ (Q k0)) =
        ∫⁻ _x in Q k0, ENNReal.ofReal (4 * ((n + 1 : ℕ) * R ^ 2)) ∂γ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      have hmul : ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2)) * (2 * γ (Q k0)) =
          (ENNReal.ofReal 2 * ENNReal.ofReal (2 * ((n + 1 : ℕ) * R ^ 2))) * γ (Q k0) := by
        norm_num; ring
      rw [hmul, ← ENNReal.ofReal_mul (by norm_num)]
      congr 2; ring
    rw [hl1, hl2, ← lintegral_add_left (by fun_prop)]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg R, hR_pos])
  exact le_trans hsum_AB htail_enn

lemma integrable_norm_sq_stdGaussian (n : ℕ) :
    Integrable (fun x : OMA.S_mo_288563.Space n => ‖x‖ ^ 2) (stdGaussian (OMA.S_mo_288563.Space n)) := by
  have hmeas_toLp : Measurable (WithLp.toLp 2 : PiSpace n → OMA.S_mo_288563.Space n) :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.measurable
  have hrew : stdGaussian (OMA.S_mo_288563.Space n) = (γPi n).map (WithLp.toLp 2) :=
    ProbabilityTheory.map_pi_eq_stdGaussian.symm
  rw [hrew, integrable_map_measure (by fun_prop) hmeas_toLp.aemeasurable]
  have hcomp : ((fun x : OMA.S_mo_288563.Space n => ‖x‖ ^ 2) ∘ WithLp.toLp 2) =
      fun y : PiSpace n => ∑ i : Fin (n + 1), |y i| ^ 2 := by
    ext y
    simp only [Function.comp_apply]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => by simp
  rw [hcomp]
  exact integrable_finsetSum _ fun i _ => integrable_γPi_coord_pow i 2

lemma tendsto_gaussian_cube_tail (n : ℕ) :
    Tendsto (fun R : ℝ =>
      ∫ x in ({x : OMA.S_mo_288563.Space n | ∀ i : Fin (n + 1), x i ∈ Set.Ico (-R) R})ᶜ,
        (‖x‖ ^ 2 + (n + 1 : ℕ) * R ^ 2) ∂(stdGaussian (OMA.S_mo_288563.Space n)))
      atTop (𝓝 0) := by
  let γ := stdGaussian (OMA.S_mo_288563.Space n)
  let KR : ℝ → Set (OMA.S_mo_288563.Space n) := fun R => {x | ∀ i : Fin (n + 1), x i ∈ Set.Ico (-R) R}
  have hKR_meas : ∀ R : ℝ, MeasurableSet (KR R) := fun R => by
    have heq : KR R = ⋂ i : Fin (n + 1), (fun x : OMA.S_mo_288563.Space n => x i) ⁻¹' Set.Ico (-R) R := by
      ext x; simp [KR]
    rw [heq]
    exact MeasurableSet.iInter fun i =>
      (continuous_apply i |>.comp (EuclideanSpace.equiv (Fin (n + 1)) ℝ).continuous).measurable
        measurableSet_Ico
  have hpt_le : ∀ R : ℝ, 0 ≤ R → ∀ x ∈ (KR R)ᶜ,
      ‖x‖ ^ 2 + (n + 1 : ℕ) * R ^ 2 ≤ ((n + 2 : ℕ) : ℝ) * ‖x‖ ^ 2 := by
    intro R hR x hx
    simp only [Set.mem_compl_iff, KR, Set.mem_ofPred_eq, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    have hxi : R ≤ |x i| := by
      simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at hi
      rcases hi with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; exact h
    have hR2 : R ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
      have h1 : R ^ 2 ≤ |x i| ^ 2 := pow_le_pow_left₀ hR hxi 2
      have h2 : ‖x i‖ ^ 2 ≤ ∑ j : Fin (n + 1), ‖x j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      rw [Real.norm_eq_abs] at h2
      linarith
    have hcast : ((n + 2 : ℕ) : ℝ) = 1 + ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    nlinarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
  have heq_ind : ∀ R : ℝ, ∫ x in (KR R)ᶜ, (‖x‖ ^ 2 + (n + 1 : ℕ) * R ^ 2) ∂γ =
      ∫ x, (KR R)ᶜ.indicator (fun x => ‖x‖ ^ 2 + (n + 1 : ℕ) * R ^ 2) x ∂γ := fun R =>
    (integral_indicator (hKR_meas R).compl).symm
  change Tendsto (fun R : ℝ => ∫ x in (KR R)ᶜ, (‖x‖ ^ 2 + (n + 1 : ℕ) * R ^ 2) ∂γ) atTop (𝓝 0)
  simp_rw [heq_ind]
  have hzero : (0 : ℝ) = ∫ _x : OMA.S_mo_288563.Space n, (0 : ℝ) ∂γ := by simp
  rw [hzero]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => ((n + 2 : ℕ) : ℝ) * ‖x‖ ^ 2)
    (Eventually.of_forall fun R =>
      (((continuous_norm.pow 2).add continuous_const).measurable.indicator (hKR_meas R).compl).aestronglyMeasurable)
    ?_ ((integrable_norm_sq_stdGaussian n).const_mul _) (Eventually.of_forall fun x => ?_)
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with R hR
    filter_upwards with x
    by_cases hx : x ∈ (KR R)ᶜ
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hpt_le R hR x hx
    · rw [Set.indicator_of_notMem hx, norm_zero]
      positivity
  · let R0 : ℝ := 1 + ∑ i : Fin (n + 1), |x i|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioi_mem_atTop R0] with R hR
    have hx_in : x ∈ KR R := fun i => by
      have hi : |x i| ≤ ∑ j : Fin (n + 1), |x j| :=
        Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      have hlt : |x i| < R := by simp only [Set.mem_Ioi, R0] at hR; linarith
      exact ⟨by linarith [(abs_lt.mp hlt).1], (abs_lt.mp hlt).2⟩
    simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx_in)]

/-- Existence of a finite measurable partition of Space n into a tail cell Q k0 = K_Rᶜ and
interior cubes of diameter ≤ d with centers ctr k and squared norm ≤ (n+1) R². -/
lemma exists_grid_partition (n : ℕ) {R d : ℝ} (hR_pos : 0 < R) (hd_pos : 0 < d) :
    ∃ (m : ℕ) (_ : 0 < m) (k0 : Fin m)
      (Q : Fin m → Set (OMA.S_mo_288563.Space n))
      (ctr : Fin m → OMA.S_mo_288563.Space n),
      (∀ k, MeasurableSet (Q k)) ∧
      Pairwise (Function.onFun Disjoint Q) ∧
      (⋃ k : Fin m, Q k) = Set.univ ∧
      Q k0 = ({x : OMA.S_mo_288563.Space n | ∀ i : Fin (n + 1), x i ∈ Set.Ico (-R) R})ᶜ ∧
      (∀ k : Fin m, k ≠ k0 → ∀ x ∈ Q k, dist x (ctr k) ≤ d) ∧
      (∀ k : Fin m, k ≠ k0 → ∀ x ∈ Q k, ‖x‖ ^ 2 ≤ (n + 1 : ℕ) * R ^ 2) := by
  let KR : Set (OMA.S_mo_288563.Space n) := {x | ∀ i : Fin (n + 1), x i ∈ Set.Ico (-R) R}
  have hKR_meas : MeasurableSet KR := by
    have heq : KR = ⋂ i : Fin (n + 1), (fun x : OMA.S_mo_288563.Space n => x i) ⁻¹' Set.Ico (-R) R := by
      ext x; simp [KR]
    rw [heq]
    exact MeasurableSet.iInter fun i =>
      (continuous_apply i |>.comp (EuclideanSpace.equiv (Fin (n + 1)) ℝ).continuous).measurable
        measurableSet_Ico
  obtain ⟨N0, hN0⟩ := exists_nat_gt (Real.sqrt (n + 1 : ℕ) * R / d)
  let N : ℕ := max 1 N0
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let h : ℝ := R / (N : ℝ)
  have hh_pos : 0 < h := div_pos hR_pos hN_posR
  have hd_grid : Real.sqrt (n + 1 : ℕ) * h ≤ d := by
    have hNgt : Real.sqrt (n + 1 : ℕ) * R / d < (N : ℝ) :=
      lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_max_right _ _))
    unfold h
    rw [div_lt_iff₀ hd_pos] at hNgt
    rw [mul_div_assoc', div_le_iff₀ hN_posR]
    linarith
  let Grid := Fin (n + 1) → Fin (2 * N)
  let cell : Grid → Set (OMA.S_mo_288563.Space n) := fun g =>
    {x | ∀ i : Fin (n + 1), x i ∈ Set.Ico (-R + (g i).val * h) (-R + ((g i).val + 1) * h)}
  let center : Grid → OMA.S_mo_288563.Space n := fun g =>
    WithLp.toLp 2 (fun i => -R + (g i).val * h)
  have hcell_meas : ∀ g : Grid, MeasurableSet (cell g) := fun g => by
    have heq : cell g = ⋂ i : Fin (n + 1),
        (fun x : OMA.S_mo_288563.Space n => x i) ⁻¹' Set.Ico (-R + (g i).val * h) (-R + ((g i).val + 1) * h) := by
      ext x; simp [cell]
    rw [heq]
    exact MeasurableSet.iInter fun i =>
      (continuous_apply i |>.comp (EuclideanSpace.equiv (Fin (n + 1)) ℝ).continuous).measurable
        measurableSet_Ico
  have hcell_sub : ∀ g : Grid, cell g ⊆ KR := fun g x hx i => by
    have hi := hx i
    have hg_lt : ((g i).val + 1 : ℕ) ≤ 2 * N := Nat.succ_le_of_lt (g i).isLt
    have hg_le : (((g i).val : ℝ) + 1) * h ≤ 2 * R := by
      have h1 : (((g i).val : ℝ) + 1) ≤ (2 * N : ℕ) := by exact_mod_cast hg_lt
      calc (((g i).val : ℝ) + 1) * h ≤ ((2 * N : ℕ) : ℝ) * h := mul_le_mul_of_nonneg_right h1 hh_pos.le
        _ = 2 * R := by unfold h; push_cast; field_simp [hN_posR.ne']
    exact ⟨by linarith [hi.1, mul_nonneg (Nat.cast_nonneg (g i).val) hh_pos.le], by linarith [hi.2]⟩
  have hcell_disj : Pairwise (Function.onFun Disjoint cell) := by
    intro g1 g2 hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    have hex : ∃ i, g1 i ≠ g2 i := by
      by_contra hall
      exact hne (funext fun i => not_ne_iff.mp fun hi => hall ⟨i, hi⟩)
    obtain ⟨i, hi⟩ := hex
    have h1 := hx1 i; have h2 := hx2 i
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
    · have hle : ((g1 i).val : ℝ) + 1 ≤ (g2 i).val := by exact_mod_cast Nat.succ_le_of_lt hlt
      have : ((g1 i).val + 1 : ℝ) * h ≤ (g2 i).val * h := mul_le_mul_of_nonneg_right hle hh_pos.le
      linarith [h1.2, h2.1]
    · have hle : ((g2 i).val : ℝ) + 1 ≤ (g1 i).val := by exact_mod_cast Nat.succ_le_of_lt hgt
      have : ((g2 i).val + 1 : ℝ) * h ≤ (g1 i).val * h := mul_le_mul_of_nonneg_right hle hh_pos.le
      linarith [h2.2, h1.1]
  have hcell_union : (⋃ g : Grid, cell g) = KR := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨g, hg⟩; exact hcell_sub g hg
    · intro hx
      have hcoord : ∀ i : Fin (n + 1),
          ∃ k : Fin (2 * N), x i ∈ Set.Ico (-R + k.val * h) (-R + (k.val + 1) * h) := by
        intro i
        have hi := hx i
        let q : ℝ := (x i + R) / h
        have hq0 : 0 ≤ q := div_nonneg (by linarith [hi.1]) hh_pos.le
        have hq_lt : q < (2 * N : ℝ) := by
          unfold q h
          rw [div_lt_iff₀ (div_pos hR_pos hN_posR)]
          have : (2 * (N : ℝ)) * (R / (N : ℝ)) = 2 * R := by field_simp [hN_posR.ne']
          linarith [hi.2]
        let kNat : ℕ := Nat.floor q
        have hk_lt : kNat < 2 * N := by
          rw [Nat.floor_lt hq0]
          exact_mod_cast hq_lt
        refine ⟨⟨kNat, hk_lt⟩, ?_, ?_⟩
        · have hle : (kNat : ℝ) ≤ q := Nat.floor_le hq0
          have hmul : (kNat : ℝ) * h ≤ x i + R := by
            have := mul_le_mul_of_nonneg_right hle hh_pos.le
            rwa [div_mul_cancel₀ _ hh_pos.ne'] at this
          linarith
        · have hlt : q < (kNat : ℝ) + 1 := Nat.lt_floor_add_one q
          have hmul : x i + R < ((kNat : ℝ) + 1) * h := by
            have := mul_lt_mul_of_pos_right hlt hh_pos
            rwa [div_mul_cancel₀ _ hh_pos.ne'] at this
          linarith
      choose g hg using hcoord
      exact ⟨g, hg⟩
  have hcell_diam : ∀ g : Grid, ∀ x ∈ cell g, dist x (center g) ≤ d := by
    intro g x hx
    rw [EuclideanSpace.dist_eq]
    have hsq : ∑ i : Fin (n + 1), dist (x i) ((center g) i) ^ 2 ≤ (n + 1 : ℕ) * h ^ 2 := by
      calc ∑ i : Fin (n + 1), dist (x i) ((center g) i) ^ 2
          ≤ ∑ _i : Fin (n + 1), h ^ 2 := Finset.sum_le_sum fun i _ => by
              have hi := hx i
              have hc : (center g) i = -R + (g i).val * h := rfl
              rw [hc, Real.dist_eq, abs_of_nonneg (by linarith [hi.1])]
              exact pow_le_pow_left₀ (by linarith [hi.1]) (by linarith [hi.2]) 2
        _ = (n + 1 : ℕ) * h ^ 2 := by simp
    calc Real.sqrt (∑ i : Fin (n + 1), dist (x i) ((center g) i) ^ 2)
        ≤ Real.sqrt ((n + 1 : ℕ) * h ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (n + 1 : ℕ) * h := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hh_pos.le]
      _ ≤ d := hd_grid
  have hnorm_on_KR : ∀ x ∈ KR, ‖x‖ ^ 2 ≤ (n + 1 : ℕ) * R ^ 2 := by
    intro x hx
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    calc ∑ i : Fin (n + 1), ‖x i‖ ^ 2
        ≤ ∑ _i : Fin (n + 1), R ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [Real.norm_eq_abs]
            have hxi : |x i| ≤ R := abs_le.mpr ⟨(hx i).1, (hx i).2.le⟩
            exact pow_le_pow_left₀ (abs_nonneg _) hxi 2
      _ = (n + 1 : ℕ) * R ^ 2 := by simp
  let eIdx : Option Grid ≃ Fin (Fintype.card (Option Grid)) := Fintype.equivFin (Option Grid)
  let m : ℕ := Fintype.card (Option Grid)
  let k0 : Fin m := eIdx none
  let Q : Fin m → Set (OMA.S_mo_288563.Space n) := fun k =>
    match eIdx.symm k with
    | none => KRᶜ
    | some g => cell g
  let ctr : Fin m → OMA.S_mo_288563.Space n := fun k =>
    match eIdx.symm k with
    | none => 0
    | some g => center g
  refine ⟨m, Fintype.card_pos, k0, Q, ctr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; unfold Q; cases eIdx.symm k with
    | none => exact hKR_meas.compl
    | some g => exact hcell_meas g
  · intro k1 k2 hne
    have hne' : eIdx.symm k1 ≠ eIdx.symm k2 := fun h => hne (eIdx.symm.injective h)
    unfold Q; rw [Function.onFun]
    cases h1 : eIdx.symm k1 with
    | none =>
      cases h2 : eIdx.symm k2 with
      | none => rw [h1, h2] at hne'; exact absurd rfl hne'
      | some g2 => exact disjoint_compl_left.mono_right (hcell_sub g2)
    | some g1 =>
      cases h2 : eIdx.symm k2 with
      | none => exact disjoint_compl_right.mono_left (hcell_sub g1)
      | some g2 => exact hcell_disj (fun h => hne' (by rw [h1, h2, h]))
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x ∈ KR
    · rw [← hcell_union, Set.mem_iUnion] at hx
      obtain ⟨g, hg⟩ := hx
      exact ⟨eIdx (some g), by simp [Q, hg]⟩
    · exact ⟨eIdx none, by simp [Q, hx]⟩
  · simp [Q, k0, KR]
  · intro k hk x hx
    have hne : eIdx.symm k ≠ none := fun h => hk (eIdx.symm.injective (by simp [k0, h]))
    obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.mp hne
    have hx' : x ∈ cell g := by simpa [Q, hg] using hx
    have hc : ctr k = center g := by simp [ctr, hg]
    rw [hc]; exact hcell_diam g x hx'
  · intro k hk x hx
    have hne : eIdx.symm k ≠ none := fun h => hk (eIdx.symm.injective (by simp [k0, h]))
    obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.mp hne
    have hx' : x ∈ cell g := by simpa [Q, hg] using hx
    exact hnorm_on_KR x (hcell_sub g hx')

/-- Upper bound on transportCost μ ν for μ + ν = 2 γ: transportCost μ ν ≤ ofReal optConst. -/
theorem transportCost_le_optConst {n : ℕ} (μ ν : Measure (OMA.S_mo_288563.Space n))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hsum : μ + ν = (2 : ℝ≥0∞) • stdGaussian (OMA.S_mo_288563.Space n)) :
    OMA.S_mo_288563.transportCost μ ν ≤ ENNReal.ofReal optConst := by
  let γ := stdGaussian (OMA.S_mo_288563.Space n)
  have hopt_nn : 0 ≤ optConst :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _
  have hnorm2_int : Integrable (fun x : OMA.S_mo_288563.Space n => ‖x‖ ^ 2) γ :=
    integrable_norm_sq_stdGaussian n
  let KR : ℝ → Set (OMA.S_mo_288563.Space n) := fun R => {x | ∀ i : Fin (n + 1), x i ∈ Set.Ico (-R) R}
  have hKR_meas : ∀ R : ℝ, MeasurableSet (KR R) := fun R => by
    have heq : KR R = ⋂ i : Fin (n + 1), (fun x : OMA.S_mo_288563.Space n => x i) ⁻¹' Set.Ico (-R) R := by
      ext x; simp [KR]
    rw [heq]
    exact MeasurableSet.iInter fun i =>
      (continuous_apply i |>.comp (EuclideanSpace.equiv (Fin (n + 1)) ℝ).continuous).measurable
        measurableSet_Ico
  have htail_lim : Tendsto (fun R : ℝ =>
      ∫ x in (KR R)ᶜ, (‖x‖ ^ 2 + (n + 1 : ℕ) * R ^ 2) ∂γ) atTop (𝓝 0) :=
    tendsto_gaussian_cube_tail n
  -- Show transportCost μ ν ≤ ofReal (optConst + ε) for every ε > 0
  suffices hε_all : ∀ ε : ℝ, 0 < ε →
      OMA.S_mo_288563.transportCost μ ν ≤ ENNReal.ofReal (optConst + ε) by
    have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (optConst + 1 / ((k : ℝ) + 1)))
        atTop (𝓝 (ENNReal.ofReal optConst)) := by
      have harg : Tendsto (fun k : ℕ => optConst + 1 / ((k : ℝ) + 1)) atTop (𝓝 (optConst + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [add_zero] at harg
      exact (ENNReal.continuous_ofReal.tendsto optConst).comp harg
    exact ge_of_tendsto hlim (Eventually.of_forall fun k =>
      hε_all (1 / ((k : ℝ) + 1)) (by positivity))
  intro ε hε
  let η : ℝ := min 1 (ε / (4 * (optConst + 2)))
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  have hη_le : η * (optConst + 1) ≤ ε / 4 := by
    have h1 : η ≤ ε / (4 * (optConst + 2)) := min_le_right _ _
    have h2 : η * (optConst + 1) ≤ (ε / (4 * (optConst + 2))) * (optConst + 2) :=
      mul_le_mul h1 (by linarith) (by linarith) (by positivity)
    have h3 : (ε / (4 * (optConst + 2))) * (optConst + 2) = ε / 4 := by
      have hne : optConst + 2 ≠ 0 := by linarith
      field_simp [hne]
    linarith
  obtain ⟨R1, hR1⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 64) (by linarith)
  let R : ℝ := max 1 R1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htail_small : ∫ x in (KR R)ᶜ, (‖x‖ ^ 2 + (n + 1 : ℕ) * R ^ 2) ∂γ < ε / 64 := by
    have h := hR1 R (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg (hKR_meas R).compl fun _ _ => by positivity)] at h
    exact h
  have hd_ev := tendsto_opt_perturbed.eventually (Metric.ball_mem_nhds optConst (show 0 < min 1 (ε / 8) by positivity))
  obtain ⟨δ0, hδ0, hδ0_prop⟩ := Metric.mem_nhdsWithin_iff.mp hd_ev
  let d : ℝ := min (δ0 / 2) (Real.sqrt (ε / (16 * (1 + 1 / η))))
  have hd_pos : 0 < d := lt_min (by linarith) (Real.sqrt_pos.mpr (by positivity))
  have hd_opt : ∫ t in Set.Ioo (0 : ℝ) 1, (PhiInv ((1 + t) / 2) - PhiInv (t / 2) + 2 * d) ^ 2 ≤
      optConst + min 1 (ε / 8) := by
    have hmem : d ∈ Metric.ball (0 : ℝ) δ0 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd_pos]
      linarith [min_le_left (δ0 / 2) (Real.sqrt (ε / (16 * (1 + 1 / η))))]
    have hb : (∫ t in Set.Ioo (0 : ℝ) 1, (PhiInv ((1 + t) / 2) - PhiInv (t / 2) + 2 * d) ^ 2) ∈
        Metric.ball optConst (min 1 (ε / 8)) := hδ0_prop ⟨hmem, hd_pos⟩
    rw [Metric.mem_ball, Real.dist_eq] at hb
    linarith [(abs_lt.mp hb).2]
  have hd_quad : (1 + 1 / η) * (4 * d ^ 2) ≤ ε / 4 := by
    have hd_sq : d ^ 2 ≤ ε / (16 * (1 + 1 / η)) := by
      have hle : d ≤ Real.sqrt (ε / (16 * (1 + 1 / η))) := min_le_right _ _
      calc d ^ 2 ≤ Real.sqrt (ε / (16 * (1 + 1 / η))) ^ 2 := pow_le_pow_left₀ hd_pos.le hle 2
        _ = ε / (16 * (1 + 1 / η)) := Real.sq_sqrt (by positivity)
    have hpos : 0 < 1 + 1 / η := by positivity
    calc (1 + 1 / η) * (4 * d ^ 2)
        ≤ (1 + 1 / η) * (4 * (ε / (16 * (1 + 1 / η)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_sq (by norm_num)) hpos.le
      _ = ε / 4 := by field_simp [hpos.ne']; ring
  obtain ⟨m, hm, k0, Q, ctr, hQm, hQd, hQu, hQ0, hdiam, hnorm_Q⟩ :=
    exists_grid_partition n hR_pos hd_pos
  -- Discrete cost matrix c(k1, k2) = dist(ctr k1, ctr k2)² on interior cells, 0 on tail cell k0
  let c : Fin m → Fin m → ℝ := fun k1 k2 =>
    if k1 ≠ k0 ∧ k2 ≠ k0 then dist (ctr k1) (ctr k2) ^ 2 else 0
  have hc_nn : ∀ k1 k2, 0 ≤ c k1 k2 := fun k1 k2 => by
    unfold c; split_ifs; exact sq_nonneg _; exact le_rfl
  let p : Fin m → ℝ := fun k => (μ (Q k)).toReal
  let q : Fin m → ℝ := fun k => (ν (Q k)).toReal
  have hp0 : ∀ k, 0 ≤ p k := fun _ => ENNReal.toReal_nonneg
  have hq0 : ∀ k, 0 ≤ q k := fun _ => ENNReal.toReal_nonneg
  have hQu' : (⋃ k ∈ (Finset.univ : Finset (Fin m)), Q k) = Set.univ := by simpa using hQu
  have hp1 : ∑ k : Fin m, p k = 1 := by
    unfold p
    rw [← ENNReal.toReal_sum fun k _ => measure_ne_top μ (Q k),
      ← measure_biUnion_finset (fun k1 _ k2 _ hne => hQd hne) (fun k _ => hQm k), hQu',
      measure_univ, ENNReal.toReal_one]
  have hq1 : ∑ k : Fin m, q k = 1 := by
    unfold q
    rw [← ENNReal.toReal_sum fun k _ => measure_ne_top ν (Q k),
      ← measure_biUnion_finset (fun k1 _ k2 _ hne => hQd hne) (fun k _ => hQm k), hQu',
      measure_univ, ENNReal.toReal_one]
  let εLP : ℝ := ε / (8 * (1 + η))
  have hεLP : 0 < εLP := by positivity
  obtain ⟨πd, u, v, hπ0, hπp, hπq, huv_c, hdual⟩ :=
    finite_transport_duality p q c hp0 hq0 hp1 hq1 hεLP
  have huv_dist : ∀ k1 k2, ∀ x ∈ Q k1, ∀ y ∈ Q k2, u k1 + v k2 ≤ (dist x y + 2 * d) ^ 2 := by
    intro k1 k2 x hx y hy
    refine le_trans (huv_c k1 k2) ?_
    unfold c
    split_ifs with hk
    · have htri : dist (ctr k1) (ctr k2) ≤ dist x y + 2 * d := by
        have h1' : dist (ctr k1) x ≤ d := by rw [dist_comm]; exact hdiam k1 hk.1 x hx
        have h2' : dist y (ctr k2) ≤ d := hdiam k2 hk.2 y hy
        calc dist (ctr k1) (ctr k2)
            ≤ dist (ctr k1) x + dist x (ctr k2) := dist_triangle _ _ _
          _ ≤ dist (ctr k1) x + (dist x y + dist y (ctr k2)) :=
              add_le_add le_rfl (dist_triangle _ _ _)
          _ ≤ d + (dist x y + d) := by linarith
          _ = dist x y + 2 * d := by ring
      exact pow_le_pow_left₀ dist_nonneg htri 2
    · exact sq_nonneg _
  have hdual_bound := dual_sum_le_quantile_integral hm hsum Q hQm hQd hQu hd_pos.le u v huv_dist
  have hdisc_le : ∑ k1 : Fin m, ∑ k2 : Fin m, πd k1 k2 * c k1 k2 ≤
      optConst + min 1 (ε / 8) + εLP := by linarith only [hdual, hdual_bound, hd_opt]
  obtain ⟨π, hπ_fst, hπ_snd, hπ_lint⟩ := lift_discrete_coupling Q hQm hQd hQu πd hπ0 hπp hπq
  refine le_trans (csInf_le ⟨0, fun _ _ => bot_le⟩ ⟨π, hπ_fst, hπ_snd, rfl⟩) ?_
  have hcell_bound : ∀ k1 k2 : Fin m,
      ∫⁻ z, edist z.1 z.2 ^ 2 ∂((μ.restrict (Q k1)).prod (ν.restrict (Q k2))) ≤
        if k1 ≠ k0 ∧ k2 ≠ k0 then
          ENNReal.ofReal ((1 + η) * c k1 k2 + (1 + 1 / η) * (4 * d ^ 2)) * (μ (Q k1) * ν (Q k2))
        else
          ∫⁻ z, (ENNReal.ofReal (2 * ‖z.1‖ ^ 2) + ENNReal.ofReal (2 * ‖z.2‖ ^ 2))
            ∂((μ.restrict (Q k1)).prod (ν.restrict (Q k2))) := by
    intro k1 k2
    split_ifs with hk
    · have hconst_meas : ((μ.restrict (Q k1)).prod (ν.restrict (Q k2))) Set.univ = μ (Q k1) * ν (Q k2) := by
        rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
      calc ∫⁻ z, edist z.1 z.2 ^ 2 ∂((μ.restrict (Q k1)).prod (ν.restrict (Q k2)))
          ≤ ∫⁻ _z, ENNReal.ofReal ((1 + η) * c k1 k2 + (1 + 1 / η) * (4 * d ^ 2))
              ∂((μ.restrict (Q k1)).prod (ν.restrict (Q k2))) := by
            refine lintegral_mono_ae ?_
            have hae1 : ∀ᵐ x ∂(μ.restrict (Q k1)), x ∈ Q k1 := ae_restrict_mem (hQm k1)
            have hae2 : ∀ᵐ y ∂(ν.restrict (Q k2)), y ∈ Q k2 := ae_restrict_mem (hQm k2)
            have hmeas_prod : MeasurableSet
                {z : OMA.S_mo_288563.Space n × OMA.S_mo_288563.Space n | z.1 ∈ Q k1 ∧ z.2 ∈ Q k2} :=
              (hQm k1).prod (hQm k2)
            have hae : ∀ᵐ z ∂((μ.restrict (Q k1)).prod (ν.restrict (Q k2))), z.1 ∈ Q k1 ∧ z.2 ∈ Q k2 := by
              rw [Measure.ae_prod_iff_ae_ae hmeas_prod]
              filter_upwards [hae1] with x hx
              filter_upwards [hae2] with y hy
              exact ⟨hx, hy⟩
            filter_upwards [hae] with z ⟨hx, hy⟩
            rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
            apply ENNReal.ofReal_le_ofReal
            have hc_eq : c k1 k2 = dist (ctr k1) (ctr k2) ^ 2 := by simp [c, hk]
            have htri : dist z.1 z.2 ≤ dist (ctr k1) (ctr k2) + 2 * d := by
              have h1' := hdiam k1 hk.1 z.1 hx
              have h2' : dist (ctr k2) z.2 ≤ d := by rw [dist_comm]; exact hdiam k2 hk.2 z.2 hy
              calc dist z.1 z.2 ≤ dist z.1 (ctr k1) + dist (ctr k1) z.2 := dist_triangle _ _ _
                _ ≤ dist z.1 (ctr k1) + (dist (ctr k1) (ctr k2) + dist (ctr k2) z.2) :=
                    add_le_add le_rfl (dist_triangle _ _ _)
                _ ≤ d + (dist (ctr k1) (ctr k2) + d) := by linarith
                _ = dist (ctr k1) (ctr k2) + 2 * d := by ring
            have hcs : (dist (ctr k1) (ctr k2) + 2 * d) ^ 2 ≤
                (1 + η) * dist (ctr k1) (ctr k2) ^ 2 + (1 + 1 / η) * (4 * d ^ 2) := by
              have hsq : 0 ≤ (Real.sqrt η * dist (ctr k1) (ctr k2) - (2 * d) / Real.sqrt η) ^ 2 :=
                sq_nonneg _
              have hne : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη_pos).ne'
              have hmul : (Real.sqrt η * dist (ctr k1) (ctr k2)) * ((2 * d) / Real.sqrt η) =
                  2 * d * dist (ctr k1) (ctr k2) := by field_simp [hne]
              have hsq1 : (Real.sqrt η * dist (ctr k1) (ctr k2)) ^ 2 =
                  η * dist (ctr k1) (ctr k2) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt hη_pos.le]
              have hsq2 : ((2 * d) / Real.sqrt η) ^ 2 = (1 / η) * (4 * d ^ 2) := by
                rw [div_pow, Real.sq_sqrt hη_pos.le]; ring
              nlinarith
            rw [hc_eq]
            exact le_trans (pow_le_pow_left₀ dist_nonneg htri 2) hcs
        _ = ENNReal.ofReal ((1 + η) * c k1 k2 + (1 + 1 / η) * (4 * d ^ 2)) * (μ (Q k1) * ν (Q k2)) := by
            rw [lintegral_const, hconst_meas]
    · refine lintegral_mono fun z => ?_
      rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [dist_eq_norm]
      have htri : ‖z.1 - z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := norm_sub_le z.1 z.2
      have hsq : (‖z.1‖ + ‖z.2‖) ^ 2 ≤ 2 * ‖z.1‖ ^ 2 + 2 * ‖z.2‖ ^ 2 := by
        nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖)]
      exact le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) hsq
  have hed2_meas : Measurable (fun z : OMA.S_mo_288563.Space n × OMA.S_mo_288563.Space n => edist z.1 z.2 ^ 2) :=
    (measurable_edist.comp (measurable_fst.prodMk measurable_snd)).pow_const 2
  rw [hπ_lint _ hed2_meas]
  let w : Fin m → Fin m → ℝ≥0∞ := fun k1 k2 => ENNReal.ofReal (πd k1 k2 / (p k1 * q k2))
  have hpi_zero_of_p : ∀ i j, p i = 0 → πd i j = 0 := fun i j hi => by
    have hle : πd i j ≤ ∑ k, πd i k := Finset.single_le_sum (fun k _ => hπ0 i k) (Finset.mem_univ j)
    linarith [hπ0 i j, hπp i]
  have hpi_zero_of_q : ∀ i j, q j = 0 → πd i j = 0 := fun i j hj => by
    have hle : πd i j ≤ ∑ k, πd k j := Finset.single_le_sum (fun k _ => hπ0 k j) (Finset.mem_univ i)
    linarith [hπ0 i j, hπq j]
  have hw_mul : ∀ k1 k2, w k1 k2 * (μ (Q k1) * ν (Q k2)) = ENNReal.ofReal (πd k1 k2) := by
    intro k1 k2
    by_cases hp : p k1 = 0
    · have hμ0 : μ (Q k1) = 0 := (ENNReal.toReal_eq_zero_iff (μ (Q k1))).mp hp |>.resolve_right (measure_ne_top _ _)
      rw [hμ0, zero_mul, mul_zero, hpi_zero_of_p k1 k2 hp, ENNReal.ofReal_zero]
    · by_cases hq : q k2 = 0
      · have hν0 : ν (Q k2) = 0 := (ENNReal.toReal_eq_zero_iff (ν (Q k2))).mp hq |>.resolve_right (measure_ne_top _ _)
        rw [hν0, mul_zero, mul_zero, hpi_zero_of_q k1 k2 hq, ENNReal.ofReal_zero]
      · have hp_pos : 0 < p k1 := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
        have hq_pos : 0 < q k2 := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq)
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Q k1)),
          ← ENNReal.ofReal_toReal (measure_ne_top ν (Q k2))]
        change ENNReal.ofReal (πd k1 k2 / (p k1 * q k2)) *
            (ENNReal.ofReal (p k1) * ENNReal.ofReal (q k2)) = ENNReal.ofReal (πd k1 k2)
        rw [← ENNReal.ofReal_mul hp_pos.le,
          ← ENNReal.ofReal_mul (div_nonneg (hπ0 k1 k2) (mul_nonneg hp_pos.le hq_pos.le)),
          div_mul_cancel₀ _ (mul_pos hp_pos hq_pos).ne']
  have hterm_le : ∀ k1 k2 : Fin m,
      w k1 k2 * ∫⁻ z, edist z.1 z.2 ^ 2 ∂((μ.restrict (Q k1)).prod (ν.restrict (Q k2))) ≤
        ENNReal.ofReal (πd k1 k2 * ((1 + η) * c k1 k2 + (1 + 1 / η) * (4 * d ^ 2))) +
        (if k1 = k0 ∨ k2 = k0 then
          w k1 k2 * ∫⁻ z, (ENNReal.ofReal (2 * ‖z.1‖ ^ 2) + ENNReal.ofReal (2 * ‖z.2‖ ^ 2))
            ∂((μ.restrict (Q k1)).prod (ν.restrict (Q k2)))
        else 0) := by
    intro k1 k2
    have hb := hcell_bound k1 k2
    by_cases hk : k1 ≠ k0 ∧ k2 ≠ k0
    · rw [if_pos hk] at hb
      have hnot : ¬ (k1 = k0 ∨ k2 = k0) := fun h => h.elim hk.1 hk.2
      rw [if_neg hnot, add_zero]
      calc w k1 k2 * ∫⁻ z, edist z.1 z.2 ^ 2 ∂((μ.restrict (Q k1)).prod (ν.restrict (Q k2)))
          ≤ w k1 k2 * (ENNReal.ofReal ((1 + η) * c k1 k2 + (1 + 1 / η) * (4 * d ^ 2)) *
              (μ (Q k1) * ν (Q k2))) := mul_le_mul' le_rfl hb
        _ = ENNReal.ofReal ((1 + η) * c k1 k2 + (1 + 1 / η) * (4 * d ^ 2)) *
              (w k1 k2 * (μ (Q k1) * ν (Q k2))) := by ring
        _ = ENNReal.ofReal ((1 + η) * c k1 k2 + (1 + 1 / η) * (4 * d ^ 2)) * ENNReal.ofReal (πd k1 k2) := by
            rw [hw_mul]
        _ = ENNReal.ofReal (πd k1 k2 * ((1 + η) * c k1 k2 + (1 + 1 / η) * (4 * d ^ 2))) := by
            rw [← ENNReal.ofReal_mul (add_nonneg (mul_nonneg (by linarith) (hc_nn k1 k2)) (by positivity)),
              mul_comm]
    · rw [if_neg hk] at hb
      have hor : k1 = k0 ∨ k2 = k0 := by
        by_cases h1 : k1 = k0
        · exact Or.inl h1
        · exact Or.inr (by_contra fun h2 => hk ⟨h1, h2⟩)
      rw [if_pos hor]
      exact le_trans (mul_le_mul' le_rfl hb) le_add_self
  have hsum_le :
      ∑ k1 : Fin m, ∑ k2 : Fin m,
        w k1 k2 * ∫⁻ z, edist z.1 z.2 ^ 2 ∂((μ.restrict (Q k1)).prod (ν.restrict (Q k2))) ≤
      (∑ k1 : Fin m, ∑ k2 : Fin m,
        ENNReal.ofReal (πd k1 k2 * ((1 + η) * c k1 k2 + (1 + 1 / η) * (4 * d ^ 2)))) +
      ∑ k1 : Fin m, ∑ k2 : Fin m,
        if k1 = k0 ∨ k2 = k0 then
          w k1 k2 * ∫⁻ z, (ENNReal.ofReal (2 * ‖z.1‖ ^ 2) + ENNReal.ofReal (2 * ‖z.2‖ ^ 2))
            ∂((μ.restrict (Q k1)).prod (ν.restrict (Q k2)))
        else 0 := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => hterm_le k1 k2
  have hpart1 :
      (∑ k1 : Fin m, ∑ k2 : Fin m,
        ENNReal.ofReal (πd k1 k2 * ((1 + η) * c k1 k2 + (1 + 1 / η) * (4 * d ^ 2)))) ≤
      ENNReal.ofReal (optConst + 7 * ε / 8) := by
    have hnn : ∀ k1 k2, 0 ≤ πd k1 k2 * ((1 + η) * c k1 k2 + (1 + 1 / η) * (4 * d ^ 2)) :=
      fun k1 k2 => mul_nonneg (hπ0 k1 k2)
        (add_nonneg (mul_nonneg (by linarith) (hc_nn k1 k2)) (by positivity))
    simp_rw [← ENNReal.ofReal_sum_of_nonneg fun k2 _ => hnn _ k2]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k1 _ => Finset.sum_nonneg fun k2 _ => hnn k1 k2]
    apply ENNReal.ofReal_le_ofReal
    have hrew : (∑ k1 : Fin m, ∑ k2 : Fin m,
        πd k1 k2 * ((1 + η) * c k1 k2 + (1 + 1 / η) * (4 * d ^ 2))) =
        (1 + η) * (∑ k1, ∑ k2, πd k1 k2 * c k1 k2) + (1 + 1 / η) * (4 * d ^ 2) := by
      have htot : ∑ k1 : Fin m, ∑ k2 : Fin m, πd k1 k2 = 1 := by simp_rw [hπp]; exact hp1
      have h1 : ∀ k1 k2, πd k1 k2 * ((1 + η) * c k1 k2 + (1 + 1 / η) * (4 * d ^ 2)) =
          (1 + η) * (πd k1 k2 * c k1 k2) + πd k1 k2 * ((1 + 1 / η) * (4 * d ^ 2)) := fun _ _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, htot, one_mul]
    rw [hrew]
    have h1 : (1 + η) * (∑ k1, ∑ k2, πd k1 k2 * c k1 k2) ≤
        (1 + η) * (optConst + min 1 (ε / 8) + εLP) :=
      mul_le_mul_of_nonneg_left hdisc_le (by linarith)
    have hη_le1 : η ≤ 1 := min_le_left _ _
    have hεLP_le : (1 + η) * εLP = ε / 8 := by unfold εLP; field_simp [(show 1 + η ≠ 0 by linarith)]
    have hmin_le : (1 + η) * min 1 (ε / 8) ≤ ε / 4 := by
      calc (1 + η) * min 1 (ε / 8) ≤ 2 * (ε / 8) :=
            mul_le_mul (by linarith) (min_le_right _ _) (by positivity) (by norm_num)
        _ = ε / 4 := by ring
    have hη_opt : η * optConst ≤ ε / 4 := by
      calc η * optConst ≤ η * (optConst + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη_pos.le
        _ ≤ ε / 4 := hη_le
    have hexp : (1 + η) * (optConst + min 1 (ε / 8) + εLP) =
        optConst + η * optConst + (1 + η) * min 1 (ε / 8) + (1 + η) * εLP := by ring
    linarith only [h1, hexp, hη_opt, hmin_le, hεLP_le, hd_quad]
  have hpart2 :
      (∑ k1 : Fin m, ∑ k2 : Fin m,
        if k1 = k0 ∨ k2 = k0 then
          w k1 k2 * ∫⁻ z, (ENNReal.ofReal (2 * ‖z.1‖ ^ 2) + ENNReal.ofReal (2 * ‖z.2‖ ^ 2))
            ∂((μ.restrict (Q k1)).prod (ν.restrict (Q k2)))
        else 0) ≤ ENNReal.ofReal (ε / 8) := by
    have hsum_wν : ∀ k1, ∑ k2 : Fin m, w k1 k2 * ν (Q k2) ≤ 1 := by
      intro k1
      by_cases hp : p k1 = 0
      · have h0 : ∀ k2, w k1 k2 * ν (Q k2) = 0 := fun k2 => by
          unfold w; rw [hpi_zero_of_p k1 k2 hp, zero_div, ENNReal.ofReal_zero, zero_mul]
        rw [Finset.sum_eq_zero fun k2 _ => h0 k2]; exact bot_le
      · have hp_pos : 0 < p k1 := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
        have hterm : ∀ k2, w k1 k2 * ν (Q k2) = ENNReal.ofReal (πd k1 k2 / p k1) := by
          intro k2
          by_cases hq : q k2 = 0
          · have hν0 : ν (Q k2) = 0 := (ENNReal.toReal_eq_zero_iff (ν (Q k2))).mp hq |>.resolve_right (measure_ne_top _ _)
            rw [hν0, mul_zero, hpi_zero_of_q k1 k2 hq, zero_div, ENNReal.ofReal_zero]
          · have hq_pos : 0 < q k2 := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq)
            rw [← ENNReal.ofReal_toReal (measure_ne_top ν (Q k2))]
            change ENNReal.ofReal (πd k1 k2 / (p k1 * q k2)) * ENNReal.ofReal (q k2) =
              ENNReal.ofReal (πd k1 k2 / p k1)
            rw [← ENNReal.ofReal_mul (div_nonneg (hπ0 k1 k2) (mul_nonneg hp_pos.le hq_pos.le))]
            congr 1; field_simp [hp_pos.ne', hq_pos.ne']
        simp_rw [hterm]
        rw [← ENNReal.ofReal_sum_of_nonneg fun k2 _ => div_nonneg (hπ0 k1 k2) hp_pos.le,
          ← Finset.sum_div, hπp k1, div_self hp_pos.ne', ENNReal.ofReal_one]
    have hsum_wμ : ∀ k2, ∑ k1 : Fin m, w k1 k2 * μ (Q k1) ≤ 1 := by
      intro k2
      by_cases hq : q k2 = 0
      · have h0 : ∀ k1, w k1 k2 * μ (Q k1) = 0 := fun k1 => by
          unfold w; rw [hpi_zero_of_q k1 k2 hq, zero_div, ENNReal.ofReal_zero, zero_mul]
        rw [Finset.sum_eq_zero fun k1 _ => h0 k1]; exact bot_le
      · have hq_pos : 0 < q k2 := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq)
        have hterm : ∀ k1, w k1 k2 * μ (Q k1) = ENNReal.ofReal (πd k1 k2 / q k2) := by
          intro k1
          by_cases hp : p k1 = 0
          · have hμ0 : μ (Q k1) = 0 := (ENNReal.toReal_eq_zero_iff (μ (Q k1))).mp hp |>.resolve_right (measure_ne_top _ _)
            rw [hμ0, mul_zero, hpi_zero_of_p k1 k2 hp, zero_div, ENNReal.ofReal_zero]
          · have hp_pos : 0 < p k1 := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Q k1))]
            change ENNReal.ofReal (πd k1 k2 / (p k1 * q k2)) * ENNReal.ofReal (p k1) =
              ENNReal.ofReal (πd k1 k2 / q k2)
            rw [← ENNReal.ofReal_mul (div_nonneg (hπ0 k1 k2) (mul_nonneg hp_pos.le hq_pos.le))]
            congr 1; field_simp [hp_pos.ne', hq_pos.ne']
        simp_rw [hterm]
        rw [← ENNReal.ofReal_sum_of_nonneg fun k1 _ => div_nonneg (hπ0 k1 k2) hq_pos.le,
          ← Finset.sum_div, hπq k2, div_self hq_pos.ne', ENNReal.ofReal_one]
    have htb := discrete_tail_bound hsum Q hQm k0 hR_pos hnorm_Q hnorm2_int w hsum_wν hsum_wμ
    rw [hQ0] at htb
    exact le_trans htb (ENNReal.ofReal_le_ofReal (by linarith only [htail_small]))
  calc ∑ k1 : Fin m, ∑ k2 : Fin m,
        w k1 k2 * ∫⁻ z, edist z.1 z.2 ^ 2 ∂((μ.restrict (Q k1)).prod (ν.restrict (Q k2)))
      ≤ ENNReal.ofReal (optConst + 7 * ε / 8) + ENNReal.ofReal (ε / 8) :=
        le_trans hsum_le (add_le_add hpart1 hpart2)
    _ = ENNReal.ofReal (optConst + ε) := by
        rw [← ENNReal.ofReal_add (by linarith only [hopt_nn, hε]) (by linarith only [hε])]
        congr 1; ring

/-! ### Section 5: Half-space lower bound via truncated 1D dual potentials and main theorem -/

lemma stdGaussian_map_coord0 (n : ℕ) :
    (stdGaussian (OMA.S_mo_288563.Space n)).map (fun x => x 0) = gaussianReal 0 1 := by
  have hmeas_toLp : Measurable (WithLp.toLp 2 : PiSpace n → OMA.S_mo_288563.Space n) :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.measurable
  have hmeas0 : Measurable (fun x : OMA.S_mo_288563.Space n => x 0) :=
    (continuous_apply (0 : Fin (n + 1)) |>.comp (EuclideanSpace.equiv (Fin (n + 1)) ℝ).continuous).measurable
  have hrew : stdGaussian (OMA.S_mo_288563.Space n) = (γPi n).map (WithLp.toLp 2) :=
    ProbabilityTheory.map_pi_eq_stdGaussian.symm
  rw [hrew, Measure.map_map hmeas0 hmeas_toLp]
  have hcomp : ((fun x : OMA.S_mo_288563.Space n => x 0) ∘ WithLp.toLp 2) = Function.eval 0 := rfl
  rw [hcomp]
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin (n + 1) => gaussianReal 0 1) 0).map_eq

lemma stdGaussian_halfSpace_measure (n : ℕ) :
    stdGaussian (OMA.S_mo_288563.Space n) (OMA.S_mo_288563.halfSpace n) = 1 / 2 ∧
    stdGaussian (OMA.S_mo_288563.Space n) (OMA.S_mo_288563.halfSpace n)ᶜ = 1 / 2 := by
  have hmeas0 : Measurable (fun x : OMA.S_mo_288563.Space n => x 0) :=
    (continuous_apply (0 : Fin (n + 1)) |>.comp (EuclideanSpace.equiv (Fin (n + 1)) ℝ).continuous).measurable
  have hH_eq : OMA.S_mo_288563.halfSpace n = (fun x : OMA.S_mo_288563.Space n => x 0) ⁻¹' Set.Iic 0 := rfl
  have hH_meas : MeasurableSet (OMA.S_mo_288563.halfSpace n) := hmeas0 measurableSet_Iic
  have hH : stdGaussian (OMA.S_mo_288563.Space n) (OMA.S_mo_288563.halfSpace n) = 1 / 2 := by
    rw [hH_eq, ← Measure.map_apply hmeas0 measurableSet_Iic, stdGaussian_map_coord0 n]
    have hto := gaussianReal_Iic_eq_Phi 0
    rw [Phi_zero] at hto
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), hto,
      ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hHc : stdGaussian (OMA.S_mo_288563.Space n) (OMA.S_mo_288563.halfSpace n)ᶜ = 1 / 2 := by
    rw [measure_compl hH_meas (measure_ne_top _ _), measure_univ, hH]
    exact ENNReal.sub_eq_of_eq_add (by norm_num) (by rw [ENNReal.add_halves])
  exact ⟨hH, hHc⟩

/-- Truncated bounded continuous 1D dual potentials on (-∞, 0] × [0, ∞) parameterized by δ ∈ (0, 1/4) and η > 0. -/
lemma halfSpace_potentials_delta {δ η : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (hη : 0 < η) :
    ∃ (φ ψ : ℝ → ℝ) (M : ℝ),
      Continuous φ ∧ Continuous ψ ∧
      (∀ x, |φ x| ≤ M) ∧ (∀ y, |ψ y| ≤ M) ∧
      (∀ x ≤ 0, ∀ y ≥ 0,
        φ x + ψ y ≤ (1 + η) * (x - y) ^ 2 +
          (1 + 1 / η) * (PhiInv (1 / 2 + δ / 2) - PhiInv (1 / 2 - δ / 2)) ^ 2) ∧
      ∫ t in Set.Ioo δ (1 - δ), (PhiInv ((1 + t) / 2) - PhiInv (t / 2)) ^ 2 ≤
        (∫ x in Set.Iic (0 : ℝ), 2 * φ x ∂(gaussianReal 0 1)) +
        (∫ y in Set.Ioi (0 : ℝ), 2 * ψ y ∂(gaussianReal 0 1)) := by
  let a : ℝ := PhiInv (δ / 2)
  let b : ℝ := PhiInv (1 / 2 - δ / 2)
  let a' : ℝ := PhiInv (1 / 2 + δ / 2)
  let b' : ℝ := PhiInv (1 - δ / 2)
  have ha_lt_b : a < b := strictMonoOn_PhiInv ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hb_lt_0 : b < 0 := by
    rw [← PhiInv_half]
    exact strictMonoOn_PhiInv ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ (by linarith)
  have h0_lt_a' : 0 < a' := by
    rw [← PhiInv_half]
    exact strictMonoOn_PhiInv ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have ha'_lt_b' : a' < b' := strictMonoOn_PhiInv ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  let halfMap : ℝ → ℝ := fun x => PhiInv (Phi x + 1 / 2)
  let halfMapInv : ℝ → ℝ := fun y => PhiInv (Phi y - 1 / 2)
  have hPhi_neg_range : ∀ x < 0, Phi x + 1 / 2 ∈ Set.Ioo (0 : ℝ) 1 := fun x hx => by
    have h1 := Phi_pos x
    have h2 : Phi x < 1 / 2 := by rw [← Phi_zero]; exact strictMono_Phi hx
    exact ⟨by linarith, by linarith⟩
  have hPhi_pos_range : ∀ y > 0, Phi y - 1 / 2 ∈ Set.Ioo (0 : ℝ) 1 := fun y hy => by
    have h1 : 1 / 2 < Phi y := by rw [← Phi_zero]; exact strictMono_Phi hy
    have h2 := Phi_lt_one y
    exact ⟨by linarith, by linarith⟩
  have hhalfMap_pos : ∀ x < 0, 0 < halfMap x := fun x hx => by
    rw [← PhiInv_half]
    exact strictMonoOn_PhiInv ⟨by norm_num, by norm_num⟩ (hPhi_neg_range x hx) (by linarith [Phi_pos x])
  have hhalfMapInv_neg : ∀ y > 0, halfMapInv y < 0 := fun y hy => by
    rw [← PhiInv_half]
    exact strictMonoOn_PhiInv (hPhi_pos_range y hy) ⟨by norm_num, by norm_num⟩ (by linarith [Phi_lt_one y])
  have hinv_left : ∀ x < 0, halfMapInv (halfMap x) = x := fun x hx => by
    unfold halfMapInv halfMap
    rw [Phi_PhiInv (hPhi_neg_range x hx), add_sub_cancel_right, PhiInv_Phi]
  have hinv_right : ∀ y > 0, halfMap (halfMapInv y) = y := fun y hy => by
    unfold halfMap halfMapInv
    rw [Phi_PhiInv (hPhi_pos_range y hy), sub_add_cancel, PhiInv_Phi]
  have hhalfMap_a : halfMap a = a' := by
    unfold halfMap a a'
    rw [Phi_PhiInv ⟨by linarith, by linarith⟩]; congr 1; ring
  have hhalfMap_b : halfMap b = b' := by
    unfold halfMap b b'
    rw [Phi_PhiInv ⟨by linarith, by linarith⟩]; congr 1; ring
  have hhalfMap_deriv : ∀ x < 0, HasDerivAt halfMap ((phi (halfMap x))⁻¹ * phi x) x := fun x hx =>
    (hasDerivAt_PhiInv (hPhi_neg_range x hx)).comp x ((hasDerivAt_Phi x).add_const (1 / 2))
  have hhalfMap_cont : ContinuousOn halfMap (Set.Iio 0) :=
    continuousOn_PhiInv.comp (continuous_Phi.add continuous_const).continuousOn hPhi_neg_range
  have hhalfMapInv_cont : ContinuousOn halfMapInv (Set.Ioi 0) :=
    continuousOn_PhiInv.comp (continuous_Phi.sub continuous_const).continuousOn hPhi_pos_range
  have hhalfMapInv_mono : StrictMonoOn halfMapInv (Set.Ioi 0) := fun y1 hy1 y2 hy2 hlt =>
    strictMonoOn_PhiInv (hPhi_pos_range y1 hy1) (hPhi_pos_range y2 hy2) (by linarith [strictMono_Phi hlt])
  let φ0 : ℝ → ℝ := fun x => ∫ s in x..b, 2 * (halfMap s - s)
  let ψ0 : ℝ → ℝ := fun y => (b - b') ^ 2 - ∫ s in y..b', 2 * (s - halfMapInv s)
  have hφ0_deriv : ∀ x < 0, HasDerivAt φ0 (-(2 * (halfMap x - x))) x := by
    intro x hx
    have hcont : ContinuousOn (fun s => 2 * (halfMap s - s)) (Set.Iio 0) :=
      continuousOn_const.mul (hhalfMap_cont.sub continuousOn_id)
    have hsub : Set.uIcc x b ⊆ Set.Iio 0 := by
      intro s hs
      rw [Set.mem_Iio]
      rcases Set.mem_uIcc.mp hs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
    have hint : IntervalIntegrable (fun s => 2 * (halfMap s - s)) volume x b :=
      (hcont.mono hsub).intervalIntegrable
    have hca : ContinuousAt (fun s => 2 * (halfMap s - s)) x :=
      hcont.continuousAt (isOpen_Iio.mem_nhds hx)
    exact intervalIntegral.integral_hasDerivAt_left hint
      (hcont.stronglyMeasurableAtFilter isOpen_Iio x hx) hca
  have hψ0_deriv : ∀ y > 0, HasDerivAt ψ0 (2 * (y - halfMapInv y)) y := by
    intro y hy
    have hcont : ContinuousOn (fun s => 2 * (s - halfMapInv s)) (Set.Ioi 0) :=
      continuousOn_const.mul (continuousOn_id.sub hhalfMapInv_cont)
    have hsub : Set.uIcc y b' ⊆ Set.Ioi 0 := by
      intro s hs
      rw [Set.mem_Ioi]
      rcases Set.mem_uIcc.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hint : IntervalIntegrable (fun s => 2 * (s - halfMapInv s)) volume y b' :=
      (hcont.mono hsub).intervalIntegrable
    have hca : ContinuousAt (fun s => 2 * (s - halfMapInv s)) y :=
      hcont.continuousAt (isOpen_Ioi.mem_nhds hy)
    have hd := intervalIntegral.integral_hasDerivAt_left hint
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi y hy) hca
    have hd' := (hasDerivAt_const y ((b - b') ^ 2)).sub hd
    have heq : 0 - -(2 * (y - halfMapInv y)) = 2 * (y - halfMapInv y) := by ring
    rwa [heq] at hd'
  -- Key identity: φ0 x + ψ0 (halfMap x) = (x - halfMap x)² for all x < 0
  have hid : ∀ x < 0, φ0 x + ψ0 (halfMap x) = (x - halfMap x) ^ 2 := by
    let G : ℝ → ℝ := fun x => φ0 x + ψ0 (halfMap x) - (x - halfMap x) ^ 2
    have hGd : ∀ x ∈ Set.Iio (0 : ℝ), HasDerivAt G 0 x := by
      intro x hx
      have h1 := hφ0_deriv x hx
      have h2 := (hψ0_deriv (halfMap x) (hhalfMap_pos x hx)).comp x (hhalfMap_deriv x hx)
      have h3 : HasDerivAt (fun s => (s - halfMap s) ^ 2)
          (2 * (x - halfMap x) ^ (2 - 1) * (1 - (phi (halfMap x))⁻¹ * phi x)) x :=
        ((hasDerivAt_id x).sub (hhalfMap_deriv x hx)).pow 2
      have h4 := (h1.add h2).sub h3
      have hzero : -(2 * (halfMap x - x)) +
          2 * (halfMap x - halfMapInv (halfMap x)) * ((phi (halfMap x))⁻¹ * phi x) -
          2 * (x - halfMap x) ^ (2 - 1) * (1 - (phi (halfMap x))⁻¹ * phi x) = 0 := by
        rw [hinv_left x hx]; simp only [Nat.reduceSub, pow_one]; ring
      rwa [hzero] at h4
    have hmono : MonotoneOn G (Set.Iio 0) :=
      monotoneOn_of_deriv_nonneg (convex_Iio 0)
        (fun x hx => (hGd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hGd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hGd x (interior_subset hx)).deriv])
    have hanti : AntitoneOn G (Set.Iio 0) :=
      antitoneOn_of_deriv_nonpos (convex_Iio 0)
        (fun x hx => (hGd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hGd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hGd x (interior_subset hx)).deriv])
    intro x hx
    have hGx : G x = G b := by
      rcases le_total x b with hle | hge
      · exact le_antisymm (hmono hx hb_lt_0 hle) (hanti hx hb_lt_0 hle)
      · exact le_antisymm (hanti hb_lt_0 hx hge) (hmono hb_lt_0 hx hge)
    have hGb : G b = 0 := by
      unfold G φ0 ψ0
      rw [hhalfMap_b, intervalIntegral.integral_same, intervalIntegral.integral_same]
      ring
    unfold G at hGx
    linarith
  -- Key inequality on [a, b] × [a', b']: φ0 x + ψ0 y ≤ (x - y)²
  have hineq_box : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a' b', φ0 x + ψ0 y ≤ (x - y) ^ 2 := by
    intro x hx y hy
    have hx0 : x < 0 := lt_of_le_of_lt hx.2 hb_lt_0
    let y0 : ℝ := halfMap x
    have hy0_pos : 0 < y0 := hhalfMap_pos x hx0
    let H : ℝ → ℝ := fun s => (x - s) ^ 2 - ψ0 s
    have hHd : ∀ s > 0, HasDerivAt H (2 * (halfMapInv s - x)) s := by
      intro s hs
      have h1 : HasDerivAt (fun u => (x - u) ^ 2) (2 * (x - s) ^ (2 - 1) * (0 - 1)) s :=
        ((hasDerivAt_const s x).sub (hasDerivAt_id s)).pow 2
      have h2 := h1.sub (hψ0_deriv s hs)
      have heq : 2 * (x - s) ^ (2 - 1) * (0 - 1) - 2 * (s - halfMapInv s) = 2 * (halfMapInv s - x) := by
        simp only [Nat.reduceSub, pow_one]; ring
      rwa [heq] at h2
    have hHy0_le : H y0 ≤ H y := by
      rcases le_total y y0 with hle | hge
      · -- H is antitone on [y, y0] ⊆ (0, ∞) since H'(s) ≤ 0
        have hanti : AntitoneOn H (Set.Icc y y0) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc y y0)
          · exact fun s hs => (hHd s (lt_of_lt_of_le (lt_of_lt_of_le h0_lt_a' hy.1) hs.1)).continuousAt.continuousWithinAt
          · exact fun s hs => (hHd s (lt_of_lt_of_le (lt_of_lt_of_le h0_lt_a' hy.1) (interior_subset hs).1)).differentiableAt.differentiableWithinAt
          · intro s hs
            have hs_mem := interior_subset hs
            have hs_pos : 0 < s := lt_of_lt_of_le (lt_of_lt_of_le h0_lt_a' hy.1) hs_mem.1
            rw [(hHd s hs_pos).deriv]
            have hinv_le : halfMapInv s ≤ x := by
              rw [← hinv_left x hx0]
              exact hhalfMapInv_mono.monotoneOn hs_pos hy0_pos hs_mem.2
            linarith
        exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      · -- H is monotone on [y0, y] ⊆ (0, ∞) since H'(s) ≥ 0
        have hmono : MonotoneOn H (Set.Icc y0 y) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc y0 y)
          · exact fun s hs => (hHd s (lt_of_lt_of_le hy0_pos hs.1)).continuousAt.continuousWithinAt
          · exact fun s hs => (hHd s (lt_of_lt_of_le hy0_pos (interior_subset hs).1)).differentiableAt.differentiableWithinAt
          · intro s hs
            have hs_mem := interior_subset hs
            have hs_pos : 0 < s := lt_of_lt_of_le hy0_pos hs_mem.1
            rw [(hHd s hs_pos).deriv]
            have hinv_ge : x ≤ halfMapInv s := by
              rw [← hinv_left x hx0]
              exact hhalfMapInv_mono.monotoneOn hy0_pos hs_pos hs_mem.1
            linarith
        exact hmono ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
    have hHy0_eq : H y0 = φ0 x := by unfold H y0; linarith [hid x hx0]
    unfold H at hHy0_le
    linarith
  -- Clamped continuous bounded potentials φ, ψ on all of ℝ
  let xc : ℝ → ℝ := fun x => max a (min b x)
  let yc : ℝ → ℝ := fun y => max a' (min b' y)
  have hxc_mem : ∀ x, xc x ∈ Set.Icc a b := fun x =>
    ⟨le_max_left _ _, max_le ha_lt_b.le (min_le_left _ _)⟩
  have hyc_mem : ∀ y, yc y ∈ Set.Icc a' b' := fun y =>
    ⟨le_max_left _ _, max_le ha'_lt_b'.le (min_le_left _ _)⟩
  let φ : ℝ → ℝ := fun x => φ0 (xc x)
  let ψ : ℝ → ℝ := fun y => ψ0 (yc y)
  have hφ0_cont : ContinuousOn φ0 (Set.Icc a b) := fun x hx =>
    (hφ0_deriv x (lt_of_le_of_lt hx.2 hb_lt_0)).continuousAt.continuousWithinAt
  have hψ0_cont : ContinuousOn ψ0 (Set.Icc a' b') := fun y hy =>
    (hψ0_deriv y (lt_of_lt_of_le h0_lt_a' hy.1)).continuousAt.continuousWithinAt
  have hφ_cont : Continuous φ :=
    hφ0_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hxc_mem
  have hψ_cont : Continuous ψ :=
    hψ0_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hyc_mem
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ0_cont
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ0_cont
  refine ⟨φ, ψ, max M1 M2, hφ_cont, hψ_cont,
    fun x => le_trans (by simpa [Real.norm_eq_abs] using hM1 (xc x) (hxc_mem x)) (le_max_left _ _),
    fun y => le_trans (by simpa [Real.norm_eq_abs] using hM2 (yc y) (hyc_mem y)) (le_max_right _ _),
    ?_, ?_⟩
  · -- Pointwise bound for x ≤ 0 and y ≥ 0
    intro x hx y hy
    have h1 : φ x + ψ y ≤ (xc x - yc y) ^ 2 := hineq_box (xc x) (hxc_mem x) (yc y) (hyc_mem y)
    have hxc_ge : x + b ≤ xc x := by
      unfold xc
      by_cases hxb : x ≤ b
      · rw [min_eq_right hxb]; linarith [le_max_right a x]
      · rw [min_eq_left (le_of_not_ge hxb)]; linarith [le_max_right a b]
    have hyc_le : yc y ≤ y + a' := by
      unfold yc
      have hmin : min b' y ≤ y := min_le_right _ _
      exact max_le (by linarith) (by linarith)
    have hpos_diff : 0 ≤ yc y - xc x := by linarith [(hxc_mem x).2, (hyc_mem y).1]
    have hdiff_le : yc y - xc x ≤ (y - x) + (a' - b) := by linarith
    have hsq1 : (xc x - yc y) ^ 2 ≤ ((y - x) + (a' - b)) ^ 2 := by
      have : (xc x - yc y) ^ 2 = (yc y - xc x) ^ 2 := by ring
      rw [this]
      exact pow_le_pow_left₀ hpos_diff hdiff_le 2
    have hcs : ((y - x) + (a' - b)) ^ 2 ≤ (1 + η) * (x - y) ^ 2 + (1 + 1 / η) * (a' - b) ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt η * (y - x) - (a' - b) / Real.sqrt η) ^ 2 := sq_nonneg _
      have hne : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
      have hmul : (Real.sqrt η * (y - x)) * ((a' - b) / Real.sqrt η) = (y - x) * (a' - b) := by
        field_simp [hne]
      have hsq1' : (Real.sqrt η * (y - x)) ^ 2 = η * (y - x) ^ 2 := by rw [mul_pow, Real.sq_sqrt hη.le]
      have hsq2' : ((a' - b) / Real.sqrt η) ^ 2 = (1 / η) * (a' - b) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hη.le]; ring
      nlinarith
    exact le_trans h1 (le_trans hsq1 hcs)
  · -- Integral evaluation via change of variables t = 2 * Phi x and t = 2 * Phi y - 1
    let M : ℝ := max M1 M2
    have hφ_bdd : ∀ x, |φ x| ≤ M := fun x =>
      le_trans (by simpa [Real.norm_eq_abs] using hM1 (xc x) (hxc_mem x)) (le_max_left _ _)
    have hψ_bdd : ∀ y, |ψ y| ≤ M := fun y =>
      le_trans (by simpa [Real.norm_eq_abs] using hM2 (yc y) (hyc_mem y)) (le_max_right _ _)
    have htoReal : ∀ r : ℝ, (gaussianPDF 0 1 r).toReal = phi r := fun r =>
      ENNReal.toReal_ofReal (phi_nonneg r)
    have hint_φ_Iic : ∫ x in Set.Iic (0 : ℝ), 2 * φ x ∂(gaussianReal 0 1) =
        ∫ t in Set.Ioo (0 : ℝ) 1, φ (PhiInv (t / 2)) := by
      rw [← integral_indicator measurableSet_Iic, gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
          (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
      have hind_eq : (fun x : ℝ => (gaussianPDF 0 1 x).toReal • (Set.Iic (0 : ℝ)).indicator (fun s => 2 * φ s) x) =
          (Set.Iic (0 : ℝ)).indicator (fun x => (2 * phi x) * φ x) := by
        ext x; by_cases hx : x ∈ Set.Iic (0 : ℝ)
        · simp only [Set.indicator_of_mem hx, htoReal, smul_eq_mul]; ring
        · simp only [Set.indicator_of_notMem hx, smul_zero]
      rw [hind_eq, integral_indicator measurableSet_Iic, MeasureTheory.integral_Iic_eq_integral_Iio]
      have hf : ∀ x ∈ Set.Iio (0 : ℝ), HasDerivWithinAt (fun s => 2 * Phi s) (2 * phi x) (Set.Iio 0) x :=
        fun x _ => ((hasDerivAt_Phi x).const_mul 2).hasDerivWithinAt
      have hinj : Set.InjOn (fun s => 2 * Phi s) (Set.Iio 0) :=
        fun x _ y _ h => strictMono_Phi.injective (by linarith)
      have himg : (fun s => 2 * Phi s) '' Set.Iio (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
        ext t; simp only [Set.mem_image, Set.mem_Iio, Set.mem_Ioo]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨by linarith [Phi_pos x], by have := strictMono_Phi hx; rw [Phi_zero] at this; linarith⟩
        · rintro ⟨ht0, ht1⟩
          have ht_oo : t / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          refine ⟨PhiInv (t / 2), ?_, by rw [Phi_PhiInv ht_oo]; ring⟩
          rw [← PhiInv_half]; exact strictMonoOn_PhiInv ht_oo ⟨by norm_num, by norm_num⟩ (by linarith)
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Iio hf hinj]
      refine setIntegral_congr_fun measurableSet_Iio fun x _ => ?_
      simp only [smul_eq_mul, abs_of_pos (mul_pos two_pos (phi_pos x))]
      have hhalf : 2 * Phi x / 2 = Phi x := by ring
      rw [hhalf, PhiInv_Phi]
    have hint_ψ_Ioi : ∫ y in Set.Ioi (0 : ℝ), 2 * ψ y ∂(gaussianReal 0 1) =
        ∫ t in Set.Ioo (0 : ℝ) 1, ψ (PhiInv ((1 + t) / 2)) := by
      rw [← integral_indicator measurableSet_Ioi, gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
          (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
      have hind_eq : (fun y : ℝ => (gaussianPDF 0 1 y).toReal • (Set.Ioi (0 : ℝ)).indicator (fun s => 2 * ψ s) y) =
          (Set.Ioi (0 : ℝ)).indicator (fun y => (2 * phi y) * ψ y) := by
        ext y; by_cases hy : y ∈ Set.Ioi (0 : ℝ)
        · simp only [Set.indicator_of_mem hy, htoReal, smul_eq_mul]; ring
        · simp only [Set.indicator_of_notMem hy, smul_zero]
      rw [hind_eq, integral_indicator measurableSet_Ioi]
      have hf : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun s => 2 * Phi s - 1) (2 * phi y) (Set.Ioi 0) y :=
        fun y _ => (((hasDerivAt_Phi y).const_mul 2).sub_const 1).hasDerivWithinAt
      have hinj : Set.InjOn (fun s => 2 * Phi s - 1) (Set.Ioi 0) :=
        fun x _ y _ h => strictMono_Phi.injective (by linarith)
      have himg : (fun s => 2 * Phi s - 1) '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
        ext t; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨by have := strictMono_Phi hy; rw [Phi_zero] at this; linarith, by linarith [Phi_lt_one y]⟩
        · rintro ⟨ht0, ht1⟩
          have ht_oo : (1 + t) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          refine ⟨PhiInv ((1 + t) / 2), ?_, by rw [Phi_PhiInv ht_oo]; ring⟩
          rw [← PhiInv_half]; exact strictMonoOn_PhiInv ⟨by norm_num, by norm_num⟩ ht_oo (by linarith)
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf hinj]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      simp only [smul_eq_mul, abs_of_pos (mul_pos two_pos (phi_pos y))]
      have hhalf : (1 + (2 * Phi y - 1)) / 2 = Phi y := by ring
      rw [hhalf, PhiInv_Phi]
    rw [hint_φ_Iic, hint_ψ_Ioi]
    have hint1 : IntegrableOn (fun t : ℝ => φ (PhiInv (t / 2))) (Set.Ioo (0 : ℝ) 1) volume := by
      have hcont : ContinuousOn (fun t : ℝ => φ (PhiInv (t / 2))) (Set.Ioo (0 : ℝ) 1) :=
        hφ_cont.comp_continuousOn (continuousOn_PhiInv.comp (by fun_prop)
          fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      exact (integrableOn_const (C := M) (by simp : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤)).mono'
        (hcont.aestronglyMeasurable measurableSet_Ioo)
        (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hφ_bdd _)
    have hint2 : IntegrableOn (fun t : ℝ => ψ (PhiInv ((1 + t) / 2))) (Set.Ioo (0 : ℝ) 1) volume := by
      have hcont : ContinuousOn (fun t : ℝ => ψ (PhiInv ((1 + t) / 2))) (Set.Ioo (0 : ℝ) 1) :=
        hψ_cont.comp_continuousOn (continuousOn_PhiInv.comp (by fun_prop)
          fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      exact (integrableOn_const (C := M) (by simp : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤)).mono'
        (hcont.aestronglyMeasurable measurableSet_Ioo)
        (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hψ_bdd _)
    rw [← integral_add hint1 hint2]
    -- Show integrand is ≥ 0 on (0, 1) and equals (PhiInv((1+t)/2) - PhiInv(t/2))² on (δ, 1 - δ)
    have hnn_all : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ φ (PhiInv (t / 2)) + ψ (PhiInv ((1 + t) / 2)) := by
      intro t ht
      have hx_oo : t / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hy_oo : (1 + t) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      by_cases h1 : t < δ
      · have hxc : xc (PhiInv (t / 2)) = a := by
          have hle : PhiInv (t / 2) ≤ a := (strictMonoOn_PhiInv hx_oo ⟨by linarith, by linarith⟩ (by linarith)).le
          unfold xc; rw [min_eq_right (le_trans hle ha_lt_b.le), max_eq_left hle]
        have hyc : yc (PhiInv ((1 + t) / 2)) = a' := by
          have hle : PhiInv ((1 + t) / 2) ≤ a' := (strictMonoOn_PhiInv hy_oo ⟨by linarith, by linarith⟩ (by linarith)).le
          unfold yc; rw [min_eq_right (le_trans hle ha'_lt_b'.le), max_eq_left hle]
        change φ0 (xc (PhiInv (t / 2))) + ψ0 (yc (PhiInv ((1 + t) / 2))) ≥ 0
        rw [hxc, hyc, ← hhalfMap_a, hid a (lt_trans ha_lt_b hb_lt_0)]
        exact sq_nonneg _
      · by_cases h2 : 1 - δ < t
        · have hxc : xc (PhiInv (t / 2)) = b := by
            have hge : b ≤ PhiInv (t / 2) := (strictMonoOn_PhiInv ⟨by linarith, by linarith⟩ hx_oo (by linarith)).le
            unfold xc; rw [min_eq_left hge, max_eq_right ha_lt_b.le]
          have hyc : yc (PhiInv ((1 + t) / 2)) = b' := by
            have hge : b' ≤ PhiInv ((1 + t) / 2) := (strictMonoOn_PhiInv ⟨by linarith, by linarith⟩ hy_oo (by linarith)).le
            unfold yc; rw [min_eq_left hge, max_eq_right ha'_lt_b'.le]
          change φ0 (xc (PhiInv (t / 2))) + ψ0 (yc (PhiInv ((1 + t) / 2))) ≥ 0
          rw [hxc, hyc, ← hhalfMap_b, hid b hb_lt_0]
          exact sq_nonneg _
        · have ht_lo : δ ≤ t := le_of_not_gt h1
          have ht_hi : t ≤ 1 - δ := le_of_not_gt h2
          have hxc : xc (PhiInv (t / 2)) = PhiInv (t / 2) := by
            have hlo : a ≤ PhiInv (t / 2) := strictMonoOn_PhiInv.monotoneOn ⟨by linarith, by linarith⟩ hx_oo (by linarith)
            have hhi : PhiInv (t / 2) ≤ b := strictMonoOn_PhiInv.monotoneOn hx_oo ⟨by linarith, by linarith⟩ (by linarith)
            unfold xc; rw [min_eq_right hhi, max_eq_right hlo]
          have hyc : yc (PhiInv ((1 + t) / 2)) = halfMap (PhiInv (t / 2)) := by
            have hlo : a' ≤ PhiInv ((1 + t) / 2) := strictMonoOn_PhiInv.monotoneOn ⟨by linarith, by linarith⟩ hy_oo (by linarith)
            have hhi : PhiInv ((1 + t) / 2) ≤ b' := strictMonoOn_PhiInv.monotoneOn hy_oo ⟨by linarith, by linarith⟩ (by linarith)
            have hhm : halfMap (PhiInv (t / 2)) = PhiInv ((1 + t) / 2) := by
              unfold halfMap; rw [Phi_PhiInv hx_oo]; congr 1; ring
            unfold yc; rw [min_eq_right hhi, max_eq_right hlo, hhm]
          change φ0 (xc (PhiInv (t / 2))) + ψ0 (yc (PhiInv ((1 + t) / 2))) ≥ 0
          rw [hxc, hyc, hid _ (by rw [← PhiInv_half]; exact strictMonoOn_PhiInv hx_oo ⟨by norm_num, by norm_num⟩ (by linarith [ht.2]))]
          exact sq_nonneg _
    have heq_mid : ∀ t ∈ Set.Ioo δ (1 - δ),
        (PhiInv ((1 + t) / 2) - PhiInv (t / 2)) ^ 2 =
          φ (PhiInv (t / 2)) + ψ (PhiInv ((1 + t) / 2)) := by
      intro t ht
      have hx_oo : t / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hy_oo : (1 + t) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hlo : a ≤ PhiInv (t / 2) := strictMonoOn_PhiInv.monotoneOn ⟨by linarith, by linarith⟩ hx_oo (by linarith [ht.1])
      have hhi : PhiInv (t / 2) ≤ b := strictMonoOn_PhiInv.monotoneOn hx_oo ⟨by linarith, by linarith⟩ (by linarith [ht.2])
      have hlo' : a' ≤ PhiInv ((1 + t) / 2) := strictMonoOn_PhiInv.monotoneOn ⟨by linarith, by linarith⟩ hy_oo (by linarith [ht.1])
      have hhi' : PhiInv ((1 + t) / 2) ≤ b' := strictMonoOn_PhiInv.monotoneOn hy_oo ⟨by linarith, by linarith⟩ (by linarith [ht.2])
      have hhm : halfMap (PhiInv (t / 2)) = PhiInv ((1 + t) / 2) := by
        unfold halfMap; rw [Phi_PhiInv hx_oo]; congr 1; ring
      have hxc : xc (PhiInv (t / 2)) = PhiInv (t / 2) := by unfold xc; rw [min_eq_right hhi, max_eq_right hlo]
      have hyc : yc (PhiInv ((1 + t) / 2)) = halfMap (PhiInv (t / 2)) := by
        unfold yc; rw [min_eq_right hhi', max_eq_right hlo', hhm]
      change _ = φ0 (xc (PhiInv (t / 2))) + ψ0 (yc (PhiInv ((1 + t) / 2)))
      rw [hxc, hyc, hid _ (by rw [← PhiInv_half]; exact strictMonoOn_PhiInv hx_oo ⟨by norm_num, by norm_num⟩ (by linarith [ht.2])), hhm]
      ring
    have hsub : Set.Ioo δ (1 - δ) ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    calc ∫ t in Set.Ioo δ (1 - δ), (PhiInv ((1 + t) / 2) - PhiInv (t / 2)) ^ 2
        = ∫ t in Set.Ioo δ (1 - δ), (φ (PhiInv (t / 2)) + ψ (PhiInv ((1 + t) / 2))) :=
          setIntegral_congr_fun measurableSet_Ioo heq_mid
      _ ≤ ∫ t in Set.Ioo (0 : ℝ) 1, (φ (PhiInv (t / 2)) + ψ (PhiInv ((1 + t) / 2))) := by
          refine setIntegral_mono_set (hint1.add hint2) ?_ (Eventually.of_forall hsub)
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact hnn_all t ht

/-- Lower bound on the half-space split cost: ofReal optConst ≤ splitCost (halfSpace n). -/
theorem optConst_le_splitCost_halfSpace (n : ℕ) :
    ENNReal.ofReal optConst ≤ OMA.S_mo_288563.splitCost (OMA.S_mo_288563.halfSpace n) := by
  let γ := stdGaussian (OMA.S_mo_288563.Space n)
  let H := OMA.S_mo_288563.halfSpace n
  let μ0 : Measure (OMA.S_mo_288563.Space n) := (2 : ℝ≥0∞) • γ.restrict H
  let ν0 : Measure (OMA.S_mo_288563.Space n) := (2 : ℝ≥0∞) • γ.restrict Hᶜ
  obtain ⟨hγH, hγHc⟩ := stdGaussian_halfSpace_measure n
  have hμ0_prob : IsProbabilityMeasure μ0 := ⟨by
    simp only [μ0, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    rw [show γ H = 1 / 2 from hγH, one_div]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩
  have hν0_prob : IsProbabilityMeasure ν0 := ⟨by
    simp only [ν0, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    rw [show γ Hᶜ = 1 / 2 from hγHc, one_div]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩
  have hne : {c : ℝ≥0∞ | ∃ π : Measure (OMA.S_mo_288563.Space n × OMA.S_mo_288563.Space n),
      π.map Prod.fst = μ0 ∧ π.map Prod.snd = ν0 ∧ c = ∫⁻ z, edist z.1 z.2 ^ 2 ∂π}.Nonempty :=
    ⟨∫⁻ z, edist z.1 z.2 ^ 2 ∂(μ0.prod ν0), μ0.prod ν0,
      by rw [Measure.map_fst_prod, measure_univ, one_smul],
      by rw [Measure.map_snd_prod, measure_univ, one_smul], rfl⟩
  refine le_csInf hne ?_
  rintro c ⟨π, hπ_fst, hπ_snd, rfl⟩
  by_cases htop : ∫⁻ z, edist z.1 z.2 ^ 2 ∂π = ⊤
  · rw [htop]; exact le_top
  have hπ_prob : IsProbabilityMeasure π := ⟨by
    have h1 := congrArg (fun ρ : Measure (OMA.S_mo_288563.Space n) => ρ Set.univ) hπ_fst
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      measure_univ (μ := μ0)] at h1
    exact h1⟩
  have hmeas0 : Measurable (fun x : OMA.S_mo_288563.Space n => x 0) :=
    (continuous_apply (0 : Fin (n + 1)) |>.comp (EuclideanSpace.equiv (Fin (n + 1)) ℝ).continuous).measurable
  have hH_meas : MeasurableSet H := hmeas0 measurableSet_Iic
  -- Show z ↦ dist z.1 z.2 ^ 2 is integrable under π with integral C and ENNReal.ofReal C = ∫⁻ edist²
  have hdist_int : Integrable (fun z : OMA.S_mo_288563.Space n × OMA.S_mo_288563.Space n => dist z.1 z.2 ^ 2) π := by
    refine ⟨(continuous_dist.pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun z : OMA.S_mo_288563.Space n × OMA.S_mo_288563.Space n => ‖dist z.1 z.2 ^ 2‖ₑ) =
        fun z => edist z.1 z.2 ^ 2 := by
      ext z
      rw [Real.enorm_eq_ofReal (sq_nonneg _), edist_dist, ENNReal.ofReal_pow dist_nonneg]
    rw [heq]
    exact lt_top_iff_ne_top.mpr htop
  let C : ℝ := ∫ z, dist z.1 z.2 ^ 2 ∂π
  have hC_eq : ENNReal.ofReal C = ∫⁻ z, edist z.1 z.2 ^ 2 ∂π := by
    unfold C
    rw [ofReal_integral_eq_lintegral_ofReal hdist_int (Eventually.of_forall fun _ => sq_nonneg _)]
    refine lintegral_congr fun z => by rw [edist_dist, ENNReal.ofReal_pow dist_nonneg]
  rw [← hC_eq]
  apply ENNReal.ofReal_le_ofReal
  -- Show optConst ≤ (1 + η) * C for every η > 0, then let η → 0⁺
  suffices hη_all : ∀ η : ℝ, 0 < η → optConst ≤ (1 + η) * C by
    have hlim : Tendsto (fun k : ℕ => (1 + 1 / ((k : ℝ) + 1)) * C) atTop (𝓝 ((1 + 0) * C)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).mul tendsto_const_nhds
    rw [add_zero, one_mul] at hlim
    exact ge_of_tendsto hlim (Eventually.of_forall fun k => hη_all (1 / ((k : ℝ) + 1)) (by positivity))
  intro η hη
  -- For every δ ∈ (0, 1/4), obtain truncated dual potentials and bound ∫_{δ}^{1-δ} ≤ (1+η) C + (1+1/η) Δ(δ)²
  have hδ_bound : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ∫ t in Set.Ioo δ (1 - δ), (PhiInv ((1 + t) / 2) - PhiInv (t / 2)) ^ 2 ≤
        (1 + η) * C + (1 + 1 / η) * (PhiInv (1 / 2 + δ / 2) - PhiInv (1 / 2 - δ / 2)) ^ 2 := by
    intro δ hδ0 hδ4
    obtain ⟨φ, ψ, M, hφ_cont, hψ_cont, hφ_bdd, hψ_bdd, hpt_ineq, hint_ge⟩ :=
      halfSpace_potentials_delta hδ0 hδ4 hη
    have hφ_int : Integrable (fun z : OMA.S_mo_288563.Space n × OMA.S_mo_288563.Space n => φ (z.1 0)) π :=
      Integrable.of_bound (hφ_cont.measurable.comp (hmeas0.comp measurable_fst)).aestronglyMeasurable M
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hφ_bdd _)
    have hψ_int : Integrable (fun z : OMA.S_mo_288563.Space n × OMA.S_mo_288563.Space n => ψ (z.2 0)) π :=
      Integrable.of_bound (hψ_cont.measurable.comp (hmeas0.comp measurable_snd)).aestronglyMeasurable M
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hψ_bdd _)
    have hae_fst : ∀ᵐ z ∂π, z.1 0 ≤ 0 := by
      have h0 : π {z | ¬ (z.1 0 ≤ 0)} = 0 := by
        have hpre : {z : OMA.S_mo_288563.Space n × OMA.S_mo_288563.Space n | ¬ (z.1 0 ≤ 0)} = Prod.fst ⁻¹' Hᶜ := rfl
        rw [hpre, ← Measure.map_apply measurable_fst hH_meas.compl, hπ_fst]
        simp [H, Measure.restrict_apply hH_meas.compl]
      exact ae_iff.mpr h0
    have hae_snd : ∀ᵐ z ∂π, 0 ≤ z.2 0 := by
      have h0 : π {z | ¬ (0 ≤ z.2 0)} = 0 := by
        have hsub : {z : OMA.S_mo_288563.Space n × OMA.S_mo_288563.Space n | ¬ (0 ≤ z.2 0)} ⊆ Prod.snd ⁻¹' H :=
          fun z hz => le_of_lt (lt_of_not_ge hz)
        refine measure_mono_null hsub ?_
        rw [← Measure.map_apply measurable_snd hH_meas, hπ_snd]
        simp [H, Measure.restrict_apply hH_meas]
      exact ae_iff.mpr h0
    have hpt_ae : ∀ᵐ z ∂π, φ (z.1 0) + ψ (z.2 0) ≤
        (1 + η) * dist z.1 z.2 ^ 2 +
        (1 + 1 / η) * (PhiInv (1 / 2 + δ / 2) - PhiInv (1 / 2 - δ / 2)) ^ 2 := by
      filter_upwards [hae_fst, hae_snd] with z hz1 hz2
      have hcoord : (z.1 0 - z.2 0) ^ 2 ≤ dist z.1 z.2 ^ 2 := by
        rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
        have h1 := Finset.single_le_sum (f := fun i : Fin (n + 1) => dist (z.1 i) (z.2 i) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin (n + 1)))
        simpa [Real.dist_eq, sq_abs] using h1
      have h2 := hpt_ineq (z.1 0) hz1 (z.2 0) hz2
      nlinarith
    have hint_rhs : Integrable (fun z : OMA.S_mo_288563.Space n × OMA.S_mo_288563.Space n =>
        (1 + η) * dist z.1 z.2 ^ 2 +
        (1 + 1 / η) * (PhiInv (1 / 2 + δ / 2) - PhiInv (1 / 2 - δ / 2)) ^ 2) π :=
      (hdist_int.const_mul (1 + η)).add (integrable_const _)
    have hle_int := integral_mono_ae (hφ_int.add hψ_int) hint_rhs hpt_ae
    dsimp only [Pi.add_apply] at hle_int
    rw [integral_add hφ_int hψ_int, integral_add (hdist_int.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hle_int
    -- Rewrite ∫ φ(z.1 0) dπ and ∫ ψ(z.2 0) dπ via marginals
    have heq_φ : ∫ z, φ (z.1 0) ∂π = ∫ x in Set.Iic (0 : ℝ), 2 * φ x ∂(gaussianReal 0 1) := by
      have h1 : ∫ z, φ (z.1 0) ∂π = ∫ x, φ (x 0) ∂μ0 := by
        have hmφ : Measurable (fun x : OMA.S_mo_288563.Space n => φ (x 0)) := hφ_cont.measurable.comp hmeas0
        rw [show μ0 = π.map Prod.fst from hπ_fst.symm,
          integral_map measurable_fst.aemeasurable hmφ.aestronglyMeasurable]
      rw [h1]
      unfold μ0
      rw [integral_smul_measure, ENNReal.toReal_ofNat, smul_eq_mul, ← integral_const_mul]
      have hmap_res : (γ.restrict H).map (fun x => x 0) = (gaussianReal 0 1).restrict (Set.Iic 0) := by
        have hH_pre : H = (fun x : OMA.S_mo_288563.Space n => x 0) ⁻¹' Set.Iic 0 := rfl
        rw [hH_pre, ← Measure.restrict_map hmeas0 measurableSet_Iic, stdGaussian_map_coord0 n]
      have h2φ : Continuous (fun x : ℝ => 2 * φ x) := continuous_const.mul hφ_cont
      rw [← hmap_res, integral_map hmeas0.aemeasurable h2φ.aestronglyMeasurable]
    have heq_ψ : ∫ z, ψ (z.2 0) ∂π = ∫ y in Set.Ioi (0 : ℝ), 2 * ψ y ∂(gaussianReal 0 1) := by
      have h1 : ∫ z, ψ (z.2 0) ∂π = ∫ y, ψ (y 0) ∂ν0 := by
        have hmψ : Measurable (fun y : OMA.S_mo_288563.Space n => ψ (y 0)) := hψ_cont.measurable.comp hmeas0
        rw [show ν0 = π.map Prod.snd from hπ_snd.symm,
          integral_map measurable_snd.aemeasurable hmψ.aestronglyMeasurable]
      rw [h1]
      unfold ν0
      rw [integral_smul_measure, ENNReal.toReal_ofNat, smul_eq_mul, ← integral_const_mul]
      have hmap_res : (γ.restrict Hᶜ).map (fun x => x 0) = (gaussianReal 0 1).restrict (Set.Ioi 0) := by
        have hHc_pre : Hᶜ = (fun x : OMA.S_mo_288563.Space n => x 0) ⁻¹' Set.Ioi 0 := by
          ext x; simp [H, OMA.S_mo_288563.halfSpace]
        rw [hHc_pre, ← Measure.restrict_map hmeas0 measurableSet_Ioi, stdGaussian_map_coord0 n]
      have h2ψ : Continuous (fun y : ℝ => 2 * ψ y) := continuous_const.mul hψ_cont
      rw [← hmap_res, integral_map hmeas0.aemeasurable h2ψ.aestronglyMeasurable]
    rw [heq_φ, heq_ψ] at hle_int
    exact le_trans hint_ge hle_int
  -- Let δ_k = 1 / (k + 5) → 0⁺
  let δseq : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 5)
  have hδseq_lim : Tendsto δseq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hΔ_lim : Tendsto (fun k : ℕ => PhiInv (1 / 2 + δseq k / 2) - PhiInv (1 / 2 - δseq k / 2))
      atTop (𝓝 0) := by
    have hca : ContinuousAt PhiInv (1 / 2) :=
      continuousOn_PhiInv.continuousAt (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
    have h1 : Tendsto (fun k : ℕ => PhiInv (1 / 2 + δseq k / 2)) atTop (𝓝 (PhiInv (1 / 2))) :=
      hca.tendsto.comp (by simpa using tendsto_const_nhds.add (hδseq_lim.div_const 2))
    have h2 : Tendsto (fun k : ℕ => PhiInv (1 / 2 - δseq k / 2)) atTop (𝓝 (PhiInv (1 / 2))) :=
      hca.tendsto.comp (by simpa using tendsto_const_nhds.sub (hδseq_lim.div_const 2))
    simpa using h1.sub h2
  have hrhs_lim : Tendsto (fun k : ℕ =>
      (1 + η) * C + (1 + 1 / η) * (PhiInv (1 / 2 + δseq k / 2) - PhiInv (1 / 2 - δseq k / 2)) ^ 2)
      atTop (𝓝 ((1 + η) * C)) := by
    have hsq : Tendsto (fun k : ℕ => (PhiInv (1 / 2 + δseq k / 2) - PhiInv (1 / 2 - δseq k / 2)) ^ 2)
        atTop (𝓝 (0 ^ 2)) := hΔ_lim.pow 2
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hsq)
  have hlhs_lim : Tendsto (fun k : ℕ =>
      ∫ t in Set.Ioo (δseq k) (1 - δseq k), (PhiInv ((1 + t) / 2) - PhiInv (t / 2)) ^ 2)
      atTop (𝓝 optConst) := by
    let f : ℝ → ℝ := fun t => (PhiInv ((1 + t) / 2) - PhiInv (t / 2)) ^ 2
    have hf_int : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume := by
      simpa [f] using integrableOn_opt_integrand 0
    have heq_ind : ∀ k : ℕ, ∫ t in Set.Ioo (δseq k) (1 - δseq k), f t =
        ∫ t in Set.Ioo (0 : ℝ) 1, (Set.Ioo (δseq k) (1 - δseq k)).indicator f t := by
      intro k
      have hsub : Set.Ioo (δseq k) (1 - δseq k) ⊆ Set.Ioo (0 : ℝ) 1 := by
        intro t ht
        have hpos : 0 < δseq k := by unfold δseq; positivity
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
    change Tendsto (fun k : ℕ => ∫ t in Set.Ioo (δseq k) (1 - δseq k), f t) atTop (𝓝 (∫ t in Set.Ioo (0 : ℝ) 1, f t))
    simp_rw [heq_ind]
    refine tendsto_integral_of_dominated_convergence f
      (fun k => (hf_int.aestronglyMeasurable.indicator measurableSet_Ioo))
      hf_int (fun k => Eventually.of_forall fun t => by
        by_cases ht : t ∈ Set.Ioo (δseq k) (1 - δseq k)
        · rw [Set.indicator_of_mem ht, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        · rw [Set.indicator_of_notMem ht, norm_zero]; exact sq_nonneg _)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    refine tendsto_const_nhds.congr' ?_
    have hlt : 0 < min t (1 - t) := lt_min ht.1 (by linarith [ht.2])
    filter_upwards [hδseq_lim.eventually (gt_mem_nhds hlt)] with k hk
    have hmem : t ∈ Set.Ioo (δseq k) (1 - δseq k) :=
      ⟨lt_of_lt_of_le hk (min_le_left _ _), by linarith [lt_of_lt_of_le hk (min_le_right t (1 - t))]⟩
    exact (Set.indicator_of_mem hmem f).symm
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall fun k =>
    hδ_bound (δseq k) (by unfold δseq; positivity) (by
      unfold δseq
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) k]))

end MO288563

theorem OMA.solution : type_of% @OMA.S_mo_288563.main := by
  have hpart2 : ∀ (n : ℕ) (μ ν : MeasureTheory.Measure (OMA.S_mo_288563.Space n)),
      MeasureTheory.IsProbabilityMeasure μ → MeasureTheory.IsProbabilityMeasure ν →
      μ + ν = (2 : ENNReal) • ProbabilityTheory.stdGaussian (OMA.S_mo_288563.Space n) →
      OMA.S_mo_288563.transportCost μ ν ≤ OMA.S_mo_288563.splitCost (OMA.S_mo_288563.halfSpace n) :=
    fun n μ ν hμ hν hsum =>
      le_trans (MO288563.transportCost_le_optConst μ ν hsum) (MO288563.optConst_le_splitCost_halfSpace n)
  refine ⟨?_, hpart2⟩
  intro n A hAm hA_half
  let γ := ProbabilityTheory.stdGaussian (OMA.S_mo_288563.Space n)
  let μ := (2 : ENNReal) • γ.restrict A
  let ν := (2 : ENNReal) • γ.restrict Aᶜ
  have hμ_prob : MeasureTheory.IsProbabilityMeasure μ := ⟨by
    simp only [μ, MeasureTheory.Measure.smul_apply, smul_eq_mul, MeasureTheory.Measure.restrict_apply_univ]
    rw [show γ A = 1 / 2 from hA_half, one_div]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩
  have hγAc : γ Aᶜ = 1 / 2 := by
    rw [MeasureTheory.measure_compl hAm (MeasureTheory.measure_ne_top γ A),
      MeasureTheory.measure_univ, show γ A = 1 / 2 from hA_half]
    exact ENNReal.sub_eq_of_eq_add (by norm_num) (by rw [ENNReal.add_halves])
  have hν_prob : MeasureTheory.IsProbabilityMeasure ν := ⟨by
    simp only [ν, MeasureTheory.Measure.smul_apply, smul_eq_mul, MeasureTheory.Measure.restrict_apply_univ]
    rw [hγAc, one_div]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩
  have hsum : μ + ν = (2 : ENNReal) • γ := by
    dsimp only [μ, ν]
    rw [← smul_add, MeasureTheory.Measure.restrict_add_restrict_compl hAm]
  exact hpart2 n μ ν hμ_prob hν_prob hsum
