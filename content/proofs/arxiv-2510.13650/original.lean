import OMAStatements.S_arxiv_2510_13650

open MeasureTheory Set
open scoped Interval
open OMA.S_arxiv_2510_13650

private abbrev Phase := ℂ × ℂ

private noncomputable def J : Phase →L[ℝ] Phase :=
  let i := (ContinuousLinearMap.mul ℂ ℂ Complex.I).restrictScalars ℝ
  let j := (ContinuousLinearMap.mul ℂ ℂ (2 * Complex.I)).restrictScalars ℝ
  (i.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
    (j.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

private noncomputable def turn (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private noncomputable def spin (t : ℝ) (x : Phase) : Phase :=
  (turn t * x.1, turn (2 * t) * x.2)

private def domain : Set Phase :=
  {x | ‖x.2‖ ^ 2 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 2 * ‖x.2‖ ^ 2 ∧ ‖x.2‖ ≤ 1}

private theorem turnNorm (t : ℝ) : ‖turn t‖ = 1 := by
  simp [turn, Complex.norm_exp]

private theorem turnPeriod : Function.Periodic turn (2 * Real.pi) := by
  intro t
  simpa [turn, Complex.ofReal_add] using Complex.exp_mul_I_periodic (t : ℂ)

private theorem phasePeriod (x : Phase) : Function.Periodic (fun t => spin t x) (2 * Real.pi) := by
  intro t
  dsimp only [spin]
  rw [turnPeriod t, show 2 * (t + 2 * Real.pi) = 2 * t + (2 * Real.pi + 2 * Real.pi) by ring,
    ← add_assoc, turnPeriod, turnPeriod]

private theorem spinZero (x : Phase) : spin 0 x = x := by
  simp [spin, turn]

private theorem phaseDerivative (x : Phase) (t : ℝ) :
    HasDerivAt (fun s => spin s x) (J (spin t x)) t := by
  have expDeriv (a : ℂ) (z : ℂ) :
      HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * a) * z)
        ((Complex.exp ((t : ℂ) * a) * a) * z) t := by
    simpa [Function.comp_def] using ((((Complex.hasDerivAt_exp ((t : ℂ) * a)).comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).mul_const a)).mul_const z)).comp_ofReal
  convert (expDeriv Complex.I x.1).prodMk (expDeriv (2 * Complex.I) x.2) using 1
  · funext s
    simp only [spin, turn, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 3; ring
  · ext <;> simp [J, spin, turn, Complex.ofReal_mul, mul_assoc] <;> ring

private theorem domainCompact : IsCompact domain := by
  apply (isCompact_closedBall (0 : Phase) 2).of_isClosed_subset
  · have ha : IsClosed {x : Phase | ‖x.2‖ ^ 2 ≤ ‖x.1‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have hb : IsClosed {x : Phase | ‖x.1‖ ≤ 2 * ‖x.2‖ ^ 2} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have hc : IsClosed {x : Phase | ‖x.2‖ ≤ 1} := isClosed_le (by fun_prop) continuous_const
    exact ha.inter (hb.inter hc)
  · intro x hx
    rcases hx with ⟨_, h₁, h₂⟩
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨by nlinarith [norm_nonneg x.2], by linarith⟩

private noncomputable def rotations : FlowOn domain J where
  apply := spin
  continuous := by unfold Function.uncurry spin turn; fun_prop
  at_zero x _ := spinZero x
  mapsTo t _ x hx := by
    simpa [domain, spin, norm_mul, turnNorm] using hx
  solves x _ t _ := (phaseDerivative x t).hasDerivWithinAt

private theorem domainPeriod (x : Phase) (hx : x ∈ domain) (hne : x ≠ 0) :
    IsPeriod rotations x (2 * Real.pi) := by
  refine ⟨hx, ?_, by positivity, ?_⟩
  · intro h
    apply hne
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp [J, Complex.I_ne_zero, mul_eq_zero] at h₁ h₂
    exact Prod.ext h₁ (by simpa using h₂)
  · change spin (2 * Real.pi) x = x
    simpa [spinZero] using phasePeriod x 0

private theorem minPeriod (x : Phase) (t : ℝ) (h : IsPeriod rotations x t) :
    2 * Real.pi ≤ t := by
  obtain ⟨hx, hf, ht, hp⟩ := h
  have hfst : x.1 ≠ 0 := by
    intro hz
    have hz' : x.2 = 0 := by
      have he := hx.1
      rw [hz, norm_zero] at he
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg x.2])
    have : x = 0 := Prod.ext hz hz'
    exact hf (by simp [this])
  have he : turn t = 1 := by
    apply mul_right_cancel₀ hfst
    simpa [rotations, spin] using congrArg Prod.fst hp
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp he
  have hh := congrArg Complex.im hk
  simp [Complex.mul_im] at hh
  rw [hh] at ht ⊢
  have hkpos : (0 : ℝ) < k := by
    nlinarith [Real.pi_pos, (show (0 : ℝ) < 2 * Real.pi by positivity)]
  have hkone : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by exact_mod_cast hkpos)
  nlinarith [mul_nonneg (sub_nonneg.mpr hkone) Real.pi_pos.le]

private noncomputable def start (r : ℝ) : Phase := ((r ^ 2 : ℝ), r)

private theorem startIn (r : ℝ) (hr : r ∈ Icc 0 1) : start r ∈ domain := by
  simp [start, domain, Complex.norm_real, abs_of_nonneg hr.1, hr.2]
  nlinarith [sq_nonneg r]

private theorem startNonzero {r : ℝ} (hr : r ≠ 0) : start r ≠ 0 := by
  intro h
  exact hr (by simpa [start] using congrArg Prod.snd h)

private theorem averageApproximation : WeakApproximation rotations := by
  intro μ hμ hinv _ g b hbound
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  let G (x : Phase) (t : ℝ) := g (spin t x)
  have hG : Continuous (Function.uncurry G) := by
    exact g.continuous.comp (rotations.continuous.comp continuous_swap)
  let A (x : Phase) := ∫ t in 0..T, G x t
  have hA : Continuous A := by
    unfold A
    simp_rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
    exact continuous_parametric_integral_of_continuous hG isCompact_Icc
  have hAway : ∀ x ∈ domain, x ≠ 0 → A x ≤ b * T := by
    intro x hx hx0
    exact (div_le_iff₀ hT).mp (hbound x T (domainPeriod x hx hx0))
  have hZero : A 0 ≤ b * T := by
    let S := {r : ℝ | A (start r) ≤ b * T}
    have hS : IsClosed S := isClosed_le (hA.comp (by unfold start; fun_prop)) continuous_const
    have hSub : Ioc (0 : ℝ) 1 ⊆ S := by
      intro r hr
      exact hAway (start r) (startIn r ⟨hr.1.le, hr.2⟩) (startNonzero hr.1.ne')
    have h0 : (0 : ℝ) ∈ closure (Ioc 0 1) := by simp [closure_Ioc (show (0 : ℝ) ≠ 1 by norm_num)]
    have h0' : (0 : ℝ) ∈ S := closure_minimal hSub hS h0
    change A (start 0) ≤ b * T at h0'
    have hz : start 0 = 0 := by apply Prod.ext <;> simp [start]
    rwa [hz] at h0'
  have hBound : ∀ᵐ x ∂(μ : Measure Phase), A x ≤ b * T := by
    have hs : ∀ᵐ x ∂(μ : Measure Phase), x ∈ domain := by rw [ae_iff]; exact hμ
    filter_upwards [hs] with x hx
    by_cases hx0 : x = 0
    · simpa [hx0] using hZero
    · exact hAway x hx hx0
  have hInt : Integrable (fun p : ℝ × Phase => G p.2 p.1)
      ((volume.restrict (uIoc 0 T)).prod (μ : Measure Phase)) := by
    let : IsFiniteMeasure (volume.restrict (uIoc 0 T)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    apply Integrable.mono' (integrable_const ‖g‖)
    · exact (hG.comp continuous_swap).aestronglyMeasurable
    · exact ae_of_all _ (fun p => g.norm_coe_le_norm (spin p.1 p.2))
  have hConst : ∀ t ∈ uIcc 0 T, (∫ x, G x t ∂(μ : Measure Phase)) =
      ∫ x, g x ∂(μ : Measure Phase) := by
    intro t ht
    rw [uIcc_of_le hT.le] at ht
    have hMap := hinv t ht.1
    change Measure.map (spin t) (μ : Measure Phase) = μ at hMap
    have hcont : Continuous (spin t) :=
      rotations.continuous.comp (continuous_const.prodMk continuous_id)
    calc
      _ = ∫ x, g x ∂Measure.map (spin t) (μ : Measure Phase) :=
        (integral_map hcont.aemeasurable g.continuous.aestronglyMeasurable).symm
      _ = _ := by rw [hMap]
  have hAi : Integrable A (μ : Measure Phase) := by
    unfold A
    simp_rw [intervalIntegral.integral_of_le hT.le]
    simpa only [uIoc_of_le hT.le] using hInt.integral_prod_right
  have h := integral_mono_ae hAi (integrable_const (b * T)) hBound
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h
  have hSwap : (∫ x, A x ∂(μ : Measure Phase)) =
      T * (∫ x, g x ∂(μ : Measure Phase)) := by
    unfold A
    rw [← intervalIntegral_integral_swap hInt]
    calc
      _ = ∫ _ in 0..T, (∫ x, g x ∂(μ : Measure Phase)) := intervalIntegral.integral_congr hConst
      _ = _ := by simp
  rw [hSwap] at h
  exact le_of_mul_le_mul_left (by simpa [mul_comm] using h) hT

private noncomputable def scaled (r t : ℝ) : Phase :=
  (r • turn t, turn (2 * t))

private theorem spinStart (r t : ℝ) : spin t (start r) = r • scaled r t := by
  ext <;> simp [spin, start, scaled, Complex.real_smul] <;> ring

private theorem phaseShift (t : ℝ) :
    J (J (scaled 0 t)) = (2 : ℝ) • J (scaled 0 (t + Real.pi / 4)) := by
  have ht : turn (2 * (t + Real.pi / 4)) = turn (2 * t) * Complex.I := by
    unfold turn
    rw [show ((2 * (t + Real.pi / 4) : ℝ) : ℂ) * Complex.I =
      ((2 * t : ℝ) : ℂ) * Complex.I + Real.pi / 2 * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  apply Prod.ext <;> simp [J, scaled, ht, Complex.real_smul, mul_assoc]
  ring

set_option maxHeartbeats 800000 in
private theorem noCertificate {m : ℕ} (V : Phase → ℝ) (w : Phase → (Fin m → ℝ))
    (Q : (Phase × (Fin m → ℝ)) →L[ℝ] (Phase × (Fin m → ℝ)) →L[ℝ] ℝ)
    (hV : ContDiff ℝ 1 V) (hw : ContDiff ℝ 2 w)
    (hQ : ∀ x ≠ 0, 0 < Q x x) :
    ¬ (∀ x ∈ domain,
      let a := along J (observable w)
      0 ≤ 2 * Q (a x) (a x) - Q (along J a x) (along J a x) + along J V x) := by
  intro h
  let W := observable w
  have hW : ContDiff ℝ 2 W := contDiff_id.prodMk hw
  let a := along J W
  let DW := fderiv ℝ W
  let D2W := fderiv ℝ DW
  have hDW : ContDiff ℝ 1 DW := hW.fderiv_right (by norm_num)
  have hD2W : Continuous D2W := hDW.continuous_fderiv (by norm_num)
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  let X := fun r t => spin t (start r)
  let U := scaled
  let A := fun r t => DW (X r t) (J (U r t))
  let C := fun r t => r • D2W (X r t) (J (U r t)) (J (U r t)) +
    DW (X r t) (J (J (U r t)))
  let q (u : Phase × (Fin m → ℝ)) := Q u u
  let F := fun r t => 2 * q (A r t) - q (C r t)
  have hFc : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F q A C X U scaled spin start turn
    fun_prop
  let M := fun r => ∫ t in 0..T, F r t
  have hMc : Continuous M := by
    unfold M
    simp_rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
    exact continuous_parametric_integral_of_continuous hFc isCompact_Icc
  have hScale (r t : ℝ) : a (X r t) = r • A r t := by
    change DW (X r t) (J (X r t)) = _
    have hJ : J (X r t) = r • J (U r t) := by
      rw [show X r t = r • U r t from spinStart r t, map_smul]
    rw [hJ, map_smul]
  have haScale (r t : ℝ) : along J a (X r t) = r • C r t := by
    have hJ : J (X r t) = r • J (U r t) := by
      rw [show X r t = r • U r t from spinStart r t, map_smul]
    unfold along
    have eq : fderiv ℝ a (X r t) =
        (DW (X r t)).comp J + (D2W (X r t)).flip (J (X r t)) := by
      exact (fderiv_clm_apply (hDW.differentiable (by norm_num) _) J.differentiableAt)
        |>.trans (by rw [J.fderiv])
    rw [eq]
    simp only [add_apply, ContinuousLinearMap.comp_apply, hJ, map_smul]
    unfold C
    simp only [smul_add, smul_apply, ContinuousLinearMap.flip_apply, add_comm]
  have hNonneg (r : ℝ) (hr : r ∈ Ioc 0 1) : 0 ≤ M r := by
    have hp (t : ℝ) : X r t ∈ domain := by
      simpa [X, spin, domain, norm_mul, turnNorm] using
        (startIn r ⟨hr.1.le, hr.2⟩)
    have hD (t : ℝ) : HasDerivAt (V ∘ X r) (along J V (X r t)) t :=
      (hV.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (phaseDerivative _ _)
    have hCont : Continuous (fun t => along J V (X r t)) :=
      (((hV.continuous_fderiv (by norm_num)).clm_apply J.continuous)).comp
        (rotations.continuous.comp (continuous_id.prodMk continuous_const))
    have hInt : (∫ t in 0..T, along J V (X r t)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) (hCont.intervalIntegrable _ _)]
      change V (spin T (start r)) - V (spin 0 (start r)) = 0
      have ep : spin T (start r) = spin 0 (start r) := by simpa [T] using phasePeriod (start r) 0
      rw [ep, sub_self]
    have hSqr (v : Phase × (Fin m → ℝ)) : q (r • v) = r ^ 2 * q v := by
      simp [q, map_smul, smul_eq_mul, pow_two, mul_assoc]
    have hPt (t : ℝ) : 0 ≤ r ^ 2 * F r t + along J V (X r t) := by
      have ht := h (X r t) (hp t)
      change 0 ≤ 2 * q (a (X r t)) - q (along J a (X r t)) + _ at ht
      rw [hScale, haScale, hSqr, hSqr] at ht
      unfold F
      linarith
    have hIntF : IntervalIntegrable (fun t => r ^ 2 * F r t) volume 0 T :=
      (continuous_const.mul (hFc.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    have hPos := intervalIntegral.integral_nonneg_of_forall (μ := volume) hT.le hPt
    rw [intervalIntegral.integral_add hIntF (hCont.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hInt, add_zero] at hPos
    exact nonneg_of_mul_nonneg_right hPos (sq_pos_of_pos hr.1)
  have hMzero : 0 ≤ M 0 := by
    have hClosed : IsClosed {r | 0 ≤ M r} := isClosed_le continuous_const hMc
    have hc := closure_minimal hNonneg hClosed
    exact hc (by simp [closure_Ioc (show (0 : ℝ) ≠ 1 by norm_num)])
  let L (t : ℝ) := q (DW 0 (J (U 0 t)))
  have hLc : Continuous L := by unfold L q U scaled turn; fun_prop
  have hLpos (t : ℝ) : 0 < L t := by
    apply hQ
    intro hzero
    have hfst : ∀ v, (DW 0 v).1 = v := by
      intro v
      have heq : DW 0 = (ContinuousLinearMap.id ℝ Phase).prod (fderiv ℝ w 0) := by
        exact ((hasFDerivAt_id (0 : Phase)).prodMk
          (hw.differentiable (by norm_num) 0).hasFDerivAt).fderiv
      simp [heq]
    have hz := congrArg Prod.fst hzero
    rw [hfst] at hz
    have h2 := congrArg Prod.snd hz
    simp [J, U, scaled, turn, mul_eq_zero, Complex.I_ne_zero, Complex.exp_ne_zero] at h2
  have hLper : Function.Periodic L T := by
    intro t
    simp only [L, U, scaled, zero_smul]
    have h₁ := turnPeriod (2 * t + T)
    have h₂ := turnPeriod (2 * t)
    change turn (2 * t + T + T) = _ at h₁
    change turn (2 * t + T) = _ at h₂
    rw [show 2 * (t + T) = 2 * t + T + T by ring, h₁, h₂]
  have hLi : IntervalIntegrable L volume 0 T := hLc.intervalIntegrable 0 T
  have hLj : IntervalIntegrable (fun t => L (t + Real.pi / 4)) volume 0 T :=
    (hLc.comp (continuous_id.add continuous_const)).intervalIntegrable 0 T
  have hLshift : (∫ t in 0..T, L (t + Real.pi / 4)) = ∫ t in 0..T, L t := by
    rw [intervalIntegral.integral_comp_add_right]
    simpa [add_comm T] using hLper.intervalIntegral_add_eq (Real.pi / 4) 0
  have hF0 (t : ℝ) : F 0 t = 2 * L t - 4 * L (t + Real.pi / 4) := by
    have hx : X 0 t = 0 := by dsimp [X]; rw [spinStart, zero_smul]
    simp only [F, A, C, L, zero_smul, zero_add, hx, U, phaseShift, map_smul, q, smul_apply, smul_eq_mul]
    ring
  simp_rw [M, hF0] at hMzero
  rw [intervalIntegral.integral_sub (hLi.const_mul _) (hLj.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hLshift] at hMzero
  have hLp := intervalIntegral.integral_pos hT hLc.continuousOn (fun t _ => (hLpos t).le)
    ⟨0, ⟨le_rfl, hT.le⟩, hLpos 0⟩
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2510_13650.main) := by
  intro main
  have hEx : ∃ x t, IsPeriod rotations x t := by
    exact ⟨start 1, 2 * Real.pi, domainPeriod _ (startIn 1 (by norm_num)) (startNonzero one_ne_zero)⟩
  have hT : 0 < 2 * Real.pi := by positivity
  obtain ⟨m, V, w, Q, hV, hw, _, hQ, hCert⟩ :=
    main domain J rotations domainCompact J.contDiff averageApproximation hEx
      (2 * Real.pi) hT minPeriod 2 (by rw [div_self hT.ne']; norm_num)
  exact noCertificate V w Q hV hw hQ hCert
