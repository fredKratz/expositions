import OMAStatements.S_mo_119813

/-! A planar vortex rotates circles with speed equal to squared radius.
Averaging contracts large circles by integration by parts, so two distinct
radii give the same nonzero circle of possible averages. -/

open Complex MeasureTheory Set OMA.S_mo_119813

private noncomputable def phase (s t : ℝ) : ℂ := exp ((↑(s * t) : ℂ) * I)

private lemma phase_norm (s t : ℝ) : ‖phase s t‖ = 1 :=
  norm_exp_ofReal_mul_I _

private lemma phase_hasDerivAt (s t : ℝ) :
    HasDerivAt (phase s) (phase s t * ((s : ℂ) * I)) t := by
  change HasDerivAt (fun u : ℝ => exp ((↑(s * u) : ℂ) * I)) _ t
  simpa [phase, Function.comp_def] using
    ((ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).const_mul s)).mul_const I).cexp

private noncomputable def field (z : ℂ) : ℂ := ((normSq z : ℂ) * I) * z

private lemma field_smooth : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) field := by
  have h : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun z : ℂ => z.re * z.re + z.im * z.im) :=
    (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)
  exact (((ofRealCLM.contDiff.comp h).mul contDiff_const).mul contDiff_id)

private noncomputable def path (z : ℂ) (t : ℝ) : ℂ := z * phase (normSq z) t

private lemma path_starts (z : ℂ) : path z 0 = z := by simp [path, phase]

private lemma path_solves (z : ℂ) : SolvesODE field (path z) := by
  intro t _
  apply HasDerivAt.hasDerivWithinAt
  have h : normSq (path z t) = normSq z := by
    simp only [← Complex.sq_norm, path, norm_mul, phase_norm, mul_one]
  rw [field, h]
  change HasDerivAt (fun u => z * phase (normSq z) u) _ t
  simpa only [path, mul_assoc, mul_left_comm, mul_comm] using
    (phase_hasDerivAt (normSq z) t).const_mul z

private noncomputable def kernel (φ : ℝ → ℝ) (s : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (φ t : ℂ) * phase s t

private lemma kernel_continuous {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (kernel φ) := by
  unfold kernel
  simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
    ← integral_Icc_eq_integral_Ioc]
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  exact (continuous_ofReal.comp (hφ.comp continuous_snd)).mul
    (continuous_exp.comp ((continuous_ofReal.comp (continuous_fst.mul continuous_snd)).mul continuous_const))

private lemma kernel_zero {φ : ℝ → ℝ} (hφ : (∫ t in (0 : ℝ)..1, φ t) = 1) :
    kernel φ 0 = 1 := by
  simp [kernel, phase, intervalIntegral.integral_ofReal, hφ]

private lemma average_path (φ : ℝ → ℝ) (z : ℂ) :
    (∫ t in (0 : ℝ)..1, φ t • path z t) = z * kernel φ (normSq z) := by
  rw [kernel, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp [path, Complex.real_smul, mul_left_comm]

private lemma weight_endpoints {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hs : Function.support φ ⊆ Icc 0 1) : φ 0 = 0 ∧ φ 1 = 0 := by
  have hClosed : IsClosed (φ ⁻¹' ({0} : Set ℝ)) := isClosed_singleton.preimage hφ
  constructor
  · have h : Iio (0 : ℝ) ⊆ φ ⁻¹' ({0} : Set ℝ) := by
      intro t ht
      change φ t = 0
      by_contra hn
      exact (not_le_of_gt ht) (hs hn).1
    exact closure_minimal h hClosed (by simp [closure_Iio])
  · have h : Ioi (1 : ℝ) ⊆ φ ⁻¹' ({0} : Set ℝ) := by
      intro t ht
      change φ t = 0
      by_contra hn
      exact (not_le_of_gt ht) (hs hn).2
    exact closure_minimal h hClosed (by simp [closure_Ioi])

private lemma kernel_bound {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) φ)
    (hs : Function.support φ ⊆ Icc 0 1) {s : ℝ} (hs' : 0 ≤ s) :
    s * ‖kernel φ s‖ ≤ ∫ t in (0 : ℝ)..1, |deriv φ t| := by
  have hEndpoints := weight_endpoints hφ.continuous hs
  have hdφ : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hφC : Continuous (fun t => (φ t : ℂ)) := continuous_ofReal.comp hφ.continuous
  have hphase : Continuous (phase s) :=
    continuous_iff_continuousAt.mpr fun t => (phase_hasDerivAt s t).continuousAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hφC.continuousOn hphase.continuousOn
    (fun t _ => ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (hφ.differentiable (by simp) t).hasDerivAt)
    (fun t _ => phase_hasDerivAt s t)
    ((continuous_ofReal.comp hdφ).intervalIntegrable 0 1)
    ((hphase.mul continuous_const).intervalIntegrable 0 1)
  have he : ((s : ℂ) * I) * kernel φ s =
      -(∫ t in (0 : ℝ)..1, (↑(deriv φ t) : ℂ) * phase s t) := by
    rw [kernel, ← intervalIntegral.integral_const_mul]
    calc
      _ = ∫ t in (0 : ℝ)..1, (φ t : ℂ) * (phase s t * ((s : ℂ) * I)) := by
        apply intervalIntegral.integral_congr
        intro t _
        ring
      _ = _ := by simpa [Function.comp_def, hEndpoints.1, hEndpoints.2] using hibp
  have hc : ‖((s : ℂ) * I) * kernel φ s‖ ≤ ∫ t in (0 : ℝ)..1, |deriv φ t| := by
    rw [he, norm_neg]
    simpa [norm_mul, phase_norm] using
      (intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := fun t => (↑(deriv φ t) : ℂ) * phase s t) (show (0 : ℝ) ≤ 1 by norm_num))
  simpa [norm_mul, abs_of_nonneg hs'] using hc

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_119813.main) := by
  intro h
  obtain ⟨φ, ⟨hφ, hs, hmass⟩, hu⟩ := h ℂ field field_smooth
  let m (r : ℝ) := r * ‖kernel φ (r ^ 2)‖
  have hK := kernel_continuous hφ.continuous
  have hm : Continuous m := continuous_id.mul ((hK.comp (continuous_id.pow 2)).norm)
  have hm0 : m 0 = 0 := by simp [m]
  have hOpen : IsOpen {r : ℝ | 0 < ‖kernel φ (r ^ 2)‖} :=
    isOpen_lt continuous_const ((hK.comp (continuous_id.pow 2)).norm)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hOpen 0
    (by simp [kernel_zero hmass])
  let r := δ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hIn : r ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.le]
    dsimp [r]
    linarith
  have hmr : 0 < m r := mul_pos hr (hball hIn)
  let y := m r / 2
  have hy : 0 < y := half_pos hmr
  let C := ∫ t in (0 : ℝ)..1, |deriv φ t|
  let R := max (r + 1) (C / y + 1)
  have hrR : r < R :=
    (lt_add_of_pos_right r zero_lt_one).trans_le (le_max_left _ _)
  have hR : 0 < R := hr.trans hrR
  have hRy : C / y < R :=
    (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_right _ _)
  have hBound : m R ≤ C / R := by
    apply (le_div_iff₀ hR).mpr
    simpa only [m, C, pow_two, mul_assoc, mul_left_comm, mul_comm] using
      kernel_bound hφ hs (sq_nonneg R)
  have hmRy : m R < y := hBound.trans_lt ((div_lt_iff₀ hR).mpr
    (by simpa [mul_comm] using (div_lt_iff₀ hy).mp hRy))
  have hyr : y < m r := by dsimp [y]; linarith
  obtain ⟨a, ha, hma⟩ := intermediate_value_Icc hr.le hm.continuousOn
    (show y ∈ Icc (m 0) (m r) from ⟨hm0.symm ▸ hy.le, hyr.le⟩)
  obtain ⟨b, hb, hmb⟩ := intermediate_value_Icc' hrR.le hm.continuousOn
    (show y ∈ Icc (m R) (m r) from ⟨hmRy.le, hyr.le⟩)
  have hab : a < b := (lt_of_le_of_ne ha.2 (by
    intro he
    rw [he] at hma
    exact hyr.ne hma.symm)).trans_le hb.1
  have hbK : kernel φ (b ^ 2) ≠ 0 := by
    intro he
    simp [m, he] at hmb
    exact hy.ne' hmb.symm
  let W := (a : ℂ) * kernel φ (a ^ 2)
  let z := W / kernel φ (b ^ 2)
  have Wnorm : ‖W‖ = y := by
    simpa [W, m, norm_mul, abs_of_nonneg ha.1] using hma
  have znorm : ‖z‖ = b := by
    dsimp [z]
    rw [norm_div, Wnorm, ← hmb]
    change b * ‖kernel φ (b ^ 2)‖ / ‖kernel φ (b ^ 2)‖ = b
    exact mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hbK)
  have hza : normSq (a : ℂ) = a ^ 2 := by
    rw [← Complex.sq_norm, norm_real, Real.norm_eq_abs, abs_of_nonneg ha.1]
  have hzb : normSq z = b ^ 2 := by rw [← Complex.sq_norm, znorm]
  have havg : (∫ t in (0 : ℝ)..1, φ t • path (a : ℂ) t) =
      ∫ t in (0 : ℝ)..1, φ t • path z t := by
    rw [average_path, average_path, hza, hzb]
    exact (div_mul_cancel₀ W hbK).symm
  have hi := hu (path (a : ℂ)) (path z) (path_solves _) (path_solves _) havg
    (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
  rw [path_starts, path_starts] at hi
  have hn := congrArg (fun z : ℂ => ‖z‖) hi
  rw [znorm, norm_real, Real.norm_eq_abs, abs_of_nonneg ha.1] at hn
  exact hab.ne hn
