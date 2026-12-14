import OMAStatements.S_arxiv_2504_15864

open scoped NNReal ENNReal
open MeasureTheory Set Filter

namespace OMA.Disproof
open OMA.S_arxiv_2504_15864

lemma sq_sub_ball (x : Plane) (hx : x ∈ square) : x ∈ Metric.ball (0 : Plane) 2 := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hx
  rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg h1, abs_of_nonneg h3]
  exact max_lt (by linarith) (by linarith)

lemma grad_int_zero (u : Variation) (i : Fin 3) (j : Fin 2) :
    ∫ x, u.gradient x i j = 0 := by
  let b : ContDiffBump (0 : Plane) := ⟨2, 3, by norm_num, by norm_num⟩
  have h := u.weak_gradient b b.contDiff b.hasCompactSupport i j
  have hL : (fun x => b x * u.gradient x i j) = fun x => u.gradient x i j := by
    funext x
    by_cases hx : x ∈ square
    · rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall (sq_sub_ball x hx)), one_mul]
    · rw [u.gradient_zero x hx]; simp
  have hR : (fun x => u.displacement x i * fderiv ℝ b x (direction j)) = fun _ => 0 := by
    funext x
    by_cases hx : x ∈ square
    · have : fderiv ℝ b x = 0 := by
        rw [(b.eventuallyEq_one_of_mem_ball (sq_sub_ball x hx)).fderiv_eq]
        exact fderiv_const_apply _
      rw [this]; simp
    · rw [u.displacement_zero x hx]; simp
  rw [hL, hR] at h
  simpa using h

lemma squareVolume_univ : squareVolume univ = 1 := by
  rw [squareVolume, Measure.restrict_apply_univ, square, Measure.volume_eq_prod,
    Measure.prod_prod]
  simp

instance : IsProbabilityMeasure squareVolume := ⟨squareVolume_univ⟩

lemma extInt_real (h : Plane → ℝ) (hi : Integrable h squareVolume) :
    extendedIntegral (fun x => (h x : EReal)) = ((∫ x, h x ∂squareVolume : ℝ) : EReal) := by
  unfold extendedIntegral
  have e1 : ∀ x, ((h x : EReal)).toENNReal = ENNReal.ofReal (h x) := fun x =>
    EReal.real_coe_toENNReal _
  have e2 : ∀ x, (-(h x : EReal)).toENNReal = ENNReal.ofReal (-h x) := fun x => by
    rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
  simp_rw [e1, e2]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, EReal.coe_sub,
    EReal.coe_ennreal_toReal hi.lintegral_lt_top.ne]
  have := EReal.coe_ennreal_toReal hi.neg.lintegral_lt_top.ne
  simp only [Pi.neg_apply] at this
  rw [this]

noncomputable def Lf (l : ℝ) (ξ : Strain) : ℝ := 8 * l ^ 3 * (ξ 0 0 + ξ 1 1) - 12 * l ^ 4

lemma setint_grad (u : Variation) (i : Fin 3) (j : Fin 2) :
    ∫ x, u.gradient x i j ∂squareVolume = 0 := by
  rw [squareVolume, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [u.gradient_zero x hx]; rfl)]
  exact grad_int_zero u i j

lemma affine_qc (l : ℝ) : MorreyQuasiconvex (fun ξ => ((Lf l ξ : ℝ) : EReal)) := by
  refine ⟨?_, ?_⟩
  · apply Continuous.borel_measurable
    apply continuous_coe_real_ereal.comp
    unfold Lf
    fun_prop
  · intro ξ u
    have hi : ∀ i j, Integrable (fun x => u.gradient x i j) squareVolume :=
      fun i j => (u.integrable_gradient i j).mono_measure Measure.restrict_le_self
    have hfun : (fun x => Lf l (ξ + u.gradient x)) = fun x =>
        (Lf l ξ + 8 * l ^ 3 * u.gradient x 0 0) + 8 * l ^ 3 * u.gradient x 1 1 := by
      funext x; simp only [Lf, Matrix.add_apply]; ring
    have hint : Integrable (fun x => Lf l (ξ + u.gradient x)) squareVolume := by
      rw [hfun]
      exact ((integrable_const _).add ((hi 0 0).const_mul _)).add ((hi 1 1).const_mul _)
    rw [extInt_real _ hint]
    apply le_of_eq
    rw [hfun]
    rw [integral_add (f := fun x => Lf l ξ + 8 * l ^ 3 * u.gradient x 0 0)
      (g := fun x => 8 * l ^ 3 * u.gradient x 1 1)
      ((integrable_const _).add ((hi 0 0).const_mul _)) ((hi 1 1).const_mul _),
      integral_add (f := fun _ => Lf l ξ) (g := fun x => 8 * l ^ 3 * u.gradient x 0 0)
      (integrable_const _) ((hi 0 0).const_mul _),
      integral_const_mul, integral_const_mul, setint_grad, setint_grad]
    simp

lemma le_env (f g : Strain → EReal) (hg : MorreyQuasiconvex g) (hle : g ≤ f) (ξ : Strain) :
    g ξ ≤ quasiconvexEnvelope f ξ :=
  le_sSup ⟨g, ⟨hg, hle⟩, rfl⟩

lemma env_le (W : BulkMatrix → EReal) (ξ : Strain) (a : Fin 3 → ℝ) :
    quasiconvexEnvelope (reduced W) ξ ≤ W (appendColumn ξ a) := by
  apply sSup_le
  rintro _ ⟨g, ⟨_, hg⟩, rfl⟩
  exact (hg ξ).trans (iInf_le _ a)

noncomputable def Wf (F : BulkMatrix) : EReal :=
  ((OMA.S_arxiv_2504_15864.frobenius F ^ 4 : ℝ) : EReal) + (((ENNReal.ofReal F.det)⁻¹ : ℝ≥0∞) : EReal)

lemma Wf_pos (F : BulkMatrix) (h : 0 < F.det) :
    Wf F = ((OMA.S_arxiv_2504_15864.frobenius F ^ 4 + F.det⁻¹ : ℝ) : EReal) := by
  rw [Wf, ← ENNReal.ofReal_inv_of_pos h, EReal.coe_ennreal_ofReal,
    max_eq_left (inv_nonneg.mpr h.le), EReal.coe_add]

lemma Wf_nonpos (F : BulkMatrix) (h : F.det ≤ 0) : Wf F = ⊤ := by
  rw [Wf, ENNReal.ofReal_of_nonpos h, ENNReal.inv_zero, EReal.coe_ennreal_top,
    EReal.coe_add_top]

lemma frob4 (F : BulkMatrix) : OMA.S_arxiv_2504_15864.frobenius F ^ 4 = (∑ j, ∑ i, F i j ^ 2) ^ 2 := by
  rw [OMA.S_arxiv_2504_15864.frobenius, show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]

lemma frob_ge (F : BulkMatrix) : F 0 0 ^ 2 + F 1 1 ^ 2 ≤ ∑ j, ∑ i, F i j ^ 2 := by
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (F 0 1), sq_nonneg (F 0 2), sq_nonneg (F 1 0), sq_nonneg (F 1 2),
    sq_nonneg (F 2 0), sq_nonneg (F 2 1), sq_nonneg (F 2 2)]

lemma app_cs (ξ : Strain) (a : Fin 3 → ℝ) (i : Fin 3) (k : Fin 2) :
    appendColumn ξ a i (Fin.castSucc k) = ξ i k := by
  simp [appendColumn]

lemma Wf_cont : Continuous Wf := by
  have h1 : Continuous fun F : BulkMatrix => OMA.S_arxiv_2504_15864.frobenius F ^ 4 := by
    unfold OMA.S_arxiv_2504_15864.frobenius; fun_prop
  have h2 : Continuous fun F : BulkMatrix => F.det := by fun_prop
  have h3 : Continuous fun F : BulkMatrix => (((ENNReal.ofReal F.det)⁻¹ : ℝ≥0∞) : EReal) :=
    continuous_coe_ennreal_ereal.comp ((continuous_inv (G := ℝ≥0∞)).comp
      (ENNReal.continuous_ofReal.comp h2))
  rw [continuous_iff_continuousAt]
  intro F
  have hp : Continuous fun F : BulkMatrix =>
      ((((OMA.S_arxiv_2504_15864.frobenius F ^ 4 : ℝ) : EReal)), (((ENNReal.ofReal F.det)⁻¹ : ℝ≥0∞) : EReal)) :=
    (continuous_coe_real_ereal.comp h1).prodMk h3
  exact (EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _))
    (Or.inl (EReal.coe_ne_bot _))).comp hp.continuousAt

end OMA.Disproof

open OMA.Disproof OMA.S_arxiv_2504_15864 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_15864.main) := by
  intro hmain
  have hadm : Admissible Wf (-8) := by
    refine ⟨Wf_cont, fun F => ⟨fun h => ?_, Wf_nonpos F⟩, 4, 1, 1, by norm_num, by norm_num,
      by norm_num, by norm_num, fun F => ?_, fun δ hδ => ⟨1 + δ⁻¹, by positivity, fun F hF => ?_⟩⟩
    · by_contra hc
      rw [Wf_pos F (lt_of_not_ge hc)] at h
      exact EReal.coe_ne_top _ h
    · rcases le_or_gt F.det 0 with h | h
      · rw [Wf_nonpos F h]; exact le_top
      · rw [Wf_pos F h, EReal.coe_le_coe_iff, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,
          Real.rpow_natCast]
        have := inv_pos.mpr h
        nlinarith
    · have h : 0 < F.det := lt_of_lt_of_le hδ hF
      rw [Wf_pos F h, EReal.coe_le_coe_iff, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,
        Real.rpow_natCast]
      have h1 : F.det⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hF
      have h2 : 0 ≤ OMA.S_arxiv_2504_15864.frobenius F ^ 4 := by positivity
      have h3 : 0 ≤ δ⁻¹ := by positivity
      nlinarith
  obtain ⟨c, hc⟩ := hmain Wf (-8) hadm
  set l : ℝ := |c| + 2 with hl
  have hl1 : 1 ≤ l := by have := abs_nonneg c; linarith
  let ξ : Strain := !![l, 0; 0, l; 0, 0]
  let a : Fin 3 → ℝ := ![0, 0, 1]
  have hF : appendColumn ξ a = !![l, 0, 0; 0, l, 0; 0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  -- lower bound for the unloaded envelope
  have hLA : (fun ξ => ((Lf l ξ : ℝ) : EReal)) ≤ reduced Wf := by
    intro η
    apply le_iInf
    intro b
    rcases le_or_gt (appendColumn η b).det 0 with h | h
    · rw [Wf_nonpos _ h]; exact le_top
    · rw [Wf_pos _ h, EReal.coe_le_coe_iff, frob4]
      have hg := frob_ge (appendColumn η b)
      have e0 : appendColumn η b 0 0 = η 0 0 := app_cs η b 0 0
      have e1 : appendColumn η b 1 1 = η 1 1 := app_cs η b 1 1
      rw [e0, e1] at hg
      have := inv_pos.mpr h
      unfold Lf
      set S := ∑ j, ∑ i, appendColumn η b i j ^ 2
      have hl0 : 0 ≤ l ^ 2 := sq_nonneg l
      nlinarith [sq_nonneg (S - 2 * l ^ 2), sq_nonneg (η 0 0 - l), sq_nonneg (η 1 1 - l),
        mul_le_mul_of_nonneg_left hg (by positivity : (0:ℝ) ≤ 4 * l ^ 2)]
  have hA := le_env _ _ (affine_qc l) hLA ξ
  have hLξ : Lf l ξ = 4 * l ^ 4 := by
    show Lf l !![l, 0; 0, l; 0, 0] = _
    simp [Lf]; ring
  rw [hLξ] at hA
  have hB := env_le (loaded Wf (-8)) ξ a
  have hdet : (!![l, 0, 0; 0, l, 0; 0, 0, 1] : BulkMatrix).det = l ^ 2 := by
    rw [Matrix.det_fin_three]; simp; ring
  have hfr : OMA.S_arxiv_2504_15864.frobenius (!![l, 0, 0; 0, l, 0; 0, 0, 1] : BulkMatrix) ^ 4
      = (2 * l ^ 2 + 1) ^ 2 := by
    rw [frob4]; simp [Fin.sum_univ_three]; ring
  have hl2 : 0 < l ^ 2 := by positivity
  rw [loaded, hF, Wf_pos _ (by rw [hdet]; exact hl2), hdet, hfr, ← EReal.coe_add] at hB
  rw [hc ξ] at hB
  have h4 : ((4 * l ^ 4 + c : ℝ) : EReal) ≤ quasiconvexEnvelope (reduced Wf) ξ + (c : EReal) := by
    rw [EReal.coe_add]; exact add_le_add_left hA _
  have h5 := h4.trans hB
  rw [EReal.coe_le_coe_iff] at h5
  have hinv : (l ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hcabs : -c ≤ |c| := neg_le_abs c
  nlinarith
