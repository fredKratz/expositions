import OMAStatements.S_arxiv_2608_14001

open MeasureTheory Filter Set OMA.S_arxiv_2608_14001
open scoped Topology BigOperators

private theorem nonzero_almost_everywhere {m : ℕ} (F : (Fin m → ℝ) → ℂ)
    (hcont : Continuous F) (a : Fin m → ℝ) (ha : F a ≠ 0)
    (hl : ∀ y : Fin m → ℝ, AnalyticOnNhd ℝ (fun t : ℝ => F (t • y + a)) univ) :
    ∀ᵐ x ∂volume, F x ≠ 0 := by
  have hline (y : Fin m → ℝ) : ∀ᵐ t : ℝ ∂volume, F (t • y + a) ≠ 0 := by
    rcases (hl y).eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with e | e
    · exact (ha (by simpa using e (show (0 : ℝ) ∈ univ from trivial))).elim
    · have he : ∀ᵐ t ∂(volume : Measure ℝ).restrict univ, F (t • y + a) ≠ 0 :=
        e.filter_mono (ae_restrict_le_codiscreteWithin MeasurableSet.univ)
      rwa [Measure.restrict_univ] at he
  have hmeas : MeasurableSet {p : (Fin m → ℝ) × ℝ | F (p.2 • p.1 + a) ≠ 0} :=
    (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet
  have hs := (Measure.ae_ae_comm (μ := volume) (ν := volume) hmeas).mp
    (Filter.Eventually.of_forall hline)
  obtain ⟨t,ht,ht0⟩ := (hs.and (volume.ae_ne (0 : ℝ))).exists
  have hh := ((Measure.quasiMeasurePreserving_smul volume (inv_ne_zero ht0)).comp
    (quasiMeasurePreserving_add_right volume (-a))).ae ht
  simpa [Function.comp_def, smul_smul, ht0] using hh

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_14001.main := by
  intro l m hl hm τ hp hτ
  let n := min m l
  let r : Fin n ↪ Fin l := Fin.castLEEmb (min_le_right _ _)
  let c : Fin n ↪ Fin m := Fin.castLEEmb (min_le_left _ _)
  let F (θ : Fin m → ℝ) := ((delayMatrix τ θ).submatrix r c).det
  let D := 1 + ∑ i, τ i
  have hD : 0 < D := by exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (hp i).le)
  have ht (i : Fin l) : τ i / D ∈ Ioc 0 1 := by
    refine ⟨div_pos (hp i) hD,(div_le_one hD).mpr ?_⟩
    have h := Finset.single_le_sum (f := τ) (fun j _ => (hp j).le) (Finset.mem_univ i)
    dsimp [D]
    linarith
  let a (j : Fin m) := (j.val : ℝ) / D
  let z (i : Fin n) : ℂ := Circle.exp (τ (r i) / D)
  have hz : Function.Injective z := by
    intro i j e
    have e' : Circle.exp (τ (r i) / D) = Circle.exp (τ (r j) / D) := Subtype.ext e
    have hπ : (1 : ℝ) - 0 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    exact r.injective (hτ ((div_left_inj' hD.ne').mp
      ((Circle.exp_injOn_Ioc hπ) (ht _) (ht _) e')))
  have heq : (delayMatrix τ a).submatrix r c = Matrix.vandermonde z := by
    ext i j
    simp only [Matrix.submatrix_apply, delayMatrix, a, Matrix.vandermonde_apply, z,
      Circle.coe_exp, ← Complex.exp_nat_mul]
    congr 1
    change ((τ (r i) * (↑(j.val) / D) : ℝ) : ℂ) * _ = _
    push_cast
    ring
  have ha : F a ≠ 0 := by
    change ((delayMatrix τ a).submatrix r c).det ≠ 0
    rw [heq]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hz
  have hcont : Continuous F := by
    simp only [F, Matrix.det_apply', Matrix.submatrix_apply, delayMatrix]
    fun_prop
  have hline (y : Fin m → ℝ) : AnalyticOnNhd ℝ (fun t : ℝ => F (t • y + a)) univ := by
    intro t _
    simp only [F, Matrix.det_apply', Matrix.submatrix_apply, delayMatrix, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    apply Finset.analyticAt_fun_sum
    intro σ _
    apply AnalyticAt.mul analyticAt_const
    apply Finset.analyticAt_fun_prod
    intro i _
    apply analyticAt_cexp.restrictScalars.comp
    apply AnalyticAt.mul _ analyticAt_const
    apply (Complex.ofRealCLM.analyticAt _).comp
    exact analyticAt_const.mul ((analyticAt_id.mul analyticAt_const).add analyticAt_const)
  filter_upwards [ae_restrict_of_ae (nonzero_almost_everywhere F hcont a ha hline)] with θ hθ
  intro _
  apply le_antisymm (le_min (Matrix.rank_le_width _) (Matrix.rank_le_height _))
  have hr := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.mpr hθ))
  simpa [hr,n] using (Matrix.rank_submatrix_le (delayMatrix τ θ) r c)
