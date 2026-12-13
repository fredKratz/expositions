import OMAStatements.S_arxiv_1909_13736

/-!
# Proof of Conjecture 1 of Bressan, Floater and Sande (arXiv:1909.13736)

For every `a < b` and `r ≥ 1`, the Kolmogorov `L²` `n`-widths `d_n = width a b r n` of `H^r(a, b)`
satisfy `|d_n ^ (-1 / r) - (n - (r - 1) / 2) * π / (b - a)| → 0` as `n → ∞`.
-/

namespace ProofArxiv190913736

open Filter MeasureTheory Metric Set Topology Complex
open scoped BigOperators ContDiff Real Matrix

/-! ## Section 1: Argument Principle and Rouche's Theorem for Entire Functions -/

private lemma hasDerivAt_finset_prod_sub_pow_mul {S : Finset ℂ} (d : ℂ → ℕ) {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g z) :
    HasDerivAt (fun w => (∏ u ∈ S, (w - u) ^ d u) * g w)
      ((∑ u ∈ S, (d u : ℂ) * (z - u) ^ (d u - 1) *
          ∏ v ∈ S.erase u, (z - v) ^ d v) * g z +
        (∏ u ∈ S, (z - u) ^ d u) * deriv g z) z := by
  classical
  have hprod : HasDerivAt (fun w => ∏ u ∈ S, (w - u) ^ d u)
      (∑ u ∈ S, ((d u : ℂ) * (z - u) ^ (d u - 1)) * ∏ v ∈ S.erase u, (z - v) ^ d v) z := by
    have h1 := HasDerivAt.finsetProd (u := S) (f := fun u w => (w - u) ^ d u)
      (f' := fun u => (d u : ℂ) * (z - u) ^ (d u - 1)) (x := z) (fun u _ => by
        simpa [Function.comp_def] using
          (hasDerivAt_pow (d u) (z - u)).comp z ((hasDerivAt_id z).sub_const u))
    have hfun : (∏ i ∈ S, fun w => (w - i) ^ d i) = fun w => ∏ u ∈ S, (w - u) ^ d u := by
      ext w; simp [Finset.prod_apply]
    rw [hfun] at h1
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1
  exact hprod.mul hg.hasDerivAt

private lemma logDeriv_prod_mul {S : Finset ℂ} (d : ℂ → ℕ) {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g z) (hgz : g z ≠ 0) (hzS : ∀ u ∈ S, z ≠ u) :
    deriv (fun w => (∏ u ∈ S, (w - u) ^ d u) * g w) z /
      ((∏ u ∈ S, (z - u) ^ d u) * g z) =
      (∑ u ∈ S, (d u : ℂ) * (z - u)⁻¹) + deriv g z / g z := by
  classical
  rw [(hasDerivAt_finset_prod_sub_pow_mul d hg).deriv]
  have hprod_ne : (∏ u ∈ S, (z - u) ^ d u) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u hu => pow_ne_zero _ (sub_ne_zero.mpr (hzS u hu))
  have hsum : (∑ u ∈ S, (d u : ℂ) * (z - u) ^ (d u - 1) *
      ∏ v ∈ S.erase u, (z - v) ^ d v) / (∏ u ∈ S, (z - u) ^ d u) =
      ∑ u ∈ S, (d u : ℂ) * (z - u)⁻¹ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hzu : z - u ≠ 0 := sub_ne_zero.mpr (hzS u hu)
    have hfac : (∏ v ∈ S, (z - v) ^ d v) = (z - u) ^ d u * ∏ v ∈ S.erase u, (z - v) ^ d v :=
      (Finset.mul_prod_erase S (fun v => (z - v) ^ d v) hu).symm
    have herase_ne : (∏ v ∈ S.erase u, (z - v) ^ d v) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v hv =>
        pow_ne_zero _ (sub_ne_zero.mpr (hzS v (Finset.mem_of_mem_erase hv)))
    rw [hfac]
    cases hd : d u with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hzu, herase_ne]
  rw [add_div, mul_div_mul_right _ _ hgz, mul_div_mul_left _ _ hprod_ne, hsum]

/-- Zero counting function in an open ball for an entire function. -/
noncomputable def zeroCountBall (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : ℕ := by
  classical
  exact ∑ᶠ u, if u ∈ ball c R then (analyticOrderAt f u).toNat else 0

private lemma circleIntegral_finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : ∀ i ∈ S, CircleIntegrable (f i) c R) :
    (∮ z in C(c, R), ∑ i ∈ S, f i z) = ∑ i ∈ S, ∮ z in C(c, R), f i z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [circleIntegral]
  | insert a s ha ih =>
    have h1 : CircleIntegrable (f a) c R := hf a (Finset.mem_insert_self a s)
    have h2 : CircleIntegrable (fun z => ∑ i ∈ s, f i z) c R := by
      have : (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, f i := by ext z; simp
      rw [this]
      exact CircleIntegrable.sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [heq, circleIntegral.integral_add h1 h2, Finset.sum_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- If an entire function `f` has no zeros on `sphere c R` (`R > 0`), then its logarithmic
derivative integrated around `C(c, R)` equals `2πi * zeroCountBall f c R`. -/
theorem argument_principle_entire {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Set.univ)
    {c : ℂ} {R : ℝ} (hR : 0 < R) (h_nz : ∀ z ∈ sphere c R, f z ≠ 0) :
    (∮ z in C(c, R), deriv f z / f z) = (2 * Real.pi * I) * (zeroCountBall f c R : ℂ) := by
  classical
  let U : Set ℂ := closedBall c (R + 1)
  have hU_sub : closedBall c R ⊆ U := closedBall_subset_closedBall (by linarith)
  have hU_open_sub : closedBall c R ⊆ ball c (R + 1) := closedBall_subset_ball (by linarith)
  have hf_U_ana : AnalyticOnNhd ℂ f U := hf.mono (Set.subset_univ U)
  have hf_U : MeromorphicOn f U := hf_U_ana.meromorphicOn
  have h_not_top_all : ∀ z : ℂ, analyticOrderAt f z ≠ ⊤ := by
    intro z htop
    have hc_sphere : c + R ∈ sphere c R := by simp [hR.le]
    have h0 : EqOn f 0 Set.univ :=
      hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z)
        (analyticOrderAt_eq_top.mp htop)
    exact h_nz _ hc_sphere (h0 (Set.mem_univ _))
  have h_not_top : ∀ u : U, meromorphicOrderAt f u ≠ ⊤ := by
    intro ⟨u, _⟩
    rw [(hf u (Set.mem_univ _)).meromorphicOrderAt_eq]
    simpa using h_not_top_all u
  have hfin : (MeromorphicOn.divisor f U).support.Finite :=
    (MeromorphicOn.divisor f U).finiteSupport (isCompact_closedBall c (R + 1))
  obtain ⟨g, hg_ana, hg_nz, hfg_codisc⟩ := hf_U.extract_zeros_poles h_not_top hfin
  let S : Finset ℂ := hfin.toFinset
  let d : ℂ → ℕ := fun u => (MeromorphicOn.divisor f U u).toNat
  have hD_nonneg : ∀ u, 0 ≤ MeromorphicOn.divisor f U u :=
    fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf_U_ana u
  have hd_cast : ∀ u, (d u : ℤ) = MeromorphicOn.divisor f U u := fun u =>
    Int.toNat_of_nonneg (hD_nonneg u)
  have hd_eq_order : ∀ u ∈ U, d u = (analyticOrderAt f u).toNat := by
    intro u hu
    have h1 := MeromorphicOn.AnalyticOnNhd.divisor_apply hf_U_ana hu
    have h2 := h_not_top_all u
    lift analyticOrderAt f u to ℕ using h2 with k hk
    simp [d, h1]
  let rhs : ℂ → ℂ := fun w => (∏ u ∈ S, (w - u) ^ d u) * g w
  have hrhs_cont : ContinuousOn rhs (ball c (R + 1)) := by
    refine ContinuousOn.mul ?_ (hg_ana.continuousOn.mono ball_subset_closedBall)
    exact continuousOn_finsetProd S fun u _ =>
      ((continuousOn_id.sub continuousOn_const).pow _)
  have h_eq_on_ball : Set.EqOn f rhs (ball c (R + 1)) := by
    have h_ev : f =ᶠ[codiscreteWithin (ball c (R + 1))] rhs := by
      filter_upwards [Filter.codiscreteWithin_mono ball_subset_closedBall hfg_codisc] with w hw
      simp only [Pi.smul_apply', smul_eq_mul] at hw
      rw [hw]
      congr 1
      have hsupp : Function.mulSupport (fun u => (fun x : ℂ => x - u) ^ MeromorphicOn.divisor f U u) ⊆ S := by
        intro u hu
        rw [Function.mem_mulSupport] at hu
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        intro hzero
        exact hu (by simp [hzero])
      rw [finprod_eq_prod_of_mulSupport_subset _ hsupp, Finset.prod_apply]
      refine Finset.prod_congr rfl fun u _ => ?_
      simp only [Pi.pow_apply, ← hd_cast u, zpow_natCast]
    intro w hw
    have h_nhds : f =ᶠ[𝓝[≠] w] rhs := by
      have hmem : {z | f z = rhs z} ∈ codiscreteWithin (ball c (R + 1)) := h_ev
      rw [mem_codiscreteWithin] at hmem
      have h1 : (ball c (R + 1) \ {z | f z = rhs z})ᶜ ∈ 𝓝[≠] w :=
        Filter.disjoint_principal_right.mp (hmem w hw)
      have h2 : ball c (R + 1) ∈ 𝓝[≠] w := nhdsWithin_le_nhds (isOpen_ball.mem_nhds hw)
      filter_upwards [h1, h2] with z hz1 hz2
      by_contra hne
      exact hz1 ⟨hz2, hne⟩
    have hf_t : Tendsto f (𝓝[≠] w) (𝓝 (f w)) :=
      (hf w (Set.mem_univ _)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hr_t : Tendsto rhs (𝓝[≠] w) (𝓝 (rhs w)) :=
      (hrhs_cont.continuousAt (isOpen_ball.mem_nhds hw)).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique hf_t (hr_t.congr' h_nhds.symm)
  have h_sphere_not_S : ∀ z ∈ sphere c R, ∀ u ∈ S, z ≠ u := by
    intro z hz u hu hzu
    subst hzu
    have h_ne0 : MeromorphicOn.divisor f U z ≠ 0 := by simpa [S] using hu
    have hzU : z ∈ U := hU_sub (sphere_subset_closedBall hz)
    have hord := hd_eq_order z hzU
    have hzero : analyticOrderAt f z = 0 :=
      (hf z (Set.mem_univ _)).analyticOrderAt_eq_zero.mpr (h_nz z hz)
    have : d z = 0 := by rw [hord, hzero]; rfl
    have : MeromorphicOn.divisor f U z = 0 := by rw [← hd_cast z, this]; rfl
    exact h_ne0 this
  have h_logderiv_eq : EqOn (fun z => deriv f z / f z)
      (fun z => (∑ u ∈ S, (d u : ℂ) * (z - u)⁻¹) + deriv g z / g z) (sphere c R) := by
    intro z hz
    dsimp only
    have hz_ball : z ∈ ball c (R + 1) := hU_open_sub (sphere_subset_closedBall hz)
    have h_ev : f =ᶠ[𝓝 z] rhs := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball c (R + 1), isOpen_ball.mem_nhds hz_ball, h_eq_on_ball⟩
    rw [h_ev.deriv_eq, h_eq_on_ball hz_ball]
    exact logDeriv_prod_mul d (hg_ana z (hU_sub (sphere_subset_closedBall hz))).differentiableAt
      (hg_nz ⟨z, hU_sub (sphere_subset_closedBall hz)⟩) (h_sphere_not_S z hz)
  rw [circleIntegral.integral_congr hR.le h_logderiv_eq]
  have hint_g : CircleIntegrable (fun z => deriv g z / g z) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine ContinuousOn.div ?_ (hg_ana.continuousOn.mono (sphere_subset_closedBall.trans hU_sub)) ?_
    · exact (hg_ana.deriv.continuousOn.mono (sphere_subset_closedBall.trans hU_sub))
    · intro z hz; exact hg_nz ⟨z, hU_sub (sphere_subset_closedBall hz)⟩
  have hint_u : ∀ u ∈ S, CircleIntegrable (fun z => (d u : ℂ) * (z - u)⁻¹) c R := by
    intro u hu
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) ?_)
    intro z hz
    exact sub_ne_zero.mpr (h_sphere_not_S z hz u hu)
  have hint_sum : CircleIntegrable (fun z => ∑ u ∈ S, (d u : ℂ) * (z - u)⁻¹) c R := by
    have : (fun z => ∑ u ∈ S, (d u : ℂ) * (z - u)⁻¹) =
        ∑ u ∈ S, fun z => (d u : ℂ) * (z - u)⁻¹ := by ext z; simp
    rw [this]
    exact CircleIntegrable.sum S hint_u
  rw [circleIntegral.integral_add hint_sum hint_g]
  have hg_zero : (∮ z in C(c, R), deriv g z / g z) = 0 := by
    refine DiffContOnCl.circleIntegral_eq_zero hR.le ?_
    have hana : AnalyticOnNhd ℂ (fun z => deriv g z / g z) (closedBall c R) := fun z hz =>
      (hg_ana.deriv z (hU_sub hz)).div (hg_ana z (hU_sub hz)) (hg_nz ⟨z, hU_sub hz⟩)
    exact ⟨hana.differentiableOn.mono ball_subset_closedBall,
      hana.continuousOn.mono (by rw [closure_ball c hR.ne'])⟩
  rw [hg_zero, add_zero, circleIntegral_finset_sum S hint_u]
  have hterm : ∀ u ∈ S, (∮ z in C(c, R), (d u : ℂ) * (z - u)⁻¹) =
      (2 * Real.pi * I) * (if u ∈ ball c R then (d u : ℂ) else 0) := by
    intro u hu
    rw [circleIntegral.integral_const_mul]
    by_cases hub : u ∈ ball c R
    · rw [if_pos hub, circleIntegral.integral_sub_inv_of_mem_ball hub]
      ring
    · rw [if_neg hub, mul_zero]
      have hu_not_cl : u ∉ closedBall c R := by
        intro hcl
        have hsp : u ∈ sphere c R := by
          rw [mem_sphere, ← le_antisymm (mem_closedBall.mp hcl) (not_lt.mp (by simpa [mem_ball] using hub))]
        exact h_sphere_not_S u hsp u hu rfl
      have hzero_inv : (∮ z in C(c, R), (z - u)⁻¹) = 0 := by
        refine DiffContOnCl.circleIntegral_eq_zero hR.le ?_
        have hana : AnalyticOnNhd ℂ (fun z => (z - u)⁻¹) (closedBall c R) := fun z hz =>
          (analyticAt_id.sub analyticAt_const).inv
            (sub_ne_zero.mpr (fun h => hu_not_cl ((by simpa using h : z = u) ▸ hz)))
        exact ⟨hana.differentiableOn.mono ball_subset_closedBall,
          hana.continuousOn.mono (by rw [closure_ball c hR.ne'])⟩
      rw [hzero_inv, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  unfold zeroCountBall
  have hsupp_ball : Function.support (fun u => if u ∈ ball c R then (analyticOrderAt f u).toNat else 0) ⊆ S := by
    intro u hu
    rw [Function.mem_support] at hu
    by_cases hub : u ∈ ball c R
    · simp only [if_pos hub] at hu
      have huU : u ∈ U := hU_sub (ball_subset_closedBall hub)
      rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
      intro hdiv0
      have hd0 : d u = 0 := by simp [d, hdiv0]
      rw [hd_eq_order u huU] at hd0
      exact hu hd0
    · simp [hub] at hu
  rw [finsum_eq_sum_of_support_subset _ hsupp_ball, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hub : u ∈ ball c R
  · rw [if_pos hub, if_pos hub, hd_eq_order u (hU_sub (ball_subset_closedBall hub))]
  · rw [if_neg hub, if_neg hub, Nat.cast_zero]

/-- Rouche's Theorem for entire functions: if `‖f z - g z‖ < ‖g z‖` on `sphere c R` (`R > 0`),
then `f` and `g` have the same number of zeros (counted with multiplicity) in `ball c R`. -/
theorem rouche_entire {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Set.univ)
    (hg : AnalyticOnNhd ℂ g Set.univ) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (h_dom : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖g z‖) :
    zeroCountBall f c R = zeroCountBall g c R := by
  have hg_nz : ∀ z ∈ sphere c R, g z ≠ 0 := by
    intro z hz hgz
    have h1 := h_dom z hz
    rw [hgz, norm_zero] at h1
    exact absurd h1 (not_lt_of_ge (norm_nonneg _))
  have hf_nz : ∀ z ∈ sphere c R, f z ≠ 0 := by
    intro z hz hfz
    have h1 := h_dom z hz
    rw [hfz, zero_sub, norm_neg] at h1
    exact lt_irrefl _ h1
  have h1 := argument_principle_entire hf hR hf_nz
  have h2 := argument_principle_entire hg hR hg_nz
  have h_slit : ∀ z ∈ sphere c R, f z / g z ∈ Complex.slitPlane := by
    intro z hz
    rw [Complex.mem_slitPlane_iff]
    left
    have hlt : ‖f z / g z - 1‖ < 1 := by
      rw [div_sub_one (hg_nz z hz), norm_div]
      exact (div_lt_one (norm_pos_iff.mpr (hg_nz z hz))).mpr (h_dom z hz)
    have hre : |(f z / g z - 1).re| ≤ ‖f z / g z - 1‖ := Complex.abs_re_le_norm _
    have hre1 : (f z / g z - 1).re = (f z / g z).re - 1 := by simp
    linarith [neg_abs_le (f z / g z - 1).re]
  have h_diff_zero : (∮ z in C(c, R), (deriv f z / f z - deriv g z / g z)) = 0 := by
    let F : ℝ → ℂ := fun θ => Complex.log (f (circleMap c R θ) / g (circleMap c R θ))
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (deriv (circleMap c R) θ *
          (deriv f (circleMap c R θ) / f (circleMap c R θ) -
           deriv g (circleMap c R θ) / g (circleMap c R θ))) θ := by
      intro θ _
      have hz : circleMap c R θ ∈ sphere c R := circleMap_mem_sphere c hR.le θ
      have hfz : f (circleMap c R θ) ≠ 0 := hf_nz _ hz
      have hgz : g (circleMap c R θ) ≠ 0 := hg_nz _ hz
      have hcm : HasDerivAt (circleMap c R) (deriv (circleMap c R) θ) θ := by
        rw [deriv_circleMap]
        exact hasDerivAt_circleMap c R θ
      have hfθ : HasDerivAt (fun t => f (circleMap c R t))
          (deriv f (circleMap c R θ) * deriv (circleMap c R) θ) θ :=
        (hf _ (Set.mem_univ _)).differentiableAt.hasDerivAt.comp θ hcm
      have hgθ : HasDerivAt (fun t => g (circleMap c R t))
          (deriv g (circleMap c R θ) * deriv (circleMap c R) θ) θ :=
        (hg _ (Set.mem_univ _)).differentiableAt.hasDerivAt.comp θ hcm
      have hqθ := hfθ.div hgθ hgz
      have hcomp := (Complex.hasDerivAt_log (h_slit _ hz)).comp θ hqθ
      have heq_d :
          (f (circleMap c R θ) / g (circleMap c R θ))⁻¹ *
            ((deriv f (circleMap c R θ) * deriv (circleMap c R) θ * g (circleMap c R θ) -
              f (circleMap c R θ) * (deriv g (circleMap c R θ) * deriv (circleMap c R) θ)) /
              g (circleMap c R θ) ^ 2) =
          deriv (circleMap c R) θ *
            (deriv f (circleMap c R θ) / f (circleMap c R θ) -
             deriv g (circleMap c R θ) / g (circleMap c R θ)) := by
        field_simp [hfz, hgz]
      rw [← heq_d]
      exact hcomp
    have hcont : Continuous (fun θ => deriv (circleMap c R) θ *
        (deriv f (circleMap c R θ) / f (circleMap c R θ) -
         deriv g (circleMap c R θ) / g (circleMap c R θ))) := by
      have hcm_cont : Continuous (circleMap c R) := continuous_circleMap c R
      have hd_cont : Continuous (deriv (circleMap c R)) := by
        have : deriv (circleMap c R) = fun θ => circleMap 0 R θ * I := by
          ext θ; exact deriv_circleMap c R θ
        rw [this]
        exact (continuous_circleMap 0 R).mul continuous_const
      refine hd_cont.mul (Continuous.sub ?_ ?_)
      · exact (hf.deriv.continuousOn.comp_continuous hcm_cont (fun _ => Set.mem_univ _)).div
          (hf.continuousOn.comp_continuous hcm_cont (fun _ => Set.mem_univ _))
          (fun θ => hf_nz _ (circleMap_mem_sphere c hR.le θ))
      · exact (hg.deriv.continuousOn.comp_continuous hcm_cont (fun _ => Set.mem_univ _)).div
          (hg.continuousOn.comp_continuous hcm_cont (fun _ => Set.mem_univ _))
          (fun θ => hg_nz _ (circleMap_mem_sphere c hR.le θ))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 (2 * Real.pi))
    have hcm2pi : circleMap c R (2 * Real.pi) = circleMap c R 0 := by
      simp [circleMap, Complex.exp_two_pi_mul_I]
    have hper : F (2 * Real.pi) = F 0 := by simp [F, hcm2pi]
    rw [hper, sub_self] at hftc
    simpa [circleIntegral, smul_eq_mul] using hftc
  have hint_f : CircleIntegrable (fun z => deriv f z / f z) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    exact (hf.deriv.continuousOn.mono (Set.subset_univ _)).div
      (hf.continuousOn.mono (Set.subset_univ _)) hf_nz
  have hint_g : CircleIntegrable (fun z => deriv g z / g z) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    exact (hg.deriv.continuousOn.mono (Set.subset_univ _)).div
      (hg.continuousOn.mono (Set.subset_univ _)) hg_nz
  rw [circleIntegral.integral_sub hint_f hint_g, h1, h2] at h_diff_zero
  have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have h_eq_c : (zeroCountBall f c R : ℂ) = (zeroCountBall g c R : ℂ) := by
    have : (2 * (Real.pi : ℂ) * I) * ((zeroCountBall f c R : ℂ) - (zeroCountBall g c R : ℂ)) = 0 := by
      linear_combination h_diff_zero
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2piI)
  exact Nat.cast_injective h_eq_c

/-! ## Section 2: Characteristic Determinant `Delta r` and Model Function `Fmodel r` -/

/-- The `2r`-th roots of `(-1)^r`, ordered counter-clockwise starting at `zeta r 0 = I`. -/
noncomputable def zeta (r j : ℕ) : ℂ :=
  Complex.exp (I * (Real.pi : ℂ) * ((r : ℂ) + 2 * (j : ℂ)) / (2 * (r : ℂ)))

/-- Primitive rotation by `π / r`. -/
noncomputable def xiRot (r : ℕ) : ℂ :=
  Complex.exp (I * (Real.pi : ℂ) / (r : ℂ))

lemma zeta_norm (r j : ℕ) : ‖zeta r j‖ = 1 := by
  unfold zeta
  have h : I * (Real.pi : ℂ) * ((r : ℂ) + 2 * (j : ℂ)) / (2 * (r : ℂ)) =
      (((Real.pi * ((r : ℝ) + 2 * (j : ℝ)) / (2 * (r : ℝ)) : ℝ) : ℂ)) * I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma zeta_ne_zero (r j : ℕ) : zeta r j ≠ 0 :=
  Complex.exp_ne_zero _

lemma zeta_zero {r : ℕ} (hr : 1 ≤ r) : zeta r 0 = I := by
  unfold zeta
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : I * (Real.pi : ℂ) * ((r : ℂ) + 2 * ((0 : ℕ) : ℂ)) / (2 * (r : ℂ)) = (Real.pi : ℂ) / 2 * I := by
    simp only [Nat.cast_zero, mul_zero, add_zero]
    field_simp [hr0]
  rw [h, Complex.exp_pi_div_two_mul_I]

lemma zeta_succ {r : ℕ} (hr : 1 ≤ r) (j : ℕ) : zeta r (j + 1) = xiRot r * zeta r j := by
  unfold zeta xiRot
  rw [← Complex.exp_add]
  congr 1
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hr0]
  ring

lemma zeta_add {r : ℕ} (hr : 1 ≤ r) (j k : ℕ) : zeta r (j + k) = xiRot r ^ k * zeta r j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, zeta_succ hr, ih, pow_succ]
    ring

lemma xiRot_pow_r {r : ℕ} (hr : 1 ≤ r) : xiRot r ^ r = -1 := by
  unfold xiRot
  rw [← Complex.exp_nat_mul]
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : (r : ℂ) * (I * (Real.pi : ℂ) / (r : ℂ)) = (Real.pi : ℂ) * I := by
    field_simp [hr0]
  rw [h, Complex.exp_pi_mul_I]

lemma zeta_add_r {r : ℕ} (hr : 1 ≤ r) (j : ℕ) : zeta r (j + r) = -zeta r j := by
  rw [zeta_add hr, xiRot_pow_r hr, neg_one_mul]

lemma zeta_add_two_r {r : ℕ} (hr : 1 ≤ r) (j : ℕ) : zeta r (j + 2 * r) = zeta r j := by
  rw [show j + 2 * r = (j + r) + r by omega, zeta_add_r hr, zeta_add_r hr, neg_neg]

lemma zeta_pow_two_r {r : ℕ} (hr : 1 ≤ r) (j : ℕ) : zeta r j ^ (2 * r) = (-1 : ℂ) ^ r := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : ((2 * r : ℕ) : ℂ) * (I * (Real.pi : ℂ) * ((r : ℂ) + 2 * (j : ℂ)) / (2 * (r : ℂ))) =
      ((r : ℂ) * ((Real.pi : ℂ) * I)) + (j : ℂ) * (2 * (Real.pi : ℂ) * I) := by
    push_cast
    field_simp [hr0]
  rw [h, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I, Complex.exp_nat_mul,
    Complex.exp_two_pi_mul_I, one_pow, mul_one]

lemma zeta_injOn {r : ℕ} (hr : 1 ≤ r) :
    Function.Injective (fun j : Fin (2 * r) => zeta r j.val) := by
  intro a b hab
  unfold zeta at hab
  rw [Complex.exp_eq_exp_iff_exists_int] at hab
  obtain ⟨k, hk⟩ := hab
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmul : ((a.val : ℂ) - (b.val : ℂ)) = (k : ℂ) * (2 * (r : ℂ)) := by
    have h1 : I * (Real.pi : ℂ) * ((r : ℂ) + 2 * (a.val : ℂ)) / (2 * (r : ℂ)) -
        I * (Real.pi : ℂ) * ((r : ℂ) + 2 * (b.val : ℂ)) / (2 * (r : ℂ)) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * I) := sub_eq_of_eq_add' hk
    have h2 : I * (Real.pi : ℂ) * ((a.val : ℂ) - (b.val : ℂ)) / (r : ℂ) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * I) := by
      convert h1 using 1
      field_simp [hr0]
      ring
    have h3 : (I * (Real.pi : ℂ)) * (((a.val : ℂ) - (b.val : ℂ)) - (k : ℂ) * (2 * (r : ℂ))) = 0 := by
      have h2' := congrArg (fun x => x * (r : ℂ)) h2
      rw [div_mul_cancel₀ _ hr0] at h2'
      linear_combination h2'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (mul_ne_zero I_ne_zero hpi))
  have hint : (a.val : ℤ) - (b.val : ℤ) = k * (2 * (r : ℤ)) := by
    exact_mod_cast hmul
  have hab_lt : -(2 * (r : ℤ)) < (a.val : ℤ) - (b.val : ℤ) ∧
      (a.val : ℤ) - (b.val : ℤ) < 2 * (r : ℤ) := by omega
  have hk0 : k = 0 := by nlinarith
  rw [hk0] at hint
  ext
  omega

/-- The `2r × 2r` boundary condition matrix for `(-1)^r u^(2r) = w^(2r) u` with natural BCs. -/
noncomputable def Nmat (r : ℕ) (w : ℂ) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
  fun row col =>
    let z := zeta r col.val
    if row.val < r then z ^ (r + row.val)
    else z ^ row.val * Complex.exp (w * z)

/-- The characteristic determinant `Δ_r(w) = det Nmat(r, w)`. -/
noncomputable def Delta (r : ℕ) (w : ℂ) : ℂ := (Nmat r w).det

lemma analyticOnNhd_Delta (r : ℕ) : AnalyticOnNhd ℂ (Delta r) Set.univ := by
  intro w _
  unfold Delta
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine Finset.analyticAt_fun_sum Finset.univ fun σ _ => ?_
  refine AnalyticAt.mul analyticAt_const ?_
  refine Finset.analyticAt_fun_prod Finset.univ fun i _ => ?_
  dsimp [Nmat]
  split_ifs
  · exact analyticAt_const
  · exact analyticAt_const.mul ((analyticAt_id.mul analyticAt_const).cexp)

/-- Single factor of the asymptotic model function `F_r(w)`. -/
noncomputable def Ffactor (r : ℕ) (k : Fin r) (w : ℂ) : ℂ :=
  Complex.exp (w * zeta r k.val) + (-1 : ℂ) ^ r * Complex.exp (-w * zeta r k.val)

/-- Asymptotic model function `F_r(w) = ∏_{k < r} (exp(w ζ_k) + (-1)^r exp(-w ζ_k))`. -/
noncomputable def Fmodel (r : ℕ) (w : ℂ) : ℂ :=
  ∏ k : Fin r, Ffactor r k w

lemma analyticOnNhd_Ffactor (r : ℕ) (k : Fin r) : AnalyticOnNhd ℂ (Ffactor r k) Set.univ := by
  intro w _
  unfold Ffactor
  exact ((analyticAt_id.mul analyticAt_const).cexp).add
    (analyticAt_const.mul (((analyticAt_id.neg).mul analyticAt_const).cexp))

lemma analyticOnNhd_Fmodel (r : ℕ) : AnalyticOnNhd ℂ (Fmodel r) Set.univ := by
  intro w _
  unfold Fmodel
  exact Finset.analyticAt_fun_prod Finset.univ fun k _ => analyticOnNhd_Ffactor r k w (Set.mem_univ _)

/-- Characterization of zeros of `Ffactor r k`. -/
lemma Ffactor_eq_zero_iff {r : ℕ} (k : Fin r) (w : ℂ) :
    Ffactor r k w = 0 ↔
      ∃ m : ℤ, w * zeta r k.val = I * (Real.pi : ℂ) * ((m : ℂ) + ((r : ℂ) - 1) / 2) := by
  unfold Ffactor
  have h1 : Complex.exp (w * zeta r k.val) + (-1 : ℂ) ^ r * Complex.exp (-w * zeta r k.val) = 0 ↔
      Complex.exp (2 * (w * zeta r k.val)) = (-1 : ℂ) ^ (r - 1) := by
    have hmul : Complex.exp (-w * zeta r k.val) ≠ 0 := Complex.exp_ne_zero _
    constructor
    · intro h
      have h2 : Complex.exp (w * zeta r k.val) = -((-1 : ℂ) ^ r * Complex.exp (-w * zeta r k.val)) :=
        eq_neg_of_add_eq_zero_left h
      have h3 : Complex.exp (w * zeta r k.val) / Complex.exp (-w * zeta r k.val) = -((-1 : ℂ) ^ r) := by
        rw [h2, neg_div, mul_div_cancel_right₀ _ hmul]
      rw [← Complex.exp_sub] at h3
      have hsub : w * zeta r k.val - -w * zeta r k.val = 2 * (w * zeta r k.val) := by ring
      rw [hsub] at h3
      rw [h3]
      cases r with
      | zero => exact Fin.elim0 k
      | succ r' => simp [pow_succ]
    · intro h
      have h3 : Complex.exp (w * zeta r k.val) = (-1 : ℂ) ^ (r - 1) * Complex.exp (-w * zeta r k.val) := by
        have h4 : Complex.exp (2 * (w * zeta r k.val)) * Complex.exp (-w * zeta r k.val) =
            Complex.exp (w * zeta r k.val) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [← h4, h]
      rw [h3]
      cases r with
      | zero => exact Fin.elim0 k
      | succ r' =>
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
  rw [h1]
  have hpow : (-1 : ℂ) ^ (r - 1) = Complex.exp (I * (Real.pi : ℂ) * ((r - 1 : ℕ) : ℂ)) := by
    rw [show I * (Real.pi : ℂ) * ((r - 1 : ℕ) : ℂ) = ((r - 1 : ℕ) : ℂ) * ((Real.pi : ℂ) * I) by ring,
      Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rw [hpow, Complex.exp_eq_exp_iff_exists_int]
  have hr1 : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by
    cases r with
    | zero => exact Fin.elim0 k
    | succ r' => push_cast; ring
  rw [hr1]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    linear_combination hm / 2
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    linear_combination 2 * hm

/-- Every zero of `Ffactor r k` is simple (order 1). -/
lemma analyticOrderAt_Ffactor_eq_one {r : ℕ} (k : Fin r) {w : ℂ} (hw : Ffactor r k w = 0) :
    analyticOrderAt (Ffactor r k) w = 1 := by
  have hd : HasDerivAt (Ffactor r k)
      (zeta r k.val * Complex.exp (w * zeta r k.val) -
        (-1 : ℂ) ^ r * zeta r k.val * Complex.exp (-w * zeta r k.val)) w := by
    have h1 := ((hasDerivAt_id' w).mul_const (zeta r k.val)).cexp
    have h2 := (((hasDerivAt_id' w).neg).mul_const (zeta r k.val)).cexp.const_mul ((-1 : ℂ) ^ r)
    exact (h1.add h2).congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hd_ne : deriv (Ffactor r k) w ≠ 0 := by
    rw [hd.deriv]
    have h2 : (-1 : ℂ) ^ r * Complex.exp (-w * zeta r k.val) = -Complex.exp (w * zeta r k.val) :=
      eq_neg_of_add_eq_zero_right hw
    have h3 : zeta r k.val * Complex.exp (w * zeta r k.val) -
        (-1 : ℂ) ^ r * zeta r k.val * Complex.exp (-w * zeta r k.val) =
        2 * zeta r k.val * Complex.exp (w * zeta r k.val) := by
      have : (-1 : ℂ) ^ r * zeta r k.val * Complex.exp (-w * zeta r k.val) =
          zeta r k.val * ((-1 : ℂ) ^ r * Complex.exp (-w * zeta r k.val)) := by ring
      rw [this, h2]; ring
    rw [h3]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (zeta_ne_zero r k.val)) (Complex.exp_ne_zero _)
  exact (analyticOnNhd_Ffactor r k w (Set.mem_univ _)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    hw hd_ne

private lemma analyticOrderAt_finset_fun_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {u : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) u) :
    analyticOrderAt (fun w => ∏ i ∈ s, f i w) u = ∑ i ∈ s, analyticOrderAt (f i) u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [analyticOrderAt_eq_zero]
  | insert a s ha ih =>
    have hfa : AnalyticAt ℂ (f a) u := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, AnalyticAt ℂ (f i) u := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod : AnalyticAt ℂ (fun w => ∏ i ∈ s, f i w) u := Finset.analyticAt_fun_prod s hfs
    have hfun : (fun w => ∏ i ∈ insert a s, f i w) = f a * (fun w => ∏ i ∈ s, f i w) := by
      ext w; simp [Finset.prod_insert ha]
    rw [hfun, analyticOrderAt_mul hfa hprod, ih hfs, Finset.sum_insert ha]

/-- Additivity of `zeroCountBall` for finite products of nowhere-identically-zero entire functions. -/
lemma zeroCountBall_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) Set.univ)
    (hne : ∀ i ∈ s, ∃ z, f i z ≠ 0) (c : ℂ) (R : ℝ) :
    zeroCountBall (fun w => ∏ i ∈ s, f i w) c R = ∑ i ∈ s, zeroCountBall (f i) c R := by
  classical
  have hnt : ∀ i ∈ s, ∀ u : ℂ, analyticOrderAt (f i) u ≠ ⊤ := by
    intro i hi u htop
    obtain ⟨z, hz⟩ := hne i hi
    have h0 := (hf i hi).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ u) (analyticOrderAt_eq_top.mp htop)
    exact hz (h0 (Set.mem_univ z))
  have hfin : ∀ i ∈ s, (Function.support fun u =>
      if u ∈ ball c R then (analyticOrderAt (f i) u).toNat else 0).Finite := by
    intro i hi
    have hU := (hf i hi).mono (Set.subset_univ (closedBall c (|R| + 1)))
    have hdiv_fin := (MeromorphicOn.divisor (f i) (closedBall c (|R| + 1))).finiteSupport
      (isCompact_closedBall c (|R| + 1))
    refine hdiv_fin.subset fun u hu => ?_
    rw [Function.mem_support] at hu ⊢
    by_cases hub : u ∈ ball c R
    · simp only [if_pos hub] at hu
      have hucl : u ∈ closedBall c (|R| + 1) := by
        rw [mem_closedBall]; rw [mem_ball] at hub; linarith [le_abs_self R]
      have h1 := MeromorphicOn.AnalyticOnNhd.divisor_apply hU hucl
      have h2 := hnt i hi u
      lift analyticOrderAt (f i) u to ℕ using h2 with k hk
      simp only [ENat.toNat_natCast] at hu
      rw [h1]
      simpa using hu
    · simp [hub] at hu
  unfold zeroCountBall
  have hpt : ∀ u : ℂ,
      (if u ∈ ball c R then (analyticOrderAt (fun w => ∏ i ∈ s, f i w) u).toNat else 0) =
      ∑ i ∈ s, if u ∈ ball c R then (analyticOrderAt (f i) u).toNat else 0 := by
    intro u
    by_cases hub : u ∈ ball c R
    · simp only [if_pos hub]
      have hprod_ord : analyticOrderAt (fun w => ∏ i ∈ s, f i w) u =
          ∑ i ∈ s, analyticOrderAt (f i) u :=
        analyticOrderAt_finset_fun_prod s (fun i hi => hf i hi u (Set.mem_univ _))
      rw [hprod_ord, ENat.toNat_sum (fun i hi => hnt i hi u)]
    · simp [hub]
  simp_rw [hpt]
  exact finsum_sum_comm s (fun u i => if u ∈ ball c R then (analyticOrderAt (f i) u).toNat else 0) hfin

/-- Exact zero count of `Ffactor r k` in `ball 0 ((M + r/2) * π)` is `2 * M + r`. -/
lemma zeroCountBall_Ffactor_origin {r : ℕ} (hr : 1 ≤ r) (k : Fin r) (M : ℕ) :
    zeroCountBall (Ffactor r k) 0 (((M : ℝ) + (r : ℝ) / 2) * Real.pi) = 2 * M + r := by
  classical
  let R : ℝ := ((M : ℝ) + (r : ℝ) / 2) * Real.pi
  let rootOf : ℤ → ℂ := fun m =>
    (I * (Real.pi : ℂ) * ((m : ℂ) + ((r : ℂ) - 1) / 2)) / zeta r k.val
  let Iset : Finset ℤ := Finset.Icc (-(M : ℤ) - (r : ℤ) + 1) (M : ℤ)
  have hcard : Iset.card = 2 * M + r := by
    have h1 : (-(M : ℤ) - (r : ℤ) + 1) ≤ (M : ℤ) := by omega
    rw [Int.card_Icc]
    omega
  have hroot_inj : Function.Injective rootOf := by
    intro m₁ m₂ h
    unfold rootOf at h
    have h1 := congrArg (· * zeta r k.val) h
    rw [div_mul_cancel₀ _ (zeta_ne_zero r k.val), div_mul_cancel₀ _ (zeta_ne_zero r k.val)] at h1
    have hpi : I * (Real.pi : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have h2 : ((m₁ : ℂ) + ((r : ℂ) - 1) / 2) = ((m₂ : ℂ) + ((r : ℂ) - 1) / 2) :=
      mul_left_cancel₀ hpi h1
    exact_mod_cast add_right_cancel h2
  have hroot_norm : ∀ m : ℤ, ‖rootOf m‖ = |(m : ℝ) + ((r : ℝ) - 1) / 2| * Real.pi := by
    intro m
    unfold rootOf
    rw [norm_div, zeta_norm, div_one, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hcast : ((m : ℂ) + ((r : ℂ) - 1) / 2) = (((m : ℝ) + ((r : ℝ) - 1) / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  have hsupp : Function.support (fun u => if u ∈ ball (0 : ℂ) R then (analyticOrderAt (Ffactor r k) u).toNat else 0) =
      (Iset.image rootOf : Set ℂ) := by
    ext u
    simp only [Function.mem_support, Finset.mem_coe, Finset.mem_image]
    constructor
    · intro hu
      by_cases hub : u ∈ ball (0 : ℂ) R
      · simp only [if_pos hub] at hu
        have hzero : Ffactor r k u = 0 := by
          by_contra hne
          have ho := (analyticOnNhd_Ffactor r k u (Set.mem_univ _)).analyticOrderAt_eq_zero.mpr hne
          rw [ho] at hu; exact hu rfl
        obtain ⟨m, hm⟩ := (Ffactor_eq_zero_iff k u).mp hzero
        have hu_eq : u = rootOf m := by
          unfold rootOf; exact eq_div_of_mul_eq (zeta_ne_zero r k.val) hm
        refine ⟨m, ?_, hu_eq.symm⟩
        rw [mem_ball, dist_zero_right, hu_eq, hroot_norm] at hub
        have hlt : |(m : ℝ) + ((r : ℝ) - 1) / 2| < (M : ℝ) + (r : ℝ) / 2 :=
          lt_of_mul_lt_mul_right hub Real.pi_pos.le
        rw [abs_lt] at hlt
        rw [Finset.mem_Icc]
        have hlo : (-(M : ℤ) - (r : ℤ) : ℝ) < (m : ℝ) - 1 / 2 := by push_cast; linarith
        have hhi : (m : ℝ) < (M : ℝ) + 1 / 2 := by linarith
        constructor
        · have : (-(M : ℤ) - (r : ℤ) : ℤ) < m := by
            by_contra hle; push Not at hle
            have : (m : ℝ) ≤ (-(M : ℤ) - (r : ℤ) : ℤ) := Int.cast_le.mpr hle
            push_cast at this; linarith
          omega
        · by_contra hgt; push Not at hgt
          have : ((M : ℤ) + 1 : ℤ) ≤ m := by omega
          have : ((M : ℤ) + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
          push_cast at this; linarith
      · simp [hub] at hu
    · rintro ⟨m, hm, rfl⟩
      rw [Finset.mem_Icc] at hm
      have hzero : Ffactor r k (rootOf m) = 0 := by
        rw [Ffactor_eq_zero_iff]
        refine ⟨m, ?_⟩
        unfold rootOf
        exact div_mul_cancel₀ _ (zeta_ne_zero r k.val)
      have hord : analyticOrderAt (Ffactor r k) (rootOf m) = 1 :=
        analyticOrderAt_Ffactor_eq_one k hzero
      have hmem : rootOf m ∈ ball (0 : ℂ) R := by
        rw [mem_ball, dist_zero_right, hroot_norm]
        refine mul_lt_mul_of_pos_right ?_ Real.pi_pos
        rw [abs_lt]
        have h1 : (-(M : ℤ) - (r : ℤ) + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
        have h2 : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm.2
        push_cast at h1
        constructor <;> linarith
      rw [if_pos hmem, hord]
      decide
  unfold zeroCountBall
  rw [finsum_eq_sum_of_support_subset _ (le_of_eq hsupp)]
  have h1 : ∀ u ∈ Iset.image rootOf,
      (if u ∈ ball (0 : ℂ) R then (analyticOrderAt (Ffactor r k) u).toNat else 0) = 1 := by
    intro u hu
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
    rw [Finset.mem_Icc] at hm
    have hzero : Ffactor r k (rootOf m) = 0 := by
      rw [Ffactor_eq_zero_iff]
      exact ⟨m, div_mul_cancel₀ _ (zeta_ne_zero r k.val)⟩
    have hmem : rootOf m ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_zero_right, hroot_norm]
      refine mul_lt_mul_of_pos_right ?_ Real.pi_pos
      rw [abs_lt]
      have h1 : (-(M : ℤ) - (r : ℤ) + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
      have h2 : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm.2
      push_cast at h1
      constructor <;> linarith
    rw [if_pos hmem, analyticOrderAt_Ffactor_eq_one k hzero]
    rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_image_of_injective _ hroot_inj, hcard]

/-- Exact zero count of `Fmodel r` in `ball 0 ((M + r/2) * π)` is `r^2 + 2 * r * M`. -/
lemma zeroCountBall_Fmodel_origin {r : ℕ} (hr : 1 ≤ r) (M : ℕ) :
    zeroCountBall (Fmodel r) 0 (((M : ℝ) + (r : ℝ) / 2) * Real.pi) = r ^ 2 + 2 * r * M := by
  have hne : ∀ k ∈ (Finset.univ : Finset (Fin r)), ∃ z, Ffactor r k z ≠ 0 := by
    intro k _
    refine ⟨((Real.pi : ℂ) / 4) / zeta r k.val, ?_⟩
    intro h0
    rw [Ffactor_eq_zero_iff] at h0
    obtain ⟨m, hm⟩ := h0
    rw [div_mul_cancel₀ _ (zeta_ne_zero r k.val)] at hm
    have hre := congrArg Complex.re hm
    simp at hre
  unfold Fmodel
  rw [zeroCountBall_finset_prod Finset.univ (fun k _ => analyticOnNhd_Ffactor r k) hne]
  simp_rw [zeroCountBall_Ffactor_origin hr _ M]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-! ### Section 2B: Small-Disk Model Count, Rotational Symmetry, and Exact Order `r^2` at `0` -/

lemma sin_pi_div_two_mul_pos {r : ℕ} (hr : 1 ≤ r) :
    0 < Real.sin (Real.pi / (2 * (r : ℝ))) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h2 : Real.pi / (2 * (r : ℝ)) ≤ Real.pi / 2 := by
    apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
    linarith
  linarith [Real.pi_pos]

lemma sin_mul_pi_div_ge {r k : ℕ} (hr : 1 ≤ r) (hk1 : 1 ≤ k) (hkr : k < r) :
    Real.sin (Real.pi / (2 * (r : ℝ))) ≤ Real.sin ((k : ℝ) * Real.pi / (r : ℝ)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hkr' : (k : ℝ) ≤ (r : ℝ) - 1 := by
    have : k + 1 ≤ r := hkr
    have : (k : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast this
    linarith
  have hlo : Real.pi / (2 * (r : ℝ)) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor
    · linarith [div_pos Real.pi_pos (show (0 : ℝ) < 2 * (r : ℝ) by positivity), Real.pi_pos]
    · have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      linarith
  by_cases hhalf : (k : ℝ) * Real.pi / (r : ℝ) ≤ Real.pi / 2
  · refine Real.sin_le_sin_of_le_of_le_pi_div_two hlo.1 hhalf ?_
    rw [div_le_div_iff₀ (by positivity) hrpos]
    nlinarith [mul_pos Real.pi_pos hrpos]
  · push Not at hhalf
    have hsym : Real.sin ((k : ℝ) * Real.pi / (r : ℝ)) =
        Real.sin (Real.pi - (k : ℝ) * Real.pi / (r : ℝ)) := (Real.sin_pi_sub _).symm
    rw [hsym]
    refine Real.sin_le_sin_of_le_of_le_pi_div_two hlo.1 (by linarith) ?_
    have hdiff : Real.pi - (k : ℝ) * Real.pi / (r : ℝ) = ((r : ℝ) - (k : ℝ)) * Real.pi / (r : ℝ) := by
      field_simp [hrpos.ne']
    rw [hdiff, div_le_div_iff₀ (by positivity) hrpos]
    nlinarith [mul_pos Real.pi_pos hrpos]

/-- Exact zero count of `Fmodel r` in `ball ((M + (r - 1)/2) * π) ε` is `1` for small `ε` and large `M`. -/
lemma zeroCountBall_Fmodel_small {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < Real.pi / 4)
    {M : ℕ} (hM : ε < ((M : ℝ) + ((r : ℝ) - 1) / 2) * Real.pi * Real.sin (Real.pi / (2 * (r : ℝ)))) :
    zeroCountBall (Fmodel r) ((((M : ℝ) + ((r : ℝ) - 1) / 2) * Real.pi : ℝ) : ℂ) ε = 1 := by
  classical
  let cR : ℝ := ((M : ℝ) + ((r : ℝ) - 1) / 2) * Real.pi
  let c : ℂ := (cR : ℂ)
  have hcR_pos : 0 < cR := by
    have hsin := sin_pi_div_two_mul_pos hr
    have hM' : ε < cR * Real.sin (Real.pi / (2 * (r : ℝ))) := hM
    nlinarith
  have hne : ∀ k ∈ (Finset.univ : Finset (Fin r)), ∃ z, Ffactor r k z ≠ 0 := by
    intro k _
    refine ⟨((Real.pi : ℂ) / 4) / zeta r k.val, ?_⟩
    intro h0
    rw [Ffactor_eq_zero_iff] at h0
    obtain ⟨m, hm⟩ := h0
    rw [div_mul_cancel₀ _ (zeta_ne_zero r k.val)] at hm
    have hre := congrArg Complex.re hm
    simp at hre
  unfold Fmodel
  rw [zeroCountBall_finset_prod Finset.univ (fun k _ => analyticOnNhd_Ffactor r k) hne]
  let k0 : Fin r := ⟨0, by omega⟩
  rw [Finset.sum_eq_single k0]
  · -- k = 0: unique zero at c itself, of order 1
    have hzero_c : Ffactor r k0 c = 0 := by
      rw [Ffactor_eq_zero_iff]
      refine ⟨(M : ℤ), ?_⟩
      change (cR : ℂ) * zeta r 0 = _
      rw [zeta_zero hr]
      simp only [cR]
      push_cast
      ring
    have hsupp : Function.support
        (fun u => if u ∈ ball c ε then (analyticOrderAt (Ffactor r k0) u).toNat else 0) = {c} := by
      ext u
      simp only [Function.mem_support, Set.mem_singleton_iff]
      constructor
      · intro hu
        by_cases hub : u ∈ ball c ε
        · simp only [if_pos hub] at hu
          have hzu : Ffactor r k0 u = 0 := by
            by_contra hne0
            have ho := (analyticOnNhd_Ffactor r k0 u (Set.mem_univ _)).analyticOrderAt_eq_zero.mpr hne0
            rw [ho] at hu; exact hu rfl
          obtain ⟨m, hm⟩ := (Ffactor_eq_zero_iff k0 u).mp hzu
          change u * zeta r 0 = _ at hm
          rw [zeta_zero hr] at hm
          have hu_eq : u = ((((m : ℝ) + ((r : ℝ) - 1) / 2) * Real.pi : ℝ) : ℂ) := by
            have h1 := congrArg (· * (-I)) hm
            have h2 : u * I * (-I) = u := by ring_nf; simp
            rw [h2] at h1
            rw [h1]
            push_cast
            ring_nf
            simp
            ring
          rw [mem_ball, dist_eq_norm, hu_eq] at hub
          have hsub : ((((m : ℝ) + ((r : ℝ) - 1) / 2) * Real.pi : ℝ) : ℂ) - c =
              ((((m : ℝ) - (M : ℝ)) * Real.pi : ℝ) : ℂ) := by
            simp only [c, cR]; push_cast; ring
          rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos] at hub
          have hm_eq : m = (M : ℤ) := by
            by_contra hne_m
            have h1 : (1 : ℝ) ≤ |(m : ℝ) - (M : ℝ)| := by
              have hdiff : (1 : ℤ) ≤ |m - (M : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne_m)
              have : (1 : ℝ) ≤ ((|m - (M : ℤ)| : ℤ) : ℝ) := by exact_mod_cast hdiff
              simpa [Int.cast_abs] using this
            nlinarith [Real.pi_pos]
          rw [hu_eq, hm_eq]
          simp [c, cR]
        · simp [hub] at hu
      · rintro rfl
        have hmem : c ∈ ball c ε := mem_ball_self hε0
        rw [if_pos hmem, analyticOrderAt_Ffactor_eq_one k0 hzero_c]
        decide
    have hsub : Function.support
        (fun u => if u ∈ ball c ε then (analyticOrderAt (Ffactor r k0) u).toNat else 0) ⊆
        (({c} : Finset ℂ) : Set ℂ) := by
      rw [hsupp]; simp
    change (∑ᶠ u, if u ∈ ball c ε then (analyticOrderAt (Ffactor r k0) u).toNat else 0) = 1
    rw [finsum_eq_sum_of_support_subset _ hsub]
    simp only [Finset.sum_singleton, mem_ball_self hε0, ↓reduceIte,
      analyticOrderAt_Ffactor_eq_one k0 hzero_c]
    rfl
  · -- k ≠ 0: no zeros in ball c ε
    intro k _ hk
    have hk1 : 1 ≤ k.val := by
      have : k.val ≠ 0 := fun h0 => hk (Fin.ext h0)
      omega
    change (∑ᶠ u, if u ∈ ball c ε then (analyticOrderAt (Ffactor r k) u).toNat else 0) = 0
    refine finsum_eq_zero_of_forall_eq_zero fun u => ?_
    by_cases hub : u ∈ ball c ε
    · simp only [if_pos hub]
      have hne0 : Ffactor r k u ≠ 0 := by
        intro hzu
        obtain ⟨m, hm⟩ := (Ffactor_eq_zero_iff k u).mp hzu
        have hrot : zeta r k.val / I =
            Complex.exp ((((k.val : ℝ) * Real.pi / (r : ℝ) : ℝ) : ℂ) * I) := by
          have hz : zeta r k.val = xiRot r ^ k.val * I := by
            simpa [zeta_zero hr] using zeta_add hr 0 k.val
          rw [hz, mul_div_cancel_right₀ _ I_ne_zero]
          unfold xiRot
          rw [← Complex.exp_nat_mul]
          congr 1
          push_cast; ring
        have hnorm_rot : ‖zeta r k.val / I‖ = 1 := by
          rw [norm_div, zeta_norm, Complex.norm_I, div_one]
        have hdist : ‖u - c‖ = ‖(u - c) * (zeta r k.val / I)‖ := by
          rw [norm_mul, hnorm_rot, mul_one]
        have him_u : (u * (zeta r k.val / I)).im = 0 := by
          have h1 : u * (zeta r k.val / I) = (u * zeta r k.val) / I := by ring
          rw [h1, hm]
          have h2 : I * (Real.pi : ℂ) * ((m : ℂ) + ((r : ℂ) - 1) / 2) / I =
              (((Real.pi * ((m : ℝ) + ((r : ℝ) - 1) / 2) : ℝ) : ℂ)) := by
            have : I * (Real.pi : ℂ) * ((m : ℂ) + ((r : ℂ) - 1) / 2) / I =
                (Real.pi : ℂ) * ((m : ℂ) + ((r : ℂ) - 1) / 2) := by
              rw [mul_assoc, mul_div_cancel_left₀ _ I_ne_zero]
            rw [this]; push_cast; ring
          rw [h2, Complex.ofReal_im]
        have him_c : (c * (zeta r k.val / I)).im = cR * Real.sin ((k.val : ℝ) * Real.pi / (r : ℝ)) := by
          rw [hrot]
          simp only [c, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
        have hge : cR * Real.sin ((k.val : ℝ) * Real.pi / (r : ℝ)) ≤ ‖u - c‖ := by
          rw [hdist]
          have hle := Complex.abs_im_le_norm ((u - c) * (zeta r k.val / I))
          have him : ((u - c) * (zeta r k.val / I)).im =
              -(cR * Real.sin ((k.val : ℝ) * Real.pi / (r : ℝ))) := by
            rw [sub_mul, Complex.sub_im, him_u, him_c, zero_sub]
          rw [him, abs_neg] at hle
          have hsin_nonneg : 0 ≤ Real.sin ((k.val : ℝ) * Real.pi / (r : ℝ)) :=
            le_trans (sin_pi_div_two_mul_pos hr).le (sin_mul_pi_div_ge hr hk1 k.isLt)
          rw [abs_of_nonneg (mul_nonneg hcR_pos.le hsin_nonneg)] at hle
          exact hle
        have hsin_ge := sin_mul_pi_div_ge hr hk1 k.isLt
        rw [mem_ball, dist_eq_norm] at hub
        have hmul_ge : cR * Real.sin (Real.pi / (2 * (r : ℝ))) ≤ ‖u - c‖ :=
          le_trans (mul_le_mul_of_nonneg_left hsin_ge hcR_pos.le) hge
        have hM' : ε < cR * Real.sin (Real.pi / (2 * (r : ℝ))) := hM
        linarith
      rw [(analyticOnNhd_Ffactor r k u (Set.mem_univ _)).analyticOrderAt_eq_zero.mpr hne0]
      rfl
    · simp [hub]
  · intro hk0; exact absurd (Finset.mem_univ k0) hk0

private lemma finRotate_val_eq {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [coe_finRotate]
  by_cases h : i = Fin.last m
  · have hv : i.val + 1 = m + 1 := by rw [h]; rfl
    rw [if_pos h, if_pos hv]
  · have hv : i.val + 1 ≠ m + 1 := by
      intro heq
      apply h
      exact Fin.ext (by change i.val = m; omega)
    rw [if_neg h, if_neg hv]

/-- Rotational symmetry of `Delta r`: `Delta r (xiRot r * w) = (-1)^r * Delta r w`. -/
lemma Delta_xiRot_mul {r : ℕ} (hr : 1 ≤ r) (w : ℂ) :
    Delta r (xiRot r * w) = (-1 : ℂ) ^ r * Delta r w := by
  let σ : Equiv.Perm (Fin (2 * r)) := finRotate (2 * r)
  have hzeta_rot : ∀ col : Fin (2 * r), zeta r (σ col).val = xiRot r * zeta r col.val := by
    intro col
    rw [show (σ col).val = (finRotate (2 * r) col).val from rfl, finRotate_val_eq (by omega)]
    split_ifs with hlast
    · rw [← zeta_add_two_r hr 0, zero_add]
      have h2r : zeta r (2 * r) = zeta r (col.val + 1) := by congr 1; omega
      rw [h2r, zeta_succ hr]
    · rw [zeta_succ hr]
  let d : Fin (2 * r) → ℂ := fun row =>
    if row.val < r then (xiRot r)⁻¹ ^ (r + row.val) else (xiRot r)⁻¹ ^ row.val
  have hxi_ne : xiRot r ≠ 0 := Complex.exp_ne_zero _
  have hmat : Nmat r (xiRot r * w) = Matrix.diagonal d * (Nmat r w).submatrix id σ := by
    ext row col
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Matrix.submatrix_apply, id_eq]
    unfold Nmat d
    dsimp only
    have hz : zeta r col.val = (xiRot r)⁻¹ * zeta r (σ col).val := by
      rw [hzeta_rot col, inv_mul_cancel_left₀ hxi_ne]
    split_ifs with hlt
    · rw [hz, mul_pow]
    · rw [show xiRot r * w * zeta r col.val = w * zeta r (σ col).val by
        rw [hzeta_rot col]; ring]
      rw [hz, mul_pow, mul_assoc]
  unfold Delta
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permute' σ]
  have hsign : (Equiv.Perm.sign σ : ℂ) = -1 := by
    have hs : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (2 * r - 1) := sign_finRotate (2 * r)
    rw [hs]
    have hodd : Odd (2 * r - 1) := ⟨r - 1, by omega⟩
    have hcast : ((((-1 : ℤˣ) ^ (2 * r - 1) : ℤˣ) : ℤ) : ℂ) = (-1 : ℂ) ^ (2 * r - 1) := by
      push_cast; rfl
    rw [hcast, hodd.neg_one_pow]
  have hprod : (∏ row : Fin (2 * r), d row) = (-1 : ℂ) ^ (r - 1) := by
    have hsplit : (∏ row : Fin (2 * r), d row) =
        (∏ j : Fin r, (xiRot r)⁻¹ ^ (r + j.val)) * (∏ j : Fin r, (xiRot r)⁻¹ ^ (r + j.val)) := by
      let e : Fin r ⊕ Fin r ≃ Fin (2 * r) := finSumFinEquiv.trans (finCongr (two_mul r).symm)
      rw [← Equiv.prod_comp e]
      rw [Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        have hv : (e (Sum.inl j)).val = j.val := by simp [e]
        simp only [d, hv, j.isLt, ↓reduceIte]
      · refine Finset.prod_congr rfl fun j _ => ?_
        have hv : (e (Sum.inr j)).val = r + j.val := by simp [e, add_comm]
        have hnot : ¬ (r + j.val < r) := by omega
        simp only [d, hv, hnot, ↓reduceIte]
    rw [hsplit, Finset.prod_pow_eq_pow_sum, ← pow_add]
    have hsum : 2 * (∑ j : Fin r, (r + j.val)) = r * (3 * r - 1) := by
      have h1 : ∑ j : Fin r, (r + j.val) = r * r + ∑ j : Fin r, j.val := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have h2 : 2 * ∑ j : Fin r, j.val = r * (r - 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun x => x) r]
        have := Finset.sum_range_id_mul_two r
        linarith
      rw [h1, mul_add, h2]
      zify [show 1 ≤ r by omega, show 1 ≤ 3 * r by omega]
      ring
    rw [show (∑ j : Fin r, (r + j.val)) + (∑ j : Fin r, (r + j.val)) = r * (3 * r - 1) by omega]
    rw [pow_mul]
    have hinv : (xiRot r)⁻¹ ^ r = -1 := by
      rw [inv_pow, xiRot_pow_r hr, inv_neg, inv_one]
    rw [hinv]
    have hpar : (-1 : ℂ) ^ (3 * r - 1) = (-1 : ℂ) ^ (r - 1) := by
      rw [show 3 * r - 1 = (r - 1) + 2 * r by omega, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    exact hpar
  rw [hprod, hsign]
  cases r with
  | zero => omega
  | succ r' => simp [pow_succ]

/-- Rotational symmetry of `Fmodel r`: `Fmodel r (xiRot r * w) = (-1)^r * Fmodel r w`. -/
lemma Fmodel_xiRot_mul {r : ℕ} (hr : 1 ≤ r) (w : ℂ) :
    Fmodel r (xiRot r * w) = (-1 : ℂ) ^ r * Fmodel r w := by
  unfold Fmodel
  let σ : Equiv.Perm (Fin r) := finRotate r
  have hcoe : ∀ k : Fin r, (σ k).val = if k.val + 1 = r then 0 else k.val + 1 :=
    fun k => finRotate_val_eq hr k
  have hstep : ∀ k : Fin r, Ffactor r k (xiRot r * w) =
      (if k.val + 1 = r then (-1 : ℂ) ^ r else 1) * Ffactor r (σ k) w := by
    intro k
    unfold Ffactor
    by_cases hlast : k.val + 1 = r
    · have hval : (σ k).val = 0 := by rw [hcoe k, if_pos hlast]
      rw [if_pos hlast, hval]
      have hz : zeta r (k.val + 1) = -zeta r 0 := by
        rw [hlast]; simpa using zeta_add_r hr 0
      have h1 : xiRot r * w * zeta r k.val = -(w * zeta r 0) := by
        calc xiRot r * w * zeta r k.val = w * (xiRot r * zeta r k.val) := by ring
          _ = w * zeta r (k.val + 1) := by rw [← zeta_succ hr]
          _ = -(w * zeta r 0) := by rw [hz]; ring
      have h2 : -(xiRot r * w) * zeta r k.val = w * zeta r 0 := by
        calc -(xiRot r * w) * zeta r k.val = -(xiRot r * w * zeta r k.val) := by ring
          _ = w * zeta r 0 := by rw [h1, neg_neg]
      rw [h1, h2]
      have hsq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hneg : -w * zeta r 0 = -(w * zeta r 0) := by ring
      rw [hneg]
      linear_combination -(Complex.exp (-(w * zeta r 0))) * hsq
    · have hval : (σ k).val = k.val + 1 := by rw [hcoe k, if_neg hlast]
      rw [if_neg hlast, one_mul, hval, zeta_succ hr]
      congr 1 <;> congr 1 <;> ring
  simp_rw [hstep]
  rw [Finset.prod_mul_distrib]
  have hprod_one : (∏ k : Fin r, if k.val + 1 = r then (-1 : ℂ) ^ r else 1) = (-1 : ℂ) ^ r := by
    rw [Finset.prod_eq_single ⟨r - 1, by omega⟩]
    · simp [show r - 1 + 1 = r by omega]
    · intro k _ hk
      have : k.val + 1 ≠ r := fun h => hk (Fin.ext (by dsimp; omega))
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hprod_one, Equiv.prod_comp σ (fun k => Ffactor r k w)]

lemma analyticOrderAt_Delta_xiRot_mul {r : ℕ} (hr : 1 ≤ r) (w : ℂ) :
    analyticOrderAt (Delta r) (xiRot r * w) = analyticOrderAt (Delta r) w := by
  have hg : AnalyticAt ℂ (fun z => xiRot r * z) w := analyticAt_const.mul analyticAt_id
  have hg' : deriv (fun z => xiRot r * z) w ≠ 0 := by
    have hd : HasDerivAt (fun z => xiRot r * z) (xiRot r) w := by
      simpa using (hasDerivAt_id w).const_mul (xiRot r)
    rw [hd.deriv]
    exact Complex.exp_ne_zero _
  have hcomp := analyticOrderAt_comp_of_deriv_ne_zero (f := Delta r) hg hg'
  have hfun : Delta r ∘ (fun z => xiRot r * z) = fun z => (-1 : ℂ) ^ r * Delta r z := by
    ext z; exact Delta_xiRot_mul hr z
  rw [← hcomp, hfun]
  have hconst : AnalyticAt ℂ (fun _ : ℂ => (-1 : ℂ) ^ r) w := analyticAt_const
  have hmul := analyticOrderAt_mul hconst (analyticOnNhd_Delta r w (Set.mem_univ _))
  have hord0 : analyticOrderAt (fun _ : ℂ => (-1 : ℂ) ^ r) w = 0 :=
    hconst.analyticOrderAt_eq_zero.mpr (pow_ne_zero r (by norm_num))
  simpa [Pi.mul_def, hord0] using hmul

lemma analyticOrderAt_Delta_xiRot_pow_mul {r : ℕ} (hr : 1 ≤ r) (j : ℕ) (w : ℂ) :
    analyticOrderAt (Delta r) (xiRot r ^ j * w) = analyticOrderAt (Delta r) w := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, analyticOrderAt_Delta_xiRot_mul hr, ih]

/-! #### Exact Vanishing Order `r^2` of `Delta r` at `0` -/

private lemma tsum_eq_sum_mod {d : ℕ} (hd : 0 < d) {f : ℕ → ℂ} (hf : Summable f) :
    ∑' n : ℕ, f n = ∑ m : Fin d, ∑' t : ℕ, f (m.val + d * t) := by
  let e : Fin d × ℕ ≃ ℕ :=
    { toFun := fun p => p.1.val + d * p.2
      invFun := fun n => (⟨n % d, Nat.mod_lt n hd⟩, n / d)
      left_inv := fun ⟨m, t⟩ => by
        ext
        · dsimp
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m.isLt]
        · dsimp
          rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt m.isLt, zero_add]
      right_inv := fun n => Nat.mod_add_div n d }
  rw [← e.tsum_eq f]
  have hfe : Summable (f ∘ e) := (e.summable_iff).mpr hf
  change ∑' c : Fin d × ℕ, (f ∘ e) c = _
  rw [hfe.tsum_prod' (fun m => hfe.comp_injective fun t₁ t₂ h => by simpa using h)]
  rw [tsum_fintype]
  rfl

private def shiftEquiv (r : ℕ) (hr : 1 ≤ r) (j : Fin r) : Fin (2 * r) ≃ Fin (2 * r) where
  toFun m := ⟨if r + j.val ≤ m.val then m.val - (r + j.val) else r + m.val - j.val,
    by split_ifs <;> omega⟩
  invFun k := ⟨if k.val < r - j.val then r + j.val + k.val else k.val + j.val - r,
    by split_ifs <;> omega⟩
  left_inv m := by ext; dsimp; split_ifs <;> omega
  right_inv k := by ext; dsimp; split_ifs <;> omega

private def sgnPow (r j m : ℕ) : ℕ := if r + j ≤ m then 0 else 1

private lemma shiftEquiv_add_eq {r : ℕ} (hr : 1 ≤ r) (j : Fin r) (m : Fin (2 * r)) :
    r + j.val + (shiftEquiv r hr j m).val = sgnPow r j.val m.val * (2 * r) + m.val := by
  dsimp [shiftEquiv, sgnPow]
  split_ifs <;> omega

private noncomputable def Gmat (r : ℕ) (w : ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  fun j m => ∑' t : ℕ, ((-1 : ℂ) ^ r) ^ (t + 1) * w ^ (2 * r * t) /
    ((r + m.val - j.val + 2 * r * t).factorial : ℂ)

private noncomputable def Mmat (r : ℕ) (hr : 1 ≤ r) (w : ℂ) :
    Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
  fun row m =>
    if h : row.val < r then
      if m.val = r + row.val then 1 else 0
    else
      let j : Fin r := ⟨row.val - r, by omega⟩
      let k := (shiftEquiv r hr j m).val
      let s := sgnPow r j.val m.val
      ∑' t : ℕ, ((-1 : ℂ) ^ r) ^ (t + s) * w ^ (k + 2 * r * t) /
        ((k + 2 * r * t).factorial : ℂ)

private lemma summable_exp_term (a : ℂ) :
    Summable (fun n : ℕ => a ^ n / (n.factorial : ℂ)) := by
  refine Summable.of_norm ?_
  simpa [norm_div, norm_pow] using Real.summable_pow_div_factorial ‖a‖

private lemma Mmat_mul_vandermonde {r : ℕ} (hr : 1 ≤ r) (w : ℂ) :
    Mmat r hr w * (Matrix.vandermonde (fun col : Fin (2 * r) => zeta r col.val))ᵀ = Nmat r w := by
  ext row col
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply]
  unfold Mmat Nmat
  split_ifs with hlt
  · simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single ⟨r + row.val, by omega⟩]
    · simp
    · intro m _ hm
      have : m.val ≠ r + row.val := fun h => hm (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · let j : Fin r := ⟨row.val - r, by omega⟩
    have hrow : row.val = r + j.val := by simp [j]; omega
    let z := zeta r col.val
    have hexp : z ^ row.val * Complex.exp (w * z) =
        ∑' n : ℕ, (w ^ n / (n.factorial : ℂ)) * z ^ (row.val + n) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div (𝔸 := ℂ), ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [mul_pow, pow_add]
      ring
    rw [hexp]
    have hsumm : Summable (fun n : ℕ => (w ^ n / (n.factorial : ℂ)) * z ^ (row.val + n)) := by
      have h1 := (summable_exp_term (w * z)).mul_left (z ^ row.val)
      refine h1.congr fun n => ?_
      rw [mul_pow, pow_add]; ring
    rw [tsum_eq_sum_mod (show 0 < 2 * r by omega) hsumm]
    conv_rhs => rw [← Equiv.sum_comp (shiftEquiv r hr j)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← tsum_mul_right]
    refine tsum_congr fun t => ?_
    have hexp_z : z ^ (row.val + ((shiftEquiv r hr j m).val + 2 * r * t)) =
        ((-1 : ℂ) ^ r) ^ (t + sgnPow r j.val m.val) * z ^ m.val := by
      have hs := shiftEquiv_add_eq hr j m
      have hidx : row.val + ((shiftEquiv r hr j m).val + 2 * r * t) =
          (2 * r) * (t + sgnPow r j.val m.val) + m.val := by
        linarith
      rw [hidx, pow_add, pow_mul, zeta_pow_two_r hr]
    rw [hexp_z]
    ring

private lemma det_Mmat_eq {r : ℕ} (hr : 1 ≤ r) :
    ∃ sgn : ℂ, sgn ≠ 0 ∧ ∀ w : ℂ, (Mmat r hr w).det = sgn * w ^ (r ^ 2) * (Gmat r w).det := by
  let τ : Equiv.Perm (Fin (2 * r)) :=
    { toFun := fun i => ⟨if i.val < r then i.val + r else i.val - r, by split_ifs <;> omega⟩
      invFun := fun i => ⟨if i.val < r then i.val + r else i.val - r, by split_ifs <;> omega⟩
      left_inv := fun i => by ext; dsimp; split_ifs <;> omega
      right_inv := fun i => by ext; dsimp; split_ifs <;> omega }
  let e : Fin r ⊕ Fin r ≃ Fin (2 * r) := finSumFinEquiv.trans (finCongr (two_mul r).symm)
  refine ⟨(Equiv.Perm.sign τ : ℂ)⁻¹, inv_ne_zero (by exact_mod_cast Units.ne_zero (Equiv.Perm.sign τ)),
    fun w => ?_⟩
  let M' : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ := (Mmat r hr w).submatrix τ id
  let H : Matrix (Fin r) (Fin r) ℂ := fun j m => w ^ (r + m.val - j.val) * Gmat r w j m
  let B : Matrix (Fin r) (Fin r) ℂ := fun j m => M' (e (Sum.inl j)) (e (Sum.inr m))
  have hblocks : M'.submatrix e e = Matrix.fromBlocks H B 0 1 := by
    ext a b
    cases a with
    | inl j =>
      cases b with
      | inl m =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, M', id_eq]
        have hτ : (τ (e (Sum.inl j))).val = j.val + r := by
          have hv : (e (Sum.inl j)).val = j.val := by simp [e]
          simp [τ, hv, j.isLt]
        have hm : (e (Sum.inl m)).val = m.val := by simp [e]
        unfold Mmat H Gmat
        have hnot : ¬ ((τ (e (Sum.inl j))).val < r) := by omega
        rw [dif_neg hnot]
        dsimp only
        have hj' : (⟨(τ (e (Sum.inl j))).val - r, by omega⟩ : Fin r) = j := by
          ext; dsimp; omega
        have hsh : (shiftEquiv r hr ⟨(τ (e (Sum.inl j))).val - r, by omega⟩ (e (Sum.inl m))).val =
            r + m.val - j.val := by
          rw [hj']; dsimp [shiftEquiv]; rw [hm, if_neg (by omega)]
        have hsgn : sgnPow r ((τ (e (Sum.inl j))).val - r) (e (Sum.inl m)).val = 1 := by
          unfold sgnPow; rw [hτ, hm, if_neg (by omega)]
        rw [hsh, hsgn, ← tsum_mul_left]
        refine tsum_congr fun t => ?_
        rw [pow_add]; ring
      | inr m =>
        rfl
    | inr j =>
      cases b with
      | inl m =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, M', id_eq]
        have hτ : (τ (e (Sum.inr j))).val = j.val := by
          have hv : (e (Sum.inr j)).val = r + j.val := by simp [e, add_comm]
          have : ¬ (r + j.val < r) := by omega
          simp [τ, hv, this]
        have hm : (e (Sum.inl m)).val = m.val := by simp [e]
        unfold Mmat
        rw [dif_pos (by omega), if_neg (by omega)]
      | inr m =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, M', id_eq]
        have hτ : (τ (e (Sum.inr j))).val = j.val := by
          have hv : (e (Sum.inr j)).val = r + j.val := by simp [e, add_comm]
          have : ¬ (r + j.val < r) := by omega
          simp [τ, hv, this]
        have hm : (e (Sum.inr m)).val = r + m.val := by simp [e, add_comm]
        unfold Mmat
        rw [dif_pos (by omega)]
        by_cases hjm : j = m
        · subst hjm; simp [hτ, hm]
        · have hne : m.val ≠ j.val := fun h => hjm (Fin.ext h.symm)
          rw [if_neg (by omega), if_neg hjm]
  have hdet_M' : M'.det = H.det := by
    have h1 := Matrix.det_submatrix_equiv_self e M'
    rw [hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one] at h1
    exact h1.symm
  have hdet_perm : M'.det = (Equiv.Perm.sign τ : ℂ) * (Mmat r hr w).det := by
    simpa [M'] using Matrix.det_permute τ (Mmat r hr w)
  have hdet_H : H.det = w ^ (r ^ 2) * (Gmat r w).det := by
    simp only [Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hprod : (∏ i : Fin r, H (σ i) i) = w ^ (r ^ 2) * (∏ i : Fin r, Gmat r w (σ i) i) := by
      simp only [H, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      congr 2
      have hz : ((∑ i : Fin r, (r + i.val - (σ i).val) : ℕ) : ℤ) = (r ^ 2 : ℤ) := by
        rw [Nat.cast_sum]
        have hterm : ∀ i : Fin r, ((r + i.val - (σ i).val : ℕ) : ℤ) =
            (r : ℤ) + (i.val : ℤ) - ((σ i).val : ℤ) := fun i => by omega
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ (fun i : Fin r => (i.val : ℤ))]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      exact_mod_cast hz
    rw [hprod, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
    ring
  have hsgn_ne : (Equiv.Perm.sign τ : ℂ) ≠ 0 := by exact_mod_cast Units.ne_zero (Equiv.Perm.sign τ)
  have h2 : (Mmat r hr w).det = (Equiv.Perm.sign τ : ℂ)⁻¹ * H.det := by
    rw [← hdet_M', hdet_perm, inv_mul_cancel_left₀ hsgn_ne]
  rw [h2, hdet_H, mul_assoc]

private lemma analyticAt_Gmat_entry {r : ℕ} (hr : 1 ≤ r) (j m : Fin r) :
    AnalyticAt ℂ (fun w => Gmat r w j m) 0 := by
  let a : ℕ → ℂ := fun n =>
    if 2 * r ∣ n then ((-1 : ℂ) ^ r) ^ (n / (2 * r) + 1) / ((r + m.val - j.val + n).factorial : ℂ)
    else 0
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a
  have hrad : (1 : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_bound 1 fun n => ?_
    simp only [p, FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one]
    dsimp [a]
    split_ifs
    · rw [norm_div, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_pow,
        Complex.norm_natCast]
      have hfac : (1 : ℝ) ≤ ((r + m.val - j.val + n).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos _
      exact div_le_one_of_le₀ hfac (by positivity)
    · simp
  have hrad_pos : 0 < p.radius := lt_of_lt_of_le (by norm_num) hrad
  have hps : HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalarsSum (E := ℂ) a) p 0 p.radius :=
    p.hasFPowerSeriesOnBall hrad_pos
  have ha0 : AnalyticAt ℂ (FormalMultilinearSeries.ofScalarsSum (E := ℂ) a) 0 :=
    ⟨p, p.radius, hps⟩
  have heq : (fun w => Gmat r w j m) = FormalMultilinearSeries.ofScalarsSum (E := ℂ) a := by
    ext w
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    have hsumm : Summable (fun n : ℕ => a n • w ^ n) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => ‖w‖ ^ n / (n.factorial : ℝ))
        (Real.summable_pow_div_factorial ‖w‖) fun n => ?_
      rw [smul_eq_mul, norm_mul, norm_pow]
      dsimp [a]
      split_ifs
      · rw [norm_div, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_pow,
          Complex.norm_natCast, one_div, inv_mul_eq_div]
        refine div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg w) n)
          (Nat.cast_pos.mpr (Nat.factorial_pos n)) ?_
        exact_mod_cast Nat.factorial_le (by omega)
      · rw [norm_zero, zero_mul]
        positivity
    rw [tsum_eq_sum_mod (show 0 < 2 * r by omega) hsumm]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · unfold Gmat
      refine tsum_congr fun t => ?_
      simp only [zero_add, a, smul_eq_mul]
      have hdvd : 2 * r ∣ 2 * r * t := dvd_mul_right _ _
      have hdiv : (2 * r * t) / (2 * r) = t := Nat.mul_div_right t (by omega)
      rw [if_pos hdvd, hdiv]
      ring
    · intro k _ hk
      have h0 : ∀ t : ℕ, a (k.val + 2 * r * t) • w ^ (k.val + 2 * r * t) = 0 := by
        intro t
        have hndvd : ¬ (2 * r ∣ k.val + 2 * r * t) := by
          intro ⟨q, hq⟩
          have hmod : (k.val + 2 * r * t) % (2 * r) = 0 := by rw [hq, Nat.mul_mod_right]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt] at hmod
          exact hk (Fin.ext hmod)
        simp [a, hndvd]
      simp_rw [h0]
      exact tsum_zero
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq]
  exact ha0

private lemma Gmat_zero_det_ne_zero {r : ℕ} (hr : 1 ≤ r) : (Gmat r 0).det ≠ 0 := by
  have hval : Gmat r 0 = Matrix.of (fun j m : Fin r =>
      (-1 : ℂ) ^ r / ((r + m.val - j.val).factorial : ℂ)) := by
    ext j m
    simp only [Matrix.of_apply, Gmat]
    rw [tsum_eq_single 0]
    · simp
    · intro t ht
      have hpos : 2 * r * t ≠ 0 := by positivity
      simp [zero_pow hpos]
  rw [hval]
  by_contra hdet0
  obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let P : Polynomial ℂ := ∑ m : Fin r,
    Polynomial.C (c m / ((r + m.val).factorial : ℂ)) * Polynomial.X ^ (r + m.val)
  have hderiv_mon : ∀ (k n : ℕ), k ≤ n →
      (Polynomial.derivative^[k] (Polynomial.C ((1 : ℂ) / (n.factorial : ℂ)) * Polynomial.X ^ n)) =
      Polynomial.C ((1 : ℂ) / ((n - k).factorial : ℂ)) * Polynomial.X ^ (n - k) := by
    intro k
    induction k with
    | zero => intro n _; simp
    | succ k ih =>
      intro n hkn
      rw [Function.iterate_succ_apply', ih n (by omega)]
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub, Polynomial.derivative_C_mul_X_pow]
      simp only [Nat.add_sub_cancel]
      have hfac : (((n - (k + 1)) + 1).factorial : ℂ) =
          (((n - (k + 1)) + 1 : ℕ) : ℂ) * ((n - (k + 1)).factorial : ℂ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hne : (((n - (k + 1)) + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      congr 2
      rw [hfac]
      field_simp [hne]
  have hderiv_P : ∀ (j : Fin r),
      (Polynomial.derivative^[j.val] P).eval 1 = 0 := by
    intro j
    have hlin : ∀ (k : ℕ) (f : Fin r → Polynomial ℂ),
        Polynomial.derivative^[k] (∑ m : Fin r, f m) = ∑ m : Fin r, Polynomial.derivative^[k] (f m) := by
      intro k
      induction k with
      | zero => intro f; simp
      | succ k ih =>
        intro f
        rw [Function.iterate_succ_apply', ih, map_sum]
        simp_rw [Function.iterate_succ_apply']
    have hsmul : ∀ (k : ℕ) (a : ℂ) (q : Polynomial ℂ),
        Polynomial.derivative^[k] (Polynomial.C a * q) = Polynomial.C a * Polynomial.derivative^[k] q := by
      intro k a q
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul, Function.iterate_succ_apply']
    have hP_rw : P = ∑ m : Fin r,
        Polynomial.C (c m) * (Polynomial.C ((1 : ℂ) / ((r + m.val).factorial : ℂ)) * Polynomial.X ^ (r + m.val)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_assoc, ← Polynomial.C_mul, mul_one_div]
    rw [hP_rw, hlin]
    have hsum_eq : (∑ m : Fin r, Polynomial.derivative^[j.val]
        (Polynomial.C (c m) * (Polynomial.C ((1 : ℂ) / ((r + m.val).factorial : ℂ)) *
          Polynomial.X ^ (r + m.val)))) =
        ∑ m : Fin r, Polynomial.C (c m) *
          (Polynomial.C ((1 : ℂ) / ((r + m.val - j.val).factorial : ℂ)) *
            Polynomial.X ^ (r + m.val - j.val)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hsmul, hderiv_mon j.val (r + m.val) (by omega)]
    rw [hsum_eq, Polynomial.eval_finsetSum]
    have hsum_eval : (∑ m : Fin r, (Polynomial.C (c m) *
        (Polynomial.C ((1 : ℂ) / ((r + m.val - j.val).factorial : ℂ)) *
          Polynomial.X ^ (r + m.val - j.val))).eval 1) =
        ∑ m : Fin r, c m / ((r + m.val - j.val).factorial : ℂ) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [div_eq_mul_inv]
    rw [hsum_eval]
    have hrow := congrFun hc_mul j
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hrow
    have hfac : ((-1 : ℂ) ^ r) * (∑ m : Fin r, c m / ((r + m.val - j.val).factorial : ℂ)) = 0 := by
      rw [Finset.mul_sum]
      convert hrow using 1
      refine Finset.sum_congr rfl fun m _ => by ring
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero r (by norm_num))
  have hP0 : P = 0 := by
    by_contra hPne
    have hmul_1 : r ≤ P.rootMultiplicity (1 : ℂ) := by
      have hlt : r - 1 < P.rootMultiplicity (1 : ℂ) :=
        (Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative hPne).mpr fun m hm =>
          hderiv_P ⟨m, by omega⟩
      omega
    let Q1 : Polynomial ℂ := (Polynomial.X - Polynomial.C (1 : ℂ)) ^ r
    let Q0 : Polynomial ℂ := (Polynomial.X : Polynomial ℂ) ^ r
    have hdvd1 : Q1 ∣ P :=
      dvd_trans (pow_dvd_pow _ hmul_1) (Polynomial.pow_rootMultiplicity_dvd P (1 : ℂ))
    have hdvd0 : Q0 ∣ P := by
      refine Finset.dvd_sum fun m _ => ?_
      refine ⟨Polynomial.C (c m / ((r + m.val).factorial : ℂ)) * Polynomial.X ^ m.val, ?_⟩
      simp only [Q0, pow_add]; ring
    have hcop : IsCoprime (Polynomial.X : Polynomial ℂ) (Polynomial.X - Polynomial.C (1 : ℂ)) :=
      ⟨1, -1, by simp⟩
    have hdvd_both : Q0 * Q1 ∣ P :=
      (hcop.pow (m := r) (n := r)).mul_dvd hdvd0 hdvd1
    have hdeg_le : (Q0 * Q1).natDegree ≤ P.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd_both hPne
    have hdeg_lhs : (Q0 * Q1).natDegree = 2 * r := by
      have h1 : Q0 ≠ 0 := pow_ne_zero r Polynomial.X_ne_zero
      have h2 : Q1 ≠ 0 := pow_ne_zero r (Polynomial.X_sub_C_ne_zero (1 : ℂ))
      rw [Polynomial.natDegree_mul h1 h2]
      have hd0 : Q0.natDegree = r := Polynomial.natDegree_X_pow r
      have hd1 : Q1.natDegree = r := by
        dsimp only [Q1]
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      omega
    have hdeg_P : P.natDegree < 2 * r := by
      have hlt : P.natDegree ≤ 2 * r - 1 := by
        refine (Polynomial.natDegree_sum_le Finset.univ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨by omega, fun m _ => ?_⟩
        refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
      omega
    omega
  apply hc_ne
  ext m
  have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff (r + m.val)) hP0
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single m] at hcoeff
  · simp only [↓reduceIte] at hcoeff
    exact (div_eq_zero_iff.mp hcoeff).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · intro m' _ hm'
    exact if_neg (fun h => hm' (Fin.ext (by omega)))
  · intro h; exact absurd (Finset.mem_univ m) h

/-- Exact vanishing order of `Delta r` at `0` is `r^2`. -/
lemma analyticOrderAt_Delta_zero {r : ℕ} (hr : 1 ≤ r) :
    analyticOrderAt (Delta r) 0 = (r ^ 2 : ℕ) := by
  let V : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
    (Matrix.vandermonde (fun col : Fin (2 * r) => zeta r col.val))ᵀ
  have hV_ne : V.det ≠ 0 := by
    unfold V
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact zeta_injOn hr
  obtain ⟨sgn, hsgn_ne, hMdet⟩ := det_Mmat_eq hr
  let Q : ℂ → ℂ := fun w => (sgn * V.det) * (Gmat r w).det
  have hQ_an : AnalyticAt ℂ Q 0 := by
    unfold Q
    refine AnalyticAt.mul analyticAt_const ?_
    simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    refine Finset.analyticAt_fun_sum Finset.univ fun σ _ => ?_
    refine AnalyticAt.mul analyticAt_const ?_
    exact Finset.analyticAt_fun_prod Finset.univ fun j _ => analyticAt_Gmat_entry hr (σ j) j
  have hQ0 : Q 0 ≠ 0 := mul_ne_zero (mul_ne_zero hsgn_ne hV_ne) (Gmat_zero_det_ne_zero hr)
  rw [(analyticOnNhd_Delta r 0 (Set.mem_univ _)).analyticOrderAt_eq_natCast]
  refine ⟨Q, hQ_an, hQ0, Filter.Eventually.of_forall fun w => ?_⟩
  have hMV : Delta r w = (Mmat r hr w).det * V.det := by
    unfold Delta
    rw [← Mmat_mul_vandermonde hr w, Matrix.det_mul]
  rw [hMV, hMdet w]
  simp only [sub_zero, smul_eq_mul, Q]
  ring

/-! ### Section 2C: Positivity of Nonzero Roots and Algebraic = Geometric Multiplicity -/

/-- Exponential sum `u(x) = ∑ j, c j * exp (w * ζ_j * x)`. -/
noncomputable def expSum (r : ℕ) (w : ℂ) (c : Fin (2 * r) → ℂ) (x : ℝ) : ℂ :=
  ∑ j : Fin (2 * r), c j * Complex.exp (w * zeta r j.val * (x : ℂ))

/-- `k`-th derivative of `expSum r w c` with respect to `x : ℝ`. -/
noncomputable def expSumDeriv (r : ℕ) (w : ℂ) (c : Fin (2 * r) → ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  ∑ j : Fin (2 * r), c j * (w * zeta r j.val) ^ k * Complex.exp (w * zeta r j.val * (x : ℂ))

lemma expSumDeriv_zero (r : ℕ) (w : ℂ) (c : Fin (2 * r) → ℂ) :
    expSumDeriv r w c 0 = expSum r w c := by
  ext x; simp [expSumDeriv, expSum]

lemma hasDerivAt_exp_mul_ofReal (α : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (α * (t : ℂ))) (α * Complex.exp (α * (x : ℂ))) x := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => α * (t : ℂ)) α x := by
    simpa using h1.const_mul α
  have h3 := (Complex.hasDerivAt_exp (α * (x : ℂ))).comp x h2
  simpa [Function.comp_def, mul_comm] using h3

lemma hasDerivAt_expSumDeriv (r : ℕ) (w : ℂ) (c : Fin (2 * r) → ℂ) (k : ℕ) (x : ℝ) :
    HasDerivAt (expSumDeriv r w c k) (expSumDeriv r w c (k + 1) x) x := by
  unfold expSumDeriv
  have h : HasDerivAt
      (fun t : ℝ => ∑ j : Fin (2 * r),
        c j * (w * zeta r j.val) ^ k * Complex.exp (w * zeta r j.val * (t : ℂ)))
      (∑ j : Fin (2 * r),
        (c j * (w * zeta r j.val) ^ k) *
          ((w * zeta r j.val) * Complex.exp (w * zeta r j.val * (x : ℂ)))) x :=
    HasDerivAt.fun_sum fun j _ => (hasDerivAt_exp_mul_ofReal (w * zeta r j.val) x).const_mul _
  refine h.congr_deriv ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ]
  ring

lemma continuous_expSumDeriv (r : ℕ) (w : ℂ) (c : Fin (2 * r) → ℂ) (k : ℕ) :
    Continuous (expSumDeriv r w c k) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_expSumDeriv r w c k x).continuousAt

lemma expSumDeriv_two_r {r : ℕ} (hr : 1 ≤ r) (w : ℂ) (c : Fin (2 * r) → ℂ) (x : ℝ) :
    expSumDeriv r w c (2 * r) x = (-1 : ℂ) ^ r * w ^ (2 * r) * expSum r w c x := by
  unfold expSumDeriv expSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, zeta_pow_two_r hr]
  ring

lemma expSumDeriv_zero_eq_Nmat {r : ℕ} (w : ℂ) (c : Fin (2 * r) → ℂ) (k : Fin r) :
    expSumDeriv r w c (r + k.val) 0 = w ^ (r + k.val) * (Nmat r w *ᵥ c) ⟨k.val, by omega⟩ := by
  unfold expSumDeriv Nmat
  simp only [Matrix.mulVec, dotProduct, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    Finset.mul_sum, k.isLt, ↓reduceIte]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow]; ring

lemma expSumDeriv_one_eq_Nmat {r : ℕ} (w : ℂ) (c : Fin (2 * r) → ℂ) (k : Fin r) :
    expSumDeriv r w c (r + k.val) 1 = w ^ (r + k.val) * (Nmat r w *ᵥ c) ⟨r + k.val, by omega⟩ := by
  unfold expSumDeriv Nmat
  have hnot : ¬ (r + k.val < r) := by omega
  simp only [Matrix.mulVec, dotProduct, Complex.ofReal_one, mul_one, Finset.mul_sum, hnot, ↓reduceIte]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow]; ring

/-- Linear independence of distinct complex exponentials on `[0, 1]`. -/
lemma exp_linear_independent_Icc {ι : Type*} [DecidableEq ι] :
    ∀ (s : Finset ι) (α c : ι → ℂ), Set.InjOn α (s : Set ι) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∑ i ∈ s, c i * Complex.exp (α i * (x : ℂ)) = 0) →
      ∀ i ∈ s, c i = 0 := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _ _ _ _ i hi; simp at hi
  | @insert a t ha ih =>
    intro α c hinj hzero
    let g : ℝ → ℂ := fun x =>
      c a + ∑ i ∈ t, c i * Complex.exp ((α i - α a) * (x : ℂ))
    have hg0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = 0 := by
      intro x hx
      have h1 := hzero x hx
      rw [Finset.sum_insert ha] at h1
      have h2 := congrArg (· * Complex.exp (-(α a * (x : ℂ)))) h1
      simp only [zero_mul, add_mul, Finset.sum_mul] at h2
      have h3 : c a * Complex.exp (α a * (x : ℂ)) * Complex.exp (-(α a * (x : ℂ))) = c a := by
        rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      rw [h3] at h2
      rw [← h2]
      dsimp only [g]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; ring
    have hg_deriv : ∀ x : ℝ, HasDerivAt g
        (∑ i ∈ t, c i * (α i - α a) * Complex.exp ((α i - α a) * (x : ℂ))) x := by
      intro x
      have hsum : HasDerivAt (fun y : ℝ => ∑ i ∈ t, c i * Complex.exp ((α i - α a) * (y : ℂ)))
          (∑ i ∈ t, c i * ((α i - α a) * Complex.exp ((α i - α a) * (x : ℂ)))) x :=
        HasDerivAt.fun_sum fun i _ => (hasDerivAt_exp_mul_ofReal (α i - α a) x).const_mul _
      have hadd := (hasDerivAt_const x (c a)).add hsum
      refine hadd.congr_deriv ?_
      rw [zero_add]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hg_deriv0 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        ∑ i ∈ t, c i * (α i - α a) * Complex.exp ((α i - α a) * (x : ℂ)) = 0 := by
      intro x hx
      have hnhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
      have hev : g =ᶠ[𝓝 x] fun _ => (0 : ℂ) := Filter.eventually_of_mem hnhds hg0
      have hd0 : HasDerivAt g 0 x := (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hev
      exact (hg_deriv x).unique hd0
    have hcont : Continuous (fun x : ℝ => ∑ i ∈ t, c i * (α i - α a) * Complex.exp (α i * (x : ℂ))) :=
      continuous_finsetSum t fun i _ =>
        continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have ht_zero_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        ∑ i ∈ t, (c i * (α i - α a)) * Complex.exp (α i * (x : ℂ)) = 0 := by
      intro x hx
      have h1 := congrArg (· * Complex.exp (α a * (x : ℂ))) (hg_deriv0 x hx)
      simp only [zero_mul, Finset.sum_mul] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc (c i * (α i - α a)), ← Complex.exp_add]
      congr 2; ring
    have ht_zero_Icc : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        ∑ i ∈ t, (c i * (α i - α a)) * Complex.exp (α i * (x : ℂ)) = 0 := by
      intro x hx
      have hcl : x ∈ closure (Set.Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; exact hx
      exact (isClosed_eq hcont continuous_const).closure_subset_iff.mpr
        (fun y hy => ht_zero_Ioo y hy) hcl
    have hinj_t : Set.InjOn α (t : Set ι) :=
      hinj.mono (Finset.coe_subset.mpr (Finset.subset_insert a t))
    have hct_mul := ih α (fun i => c i * (α i - α a)) hinj_t ht_zero_Icc
    have hct : ∀ i ∈ t, c i = 0 := by
      intro i hi
      have hne : α i - α a ≠ 0 := by
        intro hsub
        have heq := hinj (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi))
          (Finset.mem_coe.mpr (Finset.mem_insert_self a t)) (sub_eq_zero.mp hsub)
        exact ha (heq ▸ hi)
      exact (mul_eq_zero.mp (hct_mul i hi)).resolve_right hne
    have hca : c a = 0 := by
      have h0 := hg0 0 ⟨le_refl 0, zero_le_one⟩
      dsimp only [g] at h0
      have htsum : ∑ i ∈ t, c i * Complex.exp ((α i - α a) * ((0 : ℝ) : ℂ)) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hct i hi, zero_mul]
      rw [htsum, add_zero] at h0
      exact h0
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact hca
    · exact hct i hit

/-- `r`-fold integration by parts for families of derivatives `U, V : ℕ → ℝ → ℂ`. -/
private lemma ibp_r {r : ℕ} (U V : ℕ → ℝ → ℂ)
    (hU : ∀ m, m < 2 * r → ∀ x, HasDerivAt (U m) (U (m + 1) x) x)
    (hV : ∀ m, m < r → ∀ x, HasDerivAt (V m) (V (m + 1) x) x)
    (hUc : ∀ m, m ≤ 2 * r → Continuous (U m))
    (hVc : ∀ m, m ≤ r → Continuous (V m))
    (hbc : ∀ k < r, U (r + k) 0 = 0 ∧ U (r + k) 1 = 0) :
    ∫ x in (0 : ℝ)..1, U (2 * r) x * star (V 0 x) =
      (-1 : ℂ) ^ r * ∫ x in (0 : ℝ)..1, U r x * star (V r x) := by
  have hstep : ∀ t ≤ r,
      ∫ x in (0 : ℝ)..1, U (2 * r) x * star (V 0 x) =
        (-1 : ℂ) ^ t * ∫ x in (0 : ℝ)..1, U (2 * r - t) x * star (V t x) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      rw [ih (by omega)]
      have hsub : 2 * r - t = (2 * r - (t + 1)) + 1 := by omega
      have h1 : ∫ x in (0 : ℝ)..1, U (2 * r - t) x * star (V t x) =
          ∫ x in (0 : ℝ)..1, star (V t x) * U ((2 * r - (t + 1)) + 1) x := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        rw [hsub, mul_comm]
      rw [h1]
      have hdu : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun y => star (V t y)) (star (V (t + 1) x)) x :=
        fun x _ => (hV t (by omega) x).star
      have hdv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (U (2 * r - (t + 1))) (U ((2 * r - (t + 1)) + 1) x) x :=
        fun x _ => hU (2 * r - (t + 1)) (by omega) x
      have hu' : IntervalIntegrable (fun y => star (V (t + 1) y)) volume (0 : ℝ) 1 :=
        (continuous_star.comp (hVc (t + 1) (by omega))).intervalIntegrable 0 1
      have hv' : IntervalIntegrable (U ((2 * r - (t + 1)) + 1)) volume (0 : ℝ) 1 :=
        (hUc ((2 * r - (t + 1)) + 1) (by omega)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hdu hdv hu' hv']
      have hk_eq : 2 * r - (t + 1) = r + (r - (t + 1)) := by omega
      have hbc_t := hbc (r - (t + 1)) (by omega)
      rw [← hk_eq] at hbc_t
      rw [hbc_t.1, hbc_t.2, mul_zero, mul_zero, sub_self, zero_sub]
      have hcomm : ∫ x in (0 : ℝ)..1, star (V (t + 1) x) * U (2 * r - (t + 1)) x =
          ∫ x in (0 : ℝ)..1, U (2 * r - (t + 1)) x * star (V (t + 1) x) :=
        intervalIntegral.integral_congr fun x _ => mul_comm _ _
      rw [hcomm, pow_succ]
      ring
  have h := hstep r (le_refl r)
  simpa [show 2 * r - r = r by omega] using h

/-- Integral of `‖f x‖^2` on `[0, 1]` is strictly positive if `f` is continuous and nonzero somewhere on `[0, 1]`. -/
private lemma integral_norm_sq_pos_of_ne_zero {f : ℝ → ℂ} (hf : Continuous f)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) (hfx₀ : f x₀ ≠ 0) :
    0 < ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hcont : Continuous (fun x => ‖f x‖ ^ 2) := (hf.norm).pow 2
  have hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ‖f x‖ ^ 2 := fun x _ => sq_nonneg _
  have hpos_x₀ : 0 < ‖f x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hfx₀)
  have hopen : IsOpen {x : ℝ | 0 < ‖f x‖ ^ 2} := isOpen_lt continuous_const hcont
  obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp hopen x₀ hpos_x₀
  -- Find a subinterval `[a, b] ⊆ Ioc 0 1 ∩ ball x₀ δ` with `a < b`
  let a : ℝ := max 0 (x₀ - δ / 2)
  let b : ℝ := min 1 (x₀ + δ / 2)
  have hab : a < b := by
    simp only [a, b, max_lt_iff, lt_min_iff]
    constructor <;> constructor <;> linarith [hx₀.1, hx₀.2]
  have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx; exact ⟨le_trans (le_max_left _ _) hx.1, le_trans hx.2 (min_le_left _ _)⟩
  have hsub_ball : Set.Icc a b ⊆ ball x₀ δ := by
    intro x hx
    rw [mem_ball, Real.dist_eq, abs_lt]
    have h1 : x₀ - δ / 2 ≤ x := le_trans (le_max_right _ _) hx.1
    have h2 : x ≤ x₀ + δ / 2 := le_trans hx.2 (min_le_right _ _)
    constructor <;> linarith
  have hcompact : IsCompact (Set.Icc a b) := isCompact_Icc
  have hne : (Set.Icc a b).Nonempty := ⟨a, le_refl a, hab.le⟩
  obtain ⟨xm, hxm, hmin⟩ := hcompact.exists_isMinOn hne hcont.continuousOn
  have hm_pos : 0 < ‖f xm‖ ^ 2 := hδ (hsub_ball hxm)
  have hint_Ioc : IntegrableOn (fun x => ‖f x‖ ^ 2) (Set.Ioc 0 1) volume :=
    hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsub_Ioc : Set.Ioc a b ⊆ Set.Ioc 0 1 := by
    intro x hx; exact ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, le_trans hx.2 (min_le_left _ _)⟩
  have h1 : ∫ x in Set.Ioc a b, ‖f x‖ ^ 2 ≤ ∫ x in Set.Ioc 0 1, ‖f x‖ ^ 2 :=
    setIntegral_mono_set hint_Ioc (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (Filter.Eventually.of_forall hsub_Ioc)
  have h2 : ∫ x in Set.Ioc a b, ‖f xm‖ ^ 2 ≤ ∫ x in Set.Ioc a b, ‖f x‖ ^ 2 := by
    refine setIntegral_mono_on (integrableOn_const (by simp))
      (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      measurableSet_Ioc fun x hx => hmin ⟨hx.1.le, hx.2⟩
  have h3 : ∫ x in Set.Ioc a b, ‖f xm‖ ^ 2 = (b - a) * ‖f xm‖ ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab.le]
  have hpos : 0 < (b - a) * ‖f xm‖ ^ 2 := mul_pos (sub_pos.mpr hab) hm_pos
  linarith

private lemma integral_mul_star_eq_ofReal (f : ℝ → ℂ) :
    ∫ x in (0 : ℝ)..1, f x * star (f x) = ((∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  have hpt : ∀ x : ℝ, f x * star (f x) = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hpt]
  exact intervalIntegral.integral_ofReal

/-- Every nonzero root `w` of `Delta r` satisfies `w^(2r) ∈ (0, ∞)`. -/
lemma Delta_zero_pow_two_r_pos {r : ℕ} (hr : 1 ≤ r) {w : ℂ} (hw0 : w ≠ 0) (hd : Delta r w = 0) :
    ∃ t : ℝ, 0 < t ∧ w ^ (2 * r) = (t : ℂ) := by
  obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  let U := expSumDeriv r w c
  have hbc : ∀ k < r, U (r + k) 0 = 0 ∧ U (r + k) 1 = 0 := by
    intro k hk
    constructor
    · rw [show U (r + k) 0 = expSumDeriv r w c (r + (⟨k, hk⟩ : Fin r).val) 0 from rfl,
        expSumDeriv_zero_eq_Nmat, hc_mul, Pi.zero_apply, mul_zero]
    · rw [show U (r + k) 1 = expSumDeriv r w c (r + (⟨k, hk⟩ : Fin r).val) 1 from rfl,
        expSumDeriv_one_eq_Nmat, hc_mul, Pi.zero_apply, mul_zero]
  have hibp := ibp_r U U
    (fun m _ x => hasDerivAt_expSumDeriv r w c m x)
    (fun m _ x => hasDerivAt_expSumDeriv r w c m x)
    (fun m _ => continuous_expSumDeriv r w c m)
    (fun m _ => continuous_expSumDeriv r w c m)
    hbc
  have hode : ∫ x in (0 : ℝ)..1, U (2 * r) x * star (U 0 x) =
      (-1 : ℂ) ^ r * w ^ (2 * r) * ∫ x in (0 : ℝ)..1, U 0 x * star (U 0 x) := by
    have hpt : ∀ x : ℝ, U (2 * r) x * star (U 0 x) =
        (-1 : ℂ) ^ r * w ^ (2 * r) * (U 0 x * star (U 0 x)) := by
      intro x
      dsimp only [U]
      rw [expSumDeriv_two_r hr, expSumDeriv_zero]
      ring
    simp_rw [hpt]
    exact intervalIntegral.integral_const_mul _ _
  have hrel : w ^ (2 * r) * ((∫ x in (0 : ℝ)..1, ‖U 0 x‖ ^ 2 : ℝ) : ℂ) =
      ((∫ x in (0 : ℝ)..1, ‖U r x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_mul_star_eq_ofReal (U 0), ← integral_mul_star_eq_ofReal (U r)]
    have h1 : (-1 : ℂ) ^ r * (w ^ (2 * r) * ∫ x in (0 : ℝ)..1, U 0 x * star (U 0 x)) =
        (-1 : ℂ) ^ r * ∫ x in (0 : ℝ)..1, U r x * star (U r x) := by
      rw [← mul_assoc, ← hode, hibp]
    exact mul_left_cancel₀ (pow_ne_zero r (by norm_num)) h1
  -- `U 0 = expSum r w c` is not identically zero on `[0, 1]`
  have hU0_ne : ∃ x₀ ∈ Set.Icc (0 : ℝ) 1, U 0 x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hinj : Set.InjOn (fun j : Fin (2 * r) => w * zeta r j.val)
        ((Finset.univ : Finset (Fin (2 * r))) : Set (Fin (2 * r))) := by
      intro a _ b _ hab
      exact zeta_injOn hr (mul_left_cancel₀ hw0 hab)
    have hc0 := exp_linear_independent_Icc (Finset.univ : Finset (Fin (2 * r)))
      (fun j : Fin (2 * r) => w * zeta r j.val) c hinj
      (fun x hx => by
        have hx' := hall x hx
        simpa only [U, expSumDeriv_zero, expSum] using hx')
    exact hc_ne (funext fun j => hc0 j (Finset.mem_univ j))
  obtain ⟨x₀, hx₀, hfx₀⟩ := hU0_ne
  have hden_pos : 0 < ∫ x in (0 : ℝ)..1, ‖U 0 x‖ ^ 2 :=
    integral_norm_sq_pos_of_ne_zero (continuous_expSumDeriv r w c 0) hx₀ hfx₀
  have hnum_nonneg : 0 ≤ ∫ x in (0 : ℝ)..1, ‖U r x‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  let t : ℝ := (∫ x in (0 : ℝ)..1, ‖U r x‖ ^ 2) / (∫ x in (0 : ℝ)..1, ‖U 0 x‖ ^ 2)
  have hw_eq : w ^ (2 * r) = (t : ℂ) := by
    have hden_ne : ((∫ x in (0 : ℝ)..1, ‖U 0 x‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hden_pos.ne'
    dsimp only [t]
    rw [Complex.ofReal_div]
    exact eq_div_of_mul_eq hden_ne hrel
  have ht_pos : 0 < t := by
    have ht_nn : 0 ≤ t := div_nonneg hnum_nonneg hden_pos.le
    have ht_ne : t ≠ 0 := by
      intro ht0
      rw [ht0, Complex.ofReal_zero] at hw_eq
      exact pow_ne_zero (2 * r) hw0 hw_eq
    exact lt_of_le_of_ne ht_nn ht_ne.symm
  exact ⟨t, ht_pos, hw_eq⟩

/-- Every nonzero root `w` of `Delta r` lies on one of the `2r` rays `xiRot r ^ j * ‖w‖`. -/
lemma Delta_zero_on_ray {r : ℕ} (hr : 1 ≤ r) {w : ℂ} (hw0 : w ≠ 0) (hd : Delta r w = 0) :
    ∃ j : Fin (2 * r), w = xiRot r ^ j.val * (‖w‖ : ℂ) := by
  obtain ⟨t, ht, hpow⟩ := Delta_zero_pow_two_r_pos hr hw0 hd
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hnorm_pow : ‖w‖ ^ (2 * r) = t := by
    have h1 := congrArg norm hpow
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at h1
    exact h1
  let u : ℂ := w / (‖w‖ : ℂ)
  have hu_pow : u ^ (2 * r) = 1 := by
    dsimp only [u]
    rw [div_pow, hpow, ← hnorm_pow]
    push_cast
    exact div_self (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne'))
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnorm_pos,
      div_self hnorm_pos.ne']
  -- Since `‖u‖ = 1`, `u = exp (arg u * I)` and `u^(2r) = 1` implies `2r * arg u = 2πk`
  have hu_exp : Complex.exp ((u.arg : ℂ) * I) = u := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rw [hu_norm, Complex.ofReal_one, one_mul] at h
    exact h
  have hexp1 : Complex.exp ((((2 * r : ℕ) : ℂ) * ((u.arg : ℂ) * I))) = Complex.exp 0 := by
    rw [Complex.exp_nat_mul, hu_exp, hu_pow, Complex.exp_zero]
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp1
  obtain ⟨k, hk⟩ := hexp1
  have him := congrArg Complex.im hk
  simp only [zero_add, Complex.mul_im, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
    Nat.cast_mul, Nat.cast_ofNat, mul_zero, zero_mul, add_zero, zero_add, mul_one, sub_zero] at him
  -- `2 * r * u.arg = k * (2 * π)`
  have harg : u.arg = (k : ℝ) * Real.pi / (r : ℝ) := by
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hr0]
    linarith
  let j_nat : ℕ := (k % (2 * r : ℤ)).toNat
  have hj_lt : j_nat < 2 * r := by
    have hpos : (0 : ℤ) < (2 * r : ℤ) := by omega
    have h1 := Int.emod_nonneg k hpos.ne'
    have h2 := Int.emod_lt_of_pos k hpos
    omega
  refine ⟨⟨j_nat, hj_lt⟩, ?_⟩
  have hmod : (j_nat : ℤ) = k % (2 * r : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
  have hxi : xiRot r ^ j_nat = u := by
    rw [← hu_exp]
    unfold xiRot
    rw [← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-(k / (2 * r : ℤ)), ?_⟩
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv : (k : ℤ) = (2 * r : ℤ) * (k / (2 * r : ℤ)) + (j_nat : ℤ) := by
      rw [hmod]; exact (Int.mul_ediv_add_emod k (2 * r : ℤ)).symm
    have hdivC : (k : ℂ) = 2 * (r : ℂ) * ((k / (2 * r : ℤ) : ℤ) : ℂ) + (j_nat : ℂ) := by
      exact_mod_cast hdiv
    rw [harg]
    push_cast
    rw [hdivC]
    field_simp [hr0]
    ring
  rw [hxi]
  dsimp only [u]
  exact (div_mul_cancel₀ w (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')).symm

/-- Entrywise derivative of `Nmat r w` with respect to `w`. -/
noncomputable def NmatDeriv (r : ℕ) (w : ℂ) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
  fun row col =>
    let z := zeta r col.val
    if row.val < r then 0
    else z ^ (row.val + 1) * Complex.exp (w * z)

lemma hasDerivAt_Nmat_entry (r : ℕ) (row col : Fin (2 * r)) (w : ℂ) :
    HasDerivAt (fun z => Nmat r z row col) (NmatDeriv r w row col) w := by
  unfold Nmat NmatDeriv
  dsimp only
  split_ifs
  · exact hasDerivAt_const w _
  · have h1 := ((hasDerivAt_id' w).mul_const (zeta r col.val)).cexp.const_mul (zeta r col.val ^ row.val)
    refine h1.congr_deriv ?_
    rw [pow_succ]; ring

/-- No root chain at a positive real root `w₀ > 0`:
if `Nmat r w₀ *ᵥ c₀ = 0` and `Nmat r w₀ *ᵥ c₁ + NmatDeriv r w₀ *ᵥ c₀ = 0`, then `c₀ = 0`. -/
private lemma no_root_chain_of_pos {r : ℕ} (hr : 1 ≤ r) {w₀ : ℝ} (hw₀ : 0 < w₀)
    {c₀ c₁ : Fin (2 * r) → ℂ}
    (h0 : Nmat r (w₀ : ℂ) *ᵥ c₀ = 0)
    (h1 : Nmat r (w₀ : ℂ) *ᵥ c₁ + NmatDeriv r (w₀ : ℂ) *ᵥ c₀ = 0) :
    c₀ = 0 := by
  let w : ℂ := (w₀ : ℂ)
  let U0 := expSumDeriv r w c₀
  let term1 : Fin (2 * r) → ℕ → ℝ → ℂ := fun j k x =>
    c₀ j * ((k : ℂ) * w ^ (k - 1) * zeta r j.val ^ k +
      w ^ k * zeta r j.val ^ (k + 1) * (x : ℂ)) *
      Complex.exp (w * zeta r j.val * (x : ℂ))
  let U1 : ℕ → ℝ → ℂ := fun k x =>
    expSumDeriv r w c₁ k x + ∑ j : Fin (2 * r), term1 j k x
  have hderiv_term1 : ∀ j k x, HasDerivAt (term1 j k) (term1 j (k + 1) x) x := by
    intro j k x
    let z := zeta r j.val
    have hpoly : HasDerivAt
        (fun t : ℝ => c₀ j * ((k : ℂ) * w ^ (k - 1) * z ^ k + w ^ k * z ^ (k + 1) * (t : ℂ)))
        (c₀ j * (w ^ k * z ^ (k + 1))) x := by
      have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
      have hlin := (ht.const_mul (w ^ k * z ^ (k + 1))).const_add ((k : ℂ) * w ^ (k - 1) * z ^ k)
      simpa using hlin.const_mul (c₀ j)
    have hexp := hasDerivAt_exp_mul_ofReal (w * z) x
    have hmul := hpoly.mul hexp
    refine hmul.congr_deriv ?_
    dsimp only [term1, z]
    push_cast
    have hp1 : w ^ (k + 1) = w ^ k * w := pow_succ w k
    have hz1 : zeta r j.val ^ (k + 1) = zeta r j.val ^ k * zeta r j.val := pow_succ _ k
    have hz2 : zeta r j.val ^ (k + 2) = zeta r j.val ^ (k + 1) * zeta r j.val := pow_succ _ (k + 1)
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul, pow_one]
      ring
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      have hw : w ^ (k' + 1) = w ^ k' * w := pow_succ w k'
      rw [hp1, hz2, hz1, hw]
      ring
  have hU1_deriv : ∀ k x, HasDerivAt (U1 k) (U1 (k + 1) x) x := by
    intro k x
    exact (hasDerivAt_expSumDeriv r w c₁ k x).add (HasDerivAt.fun_sum fun j _ => hderiv_term1 j k x)
  have hU1_cont : ∀ k, Continuous (U1 k) := fun k =>
    continuous_iff_continuousAt.mpr fun x => (hU1_deriv k x).continuousAt
  -- Boundary conditions for U0
  have hbc0 : ∀ k < r, U0 (r + k) 0 = 0 ∧ U0 (r + k) 1 = 0 := by
    intro k hk
    constructor
    · rw [show U0 (r + k) 0 = expSumDeriv r w c₀ (r + (⟨k, hk⟩ : Fin r).val) 0 from rfl,
        expSumDeriv_zero_eq_Nmat, h0, Pi.zero_apply, mul_zero]
    · rw [show U0 (r + k) 1 = expSumDeriv r w c₀ (r + (⟨k, hk⟩ : Fin r).val) 1 from rfl,
        expSumDeriv_one_eq_Nmat, h0, Pi.zero_apply, mul_zero]
  -- Boundary conditions for U1
  have hbc1 : ∀ k < r, U1 (r + k) 0 = 0 ∧ U1 (r + k) 1 = 0 := by
    intro k hk
    let kf : Fin r := ⟨k, hk⟩
    constructor
    · -- At x = 0: top r rows of NmatDeriv are 0, so (Nmat w *ᵥ c₁) k = 0 and (Nmat w *ᵥ c₀) k = 0
      have h1k := congrFun h1 ⟨k, by omega⟩
      simp only [Pi.add_apply, Pi.zero_apply] at h1k
      have hdk : (NmatDeriv r w *ᵥ c₀) ⟨k, by omega⟩ = 0 := by
        simp [Matrix.mulVec, dotProduct, NmatDeriv, hk]
      rw [hdk, add_zero] at h1k
      have h0k := congrFun h0 ⟨k, by omega⟩
      simp only [Pi.zero_apply] at h0k
      have hsum_t : (∑ j : Fin (2 * r), term1 j (r + k) 0) =
          ((r + k : ℕ) : ℂ) * w ^ (r + k - 1) * (Nmat r w *ᵥ c₀) ⟨k, by omega⟩ := by
        simp only [term1, Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero, mul_one,
          Matrix.mulVec, dotProduct, Nmat, hk, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      dsimp only [U1]
      rw [show expSumDeriv r w c₁ (r + k) 0 = expSumDeriv r w c₁ (r + kf.val) 0 from rfl,
        expSumDeriv_zero_eq_Nmat, hsum_t, h1k, h0k, mul_zero, mul_zero, add_zero]
    · -- At x = 1: combines `(Nmat w *ᵥ c₁ + NmatDeriv w *ᵥ c₀) (r + k) = 0` and `(Nmat w *ᵥ c₀) (r + k) = 0`
      have h1k := congrFun h1 ⟨r + k, by omega⟩
      simp only [Pi.add_apply, Pi.zero_apply] at h1k
      have h0k := congrFun h0 ⟨r + k, by omega⟩
      simp only [Pi.zero_apply] at h0k
      have hnot : ¬ (r + k < r) := by omega
      have hsum_t : (∑ j : Fin (2 * r), term1 j (r + k) 1) =
          ((r + k : ℕ) : ℂ) * w ^ (r + k - 1) * (Nmat r w *ᵥ c₀) ⟨r + k, by omega⟩ +
          w ^ (r + k) * (NmatDeriv r w *ᵥ c₀) ⟨r + k, by omega⟩ := by
        simp only [term1, Complex.ofReal_one, mul_one, Matrix.mulVec, dotProduct, Nmat, NmatDeriv,
          hnot, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      dsimp only [U1]
      rw [show expSumDeriv r w c₁ (r + k) 1 = expSumDeriv r w c₁ (r + kf.val) 1 from rfl,
        expSumDeriv_one_eq_Nmat, hsum_t, h0k, mul_zero, zero_add, ← mul_add, h1k, mul_zero]
  -- ODE identity: `(-1)^r * U1 (2*r) x - w^(2*r) * U1 0 x = 2 * r * w^(2*r - 1) * U0 0 x`
  have hode1 : ∀ x : ℝ, (-1 : ℂ) ^ r * U1 (2 * r) x - w ^ (2 * r) * U1 0 x =
      ((2 * r : ℕ) : ℂ) * w ^ (2 * r - 1) * U0 0 x := by
    intro x
    dsimp only [U1, U0]
    rw [expSumDeriv_two_r hr, expSumDeriv_zero, expSumDeriv_zero]
    have hsq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hpart_c1 : (-1 : ℂ) ^ r * ((-1 : ℂ) ^ r * w ^ (2 * r) * expSum r w c₁ x) -
        w ^ (2 * r) * expSum r w c₁ x = 0 := by
      rw [← mul_assoc, ← mul_assoc, hsq, one_mul, sub_self]
    have hpart_c0 : (-1 : ℂ) ^ r * (∑ j : Fin (2 * r), term1 j (2 * r) x) -
        w ^ (2 * r) * (∑ j : Fin (2 * r), term1 j 0 x) =
        ((2 * r : ℕ) : ℂ) * w ^ (2 * r - 1) * expSum r w c₀ x := by
      unfold expSum
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [term1]
      simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul, pow_one]
      have hz2r : zeta r j.val ^ (2 * r) = (-1 : ℂ) ^ r := zeta_pow_two_r hr j.val
      have hz2r1 : zeta r j.val ^ (2 * r + 1) = (-1 : ℂ) ^ r * zeta r j.val := by
        rw [pow_succ, hz2r]
      rw [hz2r, hz2r1]
      have : (-1 : ℂ) ^ r * (c₀ j * (((2 * r : ℕ) : ℂ) * w ^ (2 * r - 1) * (-1 : ℂ) ^ r +
          w ^ (2 * r) * ((-1 : ℂ) ^ r * zeta r j.val) * (x : ℂ)) *
          Complex.exp (w * zeta r j.val * (x : ℂ))) -
          w ^ (2 * r) * (c₀ j * (zeta r j.val * (x : ℂ)) * Complex.exp (w * zeta r j.val * (x : ℂ))) =
          ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) *
            (((2 * r : ℕ) : ℂ) * w ^ (2 * r - 1) * (c₀ j * Complex.exp (w * zeta r j.val * (x : ℂ)))) +
          ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r - 1) *
            (w ^ (2 * r) * c₀ j * zeta r j.val * (x : ℂ) * Complex.exp (w * zeta r j.val * (x : ℂ))) := by
        ring
      rw [this, hsq]
      ring
    linear_combination hpart_c1 + hpart_c0
  -- Integrate `((-1)^r * U1 (2*r) - w^(2*r) * U1 0) * star (U0 0)` on `0..1`
  have hibp1 := ibp_r U1 U0
    (fun m _ x => hU1_deriv m x)
    (fun m _ x => hasDerivAt_expSumDeriv r w c₀ m x)
    (fun m _ => hU1_cont m)
    (fun m _ => continuous_expSumDeriv r w c₀ m)
    hbc1
  have hibp2 := ibp_r U0 U1
    (fun m _ x => hasDerivAt_expSumDeriv r w c₀ m x)
    (fun m _ x => hU1_deriv m x)
    (fun m _ => continuous_expSumDeriv r w c₀ m)
    (fun m _ => hU1_cont m)
    hbc0
  have hint_conj : ∀ f : ℝ → ℂ,
      starRingEnd ℂ (∫ x in (0 : ℝ)..1, f x) = ∫ x in (0 : ℝ)..1, starRingEnd ℂ (f x) := by
    intro f
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← integral_conj]
  have hibp2_conj : ∫ x in (0 : ℝ)..1, U1 0 x * star (U0 (2 * r) x) =
      (-1 : ℂ) ^ r * ∫ x in (0 : ℝ)..1, U1 r x * star (U0 r x) := by
    have hconj := congrArg (starRingEnd ℂ) hibp2
    have h1 : starRingEnd ℂ (∫ x in (0 : ℝ)..1, U0 (2 * r) x * star (U1 0 x)) =
        ∫ x in (0 : ℝ)..1, U1 0 x * star (U0 (2 * r) x) := by
      rw [hint_conj]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp [mul_comm]
    have h2 : starRingEnd ℂ ((-1 : ℂ) ^ r * ∫ x in (0 : ℝ)..1, U0 r x * star (U1 r x)) =
        (-1 : ℂ) ^ r * ∫ x in (0 : ℝ)..1, U1 r x * star (U0 r x) := by
      rw [map_mul, map_pow, map_neg, map_one, hint_conj]
      congr 1
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp [mul_comm]
    rw [h1, h2] at hconj
    exact hconj
  have hlhs_zero : ∫ x in (0 : ℝ)..1,
      ((-1 : ℂ) ^ r * U1 (2 * r) x - w ^ (2 * r) * U1 0 x) * star (U0 0 x) = 0 := by
    have hsplit : ∫ x in (0 : ℝ)..1,
        ((-1 : ℂ) ^ r * U1 (2 * r) x - w ^ (2 * r) * U1 0 x) * star (U0 0 x) =
        (-1 : ℂ) ^ r * (∫ x in (0 : ℝ)..1, U1 (2 * r) x * star (U0 0 x)) -
        w ^ (2 * r) * (∫ x in (0 : ℝ)..1, U1 0 x * star (U0 0 x)) := by
      have hsub : ∀ x : ℝ, ((-1 : ℂ) ^ r * U1 (2 * r) x - w ^ (2 * r) * U1 0 x) * star (U0 0 x) =
          (-1 : ℂ) ^ r * (U1 (2 * r) x * star (U0 0 x)) -
          w ^ (2 * r) * (U1 0 x * star (U0 0 x)) := fun x => by ring
      simp_rw [hsub]
      have hi1 : IntervalIntegrable (fun x => (-1 : ℂ) ^ r * (U1 (2 * r) x * star (U0 0 x))) volume 0 1 :=
        (continuous_const.mul ((hU1_cont (2 * r)).mul (continuous_star.comp (continuous_expSumDeriv r w c₀ 0)))).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun x => w ^ (2 * r) * (U1 0 x * star (U0 0 x))) volume 0 1 :=
        (continuous_const.mul ((hU1_cont 0).mul (continuous_star.comp (continuous_expSumDeriv r w c₀ 0)))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hU0_ode : ∀ x : ℝ, w ^ (2 * r) * star (U0 0 x) = (-1 : ℂ) ^ r * star (U0 (2 * r) x) := by
      intro x
      have h := congrArg (starRingEnd ℂ) (expSumDeriv_two_r hr w c₀ x)
      simp only [map_mul, map_pow, map_neg, map_one, w, Complex.conj_ofReal] at h
      have hsq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      change w ^ (2 * r) * starRingEnd ℂ (expSumDeriv r w c₀ 0 x) =
        (-1 : ℂ) ^ r * starRingEnd ℂ (expSumDeriv r w c₀ (2 * r) x)
      rw [expSumDeriv_zero, h]
      linear_combination -(w ^ (2 * r) * starRingEnd ℂ (expSum r w c₀ x)) * hsq
    have hterm2 : w ^ (2 * r) * (∫ x in (0 : ℝ)..1, U1 0 x * star (U0 0 x)) =
        (-1 : ℂ) ^ r * (∫ x in (0 : ℝ)..1, U1 0 x * star (U0 (2 * r) x)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have hx := hU0_ode x
      linear_combination U1 0 x * hx
    rw [hsplit, hterm2, hibp1, hibp2_conj, sub_self]
  have hrhs_eq : ∫ x in (0 : ℝ)..1,
      ((-1 : ℂ) ^ r * U1 (2 * r) x - w ^ (2 * r) * U1 0 x) * star (U0 0 x) =
      ((2 * r : ℕ) : ℂ) * w ^ (2 * r - 1) * ((∫ x in (0 : ℝ)..1, ‖U0 0 x‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hode1, mul_assoc, intervalIntegral.integral_const_mul, integral_mul_star_eq_ofReal]
  rw [hrhs_eq] at hlhs_zero
  have hcoeff_ne : ((2 * r : ℕ) : ℂ) * w ^ (2 * r - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hw₀.ne'))
  have hint0 : (∫ x in (0 : ℝ)..1, ‖U0 0 x‖ ^ 2 : ℝ) = 0 :=
    Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hlhs_zero).resolve_left hcoeff_ne)
  by_contra hc₀_ne
  have hU0_ne : ∃ x₀ ∈ Set.Icc (0 : ℝ) 1, U0 0 x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hw_ne : w ≠ 0 := Complex.ofReal_ne_zero.mpr hw₀.ne'
    have hinj : Set.InjOn (fun j : Fin (2 * r) => w * zeta r j.val)
        ((Finset.univ : Finset (Fin (2 * r))) : Set (Fin (2 * r))) := by
      intro a _ b _ hab
      exact zeta_injOn hr (mul_left_cancel₀ hw_ne hab)
    have hc0 := exp_linear_independent_Icc (Finset.univ : Finset (Fin (2 * r)))
      (fun j : Fin (2 * r) => w * zeta r j.val) c₀ hinj
      (fun x hx => by
        have hx' := hall x hx
        simpa only [U0, expSumDeriv_zero, expSum] using hx')
    exact hc₀_ne (funext fun j => hc0 j (Finset.mem_univ j))
  obtain ⟨x₀, hx₀, hfx₀⟩ := hU0_ne
  have hpos := integral_norm_sq_pos_of_ne_zero (continuous_expSumDeriv r w c₀ 0) hx₀ hfx₀
  linarith

/-- For every positive real `w₀ > 0`, the analytic order of `Delta r` at `w₀` equals the
geometric nullity `finrank ℂ (ker (Nmat r w₀))`. -/
lemma analyticOrderAt_Delta_eq_nullity {r : ℕ} (hr : 1 ≤ r) {w₀ : ℝ} (hw₀ : 0 < w₀) :
    analyticOrderAt (Delta r) (w₀ : ℂ) =
      (Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (Nmat r (w₀ : ℂ)))) : ℕ) := by
  let w : ℂ := (w₀ : ℂ)
  let K : Submodule ℂ (Fin (2 * r) → ℂ) := LinearMap.ker (Matrix.mulVecLin (Nmat r w))
  let k : ℕ := Module.finrank ℂ K
  obtain ⟨L, hKL⟩ := Submodule.exists_isCompl K
  let l : ℕ := Module.finrank ℂ L
  have hkl : k + l = 2 * r := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hKL
    simpa [k, l, Module.finrank_pi] using h1
  have hbasis_exists : ∃ (P : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ),
      P.det ≠ 0 ∧
      (∀ col : Fin (2 * r), col.val < k → (fun row => P row col) ∈ K) ∧
      (∀ col : Fin (2 * r), ¬ col.val < k → (fun row => P row col) ∈ L) := by
    let bK : Module.Basis (Fin k) ℂ K := Module.finBasis ℂ K
    let bL : Module.Basis (Fin l) ℂ L := Module.finBasis ℂ L
    let eKL : Fin k ⊕ Fin l ≃ Fin (2 * r) := finSumFinEquiv.trans (finCongr hkl)
    let eProd : (K × L) ≃ₗ[ℂ] (Fin (2 * r) → ℂ) := Submodule.prodEquivOfIsCompl K L hKL
    let b : Module.Basis (Fin (2 * r)) ℂ (Fin (2 * r) → ℂ) :=
      ((bK.prod bL).map eProd).reindex eKL
    let P : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ := fun row col => b col row
    refine ⟨P, ?_, ?_, ?_⟩
    · intro h0
      obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have hsum : ∑ col : Fin (2 * r), v col • b col = 0 := by
        ext row
        have hrow := congrFun hv0 row
        simpa [Matrix.mulVec, dotProduct, P, Finset.sum_apply, mul_comm] using hrow
      exact hv_ne (funext (Fintype.linearIndependent_iff.mp b.linearIndependent v hsum))
    · intro col hlt
      have hcol : eKL (Sum.inl ⟨col.val, hlt⟩) = col := by ext; simp [eKL]
      have hb_eq : (fun row => P row col) = b col := rfl
      rw [hb_eq, ← hcol]
      simp only [b, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
        eProd, Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply_inl_fst,
        Module.Basis.prod_apply_inl_snd, ZeroMemClass.coe_zero, add_zero]
      exact (bK ⟨col.val, hlt⟩).2
    · intro col hge
      have hltl : col.val - k < l := by omega
      have hcol : eKL (Sum.inr ⟨col.val - k, hltl⟩) = col := by ext; simp [eKL]; omega
      have hb_eq : (fun row => P row col) = b col := rfl
      rw [hb_eq, ← hcol]
      simp only [b, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
        eProd, Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply_inr_fst,
        Module.Basis.prod_apply_inr_snd, ZeroMemClass.coe_zero, zero_add]
      exact (bL ⟨col.val - k, hltl⟩).2
  obtain ⟨P, hP_det, hP_K, hP_L⟩ := hbasis_exists
  have hP_mulVec : ∀ v : Fin (2 * r) → ℂ, P *ᵥ v = ∑ col : Fin (2 * r), v col • (fun row => P row col) := by
    intro v
    ext row
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  let M : ℂ → Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ := fun z => Nmat r z * P
  have hM_an : ∀ row col, AnalyticAt ℂ (fun z => M z row col) w := by
    intro row col
    simp only [M, Matrix.mul_apply]
    refine Finset.analyticAt_fun_sum Finset.univ fun j _ => ?_
    refine AnalyticAt.mul ?_ analyticAt_const
    unfold Nmat
    dsimp only
    split_ifs
    · exact analyticAt_const
    · exact analyticAt_const.mul ((analyticAt_id.mul analyticAt_const).cexp)
  have hM_deriv : ∀ row col, HasDerivAt (fun z => M z row col) ((NmatDeriv r w * P) row col) w := by
    intro row col
    simp only [M, Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_Nmat_entry r row j w).mul_const (P j col)
  have hM_zero_col : ∀ row (col : Fin (2 * r)), col.val < k → M w row col = 0 := by
    intro row col hlt
    have hK := hP_K col hlt
    rw [LinearMap.mem_ker] at hK
    have hrow := congrFun hK row
    simp only [M, Matrix.mul_apply]
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hrow
  let B : ℂ → Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ := fun z row col =>
    if col.val < k then dslope (fun u => M u row col) w z else M z row col
  have hB_an : ∀ row col, AnalyticAt ℂ (fun z => B z row col) w := by
    intro row col
    dsimp only [B]
    split_ifs
    · obtain ⟨p, hp⟩ := hM_an row col
      exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
    · exact hM_an row col
  have hM_eq_B : ∀ z : ℂ, M z = B z * Matrix.diagonal (fun col : Fin (2 * r) =>
      if col.val < k then z - w else 1) := by
    intro z
    ext row col
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    dsimp only [B]
    split_ifs with hlt
    · have hds := sub_smul_dslope (fun u => M u row col) w z
      rw [hM_zero_col row col hlt, sub_zero, smul_eq_mul, mul_comm] at hds
      exact hds.symm
    · ring
  have hB_w : ∀ row col : Fin (2 * r),
      B w row col = if col.val < k then (NmatDeriv r w * P) row col else (Nmat r w * P) row col := by
    intro row col
    dsimp only [B]
    split_ifs with hlt
    · rw [dslope_same, (hM_deriv row col).deriv]
    · rfl
  have hB_det_ne : (B w).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    let v0 : Fin (2 * r) → ℂ := fun col => if col.val < k then v col else 0
    let v1 : Fin (2 * r) → ℂ := fun col => if col.val < k then 0 else v col
    let c0 : Fin (2 * r) → ℂ := P *ᵥ v0
    let c1 : Fin (2 * r) → ℂ := P *ᵥ v1
    have hc0_K : c0 ∈ K := by
      rw [show c0 = ∑ col : Fin (2 * r), v0 col • (fun row => P row col) from hP_mulVec v0]
      refine Submodule.sum_mem K fun col _ => ?_
      dsimp only [v0]
      split_ifs with hlt
      · exact Submodule.smul_mem K _ (hP_K col hlt)
      · rw [zero_smul]; exact K.zero_mem
    have hc1_L : c1 ∈ L := by
      rw [show c1 = ∑ col : Fin (2 * r), v1 col • (fun row => P row col) from hP_mulVec v1]
      refine Submodule.sum_mem L fun col _ => ?_
      dsimp only [v1]
      split_ifs with hlt
      · rw [zero_smul]; exact L.zero_mem
      · exact Submodule.smul_mem L _ (hP_L col hlt)
    have hchain : Nmat r w *ᵥ c1 + NmatDeriv r w *ᵥ c0 = 0 := by
      ext row
      have hrow := congrFun hv0 row
      have h1 : (Nmat r w *ᵥ c1) row = ∑ col : Fin (2 * r), (Nmat r w * P) row col * v1 col := by
        dsimp only [c1]
        rw [Matrix.mulVec_mulVec]
        rfl
      have h2 : (NmatDeriv r w *ᵥ c0) row = ∑ col : Fin (2 * r), (NmatDeriv r w * P) row col * v0 col := by
        dsimp only [c0]
        rw [Matrix.mulVec_mulVec]
        rfl
      simp only [Pi.add_apply, Pi.zero_apply]
      rw [h1, h2, ← Finset.sum_add_distrib]
      rw [show (0 : ℂ) = (B w *ᵥ v) row from hrow.symm]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun col _ => ?_
      rw [hB_w row col]
      dsimp only [v0, v1]
      split_ifs <;> ring
    have hc0_eq0 : c0 = 0 := no_root_chain_of_pos hr hw₀ (LinearMap.mem_ker.mp hc0_K) hchain
    have hc1_K : c1 ∈ K := by
      rw [hc0_eq0, Matrix.mulVec_zero, add_zero] at hchain
      exact LinearMap.mem_ker.mpr hchain
    have hc1_eq0 : c1 = 0 := by
      have hmem : c1 ∈ K ⊓ L := ⟨hc1_K, hc1_L⟩
      rw [hKL.inf_eq_bot] at hmem
      exact hmem
    have hPv : P *ᵥ v = 0 := by
      have hv_split : v = v0 + v1 := by
        ext col; dsimp [v0, v1]; split_ifs <;> simp
      rw [hv_split, Matrix.mulVec_add, show P *ᵥ v0 = c0 from rfl, show P *ᵥ v1 = c1 from rfl,
        hc0_eq0, hc1_eq0, add_zero]
    exact hv_ne (Matrix.eq_zero_of_mulVec_eq_zero hP_det hPv)
  let Q : ℂ → ℂ := fun z => P.det⁻¹ * (B z).det
  have hQ_an : AnalyticAt ℂ Q w := by
    unfold Q
    refine AnalyticAt.mul analyticAt_const ?_
    simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    refine Finset.analyticAt_fun_sum Finset.univ fun σ _ => ?_
    refine AnalyticAt.mul analyticAt_const ?_
    exact Finset.analyticAt_fun_prod Finset.univ fun i _ => hB_an (σ i) i
  have hQ_ne : Q w ≠ 0 := mul_ne_zero (inv_ne_zero hP_det) hB_det_ne
  rw [(analyticOnNhd_Delta r w (Set.mem_univ _)).analyticOrderAt_eq_natCast]
  refine ⟨Q, hQ_an, hQ_ne, Filter.Eventually.of_forall fun z => ?_⟩
  have hdiag : (∏ col : Fin (2 * r), if col.val < k then z - w else 1) = (z - w) ^ k := by
    rw [← Finset.prod_filter]
    have hcard : (Finset.univ.filter fun col : Fin (2 * r) => col.val < k).card = k := by
      have hle : k ≤ 2 * r := by omega
      have hbij : Finset.univ.filter (fun col : Fin (2 * r) => col.val < k) =
          Finset.univ.image (fun j : Fin k => (⟨j.val, by omega⟩ : Fin (2 * r))) := by
        ext col
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hlt; exact ⟨⟨col.val, hlt⟩, rfl⟩
        · rintro ⟨j, rfl⟩; exact j.isLt
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
    rw [Finset.prod_const, hcard]
  have hdet_M : (M z).det = (B z).det * (z - w) ^ k := by
    rw [hM_eq_B z, Matrix.det_mul, Matrix.det_diagonal, hdiag]
  have hdet_MP : (M z).det = Delta r z * P.det := by
    unfold M Delta; rw [Matrix.det_mul]
  have hDelta : Delta r z = (z - w) ^ k * Q z := by
    dsimp only [Q]
    have h1 := congrArg (· * P.det⁻¹) hdet_MP
    rw [mul_assoc, mul_inv_cancel₀ hP_det, mul_one, hdet_M] at h1
    rw [← h1]; ring
  simpa [smul_eq_mul] using hDelta

/-! ### Section 2D: Uniform Asymptotic Approximation and Exact Positive Root Counting -/

/-- Top-left block `A_top r j m = ζ_m^(r + j)` in the positive-real sector limit. -/
private noncomputable def Atop (r : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  fun j m => zeta r m.val ^ (r + j.val)

/-- Bottom-right block `A_bot r j m = ζ_{r + m}^(r + j)`. -/
private noncomputable def Abot (r : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  fun j m => zeta r (r + m.val) ^ (r + j.val)

/-- Swapped top-left block `B_top` with column `0` replaced by `ζ_r`. -/
private noncomputable def Btop (r : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  fun j m => (if m.val = 0 then zeta r r else zeta r m.val) ^ (r + j.val)

/-- Swapped bottom-right block `B_bot` with column `0` replaced by `ζ_0`. -/
private noncomputable def Bbot (r : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  fun j m => (if m.val = 0 then zeta r 0 else zeta r (r + m.val)) ^ (r + j.val)

/-- Nonzero asymptotic proportionality constant `c0 r = (-1)^r * det(Atop r) * det(Abot r)`. -/
noncomputable def c0 (r : ℕ) : ℂ := (-1 : ℂ) ^ r * (Atop r).det * (Abot r).det

private lemma det_Abot_eq {r : ℕ} (hr : 1 ≤ r) :
    (Abot r).det = (∏ j : Fin r, (-1 : ℂ) ^ (r + j.val)) * (Atop r).det := by
  have hmat : Abot r = Matrix.diagonal (fun j : Fin r => (-1 : ℂ) ^ (r + j.val)) * Atop r := by
    ext j m
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Abot, Atop]
    rw [show r + m.val = m.val + r by omega, zeta_add_r hr, neg_eq_neg_one_mul, mul_pow]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]

private lemma det_Bbot_eq {r : ℕ} (hr : 1 ≤ r) :
    (Bbot r).det = (∏ j : Fin r, (-1 : ℂ) ^ (r + j.val)) * (Btop r).det := by
  have hmat : Bbot r = Matrix.diagonal (fun j : Fin r => (-1 : ℂ) ^ (r + j.val)) * Btop r := by
    ext j m
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Bbot, Btop]
    split_ifs with hm0
    · have hz : zeta r 0 = -zeta r r := by
        have := zeta_add_r hr 0
        rw [zero_add] at this
        rw [this, neg_neg]
      rw [hz, neg_eq_neg_one_mul, mul_pow]
    · rw [show r + m.val = m.val + r by omega, zeta_add_r hr, neg_eq_neg_one_mul, mul_pow]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]

private lemma det_Atop_ne_zero {r : ℕ} (hr : 1 ≤ r) : (Atop r).det ≠ 0 := by
  have hmat : Atop r = (Matrix.vandermonde (fun m : Fin r => zeta r m.val))ᵀ *
      Matrix.diagonal (fun m : Fin r => zeta r m.val ^ r) := by
    ext j m
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply, Matrix.vandermonde_apply, Atop]
    rw [pow_add, mul_comm]
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun m _ => pow_ne_zero r (zeta_ne_zero r m.val))
  rw [Matrix.det_vandermonde_ne_zero_iff]
  intro a b hab
  have hfin : (⟨a.val, by omega⟩ : Fin (2 * r)) = ⟨b.val, by omega⟩ := zeta_injOn hr hab
  exact Fin.ext (by simpa using congrArg Fin.val hfin)

lemma c0_ne_zero {r : ℕ} (hr : 1 ≤ r) : c0 r ≠ 0 := by
  unfold c0
  rw [det_Abot_eq hr]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero r (by norm_num)) (det_Atop_ne_zero hr)) ?_
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (by norm_num))
    (det_Atop_ne_zero hr)

/-- The key Vandermonde swap identity: `-(det Btop * det Bbot) = (-1)^r * (det Atop * det Abot)`. -/
private lemma neg_det_Btop_mul_Bbot_eq {r : ℕ} (hr : 1 ≤ r) :
    -((Btop r).det * (Bbot r).det) = (-1 : ℂ) ^ r * ((Atop r).det * (Abot r).det) := by
  rw [det_Abot_eq hr, det_Bbot_eq hr]
  have hsq_B : (Btop r).det ^ 2 = (-1 : ℂ) ^ (r - 1) * (Atop r).det ^ 2 := by
    let vA : Fin r → ℂ := fun m => zeta r m.val
    let vB : Fin r → ℂ := fun m => if m.val = 0 then zeta r r else zeta r m.val
    have hA : (Atop r).det = (Matrix.vandermonde vA).det * ∏ m : Fin r, vA m ^ r := by
      have hmat : Atop r = (Matrix.vandermonde vA)ᵀ * Matrix.diagonal (fun m : Fin r => vA m ^ r) := by
        ext j m
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply, Matrix.vandermonde_apply, Atop, vA]
        rw [pow_add, mul_comm]
      rw [hmat, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    have hB : (Btop r).det = (Matrix.vandermonde vB).det * ∏ m : Fin r, vB m ^ r := by
      have hmat : Btop r = (Matrix.vandermonde vB)ᵀ * Matrix.diagonal (fun m : Fin r => vB m ^ r) := by
        ext j m
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply, Matrix.vandermonde_apply, Btop, vB]
        rw [pow_add, mul_comm]
      rw [hmat, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    have hdiag_ratio : (∏ m : Fin r, vB m ^ r) = (-1 : ℂ) ^ r * (∏ m : Fin r, vA m ^ r) := by
      let m0 : Fin r := ⟨0, by omega⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun m => vB m ^ r) (Finset.mem_univ m0),
        ← Finset.mul_prod_erase Finset.univ (fun m => vA m ^ r) (Finset.mem_univ m0)]
      have h0 : vB m0 ^ r = (-1 : ℂ) ^ r * vA m0 ^ r := by
        simp only [vB, vA, m0, ↓reduceIte]
        have hz : zeta r r = -zeta r 0 := by simpa using zeta_add_r hr 0
        rw [hz, neg_eq_neg_one_mul, mul_pow]
      have herase : ∏ m ∈ Finset.univ.erase m0, vB m ^ r = ∏ m ∈ Finset.univ.erase m0, vA m ^ r := by
        refine Finset.prod_congr rfl fun m hm => ?_
        have hne : m.val ≠ 0 := fun h0' => (Finset.ne_of_mem_erase hm) (Fin.ext h0')
        simp [vB, vA, hne]
      rw [h0, herase, mul_assoc]
    -- Compare Vandermonde determinants
    let s : Finset (Fin r) := Finset.Ioi ⟨0, by omega⟩
    have hvand_rel :
        (Matrix.vandermonde vB).det * (∏ j ∈ s, (xiRot r ^ j.val - 1)) =
        (Matrix.vandermonde vA).det * (∏ j ∈ s, (xiRot r ^ j.val + 1)) := by
      rw [Matrix.det_vandermonde, Matrix.det_vandermonde]
      let m0 : Fin r := ⟨0, by omega⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun i => ∏ j ∈ Finset.Ioi i, (vB j - vB i)) (Finset.mem_univ m0),
        ← Finset.mul_prod_erase Finset.univ (fun i => ∏ j ∈ Finset.Ioi i, (vA j - vA i)) (Finset.mem_univ m0)]
      have hrest : (∏ i ∈ Finset.univ.erase m0, ∏ j ∈ Finset.Ioi i, (vB j - vB i)) =
          (∏ i ∈ Finset.univ.erase m0, ∏ j ∈ Finset.Ioi i, (vA j - vA i)) := by
        refine Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun j hj => ?_
        have hi0 : i.val ≠ 0 := fun h0' => (Finset.ne_of_mem_erase hi) (Fin.ext h0')
        have hj0 : j.val ≠ 0 := by
          have hlt : i.val < j.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
          omega
        simp [vB, vA, hi0, hj0]
      have hfirst : (∏ j ∈ s, (vB j - vB m0)) * (∏ j ∈ s, (xiRot r ^ j.val - 1)) =
          (∏ j ∈ s, (vA j - vA m0)) * (∏ j ∈ s, (xiRot r ^ j.val + 1)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hj0 : j.val ≠ 0 := by
          have hlt : (0 : ℕ) < j.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
          omega
        have hz_j : zeta r j.val = xiRot r ^ j.val * zeta r 0 := by
          simpa using zeta_add hr 0 j.val
        have hz_r : zeta r r = -zeta r 0 := by simpa using zeta_add_r hr 0
        simp only [vB, vA, m0, hj0, ↓reduceIte, hz_j, hz_r]
        ring
      change ((∏ j ∈ s, (vB j - vB m0)) * (∏ i ∈ Finset.univ.erase m0, ∏ j ∈ Finset.Ioi i, (vB j - vB i))) *
          (∏ j ∈ s, (xiRot r ^ j.val - 1)) =
        ((∏ j ∈ s, (vA j - vA m0)) * (∏ i ∈ Finset.univ.erase m0, ∏ j ∈ Finset.Ioi i, (vA j - vA i))) *
          (∏ j ∈ s, (xiRot r ^ j.val + 1))
      rw [hrest]
      calc ((∏ j ∈ s, (vB j - vB m0)) * (∏ i ∈ Finset.univ.erase m0, ∏ j ∈ Finset.Ioi i, (vA j - vA i))) *
              (∏ j ∈ s, (xiRot r ^ j.val - 1))
          = ((∏ j ∈ s, (vB j - vB m0)) * (∏ j ∈ s, (xiRot r ^ j.val - 1))) *
              (∏ i ∈ Finset.univ.erase m0, ∏ j ∈ Finset.Ioi i, (vA j - vA i)) := by ring
        _ = ((∏ j ∈ s, (vA j - vA m0)) * (∏ j ∈ s, (xiRot r ^ j.val + 1))) *
              (∏ i ∈ Finset.univ.erase m0, ∏ j ∈ Finset.Ioi i, (vA j - vA i)) := by rw [hfirst]
        _ = ((∏ j ∈ s, (vA j - vA m0)) * (∏ i ∈ Finset.univ.erase m0, ∏ j ∈ Finset.Ioi i, (vA j - vA i))) *
              (∏ j ∈ s, (xiRot r ^ j.val + 1)) := by ring
    -- Fraction-free pairing `j ↦ r - j` on `s = {1, ..., r - 1}`
    have hpair_sq : (∏ j ∈ s, (xiRot r ^ j.val + 1)) ^ 2 =
        (-1 : ℂ) ^ (r - 1) * (∏ j ∈ s, (xiRot r ^ j.val - 1)) ^ 2 := by
      let rev : Fin r → Fin r := fun j => if h : j.val = 0 then j else ⟨r - j.val, by omega⟩
      have hrev_bij : ∀ f : Fin r → ℂ, ∏ j ∈ s, f (rev j) = ∏ j ∈ s, f j := by
        intro f
        refine Finset.prod_bij (fun j _ => rev j) ?_ ?_ ?_ ?_
        · intro j hj
          have hlt : 0 < j.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
          have hne : j.val ≠ 0 := by omega
          simp only [s, Finset.mem_Ioi, rev, dif_neg hne]
          change 0 < r - j.val; omega
        · intro a ha b hb hab
          have ha0 : a.val ≠ 0 := by have : 0 < a.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ha); omega
          have hb0 : b.val ≠ 0 := by have : 0 < b.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hb); omega
          simp only [rev, dif_neg ha0, dif_neg hb0, Fin.mk.injEq] at hab
          exact Fin.ext (by omega)
        · intro b hb
          have hb0 : b.val ≠ 0 := by have : 0 < b.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hb); omega
          refine ⟨⟨r - b.val, by omega⟩, ?_, ?_⟩
          · simp only [s, Finset.mem_Ioi]; change 0 < r - b.val; omega
          · have hne : r - b.val ≠ 0 := by omega
            simp only [rev, dif_neg hne]; ext; dsimp; omega
        · intro _ _; rfl
      have hcard_s : s.card = r - 1 := by
        have h1 : s = Finset.univ.erase ⟨0, by omega⟩ := by
          ext j
          simp only [s, Finset.mem_Ioi, Finset.mem_erase, Finset.mem_univ, and_true, Fin.lt_def,
            ne_eq, Fin.ext_iff]
          change 0 < j.val ↔ j.val ≠ 0
          omega
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hu_mul : ∀ j ∈ s, xiRot r ^ (rev j).val * xiRot r ^ j.val = -1 := by
        intro j hj
        have hj0 : j.val ≠ 0 := by have : 0 < j.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hj); omega
        have hv : (rev j).val = r - j.val := by simp [rev, dif_neg hj0]
        rw [hv, ← pow_add, show r - j.val + j.val = r by omega, xiRot_pow_r hr]
      have hU_ne : (∏ j ∈ s, xiRot r ^ j.val) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (Complex.exp_ne_zero _)
      have h1 : (∏ j ∈ s, (xiRot r ^ j.val + 1)) ^ 2 * (∏ j ∈ s, xiRot r ^ j.val) =
          ∏ j ∈ s, ((xiRot r ^ j.val + 1) * (xiRot r ^ j.val - 1)) := by
        rw [sq]
        conv_lhs =>
          arg 1; arg 2
          rw [← hrev_bij (fun j => xiRot r ^ j.val + 1)]
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hm := hu_mul j hj
        linear_combination (xiRot r ^ j.val + 1) * hm
      have h2 : (∏ j ∈ s, (xiRot r ^ j.val - 1)) ^ 2 * (∏ j ∈ s, xiRot r ^ j.val) =
          (-1 : ℂ) ^ (r - 1) * ∏ j ∈ s, ((xiRot r ^ j.val + 1) * (xiRot r ^ j.val - 1)) := by
        rw [sq]
        conv_lhs =>
          arg 1; arg 2
          rw [← hrev_bij (fun j => xiRot r ^ j.val - 1)]
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        rw [← hcard_s, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hm := hu_mul j hj
        linear_combination (xiRot r ^ j.val - 1) * hm
      have hneg_sq : (-1 : ℂ) ^ (r - 1) * (-1 : ℂ) ^ (r - 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hmul_eq : ((∏ j ∈ s, (xiRot r ^ j.val + 1)) ^ 2) * (∏ j ∈ s, xiRot r ^ j.val) =
          ((-1 : ℂ) ^ (r - 1) * (∏ j ∈ s, (xiRot r ^ j.val - 1)) ^ 2) * (∏ j ∈ s, xiRot r ^ j.val) := by
        rw [h1, mul_assoc, h2, ← mul_assoc, hneg_sq, one_mul]
      exact mul_right_cancel₀ hU_ne hmul_eq
    have hprod_minus_ne : (∏ j ∈ s, (xiRot r ^ j.val - 1)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j hj hsub => ?_
      have hj0 : j.val ≠ 0 := by have : 0 < j.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hj); omega
      have h1 : xiRot r ^ j.val = 1 := sub_eq_zero.mp hsub
      have hzeta_eq : zeta r j.val = zeta r 0 := by
        have := zeta_add hr 0 j.val
        rw [zero_add, h1, one_mul] at this
        exact this
      have hfin : (⟨j.val, by omega⟩ : Fin (2 * r)) = ⟨0, by omega⟩ := zeta_injOn hr hzeta_eq
      exact hj0 (congrArg Fin.val hfin)
    have hvand_sq : (Matrix.vandermonde vB).det ^ 2 =
        (-1 : ℂ) ^ (r - 1) * (Matrix.vandermonde vA).det ^ 2 := by
      have hsq1 := congrArg (· ^ 2) hvand_rel
      simp only [mul_pow] at hsq1
      rw [hpair_sq] at hsq1
      have hsq2 : (Matrix.vandermonde vB).det ^ 2 * (∏ j ∈ s, (xiRot r ^ j.val - 1)) ^ 2 =
          ((-1 : ℂ) ^ (r - 1) * (Matrix.vandermonde vA).det ^ 2) *
            (∏ j ∈ s, (xiRot r ^ j.val - 1)) ^ 2 := by
        linear_combination hsq1
      exact mul_right_cancel₀ (pow_ne_zero 2 hprod_minus_ne) hsq2
    rw [hB, hA, hdiag_ratio, mul_pow, mul_pow, mul_pow, hvand_sq]
    have hsq_m1 : ((-1 : ℂ) ^ r) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [hsq_m1]
    ring
  have hpow_r : -((-1 : ℂ) ^ (r - 1)) = (-1 : ℂ) ^ r := by
    cases r with
    | zero => omega
    | succ r' => simp [pow_succ]
  calc -((Btop r).det * ((∏ j : Fin r, (-1 : ℂ) ^ (r + j.val)) * (Btop r).det))
      = -((∏ j : Fin r, (-1 : ℂ) ^ (r + j.val)) * (Btop r).det ^ 2) := by ring
    _ = -((∏ j : Fin r, (-1 : ℂ) ^ (r + j.val)) * ((-1 : ℂ) ^ (r - 1) * (Atop r).det ^ 2)) := by
          rw [hsq_B]
    _ = (-((-1 : ℂ) ^ (r - 1))) * ((Atop r).det * ((∏ j : Fin r, (-1 : ℂ) ^ (r + j.val)) * (Atop r).det)) := by
          ring
    _ = (-1 : ℂ) ^ r * ((Atop r).det * ((∏ j : Fin r, (-1 : ℂ) ^ (r + j.val)) * (Atop r).det)) := by
          rw [hpow_r]

/-- Column-scaled matrix `Ntilde r w` for `w` in the positive-real sector. -/
private noncomputable def Ntilde (r : ℕ) (w : ℂ) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
  fun row col =>
    let z := zeta r col.val
    if col.val ≤ r then
      Nmat r w row col
    else
      if row.val < r then z ^ (r + row.val) * Complex.exp (-w * z)
      else z ^ row.val

/-- Asymptotic limit matrix `Nlim r w` obtained by dropping exponentially small entries in `Ntilde`. -/
private noncomputable def Nlim (r : ℕ) (w : ℂ) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
  fun row col =>
    let z := zeta r col.val
    if col.val = 0 then
      if row.val < r then z ^ (r + row.val) else z ^ row.val * Complex.exp (w * z)
    else if col.val < r then
      if row.val < r then z ^ (r + row.val) else 0
    else if col.val = r then
      if row.val < r then z ^ (r + row.val) else z ^ row.val * Complex.exp (w * z)
    else
      if row.val < r then 0 else z ^ row.val

private lemma det_Ntilde_eq {r : ℕ} (hr : 1 ≤ r) (w : ℂ) :
    (Ntilde r w).det = Delta r w * ∏ k ∈ Finset.Ioi (⟨0, by omega⟩ : Fin r), Complex.exp (w * zeta r k.val) := by
  let d : Fin (2 * r) → ℂ := fun col =>
    if col.val ≤ r then 1 else Complex.exp (-w * zeta r col.val)
  have hmat : Ntilde r w = Nmat r w * Matrix.diagonal d := by
    ext row col
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Ntilde, Nmat, d]
    split_ifs with hle hlt
    · ring
    · ring
    · ring
    · rw [mul_assoc, ← Complex.exp_add, show w * zeta r col.val + -w * zeta r col.val = 0 by ring,
        Complex.exp_zero, mul_one]
  unfold Delta
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun col : Fin (2 * r) => col.val ≤ r)]
  have h1 : (∏ col ∈ Finset.univ.filter (fun col : Fin (2 * r) => col.val ≤ r), d col) = 1 :=
    Finset.prod_eq_one fun col hc => by simp [d, (Finset.mem_filter.mp hc).2]
  rw [h1, one_mul]
  refine Finset.prod_bij (fun col hc => (⟨col.val - r, by
      have hgt := (Finset.mem_filter.mp hc).2; omega⟩ : Fin r)) ?_ ?_ ?_ ?_
  · intro col hc
    have hgt := (Finset.mem_filter.mp hc).2
    simp only [Finset.mem_Ioi, Fin.lt_def]
    change 0 < col.val - r; omega
  · intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hv := congrArg Fin.val hab
    dsimp at hv
    exact Fin.ext (by omega)
  · intro k hk
    have hk0 : 0 < k.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hk)
    refine ⟨⟨r + k.val, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · ext; dsimp; omega
  · intro col hc
    have hgt := (Finset.mem_filter.mp hc).2
    simp only [d, hgt, ↓reduceIte]
    have hz : zeta r col.val = -zeta r (col.val - r) := by
      have hcol : col.val = (col.val - r) + r := by omega
      conv_lhs => rw [hcol]
      exact zeta_add_r hr (col.val - r)
    rw [hz]
    congr 1; ring

/-- Exact determinant of the limit matrix `Nlim r w`: `det(Nlim r w) = c0 r * Ffactor r 0 w`. -/
private lemma det_Nlim_eq {r : ℕ} (hr : 1 ≤ r) (w : ℂ) :
    (Nlim r w).det = c0 r * Ffactor r ⟨0, by omega⟩ w := by
  let c0_idx : Fin (2 * r) := ⟨0, by omega⟩
  let cr_idx : Fin (2 * r) := ⟨r, by omega⟩
  have hc0_ne_cr : c0_idx ≠ cr_idx := by
    intro h; have := congrArg Fin.val h; dsimp [c0_idx, cr_idx] at this; omega
  let col0_top : Fin (2 * r) → ℂ := fun row => if row.val < r then zeta r 0 ^ (r + row.val) else 0
  let col0_bot : Fin (2 * r) → ℂ := fun row => if row.val < r then 0 else zeta r 0 ^ row.val
  let colr_top : Fin (2 * r) → ℂ := fun row => if row.val < r then zeta r r ^ (r + row.val) else 0
  let colr_bot : Fin (2 * r) → ℂ := fun row => if row.val < r then 0 else zeta r r ^ row.val
  have hcol0 : Nlim r w = (Nlim r w).updateCol c0_idx (col0_top + Complex.exp (w * zeta r 0) • col0_bot) := by
    ext row col
    by_cases h : col = c0_idx
    · subst h
      simp only [Matrix.updateCol_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Nlim, col0_top, col0_bot, c0_idx, ↓reduceIte]
      split_ifs <;> ring
    · rw [Matrix.updateCol_ne h]
  have hsplit_r : ∀ (M : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ),
      (∀ row, M row cr_idx = colr_top row + Complex.exp (w * zeta r r) * colr_bot row) →
      M.det = (M.updateCol cr_idx colr_top).det +
        Complex.exp (w * zeta r r) * (M.updateCol cr_idx colr_bot).det := by
    intro M hM
    have hMeq : M = M.updateCol cr_idx (colr_top + Complex.exp (w * zeta r r) • colr_bot) := by
      ext row col
      by_cases h : col = cr_idx
      · subst h; simp [hM row]
      · rw [Matrix.updateCol_ne h]
    conv_lhs => rw [hMeq]
    rw [Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
  have hN1 : (Nlim r w).det =
      ((Nlim r w).updateCol c0_idx col0_top).det +
      Complex.exp (w * zeta r 0) * ((Nlim r w).updateCol c0_idx col0_bot).det := by
    conv_lhs => rw [hcol0]
    rw [Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
  let M_tt := ((Nlim r w).updateCol c0_idx col0_top).updateCol cr_idx colr_top
  let M_tb := ((Nlim r w).updateCol c0_idx col0_top).updateCol cr_idx colr_bot
  let M_bt := ((Nlim r w).updateCol c0_idx col0_bot).updateCol cr_idx colr_top
  let M_bb := ((Nlim r w).updateCol c0_idx col0_bot).updateCol cr_idx colr_bot
  have hcr_top : ∀ row, ((Nlim r w).updateCol c0_idx col0_top) row cr_idx =
      colr_top row + Complex.exp (w * zeta r r) * colr_bot row := by
    intro row
    rw [Matrix.updateCol_ne hc0_ne_cr.symm]
    simp only [Nlim, colr_top, colr_bot, cr_idx]
    have hr0 : r ≠ 0 := by omega
    have hnot : ¬ (r < r) := by omega
    simp only [hr0, hnot, ↓reduceIte]
    split_ifs <;> ring
  have hcr_bot : ∀ row, ((Nlim r w).updateCol c0_idx col0_bot) row cr_idx =
      colr_top row + Complex.exp (w * zeta r r) * colr_bot row := by
    intro row
    rw [Matrix.updateCol_ne hc0_ne_cr.symm]
    simp only [Nlim, colr_top, colr_bot, cr_idx]
    have hr0 : r ≠ 0 := by omega
    have hnot : ¬ (r < r) := by omega
    simp only [hr0, hnot, ↓reduceIte]
    split_ifs <;> ring
  rw [hsplit_r _ hcr_top, hsplit_r _ hcr_bot] at hN1
  -- (top, top) has det = 0: the `r + 1` columns `{0..r}` are zero on the bottom `r` rows
  have hdet_tt : M_tt.det = 0 := by
    rw [Matrix.det_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    -- Pigeonhole: `σ` cannot map the `r + 1` elements `{col | col ≤ r}` into the `r` elements `{row | row < r}`
    let S : Finset (Fin (2 * r)) := Finset.univ.filter fun col => col.val ≤ r
    let T : Finset (Fin (2 * r)) := Finset.univ.filter fun row => row.val < r
    have hcardS : S.card = r + 1 := by
      have hbij : S = Finset.univ.image (fun i : Fin (r + 1) => (⟨i.val, by omega⟩ : Fin (2 * r))) := by
        ext col; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hle; exact ⟨⟨col.val, by omega⟩, rfl⟩
        · rintro ⟨i, rfl⟩; dsimp; omega
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))]
      simp
    have hcardT : T.card = r := by
      have hbij : T = Finset.univ.image (fun i : Fin r => (⟨i.val, by omega⟩ : Fin (2 * r))) := by
        ext row; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hlt; exact ⟨⟨row.val, hlt⟩, rfl⟩
        · rintro ⟨i, rfl⟩; exact i.isLt
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))]
      simp
    have hex : ∃ col ∈ S, σ col ∉ T := by
      by_contra hall
      push Not at hall
      have hsub : S.image σ ⊆ T := Finset.image_subset_iff.mpr hall
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ σ.injective, hcardS, hcardT] at hle
      omega
    obtain ⟨col, hcolS, hnotT⟩ := hex
    have hcol_le : col.val ≤ r := (Finset.mem_filter.mp hcolS).2
    have hrow_ge : ¬ (σ col).val < r := by
      simpa [T] using hnotT
    have hzero : M_tt (σ col) col = 0 := by
      dsimp only [M_tt]
      by_cases hcr : col = cr_idx
      · subst hcr; simp [colr_top, hrow_ge]
      · rw [Matrix.updateCol_ne hcr]
        by_cases hc0 : col = c0_idx
        · subst hc0; simp [col0_top, hrow_ge]
        · rw [Matrix.updateCol_ne hc0]
          have hc0' : col.val ≠ 0 := fun h => hc0 (Fin.ext h)
          have hlt : col.val < r := by
            have : col.val ≠ r := fun h => hcr (Fin.ext h)
            omega
          simp [Nlim, hc0', hlt, hrow_ge]
    have hprod0 : (∏ i : Fin (2 * r), M_tt (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ col) hzero
    rw [hprod0, smul_zero]
  -- (bot, bot) has det = 0: the `r + 1` columns `{0} ∪ {r..2r-1}` are zero on the top `r` rows
  have hdet_bb : M_bb.det = 0 := by
    rw [Matrix.det_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    let S : Finset (Fin (2 * r)) := Finset.univ.filter fun col => col.val = 0 ∨ r ≤ col.val
    let T : Finset (Fin (2 * r)) := Finset.univ.filter fun row => r ≤ row.val
    have hcardS : S.card = r + 1 := by
      have hcomp : Sᶜ = Finset.univ.filter fun col : Fin (2 * r) => 1 ≤ col.val ∧ col.val < r := by
        ext col; simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hcardC : Sᶜ.card = r - 1 := by
        rw [hcomp]
        have hbij : (Finset.univ.filter fun col : Fin (2 * r) => 1 ≤ col.val ∧ col.val < r) =
            Finset.univ.image (fun i : Fin (r - 1) => (⟨i.val + 1, by omega⟩ : Fin (2 * r))) := by
          ext col; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨⟨col.val - 1, by omega⟩, by ext; dsimp; omega⟩
          · rintro ⟨i, rfl⟩; dsimp; omega
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
        simp
      have htot := Finset.card_add_card_compl S
      rw [Fintype.card_fin, hcardC] at htot
      omega
    have hcardT : T.card = r := by
      have hbij : T = Finset.univ.image (fun i : Fin r => (⟨r + i.val, by omega⟩ : Fin (2 * r))) := by
        ext row; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hge; exact ⟨⟨row.val - r, by omega⟩, by ext; dsimp; omega⟩
        · rintro ⟨i, rfl⟩; dsimp; omega
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
      simp
    have hex : ∃ col ∈ S, σ col ∉ T := by
      by_contra hall
      push Not at hall
      have hsub : S.image σ ⊆ T := Finset.image_subset_iff.mpr hall
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ σ.injective, hcardS, hcardT] at hle
      omega
    obtain ⟨col, hcolS, hnotT⟩ := hex
    have hcol_or : col.val = 0 ∨ r ≤ col.val := (Finset.mem_filter.mp hcolS).2
    have hrow_lt : (σ col).val < r := by
      have : ¬ r ≤ (σ col).val := by simpa [T] using hnotT
      omega
    have hzero : M_bb (σ col) col = 0 := by
      dsimp only [M_bb]
      by_cases hcr : col = cr_idx
      · subst hcr; simp [colr_bot, hrow_lt]
      · rw [Matrix.updateCol_ne hcr]
        by_cases hc0 : col = c0_idx
        · subst hc0; simp [col0_bot, hrow_lt]
        · rw [Matrix.updateCol_ne hc0]
          have hc0' : col.val ≠ 0 := fun h => hc0 (Fin.ext h)
          have hcr' : col.val ≠ r := fun h => hcr (Fin.ext h)
          have hnotlt : ¬ col.val < r := by omega
          simp [Nlim, hc0', hnotlt, hcr', hrow_lt]
    have hprod0 : (∏ i : Fin (2 * r), M_bb (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ col) hzero
    rw [hprod0, smul_zero]
  -- (top, bot) is block diagonal `fromBlocks (Atop r) 0 0 (Abot r)`
  let e : Fin r ⊕ Fin r ≃ Fin (2 * r) := finSumFinEquiv.trans (finCongr (two_mul r).symm)
  have hdet_tb : M_tb.det = (Atop r).det * (Abot r).det := by
    rw [← Matrix.det_submatrix_equiv_self e M_tb]
    have hblk : M_tb.submatrix e e = Matrix.fromBlocks (Atop r) 0 0 (Abot r) := by
      ext a b
      cases a with
      | inl j =>
        cases b with
        | inl m =>
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Atop, M_tb]
          have hj : (e (Sum.inl j)).val = j.val := by simp [e]
          have hm : (e (Sum.inl m)).val = m.val := by simp [e]
          have hne_cr : e (Sum.inl m) ≠ cr_idx := fun h => by
            have := congrArg Fin.val h; rw [hm] at this; dsimp [cr_idx] at this; omega
          rw [Matrix.updateCol_ne hne_cr]
          by_cases hm0 : m.val = 0
          · have heq : e (Sum.inl m) = c0_idx := Fin.ext (by rw [hm, hm0])
            rw [heq, Matrix.updateCol_self]
            simp [col0_top, hj, j.isLt, hm0]
          · have hne0 : e (Sum.inl m) ≠ c0_idx := fun h => hm0 (by have := congrArg Fin.val h; rw [hm] at this; exact this)
            rw [Matrix.updateCol_ne hne0]
            simp [Nlim, hj, hm, hm0, j.isLt, m.isLt]
        | inr m =>
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, M_tb]
          have hj : (e (Sum.inl j)).val = j.val := by simp [e]
          have hm : (e (Sum.inr m)).val = r + m.val := by simp [e, add_comm]
          by_cases hm0 : m.val = 0
          · have heq : e (Sum.inr m) = cr_idx := Fin.ext (by rw [hm, hm0]; simp [cr_idx])
            rw [heq, Matrix.updateCol_self]
            simp [colr_bot, hj, j.isLt]
          · have hne_cr : e (Sum.inr m) ≠ cr_idx := fun h => hm0 (by
              have := congrArg Fin.val h; rw [hm] at this; dsimp [cr_idx] at this; omega)
            have hne0 : e (Sum.inr m) ≠ c0_idx := fun h => by
              have := congrArg Fin.val h; rw [hm] at this; dsimp [c0_idx] at this; omega
            rw [Matrix.updateCol_ne hne_cr, Matrix.updateCol_ne hne0]
            have hm_ne0 : (e (Sum.inr m)).val ≠ 0 := by omega
            have hm_notlt : ¬ (e (Sum.inr m)).val < r := by omega
            have hm_ner : (e (Sum.inr m)).val ≠ r := by omega
            simp [Nlim, hm_ne0, hm_notlt, hm_ner, hj, j.isLt]
      | inr j =>
        cases b with
        | inl m =>
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, M_tb]
          have hj : (e (Sum.inr j)).val = r + j.val := by simp [e, add_comm]
          have hm : (e (Sum.inl m)).val = m.val := by simp [e]
          have hne_cr : e (Sum.inl m) ≠ cr_idx := fun h => by
            have := congrArg Fin.val h; rw [hm] at this; dsimp [cr_idx] at this; omega
          rw [Matrix.updateCol_ne hne_cr]
          have hj_notlt : ¬ (e (Sum.inr j)).val < r := by omega
          by_cases hm0 : m.val = 0
          · have heq : e (Sum.inl m) = c0_idx := Fin.ext (by rw [hm, hm0])
            rw [heq, Matrix.updateCol_self]
            simp [col0_top, hj_notlt]
          · have hne0 : e (Sum.inl m) ≠ c0_idx := fun h => hm0 (by have := congrArg Fin.val h; rw [hm] at this; exact this)
            rw [Matrix.updateCol_ne hne0]
            simp [Nlim, hm, hm0, m.isLt, hj_notlt]
        | inr m =>
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Abot, M_tb]
          have hj : (e (Sum.inr j)).val = r + j.val := by simp [e, add_comm]
          have hm : (e (Sum.inr m)).val = r + m.val := by simp [e, add_comm]
          have hj_notlt : ¬ (e (Sum.inr j)).val < r := by omega
          by_cases hm0 : m.val = 0
          · have heq : e (Sum.inr m) = cr_idx := Fin.ext (by rw [hm, hm0]; simp [cr_idx])
            rw [heq, Matrix.updateCol_self]
            simp [colr_bot, hj, hm0]
          · have hne_cr : e (Sum.inr m) ≠ cr_idx := fun h => hm0 (by
              have := congrArg Fin.val h; rw [hm] at this; dsimp [cr_idx] at this; omega)
            have hne0 : e (Sum.inr m) ≠ c0_idx := fun h => by
              have := congrArg Fin.val h; rw [hm] at this; dsimp [c0_idx] at this; omega
            rw [Matrix.updateCol_ne hne_cr, Matrix.updateCol_ne hne0]
            simp [Nlim, hj, hm, hm0]
    rw [hblk, Matrix.det_fromBlocks_zero₂₁]
  -- (bot, top) after swapping columns `c0_idx` and `cr_idx` is `fromBlocks (Btop r) 0 0 (Bbot r)`
  have hdet_bt : M_bt.det = -((Btop r).det * (Bbot r).det) := by
    let sw : Equiv.Perm (Fin (2 * r)) := Equiv.swap c0_idx cr_idx
    have hsw_det : (M_bt.submatrix id sw).det = -M_bt.det := by
      rw [Matrix.det_permute' sw, Equiv.Perm.sign_swap hc0_ne_cr]
      simp
    have hblk : (M_bt.submatrix id sw).submatrix e e = Matrix.fromBlocks (Btop r) 0 0 (Bbot r) := by
      ext a b
      cases a with
      | inl j =>
        cases b with
        | inl m =>
          simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₁, Btop, M_bt]
          have hj : (e (Sum.inl j)).val = j.val := by simp [e]
          have hm : (e (Sum.inl m)).val = m.val := by simp [e]
          by_cases hm0 : m.val = 0
          · have heq : e (Sum.inl m) = c0_idx := Fin.ext (by rw [hm, hm0])
            have hsw : sw (e (Sum.inl m)) = cr_idx := by rw [heq]; exact Equiv.swap_apply_left _ _
            rw [hsw, Matrix.updateCol_self]
            simp [colr_top, hj, j.isLt, hm0]
          · have hne0 : e (Sum.inl m) ≠ c0_idx := fun h => hm0 (by have := congrArg Fin.val h; rw [hm] at this; exact this)
            have hne_cr : e (Sum.inl m) ≠ cr_idx := fun h => by
              have := congrArg Fin.val h; rw [hm] at this; dsimp [cr_idx] at this; omega
            have hsw : sw (e (Sum.inl m)) = e (Sum.inl m) := Equiv.swap_apply_of_ne_of_ne hne0 hne_cr
            rw [hsw, Matrix.updateCol_ne hne_cr, Matrix.updateCol_ne hne0]
            simp [Nlim, hj, hm, hm0, j.isLt, m.isLt]
        | inr m =>
          simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, M_bt]
          have hj : (e (Sum.inl j)).val = j.val := by simp [e]
          have hm : (e (Sum.inr m)).val = r + m.val := by simp [e, add_comm]
          by_cases hm0 : m.val = 0
          · have heq : e (Sum.inr m) = cr_idx := Fin.ext (by rw [hm, hm0]; simp [cr_idx])
            have hsw : sw (e (Sum.inr m)) = c0_idx := by rw [heq]; exact Equiv.swap_apply_right _ _
            rw [hsw, Matrix.updateCol_ne hc0_ne_cr, Matrix.updateCol_self]
            simp [col0_bot, hj, j.isLt]
          · have hne_cr : e (Sum.inr m) ≠ cr_idx := fun h => hm0 (by
              have := congrArg Fin.val h; rw [hm] at this; dsimp [cr_idx] at this; omega)
            have hne0 : e (Sum.inr m) ≠ c0_idx := fun h => by
              have := congrArg Fin.val h; rw [hm] at this; dsimp [c0_idx] at this; omega
            have hsw : sw (e (Sum.inr m)) = e (Sum.inr m) := Equiv.swap_apply_of_ne_of_ne hne0 hne_cr
            rw [hsw, Matrix.updateCol_ne hne_cr, Matrix.updateCol_ne hne0]
            have hm_ne0 : (e (Sum.inr m)).val ≠ 0 := by omega
            have hm_notlt : ¬ (e (Sum.inr m)).val < r := by omega
            have hm_ner : (e (Sum.inr m)).val ≠ r := by omega
            simp [Nlim, hm_ne0, hm_notlt, hm_ner, hj, j.isLt]
      | inr j =>
        cases b with
        | inl m =>
          simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, M_bt]
          have hj : (e (Sum.inr j)).val = r + j.val := by simp [e, add_comm]
          have hm : (e (Sum.inl m)).val = m.val := by simp [e]
          have hj_notlt : ¬ (e (Sum.inr j)).val < r := by omega
          by_cases hm0 : m.val = 0
          · have heq : e (Sum.inl m) = c0_idx := Fin.ext (by rw [hm, hm0])
            have hsw : sw (e (Sum.inl m)) = cr_idx := by rw [heq]; exact Equiv.swap_apply_left _ _
            rw [hsw, Matrix.updateCol_self]
            simp [colr_top, hj_notlt]
          · have hne0 : e (Sum.inl m) ≠ c0_idx := fun h => hm0 (by have := congrArg Fin.val h; rw [hm] at this; exact this)
            have hne_cr : e (Sum.inl m) ≠ cr_idx := fun h => by
              have := congrArg Fin.val h; rw [hm] at this; dsimp [cr_idx] at this; omega
            have hsw : sw (e (Sum.inl m)) = e (Sum.inl m) := Equiv.swap_apply_of_ne_of_ne hne0 hne_cr
            rw [hsw, Matrix.updateCol_ne hne_cr, Matrix.updateCol_ne hne0]
            simp [Nlim, hm, hm0, m.isLt, hj_notlt]
        | inr m =>
          simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₂, Bbot, M_bt]
          have hj : (e (Sum.inr j)).val = r + j.val := by simp [e, add_comm]
          have hm : (e (Sum.inr m)).val = r + m.val := by simp [e, add_comm]
          have hj_notlt : ¬ (e (Sum.inr j)).val < r := by omega
          by_cases hm0 : m.val = 0
          · have heq : e (Sum.inr m) = cr_idx := Fin.ext (by rw [hm, hm0]; simp [cr_idx])
            have hsw : sw (e (Sum.inr m)) = c0_idx := by rw [heq]; exact Equiv.swap_apply_right _ _
            rw [hsw, Matrix.updateCol_ne hc0_ne_cr, Matrix.updateCol_self]
            simp [col0_bot, hj, hm0]
          · have hne_cr : e (Sum.inr m) ≠ cr_idx := fun h => hm0 (by
              have := congrArg Fin.val h; rw [hm] at this; dsimp [cr_idx] at this; omega)
            have hne0 : e (Sum.inr m) ≠ c0_idx := fun h => by
              have := congrArg Fin.val h; rw [hm] at this; dsimp [c0_idx] at this; omega
            have hsw : sw (e (Sum.inr m)) = e (Sum.inr m) := Equiv.swap_apply_of_ne_of_ne hne0 hne_cr
            rw [hsw, Matrix.updateCol_ne hne_cr, Matrix.updateCol_ne hne0]
            simp [Nlim, hj, hm, hm0]
    have h1 := Matrix.det_submatrix_equiv_self e (M_bt.submatrix id sw)
    rw [hblk, Matrix.det_fromBlocks_zero₂₁, hsw_det] at h1
    linear_combination h1
  rw [show ((Nlim r w).updateCol c0_idx col0_top).updateCol cr_idx colr_top = M_tt from rfl,
    show ((Nlim r w).updateCol c0_idx col0_top).updateCol cr_idx colr_bot = M_tb from rfl,
    show ((Nlim r w).updateCol c0_idx col0_bot).updateCol cr_idx colr_top = M_bt from rfl,
    show ((Nlim r w).updateCol c0_idx col0_bot).updateCol cr_idx colr_bot = M_bb from rfl] at hN1
  rw [hN1, hdet_tt, hdet_bb, hdet_tb, hdet_bt, neg_det_Btop_mul_Bbot_eq hr]
  have hz_r : zeta r r = -zeta r 0 := by simpa using zeta_add_r hr 0
  have hsq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  unfold c0 Ffactor
  rw [hz_r, show w * -zeta r 0 = -w * zeta r 0 by ring]
  linear_combination -(Complex.exp (-w * zeta r 0) * ((Atop r).det * (Abot r).det)) * hsq

/-- Telescoping bound on differences of finite products of complex numbers in the unit disk. -/
private lemma norm_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) (hab : ∀ i ∈ s, ‖a i - b i‖ ≤ δ) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ (s.card : ℝ) * δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have hsplit : a x * ∏ i ∈ t, a i - b x * ∏ i ∈ t, b i =
        (a x - b x) * ∏ i ∈ t, a i + b x * (∏ i ∈ t, a i - ∏ i ∈ t, b i) := by ring
    rw [hsplit]
    have hpa : ‖∏ i ∈ t, a i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one (fun i _ => norm_nonneg _)
        (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have h1 : ‖(a x - b x) * ∏ i ∈ t, a i‖ ≤ δ := by
      rw [norm_mul]
      calc ‖a x - b x‖ * ‖∏ i ∈ t, a i‖ ≤ δ * 1 :=
            mul_le_mul (hab x (Finset.mem_insert_self x t)) hpa (norm_nonneg _) hδ
        _ = δ := mul_one δ
    have h2 : ‖b x * (∏ i ∈ t, a i - ∏ i ∈ t, b i)‖ ≤ (t.card : ℝ) * δ := by
      rw [norm_mul]
      have hih := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
        (fun i hi => hb i (Finset.mem_insert_of_mem hi))
        (fun i hi => hab i (Finset.mem_insert_of_mem hi))
      calc ‖b x‖ * ‖∏ i ∈ t, a i - ∏ i ∈ t, b i‖ ≤ 1 * ((t.card : ℝ) * δ) :=
            mul_le_mul (hb x (Finset.mem_insert_self x t)) hih (norm_nonneg _) zero_le_one
        _ = (t.card : ℝ) * δ := one_mul _
    calc ‖(a x - b x) * ∏ i ∈ t, a i + b x * (∏ i ∈ t, a i - ∏ i ∈ t, b i)‖
        ≤ ‖(a x - b x) * ∏ i ∈ t, a i‖ + ‖b x * (∏ i ∈ t, a i - ∏ i ∈ t, b i)‖ := norm_add_le _ _
      _ ≤ δ + (t.card : ℝ) * δ := add_le_add h1 h2
      _ = ((t.card + 1 : ℕ) : ℝ) * δ := by push_cast; ring

/-- Perturbation bound on matrix determinants when all entries lie in the closed unit disk. -/
private lemma norm_det_sub_det_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1) (hAB : ∀ i j, ‖A i j - B i j‖ ≤ δ) :
    ‖A.det - B.det‖ ≤ (n.factorial : ℝ) * (n : ℝ) * δ := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  calc ‖∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i - Equiv.Perm.sign σ • ∏ i : Fin n, B (σ i) i)‖
      ≤ ∑ σ : Equiv.Perm (Fin n),
          ‖Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i - Equiv.Perm.sign σ • ∏ i : Fin n, B (σ i) i‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (n : ℝ) * δ := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [← smul_sub, Units.smul_def, zsmul_eq_mul, norm_mul]
        have hsgn : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsgn, one_mul]
        simpa using norm_prod_sub_prod_le Finset.univ (fun i => A (σ i) i) (fun i => B (σ i) i) hδ
          (fun i _ => hA (σ i) i) (fun i _ => hB (σ i) i) (fun i _ => hAB (σ i) i)
    _ = (n.factorial : ℝ) * (n : ℝ) * δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- In the sector `|arg w| ≤ π / (2r)`, for all `1 ≤ k < r`, `(w * zeta r k).re ≤ -‖w‖ * sin(π / (2r))`. -/
private lemma re_mul_zeta_le_neg_sin {r : ℕ} (hr : 1 ≤ r) {w : ℂ}
    (harg : |w.arg| ≤ Real.pi / (2 * (r : ℝ))) {k : ℕ} (hk1 : 1 ≤ k) (hkr : k < r) :
    (w * zeta r k).re ≤ -‖w‖ * Real.sin (Real.pi / (2 * (r : ℝ))) := by
  have hzeta_eq : zeta r k = Complex.exp ((((Real.pi / 2 + (k : ℝ) * Real.pi / (r : ℝ) : ℝ) : ℂ)) * I) := by
    unfold zeta
    congr 1
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hr0]
  have hw_eq : w = (‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * I) :=
    (Complex.norm_mul_exp_arg_mul_I w).symm
  have hprod : w * zeta r k =
      (‖w‖ : ℂ) * Complex.exp ((((w.arg + Real.pi / 2 + (k : ℝ) * Real.pi / (r : ℝ) : ℝ) : ℂ)) * I) := by
    conv_lhs => rw [hw_eq, hzeta_eq]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [hprod]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    zero_mul, sub_zero]
  have hcos : Real.cos (w.arg + Real.pi / 2 + (k : ℝ) * Real.pi / (r : ℝ)) =
      -Real.sin (w.arg + (k : ℝ) * Real.pi / (r : ℝ)) := by
    rw [show w.arg + Real.pi / 2 + (k : ℝ) * Real.pi / (r : ℝ) =
        (w.arg + (k : ℝ) * Real.pi / (r : ℝ)) + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two]
  rw [hcos, mul_neg, neg_mul]
  refine neg_le_neg (mul_le_mul_of_nonneg_left ?_ (norm_nonneg w))
  -- Show `sin (π / (2r)) ≤ sin (w.arg + k * π / r)`
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hkr' : (k : ℝ) ≤ (r : ℝ) - 1 := by
    have : (k : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hkr
    linarith
  rw [abs_le] at harg
  have hlo : Real.pi / (2 * (r : ℝ)) ≤ w.arg + (k : ℝ) * Real.pi / (r : ℝ) := by
    have h1 : Real.pi / (r : ℝ) ≤ (k : ℝ) * Real.pi / (r : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hrpos.le
    have h2 : Real.pi / (r : ℝ) = 2 * (Real.pi / (2 * (r : ℝ))) := by field_simp [hrpos.ne']
    linarith
  have hhi : w.arg + (k : ℝ) * Real.pi / (r : ℝ) ≤ Real.pi - Real.pi / (2 * (r : ℝ)) := by
    have h1 : (k : ℝ) * Real.pi / (r : ℝ) ≤ ((r : ℝ) - 1) * Real.pi / (r : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hrpos.le
    have h2 : ((r : ℝ) - 1) * Real.pi / (r : ℝ) = Real.pi - 2 * (Real.pi / (2 * (r : ℝ))) := by
      field_simp [hrpos.ne']
    linarith
  have hbase_lo : -(Real.pi / 2) ≤ Real.pi / (2 * (r : ℝ)) := by
    linarith [div_pos Real.pi_pos (show (0 : ℝ) < 2 * (r : ℝ) by positivity), Real.pi_pos]
  by_cases hhalf : w.arg + (k : ℝ) * Real.pi / (r : ℝ) ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two hbase_lo hhalf hlo
  · push Not at hhalf
    conv_rhs => rw [← Real.sin_pi_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two hbase_lo (by linarith) (by linarith)

/-- Uniform sector bound: for `|arg w| ≤ π / (2r)`,
`exp(-|w.im|) * ‖det(Ntilde r w) - det(Nlim r w)‖ ≤ (2r)! * (2r) * exp(-‖w‖ * sin(π / (2r)))`. -/
private lemma norm_det_Ntilde_sub_Nlim_le {r : ℕ} (hr : 1 ≤ r) {w : ℂ}
    (harg : |w.arg| ≤ Real.pi / (2 * (r : ℝ))) :
    Real.exp (-|w.im|) * ‖(Ntilde r w).det - (Nlim r w).det‖ ≤
      ((2 * r).factorial : ℝ) * ((2 * r : ℕ) : ℝ) *
        Real.exp (-‖w‖ * Real.sin (Real.pi / (2 * (r : ℝ)))) := by
  let δ : ℝ := Real.exp (-‖w‖ * Real.sin (Real.pi / (2 * (r : ℝ))))
  have hδ0 : 0 ≤ δ := (Real.exp_pos _).le
  have hδ1 : δ ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have hsin := sin_pi_div_two_mul_pos hr
    nlinarith [norm_nonneg w]
  have hexp_bound : ∀ {k : ℕ}, 1 ≤ k → k < r → ‖Complex.exp (w * zeta r k)‖ ≤ δ := by
    intro k hk1 hkr
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (re_mul_zeta_le_neg_sin hr harg hk1 hkr)
  -- Scale column `r` (if `w.im ≥ 0`) or column `0` (if `w.im < 0`) by `α = exp(-|w.im|)`
  let α : ℂ := (Real.exp (-|w.im|) : ℂ)
  let sCol : Fin (2 * r) := if 0 ≤ w.im then ⟨r, by omega⟩ else ⟨0, by omega⟩
  let d : Fin (2 * r) → ℂ := fun col => if col = sCol then α else 1
  have hdet_d : (Matrix.diagonal d).det = α := by
    rw [Matrix.det_diagonal, Finset.prod_eq_single sCol]
    · simp [d]
    · intro col _ hne; simp [d, hne]
    · intro h; exact absurd (Finset.mem_univ sCol) h
  let A : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ := Ntilde r w * Matrix.diagonal d
  let B : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ := Nlim r w * Matrix.diagonal d
  have hα_norm : ‖α‖ = Real.exp (-|w.im|) := by
    dsimp only [α]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hα_le1 : ‖α‖ ≤ 1 := by
    rw [hα_norm]; exact Real.exp_le_one_iff.mpr (by linarith [abs_nonneg w.im])
  have hAB_det : Real.exp (-|w.im|) * ‖(Ntilde r w).det - (Nlim r w).det‖ = ‖A.det - B.det‖ := by
    rw [show A.det = (Ntilde r w).det * α by rw [Matrix.det_mul, hdet_d],
      show B.det = (Nlim r w).det * α by rw [Matrix.det_mul, hdet_d],
      ← sub_mul, norm_mul, hα_norm, mul_comm]
  rw [hAB_det]
  have hA_entry : ∀ row col, A row col = Ntilde r w row col * d col := fun row col => by
    simp [A, Matrix.mul_apply, Matrix.diagonal_apply]
  have hB_entry : ∀ row col, B row col = Nlim r w row col * d col := fun row col => by
    simp [B, Matrix.mul_apply, Matrix.diagonal_apply]
  have hnorm_c0_exp : ‖Complex.exp (w * zeta r 0) * d ⟨0, by omega⟩‖ ≤ 1 := by
    rw [zeta_zero hr, norm_mul, Complex.norm_exp]
    have hre : (w * I).re = -w.im := by simp
    rw [hre]
    by_cases him : 0 ≤ w.im
    · have hne : (⟨0, by omega⟩ : Fin (2 * r)) ≠ sCol := by
        simp only [sCol, if_pos him]; intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [d, if_neg hne, norm_one, mul_one]
      exact Real.exp_le_one_iff.mpr (by linarith)
    · push Not at him
      have heq : (⟨0, by omega⟩ : Fin (2 * r)) = sCol := by simp [sCol, if_neg (not_le.mpr him)]
      rw [show d ⟨0, by omega⟩ = α by simp [d, heq], hα_norm, ← Real.exp_add, abs_of_neg him]
      simp
  have hnorm_cr_exp : ‖Complex.exp (w * zeta r r) * d ⟨r, by omega⟩‖ ≤ 1 := by
    have hz : zeta r r = -I := by
      have := zeta_add_r hr 0; rw [zero_add, zeta_zero hr] at this; exact this
    rw [hz, norm_mul, Complex.norm_exp]
    have hre : (w * -I).re = w.im := by simp
    rw [hre]
    by_cases him : 0 ≤ w.im
    · have heq : (⟨r, by omega⟩ : Fin (2 * r)) = sCol := by simp [sCol, if_pos him]
      rw [show d ⟨r, by omega⟩ = α by simp [d, heq], hα_norm, ← Real.exp_add, abs_of_nonneg him]
      simp
    · push Not at him
      have hne : (⟨r, by omega⟩ : Fin (2 * r)) ≠ sCol := by
        simp only [sCol, if_neg (not_le.mpr him)]; intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [d, if_neg hne, norm_one, mul_one]
      exact Real.exp_le_one_iff.mpr him.le
  have hd_le1 : ∀ col, ‖d col‖ ≤ 1 := by
    intro col; dsimp only [d]; split_ifs
    · exact hα_le1
    · simp
  have hA1 : ∀ row col, ‖A row col‖ ≤ 1 := by
    intro row col
    rw [hA_entry]
    unfold Ntilde Nmat
    dsimp only
    by_cases h0 : col.val = 0
    · have hcol : col = ⟨0, by omega⟩ := Fin.ext h0
      rw [hcol]
      simp only [Nat.zero_le, ↓reduceIte]
      split_ifs
      · rw [norm_mul, norm_pow, zeta_norm, one_pow, one_mul]; exact hd_le1 _
      · rw [mul_assoc, norm_mul, norm_pow, zeta_norm, one_pow, one_mul]; exact hnorm_c0_exp
    · by_cases hlt : col.val < r
      · have hle : col.val ≤ r := le_of_lt hlt
        simp only [hle, ↓reduceIte]
        split_ifs
        · rw [norm_mul, norm_pow, zeta_norm, one_pow, one_mul]; exact hd_le1 _
        · rw [norm_mul, norm_mul, norm_pow, zeta_norm, one_pow, one_mul]
          exact mul_le_one₀ (le_trans (hexp_bound (by omega) hlt) hδ1) (norm_nonneg _) (hd_le1 _)
      · by_cases hcr : col.val = r
        · have hcol : col = ⟨r, by omega⟩ := Fin.ext hcr
          rw [hcol]
          simp only [le_refl, ↓reduceIte]
          split_ifs
          · rw [norm_mul, norm_pow, zeta_norm, one_pow, one_mul]; exact hd_le1 _
          · rw [mul_assoc, norm_mul, norm_pow, zeta_norm, one_pow, one_mul]; exact hnorm_cr_exp
        · have hnotle : ¬ col.val ≤ r := by omega
          simp only [hnotle, ↓reduceIte]
          split_ifs
          · have hz : zeta r col.val = -zeta r (col.val - r) := by
              have hc : col.val = (col.val - r) + r := by omega
              conv_lhs => rw [hc]; exact zeta_add_r hr _
            rw [norm_mul, norm_mul, norm_pow, zeta_norm, one_pow, one_mul, hz,
              show -w * -zeta r (col.val - r) = w * zeta r (col.val - r) by ring]
            exact mul_le_one₀ (le_trans (hexp_bound (by omega) (by omega)) hδ1) (norm_nonneg _) (hd_le1 _)
          · rw [norm_mul, norm_pow, zeta_norm, one_pow, one_mul]; exact hd_le1 _
  have hB1 : ∀ row col, ‖B row col‖ ≤ 1 := by
    intro row col
    rw [hB_entry]
    unfold Nlim
    dsimp only
    by_cases h0 : col.val = 0
    · have hcol : col = ⟨0, by omega⟩ := Fin.ext h0
      rw [hcol]
      simp only [↓reduceIte]
      split_ifs
      · rw [norm_mul, norm_pow, zeta_norm, one_pow, one_mul]; exact hd_le1 _
      · rw [mul_assoc, norm_mul, norm_pow, zeta_norm, one_pow, one_mul]; exact hnorm_c0_exp
    · by_cases hlt : col.val < r
      · simp only [h0, hlt, ↓reduceIte]
        split_ifs
        · rw [norm_mul, norm_pow, zeta_norm, one_pow, one_mul]; exact hd_le1 _
        · simp
      · by_cases hcr : col.val = r
        · have hcol : col = ⟨r, by omega⟩ := Fin.ext hcr
          rw [hcol]
          have h0' : r ≠ 0 := by omega
          have hlt' : ¬ r < r := by omega
          simp only [h0', hlt', ↓reduceIte]
          split_ifs
          · rw [norm_mul, norm_pow, zeta_norm, one_pow, one_mul]; exact hd_le1 _
          · rw [mul_assoc, norm_mul, norm_pow, zeta_norm, one_pow, one_mul]; exact hnorm_cr_exp
        · simp only [h0, hlt, hcr, ↓reduceIte]
          split_ifs
          · simp
          · rw [norm_mul, norm_pow, zeta_norm, one_pow, one_mul]; exact hd_le1 _
  have hAB : ∀ row col, ‖A row col - B row col‖ ≤ δ := by
    intro row col
    rw [hA_entry, hB_entry, ← sub_mul, norm_mul]
    have hdiff : ‖Ntilde r w row col - Nlim r w row col‖ ≤ δ := by
      unfold Ntilde Nlim Nmat
      dsimp only
      by_cases h0 : col.val = 0
      · have hle : col.val ≤ r := by omega
        rw [if_pos hle, if_pos h0]; split_ifs <;> simp [hδ0]
      · by_cases hlt : col.val < r
        · have hle : col.val ≤ r := le_of_lt hlt
          simp only [hle, h0, hlt, ↓reduceIte]
          split_ifs
          · simp [hδ0]
          · rw [sub_zero, norm_mul, norm_pow, zeta_norm, one_pow, one_mul]
            exact hexp_bound (by omega) hlt
        · by_cases hcr : col.val = r
          · have hle : col.val ≤ r := le_of_eq hcr
            rw [if_pos hle, if_neg h0, if_neg hlt, if_pos hcr]; split_ifs <;> simp [hδ0]
          · have hnotle : ¬ col.val ≤ r := by omega
            simp only [hnotle, h0, hlt, hcr, ↓reduceIte]
            split_ifs
            · rw [sub_zero, norm_mul, norm_pow, zeta_norm, one_pow, one_mul]
              have hz : zeta r col.val = -zeta r (col.val - r) := by
                have hc : col.val = (col.val - r) + r := by omega
                conv_lhs => rw [hc]; exact zeta_add_r hr _
              rw [hz, show -w * -zeta r (col.val - r) = w * zeta r (col.val - r) by ring]
              exact hexp_bound (by omega) (by omega)
            · simp [hδ0]
    calc ‖Ntilde r w row col - Nlim r w row col‖ * ‖d col‖
        ≤ δ * 1 := mul_le_mul hdiff (hd_le1 col) (norm_nonneg _) hδ0
      _ = δ := mul_one δ
  exact norm_det_sub_det_le A B hδ0 hA1 hB1 hAB

private lemma norm_prod_one_add_sub_one_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (u : ι → ℂ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hu : ∀ i ∈ s, ‖u i‖ ≤ δ) :
    ‖∏ i ∈ s, (1 + u i) - 1‖ ≤ (s.card : ℝ) * (2 : ℝ) ^ s.card * δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have hsplit : (1 + u x) * (∏ i ∈ t, (1 + u i)) - 1 =
        u x * (∏ i ∈ t, (1 + u i)) + ((∏ i ∈ t, (1 + u i)) - 1) := by ring
    rw [hsplit]
    have hpt : ‖∏ i ∈ t, (1 + u i)‖ ≤ (2 : ℝ) ^ t.card := by
      rw [norm_prod]
      calc ∏ i ∈ t, ‖1 + u i‖ ≤ ∏ _i ∈ t, (2 : ℝ) := by
            refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => ?_
            calc ‖1 + u i‖ ≤ ‖(1 : ℂ)‖ + ‖u i‖ := norm_add_le _ _
              _ ≤ 1 + δ := by rw [norm_one]; linarith [hu i (Finset.mem_insert_of_mem hi)]
              _ ≤ 2 := by linarith
        _ = (2 : ℝ) ^ t.card := by simp
    have h1 : ‖u x * (∏ i ∈ t, (1 + u i))‖ ≤ (2 : ℝ) ^ t.card * δ := by
      rw [norm_mul, mul_comm ((2 : ℝ) ^ t.card)]
      exact mul_le_mul (hu x (Finset.mem_insert_self x t)) hpt (norm_nonneg _) hδ0
    have h2 : ‖(∏ i ∈ t, (1 + u i)) - 1‖ ≤ (t.card : ℝ) * (2 : ℝ) ^ t.card * δ :=
      ih fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hstep : (2 : ℝ) ^ t.card * δ + (t.card : ℝ) * (2 : ℝ) ^ t.card * δ ≤
        ((t.card + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (t.card + 1) * δ := by
      have hpos : 0 ≤ ((t.card + 1 : ℕ) : ℝ) * (2 : ℝ) ^ t.card * δ := by positivity
      rw [pow_succ]
      push_cast at hpos ⊢
      nlinarith
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans hstep)

/-- Master sector approximation: for `|arg w| ≤ π / (2r)`,
`‖Delta r w - c0 r * Fmodel r w‖ < ‖c0 r * Fmodel r w‖` once `‖w‖` is large enough
relative to the lower bound `m ≤ exp(-|w.im|) * ‖Ffactor r 0 w‖`. -/
private lemma sector_approx_bound {r : ℕ} (hr : 1 ≤ r) {w : ℂ}
    (harg : |w.arg| ≤ Real.pi / (2 * (r : ℝ)))
    {m : ℝ} (hm0 : 0 < m)
    (hF0 : m ≤ Real.exp (-|w.im|) * ‖Ffactor r ⟨0, by omega⟩ w‖)
    (hsmall : (((2 * r).factorial : ℝ) * ((2 * r : ℕ) : ℝ) +
        ‖c0 r‖ * 2 * (((r - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (r - 1))) *
        Real.exp (-‖w‖ * Real.sin (Real.pi / (2 * (r : ℝ)))) <
        ‖c0 r‖ * m * (1 - (((r - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (r - 1)) *
          Real.exp (-‖w‖ * Real.sin (Real.pi / (2 * (r : ℝ)))))) :
    ‖Delta r w - c0 r * Fmodel r w‖ < ‖c0 r * Fmodel r w‖ := by
  let s : Finset (Fin r) := Finset.Ioi ⟨0, by omega⟩
  let S : ℂ := ∏ k ∈ s, Complex.exp (w * zeta r k.val)
  have hS_ne : S ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => Complex.exp_ne_zero _
  have hS_pos : 0 < ‖S‖ := norm_pos_iff.mpr hS_ne
  let δ : ℝ := Real.exp (-‖w‖ * Real.sin (Real.pi / (2 * (r : ℝ))))
  have hδ0 : 0 ≤ δ := (Real.exp_pos _).le
  have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := sin_pi_div_two_mul_pos hr; nlinarith [norm_nonneg w])
  have hexp_k : ∀ k ∈ s, ‖Complex.exp (w * zeta r k.val)‖ ≤ δ := by
    intro k hk
    have hk0 : 0 < k.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hk)
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (re_mul_zeta_le_neg_sin hr harg hk0 k.isLt)
  have hcard_s : s.card = r - 1 := by
    have h1 : s = Finset.univ.erase ⟨0, by omega⟩ := by
      ext j
      simp only [s, Finset.mem_Ioi, Finset.mem_erase, Finset.mem_univ, and_true, Fin.lt_def,
        ne_eq, Fin.ext_iff]
      change 0 < j.val ↔ j.val ≠ 0; omega
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  let P : ℂ := ∏ k ∈ s, (1 + (-1 : ℂ) ^ r * Complex.exp (2 * (w * zeta r k.val)))
  have hSF : S * Fmodel r w = Ffactor r ⟨0, by omega⟩ w * P := by
    unfold Fmodel
    let k0 : Fin r := ⟨0, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun k => Ffactor r k w) (Finset.mem_univ k0)]
    have hs_eq : Finset.univ.erase k0 = s := by
      ext j
      simp only [s, k0, Finset.mem_Ioi, Finset.mem_erase, Finset.mem_univ, and_true, Fin.lt_def,
        ne_eq, Fin.ext_iff]
      change j.val ≠ 0 ↔ 0 < j.val; omega
    rw [hs_eq]
    have hprod_eq : S * ∏ k ∈ s, Ffactor r k w = ((-1 : ℂ) ^ r) ^ s.card * P := by
      dsimp only [S, P]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      unfold Ffactor
      have hterm1 : Complex.exp (w * zeta r k.val) * Complex.exp (w * zeta r k.val) =
          Complex.exp (2 * (w * zeta r k.val)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hterm2 : Complex.exp (w * zeta r k.val) * ((-1 : ℂ) ^ r * Complex.exp (-w * zeta r k.val)) =
          (-1 : ℂ) ^ r := by
        rw [show Complex.exp (w * zeta r k.val) * ((-1 : ℂ) ^ r * Complex.exp (-w * zeta r k.val)) =
            (-1 : ℂ) ^ r * (Complex.exp (w * zeta r k.val) * Complex.exp (-w * zeta r k.val)) by ring,
          ← Complex.exp_add, show w * zeta r k.val + -w * zeta r k.val = 0 by ring,
          Complex.exp_zero, mul_one]
      rw [mul_add, hterm1, hterm2]
      have hsq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      linear_combination -(Complex.exp (2 * (w * zeta r k.val))) * hsq
    have hpar : ((-1 : ℂ) ^ r) ^ s.card = 1 := by
      rw [hcard_s, ← pow_mul]
      have hev : Even (r * (r - 1)) := by
        rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t * (t + t - 1), by ring⟩
        · exact ⟨(2 * t + 1) * t, by simp; ring⟩
      exact hev.neg_one_pow
    rw [hpar, one_mul] at hprod_eq
    calc S * (Ffactor r k0 w * ∏ k ∈ s, Ffactor r k w)
        = Ffactor r k0 w * (S * ∏ k ∈ s, Ffactor r k w) := by ring
      _ = Ffactor r k0 w * P := by rw [hprod_eq]
  let C : ℝ := ((r - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (r - 1)
  have hP_sub : ‖P - 1‖ ≤ C * δ := by
    have hu : ∀ k ∈ s, ‖(-1 : ℂ) ^ r * Complex.exp (2 * (w * zeta r k.val))‖ ≤ δ := by
      intro k hk
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have h2 : Complex.exp (2 * (w * zeta r k.val)) = Complex.exp (w * zeta r k.val) ^ 2 := by
        rw [sq, ← Complex.exp_add]; congr 1; ring
      rw [h2, norm_pow]
      calc ‖Complex.exp (w * zeta r k.val)‖ ^ 2 ≤ δ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hexp_k k hk) 2
        _ = δ * δ := sq δ
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ1 hδ0
        _ = δ := mul_one δ
    simpa [P, C, hcard_s] using norm_prod_one_add_sub_one_le s
      (fun k => (-1 : ℂ) ^ r * Complex.exp (2 * (w * zeta r k.val))) hδ0 hδ1 hu
  have hP_ge : 1 - C * δ ≤ ‖P‖ := by
    have htri := norm_sub_norm_le 1 P
    rw [norm_one, norm_sub_rev] at htri
    linarith
  have hF0_ub : Real.exp (-|w.im|) * ‖Ffactor r ⟨0, by omega⟩ w‖ ≤ 2 := by
    have hnormF : ‖Ffactor r ⟨0, by omega⟩ w‖ ≤ 2 * Real.exp |w.im| := by
      unfold Ffactor
      rw [zeta_zero hr]
      have h1 : ‖Complex.exp (w * I)‖ ≤ Real.exp |w.im| := by
        rw [Complex.norm_exp, show (w * I).re = -w.im by simp]
        exact Real.exp_le_exp.mpr (neg_le_abs w.im)
      have h2 : ‖(-1 : ℂ) ^ r * Complex.exp (-w * I)‖ ≤ Real.exp |w.im| := by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_exp,
          show (-w * I).re = w.im by simp]
        exact Real.exp_le_exp.mpr (le_abs_self w.im)
      calc ‖Complex.exp (w * I) + (-1 : ℂ) ^ r * Complex.exp (-w * I)‖
          ≤ ‖Complex.exp (w * I)‖ + ‖(-1 : ℂ) ^ r * Complex.exp (-w * I)‖ := norm_add_le _ _
        _ ≤ Real.exp |w.im| + Real.exp |w.im| := add_le_add h1 h2
        _ = 2 * Real.exp |w.im| := by ring
    calc Real.exp (-|w.im|) * ‖Ffactor r ⟨0, by omega⟩ w‖
        ≤ Real.exp (-|w.im|) * (2 * Real.exp |w.im|) :=
          mul_le_mul_of_nonneg_left hnormF (Real.exp_pos _).le
      _ = 2 * (Real.exp (-|w.im|) * Real.exp |w.im|) := by ring
      _ = 2 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  -- Compare `exp(-|w.im|) * ‖S * (Delta r w - c0 r * Fmodel r w)‖` vs `exp(-|w.im|) * ‖S * (c0 r * Fmodel r w)‖`
  have hS_diff : S * (Delta r w - c0 r * Fmodel r w) =
      ((Ntilde r w).det - (Nlim r w).det) - c0 r * Ffactor r ⟨0, by omega⟩ w * (P - 1) := by
    rw [mul_sub, mul_comm S (Delta r w), ← det_Ntilde_eq hr w,
      show S * (c0 r * Fmodel r w) = c0 r * (S * Fmodel r w) by ring, hSF, det_Nlim_eq hr w]
    ring
  have hlhs_le : Real.exp (-|w.im|) * ‖S * (Delta r w - c0 r * Fmodel r w)‖ ≤
      (((2 * r).factorial : ℝ) * ((2 * r : ℕ) : ℝ) + ‖c0 r‖ * 2 * C) * δ := by
    rw [hS_diff]
    have h1 := norm_det_Ntilde_sub_Nlim_le hr harg
    have h2 : Real.exp (-|w.im|) * ‖c0 r * Ffactor r ⟨0, by omega⟩ w * (P - 1)‖ ≤
        ‖c0 r‖ * 2 * C * δ := by
      rw [norm_mul, norm_mul]
      calc Real.exp (-|w.im|) * (‖c0 r‖ * ‖Ffactor r ⟨0, by omega⟩ w‖ * ‖P - 1‖)
          = ‖c0 r‖ * (Real.exp (-|w.im|) * ‖Ffactor r ⟨0, by omega⟩ w‖) * ‖P - 1‖ := by ring
        _ ≤ ‖c0 r‖ * 2 * (C * δ) := by
            have hA : ‖c0 r‖ * (Real.exp (-|w.im|) * ‖Ffactor r ⟨0, by omega⟩ w‖) ≤ ‖c0 r‖ * 2 :=
              mul_le_mul_of_nonneg_left hF0_ub (norm_nonneg _)
            exact mul_le_mul hA hP_sub (norm_nonneg _) (by positivity)
        _ = ‖c0 r‖ * 2 * C * δ := by ring
    calc Real.exp (-|w.im|) * ‖((Ntilde r w).det - (Nlim r w).det) - c0 r * Ffactor r ⟨0, by omega⟩ w * (P - 1)‖
        ≤ Real.exp (-|w.im|) * (‖(Ntilde r w).det - (Nlim r w).det‖ +
            ‖c0 r * Ffactor r ⟨0, by omega⟩ w * (P - 1)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le
      _ = Real.exp (-|w.im|) * ‖(Ntilde r w).det - (Nlim r w).det‖ +
          Real.exp (-|w.im|) * ‖c0 r * Ffactor r ⟨0, by omega⟩ w * (P - 1)‖ := mul_add _ _ _
      _ ≤ ((2 * r).factorial : ℝ) * ((2 * r : ℕ) : ℝ) * δ + ‖c0 r‖ * 2 * C * δ := add_le_add h1 h2
      _ = (((2 * r).factorial : ℝ) * ((2 * r : ℕ) : ℝ) + ‖c0 r‖ * 2 * C) * δ := by ring
  have hrhs_ge : ‖c0 r‖ * m * (1 - C * δ) ≤ Real.exp (-|w.im|) * ‖S * (c0 r * Fmodel r w)‖ := by
    rw [show S * (c0 r * Fmodel r w) = c0 r * (S * Fmodel r w) by ring, hSF,
      norm_mul, norm_mul]
    have hpos1 : 0 ≤ ‖c0 r‖ * m := mul_nonneg (norm_nonneg _) hm0.le
    have hnonneg_P : 0 ≤ 1 - C * δ := by
      have hc0_pos : 0 < ‖c0 r‖ := norm_pos_iff.mpr (c0_ne_zero hr)
      have hterm_nn : 0 ≤ (((2 * r).factorial : ℝ) * ((2 * r : ℕ) : ℝ) + ‖c0 r‖ * 2 * C) * δ := by
        positivity
      have hlt : 0 < ‖c0 r‖ * m * (1 - C * δ) := lt_of_le_of_lt hterm_nn hsmall
      nlinarith [mul_pos hc0_pos hm0]
    calc ‖c0 r‖ * m * (1 - C * δ)
        ≤ (‖c0 r‖ * (Real.exp (-|w.im|) * ‖Ffactor r ⟨0, by omega⟩ w‖)) * ‖P‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hF0 (norm_nonneg _)) hP_ge hnonneg_P (by positivity)
      _ = Real.exp (-|w.im|) * (‖c0 r‖ * (‖Ffactor r ⟨0, by omega⟩ w‖ * ‖P‖)) := by ring
  have hlt_scaled : Real.exp (-|w.im|) * ‖S * (Delta r w - c0 r * Fmodel r w)‖ <
      Real.exp (-|w.im|) * ‖S * (c0 r * Fmodel r w)‖ :=
    lt_of_le_of_lt hlhs_le (lt_of_lt_of_le hsmall hrhs_ge)
  have hlt_S : ‖S * (Delta r w - c0 r * Fmodel r w)‖ < ‖S * (c0 r * Fmodel r w)‖ :=
    lt_of_mul_lt_mul_left hlt_scaled (Real.exp_pos _).le
  rw [norm_mul, norm_mul] at hlt_S
  exact lt_of_mul_lt_mul_left hlt_S hS_pos.le

/-! #### Lower Bounds on `Ffactor r 0`, Rotational Lifting, and Phase A Master Corollary -/

/-- Uniform positive lower bound `exp(-2)` on `exp(-|w.im|) * ‖Ffactor r 0 w‖`
for `w` in the positive-real sector on `sphere 0 ((M + r/2) * π)` with `M ≥ 1`. -/
private lemma Ffactor0_lower_origin_sphere {r : ℕ} (hr : 1 ≤ r) {M : ℕ} (hM : 1 ≤ M) {w : ℂ}
    (hw_norm : ‖w‖ = ((M : ℝ) + (r : ℝ) / 2) * Real.pi)
    (harg : |w.arg| ≤ Real.pi / (2 * (r : ℝ))) :
    Real.exp (-2) ≤ Real.exp (-|w.im|) * ‖Ffactor r ⟨0, by omega⟩ w‖ := by
  let R : ℝ := ((M : ℝ) + (r : ℝ) / 2) * Real.pi
  have hR_ge : 4 < R := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    dsimp only [R]; nlinarith
  by_cases him : 1 ≤ |w.im|
  · -- Large imaginary part: one exponential dominates
    have hF_ge : Real.exp |w.im| - Real.exp (-|w.im|) ≤ ‖Ffactor r ⟨0, by omega⟩ w‖ := by
      unfold Ffactor
      rw [zeta_zero hr]
      have h1 : ‖Complex.exp (w * I)‖ = Real.exp (-w.im) := by
        rw [Complex.norm_exp]; simp
      have h2 : ‖(-1 : ℂ) ^ r * Complex.exp (-w * I)‖ = Real.exp w.im := by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_exp]; simp
      have htri1 := abs_norm_sub_norm_le (Complex.exp (w * I)) (-((-1 : ℂ) ^ r * Complex.exp (-w * I)))
      rw [sub_neg_eq_add, norm_neg, h1, h2] at htri1
      have habs : |Real.exp (-w.im) - Real.exp w.im| = Real.exp |w.im| - Real.exp (-|w.im|) := by
        rcases le_total 0 w.im with h | h
        · rw [abs_of_nonneg h, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))),
            neg_sub]
        · rw [abs_of_nonpos h, neg_neg, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
      rw [habs] at htri1
      exact htri1
    have hmul : 1 - Real.exp (-2) ≤ Real.exp (-|w.im|) * ‖Ffactor r ⟨0, by omega⟩ w‖ := by
      have h1 : Real.exp (-|w.im|) * (Real.exp |w.im| - Real.exp (-|w.im|)) = 1 - Real.exp (-2 * |w.im|) := by
        rw [mul_sub, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
        congr 2; ring
      have h2 : Real.exp (-2 * |w.im|) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      have h3 := mul_le_mul_of_nonneg_left hF_ge (Real.exp_pos (-|w.im|)).le
      linarith
    have hexp2 : Real.exp (-2) ≤ 1 - Real.exp (-2) := by
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have hinv : Real.exp (-2) * Real.exp 2 = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-2 : ℝ)]
    linarith
  · -- Small imaginary part `|w.im| < 1`: `w.re` is very close to `R = (M + r/2) * π`
    push Not at him
    have hre_nn : 0 ≤ w.re := by
      have hcos : 0 ≤ Real.cos w.arg := by
        refine Real.cos_nonneg_of_mem_Icc ?_
        rw [abs_le] at harg
        have h1 : Real.pi / (2 * (r : ℝ)) ≤ Real.pi / 2 := by
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
        constructor <;> linarith
      have hre_eq : w.re = ‖w‖ * Real.cos w.arg := by
        have h := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I w)
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero] at h
        exact h.symm
      rw [hre_eq]
      exact mul_nonneg (norm_nonneg w) hcos
    have hsq : w.re ^ 2 + w.im ^ 2 = R ^ 2 := by
      have h1 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
        rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      rw [h1, hw_norm]
    have hre_le : w.re ≤ R := by nlinarith
    have hdiff_le : R - w.re ≤ 1 / 4 := by
      have hprod : (R - w.re) * (R + w.re) = w.im ^ 2 := by linarith
      have him2 : w.im ^ 2 ≤ 1 := by
        have := sq_le_sq.mpr (show |w.im| ≤ |(1 : ℝ)| by simpa using him.le)
        linarith
      nlinarith
    -- Check `‖exp(2 * w * I) + (-1)^r‖ ≥ 1`
    have hphi_cos : 0 ≤ Real.cos (2 * (w.re - R)) := by
      refine Real.cos_nonneg_of_mem_Icc ?_
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      constructor <;> linarith
    have hexp_2R : Complex.exp (2 * (R : ℂ) * I) = (-1 : ℂ) ^ r := by
      have h1 : 2 * (R : ℂ) * I = (((2 * M + r : ℕ) : ℂ)) * ((Real.pi : ℂ) * I) := by
        dsimp only [R]; push_cast; ring
      rw [h1, Complex.exp_nat_mul, Complex.exp_pi_mul_I, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    have hre_one_add : 1 ≤ (((-1 : ℂ) ^ r * (Complex.exp (2 * (w * I)) + (-1 : ℂ) ^ r))).re := by
      have hsq1 : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hprod_exp : (-1 : ℂ) ^ r * Complex.exp (2 * (w * I)) =
          Complex.exp ((-2 * w.im : ℝ) : ℂ) * Complex.exp (((2 * (w.re - R) : ℝ) : ℂ) * I) := by
        have hinv : Complex.exp (-(2 * (R : ℂ) * I)) = (-1 : ℂ) ^ r := by
          rw [Complex.exp_neg, hexp_2R, ← inv_pow, inv_neg, inv_one]
        rw [← hinv, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        apply Complex.ext
        · simp
        · simp; ring
      rw [mul_add, hsq1, hprod_exp, Complex.add_re, Complex.one_re, Complex.mul_re,
        ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
      have : 0 ≤ Real.exp (-2 * w.im) * Real.cos (2 * (w.re - R)) :=
        mul_nonneg (Real.exp_pos _).le hphi_cos
      linarith
    have hnorm_sum : 1 ≤ ‖Complex.exp (2 * (w * I)) + (-1 : ℂ) ^ r‖ := by
      have h1 : 1 ≤ ‖(-1 : ℂ) ^ r * (Complex.exp (2 * (w * I)) + (-1 : ℂ) ^ r)‖ :=
        le_trans hre_one_add (Complex.re_le_norm _)
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h1
      exact h1
    have hF_fac : Ffactor r ⟨0, by omega⟩ w =
        Complex.exp (-w * I) * (Complex.exp (2 * (w * I)) + (-1 : ℂ) ^ r) := by
      unfold Ffactor
      rw [zeta_zero hr, mul_add, ← Complex.exp_add, show -w * I + 2 * (w * I) = w * I by ring,
        mul_comm (Complex.exp (-w * I)) ((-1 : ℂ) ^ r)]
    have hF_ge : Real.exp w.im ≤ ‖Ffactor r ⟨0, by omega⟩ w‖ := by
      rw [hF_fac, norm_mul, Complex.norm_exp, show (-w * I).re = w.im by simp]
      calc Real.exp w.im = Real.exp w.im * 1 := (mul_one _).symm
        _ ≤ Real.exp w.im * ‖Complex.exp (2 * (w * I)) + (-1 : ℂ) ^ r‖ :=
          mul_le_mul_of_nonneg_left hnorm_sum (Real.exp_pos _).le
    have hprod_ge : Real.exp (-2) ≤ Real.exp (-|w.im|) * Real.exp w.im := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hneg : -|w.im| ≤ w.im := neg_abs_le w.im
      linarith
    exact le_trans hprod_ge (mul_le_mul_of_nonneg_left hF_ge (Real.exp_pos _).le)

/-- Uniform positive lower bound on `exp(-|w.im|) * ‖Ffactor r 0 w‖` on `sphere c ε`
where `c = (M + (r - 1)/2) * π` and `0 < ε < π / 4`. -/
private lemma Ffactor0_lower_small_sphere {r : ℕ} (hr : 1 ≤ r) (M : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < Real.pi / 4) {w : ℂ}
    (hw : w ∈ Metric.sphere ((((M : ℝ) + ((r : ℝ) - 1) / 2) * Real.pi : ℝ) : ℂ) ε) :
    Real.exp (-2 * ε) * min (1 - Real.exp (-ε)) (Real.exp (-2 * ε) * Real.sin ε) ≤
      Real.exp (-|w.im|) * ‖Ffactor r ⟨0, by omega⟩ w‖ := by
  let cR : ℝ := ((M : ℝ) + ((r : ℝ) - 1) / 2) * Real.pi
  let c : ℂ := (cR : ℂ)
  let z : ℂ := w - c
  have hz_norm : ‖z‖ = ε := by
    simpa [z, c, cR, Metric.mem_sphere, dist_eq_norm] using hw
  have hw_im : w.im = z.im := by simp [z, c]
  have him_le : |w.im| ≤ ε := by
    rw [hw_im, ← hz_norm]; exact Complex.abs_im_le_norm z
  -- Compute `exp(2 * c * I) = -(-1)^r`
  have hexp_2c : (-1 : ℂ) ^ r * Complex.exp (2 * (c * I)) = -1 := by
    have h1 : 2 * (c * I) = (((2 * M + (r - 1) : ℕ) : ℂ)) * ((Real.pi : ℂ) * I) := by
      dsimp only [c, cR]
      have hr1 : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by
        cases r with
        | zero => omega
        | succ r' => push_cast; ring
      push_cast; rw [hr1]; ring
    rw [h1, Complex.exp_nat_mul, Complex.exp_pi_mul_I, pow_add, pow_mul, neg_one_sq, one_pow, one_mul,
      ← pow_add, show r + (r - 1) = 2 * (r - 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq,
      one_pow, one_mul]
  let u : ℂ := 2 * (z * I)
  have hu_norm : ‖u‖ = 2 * ε := by
    dsimp only [u]
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, norm_ofNat, hz_norm]
  have hF_fac : ‖Ffactor r ⟨0, by omega⟩ w‖ = Real.exp w.im * ‖1 - Complex.exp u‖ := by
    have h1 : Ffactor r ⟨0, by omega⟩ w =
        Complex.exp (-w * I) * (Complex.exp (2 * (w * I)) + (-1 : ℂ) ^ r) := by
      unfold Ffactor
      rw [zeta_zero hr, mul_add, ← Complex.exp_add, show -w * I + 2 * (w * I) = w * I by ring,
        mul_comm (Complex.exp (-w * I)) ((-1 : ℂ) ^ r)]
    have h2 : (-1 : ℂ) ^ r * (Complex.exp (2 * (w * I)) + (-1 : ℂ) ^ r) = 1 - Complex.exp u := by
      have hsq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hw_eq : 2 * (w * I) = 2 * (c * I) + u := by dsimp [u, z]; ring
      rw [mul_add, hsq, hw_eq, Complex.exp_add, ← mul_assoc, hexp_2c, neg_one_mul]
      ring
    rw [h1, norm_mul, Complex.norm_exp, show (-w * I).re = w.im by simp]
    congr 1
    have h3 := congrArg norm h2
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h3
    exact h3
  -- Bound `‖1 - exp u‖ ≥ min (1 - exp (-ε)) (exp (-2ε) * sin ε)`
  have hu_re_le : |u.re| ≤ 2 * ε := by rw [← hu_norm]; exact Complex.abs_re_le_norm u
  have hu_im_le : |u.im| ≤ 2 * ε := by rw [← hu_norm]; exact Complex.abs_im_le_norm u
  have hu_one_sub : min (1 - Real.exp (-ε)) (Real.exp (-2 * ε) * Real.sin ε) ≤ ‖1 - Complex.exp u‖ := by
    by_cases hre : ε ≤ |u.re|
    · refine le_trans (min_le_left _ _) ?_
      have htri : |1 - Real.exp u.re| ≤ ‖1 - Complex.exp u‖ := by
        have h := abs_norm_sub_norm_le (1 : ℂ) (Complex.exp u)
        rw [norm_one, Complex.norm_exp] at h
        exact h
      refine le_trans ?_ htri
      rcases le_or_gt 0 u.re with hnn | hneg
      · rw [abs_of_nonneg hnn] at hre
        have hge : Real.exp ε ≤ Real.exp u.re := Real.exp_le_exp.mpr hre
        have h1 : 1 ≤ Real.exp ε := Real.one_le_exp hε0.le
        rw [abs_of_nonpos (by linarith), neg_sub]
        have hcomp : 1 - Real.exp (-ε) ≤ Real.exp ε - 1 := by
          have hmul : Real.exp (-ε) * Real.exp ε = 1 := by rw [← Real.exp_add]; simp
          have hsq : 0 ≤ Real.exp (-ε) * (Real.exp ε - 1) ^ 2 := by positivity
          nlinarith
        linarith
      · rw [abs_of_neg hneg] at hre
        have hle : Real.exp u.re ≤ Real.exp (-ε) := Real.exp_le_exp.mpr (by linarith)
        have h1 : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        rw [abs_of_nonneg (by linarith)]
        linarith
    · push Not at hre
      have him_ge : ε ≤ |u.im| := by
        by_contra hlt
        push Not at hlt
        have hsq : u.re ^ 2 + u.im ^ 2 = (2 * ε) ^ 2 := by
          rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu_norm]
        have h1 : u.re ^ 2 < ε ^ 2 := by rw [← sq_abs u.re]; nlinarith [abs_nonneg u.re]
        have h2 : u.im ^ 2 < ε ^ 2 := by rw [← sq_abs u.im]; nlinarith [abs_nonneg u.im]
        nlinarith
      refine le_trans (min_le_right _ _) ?_
      have him_norm : |Real.exp u.re * Real.sin u.im| ≤ ‖1 - Complex.exp u‖ := by
        have h := Complex.abs_im_le_norm (1 - Complex.exp u)
        simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg, Complex.exp_im] at h
        exact h
      rw [abs_mul, abs_of_pos (Real.exp_pos _)] at him_norm
      have hexp_ge : Real.exp (-2 * ε) ≤ Real.exp u.re :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp hu_re_le).1])
      have hsin_ge : Real.sin ε ≤ |Real.sin u.im| := by
        have hsin_abs : |Real.sin u.im| = Real.sin |u.im| := by
          rcases le_total 0 u.im with h | h
          · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
              (by linarith [Real.pi_pos, (abs_le.mp hu_im_le).2]))]
          · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos (by
              have := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ -u.im by linarith)
                (by linarith [Real.pi_pos, (abs_le.mp hu_im_le).1])
              rw [Real.sin_neg] at this; linarith)]
        rw [hsin_abs]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) him_ge
      have hsin_nn : 0 ≤ Real.sin ε :=
        Real.sin_nonneg_of_nonneg_of_le_pi hε0.le (by linarith [Real.pi_pos])
      exact le_trans (mul_le_mul hexp_ge hsin_ge hsin_nn (Real.exp_pos _).le) him_norm
  rw [hF_fac, ← mul_assoc]
  have hmin_nn : 0 ≤ min (1 - Real.exp (-ε)) (Real.exp (-2 * ε) * Real.sin ε) := by
    refine le_min ?_ ?_
    · have : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    · exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hε0.le (by linarith [Real.pi_pos]))
  have hexp_im : Real.exp (-2 * ε) ≤ Real.exp (-|w.im|) * Real.exp w.im := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith [neg_abs_le w.im]
  exact mul_le_mul hexp_im hu_one_sub hmin_nn (by positivity)

/-- Every nonzero `z : ℂ` can be rotated by a power `xiRot r ^ j` into the sector `|arg w| ≤ π / (2r)`. -/
private lemma exists_xiRot_pow_mul_in_sector {r : ℕ} (hr : 1 ≤ r) {z : ℂ} (hz : z ≠ 0) :
    ∃ j : ℕ, ‖xiRot r ^ j * z‖ = ‖z‖ ∧ |(xiRot r ^ j * z).arg| ≤ Real.pi / (2 * (r : ℝ)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let k : ℤ := ⌊z.arg * (r : ℝ) / Real.pi + 1 / 2⌋
  let j : ℕ := ((-k) % (2 * r : ℤ)).toNat
  have hj_mod : (j : ℤ) = (-k) % (2 * r : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg (-k) (by omega))
  have hxi_norm : ‖xiRot r ^ j‖ = 1 := by
    rw [norm_pow]
    unfold xiRot
    rw [show I * (Real.pi : ℂ) / (r : ℂ) = (((Real.pi / (r : ℝ) : ℝ) : ℂ)) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_pow]
  have hxi_eq : xiRot r ^ j = Complex.exp (((-(k : ℝ) * Real.pi / (r : ℝ) : ℝ) : ℂ) * I) := by
    unfold xiRot
    rw [← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-((-k) / (2 * r : ℤ)), ?_⟩
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv : (-k : ℤ) = (2 * r : ℤ) * ((-k) / (2 * r : ℤ)) + (j : ℤ) := by
      rw [hj_mod]; exact (Int.mul_ediv_add_emod (-k) (2 * r : ℤ)).symm
    have hdivC : -(k : ℂ) = 2 * (r : ℂ) * (((-k) / (2 * r : ℤ) : ℤ) : ℂ) + (j : ℂ) := by
      exact_mod_cast hdiv
    push_cast
    rw [show (j : ℂ) * (I * (Real.pi : ℂ) / (r : ℂ)) = (j : ℂ) * (Real.pi : ℂ) * I / (r : ℂ) by ring]
    have hkj : (j : ℂ) = -(k : ℂ) - 2 * (r : ℂ) * (((-k) / (2 * r : ℤ) : ℤ) : ℂ) := by
      linear_combination -hdivC
    rw [hkj]
    field_simp [hr0]
    ring
  let θ : ℝ := z.arg - (k : ℝ) * Real.pi / (r : ℝ)
  have hθ_bound : |θ| ≤ Real.pi / (2 * (r : ℝ)) := by
    have hfl1 : (k : ℝ) ≤ z.arg * (r : ℝ) / Real.pi + 1 / 2 := Int.floor_le _
    have hfl2 : z.arg * (r : ℝ) / Real.pi + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hθ_eq : θ = (z.arg * (r : ℝ) / Real.pi - (k : ℝ)) * (Real.pi / (r : ℝ)) := by
      dsimp only [θ]; field_simp [hrpos.ne', Real.pi_ne_zero]
    rw [hθ_eq, abs_mul, abs_of_pos (div_pos Real.pi_pos hrpos)]
    have habs : |z.arg * (r : ℝ) / Real.pi - (k : ℝ)| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith
    calc |z.arg * (r : ℝ) / Real.pi - (k : ℝ)| * (Real.pi / (r : ℝ))
        ≤ (1 / 2) * (Real.pi / (r : ℝ)) := mul_le_mul_of_nonneg_right habs (div_pos Real.pi_pos hrpos).le
      _ = Real.pi / (2 * (r : ℝ)) := by ring
  have hw_eq : xiRot r ^ j * z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * I) := by
    conv_lhs => rw [hxi_eq, ← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    dsimp only [θ]; push_cast; ring
  have hθ_Ioc : θ ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [abs_le] at hθ_bound
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hhalf : Real.pi / (2 * (r : ℝ)) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
    constructor <;> linarith [Real.pi_pos]
  refine ⟨j, ?_, ?_⟩
  · rw [norm_mul, hxi_norm, one_mul]
  · rw [hw_eq, Complex.arg_real_mul _ (norm_pos_iff.mpr hz), Complex.arg_exp_mul_I]
    have hmod : toIocMod Real.two_pi_pos (-Real.pi) θ = θ :=
      toIocMod_eq_self Real.two_pi_pos |>.mpr (by simpa [Real.two_pi_pos, neg_add_eq_sub, two_mul] using hθ_Ioc)
    rw [hmod]
    exact hθ_bound

private lemma Delta_xiRot_pow_mul {r : ℕ} (hr : 1 ≤ r) (j : ℕ) (w : ℂ) :
    Delta r (xiRot r ^ j * w) = ((-1 : ℂ) ^ r) ^ j * Delta r w := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, Delta_xiRot_mul hr, ih, pow_succ']
    ring

private lemma Fmodel_xiRot_pow_mul {r : ℕ} (hr : 1 ≤ r) (j : ℕ) (w : ℂ) :
    Fmodel r (xiRot r ^ j * w) = ((-1 : ℂ) ^ r) ^ j * Fmodel r w := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, Fmodel_xiRot_mul hr, ih, pow_succ']
    ring

/-- Sum of geometric nullities of `Nmat r t` over positive real `t ∈ (0, R)`. -/
noncomputable def posZeroCount (r : ℕ) (R : ℝ) : ℕ :=
  ∑ᶠ t : ℝ, if 0 < t ∧ t < R then
    Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (Nmat r (t : ℂ)))) else 0

private lemma Delta_not_identically_zero {r : ℕ} (hr : 1 ≤ r) : ∃ z : ℂ, Delta r z ≠ 0 := by
  by_contra hall
  push Not at hall
  have htop : analyticOrderAt (Delta r) 0 = ⊤ :=
    analyticOrderAt_eq_top.mpr (Filter.Eventually.of_forall hall)
  rw [analyticOrderAt_Delta_zero hr] at htop
  exact ENat.natCast_ne_top _ htop

open Classical in
private lemma Delta_zero_support_finite {r : ℕ} (hr : 1 ≤ r) (c : ℂ) (R : ℝ) :
    (Function.support fun u : ℂ => if u ∈ ball c R then (analyticOrderAt (Delta r) u).toNat else 0).Finite := by
  have hU := (analyticOnNhd_Delta r).mono (Set.subset_univ (closedBall c (|R| + 1)))
  have hdiv_fin := (MeromorphicOn.divisor (Delta r) (closedBall c (|R| + 1))).finiteSupport
    (isCompact_closedBall c (|R| + 1))
  have hnt : ∀ u : ℂ, analyticOrderAt (Delta r) u ≠ ⊤ := by
    intro u htop
    obtain ⟨z, hz⟩ := Delta_not_identically_zero hr
    have h0 := (analyticOnNhd_Delta r).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ u) (analyticOrderAt_eq_top.mp htop)
    exact hz (h0 (Set.mem_univ z))
  refine hdiv_fin.subset fun u hu => ?_
  rw [Function.mem_support] at hu ⊢
  by_cases hub : u ∈ ball c R
  · simp only [if_pos hub] at hu
    have hucl : u ∈ closedBall c (|R| + 1) := by
      rw [mem_closedBall]; rw [mem_ball] at hub; linarith [le_abs_self R]
    have h1 := MeromorphicOn.AnalyticOnNhd.divisor_apply hU hucl
    have h2 := hnt u
    lift analyticOrderAt (Delta r) u to ℕ using h2 with k hk
    simp only [ENat.toNat_natCast] at hu
    rw [h1]
    simpa using hu
  · simp only [if_neg hub] at hu
    exact absurd rfl hu

open Classical in
private lemma posZeroCount_support_finite {r : ℕ} (hr : 1 ≤ r) (R : ℝ) :
    (Function.support fun t : ℝ => if 0 < t ∧ t < R then
      Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (Nmat r (t : ℂ)))) else 0).Finite := by
  have hfin := Delta_zero_support_finite hr 0 R
  have hinj : Function.Injective (fun t : ℝ => (t : ℂ)) := Complex.ofReal_injective
  refine (hfin.preimage hinj.injOn).subset fun t ht => ?_
  rw [Function.mem_support] at ht
  by_cases hI : 0 < t ∧ t < R
  · simp only [if_pos hI] at ht
    simp only [Set.mem_preimage, Function.mem_support]
    have hmem : (t : ℂ) ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hI.1]
      exact hI.2
    rw [if_pos hmem, analyticOrderAt_Delta_eq_nullity hr hI.1, ENat.toNat_natCast]
    exact ht
  · simp only [if_neg hI] at ht
    exact absurd rfl ht

/-- Exact decomposition of `zeroCountBall (Delta r) 0 R` into the order `r^2` zero at `0`
plus `2r` identical rays of positive real roots. -/
lemma zeroCountBall_Delta_eq {r : ℕ} (hr : 1 ≤ r) {R : ℝ} (hR : 0 < R) :
    zeroCountBall (Delta r) 0 R = r ^ 2 + 2 * r * posZeroCount r R := by
  classical
  let f : ℂ → ℕ := fun u => if u ∈ ball (0 : ℂ) R then (analyticOrderAt (Delta r) u).toNat else 0
  let g : ℝ → ℕ := fun t => if 0 < t ∧ t < R then
    Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (Nmat r (t : ℂ)))) else 0
  have hf_fin : (Function.support f).Finite := Delta_zero_support_finite hr 0 R
  have hg_fin : (Function.support g).Finite := posZeroCount_support_finite hr R
  let S : Finset ℂ := hf_fin.toFinset
  let T : Finset ℝ := hg_fin.toFinset
  have hf0 : f 0 = r ^ 2 := by
    simp only [f, mem_ball_self hR, ↓reduceIte, analyticOrderAt_Delta_zero hr, ENat.toNat_natCast]
  have h0S : (0 : ℂ) ∈ S := by
    rw [Set.Finite.mem_toFinset, Function.mem_support, hf0]
    positivity
  have hzero_count : zeroCountBall (Delta r) 0 R = ∑ u ∈ S, f u :=
    finsum_eq_sum_of_support_subset f (by intro u hu; exact hf_fin.mem_toFinset.mpr hu)
  have hpos_count : posZeroCount r R = ∑ t ∈ T, g t :=
    finsum_eq_sum_of_support_subset g (by intro t ht; exact hg_fin.mem_toFinset.mpr ht)
  rw [hzero_count, hpos_count, ← Finset.add_sum_erase S f h0S, hf0]
  congr 1
  -- Bijection between `Fin (2 * r) × T` and `S.erase 0` via `(j, t) ↦ xiRot r ^ j * t`
  have hbij : ∑ u ∈ S.erase 0, f u = ∑ p ∈ (Finset.univ : Finset (Fin (2 * r))) ×ˢ T, g p.2 := by
    symm
    refine Finset.sum_bij (fun p _ => xiRot r ^ p.1.val * (p.2 : ℂ)) ?_ ?_ ?_ ?_
    · intro ⟨j, t⟩ hp
      have htT : t ∈ T := (Finset.mem_product.mp hp).2
      have hgt : g t ≠ 0 := Function.mem_support.mp (hg_fin.mem_toFinset.mp htT)
      have hI : 0 < t ∧ t < R := by
        by_contra hnot; simp [g, hnot] at hgt
      have hxi_norm : ‖xiRot r ^ j.val‖ = 1 := by
        rw [norm_pow]; unfold xiRot
        rw [show I * (Real.pi : ℂ) / (r : ℂ) = (((Real.pi / (r : ℝ) : ℝ) : ℂ)) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_pow]
      have hne0 : xiRot r ^ j.val * (t : ℂ) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _)) (Complex.ofReal_ne_zero.mpr hI.1.ne')
      refine Finset.mem_erase.mpr ⟨hne0, hf_fin.mem_toFinset.mpr (Function.mem_support.mpr ?_)⟩
      have hmem : xiRot r ^ j.val * (t : ℂ) ∈ ball (0 : ℂ) R := by
        rw [mem_ball, dist_zero_right, norm_mul, hxi_norm, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hI.1]
        exact hI.2
      simp only [f, if_pos hmem, analyticOrderAt_Delta_xiRot_pow_mul hr,
        analyticOrderAt_Delta_eq_nullity hr hI.1, ENat.toNat_natCast]
      simpa [g, hI] using hgt
    · intro ⟨j₁, t₁⟩ hp₁ ⟨j₂, t₂⟩ hp₂ heq
      have ht₁ : 0 < t₁ := by
        have hgt := Function.mem_support.mp (hg_fin.mem_toFinset.mp (Finset.mem_product.mp hp₁).2)
        by_contra h; exact hgt (by simp [g, h])
      have ht₂ : 0 < t₂ := by
        have hgt := Function.mem_support.mp (hg_fin.mem_toFinset.mp (Finset.mem_product.mp hp₂).2)
        by_contra h; exact hgt (by simp [g, h])
      have hxi_n : ∀ k : ℕ, ‖xiRot r ^ k‖ = 1 := fun k => by
        rw [norm_pow]; unfold xiRot
        rw [show I * (Real.pi : ℂ) / (r : ℂ) = (((Real.pi / (r : ℝ) : ℝ) : ℂ)) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_pow]
      have ht_eq : t₁ = t₂ := by
        have hn := congrArg norm heq
        rw [norm_mul, norm_mul, hxi_n, hxi_n, one_mul, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht₁, abs_of_pos ht₂] at hn
        exact hn
      subst ht_eq
      have hxi_eq : xiRot r ^ j₁.val = xiRot r ^ j₂.val :=
        mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr ht₁.ne') heq
      have hz_eq : zeta r j₁.val = zeta r j₂.val := by
        have h1 := zeta_add hr 0 j₁.val
        have h2 := zeta_add hr 0 j₂.val
        rw [zero_add] at h1 h2
        rw [h1, h2, hxi_eq]
      have hj_eq : j₁ = j₂ := zeta_injOn hr hz_eq
      exact Prod.ext hj_eq rfl
    · intro u hu
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      have hfu : f u ≠ 0 := Function.mem_support.mp (hf_fin.mem_toFinset.mp (Finset.mem_erase.mp hu).2)
      have hub : u ∈ ball (0 : ℂ) R := by
        by_contra h; simp only [f, if_neg h] at hfu; exact hfu rfl
      have hdu : Delta r u = 0 := by
        by_contra hne
        have ho := (analyticOnNhd_Delta r u (Set.mem_univ _)).analyticOrderAt_eq_zero.mpr hne
        simp only [f, if_pos hub, ho] at hfu; exact hfu rfl
      obtain ⟨j, hj⟩ := Delta_zero_on_ray hr hu0 hdu
      refine ⟨(j, ‖u‖), ?_, hj.symm⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_univ j, hg_fin.mem_toFinset.mpr (Function.mem_support.mpr ?_)⟩
      have hI : 0 < ‖u‖ ∧ ‖u‖ < R := ⟨norm_pos_iff.mpr hu0, by simpa [mem_ball, dist_zero_right] using hub⟩
      simp only [g, if_pos hI]
      have hord : analyticOrderAt (Delta r) u = analyticOrderAt (Delta r) (‖u‖ : ℂ) := by
        conv_lhs => rw [hj]
        exact analyticOrderAt_Delta_xiRot_pow_mul hr j.val (‖u‖ : ℂ)
      rw [analyticOrderAt_Delta_eq_nullity hr hI.1] at hord
      simp only [f, if_pos hub, hord, ENat.toNat_natCast] at hfu
      exact hfu
    · intro ⟨j, t⟩ hp
      have htT : t ∈ T := (Finset.mem_product.mp hp).2
      have hgt : g t ≠ 0 := Function.mem_support.mp (hg_fin.mem_toFinset.mp htT)
      have hI : 0 < t ∧ t < R := by
        by_contra hnot; simp [g, hnot] at hgt
      have hxi_norm : ‖xiRot r ^ j.val‖ = 1 := by
        rw [norm_pow]; unfold xiRot
        rw [show I * (Real.pi : ℂ) / (r : ℂ) = (((Real.pi / (r : ℝ) : ℝ) : ℂ)) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_pow]
      have hmem : xiRot r ^ j.val * (t : ℂ) ∈ ball (0 : ℂ) R := by
        rw [mem_ball, dist_zero_right, norm_mul, hxi_norm, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hI.1]
        exact hI.2
      simp only [f, g, if_pos hmem, if_pos hI, analyticOrderAt_Delta_xiRot_pow_mul hr,
        analyticOrderAt_Delta_eq_nullity hr hI.1, ENat.toNat_natCast]
  rw [hbij, Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma posZeroCount_mono {r : ℕ} (hr : 1 ≤ r) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    posZeroCount r R₁ ≤ posZeroCount r R₂ := by
  classical
  let g₁ : ℝ → ℕ := fun t => if 0 < t ∧ t < R₁ then
    Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (Nmat r (t : ℂ)))) else 0
  let g₂ : ℝ → ℕ := fun t => if 0 < t ∧ t < R₂ then
    Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (Nmat r (t : ℂ)))) else 0
  have hfin₂ := posZeroCount_support_finite hr R₂
  let T : Finset ℝ := hfin₂.toFinset
  have hsub₁ : Function.support g₁ ⊆ (T : Set ℝ) := by
    intro t ht
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
    rw [Function.mem_support] at ht
    by_cases h1 : 0 < t ∧ t < R₁
    · have h2 : 0 < t ∧ t < R₂ := ⟨h1.1, lt_of_lt_of_le h1.2 hR⟩
      simpa [g₁, g₂, h1, h2] using ht
    · simp [g₁, h1] at ht
  unfold posZeroCount
  rw [finsum_eq_sum_of_support_subset g₁ hsub₁,
    finsum_eq_sum_of_support_subset g₂ (fun t ht => hfin₂.mem_toFinset.mpr ht)]
  refine Finset.sum_le_sum fun t _ => ?_
  dsimp only [g₁, g₂]
  split_ifs with h1 h2
  · exact le_refl _
  · exfalso; exact h2 ⟨h1.1, lt_of_lt_of_le h1.2 hR⟩
  · exact Nat.zero_le _
  · exact le_refl _

private lemma posZeroCount_add_one_le {r : ℕ} (hr : 1 ≤ r) {R₁ R₂ t₀ : ℝ}
    (hR : R₁ ≤ R₂) (ht₀_pos : 0 < t₀) (ht₀_lo : R₁ ≤ t₀) (ht₀_hi : t₀ < R₂)
    (hnull : 1 ≤ Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (Nmat r (t₀ : ℂ))))) :
    posZeroCount r R₁ + 1 ≤ posZeroCount r R₂ := by
  classical
  let g₁ : ℝ → ℕ := fun t => if 0 < t ∧ t < R₁ then
    Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (Nmat r (t : ℂ)))) else 0
  let g₂ : ℝ → ℕ := fun t => if 0 < t ∧ t < R₂ then
    Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (Nmat r (t : ℂ)))) else 0
  have hfin₂ := posZeroCount_support_finite hr R₂
  let T : Finset ℝ := hfin₂.toFinset
  have ht₀_mem : t₀ ∈ T := by
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    simp only [if_pos (And.intro ht₀_pos ht₀_hi)]
    omega
  have hsub₁ : Function.support g₁ ⊆ (T : Set ℝ) := by
    intro t ht
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
    rw [Function.mem_support] at ht
    by_cases h1 : 0 < t ∧ t < R₁
    · have h2 : 0 < t ∧ t < R₂ := ⟨h1.1, lt_of_lt_of_le h1.2 hR⟩
      simpa [g₁, g₂, h1, h2] using ht
    · simp [g₁, h1] at ht
  unfold posZeroCount
  rw [finsum_eq_sum_of_support_subset g₁ hsub₁,
    finsum_eq_sum_of_support_subset g₂ (fun t ht => hfin₂.mem_toFinset.mpr ht),
    ← Finset.add_sum_erase T g₁ ht₀_mem, ← Finset.add_sum_erase T g₂ ht₀_mem]
  have hg₁_t₀ : g₁ t₀ = 0 := by
    have : ¬ (0 < t₀ ∧ t₀ < R₁) := fun h => not_lt_of_ge ht₀_lo h.2
    simp [g₁, this]
  have hg₂_t₀ : 1 ≤ g₂ t₀ := by
    simp only [g₂, if_pos (And.intro ht₀_pos ht₀_hi)]
    exact hnull
  have hsum_le : ∑ t ∈ T.erase t₀, g₁ t ≤ ∑ t ∈ T.erase t₀, g₂ t := by
    refine Finset.sum_le_sum fun t _ => ?_
    dsimp only [g₁, g₂]
    split_ifs with h1 h2
    · exact le_refl _
    · exfalso; exact h2 ⟨h1.1, lt_of_lt_of_le h1.2 hR⟩
    · exact Nat.zero_le _
    · exact le_refl _
  omega

/-- **Phase A Master Corollary**: for every `r ≥ 1` and `0 < ε < π / 4`,
for all sufficiently large `M : ℕ`, the positive real roots of `Delta r` (counted with geometric
nullity) satisfy `posZeroCount r ((M + (r - 1)/2) * π - ε) = M - 1` and
`posZeroCount r ((M + (r - 1)/2) * π + ε) = M`. -/
lemma phase_A_master {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < Real.pi / 4) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      posZeroCount r ((((M : ℝ) + ((r : ℝ) - 1) / 2) * Real.pi) - ε) = M - 1 ∧
      posZeroCount r ((((M : ℝ) + ((r : ℝ) - 1) / 2) * Real.pi) + ε) = M := by
  let s_sin : ℝ := Real.sin (Real.pi / (2 * (r : ℝ)))
  have hs_pos : 0 < s_sin := sin_pi_div_two_mul_pos hr
  have hc0_pos : 0 < ‖c0 r‖ := norm_pos_iff.mpr (c0_ne_zero hr)
  let C : ℝ := ((r - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (r - 1)
  let A_const : ℝ := ((2 * r).factorial : ℝ) * ((2 * r : ℕ) : ℝ) + ‖c0 r‖ * 2 * C
  let m₁ : ℝ := Real.exp (-2)
  let m₂ : ℝ := Real.exp (-2 * ε) * min (1 - Real.exp (-ε)) (Real.exp (-2 * ε) * Real.sin ε)
  have hm₁_pos : 0 < m₁ := Real.exp_pos _
  have hm₂_pos : 0 < m₂ := by
    refine mul_pos (Real.exp_pos _) (lt_min ?_ ?_)
    · have : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    · exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos]))
  let m_min : ℝ := min m₁ m₂
  have hm_min_pos : 0 < m_min := lt_min hm₁_pos hm₂_pos
  -- Choose `R_thresh > 0` so that for all `x ≥ R_thresh`, `exp(-x * s_sin)` satisfies the Rouché inequality
  let B_ratio : ℝ := (A_const + ‖c0 r‖ * m_min * C) / (‖c0 r‖ * m_min)
  have hB_pos : 0 < B_ratio := by
    have h1 : 0 < ((2 * r).factorial : ℝ) * ((2 * r : ℕ) : ℝ) := by positivity
    have h2 : 0 ≤ ‖c0 r‖ * 2 * C := by positivity
    have h3 : 0 ≤ ‖c0 r‖ * m_min * C := by positivity
    exact div_pos (by linarith) (mul_pos hc0_pos hm_min_pos)
  let R_thresh : ℝ := max 10 (max ((Real.log (B_ratio + 1) + 1) / s_sin) (4 * ε / s_sin + 2 * ε))
  have hsmall_of_ge : ∀ {x m : ℝ}, R_thresh ≤ x → m_min ≤ m →
      A_const * Real.exp (-x * s_sin) < ‖c0 r‖ * m * (1 - C * Real.exp (-x * s_sin)) := by
    intro x m hx hm
    have hx_log : (Real.log (B_ratio + 1) + 1) / s_sin ≤ x :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
    have hxs : Real.log (B_ratio + 1) < x * s_sin := by
      have h1 : Real.log (B_ratio + 1) + 1 ≤ x * s_sin := (div_le_iff₀ hs_pos).mp hx_log
      linarith
    have hexp_lt : B_ratio < Real.exp (x * s_sin) := by
      have h1 : B_ratio + 1 < Real.exp (x * s_sin) := by
        rw [← Real.exp_log (by linarith : 0 < B_ratio + 1)]
        exact Real.exp_lt_exp.mpr hxs
      linarith
    have hδ_lt : Real.exp (-x * s_sin) < (‖c0 r‖ * m_min) / (A_const + ‖c0 r‖ * m_min * C) := by
      have hden_pos : 0 < A_const + ‖c0 r‖ * m_min * C := by
        have h1 : 0 < ((2 * r).factorial : ℝ) * ((2 * r : ℕ) : ℝ) := by positivity
        have h2 : 0 ≤ ‖c0 r‖ * 2 * C := by positivity
        have h3 : 0 ≤ ‖c0 r‖ * m_min * C := by positivity
        linarith
      have hinv : Real.exp (-x * s_sin) = (Real.exp (x * s_sin))⁻¹ := by
        rw [← Real.exp_neg, neg_mul]
      rw [hinv]
      have hB_inv : (B_ratio)⁻¹ = (‖c0 r‖ * m_min) / (A_const + ‖c0 r‖ * m_min * C) := by
        dsimp only [B_ratio]; rw [inv_div]
      rw [← hB_inv]
      exact (inv_lt_inv₀ (Real.exp_pos _) hB_pos).mpr hexp_lt
    have hden_pos : 0 < A_const + ‖c0 r‖ * m_min * C := by
      have h1 : 0 < ((2 * r).factorial : ℝ) * ((2 * r : ℕ) : ℝ) := by positivity
      have h2 : 0 ≤ ‖c0 r‖ * 2 * C := by positivity
      have h3 : 0 ≤ ‖c0 r‖ * m_min * C := by positivity
      linarith
    have hprod_lt : (A_const + ‖c0 r‖ * m_min * C) * Real.exp (-x * s_sin) < ‖c0 r‖ * m_min := by
      have := (lt_div_iff₀ hden_pos).mp hδ_lt
      linarith
    have h1_sub_pos : 0 < 1 - C * Real.exp (-x * s_sin) := by
      have hA_nn : 0 ≤ A_const * Real.exp (-x * s_sin) := by positivity
      nlinarith [mul_pos hc0_pos hm_min_pos]
    have hmono : ‖c0 r‖ * m_min * (1 - C * Real.exp (-x * s_sin)) ≤
        ‖c0 r‖ * m * (1 - C * Real.exp (-x * s_sin)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hc0_pos.le) h1_sub_pos.le
    linarith
  -- Pick `M₀ : ℕ` large enough
  obtain ⟨N, hN⟩ := exists_nat_gt (R_thresh / Real.pi + 2)
  refine ⟨max 2 N, fun M hM => ?_⟩
  have hM2 : 2 ≤ M := le_trans (le_max_left _ _) hM
  have hMN : N ≤ M := le_trans (le_max_right _ _) hM
  have hM_real : R_thresh / Real.pi + 2 < (M : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hMN)
  -- Step 1: Rouché on `sphere 0 ((K + r/2) * π)` for any `K ≥ M - 1`
  have hcount_origin : ∀ K : ℕ, M - 1 ≤ K →
      posZeroCount r (((K : ℝ) + (r : ℝ) / 2) * Real.pi) = K := by
    intro K hK
    have hK1 : 1 ≤ K := by omega
    let R : ℝ := ((K : ℝ) + (r : ℝ) / 2) * Real.pi
    have hR_ge : R_thresh ≤ R := by
      have hK_real : (M : ℝ) - 1 ≤ (K : ℝ) := by
        have : M - 1 ≤ K := hK
        have : ((M - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast this
        rw [Nat.cast_sub (by omega : 1 ≤ M)] at this
        simpa using this
      have hr_nn : (0 : ℝ) ≤ (r : ℝ) / 2 := by positivity
      have h1 : R_thresh / Real.pi + 1 < (K : ℝ) + (r : ℝ) / 2 := by linarith
      have h2 := (div_lt_iff₀ Real.pi_pos).mp (show R_thresh / Real.pi < (K : ℝ) + (r : ℝ) / 2 by linarith)
      dsimp only [R]; linarith
    have hR_pos : 0 < R := lt_of_lt_of_le (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hR_ge
    have hrouche : zeroCountBall (Delta r) 0 R = zeroCountBall (fun z => c0 r * Fmodel r z) 0 R := by
      refine rouche_entire (analyticOnNhd_Delta r)
        ((analyticOnNhd_const).mul (analyticOnNhd_Fmodel r)) hR_pos fun z hz => ?_
      have hz_norm : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz_norm; linarith
      obtain ⟨j, hj_norm, hj_arg⟩ := exists_xiRot_pow_mul_in_sector hr hz_ne
      let w : ℂ := xiRot r ^ j * z
      have hw_norm : ‖w‖ = R := by rw [hj_norm, hz_norm]
      have hF0 := Ffactor0_lower_origin_sphere hr hK1 hw_norm hj_arg
      have hsm := hsmall_of_ge (x := ‖w‖) (m := m₁) (by rw [hw_norm]; exact hR_ge) (min_le_left _ _)
      have hlt_w := sector_approx_bound hr hj_arg hm₁_pos hF0 hsm
      have hrot_eq : ∀ u : ℂ, ‖((-1 : ℂ) ^ r) ^ j * u‖ = ‖u‖ := fun u => by
        rw [norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_pow, one_mul]
      have h1 : ‖Delta r w - c0 r * Fmodel r w‖ = ‖Delta r z - c0 r * Fmodel r z‖ := by
        dsimp only [w]
        rw [Delta_xiRot_pow_mul hr, Fmodel_xiRot_pow_mul hr,
          show ((-1 : ℂ) ^ r) ^ j * Delta r z - c0 r * (((-1 : ℂ) ^ r) ^ j * Fmodel r z) =
            ((-1 : ℂ) ^ r) ^ j * (Delta r z - c0 r * Fmodel r z) by ring, hrot_eq]
      have h2 : ‖c0 r * Fmodel r w‖ = ‖c0 r * Fmodel r z‖ := by
        dsimp only [w]
        rw [Fmodel_xiRot_pow_mul hr,
          show c0 r * (((-1 : ℂ) ^ r) ^ j * Fmodel r z) = ((-1 : ℂ) ^ r) ^ j * (c0 r * Fmodel r z) by ring,
          hrot_eq]
      rw [← h1, ← h2]
      exact hlt_w
    have hconst_cnt : zeroCountBall (fun z => c0 r * Fmodel r z) 0 R = zeroCountBall (Fmodel r) 0 R := by
      unfold zeroCountBall
      congr 1; ext u
      by_cases hub : u ∈ ball (0 : ℂ) R
      · simp only [if_pos hub]
        have hmul := analyticOrderAt_mul (analyticAt_const (v := c0 r) (x := u))
          (analyticOnNhd_Fmodel r u (Set.mem_univ _))
        have h0 : analyticOrderAt (fun _ : ℂ => c0 r) u = 0 :=
          analyticAt_const.analyticOrderAt_eq_zero.mpr (c0_ne_zero hr)
        have heq : (fun z => c0 r * Fmodel r z) = (fun _ => c0 r) * Fmodel r := rfl
        rw [heq, hmul, h0, zero_add]
      · simp [hub]
    rw [hconst_cnt, zeroCountBall_Fmodel_origin hr K, zeroCountBall_Delta_eq hr hR_pos] at hrouche
    have h2r_pos : 0 < 2 * r := by omega
    have hmul_eq : 2 * r * posZeroCount r R = 2 * r * K := by omega
    exact Nat.eq_of_mul_eq_mul_left h2r_pos hmul_eq
  -- Step 2: Rouché on `sphere c ε` where `c = (M + (r - 1)/2) * π`
  let cR : ℝ := ((M : ℝ) + ((r : ℝ) - 1) / 2) * Real.pi
  let c : ℂ := (cR : ℂ)
  have hcR_ge : R_thresh + ε ≤ cR := by
    have hr_nn : (0 : ℝ) ≤ ((r : ℝ) - 1) / 2 := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have h1 : R_thresh / Real.pi + 1 < (M : ℝ) + ((r : ℝ) - 1) / 2 := by linarith
    have h2 : R_thresh + Real.pi < cR := by
      have := (div_lt_iff₀ Real.pi_pos).mp (show R_thresh / Real.pi < (M : ℝ) + ((r : ℝ) - 1) / 2 - 1 by linarith)
      dsimp only [cR]; linarith
    linarith [Real.pi_pos]
  have hcR_pos : 0 < cR := by
    have : (10 : ℝ) ≤ R_thresh := le_max_left _ _; linarith
  have hc_norm : ‖c‖ = cR := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcR_pos]
  have hcR_sin : ε < cR * s_sin := by
    have h1 : 4 * ε / s_sin + 2 * ε ≤ R_thresh :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : 4 * ε / s_sin < cR := by linarith
    have h3 : 4 * ε < cR * s_sin := (div_lt_iff₀ hs_pos).mp h2
    linarith
  have hrouche_small : zeroCountBall (Delta r) c ε = 1 := by
    have h1 : zeroCountBall (Delta r) c ε = zeroCountBall (fun z => c0 r * Fmodel r z) c ε := by
      refine rouche_entire (analyticOnNhd_Delta r)
        ((analyticOnNhd_const).mul (analyticOnNhd_Fmodel r)) hε0 fun w hw => ?_
      have hdist : ‖w - c‖ = ε := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
      have hw_norm_ge : R_thresh ≤ ‖w‖ := by
        have htri := norm_sub_norm_le c w
        rw [norm_sub_rev, hdist, hc_norm] at htri
        linarith
      have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hw_norm_ge
      have hw_re_pos : 0 < w.re := by
        have hre_sub : |w.re - cR| ≤ ε := by
          have := Complex.abs_re_le_norm (w - c)
          simpa [c, hdist] using this
        have h10 : (10 : ℝ) ≤ R_thresh := le_max_left _ _
        linarith [(abs_le.mp hre_sub).1]
      have hw_arg : |w.arg| ≤ Real.pi / (2 * (r : ℝ)) := by
        have hw_im_le : |w.im| ≤ ε := by
          have := Complex.abs_im_le_norm (w - c)
          simpa [c, hdist] using this
        have harg_half : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re_pos)
        have hsin_arg : Real.sin |w.arg| = |w.im| / ‖w‖ := by
          have h1 : |Real.sin w.arg| = |w.im| / ‖w‖ := by
            rw [Complex.sin_arg w, abs_div, abs_of_pos hw_pos]
          rw [← h1]
          rcases le_total 0 w.arg with h | h
          · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
              (by linarith [Real.pi_pos, (abs_lt.mp harg_half).2]))]
          · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos (by
              have := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ -w.arg by linarith)
                (by linarith [Real.pi_pos, (abs_lt.mp harg_half).1])
              rw [Real.sin_neg] at this; linarith)]
        have hsin_le : Real.sin |w.arg| ≤ s_sin := by
          rw [hsin_arg, div_le_iff₀ hw_pos]
          have h4 : 4 * ε / s_sin ≤ R_thresh := by
            have := le_trans (le_max_right _ _) (le_max_right _ _ : _ ≤ R_thresh)
            linarith
          have h5 : 4 * ε ≤ R_thresh * s_sin := (div_le_iff₀ hs_pos).mp h4
          nlinarith
        have hbase_hi : Real.pi / (2 * (r : ℝ)) ≤ Real.pi / 2 := by
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
        by_contra hgt
        push Not at hgt
        have hstrict := Real.strictMonoOn_sin
          (show Real.pi / (2 * (r : ℝ)) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) by
            constructor <;> linarith [div_pos Real.pi_pos (show (0 : ℝ) < 2 * (r : ℝ) by positivity), Real.pi_pos])
          (show |w.arg| ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) by
            constructor <;> linarith [abs_nonneg w.arg]) hgt
        linarith
      have hF0 := Ffactor0_lower_small_sphere hr M hε0 hε hw
      have hsm := hsmall_of_ge (x := ‖w‖) (m := m₂) hw_norm_ge (min_le_right _ _)
      exact sector_approx_bound hr hw_arg hm₂_pos hF0 hsm
    have hconst_cnt : zeroCountBall (fun z => c0 r * Fmodel r z) c ε = zeroCountBall (Fmodel r) c ε := by
      unfold zeroCountBall
      congr 1; ext u
      by_cases hub : u ∈ ball c ε
      · simp only [if_pos hub]
        have hmul := analyticOrderAt_mul (analyticAt_const (v := c0 r) (x := u))
          (analyticOnNhd_Fmodel r u (Set.mem_univ _))
        have h0 : analyticOrderAt (fun _ : ℂ => c0 r) u = 0 :=
          analyticAt_const.analyticOrderAt_eq_zero.mpr (c0_ne_zero hr)
        have heq : (fun z => c0 r * Fmodel r z) = (fun _ => c0 r) * Fmodel r := rfl
        rw [heq, hmul, h0, zero_add]
      · simp [hub]
    rw [h1, hconst_cnt]
    exact zeroCountBall_Fmodel_small hr hε0 hε hcR_sin
  -- Extract a positive real root `t₀ ∈ (cR - ε, cR + ε)` of `Delta r`
  have hex_root : ∃ t₀ : ℝ, 0 < t₀ ∧ cR - ε < t₀ ∧ t₀ < cR + ε ∧
      1 ≤ Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (Nmat r (t₀ : ℂ)))) := by
    have hex_u : ∃ u ∈ ball c ε, (analyticOrderAt (Delta r) u).toNat ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : zeroCountBall (Delta r) c ε = 0 := by
        unfold zeroCountBall
        refine finsum_eq_zero_of_forall_eq_zero fun u => ?_
        by_cases hub : u ∈ ball c ε
        · simp [hub, hall u hub]
        · simp [hub]
      omega
    obtain ⟨u, hub, hord_ne⟩ := hex_u
    have hdu : Delta r u = 0 := by
      by_contra hne
      have ho := (analyticOnNhd_Delta r u (Set.mem_univ _)).analyticOrderAt_eq_zero.mpr hne
      rw [ho] at hord_ne; exact hord_ne rfl
    have hcR_gt_ε : ε < cR := by
      have : (10 : ℝ) ≤ R_thresh := le_max_left _ _; linarith
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, mem_ball, dist_zero_left, hc_norm] at hub
      linarith
    obtain ⟨j, hj⟩ := Delta_zero_on_ray hr hu_ne hdu
    -- Show `j.val = 0`, because any other ray `xiRot r ^ j` stays at distance `≥ cR * sin(π / (2r)) > ε` from `c`
    have hj0 : j.val = 0 := by
      by_contra hjne
      by_cases hjr : j.val = r
      · -- `u = -‖u‖`, so `‖u - c‖ = ‖u‖ + cR ≥ cR > ε`
        have hu_neg : u = -((‖u‖ : ℝ) : ℂ) := by
          conv_lhs => rw [hj, hjr, xiRot_pow_r hr, neg_one_mul]
        rw [mem_ball, dist_eq_norm, hu_neg] at hub
        have hsub : -((‖u‖ : ℝ) : ℂ) - c = -(((‖u‖ + cR : ℝ) : ℂ)) := by
          dsimp only [c]; push_cast; ring
        have hpos_sum : 0 < ‖u‖ + cR := add_pos (norm_pos_iff.mpr hu_ne) hcR_pos
        rw [hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos_sum] at hub
        linarith [norm_nonneg u]
      · -- `xiRot r ^ (-j)` rotates `u` to the real axis while rotating `c` off it by `|sin(j * π / r)| ≥ sin(π / (2r))`
        have hxi_n : ‖xiRot r ^ j.val‖ = 1 := by
          rw [norm_pow]; unfold xiRot
          rw [show I * (Real.pi : ℂ) / (r : ℂ) = (((Real.pi / (r : ℝ) : ℝ) : ℂ)) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_pow]
        have hdist_eq : ‖u - c‖ = ‖(u - c) / xiRot r ^ j.val‖ := by
          rw [norm_div, hxi_n, div_one]
        have him_u : (u / xiRot r ^ j.val).im = 0 := by
          have hxi_ne : xiRot r ^ j.val ≠ 0 := pow_ne_zero j.val (Complex.exp_ne_zero _)
          rw [hj, mul_div_cancel_left₀ (‖u‖ : ℂ) hxi_ne, Complex.ofReal_im]
        have hinv_xi : (xiRot r ^ j.val)⁻¹ =
            Complex.exp (((-((j.val : ℝ) * Real.pi / (r : ℝ)) : ℝ) : ℂ) * I) := by
          unfold xiRot
          rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
          congr 1; push_cast; ring
        have him_c : (c / xiRot r ^ j.val).im = -cR * Real.sin ((j.val : ℝ) * Real.pi / (r : ℝ)) := by
          rw [div_eq_mul_inv, hinv_xi]
          simp only [c, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, Real.sin_neg]
          ring
        have hsin_abs : s_sin ≤ |Real.sin ((j.val : ℝ) * Real.pi / (r : ℝ))| := by
          by_cases hlt : j.val < r
          · rw [abs_of_nonneg (le_trans hs_pos.le (sin_mul_pi_div_ge hr (by omega) hlt))]
            exact sin_mul_pi_div_ge hr (by omega) hlt
          · have hk1 : 1 ≤ j.val - r := by omega
            have hkr : j.val - r < r := by omega
            have hshift : (j.val : ℝ) * Real.pi / (r : ℝ) =
                ((j.val - r : ℕ) : ℝ) * Real.pi / (r : ℝ) + Real.pi := by
              have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              rw [Nat.cast_sub (by omega : r ≤ j.val)]
              field_simp [hr0]; ring
            rw [hshift, Real.sin_add_pi, abs_neg,
              abs_of_nonneg (le_trans hs_pos.le (sin_mul_pi_div_ge hr hk1 hkr))]
            exact sin_mul_pi_div_ge hr hk1 hkr
        have hge : cR * s_sin ≤ ‖u - c‖ := by
          rw [hdist_eq, sub_div]
          have hle := Complex.abs_im_le_norm (u / xiRot r ^ j.val - c / xiRot r ^ j.val)
          rw [Complex.sub_im, him_u, him_c, zero_sub, neg_mul, neg_neg, abs_mul,
            abs_of_pos hcR_pos] at hle
          exact le_trans (mul_le_mul_of_nonneg_left hsin_abs hcR_pos.le) hle
        rw [mem_ball, dist_eq_norm] at hub
        linarith
    have hu_real : u = (‖u‖ : ℂ) := by
      conv_lhs => rw [hj, hj0, pow_zero, one_mul]
    have ht₀_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hdist_real : |‖u‖ - cR| < ε := by
      rw [mem_ball, dist_eq_norm, hu_real] at hub
      have hsub : (‖u‖ : ℂ) - c = (((‖u‖ - cR : ℝ) : ℂ)) := by dsimp [c]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs] at hub
      exact hub
    have hnull : 1 ≤ Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (Nmat r (‖u‖ : ℂ)))) := by
      rw [hu_real, analyticOrderAt_Delta_eq_nullity hr ht₀_pos, ENat.toNat_natCast] at hord_ne
      omega
    exact ⟨‖u‖, ht₀_pos, by linarith [(abs_lt.mp hdist_real).1],
      by linarith [(abs_lt.mp hdist_real).2], hnull⟩
  -- Step 3: Sandwich `posZeroCount r (cR - ε)` and `posZeroCount r (cR + ε)` between `M - 1` and `M`!
  obtain ⟨t₀, ht₀_pos, ht₀_lo, ht₀_hi, hnull⟩ := hex_root
  have hlo_cnt : posZeroCount r ((((M - 1 : ℕ) : ℝ) + (r : ℝ) / 2) * Real.pi) = M - 1 :=
    hcount_origin (M - 1) (le_refl _)
  have hhi_cnt : posZeroCount r (((M : ℝ) + (r : ℝ) / 2) * Real.pi) = M :=
    hcount_origin M (by omega)
  have hR_lo_le : (((M - 1 : ℕ) : ℝ) + (r : ℝ) / 2) * Real.pi ≤ cR - ε := by
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    dsimp only [cR]; linarith
  have hR_hi_le : cR + ε ≤ ((M : ℝ) + (r : ℝ) / 2) * Real.pi := by
    dsimp only [cR]; linarith
  have h1 : M - 1 ≤ posZeroCount r (cR - ε) := by
    rw [← hlo_cnt]; exact posZeroCount_mono hr hR_lo_le
  have h2 : posZeroCount r (cR - ε) + 1 ≤ posZeroCount r (cR + ε) :=
    posZeroCount_add_one_le hr (by linarith) ht₀_pos ht₀_lo.le ht₀_hi hnull
  have h3 : posZeroCount r (cR + ε) ≤ M := by
    rw [← hhi_cnt]; exact posZeroCount_mono hr hR_hi_le
  change posZeroCount r (cR - ε) = M - 1 ∧ posZeroCount r (cR + ε) = M
  exact ⟨by omega, by omega⟩

/-! ## Section 3: Affine Rescaling of `width` and Infinite-Dimensionality of `IntervalL2 0 1` -/

open OMA.S_arxiv_1909_13736

private lemma map_affine_intervalMeasure {a b : ℝ} (hab : a < b) :
    Measure.map (fun t : ℝ => a + (b - a) * t) ((ENNReal.ofReal (b - a)) • intervalMeasure 0 1) =
      intervalMeasure a b := by
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  let σ : ℝ → ℝ := fun t => a + L * t
  have hσ_meas : Measurable σ := measurable_const.add (measurable_const.mul measurable_id)
  have hpre : σ ⁻¹' Set.Ioo a b = Set.Ioo 0 1 := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ioo, σ]
    constructor
    · intro ⟨h1, h2⟩
      constructor <;> nlinarith
    · intro ⟨h1, h2⟩
      constructor <;> nlinarith
  have hmap_vol : Measure.map σ (volume : Measure ℝ) = (ENNReal.ofReal L⁻¹) • volume := by
    have h1 : σ = (fun x => a + x) ∘ (fun t => L * t) := rfl
    rw [h1, ← Measure.map_map (measurable_const_add a) (measurable_const_mul L)]
    rw [Real.map_volume_mul_left hL.ne', Measure.map_smul, map_add_left_eq_self]
    simp [abs_of_pos hL]
  ext s hs
  rw [Measure.map_apply hσ_meas hs, Measure.smul_apply, intervalMeasure, intervalMeasure,
    Measure.restrict_apply (hσ_meas hs), Measure.restrict_apply hs]
  have hset : σ ⁻¹' s ∩ Set.Ioo 0 1 = σ ⁻¹' (s ∩ Set.Ioo a b) := by
    rw [Set.preimage_inter, hpre]
  rw [hset]
  have hvol := Measure.map_apply (μ := (volume : Measure ℝ)) hσ_meas
    (hs.inter (measurableSet_Ioo (a := a) (b := b)))
  rw [hmap_vol, Measure.smul_apply, smul_eq_mul] at hvol
  rw [smul_eq_mul, ← hvol, ← mul_assoc, ← ENNReal.ofReal_mul hL.le,
    mul_inv_cancel₀ hL.ne', ENNReal.ofReal_one, one_mul]

private lemma map_inv_affine_intervalMeasure {a b : ℝ} (hab : a < b) :
    Measure.map (fun x : ℝ => (x - a) / (b - a)) ((ENNReal.ofReal (b - a)⁻¹) • intervalMeasure a b) =
      intervalMeasure 0 1 := by
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  let σ : ℝ → ℝ := fun t => a + L * t
  let τ : ℝ → ℝ := fun x => (x - a) / L
  have hσ_meas : Measurable σ := measurable_const.add (measurable_const.mul measurable_id)
  have hτ_meas : Measurable τ := (measurable_id.sub measurable_const).div_const L
  have hcomp : τ ∘ σ = id := by
    ext t; simp only [Function.comp_apply, id_eq, τ, σ]
    field_simp [hL.ne']; ring
  have h1 := congrArg (Measure.map τ) (map_affine_intervalMeasure hab)
  rw [Measure.map_map hτ_meas hσ_meas, hcomp, Measure.map_id] at h1
  change Measure.map τ ((ENNReal.ofReal L⁻¹) • intervalMeasure a b) = intervalMeasure 0 1
  rw [Measure.map_smul, ← h1, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hL.le),
    inv_mul_cancel₀ hL.ne', ENNReal.ofReal_one, one_smul]

private noncomputable def affineMeasurableEquiv {a b : ℝ} (hab : a < b) : ℝ ≃ᵐ ℝ where
  toFun t := a + (b - a) * t
  invFun x := (x - a) / (b - a)
  left_inv t := by
    have hL : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp [hL]; ring
  right_inv x := by
    have hL : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp [hL]; ring
  measurable_toFun := measurable_const.add (measurable_const.mul measurable_id)
  measurable_invFun := (measurable_id.sub measurable_const).div_const (b - a)

private lemma integral_intervalMeasure_affine {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    ∫ x, f x ∂(intervalMeasure a b) =
      (b - a) * ∫ t, f (a + (b - a) * t) ∂(intervalMeasure 0 1) := by
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  let e := affineMeasurableEquiv hab
  have hmp : MeasurePreserving e ((ENNReal.ofReal L) • intervalMeasure 0 1) (intervalMeasure a b) :=
    ⟨e.measurable, map_affine_intervalMeasure hab⟩
  rw [← hmp.integral_comp' f, integral_smul_measure, ENNReal.toReal_ofReal hL.le, smul_eq_mul]
  rfl

private lemma enorm_rpow_two_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := by
  rw [Real.enorm_eq_ofReal hx, ENNReal.rpow_two, ← ENNReal.ofReal_pow hx]

private lemma memLp_rescale_fwd {a b : ℝ} (hab : a < b) (u : IntervalL2 a b) :
    MemLp (fun t => Real.sqrt (b - a) * u (a + (b - a) * t)) 2 (intervalMeasure 0 1) := by
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  let e := affineMeasurableEquiv hab
  have hmp1 : MeasurePreserving e ((ENNReal.ofReal L) • intervalMeasure 0 1) (intervalMeasure a b) :=
    ⟨e.measurable, map_affine_intervalMeasure hab⟩
  have hσ_qmp : Measure.QuasiMeasurePreserving e (intervalMeasure 0 1) (intervalMeasure a b) := by
    refine ⟨e.measurable, ?_⟩
    rw [← map_affine_intervalMeasure hab, Measure.map_smul]
    exact Measure.AbsolutelyContinuous.smul_right (Measure.AbsolutelyContinuous.rfl)
      (ENNReal.ofReal_pos.mpr hL).ne'
  have hu := Lp.memLp u
  refine ⟨aestronglyMeasurable_const.mul (hu.1.comp_quasiMeasurePreserving hσ_qmp), ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  have hpt : ∀ t : ℝ, ‖Real.sqrt L * u (e t)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal L * ‖u (e t)‖ₑ ^ (2 : ℝ) := by
    intro t
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      enorm_rpow_two_of_nonneg (Real.sqrt_nonneg L), Real.sq_sqrt hL.le]
  simp_rw [show (fun t => ‖Real.sqrt (b - a) * u (a + (b - a) * t)‖ₑ ^ (2 : ℝ)) =
      fun t => ENNReal.ofReal L * ‖u (e t)‖ₑ ^ (2 : ℝ) from funext hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← smul_eq_mul, ← lintegral_smul_measure,
    hmp1.lintegral_comp_emb e.measurableEmbedding (fun x => ‖u x‖ₑ ^ (2 : ℝ))]
  have hlt := hu.2
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hlt
  simpa only [ENNReal.toReal_ofNat] using hlt

/-- Linear isometry equivalence between `IntervalL2 a b` and `IntervalL2 0 1`. -/
private noncomputable def rescaleEquiv {a b : ℝ} (hab : a < b) :
    IntervalL2 a b ≃ₗᵢ[ℝ] IntervalL2 0 1 := by
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  let e := affineMeasurableEquiv hab
  let σ : ℝ → ℝ := e
  let τ : ℝ → ℝ := e.symm
  have hmp1 : MeasurePreserving e ((ENNReal.ofReal L) • intervalMeasure 0 1) (intervalMeasure a b) :=
    ⟨e.measurable, map_affine_intervalMeasure hab⟩
  have hmp2 : MeasurePreserving e.symm ((ENNReal.ofReal L⁻¹) • intervalMeasure a b) (intervalMeasure 0 1) :=
    ⟨e.symm.measurable, map_inv_affine_intervalMeasure hab⟩
  have hσ_qmp : Measure.QuasiMeasurePreserving σ (intervalMeasure 0 1) (intervalMeasure a b) := by
    refine ⟨e.measurable, ?_⟩
    rw [← map_affine_intervalMeasure hab, Measure.map_smul]
    exact Measure.AbsolutelyContinuous.smul_right (Measure.AbsolutelyContinuous.rfl)
      (ENNReal.ofReal_pos.mpr hL).ne'
  have hτ_qmp : Measure.QuasiMeasurePreserving τ (intervalMeasure a b) (intervalMeasure 0 1) := by
    refine ⟨e.symm.measurable, ?_⟩
    rw [← map_inv_affine_intervalMeasure hab, Measure.map_smul]
    exact Measure.AbsolutelyContinuous.smul_right (Measure.AbsolutelyContinuous.rfl)
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr hL)).ne'
  have hmem_bwd : ∀ v : IntervalL2 0 1,
      MemLp (fun x => (Real.sqrt L)⁻¹ * v (τ x)) 2 (intervalMeasure a b) := by
    intro v
    have hv := Lp.memLp v
    refine ⟨aestronglyMeasurable_const.mul (hv.1.comp_quasiMeasurePreserving hτ_qmp), ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    have hpt : ∀ x : ℝ, ‖(Real.sqrt L)⁻¹ * v (τ x)‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal L⁻¹ * ‖v (τ x)‖ₑ ^ (2 : ℝ) := by
      intro x
      rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        enorm_rpow_two_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg L)), inv_pow, Real.sq_sqrt hL.le]
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← smul_eq_mul, ← lintegral_smul_measure,
      hmp2.lintegral_comp_emb e.symm.measurableEmbedding (fun t => ‖v t‖ₑ ^ (2 : ℝ))]
    have hlt := hv.2
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hlt
    simpa only [ENNReal.toReal_ofNat] using hlt
  let fwd : IntervalL2 a b → IntervalL2 0 1 := fun u => (memLp_rescale_fwd hab u).toLp _
  let bwd : IntervalL2 0 1 → IntervalL2 a b := fun v => (hmem_bwd v).toLp _
  refine
    { toFun := fwd
      invFun := bwd
      map_add' := fun u₁ u₂ => by
        apply Lp.ext
        filter_upwards [(memLp_rescale_fwd hab (u₁ + u₂)).coeFn_toLp, Lp.coeFn_add (fwd u₁) (fwd u₂),
          (memLp_rescale_fwd hab u₁).coeFn_toLp, (memLp_rescale_fwd hab u₂).coeFn_toLp,
          hσ_qmp.ae_eq_comp (Lp.coeFn_add u₁ u₂)] with t h1 h2 h3 h4 h5
        have hσt : σ t = a + (b - a) * t := rfl
        simp only [Function.comp_apply, Pi.add_apply, fwd, hσt] at h1 h2 h3 h4 h5 ⊢
        rw [h1, h2, h3, h4, h5, mul_add]
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [(memLp_rescale_fwd hab (c • u)).coeFn_toLp, Lp.coeFn_smul c (fwd u),
          (memLp_rescale_fwd hab u).coeFn_toLp, hσ_qmp.ae_eq_comp (Lp.coeFn_smul c u)] with t h1 h2 h3 h4
        have hσt : σ t = a + (b - a) * t := rfl
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, fwd, hσt] at h1 h2 h3 h4 ⊢
        rw [h1, h2, h3, h4]; ring
      left_inv := fun u => by
        apply Lp.ext
        filter_upwards [(hmem_bwd (fwd u)).coeFn_toLp,
          hτ_qmp.ae_eq_comp (memLp_rescale_fwd hab u).coeFn_toLp] with x h1 h2
        simp only [Function.comp_apply, bwd, fwd] at h1 h2 ⊢
        rw [h1, h2, show a + (b - a) * τ x = x from e.apply_symm_apply x, ← mul_assoc,
          inv_mul_cancel₀ (Real.sqrt_pos.mpr hL).ne', one_mul]
      right_inv := fun v => by
        apply Lp.ext
        filter_upwards [(memLp_rescale_fwd hab (bwd v)).coeFn_toLp,
          hσ_qmp.ae_eq_comp (hmem_bwd v).coeFn_toLp] with t h1 h2
        have hσt : σ t = a + (b - a) * t := rfl
        simp only [Function.comp_apply, bwd, fwd, hσt] at h1 h2 ⊢
        rw [h1, h2, show τ (a + (b - a) * t) = t from e.symm_apply_apply t, ← mul_assoc,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr hL).ne', one_mul]
      norm_map' := fun u => by
        rw [Lp.norm_def, Lp.norm_def]
        congr 1
        change eLpNorm (fwd u) 2 (intervalMeasure 0 1) = eLpNorm u 2 (intervalMeasure a b)
        rw [eLpNorm_congr_ae (memLp_rescale_fwd hab u).coeFn_toLp,
          eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
          eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat]
        congr 1
        have hpt : ∀ t : ℝ, ‖Real.sqrt L * u (e t)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal L * ‖u (e t)‖ₑ ^ (2 : ℝ) := by
          intro t
          rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            enorm_rpow_two_of_nonneg (Real.sqrt_nonneg L), Real.sq_sqrt hL.le]
        simp_rw [show (fun t => ‖Real.sqrt (b - a) * u (a + (b - a) * t)‖ₑ ^ (2 : ℝ)) =
            fun t => ENNReal.ofReal L * ‖u (e t)‖ₑ ^ (2 : ℝ) from funext hpt]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← smul_eq_mul, ← lintegral_smul_measure,
          hmp1.lintegral_comp_emb e.measurableEmbedding (fun x => ‖u x‖ₑ ^ (2 : ℝ))] }

private lemma rescaleEquiv_coeFn {a b : ℝ} (hab : a < b) (u : IntervalL2 a b) :
    ∀ᵐ t ∂(intervalMeasure 0 1), rescaleEquiv hab u t = Real.sqrt (b - a) * u (a + (b - a) * t) :=
  (memLp_rescale_fwd hab u).coeFn_toLp

private lemma iteratedDeriv_comp_affine {c d : ℝ} :
    ∀ (r : ℕ) (ψ : ℝ → ℝ) (x : ℝ), ContDiff ℝ ∞ ψ →
      iteratedDeriv r (fun y => ψ (c * y + d)) x = c ^ r * iteratedDeriv r ψ (c * x + d) := by
  intro r
  induction r with
  | zero => intro ψ x _; simp
  | succ r ih =>
    intro ψ x hψ
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv r (fun y => ψ (c * y + d)) =
        fun y => c ^ r * iteratedDeriv r ψ (c * y + d) := by
      ext y; exact ih ψ y hψ
    rw [hfun]
    have hdiff_inner : HasDerivAt (fun y => c * y + d) c x := by
      simpa using ((hasDerivAt_id x).const_mul c).add_const d
    have hdiff_outer : HasDerivAt (iteratedDeriv r ψ) (deriv (iteratedDeriv r ψ) (c * x + d)) (c * x + d) :=
      (hψ.differentiable_iteratedDeriv r (by exact_mod_cast WithTop.coe_lt_top r) (c * x + d)).hasDerivAt
    have hcomp := (hdiff_outer.comp x hdiff_inner).const_mul (c ^ r)
    rw [show deriv (fun y => c ^ r * iteratedDeriv r ψ (c * y + d)) x =
        c ^ r * (deriv (iteratedDeriv r ψ) (c * x + d) * c) from hcomp.deriv, pow_succ]
    ring

private lemma isWeakDerivative_rescaleEquiv_iff {a b : ℝ} (hab : a < b) (r : ℕ)
    (f g : IntervalL2 a b) :
    IsWeakDerivative r f g ↔
      IsWeakDerivative r (rescaleEquiv hab f) (((b - a) ^ r) • rescaleEquiv hab g) := by
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  let σ : ℝ → ℝ := fun t => a + L * t
  let τ : ℝ → ℝ := fun x => (x - a) / L
  let hσ_homeo : Homeomorph ℝ ℝ :=
    { toFun := σ
      invFun := τ
      left_inv := fun t => by dsimp [σ, τ]; field_simp [hL.ne']; ring
      right_inv := fun x => by dsimp [σ, τ]; field_simp [hL.ne']; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hiff_int : ∀ (φ ψ : ℝ → ℝ), (∀ x, φ x = ψ (τ x)) → ContDiff ℝ ∞ ψ →
      (((∫ x, f x * iteratedDeriv r φ x ∂(intervalMeasure a b)) =
        (-1 : ℝ) ^ r * (∫ x, g x * φ x ∂(intervalMeasure a b))) ↔
      ((∫ t, rescaleEquiv hab f t * iteratedDeriv r ψ t ∂(intervalMeasure 0 1)) =
        (-1 : ℝ) ^ r * (∫ t, ((L ^ r) • rescaleEquiv hab g) t * ψ t ∂(intervalMeasure 0 1)))) := by
    intro φ ψ hφψ hψ
    have hφ_eq : φ = fun x => ψ (L⁻¹ * x + (-a / L)) := by
      ext x; rw [hφψ x]; dsimp [τ]; congr 1; ring
    have hderiv_φ : ∀ x, iteratedDeriv r φ x = (L⁻¹) ^ r * iteratedDeriv r ψ (τ x) := by
      intro x
      rw [hφ_eq, iteratedDeriv_comp_affine r ψ x hψ]
      congr 2; dsimp [τ]; ring
    have hlhs : ∫ x, f x * iteratedDeriv r φ x ∂(intervalMeasure a b) =
        L / (Real.sqrt L * L ^ r) *
          ∫ t, rescaleEquiv hab f t * iteratedDeriv r ψ t ∂(intervalMeasure 0 1) := by
      rw [integral_intervalMeasure_affine hab, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [rescaleEquiv_coeFn hab f] with t ht
      rw [ht, hderiv_φ (a + L * t)]
      have hτσ : τ (a + L * t) = t := by dsimp [τ]; field_simp [hL.ne']; ring
      rw [hτσ, inv_pow]
      have hsq_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
      have hLr_ne : L ^ r ≠ 0 := pow_ne_zero r hL.ne'
      field_simp [hsq_ne, hLr_ne]
      dsimp only [L]; ring
    have hrhs : ∫ x, g x * φ x ∂(intervalMeasure a b) =
        L / (Real.sqrt L * L ^ r) *
          ∫ t, ((L ^ r) • rescaleEquiv hab g) t * ψ t ∂(intervalMeasure 0 1) := by
      rw [integral_intervalMeasure_affine hab, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (L ^ r) (rescaleEquiv hab g), rescaleEquiv_coeFn hab g] with t hsm ht
      simp only [Pi.smul_apply, smul_eq_mul] at hsm
      rw [hsm, ht, hφψ (a + L * t)]
      have hτσ : τ (a + L * t) = t := by dsimp [τ]; field_simp [hL.ne']; ring
      rw [hτσ]
      have hsq_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
      have hLr_ne : L ^ r ≠ 0 := pow_ne_zero r hL.ne'
      field_simp [hsq_ne, hLr_ne]
      dsimp only [L]; ring
    have hfac_ne : L / (Real.sqrt L * L ^ r) ≠ 0 := by positivity
    rw [hlhs, hrhs, mul_left_comm ((-1 : ℝ) ^ r)]
    exact mul_right_inj' hfac_ne
  constructor
  · intro hfg ψ hψ_cd hψ_supp hψ_tsupp
    let φ : ℝ → ℝ := fun x => ψ (τ x)
    have hφ_cd : ContDiff ℝ ∞ φ := hψ_cd.comp (by
      have : τ = fun x => L⁻¹ * x + (-a / L) := by ext x; dsimp [τ]; ring
      rw [this]; fun_prop)
    have hφ_tsupp : tsupport φ = σ '' tsupport ψ := by
      have h1 : tsupport (ψ ∘ hσ_homeo.symm) = hσ_homeo.symm ⁻¹' tsupport ψ :=
        tsupport_comp_eq_preimage ψ hσ_homeo.symm
      rw [show φ = ψ ∘ hσ_homeo.symm from rfl, h1]
      exact (Homeomorph.image_eq_preimage_symm hσ_homeo _).symm
    have hφ_supp : HasCompactSupport φ := by
      rw [HasCompactSupport, hφ_tsupp]
      exact hψ_supp.image hσ_homeo.continuous
    have hφ_sub : tsupport φ ⊆ Set.Ioo a b := by
      rw [hφ_tsupp]
      rintro x ⟨t, ht, rfl⟩
      have h01 := hψ_tsupp ht
      simp only [Set.mem_Ioo, σ] at h01 ⊢
      constructor <;> nlinarith
    exact (hiff_int φ ψ (fun _ => rfl) hψ_cd).mp (hfg φ hφ_cd hφ_supp hφ_sub)
  · intro hfg φ hφ_cd hφ_supp hφ_tsupp
    let ψ : ℝ → ℝ := fun t => φ (σ t)
    have hψ_cd : ContDiff ℝ ∞ ψ := hφ_cd.comp (by dsimp [σ]; fun_prop)
    have hψ_tsupp : tsupport ψ = τ '' tsupport φ := by
      have h1 : tsupport (φ ∘ hσ_homeo) = hσ_homeo ⁻¹' tsupport φ :=
        tsupport_comp_eq_preimage φ hσ_homeo
      rw [show ψ = φ ∘ hσ_homeo from rfl, h1]
      exact (Homeomorph.image_eq_preimage_symm hσ_homeo.symm _).symm
    have hψ_supp : HasCompactSupport ψ := by
      rw [HasCompactSupport, hψ_tsupp]
      exact hφ_supp.image hσ_homeo.symm.continuous
    have hψ_sub : tsupport ψ ⊆ Set.Ioo 0 1 := by
      rw [hψ_tsupp]
      rintro t ⟨x, hx, rfl⟩
      have hab' := hφ_tsupp hx
      simp only [Set.mem_Ioo, τ] at hab' ⊢
      constructor
      · exact div_pos (by linarith) hL
      · rw [div_lt_one hL]; linarith
    have hφψ : ∀ x, φ x = ψ (τ x) := fun x => by
      dsimp [ψ, σ, τ]; congr 1; field_simp [hL.ne']; ring
    exact (hiff_int φ ψ hφψ hψ_cd).mpr (hfg ψ hψ_cd hψ_supp hψ_sub)

/-- Exact rescaling identity: `width a b r n = (b - a)^r * width 0 1 r n`. -/
lemma width_eq_pow_mul_width_zero_one {a b : ℝ} (hab : a < b) (r n : ℕ) :
    width a b r n = (b - a) ^ r * width 0 1 r n := by
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  have hLr : 0 < L ^ r := pow_pos hL r
  let e := rescaleEquiv hab
  let Sab : Set ℝ := {C : ℝ | 0 ≤ C ∧ ∃ V : Submodule ℝ (IntervalL2 a b),
    FiniteDimensional ℝ V ∧ Module.finrank ℝ V = n ∧
    ∀ f g : IntervalL2 a b, IsWeakDerivative r f g →
      Metric.infDist f (V : Set (IntervalL2 a b)) ≤ C * ‖g‖}
  let S01 : Set ℝ := {C : ℝ | 0 ≤ C ∧ ∃ V : Submodule ℝ (IntervalL2 0 1),
    FiniteDimensional ℝ V ∧ Module.finrank ℝ V = n ∧
    ∀ f g : IntervalL2 0 1, IsWeakDerivative r f g →
      Metric.infDist f (V : Set (IntervalL2 0 1)) ≤ C * ‖g‖}
  have hset : Sab = (fun C => L ^ r * C) '' S01 := by
    ext C
    constructor
    · rintro ⟨hC0, V, hVfd, hVdim, hVbd⟩
      refine ⟨C / L ^ r, ⟨div_nonneg hC0 hLr.le, V.map e.toLinearEquiv.toLinearMap,
        ?_, ?_, ?_⟩, mul_div_cancel₀ C hLr.ne'⟩
      · exact FiniteDimensional.of_surjective (e.toLinearEquiv.toLinearMap.submoduleMap V)
          (LinearMap.submoduleMap_surjective _ _)
      · rw [LinearEquiv.finrank_map_eq, hVdim]
      · intro f' g' hfg'
        let f := e.symm f'
        let g := (L ^ r)⁻¹ • e.symm g'
        have hfg : IsWeakDerivative r f g := by
          rw [isWeakDerivative_rescaleEquiv_iff hab]
          have hf' : e f = f' := e.apply_symm_apply f'
          have hg' : (L ^ r) • e g = g' := by
            dsimp only [g]
            rw [map_smul, e.apply_symm_apply, smul_smul, mul_inv_cancel₀ hLr.ne', one_smul]
          rwa [hf', hg']
        have hdist : Metric.infDist f' ((V.map e.toLinearEquiv.toLinearMap : Submodule ℝ _) : Set (IntervalL2 0 1)) =
            Metric.infDist f (V : Set (IntervalL2 a b)) := by
          have himg : ((V.map e.toLinearEquiv.toLinearMap : Submodule ℝ _) : Set (IntervalL2 0 1)) =
              e '' (V : Set (IntervalL2 a b)) := rfl
          rw [himg, show f' = e f from (e.apply_symm_apply f').symm,
            Metric.infDist_image e.isometry]
        rw [hdist]
        have hnorm : ‖g‖ = (L ^ r)⁻¹ * ‖g'‖ := by
          dsimp only [g]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hLr), e.symm.norm_map]
        calc Metric.infDist f (V : Set (IntervalL2 a b)) ≤ C * ‖g‖ := hVbd f g hfg
          _ = (C / L ^ r) * ‖g'‖ := by rw [hnorm]; ring
    · rintro ⟨C', ⟨hC'0, V', hV'fd, hV'dim, hV'bd⟩, rfl⟩
      refine ⟨mul_nonneg hLr.le hC'0, V'.map e.symm.toLinearEquiv.toLinearMap, ?_, ?_, ?_⟩
      · exact FiniteDimensional.of_surjective (e.symm.toLinearEquiv.toLinearMap.submoduleMap V')
          (LinearMap.submoduleMap_surjective _ _)
      · rw [LinearEquiv.finrank_map_eq, hV'dim]
      · intro f g hfg
        have hfg' : IsWeakDerivative r (e f) ((L ^ r) • e g) :=
          (isWeakDerivative_rescaleEquiv_iff hab r f g).mp hfg
        have hdist : Metric.infDist f ((V'.map e.symm.toLinearEquiv.toLinearMap : Submodule ℝ _) : Set (IntervalL2 a b)) =
            Metric.infDist (e f) (V' : Set (IntervalL2 0 1)) := by
          have himg : ((V'.map e.symm.toLinearEquiv.toLinearMap : Submodule ℝ _) : Set (IntervalL2 a b)) =
              e.symm '' (V' : Set (IntervalL2 0 1)) := rfl
          rw [himg]
          conv_lhs => rw [← e.symm_apply_apply f]
          exact Metric.infDist_image e.symm.isometry
        rw [hdist]
        have hnorm : ‖(L ^ r) • e g‖ = L ^ r * ‖g‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hLr, e.norm_map]
        calc Metric.infDist (e f) (V' : Set (IntervalL2 0 1)) ≤ C' * ‖(L ^ r) • e g‖ := hV'bd _ _ hfg'
          _ = (L ^ r * C') * ‖g‖ := by rw [hnorm]; ring
  change sInf Sab = L ^ r * sInf S01
  open scoped Pointwise in
  have hsmul : Sab = (L ^ r) • S01 := by
    rw [hset]; ext x; simp [Set.mem_smul_set, smul_eq_mul]
  open scoped Pointwise in
  rw [hsmul, Real.sInf_smul_of_nonneg hLr.le, smul_eq_mul]

private instance instIsFiniteMeasureIntervalMeasure01 : IsFiniteMeasure (intervalMeasure 0 1) := by
  unfold intervalMeasure
  exact ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩

/-- Embed a continuous function on `ℝ` into `IntervalL2 0 1`. -/
noncomputable def toL2 (f : ℝ → ℝ) (hf : Continuous f) : IntervalL2 0 1 := by
  have hbdd : ∃ M : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f x‖ ≤ M :=
    isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine (MemLp.of_bound hf.aestronglyMeasurable hbdd.choose ?_).toLp f
  rw [ae_restrict_iff' measurableSet_Ioo]
  exact Filter.Eventually.of_forall fun x hx => hbdd.choose_spec x (Set.Ioo_subset_Icc_self hx)

/-- Monomial `x ↦ x ^ k` in `IntervalL2 0 1`. -/
noncomputable def polyOf (k : ℕ) : IntervalL2 0 1 :=
  toL2 (fun x : ℝ => x ^ k) (continuous_pow k)

/-- Space of polynomials of degree `< r` in `IntervalL2 0 1`. -/
noncomputable def polySubmodule (r : ℕ) : Submodule ℝ (IntervalL2 0 1) :=
  Submodule.span ℝ (Set.range fun k : Fin r => polyOf k.val)

lemma toL2_coeFn {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ᵐ x ∂(intervalMeasure 0 1), toL2 f hf x = f x := by
  unfold toL2
  exact MemLp.coeFn_toLp _

/-- Continuous functions that agree a.e. on `(0, 1)` agree everywhere on `[0, 1]`. -/
lemma eqOn_Icc_of_ae_eq_intervalMeasure {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hae : f =ᵐ[intervalMeasure 0 1] g) : Set.EqOn f g (Set.Icc 0 1) := by
  have hIoo : Set.EqOn f g (Set.Ioo 0 1) := by
    intro x hx
    by_contra hne
    have hopen : IsOpen {y : ℝ | f y ≠ g y} := isOpen_ne_fun hf hg
    have hmem : x ∈ {y : ℝ | f y ≠ g y} ∩ Set.Ioo 0 1 := ⟨hne, hx⟩
    have hopen2 : IsOpen ({y : ℝ | f y ≠ g y} ∩ Set.Ioo 0 1) := hopen.inter isOpen_Ioo
    have hpos : 0 < volume ({y : ℝ | f y ≠ g y} ∩ Set.Ioo 0 1) :=
      hopen2.measure_pos volume ⟨x, hmem⟩
    have hzero : volume ({y : ℝ | f y ≠ g y} ∩ Set.Ioo 0 1) = 0 := by
      have hae' : ∀ᵐ y ∂(intervalMeasure 0 1), f y = g y := hae
      rw [ae_iff, intervalMeasure, Measure.restrict_apply' measurableSet_Ioo] at hae'
      exact hae'
    exact hpos.ne' hzero
  have hcl : Set.Icc (0 : ℝ) 1 ⊆ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  exact fun x hx => (isClosed_eq hf hg).closure_subset_iff.mpr hIoo (hcl hx)

private lemma polySum_coeFn (s : Finset ℕ) (c : ℕ → ℝ) :
    (fun x => (∑ k ∈ s, c k • polyOf k) x) =ᵐ[intervalMeasure 0 1] (fun x => ∑ k ∈ s, c k * x ^ k) := by
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (intervalMeasure 0 1)] with x hx
    simpa using hx
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • polyOf a) (∑ k ∈ t, c k • polyOf k),
      Lp.coeFn_smul (c a) (polyOf a), toL2_coeFn (continuous_pow a), ih] with x h1 h2 h3 h4
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [h1, h2, show polyOf a x = x ^ a from h3, h4, Finset.sum_insert ha]

/-- The monomials `polyOf k` (`k : ℕ`) are linearly independent in `IntervalL2 0 1`. -/
lemma linearIndependent_polyOf : LinearIndependent ℝ polyOf := by
  rw [linearIndependent_iff']
  intro s c hsum
  let P : Polynomial ℝ := ∑ k ∈ s, Polynomial.C (c k) * Polynomial.X ^ k
  have hcont : Continuous (fun x : ℝ => P.eval x) := P.continuous
  have hae : (fun x : ℝ => P.eval x) =ᵐ[intervalMeasure 0 1] (0 : ℝ → ℝ) := by
    have h0 : ∀ᵐ x ∂(intervalMeasure 0 1), (∑ k ∈ s, c k • polyOf k) x = 0 := by
      rw [hsum]; exact Lp.coeFn_zero ℝ 2 (intervalMeasure 0 1)
    filter_upwards [h0, polySum_coeFn s c] with x hx0 hxsum
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Pi.zero_apply]
    rw [← hxsum, hx0]
  have hzero_Icc : ∀ x ∈ Set.Icc (0 : ℝ) 1, P.eval x = 0 :=
    eqOn_Icc_of_ae_eq_intervalMeasure hcont continuous_const hae
  have hP0 : P = 0 := by
    by_contra hPne
    have hinf : (Set.Icc (0 : ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ (P.roots.toFinset : Set ℝ) := by
      intro x hx
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne]
      exact hzero_Icc x hx
    exact hinf (Finset.finite_toSet _ |>.subset hsub)
  intro k hk
  have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff k) hP0
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single k] at hcoeff
  · simpa using hcoeff
  · intro m _ hm; exact if_neg (Ne.symm hm)
  · intro h; exact absurd hk h

lemma finrank_polySubmodule (r : ℕ) :
    FiniteDimensional ℝ (polySubmodule r) ∧ Module.finrank ℝ (polySubmodule r) = r := by
  have hli : LinearIndependent ℝ (fun k : Fin r => polyOf k.val) :=
    linearIndependent_polyOf.comp (fun k : Fin r => k.val) Fin.val_injective
  have hfd : FiniteDimensional ℝ (polySubmodule r) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  refine ⟨hfd, ?_⟩
  rw [polySubmodule, finrank_span_eq_card hli, Fintype.card_fin]

/-- Any finite-dimensional subspace `V₀ ⊆ IntervalL2 0 1` with `finrank V₀ ≤ n` can be enlarged
to a finite-dimensional subspace `V ⊇ V₀` with exact dimension `finrank V = n`. -/
lemma exists_sup_submodule_finrank_eq {V₀ : Submodule ℝ (IntervalL2 0 1)}
    (hV₀ : FiniteDimensional ℝ V₀) {n : ℕ} (hle : Module.finrank ℝ V₀ ≤ n) :
    ∃ V : Submodule ℝ (IntervalL2 0 1), V₀ ≤ V ∧ FiniteDimensional ℝ V ∧ Module.finrank ℝ V = n := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  induction d generalizing V₀ n with
  | zero =>
    exact ⟨V₀, le_refl V₀, hV₀, by omega⟩
  | succ d ih =>
    -- Find `v ∉ V₀` since `polyOf 0, ..., polyOf (finrank V₀)` are linearly independent
    have hex_not_mem : ∃ v : IntervalL2 0 1, v ∉ V₀ := by
      by_contra hall
      push Not at hall
      let m := Module.finrank ℝ V₀ + 1
      let f : Fin m → V₀ := fun k => ⟨polyOf k.val, hall (polyOf k.val)⟩
      have hli : LinearIndependent ℝ f := by
        have h1 : LinearIndependent ℝ (fun k : Fin m => polyOf k.val) :=
          linearIndependent_polyOf.comp (fun k : Fin m => k.val) Fin.val_injective
        exact LinearIndependent.of_comp V₀.subtype h1
      have hcard := hli.fintype_card_le_finrank
      rw [Fintype.card_fin] at hcard
      omega
    obtain ⟨v, hv⟩ := hex_not_mem
    let V₁ : Submodule ℝ (IntervalL2 0 1) := V₀ ⊔ (ℝ ∙ v)
    have hV₁_fd : FiniteDimensional ℝ V₁ := inferInstance
    have hdisj : V₀ ⊓ (ℝ ∙ v) = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hxV, hxspan⟩
      change x ∈ (ℝ ∙ v) at hxspan
      rw [Submodule.mem_span_singleton] at hxspan
      obtain ⟨c, rfl⟩ := hxspan
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        have hv_eq : v = c⁻¹ • (c • v) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        exact hv (hv_eq ▸ V₀.smul_mem c⁻¹ hxV)
    have hdim_V₁ : Module.finrank ℝ V₁ = Module.finrank ℝ V₀ + 1 := by
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq V₀ (ℝ ∙ v)
      rw [hdisj, finrank_bot, add_zero] at hadd
      have hv_ne : v ≠ 0 := fun h0 => hv (h0 ▸ V₀.zero_mem)
      rw [finrank_span_singleton hv_ne] at hadd
      exact hadd
    obtain ⟨V, hV₁V, hVfd, hVdim⟩ := ih hV₁_fd (by omega : Module.finrank ℝ V₁ ≤ n) (by omega)
    exact ⟨V, le_trans le_sup_left hV₁V, hVfd, hVdim⟩

/-! ## Section 4: Volterra Operator `J1`, Compactness, Adjoint, and Weak Derivative Characterization -/

private def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

private lemma clamp01_mem (x : ℝ) : clamp01 x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold clamp01
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clamp01_eq_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : clamp01 x = x := by
  unfold clamp01
  rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma abs_clamp01_sub_le (x y : ℝ) : |clamp01 x - clamp01 y| ≤ |x - y| := by
  unfold clamp01
  have hmax : ∀ a b : ℝ, |max (0 : ℝ) a - max 0 b| ≤ |a - b| := fun a b => by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
      simp only [max_eq_right, max_eq_left, ha, hb] <;>
      rw [abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have hmin : ∀ a b : ℝ, |min (1 : ℝ) a - min 1 b| ≤ |a - b| := fun a b => by
    rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb <;>
      simp only [min_eq_right, min_eq_left, ha, hb] <;>
      rw [abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  exact (hmax _ _).trans (hmin x y)

private lemma norm_toL2_le_of_bound {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ M) : ‖toL2 f hf‖ ≤ M := by
  rw [Lp.norm_def]
  have h1 : eLpNorm (toL2 f hf) 2 (intervalMeasure 0 1) ≤ ENNReal.ofReal M := by
    rw [eLpNorm_congr_ae (toL2_coeFn hf)]
    have hconst : eLpNorm f 2 (intervalMeasure 0 1) ≤
        (intervalMeasure 0 1 Set.univ) ^ (2 : ℝ)⁻¹ * ENNReal.ofReal M := by
      refine eLpNorm_le_of_ae_bound (C := M) ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall fun x hx => by
        simpa [Real.norm_eq_abs] using hbound x (Set.Ioo_subset_Icc_self hx)
    have hvol : intervalMeasure 0 1 Set.univ = 1 := by
      rw [intervalMeasure, Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num
    simpa [hvol] using hconst
  calc (eLpNorm (toL2 f hf) 2 (intervalMeasure 0 1)).toReal
      ≤ (ENNReal.ofReal M).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    _ = M := ENNReal.toReal_ofReal hM

private lemma abs_integral_Ioo_le_sqrt_mul_norm (f : IntervalL2 0 1) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |∫ t in Set.Ioo a b, f t| ≤ Real.sqrt (b - a) * ‖f‖ := by
  let indFun : ℝ → ℝ := Set.indicator (Set.Ioo a b) (fun _ => 1)
  have hind_mem : MemLp indFun 2 (intervalMeasure 0 1) := by
    refine MemLp.of_bound (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun x => by
      dsimp only [indFun]
      rw [Set.indicator_apply]
      split_ifs <;> norm_num
  let indL2 : IntervalL2 0 1 := hind_mem.toLp indFun
  have hsub : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx => ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩
  have hinner : @inner ℝ _ _ indL2 f = ∫ t in Set.Ioo a b, f t := by
    rw [L2.inner_def]
    have h1 : ∀ᵐ x ∂(intervalMeasure 0 1), @inner ℝ _ _ (indL2 x) (f x) = indFun x * f x := by
      filter_upwards [hind_mem.coeFn_toLp] with x hx
      rw [hx, Real.inner_apply]
    rw [integral_congr_ae h1]
    have h2 : (fun x => indFun x * f x) = Set.indicator (Set.Ioo a b) f := by
      ext x; simp [indFun, Set.indicator_apply]
    rw [h2]
    change ∫ x in Set.Ioo (0 : ℝ) 1, (Set.Ioo a b).indicator (f : ℝ → ℝ) x = _
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr hsub]
  have hnorm_sq : ‖indL2‖ ^ 2 = b - a := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have h1 : ∀ᵐ x ∂(intervalMeasure 0 1), @inner ℝ _ _ (indL2 x) (indL2 x) = indFun x := by
      filter_upwards [hind_mem.coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq]
      dsimp only [indFun]
      rw [Set.indicator_apply]
      split_ifs <;> norm_num
    rw [integral_congr_ae h1]
    dsimp only [indFun]
    rw [show intervalMeasure 0 1 = volume.restrict (Set.Ioo (0 : ℝ) 1) from rfl,
      integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr hsub, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le hab]
  have hnorm : ‖indL2‖ = Real.sqrt (b - a) := by
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [← hinner, ← hnorm]
  exact abs_real_inner_le_norm indL2 f

/-- Pointwise Volterra integral `(J1 f)(x) = ∫_0^{clamp01 x} f(t) dt`. -/
noncomputable def J1Fun (f : IntervalL2 0 1) (x : ℝ) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) (clamp01 x), f t

/-- Pointwise adjoint Volterra integral `(J1* f)(x) = ∫_{clamp01 x}^1 f(t) dt`. -/
noncomputable def J1AdjFun (f : IntervalL2 0 1) (x : ℝ) : ℝ :=
  ∫ t in Set.Ioo (clamp01 x) (1 : ℝ), f t

private lemma J1Fun_sub_le (f : IntervalL2 0 1) (x y : ℝ) :
    |J1Fun f x - J1Fun f y| ≤ Real.sqrt |x - y| * ‖f‖ := by
  unfold J1Fun
  let cx := clamp01 x
  let cy := clamp01 y
  have hcx := clamp01_mem x
  have hcy := clamp01_mem y
  have hsplit : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ 1 →
      (∫ t in Set.Ioo (0 : ℝ) v, f t) - (∫ t in Set.Ioo (0 : ℝ) u, f t) = ∫ t in Set.Ioo u v, f t := by
    intro u v hu huv hv
    have hint : IntegrableOn f (Set.Ioo 0 1) volume := (Lp.memLp f).integrable one_le_two
    have h_ioc : ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ 1 →
        ∫ t in Set.Ioo p q, f t = ∫ t in Set.Ioc p q, f t := fun _ _ _ =>
      (integral_Ioc_eq_integral_Ioo).symm
    rw [h_ioc (le_refl 0) (le_trans hu huv) hv, h_ioc (le_refl 0) hu (le_trans huv hv), h_ioc hu huv hv]
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) u) (Set.Ioc u v) :=
      Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h1.2 h2.1
    have hunion : Set.Ioc (0 : ℝ) u ∪ Set.Ioc u v = Set.Ioc (0 : ℝ) v :=
      Set.Ioc_union_Ioc_eq_Ioc hu huv
    have hint1 : IntegrableOn f (Set.Ioc (0 : ℝ) u) volume :=
      (hint.mono_set (fun t ht => ⟨ht.1, lt_of_lt_of_le ht.2 (le_trans huv hv)⟩)).congr_set_ae
        Ioo_ae_eq_Ioc.symm
    have hint2 : IntegrableOn f (Set.Ioc u v) volume :=
      (hint.mono_set (fun t ht => ⟨lt_of_le_of_lt hu ht.1, lt_of_lt_of_le ht.2 hv⟩)).congr_set_ae
        Ioo_ae_eq_Ioc.symm
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hint1 hint2]
    ring
  rcases le_total cx cy with hle | hle
  · rw [abs_sub_comm, hsplit hcx.1 hle hcy.2]
    calc |∫ t in Set.Ioo cx cy, f t|
        ≤ Real.sqrt (cy - cx) * ‖f‖ := abs_integral_Ioo_le_sqrt_mul_norm f hcx.1 hle hcy.2
      _ ≤ Real.sqrt |x - y| * ‖f‖ := by
          refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg f)
          have := abs_clamp01_sub_le x y
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at this
          linarith
  · rw [hsplit hcy.1 hle hcx.2]
    calc |∫ t in Set.Ioo cy cx, f t|
        ≤ Real.sqrt (cx - cy) * ‖f‖ := abs_integral_Ioo_le_sqrt_mul_norm f hcy.1 hle hcx.2
      _ ≤ Real.sqrt |x - y| * ‖f‖ := by
          refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg f)
          have := abs_clamp01_sub_le x y
          rw [abs_of_nonneg (sub_nonneg.mpr hle)] at this
          linarith

private lemma J1AdjFun_sub_le (f : IntervalL2 0 1) (x y : ℝ) :
    |J1AdjFun f x - J1AdjFun f y| ≤ Real.sqrt |x - y| * ‖f‖ := by
  have hsum : ∀ z : ℝ, J1Fun f z + J1AdjFun f z = ∫ t in Set.Ioo (0 : ℝ) 1, f t := by
    intro z
    unfold J1Fun J1AdjFun
    have hz := clamp01_mem z
    have hint : IntegrableOn f (Set.Ioo 0 1) volume := (Lp.memLp f).integrable one_le_two
    have h_ioc : ∀ p q : ℝ, ∫ t in Set.Ioo p q, f t = ∫ t in Set.Ioc p q, f t := fun p q =>
      integral_Ioc_eq_integral_Ioo.symm
    rw [h_ioc 0 (clamp01 z), h_ioc (clamp01 z) 1, h_ioc 0 1]
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (clamp01 z)) (Set.Ioc (clamp01 z) 1) :=
      Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h1.2 h2.1
    have hint1 : IntegrableOn f (Set.Ioc (0 : ℝ) (clamp01 z)) volume :=
      (hint.mono_set (fun t ht => ⟨ht.1, lt_of_lt_of_le ht.2 hz.2⟩)).congr_set_ae Ioo_ae_eq_Ioc.symm
    have hint2 : IntegrableOn f (Set.Ioc (clamp01 z) 1) volume :=
      (hint.mono_set (fun t ht => ⟨lt_of_le_of_lt hz.1 ht.1, ht.2⟩)).congr_set_ae Ioo_ae_eq_Ioc.symm
    rw [← setIntegral_union hdisj measurableSet_Ioc hint1 hint2,
      Set.Ioc_union_Ioc_eq_Ioc hz.1 hz.2]
  have hdiff : J1AdjFun f x - J1AdjFun f y = -(J1Fun f x - J1Fun f y) := by
    linarith [hsum x, hsum y]
  rw [hdiff, abs_neg]
  exact J1Fun_sub_le f x y

private lemma continuous_J1Fun (f : IntervalL2 0 1) : Continuous (J1Fun f) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  by_cases hf : ‖f‖ = 0
  · refine ⟨1, zero_lt_one, fun y _ => ?_⟩
    rw [Real.dist_eq]
    have h := J1Fun_sub_le f y x
    rw [hf, mul_zero] at h
    linarith
  · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf)
    refine ⟨(ε / ‖f‖) ^ 2, sq_pos_of_pos (div_pos hε hf_pos), fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have h1 := J1Fun_sub_le f y x
    have h2 : Real.sqrt |y - x| < ε / ‖f‖ := by
      have := Real.sqrt_lt_sqrt (abs_nonneg (y - x)) hy
      rwa [Real.sqrt_sq (div_pos hε hf_pos).le] at this
    have h3 : Real.sqrt |y - x| * ‖f‖ < ε := (lt_div_iff₀ hf_pos).mp h2
    linarith

private lemma continuous_J1AdjFun (f : IntervalL2 0 1) : Continuous (J1AdjFun f) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  by_cases hf : ‖f‖ = 0
  · refine ⟨1, zero_lt_one, fun y _ => ?_⟩
    rw [Real.dist_eq]
    have h := J1AdjFun_sub_le f y x
    rw [hf, mul_zero] at h
    linarith
  · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf)
    refine ⟨(ε / ‖f‖) ^ 2, sq_pos_of_pos (div_pos hε hf_pos), fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have h1 := J1AdjFun_sub_le f y x
    have h2 : Real.sqrt |y - x| < ε / ‖f‖ := by
      have := Real.sqrt_lt_sqrt (abs_nonneg (y - x)) hy
      rwa [Real.sqrt_sq (div_pos hε hf_pos).le] at this
    have h3 : Real.sqrt |y - x| * ‖f‖ < ε := (lt_div_iff₀ hf_pos).mp h2
    linarith

private lemma abs_J1Fun_le (f : IntervalL2 0 1) (x : ℝ) : |J1Fun f x| ≤ ‖f‖ := by
  have h := clamp01_mem x
  have h1 := abs_integral_Ioo_le_sqrt_mul_norm f (le_refl 0) h.1 h.2
  have hsq : Real.sqrt (clamp01 x - 0) ≤ 1 := by
    rw [sub_zero]; exact Real.sqrt_le_one.mpr h.2
  calc |J1Fun f x| ≤ Real.sqrt (clamp01 x - 0) * ‖f‖ := h1
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hsq (norm_nonneg f)
    _ = ‖f‖ := one_mul _

private lemma abs_J1AdjFun_le (f : IntervalL2 0 1) (x : ℝ) : |J1AdjFun f x| ≤ ‖f‖ := by
  have h := clamp01_mem x
  have h1 := abs_integral_Ioo_le_sqrt_mul_norm f h.1 h.2 (le_refl 1)
  have hsq : Real.sqrt (1 - clamp01 x) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [h.1])
  calc |J1AdjFun f x| ≤ Real.sqrt (1 - clamp01 x) * ‖f‖ := h1
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hsq (norm_nonneg f)
    _ = ‖f‖ := one_mul _

/-- Bounded Volterra integration operator `J1 : IntervalL2 0 1 →L[ℝ] IntervalL2 0 1`. -/
noncomputable def J1 : IntervalL2 0 1 →L[ℝ] IntervalL2 0 1 :=
  LinearMap.mkContinuous
    { toFun := fun f => toL2 (J1Fun f) (continuous_J1Fun f)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [toL2_coeFn (continuous_J1Fun (f + g)),
          Lp.coeFn_add (toL2 (J1Fun f) (continuous_J1Fun f)) (toL2 (J1Fun g) (continuous_J1Fun g)),
          toL2_coeFn (continuous_J1Fun f), toL2_coeFn (continuous_J1Fun g)] with x h1 h2 h3 h4
        simp only [Pi.add_apply] at h2
        rw [h1, h2, h3, h4]
        unfold J1Fun
        have hsub : Set.Ioo (0 : ℝ) (clamp01 x) ⊆ Set.Ioo (0 : ℝ) 1 :=
          fun t ht => ⟨ht.1, lt_of_lt_of_le ht.2 (clamp01_mem x).2⟩
        have hf_ioo : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume := (Lp.memLp f).integrable one_le_two
        have hg_ioo : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume := (Lp.memLp g).integrable one_le_two
        rw [← integral_add (hf_ioo.mono_set hsub) (hg_ioo.mono_set hsub)]
        refine setIntegral_congr_ae measurableSet_Ioo ?_
        have hadd : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), (f + g) t = f t + g t := Lp.coeFn_add f g
        rw [ae_restrict_iff' measurableSet_Ioo] at hadd
        filter_upwards [hadd] with t ht htmem
        exact ht (hsub htmem)
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [toL2_coeFn (continuous_J1Fun (c • f)),
          Lp.coeFn_smul c (toL2 (J1Fun f) (continuous_J1Fun f)),
          toL2_coeFn (continuous_J1Fun f)] with x h1 h2 h3
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h2 ⊢
        rw [h1, h2, h3]
        unfold J1Fun
        rw [← integral_const_mul]
        refine setIntegral_congr_ae measurableSet_Ioo ?_
        have hsub : Set.Ioo (0 : ℝ) (clamp01 x) ⊆ Set.Ioo (0 : ℝ) 1 :=
          fun t ht => ⟨ht.1, lt_of_lt_of_le ht.2 (clamp01_mem x).2⟩
        have hsm : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), (c • f) t = c • f t := Lp.coeFn_smul c f
        rw [ae_restrict_iff' measurableSet_Ioo] at hsm
        filter_upwards [hsm] with t ht htmem
        exact ht (hsub htmem) }
    1
    (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact norm_toL2_le_of_bound (continuous_J1Fun f) (norm_nonneg f) (fun x _ => abs_J1Fun_le f x))

/-- Adjoint Volterra operator `J1Adj : IntervalL2 0 1 →L[ℝ] IntervalL2 0 1`. -/
noncomputable def J1Adj : IntervalL2 0 1 →L[ℝ] IntervalL2 0 1 :=
  LinearMap.mkContinuous
    { toFun := fun f => toL2 (J1AdjFun f) (continuous_J1AdjFun f)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [toL2_coeFn (continuous_J1AdjFun (f + g)),
          Lp.coeFn_add (toL2 (J1AdjFun f) (continuous_J1AdjFun f)) (toL2 (J1AdjFun g) (continuous_J1AdjFun g)),
          toL2_coeFn (continuous_J1AdjFun f), toL2_coeFn (continuous_J1AdjFun g)] with x h1 h2 h3 h4
        simp only [Pi.add_apply] at h2
        rw [h1, h2, h3, h4]
        unfold J1AdjFun
        have hsub : Set.Ioo (clamp01 x) (1 : ℝ) ⊆ Set.Ioo (0 : ℝ) 1 :=
          fun t ht => ⟨lt_of_le_of_lt (clamp01_mem x).1 ht.1, ht.2⟩
        have hf_ioo : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume := (Lp.memLp f).integrable one_le_two
        have hg_ioo : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume := (Lp.memLp g).integrable one_le_two
        rw [← integral_add (hf_ioo.mono_set hsub) (hg_ioo.mono_set hsub)]
        refine setIntegral_congr_ae measurableSet_Ioo ?_
        have hadd : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), (f + g) t = f t + g t := Lp.coeFn_add f g
        rw [ae_restrict_iff' measurableSet_Ioo] at hadd
        filter_upwards [hadd] with t ht htmem
        exact ht (hsub htmem)
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [toL2_coeFn (continuous_J1AdjFun (c • f)),
          Lp.coeFn_smul c (toL2 (J1AdjFun f) (continuous_J1AdjFun f)),
          toL2_coeFn (continuous_J1AdjFun f)] with x h1 h2 h3
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h2 ⊢
        rw [h1, h2, h3]
        unfold J1AdjFun
        rw [← integral_const_mul]
        refine setIntegral_congr_ae measurableSet_Ioo ?_
        have hsub : Set.Ioo (clamp01 x) (1 : ℝ) ⊆ Set.Ioo (0 : ℝ) 1 :=
          fun t ht => ⟨lt_of_le_of_lt (clamp01_mem x).1 ht.1, ht.2⟩
        have hsm : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), (c • f) t = c • f t := Lp.coeFn_smul c f
        rw [ae_restrict_iff' measurableSet_Ioo] at hsm
        filter_upwards [hsm] with t ht htmem
        exact ht (hsub htmem) }
    1
    (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact norm_toL2_le_of_bound (continuous_J1AdjFun f) (norm_nonneg f) (fun x _ => abs_J1AdjFun_le f x))

lemma J1_coeFn (f : IntervalL2 0 1) :
    ∀ᵐ x ∂(intervalMeasure 0 1), J1 f x = J1Fun f x :=
  toL2_coeFn (continuous_J1Fun f)

lemma J1Adj_coeFn (f : IntervalL2 0 1) :
    ∀ᵐ x ∂(intervalMeasure 0 1), J1Adj f x = J1AdjFun f x :=
  toL2_coeFn (continuous_J1AdjFun f)

/-- `J1` is a compact operator on `IntervalL2 0 1`, proved via Arzelà–Ascoli. -/
lemma isCompactOperator_J1 : IsCompactOperator J1 := by
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let toBCF : IntervalL2 0 1 → BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ := fun f =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => J1Fun f x.1, (continuous_J1Fun f).comp continuous_subtype_val⟩
  let A : Set (BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ) := toBCF '' Metric.closedBall 0 1
  have hcomp_A : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-1 : ℝ) 1) isCompact_Icc A ?_ ?_
    · rintro _ x ⟨f, hf, rfl⟩
      have hfn : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hf
      have habs : |J1Fun f x.1| ≤ 1 := (abs_J1Fun_le f x.1).trans hfn
      exact abs_le.mp habs
    · intro x₀
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      refine ⟨ε ^ 2, sq_pos_of_pos hε, fun x hx ⟨_, ⟨f, hf, rfl⟩⟩ => ?_⟩
      have hfn : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hf
      have h1 := J1Fun_sub_le f x₀.1 x.1
      have hdist : |x₀.1 - x.1| < ε ^ 2 := by
        simpa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hx
      have hsq : Real.sqrt |x₀.1 - x.1| < ε := by
        have := Real.sqrt_lt_sqrt (abs_nonneg _) hdist
        rwa [Real.sqrt_sq hε.le] at this
      have hle : |J1Fun f x₀.1 - J1Fun f x.1| ≤ Real.sqrt |x₀.1 - x.1| := by
        calc |J1Fun f x₀.1 - J1Fun f x.1| ≤ Real.sqrt |x₀.1 - x.1| * ‖f‖ := h1
          _ ≤ Real.sqrt |x₀.1 - x.1| * 1 := mul_le_mul_of_nonneg_left hfn (Real.sqrt_nonneg _)
          _ = Real.sqrt |x₀.1 - x.1| := mul_one _
      change dist (J1Fun f x₀.1) (J1Fun f x.1) < ε
      rw [Real.dist_eq]
      linarith
  have hclamp_cont : Continuous (fun x : ℝ => (⟨clamp01 x, clamp01_mem x⟩ : Set.Icc (0 : ℝ) 1)) := by
    refine Continuous.subtype_mk ?_ _
    unfold clamp01; fun_prop
  let fromBCF : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ → IntervalL2 0 1 := fun h =>
    toL2 (fun x => h ⟨clamp01 x, clamp01_mem x⟩) (h.continuous.comp hclamp_cont)
  have hfrom_cont : Continuous fromBCF := by
    rw [Metric.continuous_iff]
    intro h₁ ε hε
    refine ⟨ε, hε, fun h₂ hh => ?_⟩
    have hc_diff : Continuous (fun x => h₂ ⟨clamp01 x, clamp01_mem x⟩ - h₁ ⟨clamp01 x, clamp01_mem x⟩) :=
      (h₂.continuous.comp hclamp_cont).sub (h₁.continuous.comp hclamp_cont)
    have hdiff : fromBCF h₂ - fromBCF h₁ =
        toL2 (fun x => h₂ ⟨clamp01 x, clamp01_mem x⟩ - h₁ ⟨clamp01 x, clamp01_mem x⟩) hc_diff := by
      apply Lp.ext
      have hf2 : ∀ᵐ x ∂(intervalMeasure 0 1), fromBCF h₂ x = h₂ ⟨clamp01 x, clamp01_mem x⟩ :=
        toL2_coeFn (h₂.continuous.comp hclamp_cont)
      have hf1 : ∀ᵐ x ∂(intervalMeasure 0 1), fromBCF h₁ x = h₁ ⟨clamp01 x, clamp01_mem x⟩ :=
        toL2_coeFn (h₁.continuous.comp hclamp_cont)
      have hfd : ∀ᵐ x ∂(intervalMeasure 0 1),
          toL2 (fun x => h₂ ⟨clamp01 x, clamp01_mem x⟩ - h₁ ⟨clamp01 x, clamp01_mem x⟩) hc_diff x =
          h₂ ⟨clamp01 x, clamp01_mem x⟩ - h₁ ⟨clamp01 x, clamp01_mem x⟩ := toL2_coeFn hc_diff
      filter_upwards [Lp.coeFn_sub (fromBCF h₂) (fromBCF h₁), hf2, hf1, hfd] with x h1 h2 h3 h4
      simp only [Pi.sub_apply] at h1
      rw [h1, h2, h3, h4]
    rw [dist_eq_norm, hdiff]
    have hle := norm_toL2_le_of_bound hc_diff
      (dist_nonneg (x := h₂) (y := h₁)) (fun x _ => by
        simpa [Real.dist_eq] using
          (BoundedContinuousFunction.dist_coe_le_dist (f := h₂) (g := h₁) ⟨clamp01 x, clamp01_mem x⟩))
    linarith
  have hcomp_img : IsCompact (fromBCF '' closure A) := hcomp_A.image hfrom_cont
  change IsCompactOperator J1.toLinearMap
  rw [isCompactOperator_iff_image_closedBall_subset_compact J1.toLinearMap zero_lt_one]
  refine ⟨fromBCF '' closure A, hcomp_img, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨toBCF f, subset_closure ⟨f, hf, rfl⟩, ?_⟩
  apply Lp.ext
  have hfb : ∀ᵐ x ∂(intervalMeasure 0 1), fromBCF (toBCF f) x = J1Fun f (clamp01 x) :=
    toL2_coeFn ((toBCF f).continuous.comp hclamp_cont)
  filter_upwards [hfb, J1_coeFn f] with x h1 h2
  rw [h1]
  change J1Fun f (clamp01 x) = J1 f x
  rw [h2]
  unfold J1Fun
  rw [clamp01_eq_of_mem (clamp01_mem x)]

/-- Explicit adjoint relation `⟪J1 g, u⟫ = ⟪g, J1Adj u⟫`, proved via Fubini's theorem. -/
lemma inner_J1_eq (g u : IntervalL2 0 1) : @inner ℝ _ _ (J1 g) u = @inner ℝ _ _ g (J1Adj u) := by
  let μ := intervalMeasure 0 1
  have hleft : @inner ℝ _ _ (J1 g) u = ∫ x, (∫ t in Set.Ioo (0 : ℝ) x, g t) * u x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    have hmem : ∀ᵐ x ∂μ, x ∈ Set.Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    filter_upwards [J1_coeFn g, hmem] with x hx hxIoo
    rw [hx, Real.inner_apply]
    unfold J1Fun
    rw [clamp01_eq_of_mem (Set.Ioo_subset_Icc_self hxIoo)]
  have hright : @inner ℝ _ _ g (J1Adj u) = ∫ t, g t * (∫ x in Set.Ioo t (1 : ℝ), u x) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    have hmem : ∀ᵐ t ∂μ, t ∈ Set.Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    filter_upwards [J1Adj_coeFn u, hmem] with t ht htIoo
    rw [ht, Real.inner_apply]
    unfold J1AdjFun
    rw [clamp01_eq_of_mem (Set.Ioo_subset_Icc_self htIoo)]
  rw [hleft, hright]
  let K : ℝ → ℝ → ℝ := fun x t => if t < x then g t * u x else 0
  have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
    have hg_int : Integrable g μ := (Lp.memLp g).integrable one_le_two
    have hu_int : Integrable u μ := (Lp.memLp u).integrable one_le_two
    have hprod_int : Integrable (fun p : ℝ × ℝ => u p.1 * g p.2) (μ.prod μ) := hu_int.mul_prod hg_int
    have hprod_int' : Integrable (fun p : ℝ × ℝ => g p.2 * u p.1) (μ.prod μ) :=
      hprod_int.congr (Filter.Eventually.of_forall fun p => mul_comm _ _)
    have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      isOpen_lt continuous_snd continuous_fst |>.measurableSet
    have hK_eq : Function.uncurry K = Set.indicator {p : ℝ × ℝ | p.2 < p.1} (fun p => g p.2 * u p.1) := by
      ext p; simp [K, Function.uncurry, Set.indicator_apply]
    rw [hK_eq]
    exact hprod_int'.indicator hmeas_set
  have hswap := integral_integral_swap hK_int
  have hlhs_eq : (∫ x, (∫ t in Set.Ioo (0 : ℝ) x, g t) * u x ∂μ) = ∫ x, ∫ t, K x t ∂μ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [← integral_mul_const]
    have h1 : ∀ t, K x t = Set.indicator (Set.Iio x) (fun t => g t * u x) t := fun t => by
      simp [K, Set.indicator_apply]
    simp_rw [h1]
    rw [show μ = volume.restrict (Set.Ioo 0 1) from rfl, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio]
    have hinter : Set.Iio x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) x := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, lt_trans h2 hx.2⟩
    rw [hinter]
  have hrhs_eq : (∫ t, g t * (∫ x in Set.Ioo t (1 : ℝ), u x) ∂μ) = ∫ t, ∫ x, K x t ∂μ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [← integral_const_mul]
    have h1 : ∀ x, K x t = Set.indicator (Set.Ioi t) (fun x => g t * u x) x := fun x => by
      simp [K, Set.indicator_apply]
    simp_rw [h1]
    rw [show μ = volume.restrict (Set.Ioo 0 1) from rfl, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi]
    have hinter : Set.Ioi t ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo t (1 : ℝ) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
      constructor
      · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, lt_trans ht.1 h1, h2⟩
    rw [hinter]
  rw [hlhs_eq, hrhs_eq]
  exact hswap

lemma J1_adjoint_eq : ContinuousLinearMap.adjoint J1 = J1Adj :=
  ContinuousLinearMap.ext fun u => ext_inner_left ℝ fun g => by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_J1_eq]

/-- Action of `J1` on monomials: `J1 (polyOf k) = ((k + 1) : ℝ)⁻¹ • polyOf (k + 1)`. -/
lemma J1_polyOf (k : ℕ) : J1 (polyOf k) = (((k + 1 : ℕ) : ℝ)⁻¹) • polyOf (k + 1) := by
  apply Lp.ext
  filter_upwards [J1_coeFn (polyOf k), Lp.coeFn_smul (((k + 1 : ℕ) : ℝ)⁻¹) (polyOf (k + 1)),
    toL2_coeFn (continuous_pow (k + 1)), ae_restrict_mem measurableSet_Ioo] with x h1 h2 h3 hx
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  rw [h1, h2, show polyOf (k + 1) x = x ^ (k + 1) from h3]
  unfold J1Fun
  rw [clamp01_eq_of_mem (Set.Ioo_subset_Icc_self hx)]
  have hsub : Set.Ioo (0 : ℝ) x ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht => ⟨ht.1, lt_trans ht.2 hx.2⟩
  have hcongr : ∫ t in Set.Ioo (0 : ℝ) x, polyOf k t = ∫ t in Set.Ioo (0 : ℝ) x, t ^ k := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hcoe : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), polyOf k t = t ^ k :=
      toL2_coeFn (continuous_pow k)
    rw [ae_restrict_iff' measurableSet_Ioo] at hcoe
    filter_upwards [hcoe] with t ht htmem
    exact ht (hsub htmem)
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.1.le,
    integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, div_eq_inv_mul]
  push_cast; rfl

lemma J1_pow_polyOf_zero (r : ℕ) :
    (J1 ^ r) (polyOf 0) = ((r.factorial : ℝ)⁻¹) • polyOf r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', show (J1 * J1 ^ r) (polyOf 0) = J1 ((J1 ^ r) (polyOf 0)) from rfl, ih,
      map_smul, J1_polyOf, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv]
    congr 1; ring

/-! #### Exact Characterization of `IsWeakDerivative` via `J1^r` and `polySubmodule r` -/

private lemma isWeakDerivative_zero_iff (f g : IntervalL2 0 1) :
    IsWeakDerivative 0 f g ↔ f = g := by
  constructor
  · intro hfg
    apply Lp.ext
    have hfg_ioo : IntegrableOn (fun x => f x - g x) (Set.Ioo (0 : ℝ) 1) volume :=
      ((Lp.memLp f).integrable one_le_two).sub ((Lp.memLp g).integrable one_le_two)
    have hloc : LocallyIntegrableOn (fun x => f x - g x) (Set.Ioo (0 : ℝ) 1) volume :=
      hfg_ioo.locallyIntegrableOn
    have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ_cd hφ_supp hφ_tsupp => by
      have h0 := hfg φ hφ_cd hφ_supp hφ_tsupp
      simp only [iteratedDeriv_zero, pow_zero, one_mul] at h0
      have hint_eq : ∀ u : IntervalL2 0 1,
          ∫ x, φ x * u x ∂volume = ∫ x, u x * φ x ∂(intervalMeasure 0 1) := by
        intro u
        change ∫ x, φ x * u x ∂volume = ∫ x in Set.Ioo (0 : ℝ) 1, u x * φ x
        rw [← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        rw [Set.indicator_apply]
        split_ifs with hx
        · ring
        · have hφ0 : φ x = 0 := by
            by_contra hne
            exact hx (hφ_tsupp (subset_tsupport φ hne))
          simp [hφ0]
      have hsub_eq : ∫ x, φ x • (f x - g x) ∂volume =
          (∫ x, φ x * f x ∂volume) - (∫ x, φ x * g x ∂volume) := by
        have h1 : Integrable (fun x => φ x * f x) volume := by
          have hbdd : ∃ M, ∀ x, |φ x| ≤ M := by
            obtain ⟨M, hM⟩ := hφ_supp.exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
            refine ⟨max M 0, fun x => ?_⟩
            by_cases hx : x ∈ tsupport φ
            · exact (hM x hx).trans (le_max_left _ _)
            · have h0' : φ x = 0 := by
                by_contra hne; exact hx (subset_tsupport φ hne)
              simp [h0']
          have hfin : IntegrableOn (fun x => φ x * f x) (Set.Ioo 0 1) volume :=
            ((Lp.memLp f).integrable one_le_two).bdd_mul hφ_cd.continuous.aestronglyMeasurable
              (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hbdd.choose_spec x)
          rw [← integrable_indicator_iff measurableSet_Ioo] at hfin
          refine hfin.congr (Filter.Eventually.of_forall fun x => ?_)
          rw [Set.indicator_apply]
          split_ifs with hx
          · rfl
          · have hφ0 : φ x = 0 := by by_contra hne; exact hx (hφ_tsupp (subset_tsupport φ hne))
            simp [hφ0]
        have h2 : Integrable (fun x => φ x * g x) volume := by
          have hbdd : ∃ M, ∀ x, |φ x| ≤ M := by
            obtain ⟨M, hM⟩ := hφ_supp.exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
            refine ⟨max M 0, fun x => ?_⟩
            by_cases hx : x ∈ tsupport φ
            · exact (hM x hx).trans (le_max_left _ _)
            · have h0' : φ x = 0 := by by_contra hne; exact hx (subset_tsupport φ hne)
              simp [h0']
          have hfin : IntegrableOn (fun x => φ x * g x) (Set.Ioo 0 1) volume :=
            ((Lp.memLp g).integrable one_le_two).bdd_mul hφ_cd.continuous.aestronglyMeasurable
              (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hbdd.choose_spec x)
          rw [← integrable_indicator_iff measurableSet_Ioo] at hfin
          refine hfin.congr (Filter.Eventually.of_forall fun x => ?_)
          rw [Set.indicator_apply]
          split_ifs with hx
          · rfl
          · have hφ0 : φ x = 0 := by by_contra hne; exact hx (hφ_tsupp (subset_tsupport φ hne))
            simp [hφ0]
        simpa only [smul_eq_mul, mul_sub] using integral_sub h1 h2
      rw [hsub_eq, hint_eq f, hint_eq g, h0, sub_self]
    change ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), f x = g x
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with x hx hxmem
    exact sub_eq_zero.mp (hx hxmem)
  · rintro rfl φ _ _ _
    simp

private lemma tsupport_iteratedDeriv_sub {f : ℝ → ℝ} (n : ℕ) :
    tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

private lemma contDiff_infty_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n f) := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

private lemma hasCompactSupport_iteratedDeriv {f : ℝ → ℝ} (hf : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_iteratedDeriv_sub n)

private lemma isWeakDerivative_J1 (g : IntervalL2 0 1) : IsWeakDerivative 1 (J1 g) g := by
  intro φ hφ_cd hφ_supp hφ_tsupp
  have hφ1 : φ 1 = 0 := by
    by_contra hne
    exact (lt_irrefl (1 : ℝ)) (hφ_tsupp (subset_tsupport φ hne)).2
  have hderiv_eq : J1Adj (toL2 (deriv φ) (hφ_cd.continuous_deriv (by simp))) =
      -(toL2 φ hφ_cd.continuous) := by
    apply Lp.ext
    filter_upwards [J1Adj_coeFn (toL2 (deriv φ) (hφ_cd.continuous_deriv (by simp))),
      Lp.coeFn_neg (toL2 φ hφ_cd.continuous), toL2_coeFn hφ_cd.continuous,
      ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3 ht
    simp only [Pi.neg_apply] at h2
    rw [h1, h2, h3]
    unfold J1AdjFun
    rw [clamp01_eq_of_mem (Set.Ioo_subset_Icc_self ht)]
    have hsub : Set.Ioo t (1 : ℝ) ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx => ⟨lt_trans ht.1 hx.1, hx.2⟩
    have hcongr : ∫ x in Set.Ioo t (1 : ℝ), toL2 (deriv φ) (hφ_cd.continuous_deriv (by simp)) x =
        ∫ x in Set.Ioo t (1 : ℝ), deriv φ x := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      have hcoe : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
          toL2 (deriv φ) (hφ_cd.continuous_deriv (by simp)) x = deriv φ x :=
        toL2_coeFn (hφ_cd.continuous_deriv (by simp))
      rw [ae_restrict_iff' measurableSet_Ioo] at hcoe
      filter_upwards [hcoe] with x hx hxmem
      exact hx (hsub hxmem)
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.2.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := φ)
        (fun x _ => (hφ_cd.differentiable (by simp) x).hasDerivAt)
        ((hφ_cd.continuous_deriv (by simp)).intervalIntegrable t 1),
      hφ1, zero_sub]
  have hL : ∫ x, J1 g x * iteratedDeriv 1 φ x ∂(intervalMeasure 0 1) =
      @inner ℝ _ _ (J1 g) (toL2 (deriv φ) (hφ_cd.continuous_deriv (by simp))) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [toL2_coeFn (hφ_cd.continuous_deriv (by simp))] with x hx
    rw [hx, iteratedDeriv_one, Real.inner_apply]
  have hR : ∫ x, g x * φ x ∂(intervalMeasure 0 1) =
      @inner ℝ _ _ g (toL2 φ hφ_cd.continuous) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [toL2_coeFn hφ_cd.continuous] with x hx
    rw [hx, Real.inner_apply]
  rw [hL, hR, inner_J1_eq, hderiv_eq, inner_neg_right, pow_one, neg_one_mul]

private lemma isWeakDerivative_J1_step {r : ℕ} {f g : IntervalL2 0 1}
    (h : IsWeakDerivative r f g) : IsWeakDerivative (r + 1) (J1 f) g := by
  intro φ hφ_cd hφ_supp hφ_tsupp
  have h1 := isWeakDerivative_J1 f (iteratedDeriv r φ)
    (contDiff_infty_iteratedDeriv hφ_cd r)
    (hasCompactSupport_iteratedDeriv hφ_supp r)
    (subset_trans (tsupport_iteratedDeriv_sub r) hφ_tsupp)
  rw [iteratedDeriv_one, ← iteratedDeriv_succ] at h1
  rw [h1, pow_one, neg_one_mul, h φ hφ_cd hφ_supp hφ_tsupp, pow_succ]
  ring

private lemma isWeakDerivative_J1_pow (r : ℕ) (g : IntervalL2 0 1) :
    IsWeakDerivative r ((J1 ^ r) g) g := by
  induction r with
  | zero => exact (isWeakDerivative_zero_iff g g).mpr rfl
  | succ r ih =>
    rw [pow_succ', show (J1 * J1 ^ r) g = J1 ((J1 ^ r) g) from rfl]
    exact isWeakDerivative_J1_step ih

private lemma isWeakDerivative_add {r : ℕ} {f₁ f₂ g₁ g₂ : IntervalL2 0 1}
    (h₁ : IsWeakDerivative r f₁ g₁) (h₂ : IsWeakDerivative r f₂ g₂) :
    IsWeakDerivative r (f₁ + f₂) (g₁ + g₂) := by
  intro φ hφ_cd hφ_supp hφ_tsupp
  have hint_prod : ∀ (u : IntervalL2 0 1) (ψ : ℝ → ℝ), Continuous ψ →
      Integrable (fun x => u x * ψ x) (intervalMeasure 0 1) := by
    intro u ψ hψ
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hψ.continuousOn
    refine ((Lp.memLp u).integrable one_le_two).mul_bdd (c := M) hψ.aestronglyMeasurable ?_
    rw [show intervalMeasure 0 1 = volume.restrict (Set.Ioo (0 : ℝ) 1) from rfl,
      ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall fun x hx => hM x (Set.Ioo_subset_Icc_self hx)
  have hlhs : ∫ x, (f₁ + f₂) x * iteratedDeriv r φ x ∂(intervalMeasure 0 1) =
      (∫ x, f₁ x * iteratedDeriv r φ x ∂(intervalMeasure 0 1)) +
      (∫ x, f₂ x * iteratedDeriv r φ x ∂(intervalMeasure 0 1)) := by
    rw [← integral_add (hint_prod f₁ _ (contDiff_infty_iteratedDeriv hφ_cd r).continuous)
      (hint_prod f₂ _ (contDiff_infty_iteratedDeriv hφ_cd r).continuous)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
    simp only [Pi.add_apply] at hx; rw [hx, add_mul]
  have hrhs : ∫ x, (g₁ + g₂) x * φ x ∂(intervalMeasure 0 1) =
      (∫ x, g₁ x * φ x ∂(intervalMeasure 0 1)) + (∫ x, g₂ x * φ x ∂(intervalMeasure 0 1)) := by
    rw [← integral_add (hint_prod g₁ _ hφ_cd.continuous) (hint_prod g₂ _ hφ_cd.continuous)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
    simp only [Pi.add_apply] at hx; rw [hx, add_mul]
  rw [hlhs, hrhs, h₁ φ hφ_cd hφ_supp hφ_tsupp, h₂ φ hφ_cd hφ_supp hφ_tsupp, mul_add]

private lemma isWeakDerivative_smul {r : ℕ} (c : ℝ) {f g : IntervalL2 0 1}
    (h : IsWeakDerivative r f g) : IsWeakDerivative r (c • f) (c • g) := by
  intro φ hφ_cd hφ_supp hφ_tsupp
  have hlhs : ∫ x, (c • f) x * iteratedDeriv r φ x ∂(intervalMeasure 0 1) =
      c * ∫ x, f x * iteratedDeriv r φ x ∂(intervalMeasure 0 1) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c f] with x hx
    simp only [Pi.smul_apply, smul_eq_mul] at hx; rw [hx, mul_assoc]
  have hrhs : ∫ x, (c • g) x * φ x ∂(intervalMeasure 0 1) =
      c * ∫ x, g x * φ x ∂(intervalMeasure 0 1) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c g] with x hx
    simp only [Pi.smul_apply, smul_eq_mul] at hx; rw [hx, mul_assoc]
  rw [hlhs, hrhs, h φ hφ_cd hφ_supp hφ_tsupp]; ring

private lemma isWeakDerivative_sub {r : ℕ} {f₁ f₂ g₁ g₂ : IntervalL2 0 1}
    (h₁ : IsWeakDerivative r f₁ g₁) (h₂ : IsWeakDerivative r f₂ g₂) :
    IsWeakDerivative r (f₁ - f₂) (g₁ - g₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ f₂, ← neg_one_smul ℝ g₂]
  exact isWeakDerivative_add h₁ (isWeakDerivative_smul (-1) h₂)

private lemma isWeakDerivative_polyOf_zero {r k : ℕ} (hkr : k < r) :
    IsWeakDerivative r (polyOf k) 0 := by
  intro φ hφ_cd hφ_supp hφ_tsupp
  have hrhs0 : ∫ x, (0 : IntervalL2 0 1) x * φ x ∂(intervalMeasure 0 1) = 0 := by
    have h0 : ∀ᵐ x ∂(intervalMeasure 0 1), (0 : IntervalL2 0 1) x * φ x = 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (intervalMeasure 0 1)] with x hx
      rw [hx, Pi.zero_apply, zero_mul]
    rw [integral_congr_ae h0, integral_zero]
  rw [hrhs0, mul_zero]
  suffices hgen : ∀ (j m : ℕ), j < m → ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Set.Ioo 0 1 → ∫ x in (0 : ℝ)..1, x ^ j * iteratedDeriv m ψ x = 0 by
    have hlhs : ∫ x, polyOf k x * iteratedDeriv r φ x ∂(intervalMeasure 0 1) =
        ∫ x in (0 : ℝ)..1, x ^ k * iteratedDeriv r φ x := by
      have hcongr : ∫ x, polyOf k x * iteratedDeriv r φ x ∂(intervalMeasure 0 1) =
          ∫ x in Set.Ioo (0 : ℝ) 1, x ^ k * iteratedDeriv r φ x := by
        refine integral_congr_ae ?_
        filter_upwards [toL2_coeFn (continuous_pow k)] with x hx
        rw [show polyOf k x = x ^ k from hx]
      rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    rw [hlhs]
    exact hgen k r hkr φ hφ_cd hφ_supp hφ_tsupp
  intro j
  induction j with
  | zero =>
    intro m hm ψ hψ_cd hψ_supp hψ_tsupp
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have h0 : iteratedDeriv m' ψ 0 = 0 := by
      by_contra hne
      have := hψ_tsupp (tsupport_iteratedDeriv_sub m' (subset_tsupport _ hne))
      linarith [this.1]
    have h1 : iteratedDeriv m' ψ 1 = 0 := by
      by_contra hne
      have := hψ_tsupp (tsupport_iteratedDeriv_sub m' (subset_tsupport _ hne))
      linarith [this.2]
    have hdv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (iteratedDeriv m' ψ) (iteratedDeriv (m' + 1) ψ x) x :=
      fun x _ => by
        rw [iteratedDeriv_succ]
        exact ((contDiff_infty_iteratedDeriv hψ_cd m').differentiable (by simp) x).hasDerivAt
    simp_rw [pow_zero, one_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdv
      ((contDiff_infty_iteratedDeriv hψ_cd (m' + 1)).continuous.intervalIntegrable 0 1), h1, h0, sub_self]
  | succ j ih =>
    intro m hm ψ hψ_cd hψ_supp hψ_tsupp
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have h0 : iteratedDeriv m' ψ 0 = 0 := by
      by_contra hne
      have := hψ_tsupp (tsupport_iteratedDeriv_sub m' (subset_tsupport _ hne))
      linarith [this.1]
    have h1 : iteratedDeriv m' ψ 1 = 0 := by
      by_contra hne
      have := hψ_tsupp (tsupport_iteratedDeriv_sub m' (subset_tsupport _ hne))
      linarith [this.2]
    have hdu : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ => y ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * x ^ j) x :=
      fun x _ => by simpa using hasDerivAt_pow (j + 1) x
    have hdv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (iteratedDeriv m' ψ) (iteratedDeriv (m' + 1) ψ x) x :=
      fun x _ => by
        rw [iteratedDeriv_succ]
        exact ((contDiff_infty_iteratedDeriv hψ_cd m').differentiable (by simp) x).hasDerivAt
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hdu hdv
      ((continuous_const.mul (continuous_pow j)).intervalIntegrable 0 1)
      ((contDiff_infty_iteratedDeriv hψ_cd (m' + 1)).continuous.intervalIntegrable 0 1),
      h1, h0, mul_zero, mul_zero, sub_self, zero_sub]
    have hpull : ∫ x in (0 : ℝ)..1, (((j + 1 : ℕ) : ℝ) * x ^ j) * iteratedDeriv m' ψ x =
        ((j + 1 : ℕ) : ℝ) * ∫ x in (0 : ℝ)..1, x ^ j * iteratedDeriv m' ψ x := by
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    rw [hpull, ih m' (by omega) ψ hψ_cd hψ_supp hψ_tsupp, mul_zero, neg_zero]

private lemma isWeakDerivative_of_mem_polySubmodule {r : ℕ} {p : IntervalL2 0 1}
    (hp : p ∈ polySubmodule r) : IsWeakDerivative r p 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨k, rfl⟩; exact isWeakDerivative_polyOf_zero k.isLt
  · intro φ _ _ _
    have h0 : ∀ᵐ x ∂(intervalMeasure 0 1), (0 : IntervalL2 0 1) x * iteratedDeriv r φ x = 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (intervalMeasure 0 1)] with x hx; rw [hx, Pi.zero_apply, zero_mul]
    have h0' : ∀ᵐ x ∂(intervalMeasure 0 1), (0 : IntervalL2 0 1) x * φ x = 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (intervalMeasure 0 1)] with x hx; rw [hx, Pi.zero_apply, zero_mul]
    rw [integral_congr_ae h0, integral_congr_ae h0', integral_zero, mul_zero]
  · intro x y _ _ hx hy
    simpa using isWeakDerivative_add hx hy
  · intro c x _ hx
    simpa using isWeakDerivative_smul c hx

private lemma exists_unit_bump :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Set.Ioo 0 1 ∧
      ∫ x in (0 : ℝ)..1, η x = 1 := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have htsupp : tsupport (b : ℝ → ℝ) ⊆ Set.Ioo 0 1 := by
    rw [b.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    exact ⟨by linarith, by linarith⟩
  have hint_pos : 0 < ∫ x in (0 : ℝ)..1, (b : ℝ → ℝ) x := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hsub : Set.Ioc (3 / 8 : ℝ) (5 / 8) ⊆ Set.Ioc (0 : ℝ) 1 :=
      fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 : ∫ x in Set.Ioc (3 / 8 : ℝ) (5 / 8), (b : ℝ → ℝ) x ≤
        ∫ x in Set.Ioc (0 : ℝ) 1, (b : ℝ → ℝ) x :=
      setIntegral_mono_set (b.continuous.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (Filter.Eventually.of_forall fun x => b.nonneg) (Filter.Eventually.of_forall hsub)
    have h2 : ∫ x in Set.Ioc (3 / 8 : ℝ) (5 / 8), (b : ℝ → ℝ) x = 1 / 4 := by
      have hcongr : Set.EqOn (b : ℝ → ℝ) (fun _ => 1) (Set.Ioc (3 / 8 : ℝ) (5 / 8)) := by
        intro x hx
        refine b.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Ioc_of_le (by norm_num)]
      norm_num
    linarith
  let Ival : ℝ := ∫ x in (0 : ℝ)..1, (b : ℝ → ℝ) x
  refine ⟨fun x => Ival⁻¹ * b x, contDiff_const.mul b.contDiff, b.hasCompactSupport.mul_left,
    (tsupport_mul_subset_right (f := fun _ => Ival⁻¹) (g := b)).trans htsupp, ?_⟩
  rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ hint_pos.ne']

private lemma mem_polySubmodule_of_isWeakDerivative_zero :
    ∀ (r : ℕ) (h : IntervalL2 0 1), IsWeakDerivative r h 0 → h ∈ polySubmodule r := by
  intro r
  induction r with
  | zero =>
    intro h hh
    have h0 := (isWeakDerivative_zero_iff h 0).mp hh
    rw [h0]; exact (polySubmodule 0).zero_mem
  | succ r ih =>
    intro h hh
    obtain ⟨η, hη_cd, hη_supp, hη_tsupp, hη_int⟩ := exists_unit_bump
    let c : ℝ := (-1 : ℝ) ^ r * ∫ x, h x * iteratedDeriv r η x ∂(intervalMeasure 0 1)
    have hh_r : IsWeakDerivative r h (c • polyOf 0) := by
      intro ψ hψ_cd hψ_supp hψ_tsupp
      let α : ℝ := ∫ x in (0 : ℝ)..1, ψ x
      let θ : ℝ → ℝ := fun x => ψ x - α * η x
      have hθ_cd : ContDiff ℝ ∞ θ := hψ_cd.sub (contDiff_const.mul hη_cd)
      have hθ_supp : HasCompactSupport θ := hψ_supp.sub hη_supp.mul_left
      have hθ_tsupp : tsupport θ ⊆ Set.Ioo 0 1 :=
        (tsupport_sub _ _).trans (Set.union_subset hψ_tsupp
          ((tsupport_mul_subset_right (f := fun _ => α) (g := η)).trans hη_tsupp))
      have hθ_int0 : ∫ x in (0 : ℝ)..1, θ x = 0 := by
        dsimp only [θ]
        rw [intervalIntegral.integral_sub (hψ_cd.continuous.intervalIntegrable 0 1)
          ((hη_cd.continuous.const_mul α).intervalIntegrable 0 1),
          intervalIntegral.integral_const_mul, hη_int, mul_one, sub_self]
      let Φ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, θ t
      have hΦ_deriv : ∀ x : ℝ, HasDerivAt Φ (θ x) x := fun x =>
        intervalIntegral.integral_hasDerivAt_right (hθ_cd.continuous.intervalIntegrable 0 x)
          (hθ_cd.continuous.stronglyMeasurableAtFilter _ _) hθ_cd.continuous.continuousAt
      have hΦ_cd : ContDiff ℝ ∞ Φ := by
        rw [contDiff_infty_iff_deriv]
        refine ⟨fun x => (hΦ_deriv x).differentiableAt, ?_⟩
        have hd : deriv Φ = θ := funext fun x => (hΦ_deriv x).deriv
        rw [hd]; exact hθ_cd
      have hΦ_tsupp : tsupport Φ ⊆ Set.Ioo 0 1 := by
        have hex_uv : ∃ u v : ℝ, 0 < u ∧ u ≤ v ∧ v < 1 ∧ tsupport θ ⊆ Set.Icc u v := by
          by_cases hne : (tsupport θ).Nonempty
          · obtain ⟨u, hu, hmin⟩ := hθ_supp.exists_isMinOn hne continuousOn_id
            obtain ⟨v, hv, hmax⟩ := hθ_supp.exists_isMaxOn hne continuousOn_id
            exact ⟨u, v, (hθ_tsupp hu).1, hmin hv, (hθ_tsupp hv).2,
              fun x hx => ⟨hmin hx, hmax hx⟩⟩
          · rw [Set.not_nonempty_iff_eq_empty] at hne
            exact ⟨1 / 4, 3 / 4, by norm_num, by norm_num, by norm_num, by rw [hne]; exact Set.empty_subset _⟩
        obtain ⟨u, v, hu0, huv, hv1, hsub_uv⟩ := hex_uv
        have hΦ_zero_out : ∀ x, x ∉ Set.Icc u v → Φ x = 0 := by
          intro x hx
          have hθ0 : ∀ t, t ∉ Set.Icc u v → θ t = 0 := fun t ht => by
            by_contra hne; exact ht (hsub_uv (subset_tsupport θ hne))
          by_cases hxu : x < u
          · dsimp only [Φ]
            have hcongr : Set.EqOn θ (fun _ => 0) (Set.uIcc 0 x) := by
              intro t ht
              apply hθ0 t
              intro hmem
              rcases le_total 0 x with h0x | h0x
              · rw [Set.uIcc_of_le h0x] at ht; linarith [ht.2, hmem.1]
              · rw [Set.uIcc_of_ge h0x] at ht; linarith [ht.2, hmem.1]
            rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
          · have hxv : v < x := by
              by_contra hle; exact hx ⟨not_lt.mp hxu, not_lt.mp hle⟩
            have hsplit : Φ x = (∫ t in (0 : ℝ)..1, θ t) + ∫ t in (1 : ℝ)..x, θ t :=
              (intervalIntegral.integral_add_adjacent_intervals
                (hθ_cd.continuous.intervalIntegrable 0 1) (hθ_cd.continuous.intervalIntegrable 1 x)).symm
            rw [hsplit, hθ_int0, zero_add]
            have hcongr : Set.EqOn θ (fun _ => 0) (Set.uIcc 1 x) := by
              intro t ht
              apply hθ0 t
              intro hmem
              rcases le_total 1 x with h1x | h1x
              · rw [Set.uIcc_of_le h1x] at ht; linarith [ht.1, hmem.2]
              · rw [Set.uIcc_of_ge h1x] at ht; linarith [ht.1, hmem.2]
            rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
        have hsub_Φ : tsupport Φ ⊆ Set.Icc u v :=
          closure_minimal (fun x hx => by by_contra hnot; exact hx (hΦ_zero_out x hnot)) isClosed_Icc
        exact hsub_Φ.trans fun x hx => ⟨lt_of_lt_of_le hu0 hx.1, lt_of_le_of_lt hx.2 hv1⟩
      have hΦ_supp : HasCompactSupport Φ := by
        have hsub_cl : tsupport Φ ⊆ Set.Icc (0 : ℝ) 1 := hΦ_tsupp.trans Set.Ioo_subset_Icc_self
        exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport Φ) hsub_cl
      have h0 := hh Φ hΦ_cd hΦ_supp hΦ_tsupp
      have h0_rhs : ∫ x, (0 : IntervalL2 0 1) x * Φ x ∂(intervalMeasure 0 1) = 0 := by
        have hz : ∀ᵐ x ∂(intervalMeasure 0 1), (0 : IntervalL2 0 1) x * Φ x = 0 := by
          filter_upwards [Lp.coeFn_zero ℝ 2 (intervalMeasure 0 1)] with x hx
          rw [hx, Pi.zero_apply, zero_mul]
        rw [integral_congr_ae hz, integral_zero]
      rw [h0_rhs, mul_zero] at h0
      have hderiv_Φ : iteratedDeriv (r + 1) Φ = fun x => iteratedDeriv r ψ x - α * iteratedDeriv r η x := by
        ext x
        rw [iteratedDeriv_succ', show deriv Φ = θ from funext fun y => (hΦ_deriv y).deriv]
        have hr_le : (r : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
        have h1 : iteratedDeriv r (fun y => ψ y - α * η y) x =
            iteratedDeriv r ψ x - iteratedDeriv r (fun y => α * η y) x :=
          iteratedDeriv_sub (hψ_cd.contDiffAt.of_le hr_le) ((contDiff_const.mul hη_cd).contDiffAt.of_le hr_le)
        rw [h1, iteratedDeriv_const_mul α (hη_cd.contDiffAt.of_le hr_le)]
      rw [hderiv_Φ] at h0
      have hint_prod : ∀ (g : ℝ → ℝ), Continuous g →
          Integrable (fun x => h x * g x) (intervalMeasure 0 1) := by
        intro g hg
        obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
        refine ((Lp.memLp h).integrable one_le_two).mul_bdd (c := M) hg.aestronglyMeasurable ?_
        rw [show intervalMeasure 0 1 = volume.restrict (Set.Ioo (0 : ℝ) 1) from rfl,
          ae_restrict_iff' measurableSet_Ioo]
        exact Filter.Eventually.of_forall fun x hx => hM x (Set.Ioo_subset_Icc_self hx)
      have hsplit_int : ∫ x, h x * (iteratedDeriv r ψ x - α * iteratedDeriv r η x) ∂(intervalMeasure 0 1) =
          (∫ x, h x * iteratedDeriv r ψ x ∂(intervalMeasure 0 1)) -
          α * (∫ x, h x * iteratedDeriv r η x ∂(intervalMeasure 0 1)) := by
        have hpt : (fun x => h x * (iteratedDeriv r ψ x - α * iteratedDeriv r η x)) =
            fun x => h x * iteratedDeriv r ψ x - α * (h x * iteratedDeriv r η x) := by
          ext x; ring
        rw [hpt, integral_sub (hint_prod _ (contDiff_infty_iteratedDeriv hψ_cd r).continuous)
          ((hint_prod _ (contDiff_infty_iteratedDeriv hη_cd r).continuous).const_mul α),
          integral_const_mul]
      rw [hsplit_int, sub_eq_zero] at h0
      have hrhs_c : ∫ x, (c • polyOf 0) x * ψ x ∂(intervalMeasure 0 1) = c * α := by
        have hcongr : ∫ x, (c • polyOf 0) x * ψ x ∂(intervalMeasure 0 1) =
            ∫ x in Set.Ioo (0 : ℝ) 1, c * ψ x := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c (polyOf 0), toL2_coeFn (continuous_pow 0)] with x hsm hp0
          simp only [Pi.smul_apply, smul_eq_mul] at hsm
          rw [hsm, show polyOf 0 x = x ^ 0 from hp0, pow_zero, mul_one]
        rw [hcongr, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le zero_le_one]
      rw [h0, hrhs_c]
      have hsq : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      dsimp only [c]
      linear_combination -(α * ∫ x, h x * iteratedDeriv r η x ∂(intervalMeasure 0 1)) * hsq
    -- Now `h - c • (J1^r) (polyOf 0)` has zero `r`-th weak derivative, hence lies in `polySubmodule r`!
    have hrem_wd : IsWeakDerivative r (h - c • (J1 ^ r) (polyOf 0)) 0 := by
      have h1 := isWeakDerivative_sub hh_r (isWeakDerivative_smul c (isWeakDerivative_J1_pow r (polyOf 0)))
      simpa [sub_self] using h1
    have hrem_mem : h - c • (J1 ^ r) (polyOf 0) ∈ polySubmodule r := ih _ hrem_wd
    have hsub_le : polySubmodule r ≤ polySubmodule (r + 1) := by
      unfold polySubmodule
      refine Submodule.span_mono ?_
      rintro _ ⟨k, rfl⟩
      exact ⟨⟨k.val, by omega⟩, rfl⟩
    have htop_mem : c • (J1 ^ r) (polyOf 0) ∈ polySubmodule (r + 1) := by
      rw [J1_pow_polyOf_zero r, smul_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨⟨r, by omega⟩, rfl⟩
    have heq : h = (h - c • (J1 ^ r) (polyOf 0)) + c • (J1 ^ r) (polyOf 0) := by abel
    rw [heq]
    exact Submodule.add_mem _ (hsub_le hrem_mem) htop_mem

/-- **Exact Characterization of Weak Derivatives on `(0, 1)`**:
`IsWeakDerivative r f g ↔ ∃ p ∈ polySubmodule r, f = p + (J1 ^ r) g`. -/
lemma isWeakDerivative_iff {r : ℕ} (f g : IntervalL2 0 1) :
    IsWeakDerivative r f g ↔ ∃ p ∈ polySubmodule r, f = p + (J1 ^ r) g := by
  constructor
  · intro hfg
    have hrem : IsWeakDerivative r (f - (J1 ^ r) g) 0 := by
      have h := isWeakDerivative_sub hfg (isWeakDerivative_J1_pow r g)
      simpa [sub_self] using h
    exact ⟨f - (J1 ^ r) g, mem_polySubmodule_of_isWeakDerivative_zero r _ hrem, by abel⟩
  · rintro ⟨p, hp, rfl⟩
    have h := isWeakDerivative_add (isWeakDerivative_of_mem_polySubmodule hp) (isWeakDerivative_J1_pow r g)
    simpa [zero_add] using h

/-! ## Section 5: Compact Self-Adjoint Operator `T r` and Variational Width Bounds -/

private instance instFiniteDimensionalPolySubmodule (r : ℕ) : FiniteDimensional ℝ (polySubmodule r) :=
  (finrank_polySubmodule r).1

private instance instCompleteSpacePolySubmodule (r : ℕ) : CompleteSpace (polySubmodule r) :=
  FiniteDimensional.complete ℝ (polySubmodule r)

/-- Orthogonal projection onto `polySubmodule r`. -/
noncomputable def P_poly (r : ℕ) : IntervalL2 0 1 →L[ℝ] IntervalL2 0 1 :=
  (polySubmodule r).starProjection

/-- Orthogonal projection onto `(polySubmodule r)ᗮ`. -/
noncomputable def P_perp (r : ℕ) : IntervalL2 0 1 →L[ℝ] IntervalL2 0 1 :=
  (polySubmodule r)ᗮ.starProjection

/-- Projected `r`-fold Volterra operator `K r = P_perp r ∘ J1^r`. -/
noncomputable def K_op (r : ℕ) : IntervalL2 0 1 →L[ℝ] IntervalL2 0 1 :=
  (P_perp r).comp (J1 ^ r)

/-- Compact self-adjoint positive operator `T r = (K_op r)† ∘ K_op r`. -/
noncomputable def T_op (r : ℕ) : IntervalL2 0 1 →L[ℝ] IntervalL2 0 1 :=
  (ContinuousLinearMap.adjoint (K_op r)).comp (K_op r)

lemma P_perp_apply_eq_sub (r : ℕ) (v : IntervalL2 0 1) :
    P_perp r v = v - P_poly r v := by
  simp only [P_perp, P_poly, Submodule.starProjection_orthogonal, FunLike.coe_sub,
    Pi.sub_apply, ContinuousLinearMap.id_apply]

lemma K_op_mem_orthogonal (r : ℕ) (g : IntervalL2 0 1) :
    K_op r g ∈ (polySubmodule r)ᗮ :=
  Submodule.starProjection_apply_mem (polySubmodule r)ᗮ ((J1 ^ r) g)

lemma isWeakDerivative_K_op (r : ℕ) (g : IntervalL2 0 1) :
    IsWeakDerivative r (K_op r g) g := by
  rw [isWeakDerivative_iff]
  refine ⟨-(P_poly r ((J1 ^ r) g)), (polySubmodule r).neg_mem
    (Submodule.starProjection_apply_mem (polySubmodule r) _), ?_⟩
  simp only [K_op, ContinuousLinearMap.comp_apply, P_perp_apply_eq_sub]
  abel

lemma J1_pow_adjoint_eq (r : ℕ) :
    ContinuousLinearMap.adjoint (J1 ^ r) = J1Adj ^ r := by
  induction r with
  | zero =>
    change ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ (IntervalL2 0 1)) =
      ContinuousLinearMap.id ℝ (IntervalL2 0 1)
    exact ContinuousLinearMap.adjoint_id
  | succ r ih =>
    rw [pow_succ', pow_succ, show J1 * J1 ^ r = J1.comp (J1 ^ r) from rfl,
      ContinuousLinearMap.adjoint_comp, J1_adjoint_eq, ih]
    rfl

lemma T_op_apply_eq_J1Adj_pow (r : ℕ) (g : IntervalL2 0 1) :
    T_op r g = (J1Adj ^ r) (K_op r g) := by
  have hP_adj : ContinuousLinearMap.adjoint (P_perp r) = P_perp r :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_starProjection (polySubmodule r)ᗮ)
  have hP_fix : P_perp r (K_op r g) = K_op r g :=
    (Submodule.starProjection_eq_self_iff (K := (polySubmodule r)ᗮ)).mpr (K_op_mem_orthogonal r g)
  simp only [T_op, K_op, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
    hP_adj, J1_pow_adjoint_eq]
  rw [show P_perp r (P_perp r ((J1 ^ r) g)) = K_op r g from hP_fix]
  rfl

lemma isCompactOperator_J1_pow {r : ℕ} (hr : 1 ≤ r) :
    IsCompactOperator (J1 ^ r) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [add_comm, pow_succ', show (J1 * J1 ^ m : IntervalL2 0 1 →L[ℝ] IntervalL2 0 1) =
    J1.comp (J1 ^ m) from rfl]
  exact isCompactOperator_J1.comp_clm (J1 ^ m)

lemma isCompactOperator_K_op {r : ℕ} (hr : 1 ≤ r) :
    IsCompactOperator (K_op r) :=
  (isCompactOperator_J1_pow hr).clm_comp (P_perp r)

lemma isCompactOperator_T_op {r : ℕ} (hr : 1 ≤ r) :
    IsCompactOperator (T_op r) :=
  (isCompactOperator_K_op hr).clm_comp (ContinuousLinearMap.adjoint (K_op r))

lemma isSymmetric_T_op (r : ℕ) : (T_op r).toLinearMap.IsSymmetric := by
  intro x y
  simp only [T_op, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

lemma inner_T_op_eq_norm_sq_K_op (r : ℕ) (g : IntervalL2 0 1) :
    @inner ℝ _ _ g (T_op r g) = ‖K_op r g‖ ^ 2 := by
  simp only [T_op, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]

lemma inner_K_op_eq_inner_T_op (r : ℕ) (x y : IntervalL2 0 1) :
    @inner ℝ _ _ (K_op r x) (K_op r y) = @inner ℝ _ _ x (T_op r y) := by
  simp only [T_op, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- Eigenspace of `T_op r` for eigenvalue `(w ^ (2 * r))⁻¹`. -/
noncomputable abbrev eigSp (r : ℕ) (w : ℝ) : Submodule ℝ (IntervalL2 0 1) :=
  Module.End.eigenspace (T_op r).toLinearMap ((w ^ (2 * r))⁻¹)

/-- Finite sum of eigenspaces of `T_op r` over `w ∈ S`. -/
noncomputable def eigSpan (r : ℕ) (S : Finset ℝ) : Submodule ℝ (IntervalL2 0 1) :=
  ⨆ w ∈ S, eigSp r w

private lemma mem_eigSp_iff (r : ℕ) (w : ℝ) (g : IntervalL2 0 1) :
    g ∈ eigSp r w ↔ T_op r g = ((w ^ (2 * r))⁻¹) • g :=
  Module.End.mem_eigenspace_iff

private lemma eigSp_orthogonal {r : ℕ} (hr : 1 ≤ r) {w₁ w₂ : ℝ} (h1 : 0 < w₁) (h2 : 0 < w₂)
    (hne : w₁ ≠ w₂) {x y : IntervalL2 0 1} (hx : x ∈ eigSp r w₁) (hy : y ∈ eigSp r w₂) :
    @inner ℝ _ _ x y = 0 := by
  have hx' : T_op r x = ((w₁ ^ (2 * r))⁻¹) • x := (mem_eigSp_iff r w₁ x).mp hx
  have hy' : T_op r y = ((w₂ ^ (2 * r))⁻¹) • y := (mem_eigSp_iff r w₂ y).mp hy
  have hsym : @inner ℝ _ _ (T_op r x) y = @inner ℝ _ _ x (T_op r y) := isSymmetric_T_op r x y
  rw [hx', hy', real_inner_smul_left, real_inner_smul_right] at hsym
  have hμne : (w₁ ^ (2 * r))⁻¹ ≠ (w₂ ^ (2 * r))⁻¹ := by
    intro heq
    have hpow : w₁ ^ (2 * r) = w₂ ^ (2 * r) := inv_injective heq
    exact hne ((pow_left_inj₀ h1.le h2.le (by omega)).mp hpow)
  have hdiff : ((w₁ ^ (2 * r))⁻¹ - (w₂ ^ (2 * r))⁻¹) * @inner ℝ _ _ x y = 0 := by linarith
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hμne)

private lemma inner_eigSp_eigSpan_eq_zero {r : ℕ} (hr : 1 ≤ r) {S : Finset ℝ}
    (hS : ∀ w ∈ S, 0 < w) {w : ℝ} (hw : 0 < w) (hnot : w ∉ S)
    {x y : IntervalL2 0 1} (hx : x ∈ eigSp r w) (hy : y ∈ eigSpan r S) :
    @inner ℝ _ _ x y = 0 := by
  classical
  induction S using Finset.induction_on generalizing y with
  | empty =>
    have hy0 : y = 0 := by simpa [eigSpan] using hy
    rw [hy0, inner_zero_right]
  | insert a S' ha ih =>
    have hspan_eq : eigSpan r (insert a S') = eigSp r a ⊔ eigSpan r S' := by
      unfold eigSpan
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    rw [hspan_eq, Submodule.mem_sup] at hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hy
    have hne : w ≠ a := fun heq => hnot (heq ▸ Finset.mem_insert_self a S')
    have hnot' : w ∉ S' := fun hm => hnot (Finset.mem_insert_of_mem hm)
    have h1 : @inner ℝ _ _ x y₁ = 0 :=
      eigSp_orthogonal hr hw (hS a (Finset.mem_insert_self a S')) hne hx hy₁
    have h2 : @inner ℝ _ _ x y₂ = 0 :=
      ih (fun u hu => hS u (Finset.mem_insert_of_mem hu)) hnot' hy₂
    rw [inner_add_right, h1, h2, add_zero]

private lemma eigSpan_props {r : ℕ} (hr : 1 ≤ r) {Ω : ℝ} (_hΩ : 0 < Ω) (S : Finset ℝ)
    (hS : ∀ w ∈ S, 0 < w ∧ w < Ω) :
    FiniteDimensional ℝ (eigSpan r S) ∧
    Module.finrank ℝ (eigSpan r S) = ∑ w ∈ S, Module.finrank ℝ (eigSp r w) ∧
    (∀ g ∈ eigSpan r S, T_op r g ∈ eigSpan r S) ∧
    (∀ g ∈ eigSpan r S, ‖g‖ ^ 2 ≤ Ω ^ (2 * r) * ‖K_op r g‖ ^ 2) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hbot : eigSpan r ∅ = ⊥ := by simp [eigSpan]
    rw [hbot]
    refine ⟨inferInstance, by simp, fun g hg => ?_, fun g hg => ?_⟩
    · have hg0 : g = 0 := by simpa using hg
      simp [hg0]
    · have hg0 : g = 0 := by simpa using hg
      simp [hg0]
  | insert a S' ha ih =>
    have hS' : ∀ w ∈ S', 0 < w ∧ w < Ω := fun w hw => hS w (Finset.mem_insert_of_mem hw)
    have ha_bounds : 0 < a ∧ a < Ω := hS a (Finset.mem_insert_self a S')
    obtain ⟨hfd', hdim', hinv', henergy'⟩ := ih hS'
    have hfd_a : FiniteDimensional ℝ (eigSp r a) :=
      ContinuousLinearMap.finite_dimensional_eigenspace (isCompactOperator_T_op hr) _
        (inv_ne_zero (pow_ne_zero _ ha_bounds.1.ne'))
    have hspan_eq : eigSpan r (insert a S') = eigSp r a ⊔ eigSpan r S' := by
      unfold eigSpan
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    have hdisj : eigSp r a ⊓ eigSpan r S' = ⊥ := by
      rw [eq_bot_iff]
      rintro g ⟨hg1, hg2⟩
      have h0 : @inner ℝ _ _ g g = 0 :=
        inner_eigSp_eigSpan_eq_zero hr (fun u hu => (hS' u hu).1) ha_bounds.1 ha hg1 hg2
      exact inner_self_eq_zero.mp h0
    have hfd : FiniteDimensional ℝ (eigSpan r (insert a S')) := by
      rw [hspan_eq]; exact inferInstance
    have hdim : Module.finrank ℝ (eigSpan r (insert a S')) =
        ∑ w ∈ insert a S', Module.finrank ℝ (eigSp r w) := by
      rw [hspan_eq, Finset.sum_insert ha, ← hdim']
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (eigSp r a) (eigSpan r S')
      rw [hdisj, finrank_bot, add_zero] at hadd
      exact hadd
    have hinv : ∀ g ∈ eigSpan r (insert a S'), T_op r g ∈ eigSpan r (insert a S') := by
      intro g hg
      rw [hspan_eq, Submodule.mem_sup] at hg ⊢
      obtain ⟨x, hx, y, hy, rfl⟩ := hg
      refine ⟨T_op r x, ?_, T_op r y, hinv' y hy, ((T_op r).map_add x y).symm⟩
      rw [(mem_eigSp_iff r a x).mp hx]
      exact (eigSp r a).smul_mem _ hx
    have henergy : ∀ g ∈ eigSpan r (insert a S'), ‖g‖ ^ 2 ≤ Ω ^ (2 * r) * ‖K_op r g‖ ^ 2 := by
      intro g hg
      rw [hspan_eq, Submodule.mem_sup] at hg
      obtain ⟨x, hx, y, hy, rfl⟩ := hg
      have hxy : @inner ℝ _ _ x y = 0 :=
        inner_eigSp_eigSpan_eq_zero hr (fun u hu => (hS' u hu).1) ha_bounds.1 ha hx hy
      have hKxy : @inner ℝ _ _ (K_op r x) (K_op r y) = 0 := by
        rw [inner_K_op_eq_inner_T_op]
        exact inner_eigSp_eigSpan_eq_zero hr (fun u hu => (hS' u hu).1) ha_bounds.1 ha hx (hinv' y hy)
      have hnorm_add : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
        rw [norm_add_sq_real, hxy]; ring
      have hKnorm_add : ‖K_op r (x + y)‖ ^ 2 = ‖K_op r x‖ ^ 2 + ‖K_op r y‖ ^ 2 := by
        rw [(K_op r).map_add, norm_add_sq_real, hKxy]; ring
      have hx_energy : ‖x‖ ^ 2 ≤ Ω ^ (2 * r) * ‖K_op r x‖ ^ 2 := by
        have hKx : ‖K_op r x‖ ^ 2 = (a ^ (2 * r))⁻¹ * ‖x‖ ^ 2 := by
          rw [← inner_T_op_eq_norm_sq_K_op, (mem_eigSp_iff r a x).mp hx,
            real_inner_smul_right, real_inner_self_eq_norm_sq]
        have ha_pow_pos : 0 < a ^ (2 * r) := pow_pos ha_bounds.1 _
        have hx_eq : ‖x‖ ^ 2 = a ^ (2 * r) * ‖K_op r x‖ ^ 2 := by
          rw [hKx, ← mul_assoc, mul_inv_cancel₀ ha_pow_pos.ne', one_mul]
        rw [hx_eq]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ ha_bounds.1.le ha_bounds.2.le _) (sq_nonneg _)
      have hy_energy : ‖y‖ ^ 2 ≤ Ω ^ (2 * r) * ‖K_op r y‖ ^ 2 := henergy' y hy
      rw [hnorm_add, hKnorm_add, mul_add]
      linarith
    exact ⟨hfd, hdim, hinv, henergy⟩

private lemma width_set_nonempty {r n : ℕ} (hrn : r ≤ n) :
    {C : ℝ | 0 ≤ C ∧ ∃ V : Submodule ℝ (IntervalL2 0 1),
      FiniteDimensional ℝ V ∧ Module.finrank ℝ V = n ∧
      ∀ f g : IntervalL2 0 1, IsWeakDerivative r f g →
        Metric.infDist f (V : Set (IntervalL2 0 1)) ≤ C * ‖g‖}.Nonempty := by
  have hdim_le : Module.finrank ℝ (polySubmodule r) ≤ n := by
    rw [(finrank_polySubmodule r).2]; exact hrn
  obtain ⟨V, hpolyV, hVfd, hVdim⟩ :=
    exists_sup_submodule_finrank_eq (finrank_polySubmodule r).1 hdim_le
  refine ⟨‖J1 ^ r‖, norm_nonneg _, V, hVfd, hVdim, fun f g hfg => ?_⟩
  obtain ⟨p, hp, rfl⟩ := (isWeakDerivative_iff f g).mp hfg
  calc Metric.infDist (p + (J1 ^ r) g) (V : Set (IntervalL2 0 1))
      ≤ dist (p + (J1 ^ r) g) p := Metric.infDist_le_dist_of_mem (hpolyV hp)
    _ = ‖(J1 ^ r) g‖ := by rw [dist_eq_norm, add_sub_cancel_left]
    _ ≤ ‖J1 ^ r‖ * ‖g‖ := ContinuousLinearMap.le_opNorm (J1 ^ r) g

/-- **Variational Lower Bound on `width 0 1 r n`**:
If `r + ∑ w ∈ S, finrank (eigSp r w) ≥ n + 1` for a finite set `S ⊆ (0, Ω)`, then
`width 0 1 r n ≥ (Ω ^ r)⁻¹`. -/
lemma width_zero_one_ge_of_eigSp_sum_ge {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {Ω : ℝ} (hΩ : 0 < Ω) (S : Finset ℝ) (hS : ∀ w ∈ S, 0 < w ∧ w < Ω)
    (hcount : n + 1 ≤ r + ∑ w ∈ S, Module.finrank ℝ (eigSp r w)) :
    (Ω ^ r)⁻¹ ≤ OMA.S_arxiv_1909_13736.width 0 1 r n := by
  obtain ⟨hWfd, hWdim, _, hWenergy⟩ := eigSpan_props hr hΩ S hS
  let W := eigSpan r S
  let U : Submodule ℝ (IntervalL2 0 1) := polySubmodule r ⊔ W.map (K_op r).toLinearMap
  have hK_inj : Function.Injective ((K_op r).toLinearMap.comp W.subtype) := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have h0 : ‖(g : IntervalL2 0 1)‖ ^ 2 ≤ Ω ^ (2 * r) * ‖K_op r g‖ ^ 2 := hWenergy g.1 g.2
    have hKg0 : K_op r g = 0 := hg
    rw [hKg0, norm_zero, zero_pow two_ne_zero, mul_zero] at h0
    have hgn : ‖(g : IntervalL2 0 1)‖ = 0 := by nlinarith [norm_nonneg (g : IntervalL2 0 1)]
    exact Subtype.ext (norm_eq_zero.mp hgn)
  have hmap_eq : W.map (K_op r).toLinearMap = LinearMap.range ((K_op r).toLinearMap.comp W.subtype) := by
    ext x; simp [Submodule.mem_map, LinearMap.mem_range]
  have hdim_KW : Module.finrank ℝ (W.map (K_op r).toLinearMap) = Module.finrank ℝ W := by
    rw [hmap_eq]
    exact LinearMap.finrank_range_of_inj hK_inj
  have hdisj : polySubmodule r ⊓ W.map (K_op r).toLinearMap = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx_poly, g, _, rfl⟩
    have horth := K_op_mem_orthogonal r g
    have h0 : @inner ℝ _ _ (K_op r g) (K_op r g) = 0 := (Submodule.mem_orthogonal _ _).mp horth _ hx_poly
    exact inner_self_eq_zero.mp h0
  have hUfd : FiniteDimensional ℝ U := inferInstance
  have hUdim : Module.finrank ℝ U = r + ∑ w ∈ S, Module.finrank ℝ (eigSp r w) := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (polySubmodule r) (W.map (K_op r).toLinearMap)
    rw [hdisj, finrank_bot, add_zero, (finrank_polySubmodule r).2, hdim_KW, hWdim] at hadd
    exact hadd
  unfold OMA.S_arxiv_1909_13736.width
  refine le_csInf (width_set_nonempty hrn) ?_
  rintro C ⟨hC0, V, hVfd, hVdim, hVC⟩
  have : FiniteDimensional ℝ V := hVfd
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  let φ : U →ₗ[ℝ] V := V.orthogonalProjectionOnto.toLinearMap.comp U.subtype
  have hnot_inj : ¬ Function.Injective φ := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨u, hφu, hu_ne⟩ := hnot_inj
  let f : IntervalL2 0 1 := u.1
  have hf_ne : f ≠ 0 := fun h0 => hu_ne (Subtype.ext h0)
  have hf_perp : f ∈ Vᗮ := by
    have hproj0 : V.starProjection f = 0 := by
      have : (V.orthogonalProjectionOnto f : IntervalL2 0 1) = 0 := by
        simpa [φ, f] using congrArg Subtype.val hφu
      rw [Submodule.starProjection_apply]
      exact this
    have hmem := Submodule.sub_starProjection_mem_orthogonal (K := V) f
    rwa [hproj0, sub_zero] at hmem
  have hinfDist_ge : ‖f‖ ≤ Metric.infDist f (V : Set (IntervalL2 0 1)) := by
    refine (Metric.le_infDist ⟨0, V.zero_mem⟩).mpr fun v hv => ?_
    have hfv : @inner ℝ _ _ f v = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hf_perp v hv
    have hsq : ‖f‖ ^ 2 ≤ ‖f - v‖ ^ 2 := by
      rw [norm_sub_sq_real, hfv]; nlinarith [sq_nonneg ‖v‖]
    rw [dist_eq_norm]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hfU : f ∈ U := u.2
  rw [Submodule.mem_sup] at hfU
  obtain ⟨p, hp, _, ⟨g, hgW, rfl⟩, hfeq⟩ := hfU
  rw [← hfeq] at hf_ne hinfDist_ge
  have hwd : IsWeakDerivative r (p + K_op r g) g := by
    have h1 := isWeakDerivative_add (isWeakDerivative_of_mem_polySubmodule hp) (isWeakDerivative_K_op r g)
    simpa [zero_add] using h1
  have hCbound : ‖p + K_op r g‖ ≤ C * ‖g‖ := hinfDist_ge.trans (hVC _ _ hwd)
  have hpK : @inner ℝ _ _ p (K_op r g) = 0 :=
    (Submodule.mem_orthogonal _ _).mp (K_op_mem_orthogonal r g) p hp
  have hK_le_f : ‖K_op r g‖ ^ 2 ≤ ‖p + K_op r g‖ ^ 2 := by
    rw [norm_add_sq_real, hpK]; nlinarith [sq_nonneg ‖p‖]
  have hg_sq : ‖g‖ ^ 2 ≤ (Ω ^ r * ‖p + K_op r g‖) ^ 2 := by
    calc ‖g‖ ^ 2 ≤ Ω ^ (2 * r) * ‖K_op r g‖ ^ 2 := hWenergy g hgW
      _ ≤ Ω ^ (2 * r) * ‖p + K_op r g‖ ^ 2 := mul_le_mul_of_nonneg_left hK_le_f (pow_nonneg hΩ.le _)
      _ = (Ω ^ r * ‖p + K_op r g‖) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm r 2]
  have hg_le : ‖g‖ ≤ Ω ^ r * ‖p + K_op r g‖ :=
    le_of_sq_le_sq hg_sq (mul_nonneg (pow_nonneg hΩ.le _) (norm_nonneg _))
  have hf_pos : 0 < ‖p + K_op r g‖ := norm_pos_iff.mpr hf_ne
  have hg_pos : 0 < ‖g‖ := by
    by_contra hle
    have hg0 : ‖g‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg g)
    rw [hg0, mul_zero] at hCbound
    linarith
  have hmul : 1 * ‖g‖ ≤ (Ω ^ r * C) * ‖g‖ := by
    calc 1 * ‖g‖ = ‖g‖ := one_mul _
      _ ≤ Ω ^ r * ‖p + K_op r g‖ := hg_le
      _ ≤ Ω ^ r * (C * ‖g‖) := mul_le_mul_of_nonneg_left hCbound (pow_nonneg hΩ.le _)
      _ = (Ω ^ r * C) * ‖g‖ := by ring
  have h1le : 1 ≤ Ω ^ r * C := le_of_mul_le_mul_right hmul hg_pos
  have hΩr_pos : 0 < Ω ^ r := pow_pos hΩ r
  exact (inv_le_iff_one_le_mul₀' hΩr_pos).mpr h1le

/-- **Variational Upper Bound on `width 0 1 r n`**:
If `S ⊆ (0, Ω)` is a finite set containing every `w ∈ (0, Ω)` with `eigSp r w ≠ ⊥`,
and `r + ∑ w ∈ S, finrank (eigSp r w) ≤ n`, then `width 0 1 r n ≤ (Ω ^ r)⁻¹`. -/
lemma width_zero_one_le_of_eigSp_sum_le {r n : ℕ} (hr : 1 ≤ r)
    {Ω : ℝ} (hΩ : 0 < Ω) (S : Finset ℝ) (hS : ∀ w ∈ S, 0 < w ∧ w < Ω)
    (hS_all : ∀ w : ℝ, 0 < w → w < Ω → eigSp r w ≠ ⊥ → w ∈ S)
    (hcount : r + ∑ w ∈ S, Module.finrank ℝ (eigSp r w) ≤ n) :
    OMA.S_arxiv_1909_13736.width 0 1 r n ≤ (Ω ^ r)⁻¹ := by
  obtain ⟨hWfd, hWdim, hWinv, _⟩ := eigSpan_props hr hΩ S hS
  let W := eigSpan r S
  have : FiniteDimensional ℝ W := hWfd
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  let V₀ : Submodule ℝ (IntervalL2 0 1) := polySubmodule r ⊔ W.map (K_op r).toLinearMap
  have hV₀fd : FiniteDimensional ℝ V₀ := inferInstance
  have hV₀dim : Module.finrank ℝ V₀ ≤ n := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (polySubmodule r) (W.map (K_op r).toLinearMap)
    have h2 : Module.finrank ℝ (W.map (K_op r).toLinearMap) ≤ Module.finrank ℝ W := by
      have hmap_eq : W.map (K_op r).toLinearMap = LinearMap.range ((K_op r).toLinearMap.comp W.subtype) := by
        ext x; simp [Submodule.mem_map, LinearMap.mem_range]
      rw [hmap_eq]
      exact LinearMap.finrank_range_le _
    rw [(finrank_polySubmodule r).2] at h1
    dsimp only [V₀]
    have hWdim' : Module.finrank ℝ W = ∑ w ∈ S, Module.finrank ℝ (eigSp r w) := hWdim
    omega
  obtain ⟨V, hV₀V, hVfd, hVdim⟩ := exists_sup_submodule_finrank_eq hV₀fd hV₀dim
  have hinv_perp : ∀ y ∈ Wᗮ, T_op r y ∈ Wᗮ := by
    intro y hy x hx
    rw [real_inner_comm]
    have hsym : @inner ℝ _ _ (T_op r y) x = @inner ℝ _ _ y (T_op r x) := isSymmetric_T_op r y x
    rw [hsym, real_inner_comm]
    exact (Submodule.mem_orthogonal W y).mp hy (T_op r x) (hWinv x hx)
  let S_op : Wᗮ →L[ℝ] Wᗮ := (T_op r).restrict hinv_perp
  have hS_compact : IsCompactOperator S_op := (isCompactOperator_T_op hr).restrict' hinv_perp
  have hS_symm : S_op.toLinearMap.IsSymmetric := (isSymmetric_T_op r).restrict_invariant hinv_perp
  have : CompleteSpace Wᗮ := (Submodule.isClosed_orthogonal W).completeSpace_coe
  have hS_norm_le : ‖S_op‖ ≤ (Ω ^ (2 * r))⁻¹ := by
    have hrad : spectralRadius ℝ S_op = (‖S_op‖₊ : ENNReal) :=
      S_op.spectralRadius_eq_nnnorm hS_symm.isSelfAdjoint
    have hle_enn : (‖S_op‖₊ : ENNReal) ≤ ENNReal.ofReal ((Ω ^ (2 * r))⁻¹) := by
      rw [← hrad, spectralRadius]
      refine iSup₂_le fun μ hμ_spec => ?_
      by_cases hμ0 : μ = 0
      · simp [hμ0]
      · have heig : Module.End.HasEigenvalue S_op.toLinearMap μ :=
          (hS_compact.hasEigenvalue_iff_mem_spectrum hμ0).mpr hμ_spec
        have hμ_nn : 0 ≤ μ := by
          refine eigenvalue_nonneg_of_nonneg heig fun v => ?_
          change 0 ≤ @inner ℝ _ _ (v : IntervalL2 0 1) (T_op r v)
          rw [inner_T_op_eq_norm_sq_K_op]
          exact sq_nonneg _
        have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nn (Ne.symm hμ0)
        have hμ_le : μ ≤ (Ω ^ (2 * r))⁻¹ := by
          by_contra hgt
          push Not at hgt
          let w : ℝ := μ ^ (-(1 : ℝ) / (2 * r))
          have hw_pos : 0 < w := Real.rpow_pos_of_pos hμ_pos _
          have h2r_ne : ((2 * r : ℕ) : ℝ) ≠ 0 := by positivity
          have hw_pow : w ^ (2 * r) = μ⁻¹ := by
            dsimp only [w]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hμ_pos.le]
            have hexp : -(1 : ℝ) / (2 * r) * (2 * r : ℕ) = -1 := by
              push_cast; field_simp
            rw [hexp, Real.rpow_neg_one]
          have hw_inv : (w ^ (2 * r))⁻¹ = μ := by rw [hw_pow, inv_inv]
          have hw_lt : w < Ω := by
            have hpow_lt : w ^ (2 * r) < Ω ^ (2 * r) := by
              rw [hw_pow]
              have hΩ2r_pos : 0 < Ω ^ (2 * r) := pow_pos hΩ _
              exact (inv_lt_iff_one_lt_mul₀ hμ_pos).mpr
                (by have := (inv_lt_iff_one_lt_mul₀ hΩ2r_pos).mp hgt; linarith)
            by_contra hge
            push Not at hge
            exact not_lt_of_ge (pow_le_pow_left₀ hΩ.le hge (2 * r)) hpow_lt
          obtain ⟨v, hv_eig, hv_ne⟩ := heig.exists_hasEigenvector
          rw [Module.End.mem_genEigenspace_one] at hv_eig
          have hv_mem_eig : (v : IntervalL2 0 1) ∈ eigSp r w := by
            rw [mem_eigSp_iff, hw_inv]
            exact congrArg Subtype.val hv_eig
          have hv_val_ne : (v : IntervalL2 0 1) ≠ 0 := fun h0 => hv_ne (Subtype.ext h0)
          have heig_ne_bot : eigSp r w ≠ ⊥ := fun hbot => hv_val_ne (by simpa [hbot] using hv_mem_eig)
          have hw_mem : w ∈ S := hS_all w hw_pos hw_lt heig_ne_bot
          have hv_mem_W : (v : IntervalL2 0 1) ∈ W :=
            Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem hw_mem hv_mem_eig)
          have h0 : @inner ℝ _ _ (v : IntervalL2 0 1) (v : IntervalL2 0 1) = 0 :=
            (Submodule.mem_orthogonal W v.1).mp v.2 v.1 hv_mem_W
          exact hv_val_ne (inner_self_eq_zero.mp h0)
        rw [show (‖μ‖₊ : ENNReal) = ENNReal.ofReal ‖μ‖ from
          (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg μ)).symm]
        exact ENNReal.ofReal_le_ofReal (by rwa [Real.norm_eq_abs, abs_of_nonneg hμ_nn])
    have hcoe : (‖S_op‖₊ : ENNReal) = ENNReal.ofReal ‖S_op‖ :=
      (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg S_op)).symm
    rw [hcoe] at hle_enn
    exact (ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr (pow_nonneg hΩ.le _))).mp hle_enn
  unfold OMA.S_arxiv_1909_13736.width
  have hbdd : BddBelow {C : ℝ | 0 ≤ C ∧ ∃ V : Submodule ℝ (IntervalL2 0 1),
      FiniteDimensional ℝ V ∧ Module.finrank ℝ V = n ∧
      ∀ f g : IntervalL2 0 1, IsWeakDerivative r f g →
        Metric.infDist f (V : Set (IntervalL2 0 1)) ≤ C * ‖g‖} :=
    ⟨0, fun C hC => hC.1⟩
  refine csInf_le hbdd ⟨inv_nonneg.mpr (pow_nonneg hΩ.le r), V, hVfd, hVdim, fun f g hfg => ?_⟩
  obtain ⟨p, hp, rfl⟩ := (isWeakDerivative_iff f g).mp hfg
  obtain ⟨gW, hgW, gP, hgP, hg_eq⟩ := Submodule.exists_add_mem_mem_orthogonal (K := W) g
  let v : IntervalL2 0 1 := p + P_poly r ((J1 ^ r) g) + K_op r gW
  have hv_mem : v ∈ V := by
    refine hV₀V ?_
    rw [Submodule.mem_sup]
    refine ⟨p + P_poly r ((J1 ^ r) g),
      (polySubmodule r).add_mem hp (Submodule.starProjection_apply_mem (polySubmodule r) _),
      K_op r gW, ⟨gW, hgW, rfl⟩, rfl⟩
  have hdiff : (p + (J1 ^ r) g) - v = K_op r gP := by
    dsimp only [v]
    have hK_eq : K_op r g = (J1 ^ r) g - P_poly r ((J1 ^ r) g) := by
      simp only [K_op, ContinuousLinearMap.comp_apply, P_perp_apply_eq_sub]
    have hK_add : K_op r g = K_op r gW + K_op r gP := by rw [hg_eq, (K_op r).map_add]
    calc (p + (J1 ^ r) g) - (p + P_poly r ((J1 ^ r) g) + K_op r gW)
        = ((J1 ^ r) g - P_poly r ((J1 ^ r) g)) - K_op r gW := by abel
      _ = K_op r g - K_op r gW := by rw [← hK_eq]
      _ = K_op r gP := by rw [hK_add]; abel
  have hinf_le : Metric.infDist (p + (J1 ^ r) g) (V : Set (IntervalL2 0 1)) ≤ ‖K_op r gP‖ := by
    calc Metric.infDist (p + (J1 ^ r) g) (V : Set (IntervalL2 0 1))
        ≤ dist (p + (J1 ^ r) g) v := Metric.infDist_le_dist_of_mem hv_mem
      _ = ‖(p + (J1 ^ r) g) - v‖ := dist_eq_norm _ _
      _ = ‖K_op r gP‖ := by rw [hdiff]
  have hgP_le_g : ‖gP‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    have horth : @inner ℝ _ _ gW gP = 0 := (Submodule.mem_orthogonal W gP).mp hgP gW hgW
    rw [hg_eq, norm_add_sq_real, horth]
    nlinarith [sq_nonneg ‖gW‖]
  have hK_sq : ‖K_op r gP‖ ^ 2 ≤ ((Ω ^ r)⁻¹ * ‖g‖) ^ 2 := by
    let gP_sub : Wᗮ := ⟨gP, hgP⟩
    have h1 : ‖K_op r gP‖ ^ 2 = @inner ℝ _ _ gP_sub (S_op gP_sub) := by
      change ‖K_op r gP‖ ^ 2 = @inner ℝ _ _ gP (T_op r gP)
      exact (inner_T_op_eq_norm_sq_K_op r gP).symm
    have h2 : @inner ℝ _ _ gP_sub (S_op gP_sub) ≤ ‖gP_sub‖ * ‖S_op gP_sub‖ :=
      real_inner_le_norm gP_sub (S_op gP_sub)
    have h3 : ‖S_op gP_sub‖ ≤ ‖S_op‖ * ‖gP_sub‖ := S_op.le_opNorm gP_sub
    have h4 : ‖gP_sub‖ = ‖gP‖ := rfl
    calc ‖K_op r gP‖ ^ 2 = @inner ℝ _ _ gP_sub (S_op gP_sub) := h1
      _ ≤ ‖gP_sub‖ * ‖S_op gP_sub‖ := h2
      _ ≤ ‖gP_sub‖ * (‖S_op‖ * ‖gP_sub‖) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = ‖S_op‖ * ‖gP‖ ^ 2 := by rw [h4]; ring
      _ ≤ (Ω ^ (2 * r))⁻¹ * ‖g‖ ^ 2 :=
          mul_le_mul hS_norm_le hgP_le_g (sq_nonneg _) (inv_nonneg.mpr (pow_nonneg hΩ.le _))
      _ = ((Ω ^ r)⁻¹ * ‖g‖) ^ 2 := by rw [mul_pow, inv_pow, ← pow_mul, mul_comm r 2]
  have hK_le : ‖K_op r gP‖ ≤ (Ω ^ r)⁻¹ * ‖g‖ :=
    le_of_sq_le_sq hK_sq (mul_nonneg (inv_nonneg.mpr (pow_nonneg hΩ.le r)) (norm_nonneg g))
  exact hinf_le.trans hK_le

/-! ## Section 6: ODE Factorization and Exact Eigenspace Dimension Equality -/

/-! ### 6A. Conjugation Symmetry and Real Form of `ker (Nmat r w)` -/

private def conjIdx (r : ℕ) (j : Fin (2 * r)) : Fin (2 * r) :=
  if h : j.val ≤ r then ⟨r - j.val, by omega⟩ else ⟨3 * r - j.val, by omega⟩

private lemma conjIdx_invol (r : ℕ) (j : Fin (2 * r)) : conjIdx r (conjIdx r j) = j := by
  by_cases h1 : j.val ≤ r
  · have h2 : r - j.val ≤ r := by omega
    ext
    simp only [conjIdx, h1, ↓reduceDIte, h2]
    omega
  · have h2 : ¬ (3 * r - j.val ≤ r) := by omega
    ext
    simp only [conjIdx, h1, ↓reduceDIte, h2]
    omega

private def conjEquiv (r : ℕ) : Fin (2 * r) ≃ Fin (2 * r) :=
  ⟨conjIdx r, conjIdx r, conjIdx_invol r, conjIdx_invol r⟩

private lemma zeta_conjIdx {r : ℕ} (hr : 1 ≤ r) (j : Fin (2 * r)) :
    zeta r (conjIdx r j).val = star (zeta r j.val) := by
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold zeta
  rw [Complex.star_def, ← Complex.exp_conj]
  have hconj_arg :
      (starRingEnd ℂ) (I * (Real.pi : ℂ) * ((r : ℂ) + 2 * (j.val : ℂ)) / (2 * (r : ℂ))) =
        -(I * (Real.pi : ℂ) * ((r : ℂ) + 2 * (j.val : ℂ)) / (2 * (r : ℂ))) := by
    simp only [map_div₀, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat]
    ring
  rw [hconj_arg]
  have hsum_nat : j.val + (conjIdx r j).val = r ∨ j.val + (conjIdx r j).val = 3 * r := by
    unfold conjIdx
    split_ifs with h
    · left; dsimp only; omega
    · right; dsimp only; omega
  have hsum_val : (j.val : ℂ) + ((conjIdx r j).val : ℂ) = (r : ℂ) ∨
      (j.val : ℂ) + ((conjIdx r j).val : ℂ) = 3 * (r : ℂ) := by
    rcases hsum_nat with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  rcases hsum_val with hsum | hsum
  · have harg : I * (Real.pi : ℂ) * ((r : ℂ) + 2 * ((conjIdx r j).val : ℂ)) / (2 * (r : ℂ)) =
        -(I * (Real.pi : ℂ) * ((r : ℂ) + 2 * (j.val : ℂ)) / (2 * (r : ℂ))) +
        (2 * (Real.pi : ℂ) * I) := by
      have hk : ((conjIdx r j).val : ℂ) = (r : ℂ) - (j.val : ℂ) := by linear_combination hsum
      rw [hk]; field_simp [hr0]; ring
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · have harg : I * (Real.pi : ℂ) * ((r : ℂ) + 2 * ((conjIdx r j).val : ℂ)) / (2 * (r : ℂ)) =
        -(I * (Real.pi : ℂ) * ((r : ℂ) + 2 * (j.val : ℂ)) / (2 * (r : ℂ))) +
        (2 : ℕ) * (2 * (Real.pi : ℂ) * I) := by
      have hk : ((conjIdx r j).val : ℂ) = 3 * (r : ℂ) - (j.val : ℂ) := by linear_combination hsum
      rw [hk]; push_cast; field_simp [hr0]; ring
    rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private def J_conj (r : ℕ) (c : Fin (2 * r) → ℂ) : Fin (2 * r) → ℂ :=
  fun j => star (c (conjIdx r j))

private lemma J_conj_invol (r : ℕ) (c : Fin (2 * r) → ℂ) :
    J_conj r (J_conj r c) = c := by
  ext j
  simp [J_conj, conjIdx_invol]

private lemma J_conj_add (r : ℕ) (c₁ c₂ : Fin (2 * r) → ℂ) :
    J_conj r (c₁ + c₂) = J_conj r c₁ + J_conj r c₂ := by
  ext j; simp [J_conj]

private lemma J_conj_sub (r : ℕ) (c₁ c₂ : Fin (2 * r) → ℂ) :
    J_conj r (c₁ - c₂) = J_conj r c₁ - J_conj r c₂ := by
  ext j; simp [J_conj]

private lemma J_conj_smul (r : ℕ) (a : ℂ) (c : Fin (2 * r) → ℂ) :
    J_conj r (a • c) = star a • J_conj r c := by
  ext j; simp [J_conj]

private lemma expSumDeriv_J_conj {r : ℕ} (hr : 1 ≤ r) (w : ℝ) (c : Fin (2 * r) → ℂ)
    (k : ℕ) (x : ℝ) :
    expSumDeriv r (w : ℂ) (J_conj r c) k x = star (expSumDeriv r (w : ℂ) c k x) := by
  unfold expSumDeriv
  rw [star_sum]
  conv_lhs => rw [← Equiv.sum_comp (conjEquiv r)]
  refine Finset.sum_congr rfl fun j _ => ?_
  change star (c (conjIdx r (conjIdx r j))) * ((w : ℂ) * zeta r (conjIdx r j).val) ^ k *
      Complex.exp ((w : ℂ) * zeta r (conjIdx r j).val * (x : ℂ)) = _
  rw [conjIdx_invol, zeta_conjIdx hr j]
  simp only [Complex.star_def, map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj]

private lemma Nmat_mulVec_J_conj {r : ℕ} (hr : 1 ≤ r) (w : ℝ) (c : Fin (2 * r) → ℂ)
    (i : Fin (2 * r)) :
    (Nmat r (w : ℂ) *ᵥ J_conj r c) i = star ((Nmat r (w : ℂ) *ᵥ c) i) := by
  simp only [Matrix.mulVec, dotProduct, star_sum]
  conv_lhs => rw [← Equiv.sum_comp (conjEquiv r)]
  refine Finset.sum_congr rfl fun j _ => ?_
  change Nmat r (w : ℂ) i (conjIdx r j) * star (c (conjIdx r (conjIdx r j))) =
    star (Nmat r (w : ℂ) i j * c j)
  rw [conjIdx_invol]
  unfold Nmat
  split_ifs with h
  · rw [zeta_conjIdx hr j]
    simp only [Complex.star_def, map_mul, map_pow]
  · rw [zeta_conjIdx hr j]
    simp only [Complex.star_def, map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj]

/-- Real form of `ker (Nmat r (w : ℂ))` consisting of conjugate-symmetric coefficient vectors. -/
private def kerReal (r : ℕ) (w : ℝ) : Submodule ℝ (Fin (2 * r) → ℂ) where
  carrier := {c | Nmat r (w : ℂ) *ᵥ c = 0 ∧ J_conj r c = c}
  add_mem' := fun {a b} ha hb => by
    refine ⟨by rw [Matrix.mulVec_add, ha.1, hb.1, add_zero],
      by rw [J_conj_add, ha.2, hb.2]⟩
  zero_mem' := ⟨Matrix.mulVec_zero _, by ext j; simp [J_conj]⟩
  smul_mem' := fun a {c} hc => by
    have hsm : a • c = (a : ℂ) • c := rfl
    refine ⟨by rw [hsm, Matrix.mulVec_smul, hc.1, smul_zero],
      by rw [hsm, J_conj_smul, Complex.star_def, Complex.conj_ofReal, hc.2]⟩

private lemma finrank_kerReal_eq_finrank_ker {r : ℕ} (hr : 1 ≤ r) (w : ℝ) :
    Module.finrank ℝ (kerReal r w) =
      Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (Nmat r (w : ℂ)))) := by
  let Kℂ := LinearMap.ker (Matrix.mulVecLin (Nmat r (w : ℂ)))
  have hJ_ker : ∀ c : Fin (2 * r) → ℂ, Nmat r (w : ℂ) *ᵥ c = 0 →
      Nmat r (w : ℂ) *ᵥ J_conj r c = 0 := by
    intro c hc
    ext i
    rw [Nmat_mulVec_J_conj hr w c i, congrFun hc i]
    simp
  let e : (kerReal r w × kerReal r w) ≃ₗ[ℝ] Kℂ :=
    { toFun := fun p => ⟨p.1.1 + I • p.2.1, by
        change Nmat r (w : ℂ) *ᵥ (p.1.1 + I • p.2.1) = 0
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, p.1.2.1, p.2.2.1, smul_zero, add_zero]⟩
      invFun := fun c =>
        (⟨((2 : ℂ)⁻¹) • (c.1 + J_conj r c.1), by
            have hc0 : Nmat r (w : ℂ) *ᵥ c.1 = 0 := c.2
            refine ⟨by rw [Matrix.mulVec_smul, Matrix.mulVec_add, hc0, hJ_ker c.1 hc0, add_zero, smul_zero], ?_⟩
            rw [J_conj_smul, J_conj_add, J_conj_invol, add_comm]
            simp⟩,
         ⟨(-(I / 2 : ℂ)) • (c.1 - J_conj r c.1), by
            have hc0 : Nmat r (w : ℂ) *ᵥ c.1 = 0 := c.2
            refine ⟨by rw [Matrix.mulVec_smul, Matrix.mulVec_sub, hc0, hJ_ker c.1 hc0, sub_zero, smul_zero], ?_⟩
            rw [J_conj_smul, J_conj_sub, J_conj_invol]
            ext j
            simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.star_def, map_neg,
              map_div₀, Complex.conj_I, map_ofNat]
            ring⟩)
      map_add' := fun p q => by
        ext j
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        ring
      map_smul' := fun a p => by
        ext j
        change (a : ℂ) * p.1.1 j + I * ((a : ℂ) * p.2.1 j) = (a : ℂ) * (p.1.1 j + I * p.2.1 j)
        ring
      left_inv := fun p => by
        ext j
        · change (2 : ℂ)⁻¹ * ((p.1.1 j + I * p.2.1 j) + J_conj r (p.1.1 + I • p.2.1) j) = p.1.1 j
          rw [J_conj_add, J_conj_smul, p.1.2.2, p.2.2.2]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.star_def, Complex.conj_I]
          ring
        · change -(I / 2 : ℂ) * ((p.1.1 j + I * p.2.1 j) - J_conj r (p.1.1 + I • p.2.1) j) = p.2.1 j
          rw [J_conj_add, J_conj_smul, p.1.2.2, p.2.2.2]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.star_def, Complex.conj_I]
          have hI2 : I * I = -1 := Complex.I_mul_I
          linear_combination -(p.2.1 j) * hI2
      right_inv := fun c => by
        ext j
        change (2 : ℂ)⁻¹ * (c.1 j + J_conj r c.1 j) +
            I * (-(I / 2 : ℂ) * (c.1 j - J_conj r c.1 j)) = c.1 j
        have hI2 : I * I = -1 := Complex.I_mul_I
        linear_combination -((1 / 2 : ℂ) * (c.1 j - J_conj r c.1 j)) * hI2 }
  have h1 : Module.finrank ℝ (kerReal r w × kerReal r w) = Module.finrank ℝ Kℂ := e.finrank_eq
  rw [Module.finrank_prod] at h1
  have h2 : Module.finrank ℝ ℂ * Module.finrank ℂ Kℂ = Module.finrank ℝ Kℂ :=
    Module.finrank_mul_finrank ℝ ℂ Kℂ
  rw [Complex.finrank_real_complex] at h2
  dsimp only [Kℂ] at h1 h2
  omega

/-! ### 6B. Differential Operator Factorization and Order-`2r` ODE Uniqueness -/

private noncomputable def diffOp (P : Polynomial ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  P.sum fun k a => a * iteratedDeriv k f x

private lemma diffOp_C (a : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    diffOp (Polynomial.C a) f x = a * f x := by
  unfold diffOp
  rw [Polynomial.sum_def]
  by_cases ha : a = 0
  · simp [ha]
  · rw [Polynomial.support_C ha, Finset.sum_singleton, Polynomial.coeff_C_zero, iteratedDeriv_zero]

private lemma diffOp_one (f : ℝ → ℂ) (x : ℝ) : diffOp 1 f x = f x := by
  rw [show (1 : Polynomial ℂ) = Polynomial.C 1 from (map_one Polynomial.C).symm, diffOp_C, one_mul]

private lemma diffOp_add (P Q : Polynomial ℂ) (f : ℝ → ℂ) (x : ℝ) :
    diffOp (P + Q) f x = diffOp P f x + diffOp Q f x := by
  unfold diffOp
  exact Polynomial.sum_add_index P Q _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private lemma diffOp_sub (P Q : Polynomial ℂ) (f : ℝ → ℂ) (x : ℝ) :
    diffOp (P - Q) f x = diffOp P f x - diffOp Q f x := by
  have h := diffOp_add (P - Q) Q f x
  rw [sub_add_cancel] at h
  linear_combination -h

private lemma diffOp_C_mul (a : ℂ) (P : Polynomial ℂ) (f : ℝ → ℂ) (x : ℝ) :
    diffOp (Polynomial.C a * P) f x = a * diffOp P f x := by
  unfold diffOp
  rw [Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
  have hsub : (Polynomial.C a * P).support ⊆ P.support := by
    intro k hk
    rw [Polynomial.mem_support_iff, Polynomial.coeff_C_mul] at hk
    exact Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul hk)
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_C_mul]; ring
  · intro k _ hk
    have hc : (Polynomial.C a * P).coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [hc, zero_mul]

private lemma diffOp_X_pow (n : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    diffOp (Polynomial.X ^ n) f x = iteratedDeriv n f x := by
  unfold diffOp
  rw [Polynomial.sum_def, Polynomial.support_X_pow, Finset.sum_singleton,
    Polynomial.coeff_X_pow_self, one_mul]

private lemma diffOp_X_mul (P : Polynomial ℂ) (f : ℝ → ℂ) (x : ℝ) :
    diffOp (Polynomial.X * P) f x = P.sum fun k a => a * iteratedDeriv (k + 1) f x := by
  unfold diffOp
  rw [Polynomial.sum_def, Polynomial.sum_def]
  have hsub : (Polynomial.X * P).support ⊆ P.support.image Nat.succ := by
    intro k hk
    rw [Polynomial.mem_support_iff] at hk
    cases k with
    | zero =>
      simp only [Polynomial.coeff_X_mul_zero] at hk
      exact absurd rfl hk
    | succ k' =>
      rw [Polynomial.coeff_X_mul] at hk
      exact Finset.mem_image.mpr ⟨k', Polynomial.mem_support_iff.mpr hk, rfl⟩
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_X_mul]
  · intro k _ hk
    have hc : (Polynomial.X * P).coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [hc, zero_mul]

private lemma hasDerivAt_diffOp {P : Polynomial ℂ} {f : ℝ → ℂ} {N : ℕ}
    (hf : ContDiff ℝ (N : ℕ) f) (hdeg : P.natDegree < N) (x : ℝ) :
    HasDerivAt (diffOp P f) (diffOp (Polynomial.X * P) f x) x := by
  rw [diffOp_X_mul]
  unfold diffOp
  simp_rw [Polynomial.sum_def]
  refine HasDerivAt.fun_sum fun k hk => ?_
  have hk_le : k ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp k hk
  have hk_lt : (k : WithTop ℕ∞) < (N : ℕ) := by
    exact_mod_cast (lt_of_le_of_lt hk_le hdeg)
  have hd : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv k hk_lt x).hasDerivAt
  exact hd.const_mul (P.coeff k)

private lemma first_order_ode_zero_Icc {g : ℝ → ℂ} {β : ℂ}
    (hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (β * g x) x)
    (hg0 : g 0 = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = 0 := by
  intro x hx
  let h : ℝ → ℂ := fun t => Complex.exp (-β * (t : ℂ)) * g t
  have hh_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt h 0 t := by
    intro t ht
    rw [Set.uIcc_of_le hx.1] at ht
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hx.2⟩
    have h1 := hasDerivAt_exp_mul_ofReal (-β) t
    have h2 := hg_deriv t ht_Icc
    have hmul := h1.mul h2
    refine hmul.congr_deriv ?_
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hh_deriv intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hint
  have hh0 : h 0 = 0 := by simp [h, hg0]
  have hhx : h x = 0 := by
    rw [hh0, sub_zero] at hint
    exact hint.symm
  exact (mul_eq_zero.mp hhx).resolve_left (Complex.exp_ne_zero _)

private lemma iteratedDeriv_expSum (r : ℕ) (w : ℂ) (c : Fin (2 * r) → ℂ) (k : ℕ) :
    iteratedDeriv k (expSum r w c) = expSumDeriv r w c k := by
  induction k with
  | zero => rw [iteratedDeriv_zero, expSumDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    exact (hasDerivAt_expSumDeriv r w c k x).deriv

private lemma contDiff_expSum (r : ℕ) (w : ℂ) (c : Fin (2 * r) → ℂ) (n : ℕ) :
    ContDiff ℝ (n : ℕ) (expSum r w c) := by
  rw [contDiff_nat_iff_iteratedDeriv]
  refine ⟨fun k _ => ?_, fun m _ => ?_⟩
  · rw [iteratedDeriv_expSum]
    exact continuous_expSumDeriv r w c k
  · rw [iteratedDeriv_expSum]
    exact fun x => (hasDerivAt_expSumDeriv r w c m x).differentiableAt

/-- Every `C^{2r}` complex solution of `u^(2r) = (-1)^r w^(2r) u` on `[0, 1]`
equals `expSum r w c` on `[0, 1]` for some `c : Fin (2 * r) → ℂ`. -/
private lemma ode_2r_eq_expSum {r : ℕ} (hr : 1 ≤ r) {w : ℝ} (hw : 0 < w)
    {u : ℝ → ℂ} (hu_cd : ContDiff ℝ ((2 * r : ℕ) : ℕ) u)
    (hu_ode : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDeriv (2 * r) u x = (-1 : ℂ) ^ r * (w : ℂ) ^ (2 * r) * u x) :
    ∃ c : Fin (2 * r) → ℂ, ∀ x ∈ Set.Icc (0 : ℝ) 1, u x = expSum r (w : ℂ) c x := by
  let α : Fin (2 * r) → ℂ := fun j => (w : ℂ) * zeta r j.val
  have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  have hα_inj : Function.Injective α := by
    intro i j hij
    exact zeta_injOn hr (mul_left_cancel₀ hwC hij)
  let V : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ := (Matrix.vandermonde α)ᵀ
  have hV_det : V.det ≠ 0 := by
    dsimp only [V]
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact hα_inj
  let y : Fin (2 * r) → ℂ := fun k => iteratedDeriv k.val u 0
  let c : Fin (2 * r) → ℂ := V⁻¹ *ᵥ y
  have hVc : V *ᵥ c = y := by
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V (isUnit_iff_ne_zero.mpr hV_det),
      Matrix.one_mulVec]
  refine ⟨c, ?_⟩
  let v : ℝ → ℂ := fun x => u x - expSum r (w : ℂ) c x
  have hv_cd : ContDiff ℝ ((2 * r : ℕ) : ℕ) v := hu_cd.sub (contDiff_expSum r (w : ℂ) c (2 * r))
  have hv_deriv_eq : ∀ k ≤ 2 * r, ∀ x : ℝ,
      iteratedDeriv k v x = iteratedDeriv k u x - expSumDeriv r (w : ℂ) c k x := by
    intro k hk x
    have hk_le : (k : WithTop ℕ∞) ≤ (2 * r : ℕ) := by exact_mod_cast hk
    rw [show v = u - expSum r (w : ℂ) c from rfl,
      iteratedDeriv_sub (hu_cd.contDiffAt.of_le hk_le)
        ((contDiff_expSum r (w : ℂ) c (2 * r)).contDiffAt.of_le hk_le),
      iteratedDeriv_expSum]
  have hv0 : ∀ k < 2 * r, iteratedDeriv k v 0 = 0 := by
    intro k hk
    rw [hv_deriv_eq k hk.le 0]
    have hmatch : expSumDeriv r (w : ℂ) c k 0 = iteratedDeriv k u 0 := by
      have hrow := congrFun hVc ⟨k, hk⟩
      simp only [Matrix.mulVec, dotProduct, V, Matrix.transpose_apply, Matrix.vandermonde_apply,
        y] at hrow
      unfold expSumDeriv
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      rw [← hrow]
      refine Finset.sum_congr rfl fun j _ => by dsimp only [α]; ring
    rw [hmatch, sub_self]
  have hv_ode : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDeriv (2 * r) v x = (-1 : ℂ) ^ r * (w : ℂ) ^ (2 * r) * v x := by
    intro x hx
    rw [hv_deriv_eq (2 * r) (le_refl _) x, hu_ode x hx, expSumDeriv_two_r hr (w : ℂ) c x]
    dsimp only [v]; ring
  let Q : ℕ → Polynomial ℂ := fun m =>
    ∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C ((w : ℂ) * zeta r j))
  have hQ_monic : ∀ m, (Q m).Monic := fun m =>
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
  have hQ_deg : ∀ m, (Q m).natDegree = m := by
    intro m
    induction m with
    | zero => simp [Q]
    | succ m ih =>
      have hsucc : Q (m + 1) = Q m * (Polynomial.X - Polynomial.C ((w : ℂ) * zeta r m)) := by
        simp [Q, Finset.prod_range_succ]
      rw [hsucc, (hQ_monic m).natDegree_mul (Polynomial.monic_X_sub_C _), ih,
        Polynomial.natDegree_X_sub_C]
  have hQ_top : Q (2 * r) = Polynomial.X ^ (2 * r) - Polynomial.C ((-1 : ℂ) ^ r * (w : ℂ) ^ (2 * r)) := by
    let P_target : Polynomial ℂ :=
      Polynomial.X ^ (2 * r) - Polynomial.C ((-1 : ℂ) ^ r * (w : ℂ) ^ (2 * r))
    have hP_monic : P_target.Monic := Polynomial.monic_X_pow_sub_C _ (by omega)
    have hP_deg : P_target.natDegree = 2 * r := Polynomial.natDegree_X_pow_sub_C
    have hdvd : Q (2 * r) ∣ P_target := by
      refine Finset.prod_dvd_of_coprime (fun a ha b hb hab => ?_) (fun a _ => ?_)
      · have ha' : a < 2 * r := Finset.mem_range.mp ha
        have hb' : b < 2 * r := Finset.mem_range.mp hb
        have hne : (w : ℂ) * zeta r b - (w : ℂ) * zeta r a ≠ 0 := by
          intro hsub
          have heq : α ⟨a, ha'⟩ = α ⟨b, hb'⟩ := (sub_eq_zero.mp hsub).symm
          exact hab (congrArg Fin.val (hα_inj heq))
        refine ⟨Polynomial.C (((w : ℂ) * zeta r b - (w : ℂ) * zeta r a)⁻¹),
          Polynomial.C (-(((w : ℂ) * zeta r b - (w : ℂ) * zeta r a)⁻¹)), ?_⟩
        have h1 : Polynomial.C (((w : ℂ) * zeta r b - (w : ℂ) * zeta r a)⁻¹) *
            (Polynomial.X - Polynomial.C ((w : ℂ) * zeta r a)) +
            Polynomial.C (-(((w : ℂ) * zeta r b - (w : ℂ) * zeta r a)⁻¹)) *
            (Polynomial.X - Polynomial.C ((w : ℂ) * zeta r b)) =
            Polynomial.C ((((w : ℂ) * zeta r b - (w : ℂ) * zeta r a)⁻¹) *
              ((w : ℂ) * zeta r b - (w : ℂ) * zeta r a)) := by
          simp only [map_neg, map_mul, map_sub]
          ring
        rw [h1, inv_mul_cancel₀ hne, map_one]
      · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
        simp only [P_target, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, mul_pow, zeta_pow_two_r hr]
        ring
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (hQ_monic (2 * r)) hP_monic hdvd
      (by rw [hP_deg, hQ_deg])).symm
  -- Backward induction: `diffOp (Q (2*r - k)) v = 0` on `[0, 1]` for all `k ≤ 2 * r`
  have hback : ∀ k ≤ 2 * r, ∀ x ∈ Set.Icc (0 : ℝ) 1, diffOp (Q (2 * r - k)) v x = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ x hx
      rw [Nat.sub_zero, hQ_top, diffOp_sub, diffOp_X_pow, diffOp_C, hv_ode x hx, sub_self]
    | succ k ih =>
      intro hk
      let m := 2 * r - (k + 1)
      have hm_lt : m < 2 * r := by omega
      have hm_succ : m + 1 = 2 * r - k := by omega
      have hih := ih (by omega)
      have hQ_step : Q (m + 1) = (Polynomial.X - Polynomial.C ((w : ℂ) * zeta r m)) * Q m := by
        simp [Q, Finset.prod_range_succ, mul_comm]
      have hg_deriv_all : ∀ x : ℝ, HasDerivAt (diffOp (Q m) v)
          (((w : ℂ) * zeta r m) * diffOp (Q m) v x + diffOp (Q (m + 1)) v x) x := by
        intro x
        have h1 := hasDerivAt_diffOp hv_cd (by rw [hQ_deg]; exact hm_lt) x
        refine h1.congr_deriv ?_
        rw [hQ_step, sub_mul, diffOp_sub, diffOp_C_mul]
        ring
      have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (diffOp (Q m) v) (((w : ℂ) * zeta r m) * diffOp (Q m) v x) x := by
        intro x hx
        have hzero : diffOp (Q (m + 1)) v x = 0 := by rw [hm_succ]; exact hih x hx
        simpa [hzero] using hg_deriv_all x
      have hg0 : diffOp (Q m) v 0 = 0 := by
        unfold diffOp
        rw [Polynomial.sum_def]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj_lt : j < 2 * r := lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp j hj)
          (by rw [hQ_deg]; exact hm_lt)
        rw [hv0 j hj_lt, mul_zero]
      exact first_order_ode_zero_Icc hg_deriv hg0
  intro x hx
  have hvx : v x = 0 := by
    have h0 := hback (2 * r) (le_refl _) x hx
    rw [Nat.sub_self, show Q 0 = 1 by simp [Q], diffOp_one] at h0
    exact h0
  exact sub_eq_zero.mp hvx

/-! ### 6C. Smooth Integration Operators, Smoothness Bootstrap, and `finrank (eigSp r w) = nullity (Nmat r w)` -/

private noncomputable def I0 (h : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, h t
private noncomputable def I1 (h : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in x..(1 : ℝ), h t

private lemma hasDerivAt_I0 {h : ℝ → ℝ} (hh : Continuous h) (x : ℝ) :
    HasDerivAt (I0 h) (h x) x :=
  intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable 0 x)
    (hh.stronglyMeasurableAtFilter _ _) hh.continuousAt

private lemma hasDerivAt_I1 {h : ℝ → ℝ} (hh : Continuous h) (x : ℝ) :
    HasDerivAt (I1 h) (-h x) x :=
  intervalIntegral.integral_hasDerivAt_left (hh.intervalIntegrable x 1)
    (hh.stronglyMeasurableAtFilter _ _) hh.continuousAt

private lemma contDiff_I0 {h : ℝ → ℝ} {n : ℕ} (hh : ContDiff ℝ (n : ℕ) h) :
    ContDiff ℝ ((n + 1 : ℕ) : ℕ) (I0 h) := by
  rw [show (((n + 1 : ℕ) : WithTop ℕ∞)) = (n : WithTop ℕ∞) + 1 by norm_cast,
    contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_I0 hh.continuous x).differentiableAt,
    fun hne => absurd hne (by simp), ?_⟩
  have hd : deriv (I0 h) = h := funext fun x => (hasDerivAt_I0 hh.continuous x).deriv
  rw [hd]; exact hh

private lemma contDiff_I1 {h : ℝ → ℝ} {n : ℕ} (hh : ContDiff ℝ (n : ℕ) h) :
    ContDiff ℝ ((n + 1 : ℕ) : ℕ) (I1 h) := by
  rw [show (((n + 1 : ℕ) : WithTop ℕ∞)) = (n : WithTop ℕ∞) + 1 by norm_cast,
    contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_I1 hh.continuous x).differentiableAt,
    fun hne => absurd hne (by simp), ?_⟩
  have hd : deriv (I1 h) = fun x => -h x := funext fun x => (hasDerivAt_I1 hh.continuous x).deriv
  rw [hd]; exact hh.neg

private lemma toL2_I0 {h : ℝ → ℝ} (hh : Continuous h) :
    toL2 (I0 h) (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_I0 hh x).continuousAt) =
      J1 (toL2 h hh) := by
  apply Lp.ext
  have hc0 : Continuous (I0 h) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_I0 hh x).continuousAt
  filter_upwards [toL2_coeFn hc0, J1_coeFn (toL2 h hh), ae_restrict_mem measurableSet_Ioo] with x h1 h2 hx
  rw [h1, h2]
  unfold I0 J1Fun
  rw [clamp01_eq_of_mem (Set.Ioo_subset_Icc_self hx), intervalIntegral.integral_of_le hx.1.le,
    integral_Ioc_eq_integral_Ioo]
  refine (setIntegral_congr_ae measurableSet_Ioo ?_).symm
  have hsub : Set.Ioo (0 : ℝ) x ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht => ⟨ht.1, lt_trans ht.2 hx.2⟩
  have hcoe : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), toL2 h hh t = h t := toL2_coeFn hh
  rw [ae_restrict_iff' measurableSet_Ioo] at hcoe
  filter_upwards [hcoe] with t ht htmem
  exact ht (hsub htmem)

private lemma toL2_I1 {h : ℝ → ℝ} (hh : Continuous h) :
    toL2 (I1 h) (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_I1 hh x).continuousAt) =
      J1Adj (toL2 h hh) := by
  apply Lp.ext
  have hc1 : Continuous (I1 h) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_I1 hh x).continuousAt
  filter_upwards [toL2_coeFn hc1, J1Adj_coeFn (toL2 h hh), ae_restrict_mem measurableSet_Ioo] with x h1 h2 hx
  rw [h1, h2]
  unfold I1 J1AdjFun
  rw [clamp01_eq_of_mem (Set.Ioo_subset_Icc_self hx), intervalIntegral.integral_of_le hx.2.le,
    integral_Ioc_eq_integral_Ioo]
  refine (setIntegral_congr_ae measurableSet_Ioo ?_).symm
  have hsub : Set.Ioo x (1 : ℝ) ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht => ⟨lt_trans hx.1 ht.1, ht.2⟩
  have hcoe : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), toL2 h hh t = h t := toL2_coeFn hh
  rw [ae_restrict_iff' measurableSet_Ioo] at hcoe
  filter_upwards [hcoe] with t ht htmem
  exact ht (hsub htmem)

private lemma I0_iter_props :
    ∀ (m k : ℕ) {h : ℝ → ℝ} (hh : ContDiff ℝ (k : ℕ) h),
      ContDiff ℝ ((k + m : ℕ) : ℕ) (I0^[m] h) ∧
      iteratedDeriv m (I0^[m] h) = h ∧
      ∀ (hc : Continuous (I0^[m] h)), toL2 (I0^[m] h) hc = (J1 ^ m) (toL2 h hh.continuous) := by
  intro m
  induction m with
  | zero =>
    intro k h hh
    refine ⟨by simpa using hh, by simp [iteratedDeriv_zero], fun hc => by simp⟩
  | succ m ih =>
    intro k h hh
    have hcd1 : ContDiff ℝ ((k + 1 : ℕ) : ℕ) (I0 h) := contDiff_I0 hh
    obtain ⟨hcd_m, hderiv_m, hL2_m⟩ := ih (k + 1) hcd1
    have hiter : I0^[m + 1] h = I0^[m] (I0 h) := Function.iterate_succ_apply I0 m h
    have hcd : ContDiff ℝ ((k + (m + 1) : ℕ) : ℕ) (I0^[m + 1] h) := by
      rw [hiter, show k + (m + 1) = (k + 1) + m by omega]
      exact hcd_m
    have hderiv : iteratedDeriv (m + 1) (I0^[m + 1] h) = h := by
      rw [hiter, iteratedDeriv_succ, hderiv_m]
      ext x
      exact (hasDerivAt_I0 hh.continuous x).deriv
    refine ⟨hcd, hderiv, fun hc => ?_⟩
    have hc' : Continuous (I0^[m] (I0 h)) := by rwa [← hiter]
    have heq : toL2 (I0^[m + 1] h) hc = toL2 (I0^[m] (I0 h)) hc' := by
      apply Lp.ext
      filter_upwards [toL2_coeFn hc, toL2_coeFn hc'] with x h1 h2
      rw [h1, h2, hiter]
    rw [heq, hL2_m hc', pow_succ, show ((J1 ^ m) * J1) (toL2 h hh.continuous) =
      (J1 ^ m) (J1 (toL2 h hh.continuous)) from rfl]
    congr 1
    exact toL2_I0 hh.continuous

private lemma I1_iter_props :
    ∀ (m : ℕ) {h : ℝ → ℝ} (hh : Continuous h),
      ContDiff ℝ (m : ℕ) (I1^[m] h) ∧
      (∀ j < m, iteratedDeriv j (I1^[m] h) 1 = 0) ∧
      iteratedDeriv m (I1^[m] h) = (fun x => (-1 : ℝ) ^ m * h x) ∧
      ∀ (hc : Continuous (I1^[m] h)), toL2 (I1^[m] h) hc = (J1Adj ^ m) (toL2 h hh) := by
  intro m
  induction m with
  | zero =>
    intro h hh
    refine ⟨contDiff_zero.mpr hh, fun j hj => by omega, by ext x; simp [iteratedDeriv_zero],
      fun hc => by simp⟩
  | succ m ih =>
    intro h hh
    obtain ⟨hcd_m, hvan_m, hderiv_m, hL2_m⟩ := ih hh
    have hiter : I1^[m + 1] h = I1 (I1^[m] h) := Function.iterate_succ_apply' I1 m h
    have hcd : ContDiff ℝ ((m + 1 : ℕ) : ℕ) (I1^[m + 1] h) := by
      rw [hiter]; exact contDiff_I1 hcd_m
    have hderiv1 : deriv (I1^[m + 1] h) = -(I1^[m] h) := by
      rw [hiter]
      ext x
      exact (hasDerivAt_I1 hcd_m.continuous x).deriv
    have hvan : ∀ j < m + 1, iteratedDeriv j (I1^[m + 1] h) 1 = 0 := by
      intro j hj
      cases j with
      | zero =>
        rw [iteratedDeriv_zero, hiter]
        simp [I1]
      | succ j' =>
        rw [iteratedDeriv_succ', hderiv1, iteratedDeriv_neg, hvan_m j' (by omega), neg_zero]
    have hderiv : iteratedDeriv (m + 1) (I1^[m + 1] h) = fun x => (-1 : ℝ) ^ (m + 1) * h x := by
      ext x
      rw [iteratedDeriv_succ', hderiv1, iteratedDeriv_neg, hderiv_m, pow_succ]
      ring
    refine ⟨hcd, hvan, hderiv, fun hc => ?_⟩
    have hc_m : Continuous (I1^[m] h) := hcd_m.continuous
    have hc' : Continuous (I1 (I1^[m] h)) := by rwa [← hiter]
    have heq : toL2 (I1^[m + 1] h) hc = toL2 (I1 (I1^[m] h)) hc' := by
      apply Lp.ext
      filter_upwards [toL2_coeFn hc, toL2_coeFn hc'] with x h1 h2
      rw [h1, h2, hiter]
    rw [heq, toL2_I1 hc_m, hL2_m hc_m, pow_succ']
    rfl

private lemma I0_iter_iteratedDeriv :
    ∀ (m : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ (m : ℕ) f),
      ∃ p ∈ polySubmodule m, toL2 f hf.continuous =
        p + (J1 ^ m) (toL2 (iteratedDeriv m f) (hf.continuous_iteratedDeriv m (le_refl _))) := by
  intro m
  induction m with
  | zero =>
    intro f hf
    refine ⟨0, (polySubmodule 0).zero_mem, ?_⟩
    simp only [zero_add, pow_zero]
    change toL2 f hf.continuous = toL2 (iteratedDeriv 0 f) (hf.continuous_iteratedDeriv 0 (le_refl _))
    apply Lp.ext
    filter_upwards [toL2_coeFn hf.continuous,
      toL2_coeFn (hf.continuous_iteratedDeriv 0 (le_refl _))] with x h1 h2
    rw [h1, h2, iteratedDeriv_zero]
  | succ m ih =>
    intro f hf
    have hf' : ContDiff ℝ ((m : WithTop ℕ∞) + 1) f := by
      convert hf using 1; norm_cast
    have hdf : ContDiff ℝ (m : ℕ) (deriv f) := (contDiff_succ_iff_deriv.mp hf').2.2
    obtain ⟨q, hq_mem, hq_eq⟩ := ih hdf
    have hstep : toL2 f hf.continuous = f 0 • polyOf 0 + J1 (toL2 (deriv f) hdf.continuous) := by
      rw [← toL2_I0 hdf.continuous]
      apply Lp.ext
      have hc0 : Continuous (I0 (deriv f)) :=
        continuous_iff_continuousAt.mpr fun x => (hasDerivAt_I0 hdf.continuous x).continuousAt
      filter_upwards [toL2_coeFn hf.continuous,
        Lp.coeFn_add (f 0 • polyOf 0) (toL2 (I0 (deriv f)) hc0),
        Lp.coeFn_smul (f 0) (polyOf 0), toL2_coeFn (continuous_pow 0), toL2_coeFn hc0] with x h1 h2 h3 h4 h5
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 h3
      rw [h1, h2, h3, show polyOf 0 x = x ^ 0 from h4, pow_zero, mul_one, h5]
      unfold I0
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (hf.differentiable (by exact_mod_cast Nat.succ_ne_zero m) t).hasDerivAt)
        (hdf.continuous.intervalIntegrable 0 x)]
      ring
    have hJq_mem : J1 q ∈ polySubmodule (m + 1) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hq_mem
      · rintro _ ⟨k, rfl⟩
        rw [J1_polyOf]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k.val + 1, by omega⟩, rfl⟩)
      · rw [map_zero]; exact (polySubmodule (m + 1)).zero_mem
      · intro x y _ _ hx hy; rw [map_add]; exact (polySubmodule (m + 1)).add_mem hx hy
      · intro a x _ hx; rw [map_smul]; exact (polySubmodule (m + 1)).smul_mem a hx
    have hp0_mem : f 0 • polyOf 0 ∈ polySubmodule (m + 1) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩)
    refine ⟨f 0 • polyOf 0 + J1 q, (polySubmodule (m + 1)).add_mem hp0_mem hJq_mem, ?_⟩
    rw [hstep, hq_eq, map_add, add_assoc]
    congr 1
    rw [pow_succ', show (J1 * J1 ^ m) _ = J1 ((J1 ^ m) _) from rfl]
    congr 1
    apply congrArg J1
    apply congrArg (J1 ^ m)
    apply Lp.ext
    filter_upwards [toL2_coeFn (hdf.continuous_iteratedDeriv m (le_refl _)),
      toL2_coeFn (hf.continuous_iteratedDeriv (m + 1) (le_refl _))] with x h1 h2
    rw [h1, h2, iteratedDeriv_succ']

private lemma I1_iter_iteratedDeriv :
    ∀ (m : ℕ) {h : ℝ → ℝ}, ContDiff ℝ (m : ℕ) h →
      (∀ j < m, iteratedDeriv j h 1 = 0) →
      ∀ x : ℝ, (I1^[m] (iteratedDeriv m h)) x = (-1 : ℝ) ^ m * h x := by
  intro m
  induction m with
  | zero => intro h _ _ x; simp [iteratedDeriv_zero]
  | succ m ih =>
    intro h hh hvan x
    have hh' : ContDiff ℝ ((m : WithTop ℕ∞) + 1) h := by
      convert hh using 1; norm_cast
    have hdh : ContDiff ℝ (m : ℕ) (deriv h) := (contDiff_succ_iff_deriv.mp hh').2.2
    have hvan' : ∀ j < m, iteratedDeriv j (deriv h) 1 = 0 := by
      intro j hj
      rw [← iteratedDeriv_succ']
      exact hvan (j + 1) (by omega)
    have hiter : I1^[m + 1] (iteratedDeriv (m + 1) h) x =
        I1 (I1^[m] (iteratedDeriv m (deriv h))) x := by
      rw [Function.iterate_succ_apply', iteratedDeriv_succ']
    rw [hiter]
    change ∫ t in x..(1 : ℝ), (I1^[m] (iteratedDeriv m (deriv h))) t = (-1 : ℝ) ^ (m + 1) * h x
    have hcongr : Set.EqOn (I1^[m] (iteratedDeriv m (deriv h))) (fun t => (-1 : ℝ) ^ m * deriv h t)
        (Set.uIcc x 1) := fun t _ => ih hdh hvan' t
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (hh.differentiable (by exact_mod_cast Nat.succ_ne_zero m) t).hasDerivAt)
        (hdh.continuous.intervalIntegrable x 1),
      show h 1 = 0 from by simpa [iteratedDeriv_zero] using hvan 0 (Nat.succ_pos m),
      zero_sub, pow_succ]
    ring

/-- Key IBP identity: if `h` is `C^m` on `ℝ` with `h^(j)(1) = 0` for all `j < m`, then for all
`k < m`, `∫_0^1 x^k * h^(m)(x) dx = (-1)^(k+1) * k! * h^(m - 1 - k)(0)`. -/
private lemma integral_pow_mul_iteratedDeriv_eq :
    ∀ (k m : ℕ) {h : ℝ → ℝ}, k < m → ContDiff ℝ (m : ℕ) h →
      (∀ j < m, iteratedDeriv j h 1 = 0) →
      ∫ x in (0 : ℝ)..1, x ^ k * iteratedDeriv m h x =
        (-1 : ℝ) ^ (k + 1) * (k.factorial : ℝ) * iteratedDeriv (m - 1 - k) h 0 := by
  intro k
  induction k with
  | zero =>
    intro m h hm hh hvan
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp only [pow_zero, one_mul, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, mul_one,
      Nat.succ_sub_one, Nat.sub_zero]
    have hdv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (iteratedDeriv m' h) (iteratedDeriv (m' + 1) h x) x := fun x _ => by
      rw [iteratedDeriv_succ]
      exact (hh.differentiable_iteratedDeriv m' (by exact_mod_cast Nat.lt_succ_self m') x).hasDerivAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdv
      ((hh.continuous_iteratedDeriv (m' + 1) (le_refl _)).intervalIntegrable 0 1),
      hvan m' (Nat.lt_succ_self m'), zero_sub]
    ring
  | succ k ih =>
    intro m h hm hh hvan
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hdu : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ => y ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := fun x _ => by
      simpa using hasDerivAt_pow (k + 1) x
    have hdv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (iteratedDeriv m' h) (iteratedDeriv (m' + 1) h x) x := fun x _ => by
      rw [iteratedDeriv_succ]
      exact (hh.differentiable_iteratedDeriv m' (by exact_mod_cast Nat.lt_succ_self m') x).hasDerivAt
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hdu hdv
      ((continuous_const.mul (continuous_pow k)).intervalIntegrable 0 1)
      ((hh.continuous_iteratedDeriv (m' + 1) (le_refl _)).intervalIntegrable 0 1),
      hvan m' (Nat.lt_succ_self m'), mul_zero, zero_pow (Nat.succ_ne_zero k), zero_mul, sub_self,
      zero_sub]
    have hpull : ∫ x in (0 : ℝ)..1, (((k + 1 : ℕ) : ℝ) * x ^ k) * iteratedDeriv m' h x =
        ((k + 1 : ℕ) : ℝ) * ∫ x in (0 : ℝ)..1, x ^ k * iteratedDeriv m' h x := by
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    rw [hpull, ih m' (by omega) (hh.of_le (by exact_mod_cast Nat.le_succ m'))
      (fun j hj => hvan j (by omega))]
    have hidx : m' - 1 - k = m' + 1 - 1 - (k + 1) := by omega
    rw [hidx, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

private lemma exists_poly_rep {r : ℕ} {p : IntervalL2 0 1} (hp : p ∈ polySubmodule r) :
    ∃ (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f), iteratedDeriv r f = 0 ∧ toL2 f hf.continuous = p := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨k, rfl⟩
    refine ⟨fun x => x ^ k.val, contDiff_id.pow k.val, ?_, rfl⟩
    ext x
    rw [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr k.isLt]
    simp
  · refine ⟨fun _ => 0, contDiff_const, by ext x; simp, ?_⟩
    apply Lp.ext
    filter_upwards [toL2_coeFn continuous_const, Lp.coeFn_zero ℝ 2 (intervalMeasure 0 1)] with x h1 h2
    rw [h1, h2]; rfl
  · rintro _ _ _ _ ⟨f₁, hf₁_cd, hf₁_d, hf₁_eq⟩ ⟨f₂, hf₂_cd, hf₂_d, hf₂_eq⟩
    refine ⟨fun x => f₁ x + f₂ x, hf₁_cd.add hf₂_cd, ?_, ?_⟩
    · ext x
      have hr_le : (r : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
      rw [show (fun x => f₁ x + f₂ x) = f₁ + f₂ from rfl,
        iteratedDeriv_add (hf₁_cd.contDiffAt.of_le hr_le) (hf₂_cd.contDiffAt.of_le hr_le),
        congrFun hf₁_d x, congrFun hf₂_d x]
      simp
    · rw [← hf₁_eq, ← hf₂_eq]
      change toL2 (f₁ + f₂) (hf₁_cd.continuous.add hf₂_cd.continuous) =
        toL2 f₁ hf₁_cd.continuous + toL2 f₂ hf₂_cd.continuous
      apply Lp.ext
      filter_upwards [toL2_coeFn (hf₁_cd.continuous.add hf₂_cd.continuous),
        Lp.coeFn_add (toL2 f₁ hf₁_cd.continuous) (toL2 f₂ hf₂_cd.continuous),
        toL2_coeFn hf₁_cd.continuous, toL2_coeFn hf₂_cd.continuous] with x h1 h2 h3 h4
      simp only [Pi.add_apply] at h1 h2
      rw [h1, h2, h3, h4]
  · rintro a _ _ ⟨f, hf_cd, hf_d, hf_eq⟩
    refine ⟨fun x => a * f x, contDiff_const.mul hf_cd, ?_, ?_⟩
    · ext x
      have hr_le : (r : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
      rw [iteratedDeriv_const_mul a (hf_cd.contDiffAt.of_le hr_le), congrFun hf_d x]
      simp
    · rw [← hf_eq]
      apply Lp.ext
      filter_upwards [toL2_coeFn (hf_cd.continuous.const_mul a),
        Lp.coeFn_smul a (toL2 f hf_cd.continuous), toL2_coeFn hf_cd.continuous] with x h1 h2 h3
      simp only [Pi.smul_apply, smul_eq_mul] at h2
      rw [h1, h2, h3]

private lemma iteratedDeriv_comp_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m n : ℕ) (f : ℝ → E) :
    iteratedDeriv m (iteratedDeriv n f) = iteratedDeriv (m + n) f := by
  induction m with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, Nat.succ_add, iteratedDeriv_succ]

private lemma iteratedDeriv_eqOn_Icc_of_eqOn {f g : ℝ → ℂ} {n : ℕ}
    (hf : ContDiff ℝ (n : ℕ) f) (hg : ContDiff ℝ (n : ℕ) g)
    (heq : Set.EqOn f g (Set.Icc (0 : ℝ) 1)) :
    ∀ k ≤ n, Set.EqOn (iteratedDeriv k f) (iteratedDeriv k g) (Set.Icc (0 : ℝ) 1) := by
  intro k
  induction k with
  | zero => intro _; simpa [iteratedDeriv_zero] using heq
  | succ k ih =>
    intro hk
    have hprev := ih (Nat.le_of_succ_le hk)
    have hioo : Set.EqOn (iteratedDeriv (k + 1) f) (iteratedDeriv (k + 1) g) (Set.Ioo (0 : ℝ) 1) := by
      intro x hx
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hnhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
      exact (Filter.eventuallyEq_of_mem hnhds hprev).deriv_eq
    have hcf : Continuous (iteratedDeriv (k + 1) f) :=
      hf.continuous_iteratedDeriv (k + 1) (by exact_mod_cast hk)
    have hcg : Continuous (iteratedDeriv (k + 1) g) :=
      hg.continuous_iteratedDeriv (k + 1) (by exact_mod_cast hk)
    intro x hx
    have hcl : x ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; exact hx
    exact (isClosed_eq hcf hcg).closure_subset_iff.mpr hioo hcl

private lemma iteratedDeriv_ofReal_comp {f : ℝ → ℝ} (k : ℕ) :
    ∀ (n : ℕ), k ≤ n → ContDiff ℝ (n : ℕ) f →
      iteratedDeriv k (fun x : ℝ => (f x : ℂ)) = fun x => Complex.ofReal (iteratedDeriv k f x) := by
  induction k with
  | zero => intro _ _ _; ext x; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro n hk hf
    rw [iteratedDeriv_succ, ih n (Nat.le_of_succ_le hk) hf]
    ext x
    rw [iteratedDeriv_succ]
    have hd : HasDerivAt (iteratedDeriv k f) (deriv (iteratedDeriv k f) x) x :=
      (hf.differentiable_iteratedDeriv k (by exact_mod_cast (Nat.lt_of_succ_le hk)) x).hasDerivAt
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd).deriv

private lemma iteratedDeriv_re_expSum (r : ℕ) (w : ℂ) (c : Fin (2 * r) → ℂ) (k : ℕ) :
    iteratedDeriv k (fun x => (expSum r w c x).re) = fun x => (expSumDeriv r w c k x).re := by
  induction k with
  | zero => ext x; simp [iteratedDeriv_zero, expSumDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_expSumDeriv r w c k x)
    exact h1.deriv

private lemma contDiff_re_expSum (r : ℕ) (w : ℂ) (c : Fin (2 * r) → ℂ) (n : ℕ) :
    ContDiff ℝ (n : ℕ) (fun x => (expSum r w c x).re) :=
  Complex.reCLM.contDiff.comp (contDiff_expSum r w c n)

/-- **Exact Eigenspace Dimension Equality**: for every `r ≥ 1` and `w > 0`,
the real multiplicity of `(w ^ (2 * r))⁻¹` as an eigenvalue of `T_op r` equals the complex
nullity of the characteristic matrix `Nmat r (w : ℂ)`. -/
theorem finrank_eigSp_eq_nullity {r : ℕ} (hr : 1 ≤ r) {w : ℝ} (hw : 0 < w) :
    Module.finrank ℝ (eigSp r w) =
      Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (Nmat r (w : ℂ)))) := by
  rw [← finrank_kerReal_eq_finrank_ker hr w]
  have hw_ne : w ≠ 0 := hw.ne'
  have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_ne
  let gFun : (Fin (2 * r) → ℂ) → ℝ → ℝ := fun c x => (expSumDeriv r (w : ℂ) c r x).re
  have hgFun_cont : ∀ c, Continuous (gFun c) := fun c =>
    Complex.continuous_re.comp (continuous_expSumDeriv r (w : ℂ) c r)
  have hreal_val : ∀ (c : Fin (2 * r) → ℂ), J_conj r c = c → ∀ (k : ℕ) (x : ℝ),
      ((expSumDeriv r (w : ℂ) c k x).re : ℂ) = expSumDeriv r (w : ℂ) c k x := by
    intro c hc k x
    have hstar : star (expSumDeriv r (w : ℂ) c k x) = expSumDeriv r (w : ℂ) c k x := by
      rw [← expSumDeriv_J_conj hr w c k x, hc]
    exact Complex.conj_eq_iff_re.mp hstar
  -- Forward map `Φ : kerReal r w →ₗ[ℝ] eigSp r w`
  have hmem_eig : ∀ c ∈ kerReal r w, toL2 (gFun c) (hgFun_cont c) ∈ eigSp r w := by
    intro c ⟨hc_ker, hc_real⟩
    rw [mem_eigSp_iff, T_op_apply_eq_J1Adj_pow]
    let uFun : ℝ → ℝ := fun x => (expSum r (w : ℂ) c x).re
    have hu_cd : ContDiff ℝ ((2 * r : ℕ) : ℕ) uFun := contDiff_re_expSum r (w : ℂ) c (2 * r)
    have hu_cd_r : ContDiff ℝ (r : ℕ) uFun := hu_cd.of_le (by exact_mod_cast (by omega : r ≤ 2 * r))
    have hg_cd_r : ContDiff ℝ (r : ℕ) (gFun c) := by
      have heq : gFun c = iteratedDeriv r uFun := (iteratedDeriv_re_expSum r (w : ℂ) c r).symm
      rw [heq, contDiff_nat_iff_iteratedDeriv]
      refine ⟨fun k hk => ?_, fun m hm => ?_⟩
      · rw [iteratedDeriv_comp_iteratedDeriv]
        exact hu_cd.continuous_iteratedDeriv (k + r) (by exact_mod_cast (by omega : k + r ≤ 2 * r))
      · rw [iteratedDeriv_comp_iteratedDeriv]
        exact hu_cd.differentiable_iteratedDeriv (m + r) (by exact_mod_cast (by omega : m + r < 2 * r))
    have hg_deriv_r : iteratedDeriv r (gFun c) = fun x => (-1 : ℝ) ^ r * w ^ (2 * r) * uFun x := by
      ext x
      have h1 : iteratedDeriv r (gFun c) x = iteratedDeriv (r + r) uFun x := by
        rw [show gFun c = iteratedDeriv r uFun from (iteratedDeriv_re_expSum r (w : ℂ) c r).symm,
          iteratedDeriv_comp_iteratedDeriv]
      rw [h1, ← two_mul, iteratedDeriv_re_expSum]
      dsimp only
      rw [expSumDeriv_two_r hr (w : ℂ) c x]
      have hcast : (-1 : ℂ) ^ r * (w : ℂ) ^ (2 * r) = ((((-1 : ℝ) ^ r * w ^ (2 * r) : ℝ) : ℂ)) := by
        push_cast; rfl
      rw [hcast, Complex.re_ofReal_mul]
    have hg_van0 : ∀ j < r, iteratedDeriv j (gFun c) 0 = 0 := by
      intro j hj
      have h1 : iteratedDeriv j (gFun c) 0 = (expSumDeriv r (w : ℂ) c (r + j) 0).re := by
        rw [show gFun c = iteratedDeriv r uFun from (iteratedDeriv_re_expSum r (w : ℂ) c r).symm,
          iteratedDeriv_comp_iteratedDeriv, add_comm j r, iteratedDeriv_re_expSum]
      rw [h1, expSumDeriv_zero_eq_Nmat (w : ℂ) c ⟨j, hj⟩, congrFun hc_ker ⟨j, by omega⟩]
      simp
    have hg_van1 : ∀ j < r, iteratedDeriv j (gFun c) 1 = 0 := by
      intro j hj
      have h1 : iteratedDeriv j (gFun c) 1 = (expSumDeriv r (w : ℂ) c (r + j) 1).re := by
        rw [show gFun c = iteratedDeriv r uFun from (iteratedDeriv_re_expSum r (w : ℂ) c r).symm,
          iteratedDeriv_comp_iteratedDeriv, add_comm j r, iteratedDeriv_re_expSum]
      rw [h1, expSumDeriv_one_eq_Nmat (w : ℂ) c ⟨j, hj⟩, congrFun hc_ker ⟨r + j, by omega⟩]
      simp
    let uL2 : IntervalL2 0 1 := toL2 uFun hu_cd.continuous
    let gL2 : IntervalL2 0 1 := toL2 (gFun c) (hgFun_cont c)
    -- Step 1: `uL2 ∈ (polySubmodule r)ᗮ`
    have hu_orth : uL2 ∈ (polySubmodule r)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro q hq
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
      · rintro _ ⟨k, rfl⟩
        have hinner_eq : @inner ℝ _ _ (polyOf k.val) uL2 = ∫ x in (0 : ℝ)..1, x ^ k.val * uFun x := by
          rw [L2.inner_def]
          have hcongr : ∫ x, polyOf k.val x * uL2 x ∂(intervalMeasure 0 1) =
              ∫ x in Set.Ioo (0 : ℝ) 1, x ^ k.val * uFun x := by
            refine integral_congr_ae ?_
            filter_upwards [toL2_coeFn (continuous_pow k.val), toL2_coeFn hu_cd.continuous] with x h1 h2
            rw [show polyOf k.val x = x ^ k.val from h1, h2]
          have hinner' : ∫ x, @inner ℝ _ _ (polyOf k.val x) (uL2 x) ∂(intervalMeasure 0 1) =
              ∫ x, polyOf k.val x * uL2 x ∂(intervalMeasure 0 1) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x => Real.inner_apply _ _)
          rw [hinner', hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
        rw [hinner_eq]
        have hibp := integral_pow_mul_iteratedDeriv_eq k.val r k.isLt hg_cd_r hg_van1
        rw [hg_van0 (r - 1 - k.val) (by omega), mul_zero] at hibp
        have hpull : ∫ x in (0 : ℝ)..1, x ^ k.val * iteratedDeriv r (gFun c) x =
            ((-1 : ℝ) ^ r * w ^ (2 * r)) * ∫ x in (0 : ℝ)..1, x ^ k.val * uFun x := by
          rw [hg_deriv_r, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x _ => by ring
        rw [hpull] at hibp
        have hcoeff_ne : (-1 : ℝ) ^ r * w ^ (2 * r) ≠ 0 :=
          mul_ne_zero (pow_ne_zero r (by norm_num)) (pow_ne_zero (2 * r) hw_ne)
        exact (mul_eq_zero.mp hibp).resolve_left hcoeff_ne
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro a x _ hx; rw [real_inner_smul_left, hx, mul_zero]
    -- Step 2: `K_op r gL2 = uL2`
    have hK_eq : K_op r gL2 = uL2 := by
      obtain ⟨p, hp_mem, hp_eq⟩ := I0_iter_iteratedDeriv r hu_cd_r
      have hg_toL2 : toL2 (iteratedDeriv r uFun) (hu_cd_r.continuous_iteratedDeriv r (le_refl _)) = gL2 := by
        apply Lp.ext
        filter_upwards [toL2_coeFn (hu_cd_r.continuous_iteratedDeriv r (le_refl _)),
          toL2_coeFn (hgFun_cont c)] with x h1 h2
        rw [h1, h2, iteratedDeriv_re_expSum]
      have hu_eq : uL2 = p + (J1 ^ r) gL2 := by
        have htmp : uL2 = toL2 uFun hu_cd_r.continuous := rfl
        rw [htmp, hp_eq, hg_toL2]
      have hJ_eq : (J1 ^ r) gL2 = uL2 - p := by rw [hu_eq]; abel
      have hPp : P_perp r p = 0 := by
        rw [P_perp_apply_eq_sub, P_poly, (Submodule.starProjection_eq_self_iff (K := polySubmodule r)).mpr hp_mem,
          sub_self]
      have hPu : P_perp r uL2 = uL2 :=
        (Submodule.starProjection_eq_self_iff (K := (polySubmodule r)ᗮ)).mpr hu_orth
      simp only [K_op, ContinuousLinearMap.comp_apply, hJ_eq, map_sub, hPu, hPp, sub_zero]
    -- Step 3: `(J1Adj ^ r) uL2 = (w ^ (2 * r))⁻¹ • gL2`
    have hJ1Adj_eq : (J1Adj ^ r) uL2 = ((w ^ (2 * r))⁻¹) • gL2 := by
      obtain ⟨hcd_I1, _, _, hL2_I1⟩ := I1_iter_props r hu_cd.continuous
      rw [← hL2_I1 hcd_I1.continuous]
      apply Lp.ext
      filter_upwards [toL2_coeFn hcd_I1.continuous, Lp.coeFn_smul ((w ^ (2 * r))⁻¹) gL2,
        toL2_coeFn (hgFun_cont c)] with x h1 h2 h3
      simp only [Pi.smul_apply, smul_eq_mul] at h2
      rw [h1, h2, h3]
      have hI1_scale : ∀ (m : ℕ) (a : ℝ) (f : ℝ → ℝ) (x : ℝ),
          (I1^[m] (fun t => a * f t)) x = a * (I1^[m] f) x := by
        intro m a
        induction m with
        | zero => intro f x; rfl
        | succ m ihm =>
          intro f x
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          change ∫ t in x..(1 : ℝ), (I1^[m] (fun t => a * f t)) t =
            a * ∫ t in x..(1 : ℝ), (I1^[m] f) t
          have hcongr : Set.EqOn (I1^[m] (fun t => a * f t)) (fun t => a * (I1^[m] f) t) (Set.uIcc x 1) :=
            fun t _ => ihm f t
          rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
      have h1' := I1_iter_iteratedDeriv r hg_cd_r hg_van1 x
      rw [hg_deriv_r, hI1_scale r ((-1 : ℝ) ^ r * w ^ (2 * r)) uFun x] at h1'
      have hneg_ne : (-1 : ℝ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
      have hw_pow_ne : w ^ (2 * r) ≠ 0 := pow_ne_zero (2 * r) hw_ne
      have hmul : w ^ (2 * r) * (I1^[r] uFun) x = gFun c x := by
        apply mul_left_cancel₀ hneg_ne
        linarith [h1']
      rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hw_pow_ne, one_mul]
    rw [hK_eq, hJ1Adj_eq]
  let Φ : kerReal r w →ₗ[ℝ] eigSp r w :=
    { toFun := fun c => ⟨toL2 (gFun c.1) (hgFun_cont c.1), hmem_eig c.1 c.2⟩
      map_add' := fun c₁ c₂ => by
        apply Subtype.ext
        change toL2 (gFun (c₁.1 + c₂.1)) (hgFun_cont (c₁.1 + c₂.1)) =
          toL2 (gFun c₁.1) (hgFun_cont c₁.1) + toL2 (gFun c₂.1) (hgFun_cont c₂.1)
        apply Lp.ext
        filter_upwards [toL2_coeFn (hgFun_cont (c₁.1 + c₂.1)),
          Lp.coeFn_add (toL2 (gFun c₁.1) (hgFun_cont c₁.1)) (toL2 (gFun c₂.1) (hgFun_cont c₂.1)),
          toL2_coeFn (hgFun_cont c₁.1), toL2_coeFn (hgFun_cont c₂.1)] with x h1 h2 h3 h4
        simp only [Pi.add_apply] at h2
        rw [h1, h2, h3, h4]
        dsimp only [gFun, expSumDeriv]
        rw [← Complex.add_re, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply]; ring
      map_smul' := fun a c => by
        apply Subtype.ext
        change toL2 (gFun (a • c.1)) (hgFun_cont (a • c.1)) = a • toL2 (gFun c.1) (hgFun_cont c.1)
        apply Lp.ext
        filter_upwards [toL2_coeFn (hgFun_cont (a • c.1)),
          Lp.coeFn_smul a (toL2 (gFun c.1) (hgFun_cont c.1)),
          toL2_coeFn (hgFun_cont c.1)] with x h1 h2 h3
        simp only [Pi.smul_apply, smul_eq_mul] at h2
        rw [h1, h2, h3]
        dsimp only [gFun, expSumDeriv]
        rw [← Complex.re_ofReal_mul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by
          simp only [Pi.smul_apply, Complex.real_smul]; ring }
  -- Injectivity of `Φ`
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hL2_0 : toL2 (gFun c.1) (hgFun_cont c.1) = toL2 (fun _ => (0 : ℝ)) continuous_const := by
      have h0 : toL2 (gFun c.1) (hgFun_cont c.1) = 0 := congrArg Subtype.val hc
      rw [h0]
      apply Lp.ext
      filter_upwards [Lp.coeFn_zero ℝ 2 (intervalMeasure 0 1), toL2_coeFn continuous_const] with x h1 h2
      rw [h1, h2]; rfl
    have hae : toL2 (gFun c.1) (hgFun_cont c.1) =ᵐ[intervalMeasure 0 1] (fun _ => (0 : ℝ)) := by
      rw [hL2_0]; exact toL2_coeFn continuous_const
    have hEqIcc : Set.EqOn (gFun c.1) (fun _ => (0 : ℝ)) (Set.Icc (0 : ℝ) 1) := by
      refine eqOn_Icc_of_ae_eq_intervalMeasure (hgFun_cont c.1) continuous_const ?_
      filter_upwards [toL2_coeFn (hgFun_cont c.1), hae] with x h1 h2
      exact h1.symm.trans h2
    have hexp0 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        ∑ j : Fin (2 * r), (c.1 j * ((w : ℂ) * zeta r j.val) ^ r) *
          Complex.exp (((w : ℂ) * zeta r j.val) * (x : ℂ)) = 0 := by
      intro x hx
      have h1 : expSumDeriv r (w : ℂ) c.1 r x = ((gFun c.1 x : ℝ) : ℂ) :=
        (hreal_val c.1 c.2.2 r x).symm
      rw [hEqIcc hx, Complex.ofReal_zero] at h1
      exact h1
    have hα_inj : Set.InjOn (fun j : Fin (2 * r) => (w : ℂ) * zeta r j.val)
        ((Finset.univ : Finset (Fin (2 * r))) : Set (Fin (2 * r))) :=
      fun i _ j _ hij => zeta_injOn hr (mul_left_cancel₀ hwC hij)
    have hcoeff0 := exp_linear_independent_Icc Finset.univ
      (fun j : Fin (2 * r) => (w : ℂ) * zeta r j.val)
      (fun j : Fin (2 * r) => c.1 j * ((w : ℂ) * zeta r j.val) ^ r)
      hα_inj hexp0
    apply Subtype.ext
    ext j
    have hj := hcoeff0 j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hj).resolve_right (pow_ne_zero r (mul_ne_zero hwC (zeta_ne_zero r j.val)))
  -- Surjectivity of `Φ`
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨g, hg⟩
    have hg_eig : T_op r g = ((w ^ (2 * r))⁻¹) • g := (mem_eigSp_iff r w g).mp hg
    rw [T_op_apply_eq_J1Adj_pow] at hg_eig
    let u : IntervalL2 0 1 := K_op r g
    have hu_orth : u ∈ (polySubmodule r)ᗮ := K_op_mem_orthogonal r g
    obtain ⟨pFun, hp_cd, hp_deriv, hp_L2⟩ :=
      exists_poly_rep (Submodule.starProjection_apply_mem (polySubmodule r) ((J1 ^ r) g))
    have hp_L2' : toL2 pFun hp_cd.continuous = P_poly r ((J1 ^ r) g) := hp_L2
    -- Continuous representative `u₀` of `u = (J1 ^ r) g - P_poly r ((J1 ^ r) g)`
    obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    let u₀ : ℝ → ℝ := fun x => J1Fun ((J1 ^ r') g) x - pFun x
    have hu₀_cont : Continuous u₀ := (continuous_J1Fun _).sub hp_cd.continuous
    have hu₀_L2 : toL2 u₀ hu₀_cont = u := by
      have hJ_split : (J1 ^ r) g = J1 ((J1 ^ r') g) := by
        rw [hr', pow_succ']; rfl
      have hu_sub : u = J1 ((J1 ^ r') g) - P_poly r ((J1 ^ r) g) := by
        simp only [u, K_op, ContinuousLinearMap.comp_apply, P_perp_apply_eq_sub, hJ_split]
      rw [hu_sub, ← hp_L2']
      apply Lp.ext
      filter_upwards [toL2_coeFn hu₀_cont,
        Lp.coeFn_sub (J1 ((J1 ^ r') g)) (toL2 pFun hp_cd.continuous),
        J1_coeFn ((J1 ^ r') g), toL2_coeFn hp_cd.continuous] with x h1 h2 h3 h4
      simp only [Pi.sub_apply] at h2
      rw [h1, h2, h3, h4]
    -- Bootstrap 1: `g_c = w^(2r) * I1^[r] u₀` is `C^r` and represents `g`
    obtain ⟨hI1_cd, hI1_van, hI1_deriv, hI1_L2⟩ := I1_iter_props r hu₀_cont
    let g_c : ℝ → ℝ := fun x => w ^ (2 * r) * (I1^[r] u₀) x
    have hgc_cd : ContDiff ℝ (r : ℕ) g_c := contDiff_const.mul hI1_cd
    have hgc_L2 : toL2 g_c hgc_cd.continuous = g := by
      have h1 : toL2 g_c hgc_cd.continuous = (w ^ (2 * r)) • toL2 (I1^[r] u₀) hI1_cd.continuous := by
        apply Lp.ext
        filter_upwards [toL2_coeFn hgc_cd.continuous,
          Lp.coeFn_smul (w ^ (2 * r)) (toL2 (I1^[r] u₀) hI1_cd.continuous),
          toL2_coeFn hI1_cd.continuous] with x ha hb hc
        simp only [Pi.smul_apply, smul_eq_mul] at hb
        rw [ha, hb, hc]
      rw [h1, hI1_L2 hI1_cd.continuous, hu₀_L2, show (J1Adj ^ r) u = ((w ^ (2 * r))⁻¹) • g from hg_eig,
        smul_smul, mul_inv_cancel₀ (pow_ne_zero (2 * r) hw_ne), one_smul]
    have hgc_van1 : ∀ j < r, iteratedDeriv j g_c 1 = 0 := by
      intro j hj
      have hj_le : (j : WithTop ℕ∞) ≤ (r : ℕ) := by exact_mod_cast hj.le
      rw [show g_c = fun x => w ^ (2 * r) * (I1^[r] u₀) x from rfl,
        iteratedDeriv_const_mul (w ^ (2 * r)) (hI1_cd.contDiffAt.of_le hj_le),
        hI1_van j hj, mul_zero]
    have hgc_deriv : iteratedDeriv r g_c = fun x => (-1 : ℝ) ^ r * w ^ (2 * r) * u₀ x := by
      ext x
      rw [show g_c = fun t => w ^ (2 * r) * (I1^[r] u₀) t from rfl,
        iteratedDeriv_const_mul (w ^ (2 * r)) hI1_cd.contDiffAt, hI1_deriv]
      ring
    -- Bootstrap 2: `u_c = I0^[r] g_c - pFun` is `C^{2r}`, represents `u`, and equals `u₀` on `[0, 1]`
    obtain ⟨hI0_cd, hI0_deriv, hI0_L2⟩ := I0_iter_props r r hgc_cd
    let u_c : ℝ → ℝ := fun x => (I0^[r] g_c) x - pFun x
    have huc_cd : ContDiff ℝ ((2 * r : ℕ) : ℕ) u_c := by
      have h1 : ContDiff ℝ ((2 * r : ℕ) : ℕ) (I0^[r] g_c) := by simpa [two_mul] using hI0_cd
      have h2 : ContDiff ℝ ((2 * r : ℕ) : ℕ) pFun := hp_cd.of_le (WithTop.coe_le_coe.mpr le_top)
      exact h1.sub h2
    have huc_deriv_r : iteratedDeriv r u_c = g_c := by
      ext x
      have hr_le1 : (r : WithTop ℕ∞) ≤ ((r + r : ℕ) : ℕ) := by exact_mod_cast (by omega : r ≤ r + r)
      have hr_le2 : (r : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
      rw [show u_c = I0^[r] g_c - pFun from rfl,
        iteratedDeriv_sub (hI0_cd.contDiffAt.of_le hr_le1) (hp_cd.contDiffAt.of_le hr_le2),
        hI0_deriv, congrFun hp_deriv x, Pi.zero_apply, sub_zero]
    have huc_L2 : toL2 u_c huc_cd.continuous = u := by
      have hJ_eq_I0 : (J1 ^ r) g = toL2 (I0^[r] g_c) hI0_cd.continuous := by
        rw [hI0_L2 hI0_cd.continuous, hgc_L2]
      have hu_sub : u = toL2 (I0^[r] g_c) hI0_cd.continuous - toL2 pFun hp_cd.continuous := by
        rw [hp_L2', ← hJ_eq_I0]
        simp only [u, K_op, ContinuousLinearMap.comp_apply, P_perp_apply_eq_sub]
      rw [hu_sub]
      apply Lp.ext
      filter_upwards [toL2_coeFn huc_cd.continuous,
        Lp.coeFn_sub (toL2 (I0^[r] g_c) hI0_cd.continuous) (toL2 pFun hp_cd.continuous),
        toL2_coeFn hI0_cd.continuous, toL2_coeFn hp_cd.continuous] with x h1 h2 h3 h4
      simp only [Pi.sub_apply] at h2
      rw [h1, h2, h3, h4]
    have huc_eq_u₀ : Set.EqOn u_c u₀ (Set.Icc (0 : ℝ) 1) := by
      refine eqOn_Icc_of_ae_eq_intervalMeasure huc_cd.continuous hu₀_cont ?_
      have heq : toL2 u_c huc_cd.continuous = toL2 u₀ hu₀_cont := huc_L2.trans hu₀_L2.symm
      filter_upwards [toL2_coeFn huc_cd.continuous, toL2_coeFn hu₀_cont] with x h1 h2
      rw [← h1, heq, h2]
    -- Boundary conditions at `0` from `u ∈ (polySubmodule r)ᗮ`
    have hgc_van0 : ∀ j < r, iteratedDeriv j g_c 0 = 0 := by
      intro j hj
      let k := r - 1 - j
      have hk : k < r := by omega
      have hinner0 : @inner ℝ _ _ (polyOf k) u = 0 :=
        (Submodule.mem_orthogonal _ _).mp hu_orth (polyOf k)
          (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
      have hint0 : ∫ x in (0 : ℝ)..1, x ^ k * u₀ x = 0 := by
        rw [← hu₀_L2, L2.inner_def] at hinner0
        have h1 : ∫ x, @inner ℝ _ _ (polyOf k x) (toL2 u₀ hu₀_cont x) ∂(intervalMeasure 0 1) =
            ∫ x in Set.Ioo (0 : ℝ) 1, x ^ k * u₀ x := by
          refine integral_congr_ae ?_
          filter_upwards [toL2_coeFn (continuous_pow k), toL2_coeFn hu₀_cont] with x ha hb
          rw [Real.inner_apply, show polyOf k x = x ^ k from ha, hb]
        rw [h1, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one] at hinner0
        exact hinner0
      have hibp := integral_pow_mul_iteratedDeriv_eq k r hk hgc_cd hgc_van1
      have hidx : r - 1 - k = j := by omega
      rw [hidx] at hibp
      have hlhs0 : ∫ x in (0 : ℝ)..1, x ^ k * iteratedDeriv r g_c x = 0 := by
        rw [hgc_deriv]
        have hpull : ∫ x in (0 : ℝ)..1, x ^ k * ((-1 : ℝ) ^ r * w ^ (2 * r) * u₀ x) =
            ((-1 : ℝ) ^ r * w ^ (2 * r)) * ∫ x in (0 : ℝ)..1, x ^ k * u₀ x := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x _ => by ring
        rw [hpull, hint0, mul_zero]
      rw [hlhs0] at hibp
      have hfac_ne : (-1 : ℝ) ^ (k + 1) * (k.factorial : ℝ) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      exact (mul_eq_zero.mp hibp.symm).resolve_left hfac_ne
    -- Apply `ode_2r_eq_expSum` to `fun x => (u_c x : ℂ)`
    let uℂ : ℝ → ℂ := fun x => (u_c x : ℂ)
    have huℂ_cd : ContDiff ℝ ((2 * r : ℕ) : ℕ) uℂ := Complex.ofRealCLM.contDiff.comp huc_cd
    have huℂ_ode : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        iteratedDeriv (2 * r) uℂ x = (-1 : ℂ) ^ r * (w : ℂ) ^ (2 * r) * uℂ x := by
      intro x hx
      rw [iteratedDeriv_ofReal_comp (2 * r) (2 * r) (le_refl _) huc_cd]
      dsimp only
      have h2r : iteratedDeriv (2 * r) u_c x = (-1 : ℝ) ^ r * w ^ (2 * r) * u_c x := by
        conv_lhs => rw [two_mul, ← iteratedDeriv_comp_iteratedDeriv, huc_deriv_r, hgc_deriv]
        dsimp only
        rw [huc_eq_u₀ hx]
      rw [h2r]
      dsimp only [uℂ]
      push_cast; ring
    obtain ⟨c, hc_eq⟩ := ode_2r_eq_expSum hr hw huℂ_cd huℂ_ode
    -- Show `J_conj r c = c`
    have hc_real : J_conj r c = c := by
      have hdiff0 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
          ∑ j : Fin (2 * r), (J_conj r c j - c j) * Complex.exp ((w : ℂ) * zeta r j.val * (x : ℂ)) = 0 := by
        intro x hx
        have h1 : expSum r (w : ℂ) (J_conj r c) x = expSum r (w : ℂ) c x := by
          rw [expSumDeriv_zero (r := r) (w := (w : ℂ)) (c := J_conj r c) |>.symm,
            expSumDeriv_J_conj hr w c 0 x, expSumDeriv_zero, ← hc_eq x hx]
          simp [uℂ]
        have h2 : expSum r (w : ℂ) (J_conj r c) x - expSum r (w : ℂ) c x = 0 := sub_eq_zero.mpr h1
        unfold expSum at h2
        rw [← Finset.sum_sub_distrib] at h2
        convert h2 using 1
        refine Finset.sum_congr rfl fun j _ => by ring
      have hα_inj : Set.InjOn (fun j : Fin (2 * r) => (w : ℂ) * zeta r j.val)
          ((Finset.univ : Finset (Fin (2 * r))) : Set (Fin (2 * r))) :=
        fun i _ j _ hij => zeta_injOn hr (mul_left_cancel₀ hwC hij)
      have h0 := exp_linear_independent_Icc Finset.univ
        (fun j : Fin (2 * r) => (w : ℂ) * zeta r j.val) (fun j => J_conj r c j - c j) hα_inj hdiff0
      ext j
      exact sub_eq_zero.mp (h0 j (Finset.mem_univ j))
    -- Derivatives of `uℂ` and `expSum r (w : ℂ) c` match on `[0, 1]`
    have hderiv_match : ∀ k ≤ 2 * r, Set.EqOn (iteratedDeriv k uℂ) (expSumDeriv r (w : ℂ) c k) (Set.Icc (0 : ℝ) 1) := by
      intro k hk
      have h1 := iteratedDeriv_eqOn_Icc_of_eqOn huℂ_cd (contDiff_expSum r (w : ℂ) c (2 * r)) hc_eq k hk
      simpa [iteratedDeriv_expSum] using h1
    -- Show `Nmat r (w : ℂ) *ᵥ c = 0`
    have hc_ker : Nmat r (w : ℂ) *ᵥ c = 0 := by
      ext i
      by_cases hi : i.val < r
      · have hm := hderiv_match (r + i.val) (by omega) ⟨le_refl 0, zero_le_one⟩
        rw [iteratedDeriv_ofReal_comp (r + i.val) (2 * r) (by omega) huc_cd, add_comm r i.val,
          ← iteratedDeriv_comp_iteratedDeriv, huc_deriv_r] at hm
        dsimp only at hm
        rw [hgc_van0 i.val hi, Complex.ofReal_zero, add_comm i.val r,
          expSumDeriv_zero_eq_Nmat (w : ℂ) c ⟨i.val, hi⟩] at hm
        have hi_eq : (⟨i.val, by omega⟩ : Fin (2 * r)) = i := Fin.ext rfl
        rw [hi_eq] at hm
        exact (mul_eq_zero.mp hm.symm).resolve_left (pow_ne_zero _ hwC)
      · let k : Fin r := ⟨i.val - r, by omega⟩
        have hm := hderiv_match (r + k.val) (by omega) ⟨zero_le_one, le_refl 1⟩
        rw [iteratedDeriv_ofReal_comp (r + k.val) (2 * r) (by omega) huc_cd, add_comm r k.val,
          ← iteratedDeriv_comp_iteratedDeriv, huc_deriv_r] at hm
        dsimp only at hm
        rw [hgc_van1 k.val k.isLt, Complex.ofReal_zero, add_comm k.val r,
          expSumDeriv_one_eq_Nmat (w : ℂ) c k] at hm
        have hi_eq : (⟨r + k.val, by omega⟩ : Fin (2 * r)) = i := Fin.ext (by simp [k]; omega)
        rw [hi_eq] at hm
        exact (mul_eq_zero.mp hm.symm).resolve_left (pow_ne_zero _ hwC)
    refine ⟨⟨c, ⟨hc_ker, hc_real⟩⟩, Subtype.ext ?_⟩
    -- Show `toL2 (gFun c) = g`
    change toL2 (gFun c) (hgFun_cont c) = g
    rw [← hgc_L2]
    apply Lp.ext
    filter_upwards [toL2_coeFn (hgFun_cont c), toL2_coeFn hgc_cd.continuous,
      ae_restrict_mem measurableSet_Ioo] with x h1 h2 hx
    rw [h1, h2]
    have hm := hderiv_match r (by omega) (Set.Ioo_subset_Icc_self hx)
    rw [iteratedDeriv_ofReal_comp r (2 * r) (by omega) huc_cd, huc_deriv_r] at hm
    dsimp only [gFun]
    rw [← hm, Complex.ofReal_re]
  exact (LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩).finrank_eq.symm

/-! ## Section 7: Final Assembly of Conjecture 1 (Bressan–Floater–Sande) -/

private lemma posZeroCount_eq_sum_eigSp {r : ℕ} (hr : 1 ≤ r) (Ω : ℝ) :
    ∃ S : Finset ℝ,
      (∀ w ∈ S, 0 < w ∧ w < Ω) ∧
      (∀ w : ℝ, 0 < w → w < Ω → eigSp r w ≠ ⊥ → w ∈ S) ∧
      posZeroCount r Ω = ∑ w ∈ S, Module.finrank ℝ (eigSp r w) := by
  classical
  let g : ℝ → ℕ := fun t => if 0 < t ∧ t < Ω then
    Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (Nmat r (t : ℂ)))) else 0
  have hg_fin : (Function.support g).Finite := posZeroCount_support_finite hr Ω
  let S : Finset ℝ := hg_fin.toFinset
  refine ⟨S, ?_, ?_, ?_⟩
  · intro w hw
    have hgw : g w ≠ 0 := Function.mem_support.mp (hg_fin.mem_toFinset.mp hw)
    by_contra hnot
    simp [g, hnot] at hgw
  · intro w hw0 hwΩ hne
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    have hfd : FiniteDimensional ℝ (eigSp r w) :=
      ContinuousLinearMap.finite_dimensional_eigenspace (isCompactOperator_T_op hr) _
        (inv_ne_zero (pow_ne_zero _ hw0.ne'))
    have hpos : 0 < Module.finrank ℝ (eigSp r w) := by
      by_contra hle
      have h0 : Module.finrank ℝ (eigSp r w) = 0 := by omega
      exact hne (Submodule.finrank_eq_zero.mp h0)
    rw [finrank_eigSp_eq_nullity hr hw0] at hpos
    simp only [g, if_pos (And.intro hw0 hwΩ)]
    omega
  · have hsum : posZeroCount r Ω = ∑ w ∈ S, g w :=
      finsum_eq_sum_of_support_subset g (fun t ht => hg_fin.mem_toFinset.mpr ht)
    rw [hsum]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hgw : g w ≠ 0 := Function.mem_support.mp (hg_fin.mem_toFinset.mp hw)
    have hI : 0 < w ∧ w < Ω := by by_contra hnot; simp [g, hnot] at hgw
    simp only [g, if_pos hI]
    exact (finrank_eigSp_eq_nullity hr hI.1).symm

theorem main_conjecture : ∀ (a b : ℝ), a < b → ∀ r : ℕ, 1 ≤ r →
    Tendsto (fun n : ℕ =>
      |Real.rpow (OMA.S_arxiv_1909_13736.width a b r n) (-(1 : ℝ) / r) -
        ((n : ℝ) - ((r : ℝ) - 1) / 2) * Real.pi / (b - a)|)
      atTop (𝓝 0) := by
  intro a b hab r hr
  have hba : 0 < b - a := sub_pos.mpr hab
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε : ℝ := min (Real.pi / 8) ((b - a) * δ / 2)
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_pi : ε < Real.pi / 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
  have hε_δ : ε / (b - a) < δ := by
    rw [div_lt_iff₀ hba]
    have hle : ε ≤ (b - a) * δ / 2 := min_le_right _ _
    have hprod : 0 < (b - a) * δ := mul_pos hba hδ
    linarith
  obtain ⟨M₀, hM₀⟩ := phase_A_master hr hε0 hε_pi
  refine ⟨max (M₀ + r) (r + 1), fun n hn => ?_⟩
  have hn_M₀ : M₀ + r ≤ n := le_trans (le_max_left _ _) hn
  have hn_r : r + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hrn : r ≤ n := by omega
  let M : ℕ := n - r + 1
  have hM_ge : M₀ ≤ M := by omega
  have hM_pos : 1 ≤ M := by omega
  have hc_eq : ((M : ℝ) + ((r : ℝ) - 1) / 2) * Real.pi =
      ((n : ℝ) - ((r : ℝ) - 1) / 2) * Real.pi := by
    have hM_cast : (M : ℝ) = (n : ℝ) - (r : ℝ) + 1 := by
      dsimp only [M]
      rw [Nat.cast_add, Nat.cast_sub hrn, Nat.cast_one]
    rw [hM_cast]; ring
  let c_n : ℝ := ((n : ℝ) - ((r : ℝ) - 1) / 2) * Real.pi
  let Ω_lo : ℝ := c_n - ε
  let Ω_hi : ℝ := c_n + ε
  have hc_ge_pi : Real.pi ≤ c_n := by
    dsimp only [c_n]
    rw [← hc_eq]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith [Real.pi_pos]
  have hΩlo_pos : 0 < Ω_lo := by dsimp only [Ω_lo]; linarith [Real.pi_pos]
  have hΩhi_pos : 0 < Ω_hi := by dsimp only [Ω_hi]; linarith [Real.pi_pos]
  obtain ⟨hcnt_lo, hcnt_hi⟩ := hM₀ M hM_ge
  rw [hc_eq] at hcnt_lo hcnt_hi
  obtain ⟨S_lo, hSlo_b, hSlo_all, hSlo_sum⟩ := posZeroCount_eq_sum_eigSp hr Ω_lo
  obtain ⟨S_hi, hShi_b, _, hShi_sum⟩ := posZeroCount_eq_sum_eigSp hr Ω_hi
  have hw01_le : OMA.S_arxiv_1909_13736.width 0 1 r n ≤ (Ω_lo ^ r)⁻¹ := by
    refine width_zero_one_le_of_eigSp_sum_le hr hΩlo_pos S_lo hSlo_b hSlo_all ?_
    change r + ∑ w ∈ S_lo, Module.finrank ℝ (eigSp r w) ≤ n
    rw [← hSlo_sum]
    change r + posZeroCount r Ω_lo ≤ n
    rw [hcnt_lo]
    omega
  have hw01_ge : (Ω_hi ^ r)⁻¹ ≤ OMA.S_arxiv_1909_13736.width 0 1 r n := by
    refine width_zero_one_ge_of_eigSp_sum_ge hr hrn hΩhi_pos S_hi hShi_b ?_
    change n + 1 ≤ r + ∑ w ∈ S_hi, Module.finrank ℝ (eigSp r w)
    rw [← hShi_sum]
    change n + 1 ≤ r + posZeroCount r Ω_hi
    rw [hcnt_hi]
    omega
  have hres := width_eq_pow_mul_width_zero_one hab r n
  have hw_lo : ((b - a) / Ω_hi) ^ r ≤ OMA.S_arxiv_1909_13736.width a b r n := by
    rw [hres, div_pow, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hw01_ge (pow_nonneg hba.le r)
  have hw_hi : OMA.S_arxiv_1909_13736.width a b r n ≤ ((b - a) / Ω_lo) ^ r := by
    rw [hres, div_pow, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hw01_le (pow_nonneg hba.le r)
  have hrpow_pow : ∀ {x : ℝ}, 0 < x → (x ^ r) ^ (-(1 : ℝ) / (r : ℝ)) = x⁻¹ := by
    intro x hx
    rw [← Real.rpow_natCast x r, ← Real.rpow_mul hx.le]
    have hexp : (r : ℝ) * (-(1 : ℝ) / (r : ℝ)) = -1 := by field_simp [hr_ne]
    rw [hexp, Real.rpow_neg_one]
  have hexp_le0 : -(1 : ℝ) / (r : ℝ) ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hr_pos.le
  have hw_pos : 0 < OMA.S_arxiv_1909_13736.width a b r n :=
    lt_of_lt_of_le (pow_pos (div_pos hba hΩhi_pos) r) hw_lo
  have hrpow_ge : Ω_lo / (b - a) ≤ (OMA.S_arxiv_1909_13736.width a b r n) ^ (-(1 : ℝ) / r) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hw_pos hw_hi hexp_le0
    rw [hrpow_pow (div_pos hba hΩlo_pos), inv_div] at h1
    exact h1
  have hrpow_le : (OMA.S_arxiv_1909_13736.width a b r n) ^ (-(1 : ℝ) / r) ≤ Ω_hi / (b - a) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (pow_pos (div_pos hba hΩhi_pos) r) hw_lo hexp_le0
    rw [hrpow_pow (div_pos hba hΩhi_pos), inv_div] at h1
    exact h1
  have habs_le : |(OMA.S_arxiv_1909_13736.width a b r n) ^ (-(1 : ℝ) / r) - c_n / (b - a)| ≤
      ε / (b - a) := by
    rw [abs_le]
    have hlo' : Ω_lo / (b - a) = c_n / (b - a) - ε / (b - a) := by
      dsimp only [Ω_lo]; rw [sub_div]
    have hhi' : Ω_hi / (b - a) = c_n / (b - a) + ε / (b - a) := by
      dsimp only [Ω_hi]; rw [add_div]
    constructor <;> linarith
  rw [Real.dist_eq, sub_zero, abs_abs]
  exact lt_of_le_of_lt habs_le hε_δ

end ProofArxiv190913736

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_13736.main :=
  ProofArxiv190913736.main_conjecture
