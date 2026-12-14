import OMAStatements.S_arxiv_2505_02480

open MeasureTheory Set Filter

open scoped Topology ContDiff

open OMA.S_arxiv_2505_02480

def smoothCorePairs {d} (D : SmoothDomain d) : Set (D.L2 × D.L2) :=
  {p | ∃ a : Ambient d → ℝ, ContDiff ℝ ∞ a ∧
    let u := fun x => D.depth x * a x
    ∃ (h₁ : MemLp u 2 D.measure) (h₂ : MemLp (fun x => -lap u x + (0 : Ambient d → ℝ) x * u x) 2 D.measure), p = (h₁.toLp u, h₂.toLp _)}

def CoreRecovery : Prop := ∀ {d} (D : SmoothDomain d) (V : NonresonantPotential) , ∀ p ∈ smoothCorePairs D, ∃ q : ℝ → D.L2 × D.L2, (∀ᶠ e in 𝓝[>] 0, q e ∈ dirichletGraph D (scaledPotential D V e)) ∧ Tendsto q (𝓝[>] 0) (𝓝 p)

lemma closure_corePairs {d} (D : SmoothDomain d) : closure (smoothCorePairs D) = dirichletGraph D 0 := rfl

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
lemma pd_smooth {d} {f : Ambient d → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin d) : ContDiff ℝ ∞ (partialDeriv i f) := by
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
end

lemma DirichletResolvent.continuous
    {E : Type*} [NormedAddCommGroup E] {G : Set (E × E)} {R : E × E → E × E}
    (hR : DirichletResolvent G R) : Continuous R := by
  exact hR.lipschitz.continuous

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
lemma pd_mul {d} {f g : Ambient d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin d) : partialDeriv i (fun x => f x * g x) = fun x => f x * partialDeriv i g x + g x * partialDeriv i f x := by
  funext x
  have h := ((hf.differentiable (by simp) x).hasFDerivAt.mul
    (hg.differentiable (by simp) x).hasFDerivAt).fderiv
  rw [show (fun x => f x * g x) = f * g from rfl]
  simpa [partialDeriv] using congrArg (fun L : Ambient d →L[ℝ] ℝ => L (PiLp.single 2 i 1)) h
end

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
lemma pd_comp {d} {f : ℝ → ℝ} {g : Ambient d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin d) : partialDeriv i (f ∘ g) = fun x => deriv f (g x) * partialDeriv i g x := by
  funext x
  have h := ((hf.differentiable (by simp) (g x)).hasDerivAt.comp_hasFDerivAt x (hg.differentiable (by simp) x).hasFDerivAt).fderiv
  simp [partialDeriv, h]
end

lemma recovery_near (H : CoreRecovery) {d} (D : SmoothDomain d) (V : NonresonantPotential) {p} (hp : p ∈ dirichletGraph D 0) {r : ℝ} (hr : 0 < r) : ∀ᶠ e in 𝓝[>] 0, ∃ q ∈ dirichletGraph D (scaledPotential D V e), dist q p < r := by
  rw [← closure_corePairs, Metric.mem_closure_iff] at hp
  obtain ⟨z,hz,hzp⟩ := hp (r/2) (half_pos hr)
  obtain ⟨q,hq,ht⟩ := H D V z hz
  filter_upwards [hq, Metric.tendsto_nhds.mp ht (r/2) (half_pos hr)] with e he he'
  refine ⟨q e,he,lt_of_le_of_lt (dist_triangle _ z _) ?_⟩
  rw [dist_comm z p]; linarith

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
open OMA.S_arxiv_2505_02480
open scoped ContDiff
lemma pd_add {d} {f g : Ambient d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin d) : partialDeriv i (fun x => f x + g x) = fun x => partialDeriv i f x + partialDeriv i g x := by
  funext x
  rw [show (fun x => f x + g x) = f + g from rfl]
  simp [partialDeriv, fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
end

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
open OMA.S_arxiv_2505_02480
open scoped ContDiff
lemma lap_mul_profile {d} {f g : Ambient d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Ambient d) : lap (fun x => f x * g x) x = f x * lap g x + g x * lap f x + 2 * cross f g x := by
  unfold lap cross
  simp only [pd_mul hf hg, pd_add (hf.mul (pd_smooth hg _)) (hg.mul (pd_smooth hf _)), pd_mul hf (pd_smooth hg _), pd_mul hg (pd_smooth hf _), Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring
end

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
open OMA.S_arxiv_2505_02480
open scoped ContDiff
lemma lap_comp_profile {d} {f : ℝ → ℝ} {g : Ambient d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Ambient d) : lap (f ∘ g) x = deriv f (g x) * lap g x + deriv (deriv f) (g x) * cross g g x := by
  unfold lap cross
  have h : ContDiff ℝ ∞ (deriv f) := ContDiff.deriv' (by simpa using hf)
  simp only [pd_comp hf hg, show (fun x => deriv f (g x)) = deriv f ∘ g from rfl, pd_mul (h.comp hg) (pd_smooth hg _), pd_comp h hg, Function.comp_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  change partialDeriv i (fun y => (deriv f ∘ g) y * partialDeriv i g y) x = _
  rw [pd_mul (h.comp hg) (pd_smooth hg i) i, pd_comp h hg i]
  simp only [Function.comp_apply]
  ring
end

lemma graphApproxBound {E : Type*} [NormedAddCommGroup E] {G : Set (E × E)} {R : E × E → E × E} (hR : DirichletResolvent G R) (f u a b : E × E) {r : ℝ} (ha : dist a (u.1,f.1+u.2) < r) (hb : dist b (u.2,f.2-u.1) < r) (hag : a ∈ G) (hbg : b ∈ G) : dist (R f) u < 5*r := by
  rw [Prod.dist_eq, max_lt_iff] at ha hb
  let v : E × E := (a.2-b.1,b.2+a.1)
  have hv : dist v f < 2*r := by
    rw [Prod.dist_eq,max_lt_iff]; constructor
    · have h := dist_sub_sub_le a.2 b.1 (f.1+u.2) u.2
      simp only [add_sub_cancel_right] at h
      exact h.trans_lt (by linarith [ha.2,hb.1])
    · have h := dist_add_add_le b.2 a.1 (f.2-u.1) u.1
      simp only [sub_add_cancel] at h
      exact h.trans_lt (by linarith [ha.1,hb.2])
  have h1 := hR.lipschitz.dist_le_mul f v
  rw [dist_comm f v] at h1
  norm_num at h1
  have h2 : dist (R v) u < r := by
    rw [show R v = _ from hR.inverse a b hag hbg, Prod.dist_eq,max_lt_iff]; exact ⟨ha.1,hb.1⟩
  linarith [dist_triangle (R f) (R v) u]

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
open OMA.S_arxiv_2505_02480
open scoped ContDiff
open OMA.S_arxiv_2505_02480 Set Filter
noncomputable def scaledProfile (V : NonresonantPotential) (e t : ℝ) := e * V.solution (t / e)
end

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
open OMA.S_arxiv_2505_02480
open scoped ContDiff
open OMA.S_arxiv_2505_02480 Set Filter
lemma scaledProfile_smooth (V : NonresonantPotential) (e : ℝ) : ContDiff ℝ ∞ (scaledProfile V e) := contDiff_const.mul (V.smoothSolution.comp (contDiff_id.div_const e))
end

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
open OMA.S_arxiv_2505_02480
open scoped ContDiff
open OMA.S_arxiv_2505_02480 Set Filter
lemma scaledProfile_deriv (V : NonresonantPotential) {e : ℝ} (he : e ≠ 0) : deriv (scaledProfile V e) = fun t => deriv V.solution (t / e) := by
  funext t
  have h := (((V.smoothSolution.differentiable (by simp) (t/e)).hasDerivAt.comp t ((hasDerivAt_id t).div_const e)).const_mul e).deriv
  convert h using 1
  · rfl
  · field_simp
end

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
open OMA.S_arxiv_2505_02480
open scoped ContDiff
open OMA.S_arxiv_2505_02480 Set Filter
lemma scaledProfile_second (V : NonresonantPotential) {e : ℝ} (he : e ≠ 0) (t : ℝ) : deriv (deriv (scaledProfile V e)) t = deriv (deriv V.solution) (t / e) / e := by
  rw [scaledProfile_deriv V he]
  have hs : ContDiff ℝ ∞ (deriv V.solution) := ContDiff.deriv' (by simpa using V.smoothSolution)
  have h := ((hs.differentiable (by simp) (t/e)).hasDerivAt.comp t ((hasDerivAt_id t).div_const e)).deriv
  convert h using 1
  · rfl
  · ring
end

theorem main_of_coreRecovery (H : CoreRecovery) : ∀ (d : ℕ), 2 ≤ d → ∀ (D : SmoothDomain d) (V : NonresonantPotential) (R₀ : D.L2 × D.L2 → D.L2 × D.L2) (R : ℝ → D.L2 × D.L2 → D.L2 × D.L2), DirichletResolvent (dirichletGraph D 0) R₀ → (∀ ε > 0, DirichletResolvent (dirichletGraph D (scaledPotential D V ε)) (R ε)) → ∀ f, Tendsto (fun ε => R ε f) (𝓝[>] 0) (𝓝 (R₀ f)) := by
  intro d hd D V R₀ R h₀ hR f
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hr : 0 < δ/5 := by positivity
  filter_upwards [recovery_near H D V (h₀.inGraph f).1 hr, recovery_near H D V (h₀.inGraph f).2 hr, self_mem_nhdsWithin] with e h1 h2 he
  obtain ⟨a, ha, ha'⟩ := h1
  obtain ⟨b, hb, hb'⟩ := h2
  have := graphApproxBound (hR e he) f (R₀ f) a b ha' hb' ha hb
  linarith

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
open OMA.S_arxiv_2505_02480
open scoped ContDiff
open OMA.S_arxiv_2505_02480 Set Filter
lemma scaledProfile_cancel {d} (D : SmoothDomain d) (V : NonresonantPotential) {e : ℝ} (he : 0 < e) (hw : V.supportBound * e < D.collarWidth) {x} (hx : x ∈ D.carrier) : deriv (deriv (scaledProfile V e)) (D.depth x) * cross D.depth D.depth x = scaledPotential D V e x * scaledProfile V e (D.depth x) := by
  rw [scaledProfile_second V he.ne', V.equation _ (div_pos (D.positiveDepth x hx) he)]
  unfold scaledPotential scaledProfile
  by_cases h : min (D.depth x) (Metric.infDist x (frontier D.carrier)) < D.collarWidth
  · obtain ⟨h₁,h₂⟩ := D.collar x hx h
    rw [h₁, h₂]
    field_simp
  · have h' := le_min_iff.mp (le_of_not_gt h)
    rw [V.zeroOutside _ ((lt_div_iff₀ he).mpr (hw.trans_le h'.1)), V.zeroOutside _ ((lt_div_iff₀ he).mpr (hw.trans_le h'.2))]
    ring
end

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
open OMA.S_arxiv_2505_02480
open scoped ContDiff
open OMA.S_arxiv_2505_02480 Set Filter
lemma cross_comp_profile {d} {f : ℝ → ℝ} {g a : Ambient d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Ambient d) : cross (f ∘ g) a x = deriv f (g x) * cross g a x := by
  simp only [cross, pd_comp hf hg, Finset.mul_sum, mul_assoc]
end

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
open OMA.S_arxiv_2505_02480
open scoped ContDiff
open OMA.S_arxiv_2505_02480 Set Filter
lemma corrected_operator {d} (D : SmoothDomain d) (V : NonresonantPotential) {e : ℝ} (he : 0 < e) (hw : V.supportBound * e < D.collarWidth) {a : Ambient d → ℝ} (ha : ContDiff ℝ ∞ a) {x} (hx : x ∈ D.carrier) : let f := scaledProfile V e ∘ D.depth; -lap (fun y => f y * a y) x + scaledPotential D V e x * (f x * a x) = -f x * lap a x - deriv V.solution (D.depth x / e) * (lap D.depth x * a x + 2 * cross D.depth a x) := by
  dsimp only
  rw [lap_mul_profile ((scaledProfile_smooth V e).comp D.smoothDepth) ha, lap_comp_profile (scaledProfile_smooth V e) D.smoothDepth, cross_comp_profile (scaledProfile_smooth V e) D.smoothDepth, scaledProfile_cancel D V he hw hx, scaledProfile_deriv V he.ne']
  simp only [Function.comp_apply]
  ring
end

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
open OMA.S_arxiv_2505_02480
open scoped ContDiff
open OMA.S_arxiv_2505_02480 Set Filter
end

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
open OMA.S_arxiv_2505_02480
open scoped ContDiff
open OMA.S_arxiv_2505_02480 Set Filter
lemma scaledProfile_factor (V : NonresonantPotential) {e : ℝ} (he : e ≠ 0) (t : ℝ) : scaledProfile V e t = t * V.boundaryFactor (t / e) := by
  rw [scaledProfile, V.factor]; field_simp
end

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
open OMA.S_arxiv_2505_02480
open scoped ContDiff
open OMA.S_arxiv_2505_02480 Set Filter
lemma scaledProfile_affine_tail (V : NonresonantPotential) {e t : ℝ} (he : 0 < e) (ht : V.supportBound * e < t) : scaledProfile V e t = t + e * V.offset := by
  rw [scaledProfile, V.affineTail (t / e) ((lt_div_iff₀ he).mpr ht)]; field_simp
end

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
open OMA.S_arxiv_2505_02480
open scoped ContDiff
open OMA.S_arxiv_2505_02480 Set Filter
lemma solution_slope_tail (V : NonresonantPotential) {t : ℝ} (ht : V.supportBound < t) : deriv V.solution t = 1 := by
  have h : V.solution =ᶠ[𝓝 t] fun x => x + V.offset := (eventually_gt_nhds ht).mono fun x hx => V.affineTail x hx
  rw [h.deriv_eq]; simp
end

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
open OMA.S_arxiv_2505_02480
open scoped ContDiff
open OMA.S_arxiv_2505_02480 Set Filter
lemma profile_limits (V : NonresonantPotential) {t : ℝ} (ht : 0 < t) : Tendsto (fun e => scaledProfile V e t) (𝓝[>] 0) (𝓝 t) ∧ Tendsto (fun e => deriv V.solution (t/e)) (𝓝[>] 0) (𝓝 1) := by
  have h : ∀ᶠ e in 𝓝[>] (0:ℝ), V.supportBound * e < t := by
    have hh : Tendsto (fun e : ℝ => V.supportBound * e) (𝓝[>] 0) (𝓝 0) := by simpa using (tendsto_const_nhds (x := V.supportBound)).mul (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
    exact hh.eventually_lt_const ht
  constructor
  · have hh : Tendsto (fun e : ℝ => t + e * V.offset) (𝓝[>] 0) (𝓝 t) := by simpa using (tendsto_const_nhds (x := t)).add ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).mul_const V.offset)
    exact hh.congr' (by filter_upwards [h, self_mem_nhdsWithin] with e he hp using (scaledProfile_affine_tail V hp he).symm)
  · apply tendsto_const_nhds.congr'
    filter_upwards [h, self_mem_nhdsWithin] with e he hp using (solution_slope_tail V ((lt_div_iff₀ hp).mpr he)).symm
end

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
open OMA.S_arxiv_2505_02480
open scoped ContDiff
open OMA.S_arxiv_2505_02480 Set Filter
open Set Filter OMA.S_arxiv_2505_02480
lemma profile_halfline_bounds (V : NonresonantPotential) : ∃ C : ℝ, 1 ≤ C ∧ ∀ s ≥ (0:ℝ), |V.solution s - s| ≤ C ∧ |deriv V.solution s| ≤ C := by
  have hd : ContDiff ℝ ∞ (deriv V.solution) := ContDiff.deriv' (by simpa using V.smoothSolution)
  let F := fun s => |V.solution s - s| + |deriv V.solution s|
  have hc : Continuous F := (V.smoothSolution.continuous.sub continuous_id).abs.add hd.continuous.abs
  obtain ⟨m, hm, hm'⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr V.positiveBound.le) hc.continuousOn
  refine ⟨max (F m) (max 1 |V.offset|), (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro s hs
  by_cases h : s ≤ V.supportBound
  · have hle := (hm' (show s ∈ Icc 0 V.supportBound from ⟨hs,h⟩)).trans (le_max_left (F m) (max 1 |V.offset|))
    dsimp [F] at hle ⊢
    constructor <;> linarith [abs_nonneg (deriv V.solution s), abs_nonneg (V.solution s - s)]
  · rw [V.affineTail s (lt_of_not_ge h), solution_slope_tail V (lt_of_not_ge h)]
    simp only [add_sub_cancel_left, abs_one]
    exact ⟨(le_max_right _ _).trans (le_max_right _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
end

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
open OMA.S_arxiv_2505_02480
open scoped ContDiff
open OMA.S_arxiv_2505_02480 Set Filter
open Set Filter OMA.S_arxiv_2505_02480
lemma profile_eventually_tail (V : NonresonantPotential) {t : ℝ} (ht : 0 < t) : ∀ᶠ e in 𝓝[>] (0 : ℝ), V.supportBound * e < t := by
  have h : Tendsto (fun e : ℝ => V.supportBound * e) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := V.supportBound)).mul (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
  exact h.eventually_lt_const ht
end

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
open OMA.S_arxiv_2505_02480
open scoped ContDiff
open OMA.S_arxiv_2505_02480 Set Filter
open Set Filter OMA.S_arxiv_2505_02480
end

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
open OMA.S_arxiv_2505_02480
open scoped ContDiff
open OMA.S_arxiv_2505_02480 Set Filter
open Set Filter OMA.S_arxiv_2505_02480
end

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
open OMA.S_arxiv_2505_02480
open scoped ContDiff
open OMA.S_arxiv_2505_02480 Set Filter
open Set Filter OMA.S_arxiv_2505_02480
end

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
open OMA.S_arxiv_2505_02480
open scoped ContDiff
open OMA.S_arxiv_2505_02480 Set Filter
open Set Filter OMA.S_arxiv_2505_02480
open MeasureTheory Set OMA.S_arxiv_2505_02480
lemma domain_memLp {d} (D : SmoothDomain d) {f : Ambient d → ℝ} (hf : Continuous f) : MemLp f 2 D.measure := by
  have hfinite : IsFiniteMeasure D.measure := ⟨by simpa [SmoothDomain.measure] using (measure_mono (subset_closure : D.carrier ⊆ closure D.carrier)).trans_lt D.compactClosure.measure_lt_top⟩
  obtain ⟨m, hm, hmax⟩ := D.compactClosure.exists_isMaxOn (D.isConnected.nonempty.mono subset_closure) hf.norm.continuousOn
  apply (memLp_const (‖f m‖ : ℝ)).mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  exact hmax (subset_closure hx)
end

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
open OMA.S_arxiv_2505_02480
open scoped ContDiff
open OMA.S_arxiv_2505_02480 Set Filter
open Set Filter OMA.S_arxiv_2505_02480
open MeasureTheory Set OMA.S_arxiv_2505_02480
lemma lap_cont_profile {d} {f : Ambient d → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (lap f) := by
  exact continuous_finsetSum _ fun i _ => (pd_smooth (pd_smooth hf i) i).continuous
end

section
open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory
open scoped Topology ContDiff
open OMA.S_arxiv_2505_02480
open scoped ContDiff
open OMA.S_arxiv_2505_02480 Set Filter
open Set Filter OMA.S_arxiv_2505_02480
open MeasureTheory Set OMA.S_arxiv_2505_02480
lemma cross_cont_profile {d} {f g : Ambient d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : Continuous (cross f g) := by
  exact continuous_finsetSum _ fun i _ => (pd_smooth hf i).continuous.mul (pd_smooth hg i).continuous
end

open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory

open scoped Topology ContDiff

noncomputable def profLin {d} (D : SmoothDomain d) (V : NonresonantPotential) (e : ℝ) (b c : Ambient d → ℝ) (x : Ambient d) := scaledProfile V e (D.depth x) * b x + deriv V.solution (D.depth x / e) * c x

lemma profLin_cont {d} (D : SmoothDomain d) (V : NonresonantPotential) (e : ℝ) {b c : Ambient d → ℝ} (hb : Continuous b) (hc : Continuous c) : Continuous (profLin D V e b c) := by
  exact (((scaledProfile_smooth V e).continuous.comp D.smoothDepth.continuous).mul hb).add (((V.smoothSolution.continuous_deriv (by simp)).comp (D.smoothDepth.continuous.div_const e)).mul hc)

lemma profLin_lim {d} (D : SmoothDomain d) (V : NonresonantPotential) (b c : Ambient d → ℝ) {x} (hx : x ∈ D.carrier) : Tendsto (fun e => profLin D V e b c x) (𝓝[>] 0) (𝓝 (D.depth x * b x + c x)) := by
  obtain ⟨h₁,h₂⟩ := profile_limits V (D.positiveDepth x hx)
  simpa only [profLin, one_mul] using (h₁.mul_const (b x)).add (h₂.mul_const (c x))

open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory

open scoped Topology ContDiff

lemma profLin_bdd {d} (D : SmoothDomain d) (V : NonresonantPotential) {b c : Ambient d → ℝ} (hb : Continuous b) (hc : Continuous c) : ∃ M : ℝ, ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ x ∈ D.carrier, |profLin D V e b c x| ≤ M := by
  obtain ⟨C,hC,h⟩ := profile_halfline_bounds V
  let B := fun x => (D.depth x + C) * |b x| + C * |c x|
  have hB : Continuous B := ((D.smoothDepth.continuous.add continuous_const).mul hb.abs).add (continuous_const.mul hc.abs)
  obtain ⟨M,hM⟩ := (D.compactClosure.image hB).bddAbove
  refine ⟨M, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with e he he1
  change 0 < e at he
  intro x hx
  have ht := (D.positiveDepth x hx).le
  have hh := h (D.depth x / e) (div_nonneg ht he.le)
  have heq : scaledProfile V e (D.depth x) = D.depth x + e * (V.solution (D.depth x / e) - D.depth x / e) := by unfold scaledProfile; field_simp; ring
  have hs : |scaledProfile V e (D.depth x)| ≤ D.depth x + C := by
    rw [heq]
    grw [abs_add_le, abs_mul, abs_of_nonneg ht, abs_of_pos he, hh.1, he1.le]
    simp
  apply le_trans _ (hM (show B x ∈ B '' closure D.carrier from ⟨x, subset_closure hx, rfl⟩))
  unfold profLin B
  grw [abs_add_le, abs_mul, abs_mul, hs, hh.2]

open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory

open scoped Topology ContDiff

noncomputable def opC {d} (D : SmoothDomain d) (a : Ambient d → ℝ) (x : Ambient d) := -(lap D.depth x * a x + 2 * cross D.depth a x)

open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory

open scoped Topology ContDiff

lemma opC_cont {d} (D : SmoothDomain d) {a : Ambient d → ℝ} (ha : ContDiff ℝ ∞ a) : Continuous (opC D a) := by
  exact (((lap_cont_profile D.smoothDepth).mul ha.continuous).add (continuous_const.mul (cross_cont_profile D.smoothDepth ha))).neg

namespace OMA.S_arxiv_2505_02480
section
open MeasureTheory Set Filter
open scoped Topology ContDiff
open OMA.S_arxiv_2505_02480
lemma eventually_scaled_width {d : ℕ} (D : SmoothDomain d) (V : NonresonantPotential) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), V.supportBound * e < D.collarWidth :=
  profile_eventually_tail V D.positiveWidth
end
end OMA.S_arxiv_2505_02480

lemma corrected_in_graph {d} (D : SmoothDomain d) (V : NonresonantPotential) {a : Ambient d → ℝ} (ha : ContDiff ℝ ∞ a) (e : ℝ) (he : 0 < e) (hw : V.supportBound * e < D.collarWidth) (hu : MemLp (profLin D V e a 0) 2 D.measure) (hA : MemLp (profLin D V e (-lap a) (opC D a)) 2 D.measure) : (hu.toLp _,hA.toLp _) ∈ dirichletGraph D (scaledPotential D V e) := by
  let b := fun x => V.boundaryFactor (D.depth x / e) * a x
  have hbs : ContDiff ℝ ∞ b := (V.smoothFactor.comp (D.smoothDepth.div_const e)).mul ha
  let u := fun x => D.depth x * b x
  have heq : u = fun x => (scaledProfile V e ∘ D.depth) x * a x := by
    funext x; simp only [Function.comp_apply, scaledProfile_factor V he.ne', u, b]; ring
  have hf : profLin D V e a 0 = u := by rw [heq]; funext x; simp [profLin]
  have hg : profLin D V e (-lap a) (opC D a) =ᵐ[D.measure] fun x => -lap u x + scaledPotential D V e x * u x := by
    filter_upwards [show ∀ᵐ x ∂D.measure, x ∈ D.carrier from ae_restrict_mem D.isOpen.measurableSet] with x hx
    rw [heq, corrected_operator D V he hw ha hx]
    simp only [Function.comp_apply, profLin, Pi.neg_apply, opC]; ring
  have hf' : profLin D V e a 0 =ᵐ[D.measure] u := Filter.Eventually.of_forall (fun x => congrFun hf x)
  have h1 := hu.ae_eq hf'
  have h2 := hA.ae_eq hg
  apply subset_closure
  exact ⟨b,hbs,h1,h2,Prod.ext (hu.toLp_congr h1 hf') (hA.toLp_congr h2 hg)⟩

section
open MeasureTheory Set Filter
open scoped Topology ContDiff
open OMA.S_arxiv_2505_02480
open MeasureTheory Set Filter OMA.S_arxiv_2505_02480
open scoped Topology
lemma bounded_toLp_conv {d} (D : SmoothDomain d) {F : ℝ → Ambient d → ℝ} {g : Ambient d → ℝ}
    (hF : ∀ e, Continuous (F e)) (hg : Continuous g)
    (hb : ∃ M : ℝ, ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ x ∈ D.carrier, |F e x| ≤ M)
    (ht : ∀ x ∈ D.carrier, Tendsto (fun e => F e x) (𝓝[>] 0) (𝓝 (g x))) :
    Tendsto (fun e => (domain_memLp D (hF e)).toLp _) (𝓝[>] 0) (𝓝 ((domain_memLp D hg).toLp _)) := by
  haveI : IsFiniteMeasure D.measure := ⟨by simpa [SmoothDomain.measure] using (measure_mono (subset_closure : D.carrier ⊆ closure D.carrier)).trans_lt D.compactClosure.measure_lt_top⟩
  obtain ⟨M,hM⟩ := hb
  obtain ⟨K,hK⟩ := (D.compactClosure.image hg.abs).bddAbove
  have hae : ∀ᵐ x ∂D.measure, x ∈ D.carrier := ae_restrict_mem D.isOpen.measurableSet
  have hI : Tendsto (fun e => ∫ x, (F e x - g x)^2 ∂D.measure) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence (μ := D.measure) (f := fun _ => (0:ℝ)) (F := fun e x => (F e x - g x)^2) (fun _ => (M+K)^2)
      (.of_forall fun e => (((hF e).sub hg).pow 2).aestronglyMeasurable) (by
        filter_upwards [hM] with e he
        filter_upwards [hae] with x hx
        have hk := hK (show |g x| ∈ (fun y => |g y|) '' closure D.carrier from ⟨x,subset_closure hx,rfl⟩)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h := (abs_sub _ _).trans (add_le_add (he x hx) hk)
        nlinarith [sq_abs (F e x - g x),sq_nonneg (M+K-|F e x-g x|), mul_nonneg (sub_nonneg.mpr h) (abs_nonneg (F e x-g x))]) (integrable_const _) (by
        filter_upwards [hae] with x hx
        simpa using (((ht x hx).sub_const (g x)).pow 2))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := ((Real.continuousAt_rpow_const 0 (2:ℝ)⁻¹ (Or.inr (by norm_num))).tendsto.comp hI)
  convert h using 1
  · funext e
    rw [← MemLp.toLp_sub, Lp.norm_toLp, MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    · simp [Real.norm_eq_abs, Real.rpow_two, sq_abs, ENNReal.toReal_ofReal]
      exact Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _
    · exact (domain_memLp D (hF e)).sub (domain_memLp D hg)
  · norm_num
end

open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory

open scoped Topology ContDiff

noncomputable def profVec {d} (D : SmoothDomain d) (V : NonresonantPotential) {b c : Ambient d → ℝ} (hb : Continuous b) (hc : Continuous c) (e : ℝ) : D.L2 := (domain_memLp D (profLin_cont D V e hb hc)).toLp _

lemma profVec_pair_graph {d} (D : SmoothDomain d) (V : NonresonantPotential) {a : Ambient d → ℝ} (ha : ContDiff ℝ ∞ a) : ∀ᶠ e in 𝓝[>] (0:ℝ), (profVec D V ha.continuous (continuous_zero : Continuous (0 : Ambient d → ℝ)) e, profVec D V (lap_cont_profile ha).neg (opC_cont D ha) e) ∈ dirichletGraph D (scaledPotential D V e) := by
  filter_upwards [self_mem_nhdsWithin, eventually_scaled_width D V] with e he hw
  exact corrected_in_graph D V ha e he hw _ _

lemma freeOp_spec {d} (D : SmoothDomain d) {a : Ambient d → ℝ} (ha : ContDiff ℝ ∞ a) (x : Ambient d) : D.depth x * (-lap a) x + opC D a x = -lap (fun y => D.depth y * a y) x + (0 : Ambient d → ℝ) x * (D.depth x * a x) := by
  rw [lap_mul_profile D.smoothDepth ha]; simp only [opC, Pi.zero_apply, Pi.neg_apply]; ring

open OMA.S_arxiv_2505_02480 Set Filter MeasureTheory

open scoped Topology ContDiff

lemma profVec_lim {d} (D : SmoothDomain d) (V : NonresonantPotential) {b c g : Ambient d → ℝ} (hb : Continuous b) (hc : Continuous c) (hg : Continuous g) (h : ∀ x, D.depth x * b x + c x = g x) : Tendsto (profVec D V hb hc) (𝓝[>] 0) (𝓝 ((domain_memLp D hg).toLp g)) := by
  apply bounded_toLp_conv D (fun e => profLin_cont D V e hb hc) hg (profLin_bdd D V hb hc)
  intro x hx
  rw [← h x]
  exact profLin_lim D V b c hx

lemma v13_closing_core : CoreRecovery := by
  intro d D V p hp
  rcases hp with ⟨a,ha,h₁,h₂,rfl⟩
  refine ⟨_,profVec_pair_graph D V ha,?_⟩
  rw [nhds_prod_eq]
  apply Filter.Tendsto.prodMk
  · exact profVec_lim D V ha.continuous (continuous_zero : Continuous (0 : Ambient d → ℝ)) (D.smoothDepth.continuous.mul ha.continuous) (by simp)
  · have hg : Continuous (fun x => -lap (fun y => D.depth y * a y) x + (0 : Ambient d → ℝ) x * (D.depth x * a x)) := (lap_cont_profile (D.smoothDepth.mul ha)).neg.add (continuous_zero.mul (D.smoothDepth.continuous.mul ha.continuous))
    exact profVec_lim D V (lap_cont_profile ha).neg (opC_cont D ha) hg (freeOp_spec D ha)

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_02480.main := by
  exact main_of_coreRecovery v13_closing_core
