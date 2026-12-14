import OMAStatements.S_mo_404548
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Quaternion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
The counterexample is a smooth annulus in four dimensions. A radial biharmonic function on this
annulus has three concentric spheres in its zero set. Averaging an entire biharmonic function over
unit quaternion rotations preserves the Laplace equation and gives a radial function affine in the
squared radius. Its values at the three squared radii cannot approximate the prescribed values
zero, one, and zero.
-/

open Set Filter Topology Metric MeasureTheory
open scoped Laplacian RealInnerProductSpace Quaternion ContDiff Pointwise
noncomputable section
namespace OMA.S_mo_404548
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

private abbrev sqNorm (x : E) : ℝ := ‖x‖ ^ 2

private theorem lap_diag {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) :
    (Δ f) x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
  change (fderiv ℝ (fderiv ℝ f) x (b i)) (b i) =
    fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := by
    apply (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    norm_num
  let eval : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (b i)
  have he := (eval.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  exact (congrArg (fun p : E →L[ℝ] ℝ ↦ p (b i)) he).symm

private theorem smooth_lap {f : E → ℝ} {n : ℕ} (hf : ContDiff ℝ (↑(n + 2)) f) :
    ContDiff ℝ (↑n) (Δ f) := by
  let b := stdOrthonormalBasis ℝ E
  have h2 : ContDiff ℝ 2 f := hf.of_le (by exact_mod_cast Nat.le_add_left 2 n)
  have heq : (Δ f) = fun x ↦ ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i) :=
    funext fun x ↦ lap_diag h2.contDiffAt b
  rw [heq]
  apply ContDiff.sum
  intro i hi
  have hd1 : ContDiff ℝ (↑(n + 1)) (fderiv ℝ f) :=
    hf.fderiv_right (by norm_cast)
  have hd2 : ContDiff ℝ (↑n) (fderiv ℝ (fun y ↦ fderiv ℝ f y (b i))) :=
    ((ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp hd1).fderiv_right (by norm_cast)
  exact (ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp hd2

private theorem lap_isometry (e : E ≃ₗᵢ[ℝ] F) (f : F → ℝ) :
    Δ (f ∘ e) = (Δ f) ∘ e := by
  let b := stdOrthonormalBasis ℝ E
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (b.map e)]
  funext x
  apply Finset.sum_congr rfl
  intro i hi
  have he := e.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right f
    (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set F))
    (mem_univ (e x)) 2
  simp only [preimage_univ, iteratedFDerivWithin_univ] at he
  change iteratedFDeriv ℝ 2 (f ∘ ⇑e) x =
    (iteratedFDeriv ℝ 2 f (e x)).compContinuousLinearMap
      (fun _ ↦ e.toContinuousLinearEquiv.toContinuousLinearMap) at he
  rw [he]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    OrthonormalBasis.coe_map, Function.comp_apply]
  congr 1
  ext j
  fin_cases j <;> rfl

private theorem lap_radial {g : ℝ → ℝ} (x : E) (hg : ContDiffAt ℝ 2 g (sqNorm x)) :
    (Δ (g ∘ (sqNorm : E → ℝ))) x =
      4 * sqNorm x * deriv (deriv g) (sqNorm x) +
        2 * (Module.finrank ℝ E : ℝ) * deriv g (sqNorm x) := by
  let b := stdOrthonormalBasis ℝ E
  have hq : ContDiff ℝ 2 (sqNorm : E → ℝ) := contDiff_norm_sq ℝ
  have hdd : DifferentiableAt ℝ (deriv g) (sqNorm x) :=
    (hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [lap_diag (hg.comp x hq.contDiffAt) b]
  have heq (i : Fin (Module.finrank ℝ E)) :
      (fun y ↦ fderiv ℝ (g ∘ sqNorm) y (b i)) =ᶠ[𝓝 x]
        (fun y ↦ deriv g (sqNorm y) * (2 * ⟪y, b i⟫)) := by
    have hG : ∀ᶠ z in 𝓝 (sqNorm x), DifferentiableAt ℝ g z := by
      filter_upwards [hg.eventually (by norm_num : (2 : WithTop ℕ∞) ≠ ∞)] with z hz
      exact hz.differentiableAt (by norm_num)
    filter_upwards [hq.continuous.continuousAt.preimage_mem_nhds hG] with y hy
    have hy' : DifferentiableAt ℝ g (sqNorm y) := hy
    rw [(hy'.hasDerivAt.comp_hasFDerivAt y (hasStrictFDerivAt_norm_sq y).hasFDerivAt).fderiv]
    simp [innerSL_apply_apply]
  have hterm (i : Fin (Module.finrank ℝ E)) :
      fderiv ℝ (fun y ↦ fderiv ℝ (g ∘ sqNorm) y (b i)) x (b i) =
        (4 * deriv (deriv g) (sqNorm x)) * (⟪x, b i⟫ ^ 2) +
          (2 * deriv g (sqNorm x)) := by
    rw [(heq i).fderiv_eq]
    have hL : HasFDerivAt (fun y : E ↦ 2 * ⟪y, b i⟫) (2 • innerSL ℝ (b i)) x := by
      convert (2 • innerSL ℝ (b i)).hasFDerivAt using 1
      funext y
      simp [innerSL_apply_apply, real_inner_comm]
    have hD := hdd.hasDerivAt.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hh := (hD.mul hL).fderiv
    change fderiv ℝ (fun y ↦ deriv g (sqNorm y) * (2 * ⟪y, b i⟫)) x = _ at hh
    rw [hh]
    simp [innerSL_apply_apply, OrthonormalBasis.norm_eq_one]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [b.sum_sq_inner_left]
  ring


section CompactAverage

universe u

variable {E A G : Type u} {K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K]
  (μ : Measure K) [IsFiniteMeasure μ] (a : K → A)

private def average (f : E × A → G) (x : E) : G := ∫ k, f (x, a k) ∂μ

private def partialFDeriv (f : E × A → G) (p : E × A) : E →L[ℝ] G :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E A)

omit [ProperSpace E] [CompleteSpace G] in
private theorem smooth_partial {n : ℕ} {f : E × A → G}
    (hf : ContDiff ℝ (↑(n + 1)) f) : ContDiff ℝ (↑n) (partialFDeriv f) := by
  have hd : ContDiff ℝ (↑n) (fderiv ℝ f) := hf.fderiv_right (by norm_cast)
  exact ((ContinuousLinearMap.compL ℝ E (E × A) G).flip
    (ContinuousLinearMap.inl ℝ E A)).contDiff.comp hd

omit [NormedSpace ℝ G] [CompleteSpace G] in
private theorem integrable_compact {k : K → G} (hk : Continuous k) : Integrable k μ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  exact Integrable.of_bound hk.aestronglyMeasurable M (ae_of_all _ fun y ↦ hM y (mem_univ y))

omit [NormedSpace ℝ E] [NormedSpace ℝ A] [NormedSpace ℝ G] [CompleteSpace G]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] in
private theorem bound_joint {f : E × A → G} (ha : Continuous a) (hf : Continuous f) (x : E) :
    ∃ M : ℝ, ∀ y ∈ closedBall x 1, ∀ k : K, ‖f (y, a k)‖ ≤ M := by
  have hc : IsCompact (closedBall x 1 ×ˢ (univ : Set K)) :=
    (isCompact_closedBall x 1).prod isCompact_univ
  have hh : Continuous (fun p : E × K ↦ f (p.1, a p.2)) :=
    hf.comp (continuous_fst.prodMk (ha.comp continuous_snd))
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hh.continuousOn
  exact ⟨M, fun y hy k ↦ hM (y,k) ⟨hy, mem_univ k⟩⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ A] [CompleteSpace G] in
private theorem continuous_average {f : E × A → G} (ha : Continuous a) (hf : Continuous f) :
    Continuous (average μ a f) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨M, hM⟩ := bound_joint a ha hf x
  apply continuousAt_of_dominated (bound := fun _ ↦ M)
  · exact .of_forall fun y ↦ (hf.comp (continuous_const.prodMk ha)).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds x zero_lt_one] with y hy
    exact ae_of_all _ (hM y hy)
  · exact integrable_const _
  · exact ae_of_all _ fun k ↦ (hf.comp (continuous_id.prodMk continuous_const)).continuousAt

omit [ProperSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] in
private theorem hasFDerivAt_slice (c : A) (x : E) :
    HasFDerivAt (fun z : E ↦ (z, c)) (ContinuousLinearMap.inl ℝ E A) x := by
  have he : (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] A) =
      ContinuousLinearMap.inl ℝ E A := by
    ext z <;> rfl
  rw [← he]
  exact (hasFDerivAt_id x).prodMk (hasFDerivAt_const c x)

omit [CompleteSpace G] in
private theorem hasFDerivAt_average {f : E × A → G} (ha : Continuous a)
    (hf : ContDiff ℝ 1 f) (x : E) :
    HasFDerivAt (average μ a f) (average μ a (partialFDeriv f) x) x := by
  have hP : Continuous (partialFDeriv f) := (smooth_partial (n := 0) (by simpa using hf)).continuous
  obtain ⟨M, hM⟩ := bound_joint a ha hP x
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (closedBall_mem_nhds x zero_lt_one)
    (.of_forall fun y ↦ (hf.continuous.comp (continuous_const.prodMk ha)).aestronglyMeasurable)
    (integrable_compact μ (hf.continuous.comp (continuous_const.prodMk ha)))
    ((hP.comp (continuous_const.prodMk ha)).aestronglyMeasurable)
    (ae_of_all _ fun k y hy ↦ hM y hy k) (integrable_const M) ?_
  refine ae_of_all _ fun k y _ ↦ ?_
  exact ((hf.differentiable one_ne_zero _).hasFDerivAt.comp y (hasFDerivAt_slice (a k) y))

private theorem smooth_average {n : ℕ} {f : E × A → G} (ha : Continuous a)
    (hf : ContDiff ℝ (↑n) f) : ContDiff ℝ (↑n) (average μ a f) := by
  induction n generalizing G with
  | zero => simpa using continuous_average μ a ha hf.continuous
  | succ n ih =>
      have h1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_pos n)
      have hD : fderiv ℝ (average μ a f) = average μ a (partialFDeriv f) :=
        funext fun x ↦ (hasFDerivAt_average μ a ha h1 x).fderiv
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv, hD]
      refine ⟨fun x ↦ (hasFDerivAt_average μ a ha h1 x).differentiableAt, by simp, ?_⟩
      exact ih (smooth_partial hf)

end CompactAverage

section QuaternionAverage

private abbrev H := ℍ[ℝ]

private def pointAtSquaredRadius (r : ℝ) : H := Real.sqrt r • 1

private theorem sqNorm_pointAtSquaredRadius (r : ℝ) (hr : 0 ≤ r) :
    sqNorm (pointAtSquaredRadius r) = r := by
  simp [sqNorm, pointAtSquaredRadius, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg r), Real.sq_sqrt hr]

private theorem dimH : Module.finrank ℝ H = 4 := by
  rw [Quaternion.linearIsometryEquivTuple.toLinearEquiv.finrank_eq]
  simp

local instance : MeasurableSpace H := borel H
local instance : BorelSpace H := ⟨rfl⟩

private abbrev S := sphere (0 : H) 1

local instance : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

private def sphereMeasure : Measure S := (volume : Measure H).toSphere

local instance : IsFiniteMeasure sphereMeasure := by
  unfold sphereMeasure
  infer_instance

private theorem sphereMeasure_pos : 0 < sphereMeasure.real univ := by
  let : NeZero sphereMeasure := ⟨Measure.toSphere_ne_zero volume⟩
  exact measureReal_univ_pos

private theorem sphere_norm (a : S) : ‖(a : H)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp a.property

private def leftIso (a : S) : H ≃ₗᵢ[ℝ] H :=
  LinearIsometryEquiv.ofSurjective
    ⟨(ContinuousLinearMap.mul ℝ H (a : H)).toLinearMap, fun x ↦ by
      change ‖(a : H) * x‖ = ‖x‖
      rw [norm_mul, sphere_norm a, one_mul]⟩
    (fun x ↦ ⟨(a : H)⁻¹ * x, by
      change (a : H) * ((a : H)⁻¹ * x) = x
      have h : (a : H) ≠ 0 := norm_ne_zero_iff.mp (sphere_norm a ▸ one_ne_zero)
      rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]⟩)

private def rightIso (r : S) : H ≃ₗᵢ[ℝ] H :=
  LinearIsometryEquiv.ofSurjective
    ⟨((ContinuousLinearMap.mul ℝ H).flip (r : H)).toLinearMap, fun x ↦ by
      change ‖x * (r : H)‖ = ‖x‖
      rw [norm_mul, sphere_norm r, mul_one]⟩
    (fun x ↦ ⟨x * (r : H)⁻¹, by
      change (x * (r : H)⁻¹) * (r : H) = x
      have h : (r : H) ≠ 0 := norm_ne_zero_iff.mp (sphere_norm r ▸ one_ne_zero)
      rw [mul_assoc, inv_mul_cancel₀ h, mul_one]⟩)

private theorem leftIso_apply (a : S) (x : H) : leftIso a x = (a : H) * x := rfl

private theorem rightIso_apply (r : S) (x : H) : rightIso r x = x * (r : H) := rfl

private def sphereRight (r : S) : S ≃ₜ S where
  toFun a := ⟨rightIso r a, mem_sphere_zero_iff_norm.mpr
    ((rightIso r).norm_map _ |>.trans (sphere_norm a))⟩
  invFun a := ⟨(rightIso r).symm a, mem_sphere_zero_iff_norm.mpr
    ((rightIso r).symm.norm_map _ |>.trans (sphere_norm a))⟩
  left_inv a := Subtype.ext ((rightIso r).symm_apply_apply a)
  right_inv a := Subtype.ext ((rightIso r).apply_symm_apply a)
  continuous_toFun := ((rightIso r).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((rightIso r).symm.continuous.comp continuous_subtype_val).subtype_mk _

private theorem sphereRight_preserving (r : S) :
    MeasurePreserving (sphereRight r) sphereMeasure sphereMeasure := by
  refine ⟨(sphereRight r).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sphereRight r).continuous.measurable hs]
  unfold sphereMeasure
  rw [Measure.toSphere_apply' _ ((sphereRight r).continuous.measurable hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  let e := rightIso r
  have hvol (A : Set H) : volume (e '' A) = volume A := calc
    volume (e '' A) = (Measure.map e volume) (e '' A) := by rw [e.measurePreserving.map_eq]
    _ = volume A := by
      change (Measure.map e.toMeasurableEquiv volume) (e '' A) = _
      rw [e.toMeasurableEquiv.measurableEmbedding.map_apply,
        LinearIsometryEquiv.coe_toMeasurableEquiv, e.injective.preimage_image]
  rw [← hvol (Ioo (0 : ℝ) 1 • (Subtype.val '' ((sphereRight r) ⁻¹' s)))]
  congr 1
  have hS : e '' ((↑) '' ((sphereRight r) ⁻¹' s)) = (↑) '' s := by
    rw [Set.image_image]
    change (((↑) : S → H) ∘ sphereRight r) '' ((sphereRight r) ⁻¹' s) = _
    calc
      _ = (Subtype.val : S → H) '' ((sphereRight r) '' ((sphereRight r) ⁻¹' s)) := by
        simp only [Set.image_image, Function.comp_def]
      _ = _ := congrArg (fun A : Set S ↦ (Subtype.val : S → H) '' A)
        (Set.image_preimage_eq _ (sphereRight r).surjective)
  change e '' (Set.image2 (· • ·) (Ioo (0 : ℝ) 1) ((↑) '' ((sphereRight r) ⁻¹' s))) = _
  rw [Set.image_image2_distrib_right (g' := e) (fun (c : ℝ) (z : H) ↦ e.map_smul c z), hS]
  rfl

private def kernel (f : H → ℝ) (p : H × H) : ℝ := f (p.2 * p.1)

private def radialize (f : H → ℝ) : H → ℝ := average sphereMeasure Subtype.val (kernel f)

private theorem smooth_kernel {n : WithTop ℕ∞} {f : H → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (kernel f) := by
  apply hf.comp
  fun_prop

private theorem smooth_radialize {n : ℕ} {f : H → ℝ} (hf : ContDiff ℝ (↑n) f) :
    ContDiff ℝ (↑n) (radialize f) :=
  smooth_average sphereMeasure Subtype.val continuous_subtype_val (smooth_kernel hf)

private theorem radialize_radial (f : H → ℝ) (x y : H) (h : ‖x‖ = ‖y‖) :
    radialize f x = radialize f y := by
  by_cases hy : y = 0
  · have hx : x = 0 := by simpa [hy] using h
    rw [hx, hy]
  let r : S := ⟨x * y⁻¹, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_mul, norm_inv, h, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy)])⟩
  have hr : (r : H) * y = x := by
    change (x * y⁻¹) * y = x
    rw [mul_assoc, inv_mul_cancel₀ hy, mul_one]
  have he := (sphereRight_preserving r).integral_comp (sphereRight r).toMeasurableEquiv.measurableEmbedding
    (fun a : S ↦ f ((a : H) * y))
  change (∫ a : S, f (rightIso r a * y) ∂sphereMeasure) =
    ∫ a : S, f ((a : H) * y) ∂sphereMeasure at he
  simp_rw [rightIso_apply, mul_assoc, hr] at he
  exact he



private def directional (v : H) (f : H × H → ℝ) (p : H × H) : ℝ :=
  partialFDeriv f p v

private theorem smooth_directional (v : H) {n : ℕ} {f : H × H → ℝ}
    (hf : ContDiff ℝ (↑(n + 1)) f) :
    ContDiff ℝ (↑n) (directional v f) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (smooth_partial hf)

private theorem fderiv_radial_average (v : H) {f : H × H → ℝ} (hf : ContDiff ℝ 1 f) :
    (fun x ↦ fderiv ℝ (average sphereMeasure Subtype.val f) x v) =
      average sphereMeasure Subtype.val (directional v f) := by
  funext x
  rw [(hasFDerivAt_average sphereMeasure Subtype.val continuous_subtype_val hf x).fderiv]
  symm
  have hi : Integrable (fun a : S ↦ partialFDeriv f (x,a)) sphereMeasure :=
    integrable_compact sphereMeasure
      ((smooth_partial (n := 0) (by simpa using hf)).continuous.comp
        (continuous_const.prodMk continuous_subtype_val))
  exact (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hi

private theorem fderiv_slice (v : H) {f : H × H → ℝ} (hf : ContDiff ℝ 1 f) (a : H) :
    (fun x ↦ fderiv ℝ (fun z ↦ f (z,a)) x v) = fun x ↦ directional v f (x,a) := by
  funext x
  change fderiv ℝ (f ∘ (fun z : H ↦ (z,a))) x v = _
  rw [((hf.differentiable one_ne_zero _).hasFDerivAt.comp x (hasFDerivAt_slice a x)).fderiv]
  rfl

private theorem lap_radialize {f : H → ℝ} (hf : ContDiff ℝ 2 f) :
    (Δ (radialize f)) = radialize (Δ f) := by
  let K := kernel f
  let b := stdOrthonormalBasis ℝ H
  have hK : ContDiff ℝ 2 K := smooth_kernel hf
  have hK1 : ContDiff ℝ 1 K := hK.of_le (by norm_num)
  have hD (v : H) : ContDiff ℝ 1 (directional v K) :=
    smooth_directional (n := 1) v (by simpa using hK)
  have hDD (v : H) : Continuous (directional v (directional v K)) :=
    (smooth_directional (n := 0) v (by simpa using hD v)).continuous
  funext x
  rw [lap_diag (smooth_radialize (n := 2) (by simpa using hf)).contDiffAt b]
  change (∑ i, fderiv ℝ (fun y ↦ fderiv ℝ (average sphereMeasure Subtype.val K) y (b i)) x (b i)) =
    ∫ a : S, (Δ f) ((a : H) * x) ∂sphereMeasure
  simp_rw [fderiv_radial_average _ hK1]
  simp_rw [show ∀ v, fderiv ℝ (average sphereMeasure Subtype.val (directional v K)) x v =
    average sphereMeasure Subtype.val (directional v (directional v K)) x from fun v ↦
      congrFun (fderiv_radial_average v (hD v)) x]
  unfold average
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    refine ae_of_all _ fun a ↦ ?_
    have hSlice : (fun z ↦ K (z, (a : H))) = f ∘ leftIso a := by
      funext z
      simp [K, kernel, leftIso_apply]
    have hSl : ContDiff ℝ 2 (fun z ↦ K (z, (a : H))) :=
      hK.comp (by fun_prop)
    have hL := congrFun (lap_isometry (leftIso a) f) x
    rw [← hSlice, lap_diag hSl.contDiffAt b, Function.comp_apply, leftIso_apply] at hL
    simp_rw [fderiv_slice _ hK1 (a : H)] at hL
    simp_rw [show ∀ v, fderiv ℝ (fun z ↦ directional v K (z, (a : H))) x v =
      directional v (directional v K) (x, a) from fun v ↦
        congrFun (fderiv_slice v (hD v) a) x] at hL
    exact hL
  · intro i hi
    apply integrable_compact sphereMeasure
    exact (hDD (b i)).comp (continuous_const.prodMk continuous_subtype_val)

/-- A smooth radial harmonic function on all of four-dimensional Euclidean space is constant. -/
private theorem radial_harmonic_constant {f : H → ℝ} (hf : ContDiff ℝ 2 f)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) (hL : Δ f = 0) :
    ∀ x, f x = f 0 := by
  let F (r : ℝ) := f (r • (1 : H))
  let G (t : ℝ) := F (Real.sqrt t)
  have hF : ContDiff ℝ 2 F := hf.comp (by fun_prop)
  have hF' : ContDiff ℝ 1 (deriv F) := hF.deriv'
  have hfd := hF.differentiable (by norm_num)
  have hfd' := hF'.differentiable one_ne_zero
  have hrep : f = G ∘ sqNorm := by
    funext x
    apply hr
    change ‖x‖ = ‖Real.sqrt (‖x‖ ^ 2) • (1 : H)‖
    rw [Real.sqrt_sq (norm_nonneg x), norm_smul, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg x)]
  have hG (t : ℝ) (ht : 0 < t) : ContDiffAt ℝ 2 G t :=
    hF.contDiffAt.comp t (Real.contDiffAt_sqrt ht.ne')
  have hG' (t : ℝ) (ht : 0 < t) :
      deriv G t = deriv F (Real.sqrt t) / (2 * Real.sqrt t) := by
    have hs := Real.hasDerivAt_sqrt ht.ne'
    change deriv (F ∘ Real.sqrt) t = _
    rw [((hfd _).hasDerivAt.comp t hs).deriv]
    ring
  let P (r : ℝ) := r ^ 3 * deriv F r
  have hP : Continuous P := continuous_id.pow 3 |>.mul hF'.continuous
  have hPd : Differentiable ℝ P := (differentiable_id.pow 3).mul hfd'
  have hPeq : EqOn (deriv P) 0 (Ioi 0) := by
    intro r hr'
    have hr0 : 0 < r := hr'
    let x : H := r • 1
    have hq : sqNorm x = r ^ 2 := by
      simp [sqNorm, x, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    have hs : Real.sqrt (r ^ 2) = r := Real.sqrt_sq hr0.le
    have ht : 0 < r ^ 2 := sq_pos_of_pos hr0
    have h0 : (Δ f) x = 0 := congrFun hL x
    rw [hrep, lap_radial x (hG _ (hq.symm ▸ ht)), hq, dimH, hG' _ ht] at h0
    have hEq : deriv G =ᶠ[𝓝 (r ^ 2)] fun t ↦
        deriv F (Real.sqrt t) / (2 * Real.sqrt t) := by
      filter_upwards [Ioi_mem_nhds ht] with t ht'
      exact hG' _ ht'
    have hsd := Real.hasDerivAt_sqrt ht.ne'
    have den := hsd.const_mul 2
    have hnz : 2 * Real.sqrt (r ^ 2) ≠ 0 := by rw [hs]; positivity
    have hD := (((hfd' _).hasDerivAt.comp (r^2) hsd).div den hnz).deriv
    change deriv (fun t ↦ deriv F (Real.sqrt t) / (2 * Real.sqrt t)) (r^2) = _ at hD
    rw [hEq.deriv_eq, hD] at h0
    simp only [Function.comp_apply, hs] at h0
    have hE : deriv (deriv F) r + 3 * deriv F r / r = 0 := by
      convert h0 using 1
      field_simp [hr0.ne']
      ring
    change deriv (fun t ↦ t ^ 3 * deriv F t) r = 0
    have hP' := (((hasDerivAt_id r).pow 3).mul (hfd' r).hasDerivAt).deriv
    change deriv (fun t ↦ t ^ 3 * deriv F t) r = _ at hP'
    rw [hP']
    simp only [id_eq, Pi.pow_apply]
    calc
      _ = r^3 * (deriv (deriv F) r + 3 * deriv F r / r) := by
        field_simp [hr0.ne']
        ring
      _ = 0 := by rw [hE, mul_zero]
  obtain ⟨c, hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi (0 : ℝ)).isPreconnected hPd.differentiableOn hPeq
  have hc' : EqOn P (fun _ ↦ c) (closure (Ioi (0 : ℝ))) :=
    (show EqOn P (fun _ ↦ c) (Ioi (0 : ℝ)) from hc).closure hP continuous_const
  have hc0 : c = 0 := by
    have h := hc' (show (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) by rw [closure_Ioi]; exact mem_Ici.mpr le_rfl)
    simpa [P] using h.symm
  have hFzero : EqOn (deriv F) 0 (Ioi (0 : ℝ)) := by
    intro r hr
    have he := hc r hr
    rw [hc0] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (ne_of_gt hr))
  obtain ⟨d, hd⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi (0 : ℝ)).isPreconnected hfd.differentiableOn hFzero
  have hd' : EqOn F (fun _ ↦ d) (Ici (0 : ℝ)) := by
    rw [← closure_Ioi]
    exact (show EqOn F (fun _ ↦ d) (Ioi (0 : ℝ)) from hd).closure hF.continuous continuous_const
  intro x
  have hx : f x = F ‖x‖ := by
    apply hr
    simp [norm_smul]
  rw [hx, hd' (norm_nonneg x)]
  simpa [F] using (hd' (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)).symm

private theorem radialize_biharmonic {f : H → ℝ} (hf : ContDiff ℝ 4 f)
    (hL : Δ (Δ f) = 0) : ∃ a b : ℝ, ∀ x, radialize f x = a + b * sqNorm x := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hd : ContDiff ℝ 2 (Δ f) := smooth_lap (n := 2) (by simpa using hf)
  have hD : Δ (radialize (Δ f)) = 0 := by
    rw [lap_radialize hd, hL]
    funext x
    change (∫ _ : S, (0 : ℝ) ∂sphereMeasure) = 0
    exact integral_zero _ _
  have hc := radial_harmonic_constant
    (smooth_radialize (n := 2) (by simpa using hd)) (radialize_radial (Δ f)) hD
  let b : ℝ := radialize (Δ f) 0 / 8
  let v : H → ℝ := fun x ↦ radialize f x - b * sqNorm x
  have hR := smooth_radialize (n := 2) (by simpa using hf2)
  have hQ : ContDiff ℝ 2 (sqNorm : H → ℝ) := contDiff_norm_sq ℝ
  have hV : ContDiff ℝ 2 v := hR.sub (contDiff_const.mul hQ)
  have hLv : Δ v = 0 := by
    funext x
    have hq : (Δ (sqNorm : H → ℝ)) x = 8 := by
      have hq := lap_radial (g := id) x contDiffAt_id
      norm_num [dimH, Function.comp_def] at hq ⊢
      exact hq
    have h1 := hR.contDiffAt.laplacian_sub
      (contDiffAt_const.mul hQ.contDiffAt : ContDiffAt ℝ 2 (fun y : H ↦ b * sqNorm y) x)
    change _ = _ at h1
    rw [show v = radialize f - (fun y : H ↦ b * sqNorm y) from rfl, h1]
    have h2 := InnerProductSpace.laplacian_smul b (hQ.contDiffAt (x := x))
    change (Δ (fun y : H ↦ b * sqNorm y)) x = b * ((Δ (sqNorm : H → ℝ)) x) at h2
    simp only [Pi.zero_apply]
    rw [h2, hq, lap_radialize hf2, hc x]
    dsimp [b]
    ring
  have he := radial_harmonic_constant hV
    (fun x y h ↦ by simp only [v, radialize_radial f x y h, sqNorm, h]) hLv
  refine ⟨v 0, b, fun x ↦ ?_⟩
  have hx := he x
  dsimp [v] at hx ⊢
  linarith


section Annulus

private abbrev W := OMA.S_mo_404548.Space 2

private def shell : Set W := {x | (1 / 2 : ℝ) < sqNorm x ∧ sqNorm x < 5}

private theorem continuous_q : Continuous (sqNorm : W → ℝ) :=
  (contDiff_norm_sq ℝ (n := 0)).continuous

private theorem shell_open : IsOpen shell := by
  change IsOpen ({x : W | (1/2 : ℝ) < sqNorm x} ∩ {x : W | sqNorm x < 5})
  exact (isOpen_lt continuous_const continuous_q).inter
    (isOpen_lt continuous_q continuous_const)

private theorem shell_connected : IsConnected shell := by
  let P := Ioo (Real.sqrt (1/2)) (Real.sqrt 5) ×ˢ sphere (0 : W) 1
  have hI : (Real.sqrt (1/2 : ℝ)) < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrank : 1 < Module.rank ℝ W := by
    rw [← Module.finrank_eq_rank]
    norm_cast
    simp [W, OMA.S_mo_404548.Space]
  have hP : IsConnected P :=
    (isConnected_Ioo hI).prod (isPathConnected_sphere hrank (0 : W) zero_le_one).isConnected
  have hsmul : Continuous (fun p : ℝ × W ↦ p.1 • p.2) := by fun_prop
  have hEq : (fun p : ℝ × W ↦ p.1 • p.2) '' P = shell := by
    ext x
    constructor
    · rintro ⟨⟨r,v⟩, ⟨hr,hv⟩, rfl⟩
      have hv' : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
      have hr0 : 0 ≤ r := (Real.sqrt_nonneg _).trans hr.1.le
      have hr1 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)
      have hr2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
      change (1/2 : ℝ) < ‖r • v‖^2 ∧ ‖r • v‖^2 < 5
      rw [norm_smul, hv', mul_one, Real.norm_eq_abs, abs_of_nonneg hr0]
      constructor
      · nlinarith [mul_pos (sub_pos.mpr hr.1) (show 0 < r + Real.sqrt (1/2) by positivity)]
      · nlinarith [mul_pos (sub_pos.mpr hr.2) (show 0 < Real.sqrt 5 + r by positivity)]
    · intro hx
      change (1/2 : ℝ) < ‖x‖^2 ∧ ‖x‖^2 < 5 at hx
      have hx0 : 0 < ‖x‖ := by
        rcases (norm_nonneg x).eq_or_lt with h | h
        · rw [← h] at hx
          norm_num at hx
        · exact h
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · apply (Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1/2) hx.1).trans_le
        rw [Real.sqrt_sq hx0.le]
      · rw [← Real.sqrt_sq hx0.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hx.2
      · apply mem_sphere_zero_iff_norm.2
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hx0.le),
          inv_mul_cancel₀ hx0.ne']
      · change ‖x‖ • (‖x‖⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
  rw [← hEq]
  exact hP.image _ hsmul.continuousOn

private theorem shell_bounded : Bornology.IsBounded shell := by
  apply (isBounded_ball (x := (0 : W)) (r := 3)).subset
  intro x hx
  have h : sqNorm x < 5 := hx.2
  rw [mem_ball_zero_iff]
  change ‖x‖ ^ 2 < 5 at h
  nlinarith [norm_nonneg x]

private theorem shell_closure (x : W) (hx : x ∈ closure shell) :
    (1/2 : ℝ) ≤ sqNorm x ∧ sqNorm x ≤ 5 := by
  have h : IsClosed ({x : W | (1/2 : ℝ) ≤ sqNorm x} ∩ {x : W | sqNorm x ≤ 5}) :=
    (isClosed_le continuous_const continuous_q).inter
      (isClosed_le continuous_q continuous_const)
  have hs : shell ⊆ {x : W | (1/2 : ℝ) ≤ sqNorm x} ∩ {x : W | sqNorm x ≤ 5} :=
    fun _ hy ↦ ⟨hy.1.le, hy.2.le⟩
  exact closure_minimal hs h hx

private theorem shell_smooth : OMA.S_mo_404548.SmoothBoundary shell := by
  intro x hx
  let g (x : W) := (sqNorm x - 1/2) * (sqNorm x - 5)
  have hq := shell_closure x (frontier_subset_closure hx)
  have hnot : x ∉ shell := by
    rw [frontier, shell_open.interior_eq] at hx
    exact hx.2
  have heq : sqNorm x = 1/2 ∨ sqNorm x = 5 := by
    by_contra h
    push Not at h
    exact hnot ⟨lt_of_le_of_ne hq.1 (Ne.symm h.1), lt_of_le_of_ne hq.2 h.2⟩
  refine ⟨univ, g, isOpen_univ, mem_univ _, ?_, ?_, ?_, ?_⟩
  · have hS : ContDiff ℝ ∞ (sqNorm : W → ℝ) := contDiff_norm_sq ℝ
    exact ((hS.sub contDiff_const).mul (hS.sub contDiff_const)).contDiffOn
  · rcases heq with heq | heq <;> simp [g, heq]
  · have h :=
      (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (1/2 : ℝ)).mul
        ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (5 : ℝ))).fderiv
    change fderiv ℝ g x = _ at h
    intro hz
    rw [hz] at h
    have hv := congrArg (fun l : W →L[ℝ] ℝ ↦ l x) h
    simp [innerSL_apply_apply] at hv
    rcases heq with heq | heq <;> norm_num [heq] at hv
  · apply Filter.Eventually.of_forall
    intro y
    change ((1/2 : ℝ) < sqNorm y ∧ sqNorm y < 5) = (g y < 0)
    change ((1/2 : ℝ) < sqNorm y ∧ sqNorm y < 5) =
      ((sqNorm y - 1/2) * (sqNorm y - 5) < 0)
    rw [eq_iff_iff, mul_neg_iff]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact Or.inl ⟨sub_pos.mpr h₁, sub_neg.mpr h₂⟩
    · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
      · exact ⟨sub_pos.mp h₁, sub_neg.mp h₂⟩
      · exfalso
        linarith

private def witnessProfile (t : ℝ) :=
  (t + 3 - 4 * t⁻¹) * Real.log 2 - 3 * Real.log t

private def witness (x : W) := witnessProfile (sqNorm x)

private theorem profile_smooth {t : ℝ} (h : 0 < t) : ContDiffAt ℝ ∞ witnessProfile t := by
  unfold witnessProfile
  have hI : ContDiffAt ℝ ∞ (fun y : ℝ ↦ y⁻¹) t := contDiffAt_id.inv h.ne'
  have hL : ContDiffAt ℝ ∞ Real.log t := Real.contDiffAt_log.mpr h.ne'
  exact ((contDiffAt_id.add contDiffAt_const).sub (contDiffAt_const.mul hI)).mul
    contDiffAt_const |>.sub (contDiffAt_const.mul hL)

private theorem profile_deriv {t : ℝ} (h : 0 < t) :
    deriv witnessProfile t = (1 + 4 / t ^ 2) * Real.log 2 - 3 / t := by
  have hi := hasDerivAt_inv h.ne'
  have hl := Real.hasDerivAt_log h.ne'
  have he := ((((hasDerivAt_id t).add_const 3).sub (hi.const_mul 4)).mul_const
    (Real.log 2)).sub (hl.const_mul 3) |>.deriv
  change deriv witnessProfile t = _ at he
  rw [he]
  ring

private theorem profile_lap {x : W} (hx : 0 < sqNorm x) :
    (Δ witness) x = 8 * Real.log 2 - 12 / sqNorm x := by
  have heq : deriv witnessProfile =ᶠ[𝓝 (sqNorm x)] fun t ↦
      (1 + 4 / t ^ 2) * Real.log 2 - 3 / t := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact profile_deriv ht
  have hp := (hasDerivAt_id (sqNorm x)).pow 2
  have h₁ := (hasDerivAt_const (sqNorm x) (4 : ℝ)).div hp (pow_ne_zero _ hx.ne')
  have h₂ := (hasDerivAt_const (sqNorm x) (3 : ℝ)).div (hasDerivAt_id (sqNorm x)) hx.ne'
  change (Δ (witnessProfile ∘ (sqNorm : W → ℝ))) x = _
  have hD := (((h₁.const_add 1).mul_const (Real.log 2)).sub h₂).deriv
  change deriv (fun t ↦ (1 + 4 / t^2) * Real.log 2 - 3 / t) (sqNorm x) = _ at hD
  rw [lap_radial x ((profile_smooth hx).of_le (WithTop.coe_le_coe.mpr le_top)), heq.deriv_eq,
    hD, profile_deriv hx]
  have hn : Module.finrank ℝ W = 4 := by simp [W, OMA.S_mo_404548.Space]
  rw [hn]
  simp only [Pi.pow_apply, id_eq]
  generalize hq : sqNorm x = t at hx ⊢
  field_simp [hx.ne']
  ring

private theorem witness_polyharmonic : OMA.S_mo_404548.PolyharmonicOn 2 shell witness := by
  constructor
  · intro x hx
    have hp : 0 < sqNorm x := (by norm_num : (0 : ℝ) < 1/2).trans hx.1
    exact ((profile_smooth hp).comp x (contDiff_norm_sq ℝ).contDiffAt).of_le
      (WithTop.coe_le_coe.mpr le_top) |>.contDiffWithinAt
  · intro x hx
    have hp : 0 < sqNorm x := (by norm_num : (0 : ℝ) < 1/2).trans hx.1
    have hU : IsOpen {y : W | 0 < sqNorm y} := isOpen_lt continuous_const (by fun_prop)
    have heq : (Δ witness) =ᶠ[𝓝 x] fun y ↦ 8 * Real.log 2 - 12 / sqNorm y := by
      filter_upwards [hU.mem_nhds hp] with y hy
      exact profile_lap hy
    change (Δ (Δ witness)) x = 0
    rw [(InnerProductSpace.laplacian_congr_nhds heq).eq_of_nhds]
    let g (t : ℝ) := 8 * Real.log 2 - 12 / t
    have hS : ContDiffAt ℝ 2 g (sqNorm x) :=
      contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id hp.ne')
    have hD : ∀ t : ℝ, t ≠ 0 → deriv g t = 12 / t ^ 2 := by
      intro t ht
      have he := (hasDerivAt_const t (8 * Real.log 2)).sub
        ((hasDerivAt_const t (12 : ℝ)).div (hasDerivAt_id t) ht) |>.deriv
      change deriv g t = _ at he
      rw [he]
      simp [neg_div]
    have heq' : deriv g =ᶠ[𝓝 (sqNorm x)] fun t ↦ 12 / t ^ 2 := by
      filter_upwards [Ioi_mem_nhds hp] with t ht
      exact hD t (ne_of_gt ht)
    change (Δ (g ∘ (sqNorm : W → ℝ))) x = 0
    have hD₂ := ((hasDerivAt_const (sqNorm x) (12 : ℝ)).div
      ((hasDerivAt_id (sqNorm x)).pow 2) (pow_ne_zero _ hp.ne')).deriv
    change deriv (fun t ↦ (12 : ℝ) / t^2) (sqNorm x) = _ at hD₂
    rw [lap_radial x hS, heq'.deriv_eq, hD _ hp.ne', hD₂]
    have hn : Module.finrank ℝ W = 4 := by simp [W, OMA.S_mo_404548.Space]
    rw [hn]
    simp only [Pi.pow_apply, id_eq]
    field_simp [hp.ne']
    ring

private theorem witness_continuous : ContinuousOn witness (closure shell) := by
  intro x hx
  have hp : 0 < sqNorm x := (by norm_num : (0 : ℝ) < 1/2).trans_le (shell_closure x hx).1
  exact ((profile_smooth hp).continuousAt.comp continuous_q.continuousAt).continuousWithinAt

private theorem root_mem (x : W) (h : sqNorm x = 1 ∨ sqNorm x = 2 ∨ sqNorm x = 4) :
    x ∈ OMA.S_mo_404548.ZeroSet shell witness := by
  refine ⟨subset_closure (show x ∈ shell from ?_), ?_⟩
  · change (1/2 : ℝ) < sqNorm x ∧ sqNorm x < 5
    rcases h with h | h | h <;> rw [h] <;> norm_num
  · change witnessProfile (sqNorm x) = 0
    rcases h with h | h | h
    · norm_num [h, witnessProfile]
    · norm_num [h, witnessProfile]
    · have heq : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        ring
      norm_num [h, witnessProfile, heq]
      ring

end Annulus

/-- The defining solution is nonzero on the connected annulus. -/
private theorem witness_nonzero : ∃ x ∈ shell, witness x ≠ 0 := by
  by_contra! h
  have hL (x : W) (hx : x ∈ shell) : (Δ witness) x = 0 := by
    have he : witness =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [shell_open.mem_nhds hx] with y hy
      exact h y hy
    rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds,
      InnerProductSpace.laplacian_const, Pi.zero_apply]
  let e : H ≃ₗᵢ[ℝ] W := Quaternion.linearIsometryEquivTuple
  have he (r : ℝ) (hr₁ : 1/2 < r) (hr₂ : r < 5) : 8 * Real.log 2 - 12 / r = 0 := by
    let x := e (pointAtSquaredRadius r)
    have hx : sqNorm x = r := by
      change ‖e (pointAtSquaredRadius r)‖ ^ 2 = r
      rw [e.norm_map]
      exact sqNorm_pointAtSquaredRadius r (by linarith)
    have hm : x ∈ shell := by
      change (1/2 : ℝ) < sqNorm x ∧ sqNorm x < 5
      rw [hx]
      exact ⟨hr₁, hr₂⟩
    have hz := hL x hm
    rw [profile_lap (by rw [hx]; linarith), hx] at hz
    exact hz
  linarith only [he 1 (by norm_num) (by norm_num), he 2 (by norm_num) (by norm_num)]

private theorem annulus_counterexample :
    (∃ x ∈ shell, witness x ≠ 0) ∧ ¬ (type_of% @OMA.S_mo_404548.main) := by
  refine ⟨witness_nonzero, ?_⟩
  intro h
  let Z := OMA.S_mo_404548.ZeroSet shell witness
  let g : C(Z, ℝ) :=
    ⟨fun x ↦ -(sqNorm (x : W) - 1) * (sqNorm (x : W) - 4) / 2, by
      exact (show Continuous (fun x : W ↦ -(sqNorm x - 1) * (sqNorm x - 4) / 2) by
        fun_prop).comp continuous_subtype_val⟩
  obtain ⟨u, hu, happ⟩ := h 2 (by decide) shell shell_open shell_connected shell_bounded
    shell_smooth witness witness_continuous witness_polyharmonic g (1/4) (by norm_num)
  let e : H ≃ₗᵢ[ℝ] W := Quaternion.linearIsometryEquivTuple
  let f : H → ℝ := u ∘ e
  have huC : ContDiff ℝ 4 u := contDiffOn_univ.mp hu.1
  have hfC : ContDiff ℝ 4 f := huC.comp e.toContinuousLinearEquiv.contDiff
  have huL : Δ (Δ u) = 0 := by
    funext x
    exact hu.2 x (mem_univ x)
  have hfL : Δ (Δ f) = 0 := by
    change Δ (Δ (u ∘ e)) = 0
    rw [lap_isometry e u, lap_isometry e (Δ u), huL]
    rfl
  obtain ⟨a,b,hab⟩ := radialize_biharmonic hfC hfL
  let M := sphereMeasure.real univ
  have hM : 0 < M := sphereMeasure_pos
  have hclose (r c : ℝ) (hr : 0 ≤ r)
      (hr0 : r = 1 ∨ r = 2 ∨ r = 4) (hc : -(r-1)*(r-4)/2 = c) :
      |a + b * r - M * c| ≤ (1/4 : ℝ) * M := by
    let x := pointAtSquaredRadius r
    have hx : sqNorm x = r := sqNorm_pointAtSquaredRadius r hr
    have hxe (k : S) : sqNorm (e ((k : H) * x)) = r := by
      change ‖e ((k : H) * x)‖ ^ 2 = r
      rw [e.norm_map, norm_mul, sphere_norm k, one_mul]
      exact hx
    have hP (k : S) : ‖f ((k : H) * x) - c‖ ≤ (1/4 : ℝ) := by
      let y : Z := ⟨e ((k : H) * x), root_mem _ (by rw [hxe]; exact hr0)⟩
      have he := happ y
      change |f ((k : H) * x) - (-(sqNorm (e ((k : H) * x)) - 1) *
        (sqNorm (e ((k : H) * x)) - 4) / 2)| < (1/4 : ℝ) at he
      rw [hxe, hc] at he
      simpa only [Real.norm_eq_abs] using he.le
    have hI := norm_integral_le_of_norm_le_const (μ := sphereMeasure) (ae_of_all _ hP)
    have hF : Integrable (fun k : S ↦ f ((k : H) * x)) sphereMeasure :=
      integrable_compact sphereMeasure (hfC.continuous.comp (by fun_prop))
    rw [integral_sub hF (integrable_const c), integral_const, smul_eq_mul, Real.norm_eq_abs] at hI
    change |radialize f x - M * c| ≤ _ at hI
    rw [hab, hx] at hI
    exact hI
  have h1 := abs_le.mp (hclose 1 0 (by norm_num) (Or.inl rfl) (by norm_num))
  have h2 := abs_le.mp (hclose 2 1 (by norm_num) (Or.inr (Or.inl rfl)) (by norm_num))
  have h4 := abs_le.mp (hclose 4 0 (by norm_num) (Or.inr (Or.inr rfl)) (by norm_num))
  linarith only [h1.2, h2.1, h4.2, hM]


end QuaternionAverage
end OMA.S_mo_404548

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_404548.main) :=
  OMA.S_mo_404548.annulus_counterexample.2
