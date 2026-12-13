/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Marcus Buffett (upstream commit 4ac2854d931c31ab994f9cfe4e561cd67c6e4e6a).
Proof from @bufoproover (PR #195438, commit b66e8fe380cc1cfe9ff67661a6a32812d1a08f38).
Source: https://github.com/bufoproover/open-math-agents/blob/b66e8fe380cc1cfe9ff67661a6a32812d1a08f38/proofs/arxiv-1806.10806.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_arxiv_1806_10806

namespace OMA.Alzer
open scoped CStarAlgebra InnerProductSpace NNReal BigOperators Topology Ring
open ContinuousLinearMap MeasureTheory Set Filter Real S_arxiv_1806_10806
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H
noncomputable def b (x y : H) : ℝ := (⟪x, y⟫_ℂ).re
noncomputable def q (T : Op H) (x : H) : ℝ := b (T x) x
@[simp] lemma b_add_l (x y z : H) : b (x+y) z = b x z + b y z := by simp [b]
@[simp] lemma b_add_r (x y z : H) : b x (y+z) = b x y + b x z := by simp [b]
@[simp] lemma b_sub_l (x y z : H) : b (x-y) z = b x z - b y z := by simp [b]
@[simp] lemma b_sub_r (x y z : H) : b x (y-z) = b x y - b x z := by simp [b]
@[simp] lemma b_smul_l (s : ℝ) (x y : H) : b (s • x) y = s * b x y := by simp [b]
@[simp] lemma b_smul_r (s : ℝ) (x y : H) : b x (s • y) = s * b x y := by simp [b]
lemma q_nonneg {T : Op H} (h : 0 ≤ T) (x : H) : 0 ≤ q T x :=
  (nonneg_iff_isPositive T |>.mp h).re_inner_nonneg_left x
@[simp] lemma q_add (S T : Op H) (x : H) : q (S+T) x = q S x + q T x := by simp [q]
@[simp] lemma q_sub (S T : Op H) (x : H) : q (S-T) x = q S x - q T x := by simp [q]
@[simp] lemma q_smul (s : ℝ) (T : Op H) (x : H) : q (s • T) x = s * q T x := by simp [q, smul_apply]
lemma b_comm (x y : H) : b x y = b y x :=
  (congrArg Complex.re (inner_conj_symm x y)).symm.trans (Complex.conj_re _)
noncomputable def qL (x : H) : Op H →L[ℝ] ℝ := Complex.reCLM.comp <|
  (((innerSL ℂ x).restrictScalars ℝ).comp (apply ℂ H x |>.restrictScalars ℝ))
lemma qL_eq (x : H) (T : Op H) : qL x T = q T x := b_comm x (T x)

variable [CompleteSpace H]
lemma b_sa {T : Op H} (hT : IsSelfAdjoint T) (x y : H) : b (T x) y = b (T y) x := by
  rw [b_comm (T y) x]
  have e := adjoint_inner_left T y x
  rw [show adjoint T = T from hT.star_eq] at e
  exact congrArg Complex.re e
lemma q_expand {T : Op H} (hT : IsSelfAdjoint T) (x y : H) :
    q T (x+y) = q T x + 2 * b (T x) y + q T y := by
  simp [q, b_sa hT y x]; ring

def Good (k : ℝ) (P X X' : Op H) : Prop := ∀ x y : H,
  q X (x+y) - q X' (x-y) ≤ q P x + 2 * k * b x y

noncomputable def hm (t : ℝ) (X Y : Op H) : Op H :=
  (1+t) • (Y * Ring.inverse (t • X + Y) * X)
lemma hm_min (t : ℝ) (ht : 0 < t) (X Y : Op H) (hX : IsStrictlyPositive X)
    (hY : IsStrictlyPositive Y) (z : H) :
    (∀ u v : H, u + t • v = (1+t) • z →
      (1+t) * q (hm t X Y) z ≤ q X u + t * q Y v) ∧
    (∃ u v : H, u + t • v = (1+t) • z ∧
      (1+t) * q (hm t X Y) z = q X u + t * q Y v) := by
  let C := t • X + Y
  have hC : IsStrictlyPositive C := hY.nonneg_add (smul_nonneg ht.le hX.nonneg)
  let v := (1+t) • ((Ring.inverse C * X) z)
  let u := (1+t) • z - t • v
  have hv : C v = (1+t) • X z := by
    have hc := Ring.mul_inverse_cancel C hC.isUnit
    have he : C * (Ring.inverse C * X) = X := by rw [← mul_assoc, hc, one_mul]
    simpa [v, ← mul_apply] using congrArg (fun T : Op H => (1+t) • T z) he
  have huv : u + t • v = (1+t) • z := sub_add_cancel ..
  have hxy : X u = Y v := by
    change (t • X + Y) v = _ at hv
    simp [u, add_apply, smul_apply, map_sub] at hv ⊢
    rw [← hv]; abel
  have hval : q X u + t * q Y v = (1+t) * q (hm t X Y) z := by
    unfold q
    rw [hxy, ← b_smul_r, ← b_add_r, huv, b_smul_r]
    congr 1
    simp [hm, v, C, smul_apply]
  refine ⟨?_, ⟨u,v,huv,hval.symm⟩⟩
  intro u' v' he
  have hd : (u'-u) + t • (v'-v) = 0 := calc
    _ = (u' + t • v') - (u + t • v) := by rw [smul_sub]; abel
    _ = 0 := by rw [he, huv, sub_self]
  have hh : b (Y v) (u'-u) + t * b (Y v) (v'-v) = 0 := by
    rw [← b_smul_r, ← b_add_r, hd]; simp [b]
  have hx' := q_expand hX.nonneg.isSelfAdjoint u (u'-u)
  have hy' := q_expand hY.nonneg.isSelfAdjoint v (v'-v)
  rw [hxy, show u+(u'-u)=u' by abel] at hx'
  rw [show v+(v'-v)=v' by abel] at hy'
  nlinarith [q_nonneg hX.nonneg (u'-u), mul_nonneg ht.le (q_nonneg hY.nonneg (v'-v)), congrArg (fun r : ℝ => 2*r) hh]

lemma hm_good {X X' Y Y' P Q : Op H} {k : ℝ} (hX : IsStrictlyPositive X) (hX' : IsStrictlyPositive X')
    (hY : IsStrictlyPositive Y) (hY' : IsStrictlyPositive Y')
    (hP : Good k P X X') (hQ : Good k Q Y Y') {t : ℝ} (ht : 0 < t) (x y : H) :
    (1+t) * (q (hm t X Y) (x+y) - q (hm t X' Y') (x-y)) ≤
      q P x + t * q Q x + (1+t) * (2*k*b x y) := by
  obtain ⟨u,v,huv,he⟩ := (hm_min t ht X' Y' hX' hY' (x-y)).2
  have hw : (x+(x-u)) + t • (x+(x-v)) = (1+t) • (x+y) := calc
    _ = (1+t) • x + ((1+t) • x - (u+t • v)) := by simp only [add_smul, one_smul, smul_add, smul_sub]; abel
    _ = _ := by rw [huv, smul_add, smul_sub]; abel
  have hcross : (x-u) + t • (x-v) = (1+t) • y := calc
    _ = (1+t) • x - (u+t • v) := by simp only [add_smul, one_smul, smul_sub]; abel
    _ = _ := by rw [huv, smul_sub]; abel
  have hh : b x (x-u) + t * b x (x-v) = (1+t) * b x y := by rw [← b_smul_r, ← b_add_r, hcross, b_smul_r]
  have hu := hP x (x-u)
  have hv := hQ x (x-v)
  rw [sub_sub_cancel] at hu hv
  have h := (hm_min t ht X Y hX hY (x+y)).1 _ _ hw
  nlinarith only [h, he, hu, mul_le_mul_of_nonneg_left hv ht.le, congrArg (fun r : ℝ => 2*k*r) hh]

noncomputable def mass (p t : ℝ) := rpowIntegrand₀₁ p t 1
noncomputable def mom (p t : ℝ) := mass p t * (t / (1+t))
lemma scalarMom {p : ℝ} (hp : 0 < p) (μ : Measure ℝ)
    (hf : ∀ x : ℝ, 0 ≤ x → Integrable (fun t => rpowIntegrand₀₁ p t x) (μ.restrict (Ioi 0)) ∧
      x ^ p = ∫ t, rpowIntegrand₀₁ p t x ∂(μ.restrict (Ioi 0))) :
    Integrable (mass p) (μ.restrict (Ioi 0)) ∧ Integrable (mom p) (μ.restrict (Ioi 0)) ∧
    (∫ t, mass p t ∂(μ.restrict (Ioi 0))) = 1 ∧ (∫ t, mom p t ∂(μ.restrict (Ioi 0))) = p := by
  let ν := μ.restrict (Ioi 0)
  have aeT : ∀ᵐ t ∂ν, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hmass : Integrable (mass p) ν := (hf 1 zero_le_one).1
  have hmass1 : (∫ t, mass p t ∂ν) = 1 := by simpa [mass] using (hf 1 zero_le_one).2.symm
  have hmom : Integrable (mom p) ν := by
    have hmeas : Measurable (fun t : ℝ => t / (1+t)) := by fun_prop
    apply hmass.mono' (hmass.aestronglyMeasurable.mul hmeas.aestronglyMeasurable)
    filter_upwards [aeT] with t ht
    have h : 0 ≤ mass p t := rpowIntegrand₀₁_nonneg hp ht.le zero_le_one
    have h₁ : 0 ≤ t / (1+t) := by positivity
    change ‖mass p t * (t / (1+t))‖ ≤ mass p t
    rw [Real.norm_of_nonneg (mul_nonneg h h₁)]
    exact mul_le_of_le_one_right h ((div_le_one (by positivity)).2 (by linarith))
  refine ⟨hmass, hmom, hmass1, ?_⟩
  let m := ∫ t, mom p t ∂ν
  have bounds (x : ℝ) (hx : 1 < x) : x⁻¹ * m ≤ slope (fun r : ℝ => r ^ p) 1 x ∧ slope (fun r : ℝ => r ^ p) 1 x ≤ m := by
    have hx0 : 0 < x := by linarith
    let d (t : ℝ) := (rpowIntegrand₀₁ p t x - mass p t) * (x-1)⁻¹
    have hd : Integrable d ν := ((hf x hx0.le).1.sub hmass).mul_const _
    have hs : (∫ t, d t ∂ν) = slope (fun r : ℝ => r ^ p) 1 x := by
      simp only [d, integral_mul_const, slope_def_field, Real.one_rpow, div_eq_mul_inv]
      congr 1
      calc
        _ = (∫ t, rpowIntegrand₀₁ p t x ∂ν) - (∫ t, mass p t ∂ν) := integral_sub (hf x hx0.le).1 hmass
        _ = _ := by rw [← (hf x hx0.le).2, hmass1]
    have hpw (t : ℝ) (ht : 0 < t) : d t = mom p t * ((1+t)/(t+x)) := by
      have htx : 0 < t+x := by positivity
      have ht1 : 0 < t+1 := by positivity
      have h1t : 0 < 1+t := by positivity
      have hx1 : 0 < x-1 := by linarith
      unfold d mom mass rpowIntegrand₀₁
      field_simp
      ring
    rw [← hs]
    constructor
    · rw [show x⁻¹ * m = ∫ t, x⁻¹ * mom p t ∂ν by rw [integral_const_mul]]
      apply integral_mono_ae (hmom.const_mul _) hd
      filter_upwards [aeT] with t ht
      have h : 0 ≤ mass p t := rpowIntegrand₀₁_nonneg hp ht.le zero_le_one
      have hm' : 0 ≤ mom p t := mul_nonneg h (by positivity)
      rw [hpw t ht, mul_comm x⁻¹]
      apply mul_le_mul_of_nonneg_left _ hm'
      rw [inv_eq_one_div, div_le_div_iff₀ hx0 (by positivity)]
      nlinarith
    · apply integral_mono_ae hd hmom
      filter_upwards [aeT] with t ht
      have h : 0 ≤ mass p t := rpowIntegrand₀₁_nonneg hp ht.le zero_le_one
      have hm' : 0 ≤ mom p t := mul_nonneg h (by positivity)
      rw [hpw t ht]
      exact mul_le_of_le_one_right hm' ((div_le_one (by positivity)).2 (by linarith))
  have hder : HasDerivAt (fun r : ℝ => r ^ p) p 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := 1) (p := p) (Or.inl one_ne_zero)
  have hlim := hder.tendsto_slope.mono_left (nhdsWithin_mono _ (show Ioi (1 : ℝ) ⊆ {1}ᶜ by intro x hx; exact ne_of_gt hx))
  have hl : Tendsto (fun x : ℝ => x⁻¹ * m) (𝓝[>] 1) (𝓝 m) := by
    simpa using ((tendsto_id.inv₀ (a := (1 : ℝ)) one_ne_zero).mul (tendsto_const_nhds (x := m))).mono_left nhdsWithin_le_nhds
  have e : ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x := self_mem_nhdsWithin
  exact le_antisymm (le_of_tendsto_of_tendsto hl hlim (e.mono fun x hx => (bounds x hx).1))
    (le_of_tendsto_of_tendsto hlim tendsto_const_nhds (e.mono fun x hx => (bounds x hx).2))

lemma liftMeasure {p : ℝ≥0} (hp : (p:ℝ) ∈ Ioo 0 1) {μ : Measure ℝ}
    (hf : ∀ x : ℝ, 0 ≤ x → IntegrableOn (fun t => rpowIntegrand₀₁ p t x) (Ioi 0) μ ∧
      x ^ (p:ℝ) = ∫ t in Ioi 0, rpowIntegrand₀₁ p t x ∂μ)
    (T : Op H) (hT : 0 ≤ T) :
    IntegrableOn (fun t => cfcₙ (rpowIntegrand₀₁ p t) T) (Ioi 0) μ ∧
      T ^ p = ∫ t in Ioi 0, cfcₙ (rpowIntegrand₀₁ p t) T ∂μ := by
  let f := rpowIntegrand₀₁ p
  let s := quasispectrum ℝ T
  let M := max 0 (sSup s)
  have hM : 0 ≤ M := le_max_left ..
  have hs : s ⊆ Ici 0 := fun _ hx => NonnegSpectrumClass.nonneg_of_mem_quasispectrum hT hx
  have hbd : BddAbove s := (quasispectrum.isCompact (𝕜 := ℝ) T).bddAbove
  have hc : ContinuousOn f.uncurry (Ioi 0 ×ˢ s) := continuousOn_rpowIntegrand₀₁_uncurry hp s hs
  have hbound : ∀ᵐ t ∂μ.restrict (Ioi 0), ∀ z ∈ s, ‖f t z‖ ≤ f t M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have hz' : 0 ≤ z := hs hz
    rw [Real.norm_of_nonneg (rpowIntegrand₀₁_nonneg hp.1 ht.le hz')]
    exact rpowIntegrand₀₁_monotoneOn hp ht.le hz' hM ((le_csSup hbd hz).trans (le_max_right ..))
  have hfinite := (hf M hM).1.hasFiniteIntegral
  have hzero : ∀ᵐ t ∂μ.restrict (Ioi 0), f t 0 = 0 := by simp [f]
  refine ⟨integrableOn_cfcₙ measurableSet_Ioi f (fun t => f t M) T hc hzero hbound hfinite, ?_⟩
  calc
    T ^ p = cfcₙ (fun r => ∫ t in Ioi 0, f t r ∂μ) T := by
      rw [CFC.nnrpow_eq_cfcₙ_real T _ hT]
      exact cfcₙ_congr fun r hr => (hf r (hs hr)).2
    _ = _ := cfcₙ_setIntegral measurableSet_Ioi f (fun t => f t M) T hc hzero hbound hfinite hT.isSelfAdjoint

lemma cfcK {p t : ℝ} (hp : p ∈ Ioo 0 1) (ht : 0 < t) {T : Op H} (hT : 0 ≤ T) :
    cfcₙ (rpowIntegrand₀₁ p t) T = t ^ p • (t⁻¹ • (1 : Op H) - Ring.inverse (t • (1 : Op H) + T)) := by
  have hc : ContinuousOn (fun x : ℝ => t+x) (spectrum ℝ T) := by fun_prop
  have hs : ∀ x ∈ spectrum ℝ T, (t+x) ≠ 0 := fun x hx => by
    have hx' : 0 ≤ x := spectrum_nonneg_of_nonneg hT hx
    positivity
  have hinv := cfc_inv (fun x : ℝ => t+x) T hs hc hT.isSelfAdjoint
  have hlin : cfc (fun x : ℝ => t+x) T = t • (1 : Op H) + T := by
    change cfc (fun x : ℝ => t + id x) T = _
    rw [cfc_const_add t id T, cfc_id ℝ T, Algebra.algebraMap_eq_smul_one]
  have hc' : ContinuousOn (fun x : ℝ => (t+x)⁻¹) (spectrum ℝ T) := hc.inv₀ hs
  have hspec : quasispectrum ℝ T ⊆ Ici (0 : ℝ) := fun _ hx => NonnegSpectrumClass.nonneg_of_mem_quasispectrum hT hx
  rw [cfcₙ_eq_cfc ((continuousOn_rpowIntegrand₀₁_Ici hp ht).mono hspec) (by simp [rpowIntegrand₀₁])]
  change cfc (fun x : ℝ => (t ^ p : ℝ) • (t⁻¹ - (t+x)⁻¹)) T = _
  rw [cfc_smul (t ^ p) (fun x : ℝ => t⁻¹ - (t+x)⁻¹) T (continuousOn_const.sub hc')]
  rw [cfc_sub (fun _ : ℝ => t⁻¹) (fun x : ℝ => (t+x)⁻¹) T continuousOn_const hc', hinv, hlin]
  rw [cfc_const t⁻¹ T hT.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]

lemma stepPos {p : ℝ≥0} (hp : (p:ℝ) ∈ Ioo 0 1) {X Y : Op H}
    (hX : IsStrictlyPositive X) (hY : IsStrictlyPositive Y) : IsStrictlyPositive (step p Y X) := by
  have hp' : p ≠ 0 := by exact_mod_cast hp.1.ne'
  unfold step
  exact (CFC.isStrictlyPositive_conjSqrt_iff _ _ hX).2
    (((CFC.isStrictlyPositive_conjSqrt_iff _ _ hX.ringInverse).2 hY).nnrpow _ p hp')

lemma eqKernel {p t : ℝ} (hp : p ∈ Ioo 0 1) (ht : 0 < t) {X Y : Op H}
    (hX : IsStrictlyPositive X) (hY : IsStrictlyPositive Y) :
    CFC.conjSqrt X (cfcₙ (rpowIntegrand₀₁ p t) (CFC.conjSqrt (Ring.inverse X) Y)) = mass p t • hm t X Y := by
  let C := t • X + Y
  let K := Ring.inverse C
  have hC : IsStrictlyPositive C := hY.nonneg_add (smul_nonneg ht.le hX.nonneg)
  have hRC : CFC.conjSqrt (Ring.inverse X) C = t • (1 : Op H) + CFC.conjSqrt (Ring.inverse X) Y := by
    simp only [C, map_add, map_smul, CFC.conjSqrt_ringInverse_self X hX]
  have hInv : CFC.conjSqrt X (Ring.inverse (CFC.conjSqrt (Ring.inverse X) C)) = X*K*X := by
    have hi : Ring.inverse (Ring.inverse X) = X := by
      obtain ⟨u,rfl⟩ := hX.isUnit
      simp only [Ring.inverse_unit, inv_inv]
    rw [CFC.ringInverse_conjSqrt _ _ hX.ringInverse, hi]
    change CFC.conjSqrt X (CFC.conjSqrt X K) = _
    simp only [CFC.conjSqrt_apply]
    calc
      _ = (CFC.sqrt X * CFC.sqrt X) * K * (CFC.sqrt X * CFC.sqrt X) := by noncomm_ring
      _ = _ := by rw [CFC.sqrt_mul_sqrt_self _ hX.nonneg]
  have hYX : Y * K * X = X - t • (X*K*X) := calc
    _ = (C - t • X) * K * X := by congr 2; dsimp [C]; abel
    _ = _ := by simp [sub_mul, show C*K = 1 from Ring.mul_inverse_cancel _ hC.isUnit]
  have hscale : mass p t * (1+t) = t ^ p * t⁻¹ := by
    have h1 : 0 < 1+t := by positivity
    have h2 : 0 < t+1 := by positivity
    unfold mass rpowIntegrand₀₁
    field_simp
    ring
  have hT := ((CFC.isStrictlyPositive_conjSqrt_iff _ _ hX.ringInverse).2 hY).nonneg
  rw [cfcK hp ht hT, ← hRC, map_smul, map_sub, map_smul, CFC.conjSqrt_one X hX.nonneg, hInv]
  simp only [hm, smul_smul, ← show K = Ring.inverse (t • X + Y) from rfl, hYX, hscale]
  rw [smul_sub, smul_smul, smul_sub, smul_smul]
  congr 1
  rw [mul_assoc (t ^ p) t⁻¹ t, inv_mul_cancel₀ ht.ne', mul_one]

lemma stepRep {p : ℝ≥0} (hp : (p:ℝ) ∈ Ioo 0 1) {μ : Measure ℝ}
    (hμ : ∀ T : Op H, 0 ≤ T → IntegrableOn (fun t => cfcₙ (rpowIntegrand₀₁ p t) T) (Ioi 0) μ ∧
      T ^ p = ∫ t in Ioi 0, cfcₙ (rpowIntegrand₀₁ p t) T ∂μ)
    {X Y : Op H} (hX : IsStrictlyPositive X) (hY : IsStrictlyPositive Y) (x : H) :
    IntegrableOn (fun t => mass p t * q (hm t X Y) x) (Ioi 0) μ ∧
    q (step p Y X) x = ∫ t in Ioi 0, mass p t * q (hm t X Y) x ∂μ := by
  let T := CFC.conjSqrt (Ring.inverse X) Y
  let L : Op H →L[ℝ] ℝ := (qL x).comp (CFC.conjSqrt X)
  have hL (A : Op H) : L A = q (CFC.conjSqrt X A) x := qL_eq _ _
  obtain ⟨hi,he⟩ := hμ T ((CFC.isStrictlyPositive_conjSqrt_iff _ _ hX.ringInverse).2 hY).nonneg
  have hx : (fun t => L (cfcₙ (rpowIntegrand₀₁ p t) T)) =ᵐ[μ.restrict (Ioi 0)] (fun t => mass p t * q (hm t X Y) x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hL, show CFC.conjSqrt X (cfcₙ (rpowIntegrand₀₁ p t) T) = _ from eqKernel hp ht hX hY, q_smul]
  refine ⟨(L.integrable_comp hi).congr hx, ?_⟩
  rw [← integral_congr_ae hx, L.integral_comp_comm hi, ← he, hL]
  rfl

lemma stepGood {p : ℝ≥0} (hp : (p:ℝ) ∈ Ioo 0 1) {X X' Y Y' P Q : Op H} {k : ℝ}
    (hX : IsStrictlyPositive X) (hX' : IsStrictlyPositive X') (hY : IsStrictlyPositive Y)
    (hY' : IsStrictlyPositive Y') (hP : Good k P X X') (hQ : Good k Q Y Y') :
    IsStrictlyPositive (step p Y X) ∧ IsStrictlyPositive (step p Y' X') ∧
    Good k ((1-(p:ℝ)) • P + (p:ℝ) • Q) (step p Y X) (step p Y' X') := by
  refine ⟨stepPos hp hX hY, stepPos hp hX' hY', ?_⟩
  intro x y
  obtain ⟨μ, hμ⟩ := exists_measure_rpow_eq_integral_rpowIntegrand₀₁ hp
  obtain ⟨hmass, hmom, hmass1, hmom1⟩ := scalarMom hp.1 μ hμ
  obtain ⟨hi, he⟩ := stepRep hp (liftMeasure hp hμ) hX hY (x+y)
  obtain ⟨hi', he'⟩ := stepRep hp (liftMeasure hp hμ) hX' hY' (x-y)
  let ν := μ.restrict (Ioi 0)
  let f := fun t : ℝ => mass p t * (q P x + 2*k*b x y) + mom p t * (q Q x - q P x)
  have hf : Integrable f ν := (hmass.mul_const _).add (hmom.mul_const _)
  have heq : (∫ t, f t ∂ν) = q ((1-(p:ℝ)) • P + (p:ℝ) • Q) x + 2*k*b x y := calc
    _ = (∫ t, mass p t * (q P x + 2*k*b x y) ∂ν) + (∫ t, mom p t * (q Q x - q P x) ∂ν) :=
      integral_add (hmass.mul_const _) (hmom.mul_const _)
    _ = _ := by rw [integral_mul_const, integral_mul_const, hmass1, hmom1]; simp only [q_add, q_smul]; ring
  rw [he, he', ← heq, ← integral_sub hi hi']
  apply integral_mono_ae (hi.sub hi') hf
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  have ht' : 0 < 1+t := by positivity
  have hm0 : 0 ≤ mass p t := rpowIntegrand₀₁_nonneg hp.1 ht.le zero_le_one
  have hh := (le_div_iff₀ ht').2 (by simpa only [mul_comm (1+t)] using hm_good hX hX' hY hY' hP hQ ht x y)
  have hh' := mul_le_mul_of_nonneg_left hh hm0
  change mass p t * q (hm t X Y) (x+y) - mass p t * q (hm t X' Y') (x-y) ≤ f t
  rw [← mul_sub]
  refine hh'.trans_eq ?_
  dsimp [f, mom]
  field_simp
  ring

lemma form_nonneg {T : Op H} (h : positiveForm T) : 0 ≤ T := by
  apply (nonneg_iff_isPositive T).mpr
  apply isPositive_def'.mpr
  refine ⟨h.1, ?_⟩
  intro x
  by_cases hx : x = 0
  · simp [hx, reApplyInnerSelf]
  · exact (h.2 x hx).le

lemma regGood {a : Op H} (ha : 0 ≤ a) (hle : a ≤ (1/2:ℝ) • (1 : Op H))
    {e : ℝ} (he : 0 < e) :
    IsStrictlyPositive (a + e • 1) ∧ IsStrictlyPositive (1-a + e • 1) ∧
      Good (1+2*e) (a-(1-a)) (a+e • 1) (1-a+e • 1) := by
  have hs : a + a ≤ (1 : Op H) := calc
    _ ≤ (1/2:ℝ) • (1:Op H) + (1/2:ℝ) • (1:Op H) := add_le_add hle hle
    _ = _ := by rw [← add_smul]; norm_num
  have hc : a ≤ 1-a := (le_sub_iff_add_le).2 hs
  have hI : IsStrictlyPositive (e • (1 : Op H)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact isStrictlyPositive_algebraMap he
  refine ⟨hI.nonneg_add ha, hI.nonneg_add (ha.trans hc), ?_⟩
  intro x y
  let X := a + e • (1 : Op H)
  let Y := 1-a + e • (1 : Op H)
  have hX : IsSelfAdjoint X := (hI.nonneg_add ha).nonneg.isSelfAdjoint
  have hY : IsSelfAdjoint Y := (hI.nonneg_add (ha.trans hc)).nonneg.isSelfAdjoint
  have hdiff : X-Y = a-(1-a) := by dsimp [X,Y]; abel
  have hsum : X+Y = (1+2*e) • (1:Op H) := by
    dsimp [X,Y]; rw [add_smul, one_smul, two_mul, add_smul]; abel
  have hy := q_nonneg (sub_nonneg.mpr hc) y
  change q X (x+y) - q Y (x-y) ≤ _
  rw [q_expand hX]
  have hY' : q Y (x-y) = q Y x - 2*b (Y x) y + q Y y := by
    simp only [q, map_sub, b_sub_l, b_sub_r, b_sa hY y x]
    ring
  rw [hY', ← hdiff, q_sub]
  have hh := congrArg (fun T : Op H => b (T x) y) hsum
  have hy' : 0 ≤ q Y y - q X y := by simpa [X,Y] using hy
  have hone : (1 : Op H) x = x := rfl
  simp only [add_apply, smul_apply, b_add_l, b_smul_l, hone] at hh
  nlinarith only [hh, hy']

lemma head_mem (n : ℕ) : (headWeight n : ℝ) ∈ Ioo 0 1 := by
  simp only [headWeight, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat]
  constructor
  · positivity
  · exact (div_lt_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])

lemma recGood (as : List (Op H)) (a : Op H)
    (ha : ∀ c ∈ a :: as, 0 ≤ c ∧ c ≤ (1/2:ℝ) • (1 : Op H)) {e : ℝ} (he : 0 < e) :
    let X := geometric (a+e • 1) (as.map fun c => c+e • 1)
    let Y := geometric (1-a+e • 1) (as.map fun c => 1-c+e • 1)
    IsStrictlyPositive X ∧ IsStrictlyPositive Y ∧
      Good (1+2*e) (arithmetic a as - arithmetic (1-a) (as.map fun c => 1-c)) X Y := by
  induction as generalizing a with
  | nil =>
    have h := ha a (by simp)
    exact regGood h.1 h.2 he
  | cons c cs ih =>
    have h := ha a (by simp)
    obtain ⟨hA,hB,hG⟩ := regGood h.1 h.2 he
    obtain ⟨hX,hY,hP⟩ := ih c (fun d hd => ha d (List.mem_cons_of_mem _ hd))
    simp only [List.map_cons, geometric, arithmetic, List.length_map]
    obtain ⟨hs,hs',hg⟩ := stepGood (head_mem cs.length) hX hY hA hB hP hG
    refine ⟨hs,hs',?_⟩
    convert hg using 2 ; simp only [smul_sub] ; abel

lemma finish (a : Op H) (as : List (Op H))
    (h : ∀ c ∈ a :: as, positiveForm c ∧ c ≤ (1/2:ℝ) • (1 : Op H)) (x : H) :
    form (arithmetic (1-a) (as.map fun c => 1-c)) x - geometricForm (1-a) (as.map fun c => 1-c) x ≤
    form (arithmetic a as) x - geometricForm a as x := by
  let E := {e : ℝ // 0 < e}
  let f (e : E) := q (geometric (a+(e:ℝ) • 1) (as.map fun c => c+(e:ℝ) • 1)) x
  let g (e : E) := q (geometric (1-a+(e:ℝ) • 1) (as.map fun c => 1-c+(e:ℝ) • 1)) x
  have hreg (e : E) := recGood as a
    (fun c hc => ⟨form_nonneg (h c hc).1, (h c hc).2⟩) e.property
  have hf : BddBelow (range f) := ⟨0, by rintro _ ⟨e,rfl⟩; exact q_nonneg (hreg e).1.nonneg x⟩
  have hg : (range g).Nonempty := ⟨_, ⟨⟨1,one_pos⟩,rfl⟩⟩
  have key : sInf (range f) - (q (arithmetic a as) x - q (arithmetic (1-a) (as.map fun c => 1-c)) x) ≤ sInf (range g) := by
    apply le_csInf hg
    rintro _ ⟨e,rfl⟩
    have hh := (hreg e).2.2 x 0
    simp only [add_zero, sub_zero, b, inner_zero_right, Complex.zero_re, mul_zero, q_sub] at hh
    have hfe := csInf_le hf (mem_range_self e)
    change f e - g e ≤ _ at hh
    linarith
  simp only [geometricForm, List.map_map, Function.comp_def]
  change q (arithmetic (1-a) (as.map fun c => 1-c)) x - sInf (range g) ≤
    q (arithmetic a as) x - sInf (range f)
  linarith
end OMA.Alzer

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_10806.main := by
  intro H _ _ _ a b as h x
  exact OMA.Alzer.finish a (b :: as) h x
