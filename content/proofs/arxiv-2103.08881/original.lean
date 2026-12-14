/-
SPDX-License-Identifier: Apache-2.0
Formal statement by romechenko (upstream commit 20fa3f883e75984a3f62eb47bec93a436f9bea8e).
Proof from @aliuyar1234 (PR #184578, commit f8f9b1999cda7afdac18c72cb1bc86382e5a703f).
Source: https://github.com/lefttosolve2/open-math-agents/blob/f8f9b1999cda7afdac18c72cb1bc86382e5a703f/proofs/arxiv-2103.08881.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_2103_08881

namespace DiracRectangle

open Set MeasureTheory Filter
open scoped Topology

/-- Picone's inequality for real absolutely continuous line representatives. -/
theorem riccati_energy {a b k : ℝ} {g r : ℝ → ℝ} (hab : a ≤ b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hr : AbsolutelyContinuousOnInterval r a b)
    (hg₂ : IntervalIntegrable (fun x => deriv g x ^ 2) volume a b)
    (hode : ∀ x ∈ Icc a b, HasDerivAt r (-(k ^ 2) - r x ^ 2) x) :
    k ^ 2 * (∫ x in a..b, g x ^ 2) + r b * g b ^ 2 - r a * g a ^ 2 ≤
      ∫ x in a..b, deriv g x ^ 2 := by
  let F := fun x => r x * (g x * g x)
  have hF : AbsolutelyContinuousOnInterval F a b := hr.fun_mul (hg.fun_mul hg)
  have hi := (hg.continuousOn.pow 2).intervalIntegrable (μ := volume)
  have h := intervalIntegral.integral_mono_ae_restrict hab hF.intervalIntegrable_deriv
    (hg₂.sub (hi.const_mul (k ^ 2))) (by
      apply (ae_restrict_iff' measurableSet_Icc).mpr
      filter_upwards [hg.ae_differentiableAt] with x hx hxab
      have hdx := (hx (by simpa [uIcc_of_le hab] using hxab)).hasDerivAt
      have hf := ((hode x hxab).mul (hdx.mul hdx)).deriv
      change deriv F x ≤ deriv g x ^ 2 - k ^ 2 * g x ^ 2
      rw [show deriv F x = _ from hf]
      simp only [Pi.mul_apply]
      nlinarith [sq_nonneg (deriv g x - r x * g x)])
  rw [hF.integral_deriv_eq_sub, intervalIntegral.integral_sub hg₂ (hi.const_mul _),
    intervalIntegral.integral_const_mul] at h
  dsimp [F] at h
  change r b * (g b * g b) - r a * (g a * g a) ≤ _ at h
  linarith only [h]

/-- A sine with a strictly positive initial phase gives a regular multiplier on the
closed interval. The phase will subsequently be chosen from the strict Robin sign. -/
theorem sine_energy {a b k δ p : ℝ} {g : ℝ → ℝ} (hab : a ≤ b) (hk : 0 < k)
    (hδ : 0 < δ) (hend : k * (b-a) + δ < Real.pi)
    (hrobin : 0 ≤ k * Real.cos (k * (b-a) + δ) + p * Real.sin (k * (b-a) + δ))
    (hg : AbsolutelyContinuousOnInterval g a b) (hz : g a = 0)
    (hg₂ : IntervalIntegrable (fun x => deriv g x ^ 2) volume a b) :
    k ^ 2 * (∫ x in a..b, g x ^ 2) ≤ (∫ x in a..b, deriv g x ^ 2) + p * g b ^ 2 := by
  let t := fun x : ℝ => k * (x-a) + δ
  let r := fun x : ℝ => k * Real.cos (t x) / Real.sin (t x)
  have hs (x : ℝ) (hx : x ∈ Icc a b) : 0 < Real.sin (t x) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> dsimp [t] <;> nlinarith [hx.1, hx.2]
  have hr : ContDiffOn ℝ 1 r (uIcc a b) := by
    unfold r
    apply ContDiffOn.div
    · dsimp [t]; fun_prop
    · dsimp [t]; fun_prop
    · intro x hx
      exact (hs x (by simpa [uIcc_of_le hab] using hx)).ne'
  have hode (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt r (-(k^2) - r x ^ 2) x := by
    have ht : HasDerivAt t k x := by
      simpa [t] using (((hasDerivAt_id x).sub_const a).const_mul k).add_const δ
    have hd := ((ht.cos.const_mul k).div ht.sin (hs x hx).ne')
    apply hd.congr_deriv
    unfold r
    field_simp [(hs x hx).ne']
  have he := riccati_energy hab hg hr.absolutelyContinuousOnInterval hg₂ hode
  have hb : -p ≤ r b := by
    apply (le_div_iff₀ (hs b ⟨hab, le_rfl⟩)).2
    dsimp [t]
    linarith
  rw [hz] at he
  nlinarith [mul_nonneg (show 0 ≤ r b + p by linarith) (sq_nonneg (g b))]

/-- Dirichlet at the left endpoint and Robin at the right endpoint, for every
strictly certified frequency. Shifting the phase avoids the singular cotangent. -/
theorem dirichlet_robin_energy {a b k p : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hk : 0 < k) (hend : k * (b-a) < Real.pi)
    (hrobin : 0 < k * Real.cos (k * (b-a)) + p * Real.sin (k * (b-a)))
    (hg : AbsolutelyContinuousOnInterval g a b) (hz : g a = 0)
    (hg₂ : IntervalIntegrable (fun x => deriv g x ^ 2) volume a b) :
    k ^ 2 * (∫ x in a..b, g x ^ 2) ≤ (∫ x in a..b, deriv g x ^ 2) + p * g b ^ 2 := by
  have hc : Continuous (fun y : ℝ => k * Real.cos y + p * Real.sin y) := by fun_prop
  have he := (hc.continuousAt (x := k * (b-a))).eventually (lt_mem_nhds hrobin)
  have hpi := gt_mem_nhds hend
  obtain ⟨y, ⟨hy, hyr⟩, hyp⟩ := ((he.and hpi).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin : Set.Ioi (k * (b-a)) ∈ 𝓝[>] (k * (b-a)))).exists
  apply sine_energy (δ := y - k * (b-a)) hab hk (sub_pos.mpr hyp) _ _ hg hz hg₂
  · linarith
  · rw [show k*(b-a)+(y-k*(b-a)) = y by ring]
    exact hy.le

/-- Two Robin endpoints, using a cosine multiplier on a centered interval. -/
theorem cosine_robin_energy {L k p : ℝ} {g : ℝ → ℝ} (hL : 0 ≤ L) (hk : 0 ≤ k)
    (hangle : k*L < Real.pi/2) (hrobin : 0 ≤ p*Real.cos (k*L)-k*Real.sin (k*L))
    (hg : AbsolutelyContinuousOnInterval g (-L) L)
    (hg₂ : IntervalIntegrable (fun x => deriv g x ^ 2) volume (-L) L) :
    k^2*(∫ x in -L..L, g x^2) ≤ (∫ x in -L..L, deriv g x^2)+p*(g (-L)^2+g L^2) := by
  let r := fun x : ℝ => -(k*Real.sin (k*x))/Real.cos (k*x)
  have hab : -L ≤ L := by linarith
  have hc (x : ℝ) (hx : x ∈ Icc (-L) L) : 0 < Real.cos (k*x) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx.1 hk, mul_le_mul_of_nonneg_left hx.2 hk]
  have hr : ContDiffOn ℝ 1 r (uIcc (-L) L) := by
    apply ContDiffOn.div
    · fun_prop
    · fun_prop
    · intro x hx
      exact (hc x (by simpa [uIcc_of_le hab] using hx)).ne'
  have hode (x : ℝ) (hx : x ∈ Icc (-L) L) : HasDerivAt r (-(k^2)-r x^2) x := by
    have ht : HasDerivAt (fun z : ℝ => k*z) k x := by
      simpa using (hasDerivAt_id x).const_mul k
    apply (((ht.sin.const_mul k).neg).div ht.cos (hc x hx).ne').congr_deriv
    unfold r
    field_simp [(hc x hx).ne']
    simp only [Pi.neg_apply]
    ring
  have he := riccati_energy hab hg hr.absolutelyContinuousOnInterval hg₂ hode
  have H := hc L ⟨hab,le_rfl⟩
  have hrb : -p ≤ r L := by
    apply (le_div_iff₀ H).mpr
    linarith
  have hrl : r (-L) = -r L := by simp [r,neg_div]
  rw [hrl] at he
  nlinarith only [he,mul_nonneg (show 0 ≤ p+r L by linarith) (sq_nonneg (g L)),
    mul_nonneg (show 0 ≤ p+r L by linarith) (sq_nonneg (g (-L)))]

end DiracRectangle

namespace DiracRectangle

open Set MeasureTheory OMA.S_arxiv_2103_08881

theorem side_neg (a : ℝ) :
    MeasurePreserving Neg.neg (volume.restrict (sideInterval a)) (volume.restrict (sideInterval a)) := by
  have he : Neg.neg ⁻¹' sideInterval a = sideInterval a := by
    ext x
    change (- (a/2) < -x ∧ -x < a/2) ↔ (- (a/2) < x ∧ x < a/2)
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  simpa only [he] using (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
    (show MeasurableSet (sideInterval a) from measurableSet_Ioo)

theorem rectangle_turn (a b : ℝ) : MeasurePreserving (fun z : ℝ × ℝ => (-z.2,z.1))
    (rectangleMeasure b a) (rectangleMeasure a b) := by
  unfold rectangleMeasure
  change MeasurePreserving _ ((volume.prod volume).restrict _) ((volume.prod volume).restrict _)
  rw [← Measure.prod_restrict, ← Measure.prod_restrict]
  exact ((side_neg a).prod (MeasurePreserving.id (volume.restrict (sideInterval b)))).comp
    Measure.measurePreserving_swap

noncomputable def spinPhase : Spinor →L[ℂ] Spinor :=
  (Complex.I • ContinuousLinearMap.fst ℂ ℂ ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem trace_phase {a : ℝ} {g dg : ℝ → Spinor} {k l K L : ℂ}
    (h : HasLineTraces a g dg k l) (hk : k = K*Complex.I) (hl : l = L*Complex.I)
    (ha : 0 ≤ a) : HasLineTraces a (fun x => spinPhase (g x))
      (fun x => spinPhase (dg x)) K L := by
  obtain ⟨hi,v,hv,hg,hw⟩ := h
  have hpart {x : ℝ} (hx : x ∈ Icc (-(a/2)) (a/2)) :
      IntervalIntegrable dg volume (-(a/2)) x := by
    apply hi.mono_set
    rw [uIcc_of_le hx.1, uIcc_of_le (by linarith : -(a/2) ≤ a/2)]
    exact Icc_subset_Icc_right hx.2
  refine ⟨⟨spinPhase.integrable_comp hi.1,spinPhase.integrable_comp hi.2⟩,spinPhase v,?_,?_,?_⟩
  · change v.2 = K * (Complex.I * v.1)
    rw [hv,hk,mul_assoc]
  · filter_upwards [hg, ae_restrict_mem (show MeasurableSet (sideInterval a) from measurableSet_Ioo)]
      with x hx hxi
    rw [hx, map_add, spinPhase.intervalIntegral_comp_comm (hpart (Ioo_subset_Icc_self hxi))]
  · rw [spinPhase.intervalIntegral_comp_comm hi, ← map_add]
    change _ = L * (Complex.I * _)
    rw [← mul_assoc, ← hl]
    exact hw

theorem trace_reverse {a : ℝ} {g dg : ℝ → Spinor} {k l : ℂ}
    (h : HasLineTraces a g dg k l) (_ha : 0 ≤ a) :
    HasLineTraces a (fun x => g (-x)) (fun x => -dg (-x)) l k := by
  obtain ⟨hi,v,hv,hg,hw⟩ := h
  have hj := ((IntervalIntegrable.iff_comp_neg).mp hi).symm.neg
  simp only [neg_neg] at hj
  refine ⟨hj,v+(∫ x in -(a/2)..a/2, dg x),hw,?_,?_⟩
  · have hga := (side_neg a).quasiMeasurePreserving.ae hg
    filter_upwards [hga, ae_restrict_mem (show MeasurableSet (sideInterval a) from measurableSet_Ioo)]
      with x hx hxi
    obtain ⟨hx₁,hx₂⟩ := hxi
    change -(a/2) < x at hx₁
    change x < a/2 at hx₂
    have h₁ : IntervalIntegrable dg volume (-(a/2)) (-x) := by
      apply hi.mono_set
      rw [uIcc_of_le (by linarith : -(a/2) ≤ -x), uIcc_of_le (by linarith : -(a/2) ≤ a/2)]
      exact Icc_subset_Icc_right (by linarith)
    have h₂ : IntervalIntegrable dg volume (-x) (a/2) := by
      apply hi.mono_set
      rw [uIcc_of_le (by linarith : -x ≤ a/2), uIcc_of_le (by linarith : -(a/2) ≤ a/2)]
      exact Icc_subset_Icc_left (by linarith)
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg, neg_neg,
      ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
    change g (-x) = _ at hx
    rw [hx]
    abel
  · dsimp only
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg, neg_neg, add_neg_cancel_right]
    exact hv

noncomputable def rotate (u : SpinorField) (z : ℝ × ℝ) := spinPhase (u (-z.2,z.1))

theorem domain_rotate {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {u dx dy : SpinorField}
    (h : IsDiracDomain a b u dx dy) :
    IsDiracDomain b a (rotate u) (rotate dy) (fun z => -rotate dx z) := by
  obtain ⟨hu,hx,hy,hv,hh⟩ := h
  refine ⟨spinPhase.comp_memLp' (hu.comp_measurePreserving (rectangle_turn a b)),
    spinPhase.comp_memLp' (hy.comp_measurePreserving (rectangle_turn a b)),
    (spinPhase.comp_memLp' (hx.comp_measurePreserving (rectangle_turn a b))).neg,?_,?_⟩
  · filter_upwards [(side_neg a).quasiMeasurePreserving.ae hh] with y hhy
    apply trace_phase hhy _ _ hb <;> simp
  · filter_upwards [hv] with x hvx
    have H := trace_phase (trace_reverse hvx ha) (K := 1) (L := -1) (by simp) (by simp) ha
    simpa only [rotate, map_neg] using H

theorem rotate_four (u : SpinorField) : rotate (rotate (rotate (rotate u))) = u := by
  funext z
  apply Prod.ext
  · change Complex.I*(Complex.I*(Complex.I*(Complex.I*_))) = _
    simp [← mul_assoc, Complex.I_mul_I]
  · simp [rotate, spinPhase]

/-- Pointwise expansion before the two integrations by parts. -/
theorem dirac_energy_density (m : ℝ) (u x y : Spinor) :
    normSq (dirac m u x y) = m^2*normSq u + normSq x + normSq y +
      2 * (Complex.I * (x.2 * star y.2 - x.1 * star y.1)).re +
      2*m*((star x.1*u.2 + star u.1*x.2).im - (star y.1*u.2 + star u.1*y.2).re) := by
  simp [normSq, dirac, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

theorem phase_norm (v : Spinor) : normSq (spinPhase v) = normSq v := by
  change Complex.normSq (Complex.I*v.1) + Complex.normSq v.2 = _
  simp [normSq]

theorem dirac_phase (m : ℝ) (u x y : Spinor) :
    dirac m (spinPhase u) (spinPhase y) (-spinPhase x) = spinPhase (dirac m u x y) := by
  apply Prod.ext
  · change ↑m * (Complex.I*u.1) - Complex.I*y.2 - (-x.2) = Complex.I*_
    dsimp [dirac]
    linear_combination x.2 * Complex.I_mul_I
  · change -↑m*u.2 - Complex.I*(Complex.I*y.1) + -(Complex.I*x.1) = _
    change -↑m*u.2 - Complex.I*(Complex.I*y.1) + -(Complex.I*x.1) = -↑m*u.2 - Complex.I*x.1 + y.1
    linear_combination -y.1 * Complex.I_mul_I

noncomputable def turnEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun z := (-z.2,z.1)
  invFun z := (z.2,-z.1)
  left_inv := by intro z; simp
  right_inv := by intro z; simp
  measurable_toFun := measurable_snd.neg.prodMk measurable_fst
  measurable_invFun := measurable_snd.prodMk measurable_fst.neg

theorem rotate_integral (a b : ℝ) (f : ℝ × ℝ → ℝ) :
    (∫ z, f (-z.2,z.1) ∂rectangleMeasure b a) = ∫ z, f z ∂rectangleMeasure a b :=
  (rectangle_turn a b).integral_comp turnEquiv.measurableEmbedding f

/-- Side interchange directly on the infimum in the OMA statement. -/
theorem lowest_swap (m : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    lowestEigenvalueSq m a b = lowestEigenvalueSq m b a := by
  unfold lowestEigenvalueSq
  congr 1
  apply Set.Subset.antisymm
  all_goals
    rintro r ⟨u,dx,dy,hu,hN,hr⟩
    refine ⟨rotate u,rotate dy,fun z => -rotate dx z,domain_rotate (by assumption) (by assumption) hu,?_,?_⟩
    · simpa only [rotate, phase_norm, rotate_integral _ _ (fun z => normSq (u z))] using hN
    · simpa only [rotate, dirac_phase, phase_norm, rotate_integral _ _ (fun z => normSq (u z)),
        rotate_integral _ _ (fun z => normSq (dirac m (u z) (dx z) (dy z)))] using hr

end DiracRectangle

namespace DiracRectangle

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

noncomputable def mode (R : V →ₗ[ℂ] V) (w : ℂ) (v : V) : V :=
  (4 : ℂ)⁻¹ • (v+w^3 • R v+w^2 • R (R v)+w • R (R (R v)))

theorem mode_character (R : V →ₗ[ℂ] V) (period : ∀ v, R (R (R (R v))) = v)
    {w : ℂ} (hw : w^4=1) (v : V) : R (mode R w v) = w • mode R w v := by
  simp only [mode,map_smul,map_add,period,smul_add,smul_smul]
  match_scalars <;> first | ring1 | linear_combination -hw/4

theorem four_modes (R : V →ₗ[ℂ] V) (v : V) :
    mode R 1 v + mode R Complex.I v + mode R (-1) v + mode R (-Complex.I) v = v := by
  simp only [mode]
  match_scalars <;> ring_nf
  norm_num [Complex.I_sq]

/-- Selection rule for an even or an odd form under rotation. -/
theorem character_pair_zero (R : V →ₗ[ℂ] V) (B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ)
    {sign w z : ℂ} {u v : V} (hu : R u = w • u) (hv : R v = z • v)
    (hB : B (R u) (R v) = sign * B u v) (hne : star w * z ≠ sign) : B u v = 0 := by
  rw [hu,hv] at hB
  simp only [map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply,
    smul_eq_mul] at hB
  apply (mul_eq_zero.mp (show (star w*z-sign)*B u v = 0 by linear_combination hB)).resolve_left
  exact sub_ne_zero.mpr hne

/-- On a low/high pair the positivity of a shifted directional energy on
l+t*r gives the cross estimate, including either zero diagonal case. -/
theorem mixed_discriminant {zl zr cross : ℝ}
    (h : ∀ t : ℝ, 0 ≤ zl+2*t*cross+t^2*zr) : cross^2 ≤ zl*zr := by
  have H := discrim_le_zero (a := zr) (b := 2*cross) (c := zl) (fun t => by linarith only [h t])
  unfold discrim at H
  linarith

end DiracRectangle

namespace DiracRectangle

open MeasureTheory

noncomputable def basisPoly (i : Fin 3) : Polynomial ℝ :=
  ![2*Polynomial.X^2-3*Polynomial.X+1, 4*Polynomial.X-4*Polynomial.X^2,
    2*Polynomial.X^2-Polynomial.X] i

noncomputable def shape (i : Fin 3) (t : ℝ) : ℝ := (basisPoly i).eval t

theorem shape_nodes (i j : Fin 3) :
    shape i ((j : ℝ)/2) = if i=j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [shape,basisPoly]

private theorem moment {p P : Polynomial ℝ} (hd : P.derivative = p) :
    (∫ x in (0 : ℝ)..1, p.eval x) = P.eval 1-P.eval 0 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => P.eval t)
  · intro x _
    simpa [hd] using P.hasDerivAt x
  · exact p.continuous.intervalIntegrable _ _

/-- Integrating the product of two quadratics once gives both reference matrices. -/
private theorem quadratic_moment (a b c d e f : ℝ) :
    (∫ x in (0 : ℝ)..1, (a+b*x+c*x^2)*(d+e*x+f*x^2)) =
      a*d + (a*e+b*d)/2 + (a*f+b*e+c*d)/3 + (b*f+c*e)/4 + c*f/5 := by
  let P : Polynomial ℝ :=
    Polynomial.C (a*d) * Polynomial.X + Polynomial.C ((a*e+b*d)/2)*Polynomial.X^2 +
    Polynomial.C ((a*f+b*e+c*d)/3)*Polynomial.X^3 +
    Polynomial.C ((b*f+c*e)/4)*Polynomial.X^4 + Polynomial.C (c*f/5)*Polynomial.X^5
  calc
    _ = ∫ x in (0 : ℝ)..1, P.derivative.eval x := by
      apply intervalIntegral.integral_congr
      intro x _
      simp [P,Polynomial.derivative_mul,Polynomial.derivative_pow]
      ring
    _ = _ := (moment (P := P) rfl).trans (by simp [P])

private noncomputable def coefA (i : Fin 3) : ℝ := ![1,0,0] i
private noncomputable def coefB (i : Fin 3) : ℝ := ![-3,4,-1] i
private noncomputable def coefC (i : Fin 3) : ℝ := ![2,-4,2] i

private theorem shape_quad (i : Fin 3) (x : ℝ) :
    shape i x = coefA i + coefB i * x + coefC i * x^2 := by
  fin_cases i <;> simp [shape,basisPoly,coefA,coefB,coefC] <;> ring

private theorem deriv_quad (i : Fin 3) (x : ℝ) :
    deriv (shape i) x = coefB i + (2*coefC i)*x + 0*x^2 := by
  rw [show deriv (shape i) x = (basisPoly i).derivative.eval x from ((basisPoly i).hasDerivAt x).deriv]
  fin_cases i <;> simp [basisPoly,coefB,coefC,Polynomial.derivative_mul,Polynomial.derivative_pow] <;> ring

theorem integral_shape_mul (i j : Fin 3) :
    (∫ x in (0 : ℝ)..1, shape i x * shape j x) =
      (![![4,2,-1],![2,16,2],![-1,2,4]] i j : ℝ)/30 := by
  simp_rw [shape_quad]
  rw [quadratic_moment]
  fin_cases i <;> fin_cases j <;> norm_num [coefA,coefB,coefC]

theorem integral_shape_deriv_mul (i j : Fin 3) :
    (∫ x in (0 : ℝ)..1, deriv (shape i) x * deriv (shape j) x) =
      (![![7,-8,1],![-8,16,-8],![1,-8,7]] i j : ℝ)/3 := by
  simp_rw [deriv_quad]
  rw [quadratic_moment]
  fin_cases i <;> fin_cases j <;> norm_num [coefB,coefC]

end DiracRectangle

namespace DiracRectangle

open Set MeasureTheory OMA.S_arxiv_2103_08881

noncomputable def jacobian (s : ℝ) := ENNReal.ofReal s⁻¹

theorem side_dilate (a : ℝ) {s : ℝ} (hs : 0 < s) : MeasurePreserving (s*·)
    (volume.restrict (sideInterval a)) (jacobian s • volume.restrict (sideInterval (s*a))) := by
  have he : (s*·) ⁻¹' sideInterval (s*a) = sideInterval a := by
    ext x
    change (-(s*a/2) < s*x ∧ s*x < s*a/2) ↔ _
    rw [show -(s*a/2) = s * -(a/2) by ring, show s*a/2 = s*(a/2) by ring,
      mul_lt_mul_iff_right₀ hs, mul_lt_mul_iff_right₀ hs]
    rfl
  have h : MeasurePreserving (s*·) volume (jacobian s • (volume : Measure ℝ)) :=
    ⟨by fun_prop, by rw [Real.map_volume_mul_left hs.ne',abs_of_pos (inv_pos.mpr hs)]; rfl⟩
  simpa only [he, Measure.restrict_smul] using h.restrict_preimage
    (show MeasurableSet (sideInterval (s*a)) from measurableSet_Ioo)

theorem rectangle_dilate (a b : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    MeasurePreserving (fun z : ℝ × ℝ => (s*z.1,t*z.2)) (rectangleMeasure a b)
      ((jacobian s * jacobian t) • rectangleMeasure (s*a) (t*b)) := by
  have h := (side_dilate a hs).prod (side_dilate b ht)
  change MeasurePreserving (Prod.map (s*·) (t*·)) ((volume.prod volume).restrict _)
    ((jacobian s * jacobian t) • (volume.prod volume).restrict _)
  simpa only [Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.prod_restrict, smul_smul, mul_comm (jacobian t) (jacobian s)] using h

theorem trace_dilate {a s : ℝ} (hs : 0 < s) {g dg : ℝ → Spinor} {k l : ℂ}
    (h : HasLineTraces (s*a) g dg k l) :
    HasLineTraces a (fun x => g (s*x)) (fun x => s • dg (s*x)) k l := by
  obtain ⟨hi,v,hv,hg,hw⟩ := h
  have hi' := hi.comp_mul_left (c := s)
  rw [show -(s*a/2)/s = -(a/2) by field_simp, show s*a/2/s = a/2 by field_simp] at hi'
  refine ⟨hi'.smul s,v,hv,?_,?_⟩
  · have H := (side_dilate a hs).quasiMeasurePreserving.ae (Measure.ae_smul_measure hg (jacobian s))
    filter_upwards [H] with x hx
    rw [intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_left,
      show s * -(a/2) = -(s*a/2) by ring]
    exact hx
  · dsimp only
    rw [intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_left,
      show s * -(a/2) = -(s*a/2) by ring, show s*(a/2) = s*a/2 by ring]
    exact hw

noncomputable def dilate (s t : ℝ) (u : SpinorField) (z : ℝ × ℝ) := u (s*z.1,t*z.2)

theorem domain_dilate {a b s t : ℝ} (hs : 0 < s) (ht : 0 < t) {u x y : SpinorField}
    (h : IsDiracDomain (s*a) (t*b) u x y) :
    IsDiracDomain a b (dilate s t u) (fun z => s • dilate s t x z)
      (fun z => t • dilate s t y z) := by
  obtain ⟨hu,hx,hy,hv,hh⟩ := h
  have hm := rectangle_dilate a b hs ht
  have hf : jacobian s * jacobian t ≠ ⊤ := by unfold jacobian; finiteness
  refine ⟨(hu.smul_measure hf).comp_measurePreserving hm,
    ((hx.smul_measure hf).comp_measurePreserving hm).const_smul s,
    ((hy.smul_measure hf).comp_measurePreserving hm).const_smul t,?_,?_⟩
  · filter_upwards [(side_dilate b ht).quasiMeasurePreserving.ae (Measure.ae_smul_measure hv (jacobian t))]
      with z hz using trace_dilate hs hz
  · filter_upwards [(side_dilate a hs).quasiMeasurePreserving.ae (Measure.ae_smul_measure hh (jacobian s))]
      with z hz using trace_dilate ht hz

noncomputable def dilateEquiv {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun z := (s*z.1,t*z.2)
  invFun z := (z.1/s,z.2/t)
  left_inv := by intro z; simp [hs.ne',ht.ne']
  right_inv := by intro z; apply Prod.ext <;> dsimp <;> field_simp
  measurable_toFun := (measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd)
  measurable_invFun := (measurable_fst.div_const s).prodMk (measurable_snd.div_const t)

theorem integral_dilate (a b : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (f : ℝ × ℝ → ℝ) :
    (∫ z, f (s*z.1,t*z.2) ∂rectangleMeasure a b) =
      (s*t)⁻¹*(∫ z, f z ∂rectangleMeasure (s*a) (t*b)) := by
  rw [(rectangle_dilate a b hs ht).integral_comp (dilateEquiv hs ht).measurableEmbedding f,
    integral_smul_measure]
  simp [jacobian, ENNReal.toReal_ofReal (inv_nonneg.mpr hs.le),
    ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le), mul_comm]

theorem trace_smul {a : ℝ} {g dg : ℝ → Spinor} {k l : ℂ}
    (h : HasLineTraces a g dg k l) (c : ℝ) :
    HasLineTraces a (fun x => c • g x) (fun x => c • dg x) k l := by
  obtain ⟨hi,v,hv,hg,hw⟩ := h
  refine ⟨hi.smul c,c • v,?_,?_,?_⟩
  · change (c : ℂ)*v.2 = k*((c : ℂ)*v.1)
    rw [hv]
    ring
  · filter_upwards [hg] with x hx
    rw [hx,smul_add,intervalIntegral.integral_smul]
  · dsimp only
    rw [intervalIntegral.integral_smul, ← smul_add]
    change (c : ℂ)*_ = l*((c : ℂ)*_)
    dsimp only at hw
    rw [hw]
    ring

theorem domain_smul {a b : ℝ} {u x y : SpinorField} (h : IsDiracDomain a b u x y) (c : ℝ) :
    IsDiracDomain a b (fun z => c • u z) (fun z => c • x z) (fun z => c • y z) := by
  obtain ⟨hu,hx,hy,hv,hh⟩ := h
  exact ⟨hu.const_smul c,hx.const_smul c,hy.const_smul c,
    hv.mono (fun _ hz => trace_smul hz c),hh.mono (fun _ hz => trace_smul hz c)⟩

noncomputable def unitPull (a b : ℝ) (u : SpinorField) (z : ℝ × ℝ) : Spinor :=
  Real.sqrt (a*b) • dilate a b u z

theorem domain_unitPull {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u x y : SpinorField}
    (h : IsDiracDomain a b u x y) :
    IsDiracDomain 1 1 (unitPull a b u) (fun z => a • unitPull a b x z)
      (fun z => b • unitPull a b y z) := by
  have H := domain_dilate (a := 1) (b := 1) ha hb (by simpa using h)
  change IsDiracDomain 1 1 (fun z => Real.sqrt (a*b) • dilate a b u z) _ _
  simpa only [unitPull,smul_comm (Real.sqrt (a*b)) a,smul_comm (Real.sqrt (a*b)) b]
    using domain_smul H (Real.sqrt (a*b))

theorem normSq_smul (c : ℝ) (v : Spinor) : normSq (c • v) = c^2*normSq v := by
  change Complex.normSq ((c : ℂ)*v.1)+Complex.normSq ((c : ℂ)*v.2) = _
  simp [normSq,Complex.normSq_ofReal]
  ring

theorem unitPull_norm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : SpinorField) :
    (∫ z, normSq (unitPull a b u z) ∂rectangleMeasure 1 1) =
      ∫ z, normSq (u z) ∂rectangleMeasure a b := by
  simp only [unitPull,normSq_smul,Real.sq_sqrt (mul_pos ha hb).le,integral_const_mul,dilate,
    integral_dilate 1 1 ha hb (fun z => normSq (u z)),mul_one]
  field_simp

theorem unitPull_inverse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : SpinorField) :
    unitPull a⁻¹ b⁻¹ (unitPull a b u) = u := by
  funext z
  have hk : 0 < Real.sqrt (a*b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  simp only [unitPull,dilate, ← mul_assoc, mul_inv_cancel₀ ha.ne',mul_inv_cancel₀ hb.ne',
    one_mul,Prod.mk.eta,smul_smul, ← mul_inv,Real.sqrt_inv]
  simp [hk.ne']

end DiracRectangle

namespace DiracRectangle

open Set

private theorem from_derivative {f : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (deriv f x) x)
    (h0 : f 0 = 0) (hd : ∀ x, 0 ≤ x → 0 ≤ deriv f x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    ((continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).continuousOn)
    (fun x _ => (hf x).differentiableAt.differentiableWithinAt)
    (fun x h => hd x (interior_subset h))
  simpa [h0] using hm (show (0 : ℝ) ∈ Ici 0 by simp) hx hx

def trig0 {K : Type*} [Field K] (_x : K) : K := 1

theorem trig0_bound {x : ℝ} : Real.cos x ≤ trig0 x := Real.cos_le_one x

def trig1 {K : Type*} [Field K] (x : K) : K := x

theorem trig1_bound {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ trig1 x := by
  exact Real.sin_le hx

def trig2 {K : Type*} [Field K] (x : K) : K := 1 - x^2/2

theorem trig2_bound {x : ℝ} (hx : 0 ≤ x) : trig2 x ≤ Real.cos x := by
  have hp (x : ℝ) : HasDerivAt trig2 (-trig1 x) x := by
    apply ((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).pow 2).div_const 2)).congr_deriv
    simp only [trig1, id_eq]
    ring
  have h (t : ℝ) := (Real.hasDerivAt_cos t).fun_sub (hp t)
  apply sub_nonneg.mp (from_derivative (f := fun t => Real.cos t - trig2 t)
    (fun t => (h t).differentiableAt.hasDerivAt) (by norm_num [trig2]) _ hx)
  intro t ht
  rw [(h t).deriv]
  linarith only [trig1_bound ht]

def trig3 {K : Type*} [Field K] (x : K) : K := x - x^3/6

theorem trig3_bound {x : ℝ} (hx : 0 ≤ x) : trig3 x ≤ Real.sin x := by
  have hp (x : ℝ) : HasDerivAt trig3 (trig2 x) x := by
    apply ((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 6)).congr_deriv
    simp only [trig2, id_eq]
    ring
  have h (t : ℝ) := (Real.hasDerivAt_sin t).fun_sub (hp t)
  apply sub_nonneg.mp (from_derivative (f := fun t => Real.sin t - trig3 t)
    (fun t => (h t).differentiableAt.hasDerivAt) (by norm_num [trig3]) _ hx)
  intro t ht
  rw [(h t).deriv]
  linarith only [trig2_bound ht]

def trig4 {K : Type*} [Field K] (x : K) : K := 1 - x^2/2 + x^4/24

theorem trig4_bound {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ trig4 x := by
  have hp (x : ℝ) : HasDerivAt trig4 (-trig3 x) x := by
    apply (((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).pow 2).div_const 2)).add (((hasDerivAt_id x).pow 4).div_const 24)).congr_deriv
    simp only [trig3, id_eq]
    ring
  have h (t : ℝ) := (hp t).fun_sub (Real.hasDerivAt_cos t)
  apply sub_nonneg.mp (from_derivative (f := fun t => trig4 t - Real.cos t)
    (fun t => (h t).differentiableAt.hasDerivAt) (by norm_num [trig4]) _ hx)
  intro t ht
  rw [(h t).deriv]
  linarith only [trig3_bound ht]

def trig5 {K : Type*} [Field K] (x : K) : K := x - x^3/6 + x^5/120

theorem trig5_bound {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ trig5 x := by
  have hp (x : ℝ) : HasDerivAt trig5 (trig4 x) x := by
    apply (((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 6)).add (((hasDerivAt_id x).pow 5).div_const 120)).congr_deriv
    simp only [trig4, id_eq]
    ring
  have h (t : ℝ) := (hp t).fun_sub (Real.hasDerivAt_sin t)
  apply sub_nonneg.mp (from_derivative (f := fun t => trig5 t - Real.sin t)
    (fun t => (h t).differentiableAt.hasDerivAt) (by norm_num [trig5]) _ hx)
  intro t ht
  rw [(h t).deriv]
  linarith only [trig4_bound ht]

def trig6 {K : Type*} [Field K] (x : K) : K := 1 - x^2/2 + x^4/24 - x^6/720

theorem trig6_bound {x : ℝ} (hx : 0 ≤ x) : trig6 x ≤ Real.cos x := by
  have hp (x : ℝ) : HasDerivAt trig6 (-trig5 x) x := by
    apply ((((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).pow 2).div_const 2)).add (((hasDerivAt_id x).pow 4).div_const 24)).sub (((hasDerivAt_id x).pow 6).div_const 720)).congr_deriv
    simp only [trig5, id_eq]
    ring
  have h (t : ℝ) := (Real.hasDerivAt_cos t).fun_sub (hp t)
  apply sub_nonneg.mp (from_derivative (f := fun t => Real.cos t - trig6 t)
    (fun t => (h t).differentiableAt.hasDerivAt) (by norm_num [trig6]) _ hx)
  intro t ht
  rw [(h t).deriv]
  linarith only [trig5_bound ht]

def trig7 {K : Type*} [Field K] (x : K) : K := x - x^3/6 + x^5/120 - x^7/5040

theorem trig7_bound {x : ℝ} (hx : 0 ≤ x) : trig7 x ≤ Real.sin x := by
  have hp (x : ℝ) : HasDerivAt trig7 (trig6 x) x := by
    apply ((((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 6)).add (((hasDerivAt_id x).pow 5).div_const 120)).sub (((hasDerivAt_id x).pow 7).div_const 5040)).congr_deriv
    simp only [trig6, id_eq]
    ring
  have h (t : ℝ) := (Real.hasDerivAt_sin t).fun_sub (hp t)
  apply sub_nonneg.mp (from_derivative (f := fun t => Real.sin t - trig7 t)
    (fun t => (h t).differentiableAt.hasDerivAt) (by norm_num [trig7]) _ hx)
  intro t ht
  rw [(h t).deriv]
  linarith only [trig6_bound ht]

def trig8 {K : Type*} [Field K] (x : K) : K := 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320

theorem trig8_bound {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ trig8 x := by
  have hp (x : ℝ) : HasDerivAt trig8 (-trig7 x) x := by
    apply (((((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).pow 2).div_const 2)).add (((hasDerivAt_id x).pow 4).div_const 24)).sub (((hasDerivAt_id x).pow 6).div_const 720)).add (((hasDerivAt_id x).pow 8).div_const 40320)).congr_deriv
    simp only [trig7, id_eq]
    ring
  have h (t : ℝ) := (hp t).fun_sub (Real.hasDerivAt_cos t)
  apply sub_nonneg.mp (from_derivative (f := fun t => trig8 t - Real.cos t)
    (fun t => (h t).differentiableAt.hasDerivAt) (by norm_num [trig8]) _ hx)
  intro t ht
  rw [(h t).deriv]
  linarith only [trig7_bound ht]

def trig9 {K : Type*} [Field K] (x : K) : K := x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880

theorem trig9_bound {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ trig9 x := by
  have hp (x : ℝ) : HasDerivAt trig9 (trig8 x) x := by
    apply (((((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 6)).add (((hasDerivAt_id x).pow 5).div_const 120)).sub (((hasDerivAt_id x).pow 7).div_const 5040)).add (((hasDerivAt_id x).pow 9).div_const 362880)).congr_deriv
    simp only [trig8, id_eq]
    ring
  have h (t : ℝ) := (hp t).fun_sub (Real.hasDerivAt_sin t)
  apply sub_nonneg.mp (from_derivative (f := fun t => trig9 t - Real.sin t)
    (fun t => (h t).differentiableAt.hasDerivAt) (by norm_num [trig9]) _ hx)
  intro t ht
  rw [(h t).deriv]
  linarith only [trig8_bound ht]

def trig10 {K : Type*} [Field K] (x : K) : K := 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800

theorem trig10_bound {x : ℝ} (hx : 0 ≤ x) : trig10 x ≤ Real.cos x := by
  have hp (x : ℝ) : HasDerivAt trig10 (-trig9 x) x := by
    apply ((((((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).pow 2).div_const 2)).add (((hasDerivAt_id x).pow 4).div_const 24)).sub (((hasDerivAt_id x).pow 6).div_const 720)).add (((hasDerivAt_id x).pow 8).div_const 40320)).sub (((hasDerivAt_id x).pow 10).div_const 3628800)).congr_deriv
    simp only [trig9, id_eq]
    ring
  have h (t : ℝ) := (Real.hasDerivAt_cos t).fun_sub (hp t)
  apply sub_nonneg.mp (from_derivative (f := fun t => Real.cos t - trig10 t)
    (fun t => (h t).differentiableAt.hasDerivAt) (by norm_num [trig10]) _ hx)
  intro t ht
  rw [(h t).deriv]
  linarith only [trig9_bound ht]

def trig11 {K : Type*} [Field K] (x : K) : K := x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800

theorem trig11_bound {x : ℝ} (hx : 0 ≤ x) : trig11 x ≤ Real.sin x := by
  have hp (x : ℝ) : HasDerivAt trig11 (trig10 x) x := by
    apply ((((((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 6)).add (((hasDerivAt_id x).pow 5).div_const 120)).sub (((hasDerivAt_id x).pow 7).div_const 5040)).add (((hasDerivAt_id x).pow 9).div_const 362880)).sub (((hasDerivAt_id x).pow 11).div_const 39916800)).congr_deriv
    simp only [trig10, id_eq]
    ring
  have h (t : ℝ) := (Real.hasDerivAt_sin t).fun_sub (hp t)
  apply sub_nonneg.mp (from_derivative (f := fun t => Real.sin t - trig11 t)
    (fun t => (h t).differentiableAt.hasDerivAt) (by norm_num [trig11]) _ hx)
  intro t ht
  rw [(h t).deriv]
  linarith only [trig10_bound ht]

def trig12 {K : Type*} [Field K] (x : K) : K := 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600

theorem trig12_bound {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ trig12 x := by
  have hp (x : ℝ) : HasDerivAt trig12 (-trig11 x) x := by
    apply (((((((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).pow 2).div_const 2)).add (((hasDerivAt_id x).pow 4).div_const 24)).sub (((hasDerivAt_id x).pow 6).div_const 720)).add (((hasDerivAt_id x).pow 8).div_const 40320)).sub (((hasDerivAt_id x).pow 10).div_const 3628800)).add (((hasDerivAt_id x).pow 12).div_const 479001600)).congr_deriv
    simp only [trig11, id_eq]
    ring
  have h (t : ℝ) := (hp t).fun_sub (Real.hasDerivAt_cos t)
  apply sub_nonneg.mp (from_derivative (f := fun t => trig12 t - Real.cos t)
    (fun t => (h t).differentiableAt.hasDerivAt) (by norm_num [trig12]) _ hx)
  intro t ht
  rw [(h t).deriv]
  linarith only [trig11_bound ht]

def trig13 {K : Type*} [Field K] (x : K) : K := x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800

theorem trig13_bound {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ trig13 x := by
  have hp (x : ℝ) : HasDerivAt trig13 (trig12 x) x := by
    apply (((((((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 6)).add (((hasDerivAt_id x).pow 5).div_const 120)).sub (((hasDerivAt_id x).pow 7).div_const 5040)).add (((hasDerivAt_id x).pow 9).div_const 362880)).sub (((hasDerivAt_id x).pow 11).div_const 39916800)).add (((hasDerivAt_id x).pow 13).div_const 6227020800)).congr_deriv
    simp only [trig12, id_eq]
    ring
  have h (t : ℝ) := (hp t).fun_sub (Real.hasDerivAt_sin t)
  apply sub_nonneg.mp (from_derivative (f := fun t => trig13 t - Real.sin t)
    (fun t => (h t).differentiableAt.hasDerivAt) (by norm_num [trig13]) _ hx)
  intro t ht
  rw [(h t).deriv]
  linarith only [trig12_bound ht]

def trig14 {K : Type*} [Field K] (x : K) : K := 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200

theorem trig14_bound {x : ℝ} (hx : 0 ≤ x) : trig14 x ≤ Real.cos x := by
  have hp (x : ℝ) : HasDerivAt trig14 (-trig13 x) x := by
    apply ((((((((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).pow 2).div_const 2)).add (((hasDerivAt_id x).pow 4).div_const 24)).sub (((hasDerivAt_id x).pow 6).div_const 720)).add (((hasDerivAt_id x).pow 8).div_const 40320)).sub (((hasDerivAt_id x).pow 10).div_const 3628800)).add (((hasDerivAt_id x).pow 12).div_const 479001600)).sub (((hasDerivAt_id x).pow 14).div_const 87178291200)).congr_deriv
    simp only [trig13, id_eq]
    ring
  have h (t : ℝ) := (Real.hasDerivAt_cos t).fun_sub (hp t)
  apply sub_nonneg.mp (from_derivative (f := fun t => Real.cos t - trig14 t)
    (fun t => (h t).differentiableAt.hasDerivAt) (by norm_num [trig14]) _ hx)
  intro t ht
  rw [(h t).deriv]
  linarith only [trig13_bound ht]

def trig15 {K : Type*} [Field K] (x : K) : K := x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800 - x^15/1307674368000

theorem trig15_bound {x : ℝ} (hx : 0 ≤ x) : trig15 x ≤ Real.sin x := by
  have hp (x : ℝ) : HasDerivAt trig15 (trig14 x) x := by
    apply ((((((((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 6)).add (((hasDerivAt_id x).pow 5).div_const 120)).sub (((hasDerivAt_id x).pow 7).div_const 5040)).add (((hasDerivAt_id x).pow 9).div_const 362880)).sub (((hasDerivAt_id x).pow 11).div_const 39916800)).add (((hasDerivAt_id x).pow 13).div_const 6227020800)).sub (((hasDerivAt_id x).pow 15).div_const 1307674368000)).congr_deriv
    simp only [trig14, id_eq]
    ring
  have h (t : ℝ) := (Real.hasDerivAt_sin t).fun_sub (hp t)
  apply sub_nonneg.mp (from_derivative (f := fun t => Real.sin t - trig15 t)
    (fun t => (h t).differentiableAt.hasDerivAt) (by norm_num [trig15]) _ hx)
  intro t ht
  rw [(h t).deriv]
  linarith only [trig14_bound ht]

def trig16 {K : Type*} [Field K] (x : K) : K := 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200 + x^16/20922789888000

theorem trig16_bound {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ trig16 x := by
  have hp (x : ℝ) : HasDerivAt trig16 (-trig15 x) x := by
    apply (((((((((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).pow 2).div_const 2)).add (((hasDerivAt_id x).pow 4).div_const 24)).sub (((hasDerivAt_id x).pow 6).div_const 720)).add (((hasDerivAt_id x).pow 8).div_const 40320)).sub (((hasDerivAt_id x).pow 10).div_const 3628800)).add (((hasDerivAt_id x).pow 12).div_const 479001600)).sub (((hasDerivAt_id x).pow 14).div_const 87178291200)).add (((hasDerivAt_id x).pow 16).div_const 20922789888000)).congr_deriv
    simp only [trig15, id_eq]
    ring
  have h (t : ℝ) := (hp t).fun_sub (Real.hasDerivAt_cos t)
  apply sub_nonneg.mp (from_derivative (f := fun t => trig16 t - Real.cos t)
    (fun t => (h t).differentiableAt.hasDerivAt) (by norm_num [trig16]) _ hx)
  intro t ht
  rw [(h t).deriv]
  linarith only [trig15_bound ht]

def trig17 {K : Type*} [Field K] (x : K) : K := x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800 - x^15/1307674368000 + x^17/355687428096000

theorem trig17_bound {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ trig17 x := by
  have hp (x : ℝ) : HasDerivAt trig17 (trig16 x) x := by
    apply (((((((((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 6)).add (((hasDerivAt_id x).pow 5).div_const 120)).sub (((hasDerivAt_id x).pow 7).div_const 5040)).add (((hasDerivAt_id x).pow 9).div_const 362880)).sub (((hasDerivAt_id x).pow 11).div_const 39916800)).add (((hasDerivAt_id x).pow 13).div_const 6227020800)).sub (((hasDerivAt_id x).pow 15).div_const 1307674368000)).add (((hasDerivAt_id x).pow 17).div_const 355687428096000)).congr_deriv
    simp only [trig16, id_eq]
    ring
  have h (t : ℝ) := (hp t).fun_sub (Real.hasDerivAt_sin t)
  apply sub_nonneg.mp (from_derivative (f := fun t => trig17 t - Real.sin t)
    (fun t => (h t).differentiableAt.hasDerivAt) (by norm_num [trig17]) _ hx)
  intro t ht
  rw [(h t).deriv]
  linarith only [trig16_bound ht]

end DiracRectangle

namespace DiracRectangle

noncomputable def aspectH (a : ℝ) := (a + a⁻¹) / 2
noncomputable def aspectC (a : ℝ) := (a^2 + a⁻¹^2) / 2
noncomputable def aspectS (a : ℝ) := (a^2 - a⁻¹^2) / 2
noncomputable def alpha : ℝ := 117 / 200

theorem aspectH_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    aspectH a ≤ aspectH b := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hp := mul_nonneg (sub_nonneg.mpr hab)
    (show 0 ≤ a*b-1 by nlinarith [mul_nonneg (sub_nonneg.mpr ha) hb'.le])
  unfold aspectH
  field_simp
  nlinarith

theorem aspectC_eq (a : ℝ) (ha : 0 < a) : aspectC a = 2 * aspectH a ^ 2 - 1 := by
  unfold aspectC aspectH
  field_simp
  ring

theorem aspectS_sq (a : ℝ) (ha : 0 < a) : aspectS a ^ 2 = aspectC a ^ 2 - 1 := by
  unfold aspectS aspectC
  field_simp
  ring

theorem aspectC_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    aspectC a ≤ aspectC b := by
  have h := aspectH_mono ha hab
  have h₁ := aspectH_mono (a := 1) le_rfl ha
  rw [show aspectH 1 = 1 by norm_num [aspectH]] at h₁
  rw [aspectC_eq a (by linarith), aspectC_eq b (by linarith)]
  nlinarith [sq_nonneg (aspectH b - aspectH a),
    mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ aspectH a by linarith)]

theorem sector_weights {a : ℝ} (ha : 1 ≤ a) (hb : a ≤ 8/5) :
    let c := aspectC a
    let h := aspectH a
    let t := (c^2-1)/(alpha*c)
    0 ≤ c-t ∧ 0 ≤ h-c+t*(1-1/(2*h)) ∧ t*(alpha*c) = aspectS a^2 := by
  dsimp only
  have h₁ := aspectH_mono (a := 1) le_rfl ha
  have c₁ := aspectC_mono (a := 1) le_rfl ha
  have c₂ := aspectC_mono ha hb
  rw [show aspectH 1 = 1 by norm_num [aspectH]] at h₁
  rw [show aspectC 1 = 1 by norm_num [aspectC]] at c₁
  rw [show aspectC (8/5) = 4721/3200 by norm_num [aspectC]] at c₂
  have hc : 0 < aspectC a := by linarith
  have hh : 0 < aspectH a := by linarith
  have hα : 0 < alpha := by norm_num [alpha]
  have hprod := mul_pos hα hc
  have hsq := mul_nonneg (sub_nonneg.mpr c₂)
    (show 0 ≤ 9442 / 6400 + aspectC a by linarith)
  have heq := aspectC_eq a (by linarith)
  constructor
  · apply sub_nonneg.mpr
    apply (div_le_iff₀ hprod).mpr
    norm_num [alpha] at *
    nlinarith [sq_nonneg (aspectC a)]
  constructor
  · have step : aspectC a - 1/aspectC a ≤ (aspectC a ^2-1)/(alpha*aspectC a) := by
      apply (le_div_iff₀ hprod).mpr
      field_simp
      unfold alpha
      nlinarith [mul_nonneg (sub_nonneg.mpr c₁) (sq_nonneg (aspectC a)),
        mul_nonneg hc.le (sub_nonneg.mpr c₁)]
    have id : aspectH a-aspectC a + (aspectC a-1/aspectC a)*(1-1/(2*aspectH a))
        = (aspectH a-1)/aspectC a := by
      field_simp
      nlinarith [congrArg (fun z : ℝ => z * aspectC a) heq]
    have w : 0 ≤ 1-1/(2*aspectH a) := by
      apply sub_nonneg.mpr
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hpos := div_nonneg (sub_nonneg.mpr h₁) hc.le
    linarith [mul_le_mul_of_nonneg_right step w]
  · rw [div_mul_cancel₀ _ hprod.ne', aspectS_sq _ (by linarith)]

/-- Low-sector comparison, with the square energy and the trial upper bound
kept separate. All energies in this statement are unnormalized. -/
theorem low_sector {c h m d E U G B N : ℝ} (hc : 1 < c) (hm : 0 ≤ m)
    (hB : 0 ≤ B) (hN : 0 ≤ N) (hsq : E*N ≤ G+m*B) (hU : E ≤ U)
    (hd : (1-alpha*c/(c+1))*U ≤ d)
    (hcoef : 0 ≤ c-(c^2-1)/(alpha*c))
    (hboundary : 0 ≤ h-c+(c^2-1)/(alpha*c)*(1-1/(2*h))) :
    E*N ≤ c*G + h*m*B - (c^2-1)/(alpha*c)*(G+m/(2*h)*B-d*N) := by
  let t := (c^2-1)/(alpha*c)
  have hc' : 0 < c := by linarith
  have hα : 0 < alpha := by norm_num [alpha]
  have ht : 0 ≤ t := div_nonneg (by nlinarith [sq_nonneg (c-1)]) (by positivity)
  have hfac : 0 ≤ 1-alpha*c/(c+1) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by linarith)).mpr
    unfold alpha
    linarith
  have hind := (mul_le_mul_of_nonneg_left hU hfac).trans hd
  have hid : t*(alpha*c/(c+1)) = c-1 := by
    dsimp [t]
    field_simp
    ring
  have hE : 0 ≤ (c-1)*E-t*(E-d) := by
    nlinarith only [mul_nonneg ht (sub_nonneg.mpr hind),
      congrArg (fun z : ℝ => z*E) hid]
  have h₁ := mul_le_mul_of_nonneg_left hsq hcoef
  have h₂ := mul_nonneg (mul_nonneg hm hB) hboundary
  have h₃ := mul_nonneg hE hN
  dsimp [t] at h₃
  simp only [div_eq_mul_inv] at *
  linarith only [h₁,h₂,h₃]

theorem high_sector {c h m d E U H G B N : ℝ} (hc : 0 < c) (hN : 0 ≤ N)
    (hU : E ≤ U)
    (hgap : H*N ≤ G + (m*((1-alpha)*h+alpha/(2*h))/((1-alpha)*c))*B)
    (hcert : U ≤ (1-alpha)*c*H+alpha*c*d)
    (hgeo : c = 2*h^2-1) (hh : 0 < h) :
    E*N ≤ c*G+h*m*B-alpha*c*(G+m/(2*h)*B-d*N) := by
  have hA : 0 < (1-alpha)*c := mul_pos (by norm_num [alpha]) hc
  have h₁ := mul_le_mul_of_nonneg_left hgap hA.le
  have h₂ := mul_le_mul_of_nonneg_right (hU.trans hcert) hN
  have hJ : m*((1-alpha)*h+alpha/(2*h)) = h*m-alpha*c*(m/(2*h)) := by
    rw [hgeo]
    field_simp
    ring
  have canc (j : ℝ) : ((1-alpha)*c) * (j / ((1-alpha)*c) * B) = j*B := by
    rw [← mul_assoc, mul_comm ((1-alpha)*c), div_mul_cancel₀ _ hA.ne']
  rw [mul_add, canc, hJ] at h₁
  linarith only [h₁,h₂]

theorem mixed_energy_penalty {s z₁ z₂ t₁ t₂ cross : ℝ} 
    (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (ht : t₁*t₂ = s^2) (hcross : cross^2 ≤ z₁*z₂) :
    -(t₁*z₁+t₂*z₂) ≤ 2*s*cross := by
  have h := mul_le_mul_of_nonneg_left hcross (sq_nonneg s)
  have hsq : (2*s*cross)^2 ≤ (t₁*z₁+t₂*z₂)^2 := by
    nlinarith only [sq_nonneg (t₁*z₁-t₂*z₂), h,
      congrArg (fun u : ℝ => u*z₁*z₂) ht]
  nlinarith [sq_abs (2*s*cross), neg_abs_le (2*s*cross),
    mul_nonneg ht₁ hz₁, mul_nonneg ht₂ hz₂, abs_nonneg (2*s*cross)]

theorem perimeter_side {a : ℝ} (ha : 0 < a) : 2-a ≤ a⁻¹ := by
  rw [← one_div, le_div_iff₀ ha]
  nlinarith [sq_nonneg (a-1)]

theorem elongated_bound {a : ℝ} (ha : 3 ≤ a) :
    2 * Real.pi ^ 2 ≤ (a ^ 2 + a⁻¹ ^ 2) * (Real.pi / 2) ^ 2 := by
  have h : 8 ≤ a^2+a⁻¹^2 := by nlinarith [sq_nonneg (a-3), sq_nonneg a⁻¹]
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg Real.pi)]

end DiracRectangle

namespace DiracRectangle

def slope0 : ℚ := 365993116320/131276958337
def intercept0 : ℚ := 130045837120/18753851191
def slope1 : ℚ := 254265287424/98486460193
def intercept1 : ℚ := 685447086336/98486460193
def slope2 : ℚ := 3151790700/1318117631
def intercept2 : ℚ := 101944668440/14499293941
def slope3 : ℚ := 35701855040/17386012003
def intercept3 : ℚ := 379810779520/52158036009
def slope4 : ℚ := 538397502720/352679687299
def intercept4 : ℚ := 8524627339520/1058039061897
def slope5 : ℚ := 359679922560/311820356483
def intercept5 : ℚ := 8399413507840/935461069449
def slope6 : ℚ := 92817914880/132820109413
def intercept6 : ℚ := 1427547686400/132820109413
def slope7 : ℚ := 88420150080/233667559789
def intercept7 : ℚ := 2982300700160/233667559789
def slope8 : ℚ := 21669155520/107387268083
def intercept8 : ℚ := 4663583225600/322161804249

def upperLine (i : Nat) (m : ℚ) : ℚ := match i with
  | 0 => intercept0+m*slope0
  | 1 => intercept2+m*slope2
  | 2 => intercept4+m*slope4
  | 3 => intercept7+m*slope7
  | _ => 987/50

end DiracRectangle

namespace DiracRectangle

open Set MeasureTheory OMA.S_arxiv_2103_08881

/-- A real coordinate of a spinor line, including both exact endpoint values. -/
theorem project_line {a b : ℝ} (hab : a ≤ b) {g dg : ℝ → Spinor} {v : Spinor}
    (hi : IntervalIntegrable dg volume a b)
    (hg : ∀ᵐ x ∂volume.restrict (Ioo a b), g x = v + ∫ s in a..x, dg s)
    (L : Spinor →L[ℝ] ℝ) :
    ∃ f : ℝ → ℝ, AbsolutelyContinuousOnInterval f a b ∧ f a = L v ∧
      f b = L (v+∫ s in a..b, dg s) ∧
      ∀ᵐ x ∂volume.restrict (uIoc a b), f x = L (g x) ∧ deriv f x = L (dg x) := by
  let d := fun x => L (dg x)
  let f := fun x => L v + ∫ s in a..x, d s
  have hd : IntervalIntegrable d volume a b := ⟨L.integrable_comp hi.1,L.integrable_comp hi.2⟩
  have hC : AbsolutelyContinuousOnInterval (fun _ : ℝ => L v) a b :=
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  refine ⟨f,hC.add (hd.absolutelyContinuousOnInterval_intervalIntegral (by simp)),by simp [f],?_,?_⟩
  · simp [f,d,L.intervalIntegral_comp_comm hi]
  · rw [uIoc_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
    have hder := ae_restrict_of_ae (μ := volume) (s := Ioo a b) hd.ae_hasDerivAt_integral
    filter_upwards [hg, hder, ae_restrict_mem (μ := volume) (show MeasurableSet (Ioo a b) from measurableSet_Ioo)]
      with x hx hx' hxab
    have hu : x ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hxab
    have hpart : IntervalIntegrable dg volume a x := by
      apply hi.mono_set
      rw [uIcc_of_le hxab.1.le, uIcc_of_le hab]
      exact Icc_subset_Icc_right hxab.2.le
    refine ⟨?_,((hx' hu a (by simp)).const_add (L v)).deriv⟩
    simp [f,d,hx,L.intervalIntegral_comp_comm hpart]

theorem projected_picone {a b k p : ℝ} {g dg : ℝ → Spinor} {v : Spinor}
    (hab : a ≤ b) (hi : IntervalIntegrable dg volume a b)
    (hg : ∀ᵐ x ∂volume.restrict (Ioo a b), g x = v + ∫ s in a..x, dg s)
    (L : Spinor →L[ℝ] ℝ) (hz : L v = 0)
    (hg₂ : IntervalIntegrable (fun x => L (dg x)^2) volume a b)
    (hk : 0 < k) (hπ : k*(b-a) < Real.pi)
    (hs : 0 < k*Real.cos (k*(b-a))+p*Real.sin (k*(b-a))) :
    k^2*(∫ x in a..b, L (g x)^2) ≤ (∫ x in a..b, L (dg x)^2)+p*L (v+∫ x in a..b, dg x)^2 := by
  obtain ⟨f,hf,ha,hb,hfd⟩ := project_line hab hi hg L
  have h₁ : (fun x => f x^2) =ᵐ[volume.restrict (uIoc a b)] fun x => L (g x)^2 :=
    hfd.mono fun _ h => congrArg (·^2) h.1
  have h₂ : (fun x => deriv f x^2) =ᵐ[volume.restrict (uIoc a b)] fun x => L (dg x)^2 :=
    hfd.mono fun _ h => congrArg (·^2) h.2
  have res := dirichlet_robin_energy hab hk hπ hs hf (ha.trans hz)
    ((intervalIntegrable_congr_ae h₂).mpr hg₂)
  rwa [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp h₁),
    intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp h₂),hb] at res

/-- Integration by parts for any two real coordinates of a spinor satisfying
the line-representative relation. This form uses the actual supplied derivative. -/
theorem projected_product {a b : ℝ} {g dg : ℝ → Spinor} {v : Spinor}
    (hab : a ≤ b) (hi : IntervalIntegrable dg volume a b)
    (hg : ∀ᵐ x ∂volume.restrict (Ioo a b), g x = v + ∫ s in a..x, dg s)
    (L M : Spinor →L[ℝ] ℝ) :
    let w := v+∫ s in a..b, dg s
    (∫ x in a..b, L (dg x)*M (g x)+L (g x)*M (dg x)) = L w*M w-L v*M v := by
  obtain ⟨f,hf,fa,fb,fd⟩ := project_line hab hi hg L
  obtain ⟨q,hq,qa,qb,qd⟩ := project_line hab hi hg M
  have eq := hf.integral_deriv_mul_eq_sub hq
  rw [fa,fb,qa,qb] at eq
  refine (intervalIntegral.integral_congr_ae ?_).trans eq
  apply (ae_restrict_iff' measurableSet_uIoc).mp
  filter_upwards [fd,qd] with x hx hy
  rw [hx.1,hx.2,hy.1,hy.2]

end DiracRectangle

namespace DiracRectangle

open Set MeasureTheory

/-- On the horizontal slice of the triangle, the right endpoint is diagonal
and Dirichlet, while the cosine multiplier has zero derivative at the origin. -/
theorem triangle_cosine {L t k : ℝ} (ht : 0 ≤ t) (htL : t ≤ L) (hk : 0 ≤ k)
    (hangle : k*L < Real.pi/2) {g : ℝ → ℝ}
    (hg : AbsolutelyContinuousOnInterval g 0 t) (hz : g t = 0)
    (hg₂ : IntervalIntegrable (fun x => deriv g x^2) volume 0 t) :
    k^2*(∫ x in 0..t, g x^2) ≤ ∫ x in 0..t, deriv g x^2 := by
  let r := fun x : ℝ => -(k*Real.sin (k*x))/Real.cos (k*x)
  have hc (x : ℝ) (hx : x ∈ Icc 0 t) : 0 < Real.cos (k*x) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · nlinarith only [Real.pi_pos, mul_nonneg hk hx.1]
    · exact (mul_le_mul_of_nonneg_left (hx.2.trans htL) hk).trans_lt hangle
  have hr : ContDiffOn ℝ 1 r (uIcc 0 t) := by
    apply ContDiffOn.div
    · fun_prop
    · fun_prop
    · intro x hx
      exact (hc x (by simpa [uIcc_of_le ht] using hx)).ne'
  have hode (x : ℝ) (hx : x ∈ Icc 0 t) : HasDerivAt r (-(k^2)-r x^2) x := by
    have H : HasDerivAt (fun z : ℝ => k*z) k x := by simpa using (hasDerivAt_id x).const_mul k
    apply (((H.sin.const_mul k).neg).div H.cos (hc x hx).ne').congr_deriv
    unfold r
    field_simp [(hc x hx).ne']
    simp only [Pi.neg_apply]
    ring
  simpa [r,hz] using riccati_energy ht hg hr.absolutelyContinuousOnInterval hg₂ hode

/-- On the vertical slice, the diagonal is the lower Dirichlet endpoint. A
phase of k*s uses the Robin sign at k*L for every slice, however short. -/
theorem triangle_sine {L s k p : ℝ} (hs : 0 ≤ s) (hsL : s ≤ L) (hk : 0 < k)
    (hangle : k*L < Real.pi) (hrobin : 0 < k*Real.cos (k*L)+p*Real.sin (k*L))
    {g : ℝ → ℝ} (hg : AbsolutelyContinuousOnInterval g s L) (hz : g s = 0)
    (hg₂ : IntervalIntegrable (fun x => deriv g x^2) volume s L) :
    k^2*(∫ x in s..L, g x^2) ≤ (∫ x in s..L, deriv g x^2)+p*g L^2 := by
  rcases hs.eq_or_lt with rfl | hs
  · exact dirichlet_robin_energy hsL hk (by simpa using hangle) (by simpa using hrobin) hg hz hg₂
  · apply sine_energy (δ := k*s) hsL hk (mul_pos hk hs) _ _ hg hz hg₂
    · linarith
    · rw [show k*(L-s)+k*s = k*L by ring]
      exact hrobin.le

/-- Fubini over the upper triangle via an indicator on the enclosing square. -/
theorem triangle_swap {L : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ → ℝ)
    (hf : Integrable (fun z : ℝ × ℝ => if z.1 ≤ z.2 then f z.1 z.2 else 0)
      ((volume.restrict (Ioc 0 L)).prod (volume.restrict (Ioc 0 L)))) :
    (∫ s in 0..L, ∫ t in s..L, f s t) = ∫ t in 0..L, ∫ s in 0..t, f s t := by
  have h := integral_integral_swap (f := fun s t => if s ≤ t then f s t else 0) hf
  rw [intervalIntegral.integral_of_le hL, intervalIntegral.integral_of_le hL]
  refine Eq.trans ?_ (h.trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    dsimp only
    rw [intervalIntegral.integral_of_le hs.2]
    have he : Ioc 0 L ∩ Ici s = Icc s L := by ext t; simp; grind [hs.1]
    change _ = ∫ t in Ioc 0 L, (Ici s).indicator (f s) t
    rw [setIntegral_indicator measurableSet_Ici, he, integral_Icc_eq_integral_Ioc]
  · symm
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [intervalIntegral.integral_of_le ht.1.le]
    have he : Ioc 0 L ∩ Iic t = Ioc 0 t := by ext s; simp; grind [ht.2]
    change _ = ∫ s in Ioc 0 L, (Iic t).indicator (fun s => f s t) s
    rw [setIntegral_indicator measurableSet_Iic, he]

/-- The gap on 0 ≤ s ≤ t ≤ L. For an even-even antisymmetric function this
triangle represents one eighth of the full centered square. -/
theorem triangle_energy {L e o p : ℝ} (hL : 0 ≤ L) (he : 0 ≤ e)
    (heL : e*L < Real.pi/2) (ho : 0 < o) (hoL : o*L < Real.pi)
    (hsign : 0 < o*Real.cos (o*L)+p*Real.sin (o*L)) (f : ℝ → ℝ → ℝ)
    (hz : ∀ t ∈ Icc 0 L, f t t = 0)
    (hx : ∀ t ∈ Icc 0 L, AbsolutelyContinuousOnInterval (fun s => f s t) 0 t)
    (hy : ∀ s ∈ Icc 0 L, AbsolutelyContinuousOnInterval (f s) s L)
    (hx₂ : ∀ t ∈ Icc 0 L, IntervalIntegrable (fun s => deriv (fun z => f z t) s^2) volume 0 t)
    (hy₂ : ∀ s ∈ Icc 0 L, IntervalIntegrable (fun t => deriv (f s) t^2) volume s L)
    (hf : Integrable (fun z : ℝ × ℝ => if z.1 ≤ z.2 then f z.1 z.2^2 else 0)
      ((volume.restrict (Ioc 0 L)).prod (volume.restrict (Ioc 0 L))))
    (hNx : IntervalIntegrable (fun t => ∫ s in 0..t, f s t^2) volume 0 L)
    (hNy : IntervalIntegrable (fun s => ∫ t in s..L, f s t^2) volume 0 L)
    (hX : IntervalIntegrable (fun t => ∫ s in 0..t, deriv (fun z => f z t) s^2) volume 0 L)
    (hY : IntervalIntegrable (fun s => ∫ t in s..L, deriv (f s) t^2) volume 0 L)
    (hB : IntervalIntegrable (fun s => f s L^2) volume 0 L) :
    (e^2+o^2)*(∫ s in 0..L, ∫ t in s..L, f s t^2) ≤
      (∫ t in 0..L, ∫ s in 0..t, deriv (fun z => f z t) s^2) +
      (∫ s in 0..L, ∫ t in s..L, deriv (f s) t^2) + p*(∫ s in 0..L, f s L^2) := by
  have Hx := intervalIntegral.integral_mono_on hL (hNx.const_mul (e^2)) hX
    (fun t ht => triangle_cosine ht.1 ht.2 he heL (hx t ht) (hz t ht) (hx₂ t ht))
  have Hy := intervalIntegral.integral_mono_on hL (hNy.const_mul (o^2)) (hY.add (hB.const_mul p))
    (fun s hs => triangle_sine hs.1 hs.2 ho hoL hsign (hy s hs) (hz s hs) (hy₂ s hs))
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hY (hB.const_mul p)] at Hx Hy
  rw [← triangle_swap hL (fun s t => f s t^2) hf] at Hx
  linarith only [Hx,Hy]

end DiracRectangle

namespace DiracRectangle

open Set MeasureTheory OMA.S_arxiv_2103_08881

private theorem trace_sum {a : ℝ} (ha : 0 ≤ a) {f g x y : ℝ → Spinor} {k l : ℂ}
    (hf : HasLineTraces a f x k l) (hg : HasLineTraces a g y k l) :
    HasLineTraces a (f+g) (x+y) k l := by
  obtain ⟨hi,v,hv,hf,hv'⟩ := hf
  obtain ⟨hj,w,hw,hg,hw'⟩ := hg
  refine ⟨hi.add hj,v+w,?_,?_,?_⟩
  · simp [hv,hw,mul_add]
  · filter_upwards [hf,hg,ae_restrict_mem (show MeasurableSet (sideInterval a) from measurableSet_Ioo)]
      with t ht hu hmem
    have H : uIcc (-(a/2)) t ⊆ uIcc (-(a/2)) (a/2) := by
      rw [uIcc_of_le hmem.1.le, uIcc_of_le (by linarith : -(a/2) ≤ a/2)]
      exact Icc_subset_Icc_right hmem.2.le
    simp only [Pi.add_apply,ht,hu, intervalIntegral.integral_add (hi.mono_set H) (hj.mono_set H)]
    abel
  · dsimp only [Pi.add_apply]
    rw [intervalIntegral.integral_add hi hj, add_add_add_comm v w]
    dsimp only at hv' hw'
    simp only [Prod.snd_add,Prod.fst_add,hv',hw',mul_add]

private theorem trace_csmul {a : ℝ} {f x : ℝ → Spinor} {k l : ℂ}
    (hf : HasLineTraces a f x k l) (c : ℂ) : HasLineTraces a (c • f) (c • x) k l := by
  obtain ⟨hi,v,hv,hg,hw⟩ := hf
  refine ⟨hi.smul c,c • v,?_,?_,?_⟩
  · change c*v.2 = k*(c*v.1)
    rw [hv]
    ring
  · filter_upwards [hg] with t ht
    simp [Pi.smul_apply,ht,smul_add,intervalIntegral.integral_smul]
  · dsimp only [Pi.smul_apply]
    rw [intervalIntegral.integral_smul, ← smul_add]
    change c*_ = l*(c*_)
    dsimp only at hw
    rw [hw]
    ring

abbrev Jets := SpinorField × SpinorField × SpinorField

noncomputable def domainSpace {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Submodule ℂ Jets where
  carrier := {j | IsDiracDomain a b j.1 j.2.1 j.2.2}
  zero_mem' := by
    refine ⟨MemLp.zero,MemLp.zero,MemLp.zero,?_,?_⟩
    all_goals
      apply Filter.Eventually.of_forall
      intro t
      refine ⟨?_,0,by simp,?_,?_⟩ <;> simp
  add_mem' := by
    rintro u v ⟨hu,hx,hy,hv,hh⟩ ⟨gu,gx,gy,gv,gh⟩
    exact ⟨hu.add gu,hx.add gx,hy.add gy,(hv.and gv).mono (fun _ z => trace_sum ha z.1 z.2),
      (hh.and gh).mono (fun _ z => trace_sum hb z.1 z.2)⟩
  smul_mem' := by
    rintro c u ⟨hu,hx,hy,hv,hh⟩
    exact ⟨hu.const_smul c,hx.const_smul c,hy.const_smul c,hv.mono (fun _ z => trace_csmul z c),
      hh.mono (fun _ z => trace_csmul z c)⟩

noncomputable def jetTurn : Jets →ₗ[ℂ] Jets where
  toFun j := (rotate j.1,rotate j.2.2,-rotate j.2.1)
  map_add' u v := by
    apply Prod.ext
    · funext z; exact map_add spinPhase _ _
    · apply Prod.ext
      · funext z; exact map_add spinPhase _ _
      · funext z; simp [rotate,add_comm]
  map_smul' c u := by
    apply Prod.ext
    · funext z; exact map_smul spinPhase _ _
    · apply Prod.ext
      · funext z; exact map_smul spinPhase _ _
      · funext z; simp [rotate]

noncomputable abbrev squareSpace := domainSpace (a := 1) (b := 1) zero_le_one zero_le_one

noncomputable def squareTurn : squareSpace →ₗ[ℂ] squareSpace :=
  jetTurn.restrict (fun _ hj => domain_rotate zero_le_one zero_le_one hj)

theorem squareTurn_four (j : squareSpace) :
    squareTurn (squareTurn (squareTurn (squareTurn j))) = j := by
  apply Subtype.ext
  have negrot (u : SpinorField) : rotate (-u) = -rotate u := by funext z; simp [rotate]
  change (rotate (rotate (rotate (rotate j.val.1))),_,_) = j.val
  simp [squareTurn,jetTurn,negrot,rotate_four]

theorem square_character_mode {w : ℂ} (hw : w^4=1) (v : squareSpace) :
    squareTurn (mode squareTurn w v) = w • mode squareTurn w v :=
  mode_character squareTurn squareTurn_four hw v

end DiracRectangle

namespace DiracRectangle

open Set MeasureTheory OMA.S_arxiv_2103_08881

noncomputable def rayleighSet (m a b : ℝ) : Set ℝ :=
  {r | ∃ u dx dy : SpinorField, IsDiracDomain a b u dx dy ∧
    0 < ∫ z, normSq (u z) ∂rectangleMeasure a b ∧
    r = (∫ z, normSq (dirac m (u z) (dx z) (dy z)) ∂rectangleMeasure a b) /
      ∫ z, normSq (u z) ∂rectangleMeasure a b}

theorem rayleigh_bddBelow (m a b : ℝ) : BddBelow (rayleighSet m a b) := by
  refine ⟨0, ?_⟩
  rintro r ⟨u,x,y,_,hn,rfl⟩
  exact div_nonneg (integral_nonneg fun _ => add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) hn.le

theorem lowest_le_witness {r m a b : ℝ} (h : r ∈ rayleighSet m a b) :
    lowestEigenvalueSq m a b ≤ r := csInf_le (rayleigh_bddBelow m a b) h

noncomputable def cosMode (x : ℝ) := Real.cos (Real.pi*x)
noncomputable def cosSlope (x : ℝ) := -Real.pi*Real.sin (Real.pi*x)
noncomputable def realSpin (s : ℝ) : Spinor := ((s : ℂ),0)

private theorem mode_hasDeriv (x : ℝ) : HasDerivAt cosMode (cosSlope x) x := by
  unfold cosMode
  simpa [cosSlope,mul_comm] using ((hasDerivAt_id x).const_mul Real.pi).cos

private theorem cos_trace (c : ℝ) (k l : ℂ) : HasLineTraces 1
    (fun x => realSpin (cosMode x*c)) (fun x => realSpin (cosSlope x*c)) k l := by
  let f := fun x => realSpin (cosMode x*c)
  let d := fun x => realSpin (cosSlope x*c)
  have hd (x : ℝ) : HasDerivAt f (d x) x := by
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x ((mode_hasDeriv x).mul_const c)).prodMk
      (hasDerivAt_const x (0 : ℂ))
  have hc : Continuous d := by dsimp [d,realSpin,cosSlope]; fun_prop
  have he (t : ℝ) : (∫ s in -(1/2 : ℝ)..t, d s) = f t - f (-(1/2)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)
  have hz : f (-(1/2)) = 0 ∧ f (1/2) = 0 := by
    simp [f,cosMode,realSpin, ← div_eq_mul_inv]
  refine ⟨hc.intervalIntegrable _ _,0,by simp,?_,?_⟩
  · exact Filter.Eventually.of_forall fun x => by change f x = 0 + ∫ s in _..x, d s; rw [he,hz.1]; simp
  · change (0 + ∫ s in -(1/2 : ℝ)..1/2, d s).2 = l*(0 + ∫ s in -(1/2 : ℝ)..1/2, d s).1
    rw [he,hz.1,hz.2]; simp

theorem rectangle_prod (a b : ℝ) : rectangleMeasure a b =
    (volume.restrict (sideInterval a)).prod (volume.restrict (sideInterval b)) :=
  by rw [Measure.prod_restrict]; rfl

theorem rectangle_continuous_memLp {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E}
    (a b : ℝ) (hf : Continuous f) : MemLp f 2 (rectangleMeasure a b) := by
  let K := Icc (-(a/2)) (a/2) ×ˢ Icc (-(b/2)) (b/2)
  have hc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub : sideInterval a ×ˢ sideInterval b ⊆ K := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hc.measure_lt_top (μ := volume)⟩
  obtain ⟨C,hC⟩ := (hc.image hf.norm).bddAbove
  apply MemLp.mono_measure (μ := volume.restrict K) (Measure.restrict_mono hsub le_rfl)
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ := volume) hc.measurableSet] with z hz using hC ⟨z,hz,rfl⟩

noncomputable def cosTensor (f g : ℝ → ℝ) (z : ℝ × ℝ) := realSpin (f z.1*g z.2)

theorem cosine_domain : IsDiracDomain 1 1 (cosTensor cosMode cosMode)
    (cosTensor cosSlope cosMode) (cosTensor cosMode cosSlope) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply rectangle_continuous_memLp; unfold cosTensor realSpin cosMode; fun_prop
  · apply rectangle_continuous_memLp; unfold cosTensor realSpin cosMode cosSlope; fun_prop
  · apply rectangle_continuous_memLp; unfold cosTensor realSpin cosMode cosSlope; fun_prop
  · exact Filter.Eventually.of_forall fun y => cos_trace (cosMode y) _ _
  · exact Filter.Eventually.of_forall fun x => by
      convert cos_trace (cosMode x) 1 (-1) using 2 <;> simp [cosTensor,mul_comm]

theorem side_integral (a : ℝ) (ha : 0 ≤ a) (f : ℝ → ℝ) :
    (∫ x in sideInterval a, f x) = ∫ x in -(a/2)..a/2, f x := by
  rw [intervalIntegral.integral_of_le (by linarith : -(a/2) ≤ a/2)]
  unfold sideInterval
  rw [restrict_Ioo_eq_restrict_Ioc]

private theorem mode_integrals :
    (∫ x in sideInterval 1, cosMode x^2) = 1/2 ∧
    (∫ x in sideInterval 1, cosSlope x^2) = Real.pi^2/2 := by
  rw [side_integral 1 zero_le_one,side_integral 1 zero_le_one]
  simp only [cosMode,cosSlope,mul_pow,neg_sq,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => Real.cos x^2) Real.pi_ne_zero,
    intervalIntegral.integral_comp_mul_left (fun x => Real.sin x^2) Real.pi_ne_zero]
  simp [← div_eq_mul_inv]
  constructor <;> field_simp

private theorem tensor_mass (f g : ℝ → ℝ) :
    (∫ z, normSq (cosTensor f g z) ∂rectangleMeasure 1 1) =
      (∫ x in sideInterval 1, f x^2)*(∫ y in sideInterval 1, g y^2) := by
  simp only [rectangle_prod, cosTensor,realSpin,normSq,Complex.normSq_ofReal,
    Complex.normSq_zero,add_zero]
  simpa only [← sq,mul_pow] using (integral_prod_mul (μ := volume.restrict (sideInterval 1))
    (ν := volume.restrict (sideInterval 1)) (fun x => f x^2) (fun y => g y^2))

private theorem realSpin_energy (m f x y : ℝ) : normSq (dirac m (realSpin f) (realSpin x) (realSpin y)) =
    m^2*normSq (realSpin f)+normSq (realSpin x)+normSq (realSpin y) := by
  simp [normSq,dirac,realSpin,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

private theorem cos_mass_int {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun z => normSq (cosTensor f g z)) (rectangleMeasure 1 1) := by
  have H := (rectangle_continuous_memLp 1 1 (hf.comp continuous_fst |>.mul (hg.comp continuous_snd))).integrable_sq
  simpa [normSq,cosTensor,realSpin,sq,mul_comm,mul_left_comm,mul_assoc] using H

theorem cosine_rayleigh (m : ℝ) : m^2+2*Real.pi^2 ∈ rayleighSet m 1 1 := by
  have hc : Continuous cosMode := by unfold cosMode; fun_prop
  have hd : Continuous cosSlope := by unfold cosSlope; fun_prop
  obtain ⟨h₁,h₂⟩ := mode_integrals
  refine ⟨_,_,_,cosine_domain,by rw [tensor_mass,h₁]; norm_num,?_⟩
  simp only [cosTensor, realSpin_energy]
  change _ = (∫ z, m^2*normSq (cosTensor cosMode cosMode z)+normSq (cosTensor cosSlope cosMode z)+
    normSq (cosTensor cosMode cosSlope z) ∂rectangleMeasure 1 1)/_
  have hi : Integrable (fun z => m^2*normSq (cosTensor cosMode cosMode z)+normSq (cosTensor cosSlope cosMode z)) (rectangleMeasure 1 1) :=
    ((cos_mass_int hc hc).const_mul _).add (cos_mass_int hd hc)
  rw [integral_add hi (cos_mass_int hc hd),
    integral_add ((cos_mass_int hc hc).const_mul _) (cos_mass_int hd hc),integral_const_mul,
    tensor_mass,tensor_mass,tensor_mass]
  change _ = _ / (∫ z, normSq (cosTensor cosMode cosMode z) ∂rectangleMeasure 1 1)
  rw [tensor_mass,h₁,h₂]
  ring

theorem rayleigh_nonempty (m : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (rayleighSet m a b).Nonempty := by
  obtain ⟨u,x,y,hD,hN,_⟩ := cosine_rayleigh m
  have hp := inv_pos.mpr ha
  have hq := inv_pos.mpr hb
  have hD' := domain_dilate (a := a) (b := b) hp hq (by simpa [ha.ne',hb.ne'] using hD)
  refine ⟨_,_,_,_,hD',?_,rfl⟩
  change 0 < ∫ z, (fun w => normSq (u w)) (a⁻¹*z.1,b⁻¹*z.2) ∂rectangleMeasure a b
  rw [integral_dilate a b hp hq (fun w => normSq (u w)),inv_mul_cancel₀ ha.ne',inv_mul_cancel₀ hb.ne']
  exact
    (mul_pos (inv_pos.mpr (mul_pos hp hq)) hN)

theorem lowest_nonneg (m : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ lowestEigenvalueSq m a b := by
  apply le_csInf (rayleigh_nonempty m ha hb)
  rintro r ⟨u,x,y,_,hn,rfl⟩
  exact div_nonneg (integral_nonneg fun _ => add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) hn.le

theorem cosine_cap (m : ℝ) : lowestEigenvalueSq m 1 1 - m^2 ≤ 987/50 := by
  have h := lowest_le_witness (cosine_rayleigh m)
  nlinarith only [h, Real.pi_lt_d6, Real.pi_pos,
    mul_pos (sub_pos.mpr Real.pi_lt_d6) (show 0 < 3.141593+Real.pi by positivity)]

end DiracRectangle

namespace DiracRectangle

inductive BoxTree where
  | leaf (trial dirac evenOrDirac odd : Nat)
  | splitMass (left right : BoxTree)
  | splitSide (left right : BoxTree)

def freq (j : Nat) : ℚ := j / 1000

/-- Common denominator 17! · 1000^17 for the three Taylor polynomials on the frequency grid. -/
private def trigScale : ℤ := 355687428096000000000000000000000000000000000000000000000000000000

private def num14 (j : ℕ) : ℤ :=
  let x : ℤ := j
  let y := x*x
  355687428096000000000000000000000000000000000000000000000000000000 + y*(-177843714048000000000000000000000000000000000000000000000000 + y*(14820309504000000000000000000000000000000000000000000 + y*(-494010316800000000000000000000000000000000000 + y*(8821612800000000000000000000000000000 + y*(-98017920000000000000000000000 + y*(742560000000000000000 + y*(-4080000000000)))))))

private theorem cast_num14 (j : ℕ) : (num14 j : ℚ) = trigScale*trig14 (freq j) := by
  unfold num14 trigScale trig14 freq
  push_cast
  ring

private def num15 (j : ℕ) : ℤ :=
  let x : ℤ := j
  let y := x*x
  x*(355687428096000000000000000000000000000000000000000000000000000 + y*(-59281238016000000000000000000000000000000000000000000000 + y*(2964061900800000000000000000000000000000000000000 + y*(-70572902400000000000000000000000000000000 + y*(980179200000000000000000000000000 + y*(-8910720000000000000000000 + y*(57120000000000000 + y*(-272000000))))))))

private theorem cast_num15 (j : ℕ) : (num15 j : ℚ) = trigScale*trig15 (freq j) := by
  unfold num15 trigScale trig15 freq
  push_cast
  ring

private def num17 (j : ℕ) : ℤ :=
  let x : ℤ := j
  let y := x*x
  x*(355687428096000000000000000000000000000000000000000000000000000 + y*(-59281238016000000000000000000000000000000000000000000000 + y*(2964061900800000000000000000000000000000000000000 + y*(-70572902400000000000000000000000000000000 + y*(980179200000000000000000000000000 + y*(-8910720000000000000000000 + y*(57120000000000000 + y*(-272000000 + y*(1)))))))))

private theorem cast_num17 (j : ℕ) : (num17 j : ℚ) = trigScale*trig17 (freq j) := by
  unfold num17 trigScale trig17 freq
  push_cast
  ring

def diracTest (p : ℚ) (j : Nat) : Bool :=
  0 < j && j ≤ 3141 && 0 < j * num14 j * p.den + 1000*p.num*num15 j

def evenTest (p : ℚ) (j : Nat) : Bool :=
  j == 0 || (j ≤ 1570 && 0 < 1000*p.num*num14 j - 2*j*num17 j*p.den)

def oddTest (p : ℚ) (j : Nat) : Bool :=
  0 < j && j ≤ 3141 && 0 < 2*j * num14 j * p.den + 1000*p.num*num15 j

private theorem positive_of_scaled (p : ℚ) {n : ℤ} {x : ℚ} (hn : 0 < n)
    (e : (n : ℚ) = (1000*(trigScale : ℚ)*p.den)*x) : 0 < x := by
  have h : (0 : ℚ) < n := by exact_mod_cast hn
  rw [e] at h
  exact pos_of_mul_pos_right h (by unfold trigScale; positivity)

private theorem num_eq_mul_den (p : ℚ) : (p.num : ℚ) = p * p.den :=
  (div_eq_iff (by exact_mod_cast p.den_nz)).mp (Rat.num_div_den p)

theorem diracTest_positive (p : ℚ) (j : ℕ) (h : (0 : ℤ) < j * num14 j * p.den + 1000*p.num*num15 j) :
    0 < (freq j) * trig14 (freq j) + p * trig15 (freq j) := by
  apply positive_of_scaled p h
  push_cast
  rw [cast_num14, cast_num15, num_eq_mul_den]
  unfold freq
  ring

theorem oddTest_positive (p : ℚ) (j : ℕ) (h : (0 : ℤ) < 2*j * num14 j * p.den + 1000*p.num*num15 j) :
    0 < 2*(freq j)*trig14 (freq j)+p*trig15 (freq j) := by
  apply positive_of_scaled p h
  push_cast
  rw [cast_num14, cast_num15, num_eq_mul_den]
  unfold freq
  ring

theorem evenTest_positive (p : ℚ) (j : ℕ) (h : (0 : ℤ) < 1000*p.num*num14 j - 2*j*num17 j*p.den) :
    0 < p * trig14 (freq j) - 2*(freq j)*trig17 (freq j) := by
  apply positive_of_scaled p h
  push_cast
  rw [cast_num14, cast_num17, num_eq_mul_den]
  unfold freq
  ring

def ratH (a : ℚ) : ℚ := (a+1/a)/2
def ratC (a : ℚ) : ℚ := (a^2+1/a^2)/2

def leafOK (near tail : Bool) (m₀ m₁ a₀ a₁ : ℚ) (i j k l : Nat) : Bool :=
  let U := if tail then 987/50 else upperLine i m₁
  let d := 2*(freq j)^2
  if near then
    let h₀ := ratH a₀
    let h₁ := ratH a₁
    let c₀ := ratC a₀
    let c₁ := ratC a₁
    let α : ℚ := 117/200
    let q := m₀/(2*h₁)
    let p := m₀*((1-α)*h₀+α/(2*h₁))/((1-α)*c₁)
    let H := (2*freq k)^2+(2*freq l)^2
    diracTest q j && evenTest p k && oddTest p l &&
      d > (1-α*c₀/(c₀+1))*U && (1-α)*c₀*H+α*c₀*d > U
  else
    diracTest (m₀*a₀) j && diracTest (m₀/a₁) k &&
      (d/a₁^2+a₀^2*2*(freq k)^2)/2 > U

def boxesOK (near tail : Bool) (m₀ m₁ a₀ a₁ : ℚ) : BoxTree → Bool
  | .leaf i j k l => leafOK near tail m₀ m₁ a₀ a₁ i j k l
  | .splitMass u v =>
    let m := (m₀+m₁)/2
    !tail && boxesOK near tail m₀ m a₀ a₁ u && boxesOK near tail m m₁ a₀ a₁ v
  | .splitSide u v =>
    let a := (a₀+a₁)/2
    boxesOK near tail m₀ m₁ a₀ a u && boxesOK near tail m₀ m₁ a a₁ v

/-- Unreduced fractions keep the recursive checker in integer arithmetic. -/
private structure BoxRatio where
  n : ℤ
  d : ℤ
  positive : 0 < d

namespace BoxRatio
private def value (x : BoxRatio) : ℚ := x.n / x.d
private def ofRat (r : ℚ) : BoxRatio := ⟨r.num, r.den, by exact_mod_cast r.den_pos⟩
private instance (n : ℕ) : OfNat BoxRatio n := ⟨⟨n,1,by decide⟩⟩
private instance : Add BoxRatio := ⟨fun x y => ⟨x.n*y.d+y.n*x.d,x.d*y.d,mul_pos x.positive y.positive⟩⟩
private instance : Sub BoxRatio := ⟨fun x y => ⟨x.n*y.d-y.n*x.d,x.d*y.d,mul_pos x.positive y.positive⟩⟩
private instance : Mul BoxRatio := ⟨fun x y => ⟨x.n*y.n,x.d*y.d,mul_pos x.positive y.positive⟩⟩
private def inv (x : BoxRatio) : BoxRatio :=
  if h : 0 < x.n then ⟨x.d,x.n,h⟩
  else if h : x.n < 0 then ⟨-x.d,-x.n,neg_pos.mpr h⟩ else 0
private instance : Div BoxRatio := ⟨fun x y => x * inv y⟩
private def less (x y : BoxRatio) : Bool := decide (x.n*y.d < y.n*x.d)

private theorem ofRat_value (r : ℚ) : (ofRat r).value = r := Rat.num_div_den r
private theorem add (x y : BoxRatio) : (x+y).value = x.value+y.value := by
  change (((x.n*y.d+y.n*x.d : ℤ) : ℚ) / ((x.d*y.d : ℤ) : ℚ)) = _
  push_cast
  unfold value
  field_simp [show (x.d : ℚ) ≠ 0 by exact_mod_cast x.positive.ne', show (y.d : ℚ) ≠ 0 by exact_mod_cast y.positive.ne']
private theorem sub (x y : BoxRatio) : (x-y).value = x.value-y.value := by
  change (((x.n*y.d-y.n*x.d : ℤ) : ℚ) / ((x.d*y.d : ℤ) : ℚ)) = _
  push_cast
  unfold value
  field_simp [show (x.d : ℚ) ≠ 0 by exact_mod_cast x.positive.ne', show (y.d : ℚ) ≠ 0 by exact_mod_cast y.positive.ne']
private theorem mul (x y : BoxRatio) : (x*y).value = x.value*y.value := by
  change (((x.n*y.n : ℤ) : ℚ) / ((x.d*y.d : ℤ) : ℚ)) = _
  push_cast
  exact (div_mul_div_comm _ _ _ _).symm
private theorem inv_value (x : BoxRatio) : (inv x).value = (x.value)⁻¹ := by
  unfold inv
  split
  · simp [value]
  · split
    · simp [value]
    · have h : x.n = 0 := by omega
      rw [show value (0:BoxRatio) = 0 by decide +kernel]
      simp [value,h]
private theorem div (x y : BoxRatio) : (x/y).value = x.value/y.value := by
  exact (mul x (inv y)).trans (by rw [inv_value,div_eq_mul_inv])
private theorem less_eq (x y : BoxRatio) : less x y = decide (x.value < y.value) := by
  apply Bool.eq_iff_iff.mpr
  simp only [less,decide_eq_true_eq]
  unfold value
  rw [div_lt_div_iff₀ (by exact_mod_cast x.positive) (by exact_mod_cast y.positive)]
  exact_mod_cast Iff.rfl
end BoxRatio

private theorem agree (p : BoxRatio) (u v : ℤ) :
    decide (0 < u*p.d+v*p.n) = decide (0 < u*(p.value.den : ℤ)+v*p.value.num) := by
  have E : p.n*(p.value.den : ℤ) = p.value.num*p.d := by
    have H := Rat.num_div_den p.value
    have D : (p.d : ℚ) ≠ 0 := by exact_mod_cast p.positive.ne'
    have N : (p.value.den : ℚ) ≠ 0 := by exact_mod_cast p.value.den_nz
    have T := (div_eq_div_iff N D).mp H
    exact_mod_cast T.symm
  have D : (0 : ℤ) < p.value.den := by exact_mod_cast p.value.den_pos
  have T : (u*p.d+v*p.n)*p.value.den = (u*(p.value.den:ℤ)+v*p.value.num)*p.d := by
    linear_combination v*E
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [← mul_pos_iff_of_pos_right D,T,mul_pos_iff_of_pos_right p.positive]

private def zd (p : BoxRatio) (j : ℕ) : Bool :=
  0 < j && j ≤ 3141 && 0 < (j * num14 j)*p.d + (1000*num15 j)*p.n
private def ze (p : BoxRatio) (j : ℕ) : Bool :=
  j == 0 || (j ≤ 1570 && 0 < (-(2*j*num17 j))*p.d + (1000*num14 j)*p.n)
private def zo (p : BoxRatio) (j : ℕ) : Bool :=
  0 < j && j ≤ 3141 && 0 < (2*j * num14 j)*p.d + (1000*num15 j)*p.n

private theorem zd_eq (p : BoxRatio) (j : ℕ) : zd p j = diracTest p.value j := by
  simp only [zd,diracTest,agree,show (1000*num15 j)*p.value.num = 1000*p.value.num*num15 j by ring]
private theorem ze_eq (p : BoxRatio) (j : ℕ) : ze p j = evenTest p.value j := by
  simp only [ze,evenTest,agree,show (-(2*j*num17 j))*(p.value.den:ℤ)+(1000*num14 j)*p.value.num = 1000*p.value.num*num14 j-2*j*num17 j*p.value.den by ring]
private theorem zo_eq (p : BoxRatio) (j : ℕ) : zo p j = oddTest p.value j := by
  simp only [zo,oddTest,agree,show (1000*num15 j)*p.value.num = 1000*p.value.num*num15 j by ring]

private def rawLine (i : ℕ) (m : BoxRatio) : BoxRatio := match i with
  | 0 => BoxRatio.ofRat intercept0 + m * BoxRatio.ofRat slope0
  | 1 => BoxRatio.ofRat intercept2 + m * BoxRatio.ofRat slope2
  | 2 => BoxRatio.ofRat intercept4 + m * BoxRatio.ofRat slope4
  | 3 => BoxRatio.ofRat intercept7 + m * BoxRatio.ofRat slope7
  | _ => BoxRatio.ofRat (987/50)

private theorem rawLine_eq (i : ℕ) (m : BoxRatio) : (rawLine i m).value = upperLine i m.value := by
  cases i using upperLine.fun_cases <;>
    simp [rawLine,upperLine,BoxRatio.add,BoxRatio.mul,BoxRatio.ofRat_value]
private def rawLeaf (near tail : Bool) (m₀ m₁ a₀ a₁ : BoxRatio) (i j k l : Nat) : Bool :=
  let U := if tail then BoxRatio.ofRat (987/50) else rawLine i m₁
  let f (z : ℕ) := ({n := z, d := 1000, positive := by decide} : BoxRatio)
  let d := 2*(f j * f j)
  if near then
    let h₀ := ((a₀+1/a₀)/2)
    let h₁ := ((a₁+1/a₁)/2)
    let c₀ := ((a₀*a₀+1/(a₀*a₀))/2)
    let c₁ := ((a₁*a₁+1/(a₁*a₁))/2)
    let α : BoxRatio := 117/200
    let q := m₀/(2*h₁)
    let p := m₀*((1-α)*h₀+α/(2*h₁))/((1-α)*c₁)
    let H := (2*f k)*(2*f k)+(2*f l)*(2*f l)
    zd q j && ze p k && zo p l &&
      BoxRatio.less ((1-α*c₀/(c₀+1))*U) d && BoxRatio.less U ((1-α)*c₀*H+α*c₀*d)
  else
    zd (m₀*a₀) j && zd (m₀/a₁) k &&
      BoxRatio.less U ((d/(a₁*a₁)+(a₀*a₀)*2*(f k*f k))/2)


private theorem rawLeaf_eq (near tail : Bool) (m₀ m₁ a₀ a₁ : BoxRatio) (i j k l : ℕ) :
    rawLeaf near tail m₀ m₁ a₀ a₁ i j k l = leafOK near tail m₀.value m₁.value a₀.value a₁.value i j k l := by
  have h1 : BoxRatio.value 1 = 1 := by decide +kernel
  have h2 : BoxRatio.value 2 = 2 := by decide +kernel
  have h117 : BoxRatio.value 117 = 117 := by decide +kernel
  have h200 : BoxRatio.value 200 = 200 := by decide +kernel
  have fr (z : ℕ) : BoxRatio.value ⟨z,1000,by decide⟩ = freq z := by simp [BoxRatio.value,freq]
  cases near <;> cases tail <;> simp [rawLeaf,fr,zd_eq,ze_eq,zo_eq,rawLine_eq,leafOK,ratH,ratC,BoxRatio.less_eq,BoxRatio.ofRat_value,
    BoxRatio.add,BoxRatio.sub,BoxRatio.mul,BoxRatio.div,h1,h2,h117,h200,pow_two]


/-- All witness endpoints have a denominator dividing 40960. Each split also checks its midpoint. -/
private def atGrid (n : ℕ) : BoxRatio := ⟨n, 40960, by decide⟩

private def gridBoxes (near tail : Bool) (m₀ m₁ a₀ a₁ : ℕ) : BoxTree → Bool
  | .leaf i j k l => rawLeaf near tail (atGrid m₀) (atGrid m₁) (atGrid a₀) (atGrid a₁) i j k l
  | .splitMass u v =>
    let m := (m₀+m₁)/2
    2*m == m₀+m₁ && !tail && gridBoxes near tail m₀ m a₀ a₁ u && gridBoxes near tail m m₁ a₀ a₁ v
  | .splitSide u v =>
    let a := (a₀+a₁)/2
    2*a == a₀+a₁ && gridBoxes near tail m₀ m₁ a₀ a u && gridBoxes near tail m₀ m₁ a a₁ v

private theorem midpoint {a b c : ℕ} (h : 2*c = a+b) :
    (atGrid c).value = ((atGrid a).value+(atGrid b).value)/2 := by
  have E : (2:ℚ)*c = a+b := by exact_mod_cast h
  simp [atGrid,BoxRatio.value]
  linarith

theorem gridBoxes_sound {near tail : Bool} {m₀ m₁ a₀ a₁ : ℕ} (t : BoxTree)
    (h : gridBoxes near tail m₀ m₁ a₀ a₁ t = true) :
    boxesOK near tail (atGrid m₀).value (atGrid m₁).value (atGrid a₀).value (atGrid a₁).value t = true := by
  induction t generalizing m₀ m₁ a₀ a₁ with
  | leaf => exact (rawLeaf_eq ..).symm.trans h
  | splitMass u v hu hv =>
    simp only [gridBoxes,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨hm,ht⟩,hl⟩,hr⟩ := h
    simp only [boxesOK,← midpoint hm,Bool.and_eq_true]
    exact ⟨⟨ht,hu hl⟩,hv hr⟩
  | splitSide u v hu hv =>
    simp only [gridBoxes,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨hm,hl⟩,hr⟩ := h
    simp only [boxesOK,← midpoint hm,Bool.and_eq_true]
    exact ⟨hu hl,hv hr⟩

theorem gridBoxes_cert {near tail : Bool} {m₀ m₁ a₀ a₁ : ℕ} {lo hi left right : ℚ}
    (t : BoxTree) (h₁ : (atGrid m₀).value = lo) (h₂ : (atGrid m₁).value = hi)
    (h₃ : (atGrid a₀).value = left) (h₄ : (atGrid a₁).value = right)
    (h : gridBoxes near tail m₀ m₁ a₀ a₁ t = true) :
    boxesOK near tail lo hi left right t = true := by
  rw [← h₁, ← h₂, ← h₃, ← h₄]
  exact gridBoxes_sound t h

/-- A verified tree supplies a verified leaf containing any real point in its
region, including boundary points and the unbounded mass tail. -/
theorem boxes_cover {near tail : Bool} (tree : BoxTree) {m a : ℝ} {m₀ m₁ a₀ a₁ : ℚ}
    (hok : boxesOK near tail m₀ m₁ a₀ a₁ tree = true)
    (hm : ↑m₀ ≤ m) (hm' : tail = false → m ≤ ↑m₁) (ha : ↑a₀ ≤ a) (ha' : a ≤ ↑a₁) :
    ∃ (lo hi left right : ℚ) (i j k l : Nat), ↑lo ≤ m ∧ (tail = false → m ≤ ↑hi) ∧
      ↑left ≤ a ∧ a ≤ ↑right ∧ a₀ ≤ left ∧ right ≤ a₁ ∧ m₀ ≤ lo ∧
      leafOK near tail lo hi left right i j k l = true := by
  induction tree generalizing m₀ m₁ a₀ a₁ with
  | leaf i j k l =>
    exact ⟨_,_,_,_,i,j,k,l,hm,hm',ha,ha',le_rfl,le_rfl,le_rfl,hok⟩
  | splitMass u v ihu ihv =>
    simp only [boxesOK, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨ht,hu⟩,hv⟩ := hok
    have hmid : m₀ ≤ (m₀+m₁)/2 := by
      have hh := hm.trans (hm' ht)
      exact_mod_cast (show (m₀ : ℝ) ≤ (↑m₀+↑m₁)/2 by linarith)
    by_cases h : m ≤ (((m₀+m₁)/2 : ℚ) : ℝ)
    · exact ihu hu hm (fun _ => h) ha ha'
    · obtain ⟨lo,hi,left,right,i,j,k,l,z₁,z₂,z₃,z₄,z₅,z₆,z₇,z₈⟩ :=
        ihv hv (le_of_not_ge h) hm' ha ha'
      exact ⟨lo,hi,left,right,i,j,k,l,z₁,z₂,z₃,z₄,z₅,z₆,hmid.trans z₇,z₈⟩
  | splitSide u v ihu ihv =>
    simp only [boxesOK, Bool.and_eq_true] at hok
    have hab : a₀ ≤ a₁ := by exact_mod_cast ha.trans ha'
    by_cases h : a ≤ (((a₀+a₁)/2 : ℚ) : ℝ)
    · obtain ⟨lo,hi,left,right,i,j,k,l,z₁,z₂,z₃,z₄,z₅,z₆,z₇,z₈⟩ :=
        ihu hok.1 hm hm' ha h
      exact ⟨lo,hi,left,right,i,j,k,l,z₁,z₂,z₃,z₄,z₅,z₆.trans (by linarith),z₇,z₈⟩
    · obtain ⟨lo,hi,left,right,i,j,k,l,z₁,z₂,z₃,z₄,z₅,z₆,z₇,z₈⟩ :=
        ihv hok.2 hm hm' (le_of_not_ge h) ha'
      exact ⟨lo,hi,left,right,i,j,k,l,z₁,z₂,z₃,z₄,(show a₀ ≤ (a₀+a₁)/2 by linarith).trans z₅,z₆,z₇,z₈⟩

end DiracRectangle

namespace DiracRectangle

/-- Each row contains the 81 tensor nodes of a real scalar field, with the
second coordinate varying fastest. Rows are ordered Re u₁, Im u₁, Re u₂, Im u₂. -/
abbrev Nodes := Array (Array Int)

def edgeOK (f : Nodes) : Bool := (List.range 9).all fun i =>
  let z := fun (c x y : Nat) => (f[c]!).getD (9*x+y) 0
  z 2 0 i == z 1 0 i && z 3 0 i == -z 0 0 i &&
  z 2 8 i == -z 1 8 i && z 3 8 i == z 0 8 i &&
  z 2 i 0 == z 0 i 0 && z 3 i 0 == z 1 i 0 &&
  z 2 i 8 == -z 0 i 8 && z 3 i 8 == -z 1 i 8

def massEntries : Array Int := #[4,2,-1,2,16,2,-1,2,4]
def stiffEntries : Array Int := #[7,-8,1,-8,16,-8,1,-8,7]

/-- Row-wise assembly of 720 times mass or 9 times stiffness. -/
def assembled (mass : Bool) (x y : Nat) : Int :=
  ((List.range 4).map fun e =>
    let w : Int := if e == 0 || e == 3 then 1 else 3
    if 2*e ≤ x ∧ x ≤ 2*e+2 ∧ 2*e ≤ y ∧ y ≤ 2*e+2 then
      let i := 3*(x-2*e)+(y-2*e)
      if mass then 3*w*massEntries[i]! else (24/w)*stiffEntries[i]!
    else 0).sum

def endpointEntry (x y : Nat) : Int := if x == y && (x == 0 || x == 8) then 1 else 0

def matrixRows (a : Nat → Nat → Int) : Array (List (Nat × Int)) :=
  ((List.range 9).map fun i => (List.range 9).filterMap fun j =>
    let v := a i j
    if v == 0 then none else some (j,v)).toArray

/-- Sparse tensor contraction. Only nonzero matrix entries are visited. -/
def tensorForm (X Y : Array (List (Nat × Int))) (f : Nodes) : Int :=
  (f.toList.map fun row =>
    ((List.range 81).map fun n =>
      row[n]! * ((X[n/9]!.map fun x =>
        x.2 * ((Y[n%9]!.map fun y => y.2 * row[9*x.1+y.1]!).sum)).sum)).sum).sum

def trialOK (f : Nodes) (g b : ℚ) : Bool :=
  let M := matrixRows (assembled true)
  let K := matrixRows (assembled false)
  let B := matrixRows endpointEntry
  let N := tensorForm M M f
  let G := tensorForm K M f + tensorForm M K f
  let T := tensorForm B M f + tensorForm M B f
  f.size == 4 && f.all (fun r => r.size == 81) && edgeOK f &&
    decide (0 < N) && decide (0 ≤ b) &&
    decide ((80*G : ℚ) = g*N) && decide ((720*T : ℚ) = b*N)


open scoped BigOperators

private theorem range_contract (n : ℕ) (g : ℕ → ℤ) :
    ((List.range n).map g).sum = ∑ i : Fin n, g i := by
  have E : (List.range n).map g = List.ofFn (fun i : Fin n => g i) := by
    apply List.ext_getElem <;> simp
  rw [E,List.sum_ofFn]

private theorem matrix_contract (A : ℕ → ℕ → ℤ) (i : Fin 9) (f : ℕ → ℤ) :
    (((matrixRows A)[i.val]!).map (fun p => p.2*f p.1)).sum = ∑ j : Fin 9, A i j*f j := by
  have H (l : List ℕ) : ((l.filterMap (fun j =>
      if A i j = 0 then none else some (j,A i j))).map (fun p => p.2*f p.1)).sum =
      (l.map (fun j => A i j*f j)).sum := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      by_cases hj : A i j = 0 <;> simp [hj,ih]
  have hi := i.isLt
  simp [matrixRows,getElem!_pos,hi,H,range_contract]

def nodeEntry (v : Nodes) (k : Fin 4) (i : Fin 9 × Fin 9) : ℤ :=
  (v[k.val]!).getD (9*i.1.val+i.2.val) 0

theorem tensorForm_dense (X Y : ℕ → ℕ → ℤ) (v : Nodes) (hv : v.size = 4) :
    tensorForm (matrixRows X) (matrixRows Y) v =
    ∑ k : Fin 4, ∑ i : Fin 9 × Fin 9, ∑ j : Fin 9 × Fin 9,
      nodeEntry v k i * nodeEntry v k j * (X i.1 j.1 * Y i.2 j.2) := by
  have E : v.toList = List.ofFn (fun k : Fin 4 => v[k.val]!) := by
    apply List.ext_getElem
    · simp [hv]
    · intro i hi _
      simp only [Array.getElem_toList,List.getElem_ofFn]
      symm; apply getElem!_pos
  unfold tensorForm
  rw [E,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Function.comp_apply,range_contract]
  rw [← (finProdFinEquiv (m := 9) (n := 9)).sum_comp]
  apply Finset.sum_congr rfl
  rintro ⟨i,l⟩ _
  have splitIndex : ∀ i l : Fin 9, ((finProdFinEquiv (i,l)).val / 9 = i.val) ∧
      (finProdFinEquiv (i,l)).val % 9 = l.val := by decide
  rw [(splitIndex i l).1,(splitIndex i l).2]
  rw [matrix_contract X i (fun a => (((matrixRows Y)[l.val]!).map (fun y => y.2 * (v[k.val]!)[9*a+y.1]!)).sum)]
  have hY (a : ℕ) := matrix_contract Y l (fun b => (v[k.val]!)[9*a+b]!)
  simp_rw [hY]
  simp only [Fintype.sum_prod_type,Finset.mul_sum,nodeEntry,Array.getElem!_eq_getD]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [finProdFinEquiv_apply_val,Nat.add_comm l.val,default]
  ac_rfl

private structure Nine (α : Type) where
  (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α)

private def entry9 (r : Nine α) (i : Fin 9) : α := match i.val with
  | 0 => r.a0
  | 1 => r.a1
  | 2 => r.a2
  | 3 => r.a3
  | 4 => r.a4
  | 5 => r.a5
  | 6 => r.a6
  | 7 => r.a7
  | _ => r.a8

private def map9 (f : α → β) (r : Nine α) : Nine β :=
  ⟨f r.a0, f r.a1, f r.a2, f r.a3, f r.a4, f r.a5, f r.a6, f r.a7, f r.a8⟩

private theorem entry_map (f : α → β) (r : Nine α) (i : Fin 9) :
    entry9 (map9 f r) i = f (entry9 r i) := by fin_cases i <;> rfl

private abbrev TrialGrid := Nine (Nine ℤ)

private def transpose9 (v : TrialGrid) : TrialGrid :=
  ⟨map9 Nine.a0 v, map9 Nine.a1 v, map9 Nine.a2 v, map9 Nine.a3 v, map9 Nine.a4 v, map9 Nine.a5 v, map9 Nine.a6 v, map9 Nine.a7 v, map9 Nine.a8 v⟩

private theorem entry_transpose (v : TrialGrid) (i j : Fin 9) :
    entry9 (entry9 (transpose9 v) i) j = entry9 (entry9 v j) i := by
  fin_cases i <;> apply entry_map

private def sumPairs (f : α → β → ℤ) (r : Nine α) (s : Nine β) : ℤ :=
  f r.a0 s.a0 + f r.a1 s.a1 + f r.a2 s.a2 + f r.a3 s.a3 + f r.a4 s.a4 + f r.a5 s.a5 + f r.a6 s.a6 + f r.a7 s.a7 + f r.a8 s.a8

private theorem sumPairs_eq (f : α → β → ℤ) (r : Nine α) (s : Nine β) :
    sumPairs f r s = ∑ i : Fin 9, f (entry9 r i) (entry9 s i) := by
  simp [sumPairs,Fin.sum_univ_succ,entry9]
  abel

private def gridDot (r s : TrialGrid) : ℤ := sumPairs (sumPairs (· * ·)) r s

private def getGrid (g : TrialGrid) (i : Fin 9 × Fin 9) : ℤ := entry9 (entry9 g i.1) i.2

private theorem gridDot_eq (r s : TrialGrid) :
    gridDot r s = ∑ i : Fin 9 × Fin 9, getGrid r i * getGrid s i := by
  simp only [gridDot,sumPairs_eq,Fintype.sum_prod_type,getGrid]

private def fastForm (X Y : Nine ℤ → Nine ℤ) (g : TrialGrid) : ℤ :=
  gridDot (transpose9 (map9 X (transpose9 g))) (map9 Y g)

private def represents (T : Nine ℤ → Nine ℤ) (A : ℕ → ℕ → ℤ) : Prop :=
  ∀ r (i : Fin 9), entry9 (T r) i = ∑ j : Fin 9, A i j * entry9 r j

private theorem fastForm_eq {X Y : Nine ℤ → Nine ℤ} {A B : ℕ → ℕ → ℤ}
    (hX : represents X A) (hY : represents Y B)
    (sym : ∀ i j : Fin 9, A i j = A j i) (g : TrialGrid) :
    fastForm X Y g = ∑ i : Fin 9 × Fin 9, ∑ j : Fin 9 × Fin 9,
      getGrid g i * getGrid g j * (A i.1 j.1 * B i.2 j.2) := by
  unfold represents at hX hY
  simp only [fastForm,gridDot_eq,getGrid,Fintype.sum_prod_type,entry_transpose,entry_map,hX,hY,
    Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [sym i a]
  ring

private def opM (r : Nine ℤ) : Nine ℤ :=
  ⟨(12)*r.a0 + (6)*r.a1 + (-3)*r.a2,
   (6)*r.a0 + (48)*r.a1 + (6)*r.a2,
   (-3)*r.a0 + (6)*r.a1 + (48)*r.a2 + (18)*r.a3 + (-9)*r.a4,
   (18)*r.a2 + (144)*r.a3 + (18)*r.a4,
   (-9)*r.a2 + (18)*r.a3 + (72)*r.a4 + (18)*r.a5 + (-9)*r.a6,
   (18)*r.a4 + (144)*r.a5 + (18)*r.a6,
   (-9)*r.a4 + (18)*r.a5 + (48)*r.a6 + (6)*r.a7 + (-3)*r.a8,
   (6)*r.a6 + (48)*r.a7 + (6)*r.a8,
   (-3)*r.a6 + (6)*r.a7 + (12)*r.a8⟩

private theorem opM_sound : represents opM (assembled true) := by
  let mat : TrialGrid := ⟨⟨12,6,-3,0,0,0,0,0,0⟩,⟨6,48,6,0,0,0,0,0,0⟩,⟨-3,6,48,18,-9,0,0,0,0⟩,⟨0,0,18,144,18,0,0,0,0⟩,⟨0,0,-9,18,72,18,-9,0,0⟩,⟨0,0,0,0,18,144,18,0,0⟩,⟨0,0,0,0,-9,18,48,6,-3⟩,⟨0,0,0,0,0,0,6,48,6⟩,⟨0,0,0,0,0,0,-3,6,12⟩⟩
  have t : ∀ i j : Fin 9, (assembled true) i j = getGrid mat (i,j) := by decide +kernel
  intro r i
  simp_rw [t]
  fin_cases i <;> simp [opM,Fin.sum_univ_succ,entry9,getGrid,mat] <;> abel

private def opK (r : Nine ℤ) : Nine ℤ :=
  ⟨(168)*r.a0 + (-192)*r.a1 + (24)*r.a2,
   (-192)*r.a0 + (384)*r.a1 + (-192)*r.a2,
   (24)*r.a0 + (-192)*r.a1 + (224)*r.a2 + (-64)*r.a3 + (8)*r.a4,
   (-64)*r.a2 + (128)*r.a3 + (-64)*r.a4,
   (8)*r.a2 + (-64)*r.a3 + (112)*r.a4 + (-64)*r.a5 + (8)*r.a6,
   (-64)*r.a4 + (128)*r.a5 + (-64)*r.a6,
   (8)*r.a4 + (-64)*r.a5 + (224)*r.a6 + (-192)*r.a7 + (24)*r.a8,
   (-192)*r.a6 + (384)*r.a7 + (-192)*r.a8,
   (24)*r.a6 + (-192)*r.a7 + (168)*r.a8⟩

private theorem opK_sound : represents opK (assembled false) := by
  let mat : TrialGrid := ⟨⟨168,-192,24,0,0,0,0,0,0⟩,⟨-192,384,-192,0,0,0,0,0,0⟩,⟨24,-192,224,-64,8,0,0,0,0⟩,⟨0,0,-64,128,-64,0,0,0,0⟩,⟨0,0,8,-64,112,-64,8,0,0⟩,⟨0,0,0,0,-64,128,-64,0,0⟩,⟨0,0,0,0,8,-64,224,-192,24⟩,⟨0,0,0,0,0,0,-192,384,-192⟩,⟨0,0,0,0,0,0,24,-192,168⟩⟩
  have t : ∀ i j : Fin 9, (assembled false) i j = getGrid mat (i,j) := by decide +kernel
  intro r i
  simp_rw [t]
  fin_cases i <;> simp [opK,Fin.sum_univ_succ,entry9,getGrid,mat] <;> abel

private def opB (r : Nine ℤ) : Nine ℤ :=
  ⟨(1)*r.a0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   (1)*r.a8⟩

private theorem opB_sound : represents opB endpointEntry := by
  let mat : TrialGrid := ⟨⟨1,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0,1⟩⟩
  have t : ∀ i j : Fin 9, endpointEntry i j = getGrid mat (i,j) := by decide +kernel
  intro r i
  simp_rw [t]
  fin_cases i <;> simp [opB,Fin.sum_univ_succ,entry9,getGrid,mat]

private def flattenGrid (g : TrialGrid) : Array ℤ :=
  (List.ofFn fun n : Fin 81 => getGrid g (finProdFinEquiv.symm n)).toArray

private def gridNodes (a b c d : TrialGrid) : Nodes :=
  #[flattenGrid a, flattenGrid b, flattenGrid c, flattenGrid d]

private theorem gridEntry (g : TrialGrid) (i : Fin 9 × Fin 9) :
    (flattenGrid g).getD (9*i.1.val+i.2.val) 0 = getGrid g i := by
  have E : 9*i.1.val+i.2.val = (finProdFinEquiv i).val := Nat.add_comm _ _
  rw [E]
  have hi : (finProdFinEquiv i).val < (flattenGrid g).size := by
    simpa only [flattenGrid,List.size_toArray,List.length_ofFn] using (finProdFinEquiv i).isLt
  rw [← Array.getElem_eq_getD (h := hi)]
  simp only [flattenGrid,List.getElem_toArray,List.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply]

private theorem tensor_grids {X Y : Nine ℤ → Nine ℤ} {A B : ℕ → ℕ → ℤ}
    (hX : represents X A) (hY : represents Y B) (sym : ∀ i j : Fin 9, A i j = A j i) (a b c d : TrialGrid) :
    tensorForm (matrixRows A) (matrixRows B) (gridNodes a b c d) =
      fastForm X Y a + fastForm X Y b + fastForm X Y c + fastForm X Y d := by
  rw [tensorForm_dense _ _ _ rfl,Fin.sum_univ_four]
  simp only [fastForm_eq hX hY sym]
  have entry (i) (k : Fin 4) : nodeEntry (gridNodes a b c d) k i =
      getGrid (![a,b,c,d] k) i := by
    fin_cases k <;> exact gridEntry _ _
  simp_rw [entry]
  rfl

private def fastFour (X Y : Nine ℤ → Nine ℤ) (a b c d : TrialGrid) : ℤ :=
  fastForm X Y a + fastForm X Y b + fastForm X Y c + fastForm X Y d

private def gridEdges (a b c d : TrialGrid) : Prop := ∀ i : Fin 9,
  getGrid c (0,i) = getGrid b (0,i) ∧ getGrid d (0,i) = -getGrid a (0,i) ∧
  getGrid c (8,i) = -getGrid b (8,i) ∧ getGrid d (8,i) = getGrid a (8,i) ∧
  getGrid c (i,0) = getGrid a (i,0) ∧ getGrid d (i,0) = getGrid b (i,0) ∧
  getGrid c (i,8) = -getGrid a (i,8) ∧ getGrid d (i,8) = -getGrid b (i,8)

private instance (a b c d : TrialGrid) : Decidable (gridEdges a b c d) := by
  unfold gridEdges
  infer_instance

private theorem edges_of_grid {a b c d : TrialGrid} (h : gridEdges a b c d) :
    edgeOK (gridNodes a b c d) = true := by
  rw [edgeOK,List.all_eq_true]
  intro n hn
  let i : Fin 9 := ⟨n,List.mem_range.mp hn⟩
  have E (v : TrialGrid) (x y : Fin 9) := gridEntry v (x,y)
  simp only [Bool.and_eq_true,beq_iff_eq]
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h i
  exact ⟨⟨⟨⟨⟨⟨⟨(E c 0 i).trans (h₁.trans (E b 0 i).symm),
    (E d 0 i).trans (h₂.trans (congrArg Neg.neg (E a 0 i)).symm)⟩,
    (E c 8 i).trans (h₃.trans (congrArg Neg.neg (E b 8 i)).symm)⟩,
    (E d 8 i).trans (h₄.trans (E a 8 i).symm)⟩,
    (E c i 0).trans (h₅.trans (E a i 0).symm)⟩,
    (E d i 0).trans (h₆.trans (E b i 0).symm)⟩,
    (E c i 8).trans (h₇.trans (congrArg Neg.neg (E a i 8)).symm)⟩,
    (E d i 8).trans (h₈.trans (congrArg Neg.neg (E b i 8)).symm)⟩

private theorem mSym : ∀ i j : Fin 9, assembled true i j = assembled true j i := by decide +kernel
private theorem kSym : ∀ i j : Fin 9, assembled false i j = assembled false j i := by decide +kernel
private theorem bSym : ∀ i j : Fin 9, endpointEntry i j = endpointEntry j i := by decide +kernel

private theorem grid_trial (a b c d : TrialGrid) (g t : ℚ)
    (he : gridEdges a b c d)
    (h : let N := fastFour opM opM a b c d
         let G := fastFour opK opM a b c d + fastFour opM opK a b c d
         let B := fastFour opB opM a b c d + fastFour opM opB a b c d
         (decide (0 < N) && decide (0 ≤ t) && decide ((80*G : ℚ) = g*N) &&
           decide ((720*B : ℚ) = t*N)) = true) :
    trialOK (gridNodes a b c d) g t = true := by
  simp only [trialOK, tensor_grids opM_sound opM_sound mSym, tensor_grids opK_sound opM_sound kSym,
    tensor_grids opM_sound opK_sound mSym, tensor_grids opB_sound opM_sound bSym,
    tensor_grids opM_sound opB_sound mSym]
  have sz (v : TrialGrid) : (flattenGrid v).size = 81 := by simp [flattenGrid]
  have shape : (gridNodes a b c d).all (fun r => r.size == 81) = true := by
    simp [gridNodes,sz]
  rw [shape,edges_of_grid he]
  exact h

/-- Each row packs nine signed coefficients in base 32768 with offset 10000. -/
private def unpackRow (n : ℕ) : Nine ℤ :=
  let v (k : ℕ) : ℤ := ((n >>> (15*k)) % 32768 : ℕ) - (10000 : ℤ)
  ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8⟩

private def grid00 : TrialGrid :=
  map9 unpackRow ⟨13292788049120586025940490238683306698512,
    16649125612888536823544283485965649785069,
    18157841008583207873920766981552704730460,
    20930691496387238323672741523312726982018,
    21742876575416990269780617101914980302821,
    20930691496387238323672741523312726982018,
    18157841008583207873920766981552704730460,
    16649125612888536823544283485965649785069,
    13292788049120586025940490238683306698512⟩

private def grid01 : TrialGrid :=
  map9 unpackRow ⟨13292649757799918303816548948729825208080,
    14467723166158827074603893898834067596188,
    14710989454490219638951722186673918812901,
    14361406913567661129180983173517455991788,
    13292685618421009956148548768964608010000,
    12223964323274358783116114364411760028212,
    11874381782351800273345375351255297207099,
    12117648070683192837693203639095148423812,
    13292721479042101608480548589199390811920⟩

private def grid02 : TrialGrid :=
  map9 unpackRow ⟨13292649757799918303816548948729825208080,
    9936301687732667222318086740654844162285,
    8427584912866344185897380583300379981148,
    5654738197890115205518606438970118290818,
    4842555715163547650576409681085161324517,
    5654738197890115205518606438970118290818,
    8427584912866344185897380583300379981148,
    9936301687732667222318086740654844162285,
    13292649757799918303816548948729825208080⟩

private def grid03 : TrialGrid :=
  map9 unpackRow ⟨13292583187721433886356607299245909321488,
    12117564827285472143537717926481143145372,
    11874323244053061820129516562236332450533,
    12223942011301593576808611175971638617068,
    13292685618421009956148548768964608010000,
    14361429225540426335488486361957577402932,
    14711047992788958092167580975692883569467,
    14467806409556547768759379611448072874628,
    13292788049120586025940490238683306698512⟩

def nodes0 : Nodes := gridNodes grid00 grid01 grid02 grid03

theorem trial0_checked : trialOK nodes0 intercept0 slope0 = true := by
  apply grid_trial <;> decide +kernel

private def grid20 : TrialGrid :=
  map9 unpackRow ⟨13292773120633264707554733973701450966800,
    16159953078269579543269526505749665034109,
    17477256803052452095409795797883435234140,
    19955014497627004076839550529179435907748,
    20698078666196833881427705492183927536851,
    19955014497627004076839550529179435907748,
    17477256803052452095409795797883435234140,
    16159953078269579543269526505749665034109,
    13292773120633264707554733973701450966800⟩

private def grid21 : TrialGrid :=
  map9 unpackRow ⟨13292655355954185576241157351591947085584,
    14284289702823453840205562535776008807462,
    14486347205359683818274801545421561865102,
    14192591550597504337916584820306195194987,
    13292685618421009956148548768964608010000,
    12392779686244515574380512717623020825013,
    12099024031482336094022295992507654154898,
    12301081534018566072091535002153207212538,
    13292715880887834336055940186337268934416⟩

private def grid22 : TrialGrid :=
  map9 unpackRow ⟨13292655355954185576241157351591947085584,
    10425468867504556379214022025469113610109,
    9108165954160451025917892952795466904412,
    6630415480618939146036229118362223622820,
    5887354881967379683362116974021676154067,
    6630415480618939146036229118362223622820,
    9108165954160451025917892952795466904412,
    10425468867504556379214022025469113610109,
    13292655355954185576241157351591947085584⟩

private def grid23 : TrialGrid :=
  map9 unpackRow ⟨13292598116208755204742363564227765053200,
    12301009568221204350427611552865970103334,
    12098972714116338945630075216704109585294,
    12392759524333445681854645313218632393835,
    13292685618421009956148548768964608010000,
    14192611712508574230442452224710583626165,
    14486398522725680966667022321225106434706,
    14284361668620815561869485985063245916666,
    13292773120633264707554733973701450966800⟩

def nodes2 : Nodes := gridNodes grid20 grid21 grid22 grid23

theorem trial2_checked : trialOK nodes2 intercept2 slope2 = true := by
  apply grid_trial <;> decide +kernel

private def grid40 : TrialGrid :=
  map9 unpackRow ⟨13292743425915421735376683462721312696080,
    15186924312506614235389588315714221943969,
    16113428759567618021947949873407528513370,
    17958464557677809177870450397135698244806,
    18542018973439026318742479928046428960381,
    17958464557677809177870450397135698244806,
    16113428759567618021947949873407528513370,
    15186924312506614235389588315714221943969,
    13292743425915421735376683462721312696080⟩

private def grid41 : TrialGrid :=
  map9 unpackRow ⟨13292666471129367924144768148478499235600,
    13920081232145515218751856459599856543032,
    14041050350521147830573126319521555326173,
    13853631515528053604790346470212912031082,
    13292685618421009956148548768964608010000,
    12731739721313966307506751067716303988918,
    12544320886320872081723971218407660693827,
    12665290004696504693545241078329359476968,
    13292704765712651988152329389450716784400⟩

private def grid42 : TrialGrid :=
  map9 unpackRow ⟨13292666471129367924144768148478499235600,
    11398486801866546944584767183385088175265,
    10471987506902805852770836093535306166106,
    8626966353612207876621561282001557664966,
    8043417820100138063279280861681036899965,
    8626966353612207876621561282001557664966,
    10471987506902805852770836093535306166106,
    11398486801866546944584767183385088175265,
    13292666471129367924144768148478499235600⟩

private def grid43 : TrialGrid :=
  map9 unpackRow ⟨13292627810926598176920414075207903323920,
    12665241080909880301247606254928986449208,
    12544284741029196258196638000663989003485,
    12731724386903601325406501138569319097706,
    13292685618421009956148548768964608010000,
    13853646849938418586890596399359896922294,
    14041086495812823654100459537265227016515,
    13920130155932139611049491283000229570792,
    13292743425915421735376683462721312696080⟩

def nodes4 : Nodes := gridNodes grid40 grid41 grid42 grid43

theorem trial4_checked : trialOK nodes4 intercept4 slope4 = true := by
  apply grid_trial <;> decide +kernel

private def grid70 : TrialGrid :=
  map9 unpackRow ⟨13292705739545649955328125175675295377168,
    13952026070143726521093093910837616093440,
    14338854296458146373809606693227261897251,
    15205562388192213915341052498067993046191,
    15508645153581835492032694684766852230547,
    15205562388192213915341052498067993046191,
    14338854296458146373809606693227261897251,
    13952026070143726521093093910837616093440,
    13292705739545649955328125175675295377168⟩

private def grid71 : TrialGrid :=
  map9 unpackRow ⟨13292680101414950803382812010363505878800,
    13473460625768527443371451453133109601928,
    13497389325920314454600821588402041792118,
    13440233049503635702283814893676040136353,
    13292685618421009956148548768964608010000,
    13145138187338384210013282644253175883647,
    13087981910921705457696275949527174227882,
    13111910611073492468925646084796106418072,
    13292691135427069108914285527565710141200⟩

private def grid72 : TrialGrid :=
  map9 unpackRow ⟨13292680101414950803382812010363505878800,
    12633370480645962118592685632215667091712,
    12246553248069795734124518490982493792803,
    11379871241091722377361629737234539326639,
    11076798211840582230272442389553330859411,
    11379871241091722377361629737234539326639,
    12246553248069795734124518490982493792803,
    12633370480645962118592685632215667091712,
    13292680101414950803382812010363505878800⟩

private def grid73 : TrialGrid :=
  map9 unpackRow ⟨13292665497296369956968972362253920642832,
    13111892558736062903941632378827820344968,
    13087967428449303743049342561654182094454,
    13145131047506801256069628630933063706273,
    13292685618421009956148548768964608010000,
    13440240189335218656227468906996152313727,
    13497403808392716169247754976275033925546,
    13473478678105957008355465159101395675032,
    13292705739545649955328125175675295377168⟩

def nodes7 : Nodes := gridNodes grid70 grid71 grid72 grid73

theorem trial7_checked : trialOK nodes7 intercept7 slope7 = true := by
  apply grid_trial <;> decide +kernel

end DiracRectangle

namespace DiracRectangle

open Set MeasureTheory Filter

/-- Two rows that are both positive throughout the same interval cannot be
antisymmetric at their two indices. A countable interval basis detects every
positive diagonal value at which the row is continuous. -/
private theorem diagonal_nonpos {μ : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (hs : ∀ᵐ t ∂μ, ∀ᵐ s ∂μ, f t s = -f s t)
    (hc : ∀ᵐ t ∂μ, ContinuousAt (f t) t) : ∀ᵐ t ∂μ, f t t ≤ 0 := by
  let P (p q : ℚ) (t : ℝ) := t ∈ Ioo (p : ℝ) q ∧ ∀ z ∈ Ioo (p : ℝ) q, 0 < f t z
  have H (p q : ℚ) : ∀ᵐ t ∂μ, ¬ P p q t := by
    by_contra h
    obtain ⟨t,ht,ht'⟩ := ((not_eventually.mp h).and_eventually hs).exists
    have ht : P p q t := not_not.mp ht
    apply h
    filter_upwards [ht'] with s he hP
    have h₁ := ht.2 s hP.1
    have h₂ := hP.2 t ht.1
    linarith
  have allI : ∀ᵐ t ∂μ, ∀ p q : ℚ, ¬ P p q t :=
    ae_all_iff.mpr fun p => ae_all_iff.mpr (H p)
  filter_upwards [allI,hc] with t ht hc'
  by_contra! h
  have hpos := hc'.eventually (Ioi_mem_nhds h)
  obtain ⟨a,b,⟨hat,htb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hpos
  obtain ⟨p,hap,hpt⟩ := exists_rat_btwn hat
  obtain ⟨q,htq,hqb⟩ := exists_rat_btwn htb
  exact ht p q ⟨⟨hpt,htq⟩,fun z hz => hab ⟨hap.trans hz.1,hz.2.trans hqb⟩⟩

/-- The diagonal trace of almost-everywhere antisymmetric real rows vanishes
for almost every row index, using only continuity of the row at that index. -/
theorem antisymmetric_diagonal_ae {μ : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (hs : ∀ᵐ t ∂μ, ∀ᵐ s ∂μ, f t s = -f s t)
    (hc : ∀ᵐ t ∂μ, ContinuousAt (f t) t) : ∀ᵐ t ∂μ, f t t = 0 := by
  have hn := diagonal_nonpos (f := fun t s => -f t s)
    (hs.mono fun t ht => ht.mono fun s h => by rw [h])
    (hc.mono fun _ h => h.neg)
  filter_upwards [diagonal_nonpos hs hc,hn] with t h₁ h₂
  linarith

private theorem split_row_energy {L e o p t : ℝ} (ht : t ∈ Icc 0 L)
    (he : 0 ≤ e) (heL : e*L < Real.pi/2) (ho : 0 < o) (hoL : o*L < Real.pi)
    (hrobin : 0 < o*Real.cos (o*L)+p*Real.sin (o*L))
    {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 L) (hz : f t = 0)
    (hi : IntervalIntegrable (fun s => deriv f s^2) volume 0 L) :
    (∫ s in 0..L, (if s ≤ t then e^2 else o^2)*f s^2) ≤
      (∫ s in 0..L, deriv f s^2)+p*f L^2 := by
  have hL := ht.1.trans ht.2
  have hl : uIcc 0 t ⊆ uIcc 0 L := by
    rw [uIcc_of_le ht.1,uIcc_of_le hL]; exact Icc_subset_Icc_right ht.2
  have hr : uIcc t L ⊆ uIcc 0 L := by
    rw [uIcc_of_le ht.2,uIcc_of_le hL]; exact Icc_subset_Icc_left ht.1
  have h₁ := triangle_cosine ht.1 ht.2 he heL (hf.mono hl) hz (hi.mono_set hl)
  have h₂ := triangle_sine ht.1 ht.2 ho hoL hrobin (hf.mono hr) hz (hi.mono_set hr)
  have hN := (hf.continuousOn.pow 2).intervalIntegrable (μ := volume)
  let A := fun s => (if s ≤ t then e^2 else o^2)*f s^2
  have L₁ : ∀ᵐ s ∂volume.restrict (uIoc 0 t), A s = e^2*f s^2 := by
    rw [uIoc_of_le ht.1]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs using
      by simp [A,hs.2]
  have L₂ : ∀ᵐ s ∂volume.restrict (uIoc t L), A s = o^2*f s^2 := by
    rw [uIoc_of_le ht.2]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs using
      by simp [A,not_le_of_gt hs.1]
  have I₁ := (intervalIntegrable_congr_ae L₁).mpr ((hN.mono_set hl).const_mul (e^2))
  have I₂ := (intervalIntegrable_congr_ae L₂).mpr ((hN.mono_set hr).const_mul (o^2))
  change (∫ s in 0..L, A s) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals I₁ I₂,
    intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp L₁),
    intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp L₂),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (hi.mono_set hl) (hi.mono_set hr)]
  linarith only [h₁,h₂]

noncomputable abbrev quadrantMeasure (L : ℝ) : Measure ℝ := volume.restrict (Ioc 0 L)

/-- On an antisymmetric quadrant the upper and lower triangles have equal mass.
The diagonal value is obtained from the continuous line representatives. -/
theorem antisymmetric_robin_square_with_derivative {L e o p : ℝ} (hL : 0 ≤ L)
    (he : 0 ≤ e) (heL : e*L < Real.pi/2) (ho : 0 < o) (hoL : o*L < Real.pi)
    (hrobin : 0 < o*Real.cos (o*L)+p*Real.sin (o*L))
    (f : ℝ → ℝ → ℝ) (d : ℝ × ℝ → ℝ)
    (hs : ∀ᵐ t ∂quadrantMeasure L, ∀ᵐ s ∂quadrantMeasure L, f t s = -f s t)
    (hc : ∀ᵐ t ∂quadrantMeasure L, AbsolutelyContinuousOnInterval (f t) 0 L)
    (hf : Integrable (fun z : ℝ × ℝ => f z.1 z.2^2) ((quadrantMeasure L).prod (quadrantMeasure L)))
    (hder : ∀ᵐ t ∂quadrantMeasure L, ∀ᵐ s ∂quadrantMeasure L, deriv (f t) s = d (t,s))
    (hd : Integrable (fun z : ℝ × ℝ => d z^2) ((quadrantMeasure L).prod (quadrantMeasure L)))
    (hb : Integrable (fun t => f t L^2) (quadrantMeasure L)) :
    (e^2+o^2)*(∫ z, f z.1 z.2^2 ∂(quadrantMeasure L).prod (quadrantMeasure L)) ≤
      2*((∫ z, d z^2 ∂(quadrantMeasure L).prod (quadrantMeasure L))+p*(∫ t, f t L^2 ∂quadrantMeasure L)) := by
  let μ := volume.restrict (Ioc 0 L)
  let A := fun z : ℝ × ℝ => (if z.2 ≤ z.1 then e^2 else o^2)*f z.1 z.2^2
  have IA : Integrable A (μ.prod μ) := by
    have H := Integrable.piecewise (s := {z : ℝ × ℝ | z.2 ≤ z.1}) (measurableSet_le measurable_snd measurable_fst) (hf.const_mul (e^2)).integrableOn (hf.const_mul (o^2)).integrableOn
    apply H.congr (Filter.Eventually.of_forall fun z => ?_)
    change (if z.2 ≤ z.1 then _ else _) = _
    by_cases h : z.2 ≤ z.1 <;> simp [h,A]
  have hI : ∀ᵐ t ∂μ, t ∈ Ioo 0 L := by
    dsimp [μ]
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hz := antisymmetric_diagonal_ae hs (hc.and hI |>.mono fun t ht =>
    ht.1.continuousOn.continuousAt (by rw [uIcc_of_le hL]; exact Icc_mem_nhds ht.2.1 ht.2.2))
  have HR : (∫ z, A z ∂μ.prod μ) ≤
      (∫ z, d z^2 ∂μ.prod μ)+p*(∫ t, f t L^2 ∂μ) := by
    rw [integral_prod _ IA,integral_prod _ hd,← integral_const_mul,← integral_add hd.integral_prod_left (hb.const_mul p)]
    apply integral_mono_ae IA.integral_prod_left (hd.integral_prod_left.add (hb.const_mul p))
    filter_upwards [hc,hz,hI,hd.prod_right_ae,hder] with t ht ht0 htI hi hval
    have heq := hval.mono (fun s h => congrArg (·^2) h)
    have het : (fun s => deriv (f t) s^2) =ᵐ[volume.restrict (uIoc 0 L)] fun s => d (t,s)^2 := by
      rwa [uIoc_of_le hL]
    have H := split_row_energy (Ioo_subset_Icc_self htI) he heL ho hoL hrobin ht ht0
      ((intervalIntegrable_congr_ae het).mpr ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mpr hi))
    rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp het)] at H
    simpa only [intervalIntegral.integral_of_le hL,A,μ,Pi.add_apply,quadrantMeasure] using H
  have Hswap : (∫ z : ℝ × ℝ, A z.swap ∂μ.prod μ) = ∫ z, A z ∂μ.prod μ :=
    MeasurePreserving.integral_comp Measure.measurePreserving_swap MeasurableEquiv.prodComm.measurableEmbedding A
  have IH : (∫ z, A z ∂μ.prod μ)+(∫ z, A z ∂μ.prod μ) = (e^2+o^2)*(∫ z, f z.1 z.2^2 ∂μ.prod μ) := by
    have IS : Integrable (fun z : ℝ × ℝ => A z.swap) (μ.prod μ) := IA.swap
    conv_lhs => rhs; rw [← Hswap]
    rw [← integral_add IA IS,← integral_const_mul]
    rw [integral_prod _ (show Integrable (fun z => A z+A z.swap) (μ.prod μ) from IA.add IS),
      integral_prod _ (show Integrable (fun z : ℝ × ℝ => (e^2+o^2)*f z.1 z.2^2) (μ.prod μ) from hf.const_mul _)]
    apply integral_congr_ae
    filter_upwards [hs,hz] with t ht ht0
    apply integral_congr_ae
    filter_upwards [ht] with s heq
    change (if s ≤ t then e^2 else o^2)*f t s^2+(if t ≤ s then e^2 else o^2)*f s t^2 = _
    rcases lt_trichotomy s t with h|rfl|h
    · simp [h.le,not_le_of_gt h,heq,add_mul]
    · simp [ht0]
    · simp [h.le,not_le_of_gt h,heq,add_mul,add_comm]
  linarith only [IH,HR]

theorem antisymmetric_robin_square {L e o p : ℝ} (hL : 0 ≤ L)
    (he : 0 ≤ e) (heL : e*L < Real.pi/2) (ho : 0 < o) (hoL : o*L < Real.pi)
    (hrobin : 0 < o*Real.cos (o*L)+p*Real.sin (o*L))
    (f : ℝ → ℝ → ℝ)
    (hs : ∀ᵐ t ∂quadrantMeasure L, ∀ᵐ s ∂quadrantMeasure L, f t s = -f s t)
    (hc : ∀ᵐ t ∂quadrantMeasure L, AbsolutelyContinuousOnInterval (f t) 0 L)
    (hf : Integrable (fun z : ℝ × ℝ => f z.1 z.2^2) ((quadrantMeasure L).prod (quadrantMeasure L)))
    (hd : Integrable (fun z : ℝ × ℝ => deriv (f z.1) z.2^2) ((quadrantMeasure L).prod (quadrantMeasure L)))
    (hb : Integrable (fun t => f t L^2) (quadrantMeasure L)) :
    (e^2+o^2)*(∫ z, f z.1 z.2^2 ∂(quadrantMeasure L).prod (quadrantMeasure L)) ≤
      2*((∫ z, deriv (f z.1) z.2^2 ∂(quadrantMeasure L).prod (quadrantMeasure L))+p*(∫ t, f t L^2 ∂quadrantMeasure L)) :=
  antisymmetric_robin_square_with_derivative hL he heL ho hoL hrobin f _ hs hc hf
    (Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => rfl) hd hb

end DiracRectangle

namespace DiracRectangle

open Set MeasureTheory OMA.S_arxiv_2103_08881

/-- A continuous real spline with its piecewise derivative, taking the
right-hand derivative at each interior knot. -/
structure MeshArc where
  val : ℝ → ℝ
  slope : ℝ → ℝ
  cont : Continuous val
  rightDer : ∀ t, HasDerivWithinAt val (slope t) (Ioi t) t
  slopeInt : ∀ a b, IntervalIntegrable slope volume a b
  slopeSq : MemLp slope 2 (volume.restrict (sideInterval 1))

private theorem side_cont_mem {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (sideInterval 1)) := by
  let K := Icc (-(1/2 : ℝ)) (1/2)
  have hc : IsCompact K := isCompact_Icc
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hc.measure_lt_top (μ := volume)⟩
  obtain ⟨C,hC⟩ := (hc.image hf.norm).bddAbove
  apply MemLp.mono_measure (μ := volume.restrict K) (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ := volume) hc.measurableSet] with z hz using hC ⟨z,hz,rfl⟩

theorem arc_mem (f : MeshArc) : MemLp f.val 2 (volume.restrict (sideInterval 1)) := side_cont_mem f.cont

noncomputable def glueArc (c : ℝ) (f g : MeshArc) (he : f.val c = g.val c) : MeshArc where
  val t := if c ≤ t then g.val t else f.val t
  slope t := if c ≤ t then g.slope t else f.slope t
  cont := g.cont.if_le f.cont continuous_const continuous_id (fun t ht => by simpa [← ht] using he.symm)
  rightDer t := by
    by_cases h : c ≤ t
    · simp only [if_pos h]
      apply (g.rightDer t).congr
      · intro z hz; exact if_pos (h.trans (le_of_lt hz))
      · exact if_pos h
    · simp only [if_neg h]
      apply (f.rightDer t).congr_of_eventuallyEq _ (if_neg h)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge h))] with z hz using if_neg (not_le_of_gt hz)
  slopeInt a b := by
    rw [intervalIntegrable_iff]
    exact Integrable.piecewise (s := Ici c) measurableSet_Ici
      (intervalIntegrable_iff.mp (g.slopeInt a b)).integrableOn
      (intervalIntegrable_iff.mp (f.slopeInt a b)).integrableOn
  slopeSq := MemLp.piecewise (s := Ici c) measurableSet_Ici (g.slopeSq.restrict _) (f.slopeSq.restrict _)

theorem arc_primitive (f : MeshArc) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, f.slope t) = f.val b-f.val a :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab f.cont.continuousOn
    (fun t _ => f.rightDer t) (f.slopeInt _ _)

noncomputable def cellPoly (i : Fin 9) (e : Fin 4) : Polynomial ℝ :=
  ∑ j : Fin 3, if i.val = 2*e.val+j.val then basisPoly j else 0

noncomputable def cellStart : Fin 4 → ℝ
  | 0 => -1/2
  | 1 => -3/8
  | 2 => 0
  | 3 => 3/8
noncomputable def cellWidth : Fin 4 → ℝ
  | 0 => 1/8
  | 1 => 3/8
  | 2 => 3/8
  | 3 => 1/8

noncomputable def cellArc (i : Fin 9) (e : Fin 4) : MeshArc :=
  let p := cellPoly i e
  let x := fun t => (t-cellStart e)/cellWidth e
  let d := fun t => p.derivative.eval (x t)*(1/cellWidth e)
  have hd : Continuous d := by dsimp [d,x]; fun_prop
  { val := fun t => p.eval (x t)
    slope := d
    cont := by dsimp [x]; fun_prop
    rightDer := fun t => ((p.hasDerivAt _).comp t (((hasDerivAt_id t).sub_const _).div_const _)).hasDerivWithinAt
    slopeInt := hd.intervalIntegrable
    slopeSq := side_cont_mem hd }

theorem cellArc_node (e : Fin 4) (i : Fin 9) (j : Fin 3) :
    (cellArc i e).val (cellStart e+cellWidth e*((j : ℝ)/2)) =
      if i.val = 2*e.val+j.val then 1 else 0 := by
  have hw : cellWidth e ≠ 0 := by fin_cases e <;> norm_num [cellWidth]
  change (cellPoly i e).eval _ = _
  dsimp only
  rw [show (cellStart e+cellWidth e*((j : ℝ)/2)-cellStart e)/cellWidth e = (j : ℝ)/2 by field_simp; ring]
  simp only [cellPoly,Polynomial.eval_finsetSum]
  have h (k : Fin 3) : (if i.val = 2*e.val+k.val then basisPoly k else 0).eval ((j : ℝ)/2) =
      if k=j then (if i.val = 2*e.val+j.val then 1 else 0) else 0 := by
    have hn : (basisPoly k).eval ((j : ℝ)/2) = _ := shape_nodes k j
    split_ifs <;> simp_all
  simp_rw [h]
  simp

private theorem join_cell (i : Fin 9) (e f : Fin 4) (hef : f.val = e.val+1)
    (ht : cellStart f = cellStart e+cellWidth e) :
    (cellArc i e).val (cellStart f) = (cellArc i f).val (cellStart f) := by
  have h₁ := cellArc_node e i 2
  have h₂ := cellArc_node f i 0
  change (cellArc i e).val (cellStart e+cellWidth e*(2/2)) = (if i.val = 2*e.val+2 then 1 else 0) at h₁
  rw [show ((0 : Fin 3) : ℕ) = 0 from rfl] at h₂
  norm_num at h₁ h₂
  rw [ht] at h₂ ⊢
  rw [h₁,h₂]
  rw [show 2*e.val+2 = 2*f.val by omega]

noncomputable def meshArc (i : Fin 9) : MeshArc :=
  let g₂ := glueArc (cellStart 3) (cellArc i 2) (cellArc i 3)
    (join_cell i 2 3 rfl (by norm_num [cellStart,cellWidth]))
  let g₁ := glueArc (cellStart 2) (cellArc i 1) g₂ (by
    change _ = if cellStart 3 ≤ cellStart 2 then _ else _
    rw [if_neg (by norm_num [cellStart] : ¬cellStart 3 ≤ cellStart 2)]
    exact join_cell i 1 2 rfl (by norm_num [cellStart,cellWidth]))
  glueArc (cellStart 1) (cellArc i 0) g₁ (by
    change _ = if cellStart 2 ≤ cellStart 1 then _ else _
    rw [if_neg (by norm_num [cellStart] : ¬cellStart 2 ≤ cellStart 1)]
    exact join_cell i 0 1 rfl (by norm_num [cellStart,cellWidth]))

theorem mesh_node (e : Fin 4) (i : Fin 9) (j : Fin 3) :
    (meshArc i).val (cellStart e+cellWidth e*((j : ℝ)/2)) =
      if i.val = 2*e.val+j.val then 1 else 0 := by
  have H (f : Fin 4) (k : Fin 3) := cellArc_node f i k
  fin_cases e <;> fin_cases j
  · have h := H 0 0
    norm_num [meshArc,glueArc,cellStart,cellWidth,Fin.reduceFinMk] at h ⊢
    exact h
  · have h := H 0 1
    norm_num [meshArc,glueArc,cellStart,cellWidth,Fin.reduceFinMk] at h ⊢
    exact h
  · have h := H 1 0
    norm_num [meshArc,glueArc,cellStart,cellWidth,Fin.reduceFinMk] at h ⊢
    exact h
  · have h := H 1 0
    norm_num [meshArc,glueArc,cellStart,cellWidth,Fin.reduceFinMk] at h ⊢
    exact h
  · have h := H 1 1
    norm_num [meshArc,glueArc,cellStart,cellWidth,Fin.reduceFinMk] at h ⊢
    exact h
  · have h := H 2 0
    norm_num [meshArc,glueArc,cellStart,cellWidth,Fin.reduceFinMk] at h ⊢
    exact h
  · have h := H 2 0
    norm_num [meshArc,glueArc,cellStart,cellWidth,Fin.reduceFinMk] at h ⊢
    exact h
  · have h := H 2 1
    norm_num [meshArc,glueArc,cellStart,cellWidth,Fin.reduceFinMk] at h ⊢
    exact h
  · have h := H 3 0
    norm_num [meshArc,glueArc,cellStart,cellWidth,Fin.reduceFinMk] at h ⊢
    exact h
  · have h := H 3 0
    norm_num [meshArc,glueArc,cellStart,cellWidth,Fin.reduceFinMk] at h ⊢
    exact h
  · have h := H 3 1
    norm_num [meshArc,glueArc,cellStart,cellWidth,Fin.reduceFinMk] at h ⊢
    exact h
  · have h := H 3 2
    norm_num [meshArc,glueArc,cellStart,cellWidth,Fin.reduceFinMk] at h ⊢
    exact h

end DiracRectangle

namespace DiracRectangle

open Set MeasureTheory OMA.S_arxiv_2103_08881

noncomputable def squareFlux (L : Spinor →L[ℝ] ℝ) (u d : Spinor) : ℝ :=
  L d * L u + L u * L d

private theorem left_projection {a k p : ℝ} (ha : 0 ≤ a) (hk : 0 < k)
    (hπ : k*a < Real.pi) (hs : 0 < k*Real.cos (k*a)+p*Real.sin (k*a))
    {g d : ℝ → Spinor} {l r : ℂ} (ht : HasLineTraces a g d l r)
    (L : Spinor →L[ℝ] ℝ) (hz : ∀ v : Spinor, v.2 = l*v.1 → L v = 0)
    (hd : IntervalIntegrable (fun x => L (d x)^2) volume (-(a/2)) (a/2)) :
    k^2*(∫ x in -(a/2)..a/2, L (g x)^2) ≤
      (∫ x in -(a/2)..a/2, L (d x)^2)+p*(∫ x in -(a/2)..a/2, squareFlux L (g x) (d x)) := by
  obtain ⟨hi,v,hv,hg,_⟩ := ht
  have hab : -(a/2) ≤ a/2 := by linarith
  have he : a/2- -(a/2) = a := by ring
  have hp := projected_picone hab hi hg L (hz v hv) hd hk (by rwa [he]) (by rwa [he])
  have hf := projected_product hab hi hg L L
  simp only [hz v hv,← sq,zero_pow (by decide : 2 ≠ 0),sub_zero] at hf
  unfold squareFlux
  rwa [hf]

private theorem right_projection {a k p : ℝ} (ha : 0 ≤ a) (hk : 0 < k)
    (hπ : k*a < Real.pi) (hs : 0 < k*Real.cos (k*a)+p*Real.sin (k*a))
    {g d : ℝ → Spinor} {l r : ℂ} (ht : HasLineTraces a g d l r)
    (L : Spinor →L[ℝ] ℝ) (hz : ∀ v : Spinor, v.2 = r*v.1 → L v = 0)
    (hd : IntervalIntegrable (fun x => L (d x)^2) volume (-(a/2)) (a/2)) :
    k^2*(∫ x in -(a/2)..a/2, L (g x)^2) ≤
      (∫ x in -(a/2)..a/2, L (d x)^2)-p*(∫ x in -(a/2)..a/2, squareFlux L (g x) (d x)) := by
  have hd' := ((IntervalIntegrable.iff_comp_neg).mp hd).symm
  simp only [neg_neg] at hd'
  have H := left_projection ha hk hπ hs (trace_reverse ht ha) L hz
    (by simpa only [map_neg,neg_sq] using hd')
  have hf (u v : Spinor) : squareFlux L u (-v) = -squareFlux L u v := by simp [squareFlux]; ring
  simp only [map_neg,neg_sq,hf,intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_neg (fun x => L (g x)^2),
    intervalIntegral.integral_comp_neg (fun x => L (d x)^2),
    intervalIntegral.integral_comp_neg (fun x => squareFlux L (g x) (d x)), neg_neg] at H
  linarith only [H]

theorem squareFlux_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u d : α → Spinor} (hu : MemLp u 2 μ) (hd : MemLp d 2 μ) (L : Spinor →L[ℝ] ℝ) :
    Integrable (fun z => squareFlux L (u z) (d z)) μ := by
  have U := L.comp_memLp' hu
  have D := L.comp_memLp' hd
  exact (D.integrable_mul U).add (U.integrable_mul D)

theorem projected_direction {a b k p : ℝ} (hb : 0 ≤ b) (hk : 0 < k)
    (hπ : k*b < Real.pi) (hs : 0 < k*Real.cos (k*b)+p*Real.sin (k*b))
    {u dx dy : SpinorField} (h : IsDiracDomain a b u dx dy) (L : Spinor →L[ℝ] ℝ)
    (left : Bool) (hz : ∀ v : Spinor, v.2 = (if left then 1 else -1)*v.1 → L v = 0) :
    k^2*(∫ z, L (u z)^2 ∂rectangleMeasure a b) ≤
      (∫ z, L (dy z)^2 ∂rectangleMeasure a b) +
      (if left then p else -p)*(∫ z, squareFlux L (u z) (dy z) ∂rectangleMeasure a b) := by
  obtain ⟨hu,_,hd,_,ht⟩ := h
  have U := (L.comp_memLp' hu).integrable_sq
  have D := (L.comp_memLp' hd).integrable_sq
  have F := squareFlux_integrable hu hd L
  simp only [Function.comp_apply] at U D
  rw [rectangle_prod] at U D F ⊢
  let c := if left then p else -p
  have H := integral_mono_ae (U.integral_prod_left.const_mul (k^2))
    (D.integral_prod_left.add (F.integral_prod_left.const_mul c)) (by
      filter_upwards [ht,D.prod_right_ae] with x hx hD
      have hI : IntervalIntegrable (fun y => L (dy (x,y))^2) volume (-(b/2)) (b/2) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -(b/2) ≤ b/2),IntegrableOn,
          ← restrict_Ioo_eq_restrict_Ioc]
        exact hD
      change k^2*(∫ y in sideInterval b, L (u (x,y))^2) ≤
        (∫ y in sideInterval b, L (dy (x,y))^2)+c*(∫ y in sideInterval b, squareFlux L (u (x,y)) (dy (x,y)))
      simp only [side_integral b hb]
      cases left
      · simpa only [c,Bool.false_eq_true,↓reduceIte,neg_mul,sub_eq_add_neg] using
          right_projection hb hk hπ hs hx L hz hI
      · exact left_projection hb hk hπ hs hx L hz hI)
  simp only [Pi.add_apply] at H
  rw [integral_add D.integral_prod_left (F.integral_prod_left.const_mul c),
    integral_const_mul,integral_const_mul] at H
  rw [integral_prod _ (show Integrable _ _ from U),integral_prod _ (show Integrable _ _ from D),integral_prod _ F]
  exact H

noncomputable def boundaryCoord (j : Fin 4) : Spinor →L[ℝ] ℝ :=
  let v := ContinuousLinearMap.snd ℝ ℂ ℂ
  let w := ContinuousLinearMap.fst ℝ ℂ ℂ
  ![Complex.reCLM.comp (v-w), Complex.imCLM.comp (v-w),
    Complex.reCLM.comp (v+w), Complex.imCLM.comp (v+w)] j

def lowerCoord (j : Fin 4) : Bool := decide (j.val < 2)
def coordSign (j : Fin 4) : ℝ := if lowerCoord j then 1 else -1

theorem boundaryCoord_zero (j : Fin 4) (v : Spinor)
    (h : v.2 = (if lowerCoord j then 1 else -1)*v.1) : boundaryCoord j v = 0 := by
  fin_cases j <;> simp [boundaryCoord,lowerCoord] at h ⊢ <;> simp [h]

noncomputable def fluxY (u d : Spinor) : ℝ := -2*(star d.1*u.2 + star u.1*d.2).re
noncomputable def fluxX (u d : Spinor) : ℝ := 2*(star d.1*u.2 + star u.1*d.2).im

theorem coord_squares (u : Spinor) : (∑ j, boundaryCoord j u^2) = 2*normSq u := by
  simp [Fin.sum_univ_four,boundaryCoord,normSq,Complex.normSq_apply]; ring

theorem coord_flux (u d : Spinor) :
    (∑ j, coordSign j*squareFlux (boundaryCoord j) u d) = 2*fluxY u d := by
  simp [Fin.sum_univ_four,boundaryCoord,coordSign,lowerCoord,squareFlux,fluxY,Complex.mul_re]; ring

private theorem coord_mass_int {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → Spinor} (h : MemLp u 2 μ) :
    (∑ j, ∫ z, boundaryCoord j (u z)^2 ∂μ) = 2*∫ z, normSq (u z) ∂μ := by
  rw [← integral_finsetSum (f := fun j z => boundaryCoord j (u z)^2) Finset.univ (fun j _ => ((boundaryCoord j).comp_memLp' h).integrable_sq)]
  simp only [coord_squares,integral_const_mul]

private theorem coord_flux_int {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u d : α → Spinor} (hu : MemLp u 2 μ) (hd : MemLp d 2 μ) :
    (∑ j, coordSign j*(∫ z, squareFlux (boundaryCoord j) (u z) (d z) ∂μ)) =
      2*∫ z, fluxY (u z) (d z) ∂μ := by
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum Finset.univ
    (fun j _ => (squareFlux_integrable hu hd (boundaryCoord j)).const_mul (coordSign j))]
  simp only [coord_flux]

theorem directional_y {a b k p : ℝ} (hb : 0 ≤ b) (hk : 0 < k)
    (hπ : k*b < Real.pi) (hs : 0 < k*Real.cos (k*b)+p*Real.sin (k*b))
    {u dx dy : SpinorField} (h : IsDiracDomain a b u dx dy) :
    k^2*(∫ z, normSq (u z) ∂rectangleMeasure a b) ≤
      (∫ z, normSq (dy z) ∂rectangleMeasure a b)+p*(∫ z, fluxY (u z) (dy z) ∂rectangleMeasure a b) := by
  have H := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    projected_direction hb hk hπ hs h (boundaryCoord j) (lowerCoord j) (boundaryCoord_zero j)
  have he (j : Fin 4) : (if lowerCoord j then p else -p) = p*coordSign j := by
    cases hj : lowerCoord j <;> simp [coordSign,hj]
  simp only [he,Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
    coord_mass_int h.1,coord_mass_int h.2.2.1,coord_flux_int h.1 h.2.2.1] at H
  linarith only [H]

theorem flux_turn (u d : Spinor) : fluxY (spinPhase u) (-spinPhase d) = fluxX u d := by
  simp [fluxY,fluxX,spinPhase,Complex.mul_re,Complex.mul_im]; ring

theorem directional_x {a b k p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k)
    (hπ : k*a < Real.pi) (hs : 0 < k*Real.cos (k*a)+p*Real.sin (k*a))
    {u dx dy : SpinorField} (h : IsDiracDomain a b u dx dy) :
    k^2*(∫ z, normSq (u z) ∂rectangleMeasure a b) ≤
      (∫ z, normSq (dx z) ∂rectangleMeasure a b)+p*(∫ z, fluxX (u z) (dx z) ∂rectangleMeasure a b) := by
  have H := directional_y ha hk hπ hs (domain_rotate ha hb h)
  have hn (z : Spinor) : normSq (-z) = normSq z := by simp [normSq]
  simpa only [rotate,hn,phase_norm,flux_turn,rotate_integral _ _ (fun z => normSq (u z)),
    rotate_integral _ _ (fun z => normSq (dx z)),rotate_integral _ _ (fun z => fluxX (u z) (dx z))] using H

end DiracRectangle

namespace DiracRectangle

def nearFiniteLLLLLLLLLL : BoxTree := .splitSide (.splitMass (.splitSide (.splitMass (.leaf 0 1570 0 1570) (.leaf 0 1573 81 1574)) (.leaf 0 1570 0 1570)) (.splitSide (.splitMass (.leaf 0 1575 114 1579) (.leaf 0 1578 140 1583)) (.leaf 0 1575 112 1578))) (.leaf 0 1570 0 1570)
def nearFiniteLLLLLLLLLR : BoxTree := .splitSide (.splitMass (.splitSide (.splitMass (.leaf 0 1580 161 1587) (.leaf 0 1583 180 1591)) (.leaf 0 1580 159 1586)) (.splitSide (.splitSide (.splitMass (.leaf 0 1585 198 1595) (.leaf 0 1588 213 1599)) (.splitMass (.leaf 0 1585 197 1595) (.leaf 0 1587 213 1599))) (.leaf 0 1585 194 1594))) (.leaf 0 1580 151 1585)
def nearFiniteLLLLLLLLL : BoxTree := .splitMass nearFiniteLLLLLLLLLL nearFiniteLLLLLLLLLR
def nearFiniteLLLLLLLLR : BoxTree := .leaf 0 1570 0 1570
def nearFiniteLLLLLLLL : BoxTree := .splitSide nearFiniteLLLLLLLLL nearFiniteLLLLLLLLR
def nearFiniteLLLLLLLRLLL : BoxTree := .splitSide (.splitMass (.splitSide (.splitMass (.leaf 0 1590 228 1603) (.leaf 0 1592 242 1607)) (.splitMass (.leaf 0 1590 227 1603) (.leaf 0 1592 241 1607))) (.splitSide (.splitMass (.leaf 0 1595 254 1611) (.leaf 0 1597 267 1615)) (.splitMass (.leaf 0 1595 253 1611) (.leaf 0 1597 265 1615)))) (.splitMass (.leaf 0 1590 224 1602) (.leaf 0 1595 250 1610))
def nearFiniteLLLLLLLRLLR : BoxTree := .splitSide (.splitMass (.splitSide (.splitMass (.leaf 0 1600 278 1619) (.leaf 0 1602 289 1623)) (.leaf 0 1600 277 1619)) (.splitSide (.splitMass (.leaf 0 1604 300 1627) (.leaf 0 1607 310 1631)) (.splitMass (.leaf 0 1604 299 1627) (.leaf 0 1607 309 1631)))) (.splitMass (.leaf 0 1599 273 1618) (.leaf 0 1604 294 1625))
def nearFiniteLLLLLLLRLL : BoxTree := .splitMass nearFiniteLLLLLLLRLLL nearFiniteLLLLLLLRLLR
def nearFiniteLLLLLLLRLR : BoxTree := .splitMass (.splitSide (.leaf 0 1590 219 1601) (.leaf 0 1589 214 1599)) (.leaf 0 1599 260 1613)
def nearFiniteLLLLLLLRL : BoxTree := .splitSide nearFiniteLLLLLLLRLL nearFiniteLLLLLLLRLR
def nearFiniteLLLLLLLRR : BoxTree := .leaf 0 1588 186 1592
def nearFiniteLLLLLLLR : BoxTree := .splitSide nearFiniteLLLLLLLRL nearFiniteLLLLLLLRR
def nearFiniteLLLLLLL : BoxTree := .splitMass nearFiniteLLLLLLLL nearFiniteLLLLLLLR
def nearFiniteLLLLLLRLLLL : BoxTree := .splitSide (.splitMass (.splitSide (.splitMass (.leaf 0 1609 320 1635) (.leaf 0 1611 329 1639)) (.splitMass (.leaf 0 1609 319 1635) (.leaf 0 1611 328 1639))) (.splitSide (.splitMass (.leaf 0 1614 338 1643) (.leaf 0 1616 347 1647)) (.splitMass (.leaf 0 1614 337 1642) (.leaf 0 1616 346 1646)))) (.splitMass (.leaf 0 1609 314 1633) (.leaf 0 1613 332 1640))
def nearFiniteLLLLLLRLLLR : BoxTree := .splitSide (.splitMass (.splitSide (.splitMass (.leaf 0 1618 356 1651) (.leaf 0 1621 364 1654)) (.splitMass (.leaf 0 1618 355 1650) (.leaf 0 1621 363 1654))) (.splitSide (.splitMass (.leaf 0 1623 373 1658) (.leaf 0 1625 381 1662)) (.splitMass (.leaf 0 1623 371 1657) (.leaf 0 1625 379 1661)))) (.splitMass (.leaf 0 1618 350 1648) (.leaf 0 1623 366 1655))
def nearFiniteLLLLLLRLLL : BoxTree := .splitMass nearFiniteLLLLLLRLLLL nearFiniteLLLLLLRLLLR
def nearFiniteLLLLLLRLLR : BoxTree := .splitMass (.splitSide (.splitMass (.leaf 0 1608 308 1630) (.leaf 0 1613 326 1638)) (.leaf 0 1608 300 1628)) (.splitSide (.leaf 0 1618 343 1645) (.leaf 0 1617 334 1641))
def nearFiniteLLLLLLRLL : BoxTree := .splitSide nearFiniteLLLLLLRLLL nearFiniteLLLLLLRLLR
def nearFiniteLLLLLLRLRLL : BoxTree := .splitSide (.splitMass (.splitSide (.splitMass (.leaf 0 1628 388 1666) (.leaf 0 1630 396 1669)) (.splitMass (.leaf 0 1628 387 1665) (.leaf 0 1630 394 1669))) (.splitSide (.splitMass (.leaf 0 1632 403 1673) (.leaf 0 1635 411 1677)) (.splitMass (.leaf 0 1632 402 1672) (.leaf 0 1635 409 1676)))) (.splitMass (.splitSide (.splitMass (.leaf 0 1627 385 1664) (.leaf 0 1630 392 1667)) (.leaf 0 1627 382 1662)) (.leaf 0 1632 396 1669))
def nearFiniteLLLLLLRLRLR : BoxTree := .splitSide (.splitMass (.splitSide (.splitMass (.leaf 0 1637 418 1680) (.leaf 0 1639 425 1684)) (.splitMass (.leaf 0 1637 416 1680) (.leaf 0 1639 423 1683))) (.splitSide (.splitMass (.leaf 0 1641 432 1688) (.leaf 1 1644 438 1691)) (.splitMass (.leaf 0 1641 430 1687) (.leaf 1 1644 437 1690)))) (.splitMass (.splitSide (.leaf 0 1637 414 1678) (.leaf 0 1636 411 1677)) (.leaf 1 1641 424 1684))
def nearFiniteLLLLLLRLRL : BoxTree := .splitMass nearFiniteLLLLLLRLRLL nearFiniteLLLLLLRLRLR
def nearFiniteLLLLLLRLRR : BoxTree := .splitMass (.splitSide (.splitMass (.leaf 0 1627 374 1659) (.leaf 0 1631 388 1666)) (.leaf 0 1626 365 1655)) (.splitSide (.splitMass (.leaf 0 1636 402 1673) (.leaf 1 1640 416 1679)) (.leaf 1 1635 393 1668))
def nearFiniteLLLLLLRLR : BoxTree := .splitSide nearFiniteLLLLLLRLRL nearFiniteLLLLLLRLRR
def nearFiniteLLLLLLRL : BoxTree := .splitMass nearFiniteLLLLLLRLL nearFiniteLLLLLLRLR
def nearFiniteLLLLLLRR : BoxTree := .splitMass (.leaf 0 1605 262 1614) (.leaf 1 1622 319 1635)
def nearFiniteLLLLLLR : BoxTree := .splitSide nearFiniteLLLLLLRL nearFiniteLLLLLLRR
def nearFiniteLLLLLL : BoxTree := .splitMass nearFiniteLLLLLLL nearFiniteLLLLLLR
def nearFiniteLLLLLRLLLLL : BoxTree := .splitSide (.splitMass (.splitSide (.splitMass (.leaf 1 1646 445 1695) (.leaf 1 1648 451 1699)) (.splitMass (.leaf 1 1646 443 1694) (.leaf 1 1648 449 1698))) (.splitSide (.leaf 1 1651 457 1702) (.splitMass (.leaf 1 1650 456 1701) (.leaf 1 1653 462 1705)))) (.splitMass (.splitSide (.leaf 1 1646 441 1693) (.leaf 1 1645 437 1691)) (.leaf 1 1650 449 1698))
def nearFiniteLLLLLRLLLLR : BoxTree := .splitSide (.splitMass (.leaf 1 1655 468 1708) (.leaf 1 1659 480 1715)) (.splitMass (.leaf 1 1654 462 1704) (.leaf 1 1659 473 1711))
def nearFiniteLLLLLRLLLL : BoxTree := .splitMass nearFiniteLLLLLRLLLLL nearFiniteLLLLLRLLLLR
def nearFiniteLLLLLRLLLR : BoxTree := .splitMass (.splitSide (.leaf 1 1645 428 1686) (.leaf 1 1644 418 1681)) (.splitSide (.leaf 1 1653 453 1699) (.leaf 1 1652 442 1694))
def nearFiniteLLLLLRLLL : BoxTree := .splitSide nearFiniteLLLLLRLLLL nearFiniteLLLLLRLLLR
def nearFiniteLLLLLRLLR : BoxTree := .splitSide (.splitMass (.splitSide (.splitMass (.leaf 1 1664 491 1722) (.leaf 1 1668 502 1729)) (.splitMass (.leaf 1 1663 485 1718) (.leaf 1 1667 496 1725))) (.splitSide (.splitMass (.leaf 1 1672 513 1736) (.leaf 1 1677 524 1742)) (.splitMass (.leaf 1 1672 506 1731) (.leaf 1 1676 517 1738)))) (.splitMass (.leaf 1 1661 463 1705) (.leaf 1 1669 484 1718))
def nearFiniteLLLLLRLL : BoxTree := .splitMass nearFiniteLLLLLRLLL nearFiniteLLLLLRLLR
def nearFiniteLLLLLRLR : BoxTree := .splitMass (.leaf 1 1639 367 1655) (.leaf 1 1655 408 1675)
def nearFiniteLLLLLRL : BoxTree := .splitSide nearFiniteLLLLLRLL nearFiniteLLLLLRLR
def nearFiniteLLLLLRRLL : BoxTree := .splitSide (.splitMass (.splitSide (.splitMass (.leaf 1 1681 534 1749) (.leaf 1 1685 544 1756)) (.splitMass (.leaf 1 1680 527 1744) (.leaf 1 1685 536 1751))) (.splitSide (.splitMass (.leaf 1 1690 553 1762) (.leaf 1 1694 563 1769)) (.leaf 1 1689 546 1757))) (.splitMass (.leaf 1 1678 503 1730) (.leaf 1 1686 522 1741))
def nearFiniteLLLLLRRLR : BoxTree := .splitSide (.splitMass (.splitSide (.splitMass (.leaf 1 1698 572 1775) (.leaf 1 1702 581 1781)) (.leaf 1 1697 564 1770)) (.leaf 1 1706 581 1782)) (.splitMass (.leaf 1 1694 540 1753) (.leaf 1 1703 557 1765))
def nearFiniteLLLLLRRL : BoxTree := .splitMass nearFiniteLLLLLRRLL nearFiniteLLLLLRRLR
def nearFiniteLLLLLRRR : BoxTree := .splitMass (.leaf 1 1671 444 1695) (.leaf 1 1686 477 1714)
def nearFiniteLLLLLRR : BoxTree := .splitSide nearFiniteLLLLLRRL nearFiniteLLLLLRRR
def nearFiniteLLLLLR : BoxTree := .splitMass nearFiniteLLLLLRL nearFiniteLLLLLRR
def nearFiniteLLLLL : BoxTree := .splitMass nearFiniteLLLLLL nearFiniteLLLLLR
def nearFiniteLLLLRLL : BoxTree := .splitSide (.splitMass (.splitSide (.splitMass (.leaf 1 1714 598 1794) (.leaf 1 1722 614 1806)) (.splitMass (.leaf 1 1711 573 1776) (.leaf 1 1719 589 1787))) (.splitSide (.splitMass (.leaf 1 1730 630 1818) (.leaf 1 1738 644 1829)) (.splitMass (.leaf 1 1726 604 1798) (.leaf 1 1734 618 1809)))) (.splitMass (.leaf 1 1702 507 1732) (.leaf 1 1716 535 1750))
def nearFiniteLLLLRLR : BoxTree := .splitSide (.splitMass (.splitSide (.splitMass (.leaf 1 1746 659 1841) (.leaf 1 1753 672 1852)) (.splitMass (.leaf 1 1742 632 1820) (.leaf 1 1750 645 1830))) (.splitSide (.splitMass (.leaf 1 1761 686 1863) (.leaf 1 1769 698 1874)) (.splitMass (.leaf 1 1757 658 1840) (.leaf 1 1765 670 1851)))) (.splitMass (.leaf 1 1731 561 1768) (.leaf 1 1745 585 1785))
def nearFiniteLLLLRL : BoxTree := .splitMass nearFiniteLLLLRLL nearFiniteLLLLRLR
def nearFiniteLLLLRRL : BoxTree := .splitSide (.splitMass (.splitSide (.splitMass (.leaf 1 1776 711 1885) (.leaf 1 1784 723 1895)) (.splitMass (.leaf 1 1772 683 1861) (.leaf 1 1779 694 1870))) (.splitSide (.splitMass (.leaf 1 1791 734 1905) (.leaf 1 1798 745 1916)) (.splitMass (.leaf 1 1787 706 1880) (.leaf 1 1794 717 1890)))) (.splitMass (.leaf 1 1760 608 1801) (.leaf 1 1773 630 1818))
def nearFiniteLLLLRRR : BoxTree := .splitSide (.splitMass (.splitSide (.splitMass (.leaf 1 1806 756 1926) (.leaf 1 1813 767 1936)) (.splitMass (.leaf 1 1801 727 1899) (.leaf 1 1808 738 1909))) (.splitSide (.splitMass (.leaf 1 1820 777 1945) (.leaf 1 1827 787 1955)) (.splitMass (.leaf 1 1815 748 1918) (.leaf 1 1822 758 1927)))) (.splitMass (.leaf 1 1787 650 1834) (.splitSide (.leaf 1 1808 712 1886) (.leaf 1 1800 675 1854)))
def nearFiniteLLLLRR : BoxTree := .splitMass nearFiniteLLLLRRL nearFiniteLLLLRRR
def nearFiniteLLLLR : BoxTree := .splitMass nearFiniteLLLLRL nearFiniteLLLLRR
def nearFiniteLLLL : BoxTree := .splitMass nearFiniteLLLLL nearFiniteLLLLR
def nearFiniteLLLRLLL : BoxTree := .splitSide (.splitMass (.splitSide (.splitMass (.leaf 1 1834 797 1964) (.leaf 1 1841 806 1974)) (.splitMass (.leaf 1 1829 767 1936) (.leaf 1 1835 777 1945))) (.splitSide (.splitMass (.leaf 1 1848 816 1983) (.splitSide (.leaf 1 1856 834 2002) (.leaf 1 1854 825 1992))) (.splitMass (.leaf 1 1842 786 1953) (.leaf 1 1849 795 1962)))) (.splitSide (.splitMass (.leaf 1 1821 731 1903) (.leaf 1 1835 749 1919)) (.leaf 1 1813 693 1870))
def nearFiniteLLLRLLRLL : BoxTree := .splitMass (.splitSide (.splitMass (.leaf 1 1863 843 2011) (.leaf 2 1869 852 2020)) (.splitMass (.leaf 1 1861 834 2001) (.leaf 2 1868 842 2010))) (.splitSide (.splitMass (.leaf 2 1876 860 2028) (.leaf 2 1883 868 2037)) (.splitMass (.leaf 2 1874 851 2019) (.leaf 2 1881 859 2027)))
def nearFiniteLLLRLLRLR : BoxTree := .splitMass (.splitSide (.splitMass (.leaf 1 1858 821 1988) (.leaf 2 1865 829 1997)) (.leaf 2 1855 805 1972)) (.splitSide (.leaf 2 1872 838 2005) (.leaf 2 1868 822 1989))
def nearFiniteLLLRLLRL : BoxTree := .splitSide nearFiniteLLLRLLRLL nearFiniteLLLRLLRLR
def nearFiniteLLLRLLRR : BoxTree := .splitSide (.splitMass (.leaf 2 1847 766 1935) (.leaf 2 1860 783 1951)) (.leaf 2 1839 728 1900)
def nearFiniteLLLRLLR : BoxTree := .splitSide nearFiniteLLLRLLRL nearFiniteLLLRLLRR
def nearFiniteLLLRLL : BoxTree := .splitMass nearFiniteLLLRLLL nearFiniteLLLRLLR
def nearFiniteLLLRLR : BoxTree := .splitSide (.splitMass (.splitSide (.splitMass (.leaf 2 1887 866 2035) (.leaf 2 1900 882 2052)) (.splitMass (.leaf 2 1881 836 2003) (.leaf 2 1893 851 2019))) (.splitSide (.splitMass (.leaf 2 1912 896 2068) (.leaf 2 1924 910 2083)) (.leaf 2 1906 866 2035))) (.splitMass (.splitSide (.leaf 2 1873 799 1966) (.leaf 2 1863 759 1928)) (.leaf 2 1887 782 1950))
def nearFiniteLLLRL : BoxTree := .splitMass nearFiniteLLLRLL nearFiniteLLLRLR
def nearFiniteLLLRR : BoxTree := .splitMass (.splitSide (.splitMass (.splitSide (.leaf 2 1936 924 2099) (.leaf 2 1930 893 2064)) (.leaf 2 1953 917 2090)) (.splitMass (.leaf 2 1910 808 1976) (.leaf 2 1932 833 2001))) (.splitSide (.splitMass (.leaf 2 1975 940 2117) (.leaf 2 1996 962 2143)) (.splitMass (.leaf 2 1953 856 2025) (.leaf 2 1974 878 2048)))
def nearFiniteLLLR : BoxTree := .splitMass nearFiniteLLLRL nearFiniteLLLRR
def nearFiniteLLL : BoxTree := .splitMass nearFiniteLLLL nearFiniteLLLR
def nearFiniteLLRL : BoxTree := .splitMass (.splitMass (.splitSide (.leaf 2 2017 982 2167) (.leaf 2 1994 899 2070)) (.splitSide (.leaf 2 2057 1019 2213) (.leaf 2 2032 936 2112))) (.splitMass (.splitSide (.leaf 2 2094 1051 2255) (.leaf 2 2068 969 2151)) (.splitSide (.leaf 2 2128 1080 2294) (.leaf 2 2102 999 2188)))
def nearFiniteLLRR : BoxTree := .splitMass (.splitMass (.splitSide (.leaf 2 2161 1106 2329) (.leaf 2 2134 1026 2222)) (.splitSide (.leaf 2 2192 1129 2362) (.leaf 2 2164 1051 2254))) (.splitSide (.splitMass (.leaf 2 2221 1151 2393) (.leaf 2 2249 1170 2421)) (.splitMass (.leaf 2 2193 1073 2284) (.leaf 2 2220 1094 2312)))
def nearFiniteLLR : BoxTree := .splitMass nearFiniteLLRL nearFiniteLLRR
def nearFiniteLL : BoxTree := .splitMass nearFiniteLLL nearFiniteLLR
def nearFiniteLR : BoxTree := .splitMass (.splitMass (.splitMass (.splitSide (.leaf 3 2275 1187 2448) (.leaf 3 2245 1113 2339)) (.leaf 3 2293 1141 2379)) (.leaf 3 2336 1170 2422)) (.leaf 3 2411 1219 2496)
def nearFiniteL : BoxTree := .splitMass nearFiniteLL nearFiniteLR
def nearFiniteR : BoxTree := .splitMass (.leaf 3 2528 1287 2609) (.leaf 3 2680 1367 2749)
def nearFinite : BoxTree := .splitMass nearFiniteL nearFiniteR
set_option maxHeartbeats 8000000 in
theorem nearFinite_ok : boxesOK true false 0 16 1 (8/5) nearFinite = true :=
  gridBoxes_cert (m₀ := 0) (m₁ := 655360) (a₀ := 40960) (a₁ := 65536) nearFinite (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def nearTail : BoxTree := .leaf 9 2773 1412 2832
set_option maxHeartbeats 8000000 in
theorem nearTail_ok : boxesOK true true 16 16 1 (8/5) nearTail = true :=
  gridBoxes_cert (m₀ := 655360) (m₁ := 655360) (a₀ := 40960) (a₁ := 65536) nearTail (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def farFiniteLLLLL : BoxTree := .splitSide (.splitMass (.splitSide (.splitMass (.splitSide (.splitMass (.splitMass (.leaf 0 1570 1570 0) (.leaf 0 1631 1594 0)) (.leaf 1 1688 1616 0)) (.leaf 1 1570 1570 0)) (.splitMass (.leaf 1 1790 1655 0) (.leaf 1 1879 1694 0))) (.leaf 1 1570 1570 0)) (.splitSide (.splitMass (.leaf 1 1958 1732 0) (.leaf 1 2091 1801 0)) (.leaf 1 1990 1718 0))) (.leaf 1 1570 1570 0)
def farFiniteLLLLR : BoxTree := .splitSide (.splitMass (.splitSide (.leaf 2 2199 1864 0) (.leaf 2 2240 1842 0)) (.leaf 2 2363 1947 0)) (.leaf 2 2278 1806 0)
def farFiniteLLLL : BoxTree := .splitMass farFiniteLLLLL farFiniteLLLLR
def farFiniteLLLR : BoxTree := .leaf 2 1570 1570 0
def farFiniteLLL : BoxTree := .splitSide farFiniteLLLL farFiniteLLLR
def farFiniteLLR : BoxTree := .splitSide (.splitSide (.splitSide (.splitMass (.leaf 2 2481 2069 0) (.leaf 2 2638 2221 0)) (.leaf 2 2523 2037 0)) (.leaf 2 2560 1983 0)) (.leaf 2 2623 1907 0)
def farFiniteLL : BoxTree := .splitMass farFiniteLLL farFiniteLLR
def farFiniteLR : BoxTree := .splitSide (.splitMass (.splitSide (.leaf 3 2737 2299 0) (.leaf 3 2797 2232 0)) (.leaf 3 2852 2398 0)) (.leaf 3 2841 2130 0)
def farFiniteL : BoxTree := .splitMass farFiniteLL farFiniteLR
def farFiniteR : BoxTree := .splitSide (.splitMass (.leaf 3 2917 2515 0) (.leaf 3 2987 2668 0)) (.leaf 3 2980 2407 0)
def farFinite : BoxTree := .splitMass farFiniteL farFiniteR
set_option maxHeartbeats 8000000 in
theorem farFinite_ok : boxesOK false false 0 16 (8/5) 3 farFinite = true :=
  gridBoxes_cert (m₀ := 0) (m₁ := 655360) (a₀ := 65536) (a₁ := 122880) farFinite (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def farTail : BoxTree := .splitSide (.leaf 9 3024 2763 0) (.leaf 9 3058 2676 0)
set_option maxHeartbeats 8000000 in
theorem farTail_ok : boxesOK false true 16 16 (8/5) 3 farTail = true :=
  gridBoxes_cert (m₀ := 655360) (m₁ := 655360) (a₀ := 65536) (a₁ := 122880) farTail (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end DiracRectangle

namespace DiracRectangle

theorem diracTest_sound {p : ℚ} {j : Nat} (hp : 0 ≤ p) (h : diracTest p j = true) :
    let x : ℝ := freq j
    0 < x ∧ x < Real.pi ∧ 0 < x * Real.cos x + (p : ℝ) * Real.sin x := by
  simp only [diracTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hj,hj'⟩,hs⟩ := h
  have hx : 0 < (freq j : ℝ) := by unfold freq; positivity
  have hpi : (freq j : ℝ) < Real.pi := by
    have H : (j : ℝ) ≤ 3141 := by exact_mod_cast hj'
    unfold freq
    push_cast
    linarith [Real.pi_gt_d4]
  refine ⟨hx,hpi,?_⟩
  replace hs := diracTest_positive p j hs
  have hr : 0 < (freq j : ℝ)*trig14 (freq j : ℝ)+(p : ℝ)*trig15 (freq j : ℝ) := by
    unfold trig14 trig15 at *
    exact_mod_cast hs
  exact hr.trans_le (add_le_add (mul_le_mul_of_nonneg_left (trig14_bound hx.le) hx.le)
    (mul_le_mul_of_nonneg_left (trig15_bound hx.le) (by exact_mod_cast hp)))

theorem oddTest_sound {p : ℚ} {j : Nat} (hp : 0 ≤ p) (h : oddTest p j = true) :
    let x : ℝ := freq j
    0 < x ∧ x < Real.pi ∧ 0 < 2*x*Real.cos x + (p : ℝ)*Real.sin x := by
  simp only [oddTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hj,hj'⟩,hs⟩ := h
  have hx : 0 < (freq j : ℝ) := by unfold freq; positivity
  have hpi : (freq j : ℝ) < Real.pi := by
    have H : (j : ℝ) ≤ 3141 := by exact_mod_cast hj'
    unfold freq
    push_cast
    linarith [Real.pi_gt_d4]
  refine ⟨hx,hpi,?_⟩
  replace hs := oddTest_positive p j hs
  have hr : 0 < 2*(freq j : ℝ)*trig14 (freq j : ℝ)+(p : ℝ)*trig15 (freq j : ℝ) := by
    unfold trig14 trig15 at *
    exact_mod_cast hs
  exact hr.trans_le (add_le_add (mul_le_mul_of_nonneg_left (trig14_bound hx.le) (by positivity))
    (mul_le_mul_of_nonneg_left (trig15_bound hx.le) (by exact_mod_cast hp)))

theorem evenTest_sound {p : ℚ} {j : Nat} (hp : 0 ≤ p) (h : evenTest p j = true) :
    let x : ℝ := freq j
    0 ≤ x ∧ x < Real.pi/2 ∧ 0 ≤ (p : ℝ)*Real.cos x - 2*x*Real.sin x := by
  simp only [evenTest, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | ⟨hj',hs⟩
  · simp [freq, Real.pi_pos, show (0 : ℝ) ≤ p by exact_mod_cast hp]
  have hx : 0 ≤ (freq j : ℝ) := by unfold freq; positivity
  have hpi : (freq j : ℝ) < Real.pi/2 := by
    have H : (j : ℝ) ≤ 1570 := by exact_mod_cast hj'
    unfold freq
    push_cast
    linarith [Real.pi_gt_d4]
  refine ⟨hx,hpi,?_⟩
  replace hs := evenTest_positive p j hs
  have hr : 0 < (p : ℝ)*trig14 (freq j : ℝ)-2*(freq j : ℝ)*trig17 (freq j : ℝ) := by
    unfold trig14 trig17 at *
    exact_mod_cast hs
  exact hr.le.trans (sub_le_sub (mul_le_mul_of_nonneg_left (trig14_bound hx) (by exact_mod_cast hp))
    (mul_le_mul_of_nonneg_left (trig17_bound hx) (by positivity)))

end DiracRectangle

namespace DiracRectangle

open Set MeasureTheory OMA.S_arxiv_2103_08881

abbrev Grid := Fin 9 → Fin 9 → Spinor

noncomputable def tensorField (F G : Fin 9 → ℝ → ℝ) (v : Grid) (z : ℝ × ℝ) : Spinor :=
  ∑ i, ∑ j, (F i z.1 * G j z.2) • v i j

theorem tensor_mem_prod {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {F G : Fin 9 → ℝ → ℝ}
    (hF : ∀ i, MemLp (F i) 2 μ)
    (hG : ∀ j, MemLp (G j) 2 ν) (v : Grid) :
    MemLp (tensorField F G v) 2 (μ.prod ν) := by
  apply memLp_finsetSum
  intro i _
  apply memLp_finsetSum
  intro j _
  apply (ContinuousLinearMap.toSpanSingleton ℝ (v i j)).comp_memLp'
    (f := fun z : ℝ × ℝ => F i z.1 * G j z.2)
  apply (memLp_two_iff_integrable_sq _).mpr
  · simpa only [mul_pow] using (hF i).integrable_sq.mul_prod (hG j).integrable_sq
  · exact (hF i).1.comp_fst.mul (hG j).1.comp_snd

theorem tensor_mem {F G : Fin 9 → ℝ → ℝ}
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict (sideInterval 1)))
    (hG : ∀ j, MemLp (G j) 2 (volume.restrict (sideInterval 1))) (v : Grid) :
    MemLp (tensorField F G v) 2 (rectangleMeasure 1 1) := by
  rw [rectangle_prod]
  exact tensor_mem_prod hF hG v

private theorem sum_arc {ι : Type*} [Fintype ι] (A : ι → MeshArc) (c : ι → Spinor)
    (s t : ℝ) (hst : s ≤ t) :
    IntervalIntegrable (fun z => ∑ i, (A i).slope z • c i) volume s t ∧
    (∫ z in s..t, ∑ i, (A i).slope z • c i) =
      (∑ i, (A i).val t • c i)-(∑ i, (A i).val s • c i) := by
  have I (i) : IntervalIntegrable (fun z => (A i).slope z • c i) volume s t :=
    let L := ContinuousLinearMap.toSpanSingleton ℝ (c i)
    ⟨L.integrable_comp ((A i).slopeInt s t).1,L.integrable_comp ((A i).slopeInt s t).2⟩
  refine ⟨?_,?_⟩
  · rw [intervalIntegrable_iff]
    exact integrable_finsetSum Finset.univ fun i _ => intervalIntegrable_iff.mp (I i)
  · rw [intervalIntegral.integral_finsetSum (fun i _ => I i)]
    simp only [intervalIntegral.integral_smul_const,arc_primitive _ hst,sub_smul,Finset.sum_sub_distrib]

noncomputable abbrev basisV (i : Fin 9) := (meshArc i).val
noncomputable abbrev basisD (i : Fin 9) := (meshArc i).slope

theorem left_node (i : Fin 9) : (meshArc i).val (-(1/2)) = if i=0 then 1 else 0 := by
  have h := mesh_node 0 i 0
  norm_num [cellStart,cellWidth] at h
  exact h

theorem right_node (i : Fin 9) : (meshArc i).val (1/2) = if i=8 then 1 else 0 := by
  have h := mesh_node 3 i 2
  norm_num [cellStart,cellWidth] at h
  convert h using 2
  exact Fin.ext_iff

private theorem traces_sum_arc {ι : Type*} [Fintype ι] (A : ι → MeshArc) (c : ι → Spinor)
    (k l : ℂ)
    (hl : (∑ i, (A i).val (-(1/2)) • c i).2 = k*(∑ i, (A i).val (-(1/2)) • c i).1)
    (hr : (∑ i, (A i).val (1/2) • c i).2 = l*(∑ i, (A i).val (1/2) • c i).1) :
    HasLineTraces 1 (fun t => ∑ i, (A i).val t • c i) (fun t => ∑ i, (A i).slope t • c i) k l := by
  have H := sum_arc A c (-(1/2)) (1/2) (by norm_num)
  refine ⟨H.1,_,hl,?_,?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet (sideInterval 1) from measurableSet_Ioo)] with t ht
    rw [(sum_arc A c _ _ ht.1.le).2]; abel
  · dsimp only
    rwa [H.2,add_sub_cancel]

noncomputable def nodeSpin (v : Nodes) (i j : Fin 9) : Spinor :=
  let z := fun n : Nat => ((v[n]!).getD (9*i.val+j.val) 0 : ℝ)
  (⟨z 0,z 1⟩,⟨z 2,z 3⟩)

theorem edge_relations {v : Nodes} (h : edgeOK v = true) (i : Fin 9) :
    (nodeSpin v 0 i).2 = -Complex.I*(nodeSpin v 0 i).1 ∧
    (nodeSpin v 8 i).2 = Complex.I*(nodeSpin v 8 i).1 ∧
    (nodeSpin v i 0).2 = 1*(nodeSpin v i 0).1 ∧
    (nodeSpin v i 8).2 = -1*(nodeSpin v i 8).1 := by
  have H := (List.all_eq_true.mp h) i.val (List.mem_range.mpr i.isLt)
  simp only [Bool.and_eq_true,beq_iff_eq] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩ := H
  refine ⟨Complex.ext ?_ ?_,Complex.ext ?_ ?_,Complex.ext ?_ ?_,Complex.ext ?_ ?_⟩
  all_goals
    simp [nodeSpin,Complex.mul_re,Complex.mul_im] at *
    first | exact_mod_cast h₁ | exact_mod_cast h₂ | exact_mod_cast h₃ | exact_mod_cast h₄ |
      exact_mod_cast h₅ | exact_mod_cast h₆ | exact_mod_cast h₇ | exact_mod_cast h₈

theorem trace_sum_edge (k : ℂ) (v : Fin 9 → Spinor) (h : ∀ j, (v j).2 = k*(v j).1)
    (f : Fin 9 → ℝ) : (∑ j, f j • v j).2 = k*(∑ j, f j • v j).1 := by
  simp only [Prod.snd_sum,Prod.fst_sum,Prod.smul_snd,Prod.smul_fst,h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (f j : ℂ)*(k*(v j).1) = k*((f j : ℂ)*(v j).1)
  ring

theorem mesh_domain {v : Nodes} (h : edgeOK v = true) : IsDiracDomain 1 1
    (tensorField basisV basisV (nodeSpin v)) (tensorField basisD basisV (nodeSpin v))
    (tensorField basisV basisD (nodeSpin v)) := by
  have hV (i : Fin 9) := arc_mem (meshArc i)
  have hD (i : Fin 9) := (meshArc i).slopeSq
  refine ⟨tensor_mem hV hV _,tensor_mem hD hV _,tensor_mem hV hD _,?_,?_⟩
  · apply Filter.Eventually.of_forall
    intro t
    let A := fun ij : Fin 9 × Fin 9 => meshArc ij.1
    let c := fun ij : Fin 9 × Fin 9 => basisV ij.2 t • nodeSpin v ij.1 ij.2
    have H := traces_sum_arc A c (-Complex.I) Complex.I
    simp only [A,c,Fintype.sum_prod_type,smul_smul] at H
    apply H
    · simp only [left_node]
      simpa [Finset.sum_ite_irrel,ite_mul,ite_smul] using
        trace_sum_edge (-Complex.I) (nodeSpin v 0) (fun j => (edge_relations h j).1) (fun j => basisV j t)
    · simp only [right_node]
      simpa [Finset.sum_ite_irrel,ite_mul,ite_smul] using
        trace_sum_edge Complex.I (nodeSpin v 8) (fun j => (edge_relations h j).2.1) (fun j => basisV j t)
  · apply Filter.Eventually.of_forall
    intro t
    let A := fun ij : Fin 9 × Fin 9 => meshArc ij.2
    let c := fun ij : Fin 9 × Fin 9 => basisV ij.1 t • nodeSpin v ij.1 ij.2
    have H := traces_sum_arc A c 1 (-1)
    simp only [A,c,Fintype.sum_prod_type,smul_smul,mul_comm _ (basisV _ t)] at H
    apply H
    · simp only [left_node]
      simpa [Finset.sum_ite_irrel,mul_ite,ite_smul] using
        trace_sum_edge 1 (fun i => nodeSpin v i 0) (fun j => (edge_relations h j).2.2.1) (fun i => basisV i t)
    · simp only [right_node]
      simpa [Finset.sum_ite_irrel,mul_ite,ite_smul] using
        trace_sum_edge (-1) (fun i => nodeSpin v i 8) (fun j => (edge_relations h j).2.2.2) (fun i => basisV i t)

theorem trial_domain {v : Nodes} {g b : ℚ} (h : trialOK v g b = true) :
    IsDiracDomain 1 1 (tensorField basisV basisV (nodeSpin v)) (tensorField basisD basisV (nodeSpin v))
      (tensorField basisV basisD (nodeSpin v)) := by
  apply mesh_domain
  simp only [trialOK,Bool.and_eq_true] at h
  exact h.1.1.1.1.2

noncomputable def meshGram (F : Fin 9 → ℝ → ℝ) (i j : Fin 9) :=
  ∫ t in sideInterval 1, F i t*F j t

/-- A projected tensor trial has the product Gram matrix of its two one-
dimensional bases. This includes the mass and both derivative fields. -/
theorem tensor_gram_prod {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] (L : Spinor →L[ℝ] ℝ) (v : Grid) {F G : Fin 9 → ℝ → ℝ}
    (hF : ∀ i, MemLp (F i) 2 μ)
    (hG : ∀ i, MemLp (G i) 2 ν) :
    (∫ z, L (tensorField F G v z)^2 ∂μ.prod ν) =
      ∑ i : Fin 9 × Fin 9, ∑ j : Fin 9 × Fin 9,
        (L (v i.1 i.2)*L (v j.1 j.2))*((∫ t, F i.1 t*F j.1 t ∂μ)*(∫ t, G i.2 t*G j.2 t ∂ν)) := by
  let term := fun (i j : Fin 9 × Fin 9) (z : ℝ × ℝ) =>
    (L (v i.1 i.2)*L (v j.1 j.2))*((F i.1 z.1*F j.1 z.1)*(G i.2 z.2*G j.2 z.2))
  have he (z) : L (tensorField F G v z)^2 = ∑ i, ∑ j, term i j z := by
    have h : L (tensorField F G v z) =
        ∑ i : Fin 9 × Fin 9, F i.1 z.1 * G i.2 z.2 * L (v i.1 i.2) := by
      simp only [tensorField,map_sum,map_smul,smul_eq_mul,Fintype.sum_prod_type]
    rw [h,sq,Fintype.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [term]
    ring
  have intTerm (i j : Fin 9 × Fin 9) : Integrable (term i j) (μ.prod ν) := by
    exact (((hF i.1).integrable_mul (hF j.1)).mul_prod ((hG i.2).integrable_mul (hG j.2))).const_mul _
  simp_rw [he]
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ fun j _ => intTerm i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum Finset.univ (fun j _ => intTerm i j)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [term,integral_const_mul]
  rw [integral_prod_mul (fun t => F i.1 t*F j.1 t) (fun t => G i.2 t*G j.2 t)]

theorem tensor_gram (L : Spinor →L[ℝ] ℝ) (v : Grid) {F G : Fin 9 → ℝ → ℝ}
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict (sideInterval 1)))
    (hG : ∀ i, MemLp (G i) 2 (volume.restrict (sideInterval 1))) :
    (∫ z, L (tensorField F G v z)^2 ∂rectangleMeasure 1 1) =
      ∑ i : Fin 9 × Fin 9, ∑ j : Fin 9 × Fin 9,
        (L (v i.1 i.2)*L (v j.1 j.2))*(meshGram F i.1 j.1*meshGram G i.2 j.2) := by
  rw [rectangle_prod]
  exact tensor_gram_prod L v hF hG

noncomputable def spinCoord : Fin 4 → Spinor →L[ℝ] ℝ :=
  ![Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ),
    Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ),
    Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ),
    Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)]

private theorem spinCoord_sq (v : Spinor) : normSq v = ∑ k, (spinCoord k v)^2 := by
  simp [normSq,Complex.normSq_apply,spinCoord,Fin.sum_univ_four]; ring

/-- All four real components of the spinor share a pair of scalar Gram matrices. -/
theorem tensor_mass_prod {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {F G : Fin 9 → ℝ → ℝ}
    (hF : ∀ i, MemLp (F i) 2 μ)
    (hG : ∀ j, MemLp (G j) 2 ν) (v : Grid) :
    (∫ z, normSq (tensorField F G v z) ∂μ.prod ν) =
      ∑ k : Fin 4, ∑ i : Fin 9 × Fin 9, ∑ j : Fin 9 × Fin 9,
        (spinCoord k (v i.1 i.2)*spinCoord k (v j.1 j.2))*
        ((∫ t, F i.1 t*F j.1 t ∂μ)*(∫ t, G i.2 t*G j.2 t ∂ν)) := by
  have I (k : Fin 4) : Integrable (fun z => (spinCoord k (tensorField F G v z))^2) (μ.prod ν) :=
    ((spinCoord k).comp_memLp' (tensor_mem_prod hF hG v)).integrable_sq
  simp_rw [spinCoord_sq]
  rw [integral_finsetSum Finset.univ (fun k _ => I k)]
  exact Finset.sum_congr rfl fun k _ => tensor_gram_prod (spinCoord k) v hF hG

end DiracRectangle

namespace DiracRectangle

open Set MeasureTheory OMA.S_arxiv_2103_08881

noncomputable def axisPhase (horizontal : Bool) : Spinor →L[ℝ] Spinor :=
  if horizontal then
    (((-Complex.I) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
      (ContinuousLinearMap.snd ℂ ℂ ℂ)).restrictScalars ℝ
  else ContinuousLinearMap.id ℝ Spinor

noncomputable def axisFlux (horizontal : Bool) (u d : Spinor) :=
  fluxY (axisPhase horizontal u) (axisPhase horizontal d)

theorem axisFlux_x (u d : Spinor) : axisFlux true u d = fluxX u d := by
  change -2*(star (-Complex.I*d.1)*u.2+star (-Complex.I*u.1)*d.2).re = _
  simp [fluxX,Complex.mul_re,Complex.mul_im]; ring

theorem axisFlux_y (u d : Spinor) : axisFlux false u d = fluxY u d := rfl


theorem axisFlux_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u d : α → Spinor} (hu : MemLp u 2 μ) (hd : MemLp d 2 μ) (s : Bool) :
    Integrable (fun z => axisFlux s (u z) (d z)) μ := by
  have H := integrable_finsetSum (f := fun j z => coordSign j*squareFlux (boundaryCoord j)
      (axisPhase s (u z)) (axisPhase s (d z))) Finset.univ (fun j _ =>
    (squareFlux_integrable ((axisPhase s).comp_memLp' hu) ((axisPhase s).comp_memLp' hd)
      (boundaryCoord j)).const_mul (coordSign j))
  simp only [coord_flux] at H
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)) _).mp H

private theorem sum_axis_sq (s : Bool) (v : Spinor) :
    (∑ j, coordSign j * boundaryCoord j (axisPhase s v)^2) =
      -(4*(star (axisPhase s v).1*(axisPhase s v).2).re) := by
  simp [Fin.sum_univ_four,coordSign,lowerCoord,boundaryCoord,Complex.mul_re]; ring

def axisLower (s : Bool) : ℂ := if s then -Complex.I else 1

private theorem endpoint_flux (s : Bool) (v w : Spinor) (hv : v.2 = axisLower s*v.1)
    (hw : w.2 = -axisLower s*w.1) :
    (∑ j, coordSign j*(boundaryCoord j (axisPhase s w)^2-boundaryCoord j (axisPhase s v)^2))
      = 2*(normSq v + normSq w) := by
  simp only [mul_sub,Finset.sum_sub_distrib,sum_axis_sq]
  cases s <;> simp [axisLower] at hv hw <;>
    simp [axisPhase,hv,hw,normSq,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;> ring

/-- On almost every slice the flux is the sum of the two squared endpoint
norms of its absolutely continuous representative. -/
theorem line_boundary_mass {a : ℝ} (ha : 0 ≤ a) (s : Bool)
    {g d : ℝ → Spinor} (ht : HasLineTraces a g d (axisLower s) (-axisLower s))
    (hu : MemLp g 2 (volume.restrict (sideInterval a)))
    (hd : MemLp d 2 (volume.restrict (sideInterval a))) :
    ∃ v : Spinor, v.2 = axisLower s*v.1 ∧
      (∀ᵐ t ∂volume.restrict (sideInterval a), g t = v + ∫ z in -(a/2)..t, d z) ∧
      let w := v+∫ z in -(a/2)..a/2, d z
      w.2 = -axisLower s*w.1 ∧
      (∫ t in sideInterval a, axisFlux s (g t) (d t)) = normSq v+normSq w := by
  obtain ⟨hi,v,hv,hg,hw⟩ := ht
  refine ⟨v,hv,hg,hw,?_⟩
  let w := v+∫ z in -(a/2)..a/2, d z
  let L := fun j => (boundaryCoord j).comp (axisPhase s)
  have he (j : Fin 4) : (∫ t in sideInterval a, squareFlux (L j) (g t) (d t)) =
      (L j) w^2-(L j) v^2 := by
    rw [side_integral a ha]
    simpa only [squareFlux,← sq] using projected_product (by linarith : -(a/2) ≤ a/2) hi hg (L j) (L j)
  have H := congrArg (fun z : Fin 4 → ℝ => ∑ j, coordSign j*z j) (funext he)
  simp_rw [← integral_const_mul] at H
  rw [← integral_finsetSum Finset.univ
    (fun j _ => (squareFlux_integrable hu hd (L j)).const_mul (coordSign j))] at H
  change (∫ t in sideInterval a, ∑ j, coordSign j*squareFlux (boundaryCoord j)
      (axisPhase s (g t)) (axisPhase s (d t))) = _ at H
  simp only [coord_flux,integral_const_mul] at H
  have H' := endpoint_flux s v w hv hw
  change _ = ∑ j, coordSign j*(boundaryCoord j (axisPhase s w)^2-boundaryCoord j (axisPhase s v)^2) at H
  rw [H'] at H
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) H

theorem memLp_slices {a b : ℝ} {u : SpinorField} (hu : MemLp u 2 (rectangleMeasure a b)) :
    (∀ᵐ x ∂volume.restrict (sideInterval a), MemLp (fun y => u (x,y)) 2 (volume.restrict (sideInterval b))) ∧
    (∀ᵐ y ∂volume.restrict (sideInterval b), MemLp (fun x => u (x,y)) 2 (volume.restrict (sideInterval a))) := by
  rw [rectangle_prod] at hu
  have h := (memLp_two_iff_integrable_sq_norm hu.1).mp hu
  constructor
  · filter_upwards [hu.1.prodMk_left,h.prod_right_ae] with x hx hI using
      (memLp_two_iff_integrable_sq_norm hx).2 hI
  · filter_upwards [hu.1.prodMk_right,h.prod_left_ae] with y hy hI using
      (memLp_two_iff_integrable_sq_norm hy).2 hI

theorem boundary_mass_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {u dx dy : SpinorField} (h : IsDiracDomain a b u dx dy) :
    0 ≤ (∫ z, fluxX (u z) (dx z) ∂rectangleMeasure a b) ∧
    0 ≤ (∫ z, fluxY (u z) (dy z) ∂rectangleMeasure a b) := by
  obtain ⟨hu,hx,hy,hTx,hTy⟩ := h
  have X := axisFlux_integrable hu hx true
  have Y := axisFlux_integrable hu hy false
  rw [rectangle_prod] at X Y ⊢
  simp only [← axisFlux_x,← axisFlux_y]
  constructor
  · rw [integral_prod_symm _ X]
    apply integral_nonneg_of_ae
    filter_upwards [hTx,(memLp_slices hu).2,(memLp_slices hx).2] with t ht hu' hd'
    obtain ⟨v,_,_,_,he⟩ := line_boundary_mass ha true (by simpa [axisLower] using ht) hu' hd'
    rw [he]
    exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  · rw [integral_prod _ Y]
    apply integral_nonneg_of_ae
    filter_upwards [hTy,(memLp_slices hu).1,(memLp_slices hy).1] with t ht hu' hd'
    obtain ⟨v,_,_,_,he⟩ := line_boundary_mass hb false (by simpa [axisLower] using ht) hu' hd'
    rw [he]
    exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

end DiracRectangle

namespace DiracRectangle

/-- Analytic inputs needed by the finite comparisons. The frequencies in the
Robin sign tests are half of the frequencies on the symmetric unit interval. -/
structure FrequencyBounds (d H : ℝ → ℝ) : Prop where
  d_mono : Monotone d
  H_mono : Monotone H
  line : ∀ {p x : ℝ}, 0 ≤ p → 0 < x → x < Real.pi →
    0 < x*Real.cos x+p*Real.sin x → 2*x^2 ≤ d p
  high : ∀ {p x y : ℝ}, 0 ≤ p → 0 ≤ x → x < Real.pi/2 → 0 ≤ p*Real.cos x-2*x*Real.sin x →
    0 < y → y < Real.pi → 0 < 2*y*Real.cos y+p*Real.sin y → (2*x)^2+(2*y)^2 ≤ H p

structure TrialBounds (m E : ℝ) : Prop where
  cap : E ≤ 987/50
  trial : ∀ (i : Nat) (r : ℚ), m ≤ r → E ≤ (upperLine i r : ℝ)

theorem line_rational {d H : ℝ → ℝ} (hb : FrequencyBounds d H) {p : ℚ} (hp : 0 ≤ p)
    {j : Nat} (hj : diracTest p j = true) :
    2*(freq j : ℝ)^2 ≤ d p := by
  obtain ⟨h₁,h₂,h₃⟩ := diracTest_sound hp hj
  exact hb.line (by exact_mod_cast hp) h₁ h₂ h₃

theorem scalar_rational {d H : ℝ → ℝ} (hb : FrequencyBounds d H) {p : ℚ} (hp : 0 ≤ p)
    {j k : Nat} (hj : evenTest p j = true) (hk : oddTest p k = true) :
    (2*(freq j : ℝ))^2 + (2*(freq k : ℝ))^2 ≤ H p := by
  obtain ⟨h₁,h₂,h₃⟩ := evenTest_sound hp hj
  obtain ⟨h₄,h₅,h₆⟩ := oddTest_sound hp hk
  exact hb.high (by exact_mod_cast hp) h₁ h₂ h₃ h₄ h₅ h₆

private theorem ratH_cast (x : ℚ) : (ratH x : ℝ) = aspectH (x : ℝ) := by
  simp [ratH,aspectH,one_div]

private theorem ratC_cast (x : ℚ) : (ratC x : ℝ) = aspectC (x : ℝ) := by
  simp [ratC,aspectC,one_div]

private theorem find_leaf {near : Bool} {A B : ℚ} {m a E : ℝ} (hm : 0 ≤ m)
    (ha : ↑A ≤ a) (ha' : a ≤ ↑B) (ht : TrialBounds m E)
    {t₁ t₂ : BoxTree} (hf : boxesOK near false 0 16 A B t₁ = true)
    (hi : boxesOK near true 16 16 A B t₂ = true) :
    ∃ (tail : Bool) (lo hi left right : ℚ) (i j k l : Nat),
      ↑lo ≤ m ∧ ↑left ≤ a ∧ a ≤ ↑right ∧ A ≤ left ∧ right ≤ B ∧ 0 ≤ lo ∧
      E ≤ ((if tail then (987/50 : ℚ) else upperLine i hi) : ℝ) ∧
      leafOK near tail lo hi left right i j k l = true := by
  by_cases hm' : m ≤ 16
  · obtain ⟨lo,hi,left,right,i,j,k,l,z₁,z₂,z₃,z₄,z₅,z₆,z₇,z₈⟩ :=
      boxes_cover t₁ hf (by simpa using hm) (by simpa using hm') ha ha'
    exact ⟨false,lo,hi,left,right,i,j,k,l,z₁,z₃,z₄,z₅,z₆,z₇,ht.trial i hi (z₂ rfl),z₈⟩
  · obtain ⟨lo,hi,left,right,i,j,k,l,z₁,_,z₃,z₄,z₅,z₆,z₇,z₈⟩ :=
      boxes_cover (m := m) t₂ hi (by push_cast; linarith) (by simp) ha ha'
    exact ⟨true,lo,hi,left,right,i,j,k,l,z₁,z₃,z₄,z₅,z₆,by linarith,by simpa using ht.cap,z₈⟩

private theorem near_transfer {d H : ℝ → ℝ} (hb : FrequencyBounds d H)
    {m E U D S m₀ a₀ a a₁ : ℝ} (hm₀ : 0 ≤ m₀) (hm : m₀ ≤ m)
    (h₀ : 1 ≤ a₀) (h₁ : a₀ ≤ a) (h₂ : a ≤ a₁) (hE : 0 ≤ E) (hU : E ≤ U)
    (hD : D ≤ d (m₀/(2*aspectH a₁))) (hD₀ : 0 ≤ D) (hS₀ : 0 ≤ S)
    (hS : S ≤ H (m₀*((1-alpha)*aspectH a₀ + alpha/(2*aspectH a₁))/((1-alpha)*aspectC a₁)))
    (hlo : (1-alpha*aspectC a₀/(aspectC a₀+1))*U < D)
    (hhi : U < (1-alpha)*aspectC a₀*S + alpha*aspectC a₀*D) :
    (1-alpha*aspectC a/(aspectC a+1))*E ≤ d (m/(2*aspectH a)) ∧
    E ≤ (1-alpha)*aspectC a*H (m*((1-alpha)*aspectH a + alpha/(2*aspectH a))/((1-alpha)*aspectC a))+
      alpha*aspectC a*d (m/(2*aspectH a)) := by
  have ha := h₀.trans h₁
  have C₀ := aspectC_mono h₀ h₁
  have C₁ := aspectC_mono ha h₂
  have H₀ := aspectH_mono h₀ h₁
  have H₁ := aspectH_mono ha h₂
  have cpos : 0 < aspectC a₀ := by unfold aspectC; positivity
  have hpos : 0 < aspectH a₀ := by unfold aspectH; positivity
  have cpos' : 0 < aspectC a := cpos.trans_le C₀
  have hpos' : 0 < aspectH a := hpos.trans_le H₀
  have cn := cpos'.trans_le C₁
  have hn := hpos'.trans_le H₁
  have hα : 0 < alpha := by norm_num [alpha]
  have hβ : 0 < 1-alpha := by norm_num [alpha]
  have hmass := hm₀.trans hm
  have hd := hD.trans (hb.d_mono (show m₀/(2*aspectH a₁) ≤ m/(2*aspectH a) by gcongr))
  have hs := hS.trans (hb.H_mono (show
    m₀*((1-alpha)*aspectH a₀ + alpha/(2*aspectH a₁))/((1-alpha)*aspectC a₁) ≤
    m*((1-alpha)*aspectH a + alpha/(2*aspectH a))/((1-alpha)*aspectC a) by gcongr))
  have hf : alpha*aspectC a₀/(aspectC a₀+1) ≤ alpha*aspectC a/(aspectC a+1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left C₀ hα.le]
  have hp : 0 ≤ 1-alpha*aspectC a₀/(aspectC a₀+1) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_nonneg hβ.le cpos.le]
  constructor
  · calc
      _ ≤ (1-alpha*aspectC a₀/(aspectC a₀+1))*E := by gcongr
      _ ≤ _ := (mul_le_mul_of_nonneg_left hU hp).trans (hlo.le.trans hd)
  · apply (hU.trans hhi.le).trans
    gcongr

theorem near_certificate {d H : ℝ → ℝ} (hb : FrequencyBounds d H)
    {m a E : ℝ} (ht : TrialBounds m E) (hE : 0 ≤ E) (hm : 0 ≤ m) (ha : 1 ≤ a) (ha' : a ≤ 8/5) :
    (1-alpha*aspectC a/(aspectC a+1))*E ≤ d (m/(2*aspectH a)) ∧
    E ≤ (1-alpha)*aspectC a*H (m*((1-alpha)*aspectH a+alpha/(2*aspectH a))/((1-alpha)*aspectC a))+
      alpha*aspectC a*d (m/(2*aspectH a)) := by
  obtain ⟨tail,lo,hi,left,right,i,j,k,l,hm',hal,har,h₀,_,hlo,hU,hok⟩ :=
    find_leaf (A := 1) (B := 8/5) hm (by simpa using ha) (by simpa using ha') ht nearFinite_ok nearTail_ok
  have hl : 0 < left := by linarith
  have hh : 0 < right := by exact_mod_cast (show (0 : ℝ) < ↑right by linarith)
  have hc : 0 < ratC right := by unfold ratC; positivity
  have hf : 0 < ratH right := by unfold ratH; positivity
  have hg : 0 < ratH left := by unfold ratH; positivity
  simp only [leafOK, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hj,hk⟩,hl'⟩,h1⟩,h2⟩ := hok
  have hD := line_rational hb (by positivity) hj
  have hS := scalar_rational hb (by positivity) hk hl'
  push_cast at hD hS
  simp only [ratH_cast,ratC_cast] at hD hS
  have h1R := (Rat.cast_lt (K := ℝ)).2 h1
  have h2R := (Rat.cast_lt (K := ℝ)).2 h2
  apply near_transfer hb (by exact_mod_cast hlo) hm' (by exact_mod_cast h₀) hal har hE hU hD
    (by positivity) (by positivity) hS
  all_goals
    unfold alpha
    simp only [← ratC_cast]
    cases tail <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1R h2R ⊢ <;> push_cast at h1R h2R ⊢ <;> first | exact h1R | exact h2R

theorem far_certificate {d H : ℝ → ℝ} (hb : FrequencyBounds d H)
    {m a E : ℝ} (ht : TrialBounds m E) (hm : 0 ≤ m) (ha : 8/5 ≤ a) (ha' : a ≤ 3) :
    E ≤ (d (m*a)/a^2 + a^2*d (m/a))/2 := by
  obtain ⟨tail,lo,hi,left,right,i,j,k,l,hm',hal,har,h₀,_,hlo,hU,hok⟩ :=
    find_leaf (A := 8/5) (B := 3) hm (by simpa using ha) (by simpa using ha') ht farFinite_ok farTail_ok
  have hl : 0 < left := by linarith
  have hl' : (0 : ℝ) < left := by exact_mod_cast hl
  have ha₁ : 0 < a := hl'.trans_le hal
  have hr := ha₁.trans_le har
  have hrq : 0 < right := by exact_mod_cast hr
  simp only [leafOK, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hj,hk⟩,hslack⟩ := hok
  have hj' := line_rational hb (by positivity) hj
  have hk' := line_rational hb (by positivity) hk
  push_cast at hj' hk'
  have hj'' := hj'.trans (hb.d_mono (show (lo : ℝ)*left ≤ m*a by gcongr))
  have hk'' := hk'.trans (hb.d_mono (show (lo : ℝ)/right ≤ m/a by gcongr))
  have hp : 0 ≤ d (m*a) := (show 0 ≤ 2*(freq j : ℝ)^2 by positivity).trans hj''
  have hs := (Rat.cast_lt (K := ℝ)).2 hslack
  push_cast at hs
  apply hU.trans
  apply le_trans _ (show (2*(freq j : ℝ)^2/(right : ℝ)^2+(left : ℝ)^2*(2*(freq k : ℝ)^2))/2 ≤ _ by gcongr)
  cases tail <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢ <;> push_cast at hs ⊢ <;> linarith only [hs]

end DiracRectangle

namespace DiracRectangle

open Set MeasureTheory OMA.S_arxiv_2103_08881

private def localIndex (i : Fin 9) (e : Fin 4) : Option (Fin 3) :=
  if 2*e.val ≤ i.val ∧ i.val < 2*e.val+3 then some (Fin.ofNat 3 (i.val-2*e.val)) else none

private theorem cellPoly_selected (i : Fin 9) (e : Fin 4) :
    cellPoly i e = (localIndex i e).elim 0 basisPoly := by
  unfold cellPoly localIndex
  split_ifs with h
  · let k := Fin.ofNat 3 (i.val-2*e.val)
    have hk : i.val = 2*e.val+k.val := by dsimp [k,Fin.ofNat]; omega
    rw [Finset.sum_eq_single k (fun j _ hj => if_neg (by
      intro he; exact hj (Fin.ext (by omega)))) (by simp)]
    simp [hk]
  · apply Finset.sum_eq_zero
    intro j _
    exact if_neg (by have := j.isLt; omega)

private def referenceGram (mass : Bool) (i j : Fin 3) : ℚ :=
  if mass then (![![4,2,-1],![2,16,2],![-1,2,4]] i j : ℚ)/30
  else (![![7,-8,1],![-8,16,-8],![1,-8,7]] i j : ℚ)/3

private noncomputable def refShape (mass : Bool) (i : Fin 3) : ℝ → ℝ :=
  if mass then shape i else deriv (shape i)

private theorem ref_integral (mass : Bool) (i j : Fin 3) :
    (∫ t in (0 : ℝ)..1, refShape mass i t * refShape mass j t) = (referenceGram mass i j : ℝ) := by
  cases mass
  · rw [show refShape false = fun i => deriv (shape i) from rfl,integral_shape_deriv_mul]
    fin_cases i <;> fin_cases j <;> norm_num [referenceGram]
  · rw [show refShape true = shape from rfl,integral_shape_mul]
    fin_cases i <;> fin_cases j <;> norm_num [referenceGram]

private def widthQ (e : Fin 4) : ℚ := if e.val=0 ∨ e.val=3 then 1/8 else 3/8

private def localGram (mass : Bool) (i j : Fin 9) (e : Fin 4) : ℚ :=
  match localIndex i e, localIndex j e with
  | some k, some l => (if mass then widthQ e else (widthQ e)⁻¹)*referenceGram mass k l
  | _, _ => 0

private noncomputable def meshFun (mass : Bool) := if mass then basisV else basisD

private theorem on_cell (mass : Bool) (i : Fin 9) (e : Fin 4) {t : ℝ}
    (ht : t ∈ Ioo (cellStart e) (cellStart e+cellWidth e)) :
    meshFun mass i t = (if mass then (cellArc i e).val else (cellArc i e).slope) t := by
  cases mass <;> fin_cases e <;>
    norm_num [meshFun,basisV,basisD,meshArc,glueArc,cellStart,cellWidth] at ht ⊢ <;>
    rcases ht with ⟨hl,hr⟩ <;> (repeat' split) <;> first | rfl | linarith | intro h; linarith

private theorem rescale_integral (f : ℝ → ℝ) (s w : ℝ) (hw : w ≠ 0) :
    (∫ t in s..s+w, f ((t-s)/w)) = w*(∫ t in (0 : ℝ)..1, f t) := by
  have H := intervalIntegral.integral_comp_sub_right (a := s) (b := s+w) (fun z => f (z/w)) s
  simpa [intervalIntegral.integral_comp_div f hw,hw] using H

private noncomputable def onRef (mass : Bool) (i : Fin 9) (e : Fin 4) (t : ℝ) :=
  (localIndex i e).elim 0 (fun k => refShape mass k t)

private theorem cell_formula (mass : Bool) (i : Fin 9) (e : Fin 4) (t : ℝ) :
    (if mass then (cellArc i e).val else (cellArc i e).slope) t =
    (if mass then 1 else (cellWidth e)⁻¹)*onRef mass i e ((t-cellStart e)/cellWidth e) := by
  cases mass <;> simp only [Bool.false_eq_true,if_false,if_true,cellArc,cellPoly_selected,onRef]
  all_goals cases H : localIndex i e with
    | none => simp
    | some k =>
      change _ = _ * refShape _ k _
      have d (z : ℝ) : deriv (shape k) z = (basisPoly k).derivative.eval z :=
        ((basisPoly k).hasDerivAt z).deriv
      simp [refShape,shape,one_div,mul_comm] at d ⊢
      all_goals rw [d]; ring

private theorem mesh_cell_integral (mass : Bool) (i j : Fin 9) (e : Fin 4) :
    (∫ t in cellStart e..cellStart e+cellWidth e, meshFun mass i t*meshFun mass j t) =
      (localGram mass i j e : ℝ) := by
  have hw : 0 < cellWidth e := by fin_cases e <;> norm_num [cellWidth]
  have hw' : (widthQ e : ℝ) = cellWidth e := by fin_cases e <;> norm_num [widthQ,cellWidth]
  let c : ℝ := if mass then 1 else (cellWidth e)⁻¹
  let f := fun t => onRef mass i e t * onRef mass j e t
  trans ∫ t in cellStart e..cellStart e+cellWidth e, c^2*f ((t-cellStart e)/cellWidth e)
  · apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_lt (lt_add_of_pos_right _ hw)]
    intro t ht
    dsimp only [f,c]
    rw [on_cell mass i e ht,on_cell mass j e ht,cell_formula,cell_formula]
    ring
  rw [intervalIntegral.integral_const_mul,rescale_integral f _ _ hw.ne']
  dsimp only [f,onRef,localGram]
  cases hi : localIndex i e <;> cases hj : localIndex j e <;>
    simp only [Option.elim,zero_mul,mul_zero,intervalIntegral.integral_zero,Rat.cast_zero]
  rw [ref_integral]
  cases mass <;> simp [c,hw']
  field_simp

private theorem split_mesh {f : ℝ → ℝ} (hf : IntegrableOn f (sideInterval 1)) :
    (∫ t in sideInterval 1, f t) = ∑ e : Fin 4, ∫ t in cellStart e..cellStart e+cellWidth e, f t := by
  have H : IntervalIntegrable f volume (-(1/2)) (1/2) := by
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : -(1/2 : ℝ) ≤ 1/2),
      IntegrableOn,← restrict_Ioo_eq_restrict_Ioc]
  have sub {a b : ℝ} (hl : -(1/2) ≤ a) (hm : a ≤ b) (hr : b ≤ 1/2) :
      IntervalIntegrable f volume a b := by
    apply H.mono_set
    rw [uIcc_of_le hm,uIcc_of_le (by norm_num : -(1/2 : ℝ) ≤ 1/2)]
    exact Icc_subset_Icc hl hr
  rw [side_integral 1 zero_le_one]
  norm_num [Fin.sum_univ_four,cellStart,cellWidth]
  repeat' rw [intervalIntegral.integral_add_adjacent_intervals
    (sub (by norm_num) (by norm_num) (by norm_num)) (sub (by norm_num) (by norm_num) (by norm_num))]

private theorem meshGram_assembled (mass : Bool) (i j : Fin 9) :
    meshGram (meshFun mass) i j = (assembled mass i j : ℝ)/(if mass then 720 else 9) := by
  have h (k : Fin 9) : MemLp (meshFun mass k) 2 (volume.restrict (sideInterval 1)) := by
    cases mass
    · exact (meshArc k).slopeSq
    · exact arc_mem (meshArc k)
  rw [meshGram,split_mesh (f := fun t => meshFun mass i t*meshFun mass j t) ((h i).integrable_mul (h j))]
  simp_rw [mesh_cell_integral]
  have table : ∀ (m : Bool) (x y : Fin 9), (∑ e : Fin 4, localGram m x y e) =
      (assembled m x y : ℚ)/(if m then 720 else 9) := by decide +kernel
  have H := congrArg (fun q : ℚ => (q : ℝ)) (table mass i j)
  cases mass <;> push_cast at H <;> exact H

theorem mass_gram (i j : Fin 9) :
    meshGram basisV i j = (assembled true i j : ℝ)/720 := meshGram_assembled true i j

theorem stiffness_gram (i j : Fin 9) :
    meshGram basisD i j = (assembled false i j : ℝ)/9 := meshGram_assembled false i j

end DiracRectangle

namespace DiracRectangle

open Set

/-- All squared-frequency bounds certified by the strict line sign, with
zero included so the supremum also works for negative parameters. -/
def lineSet (p : ℝ) : Set ℝ := insert 0 {t | ∃ x : ℝ, 0 < x ∧ x < Real.pi ∧
  0 < x*Real.cos x+p*Real.sin x ∧ t = 2*x^2}

def highSet (p : ℝ) : Set ℝ := insert 0 {t | ∃ x y : ℝ, 0 ≤ x ∧ x < Real.pi/2 ∧
  0 ≤ p*Real.cos x-2*x*Real.sin x ∧ 0 < y ∧ y < Real.pi ∧
  0 < 2*y*Real.cos y+p*Real.sin y ∧ t = (2*x)^2+(2*y)^2}

noncomputable def lineBound (p : ℝ) := sSup (lineSet p)
noncomputable def highBound (p : ℝ) := sSup (highSet p)

private theorem lineSet_bounded (p : ℝ) : BddAbove (lineSet p) := by
  refine ⟨2*Real.pi^2,?_⟩
  rintro t (rfl | ⟨x,hx,hπ,_,rfl⟩)
  · positivity
  · gcongr

private theorem highSet_bounded (p : ℝ) : BddAbove (highSet p) := by
  refine ⟨Real.pi^2+(2*Real.pi)^2,?_⟩
  rintro t (rfl | ⟨x,y,hx,hπ,_,hy,hyπ,_,rfl⟩)
  · positivity
  · gcongr; linarith

theorem concrete_frequencies : FrequencyBounds lineBound highBound := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p q hpq
    apply csSup_le_csSup (lineSet_bounded q) ⟨0,Or.inl rfl⟩
    rintro t (rfl | ⟨x,hx,hπ,hs,rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨x,hx,hπ,hs.trans_le (by gcongr; exact (Real.sin_pos_of_pos_of_lt_pi hx hπ).le),rfl⟩
  · intro p q hpq
    apply csSup_le_csSup (highSet_bounded q) ⟨0,Or.inl rfl⟩
    rintro t (rfl | ⟨x,y,hx,hπ,hs,hy,hyπ,ht,rfl⟩)
    · exact Or.inl rfl
    · have hcos := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hπ⟩).le
      exact Or.inr ⟨x,y,hx,hπ,hs.trans (by gcongr),hy,hyπ,
        ht.trans_le (by gcongr; exact (Real.sin_pos_of_pos_of_lt_pi hy hyπ).le),rfl⟩
  · intro p x _ hx hπ hs
    exact le_csSup (lineSet_bounded p) (Or.inr ⟨x,hx,hπ,hs,rfl⟩)
  · intro p x y _ hx hπ hs hy hyπ ht
    exact le_csSup (highSet_bounded p) (Or.inr ⟨x,y,hx,hπ,hs,hy,hyπ,ht,rfl⟩)

theorem frequency_sup_energy {S : Set ℝ} (h₀ : 0 ∈ S) {N A : ℝ} (hN : 0 ≤ N)
    (h : ∀ t ∈ S, t*N ≤ A) : sSup S*N ≤ A := by
  rcases hN.eq_or_lt with rfl | hN
  · simpa using h 0 h₀
  · apply (le_div_iff₀ hN).mp
    exact csSup_le ⟨0,h₀⟩ fun t ht => (le_div_iff₀ hN).mpr (h t ht)

theorem lineBound_energy {p N A : ℝ} (hN : 0 ≤ N) (hA : 0 ≤ A)
    (h : ∀ x : ℝ, 0 < x → x < Real.pi → 0 < x*Real.cos x+p*Real.sin x → 2*x^2*N ≤ A) :
    lineBound p*N ≤ A := by
  apply frequency_sup_energy (S := lineSet p) (Or.inl rfl) hN
  rintro t (rfl | ⟨x,hx,hπ,hs,rfl⟩)
  · simpa using hA
  · exact h x hx hπ hs

theorem highBound_energy {p N A : ℝ} (hN : 0 ≤ N) (hA : 0 ≤ A)
    (h : ∀ x y : ℝ, 0 ≤ x → x < Real.pi/2 → 0 ≤ p*Real.cos x-2*x*Real.sin x →
      0 < y → y < Real.pi → 0 < 2*y*Real.cos y+p*Real.sin y → ((2*x)^2+(2*y)^2)*N ≤ A) :
    highBound p*N ≤ A := by
  apply frequency_sup_energy (S := highSet p) (Or.inl rfl) hN
  rintro t (rfl | ⟨x,y,hx,hπ,hs,hy,hyπ,ht,rfl⟩)
  · simpa using hA
  · exact h x y hx hπ hs hy hyπ ht

end DiracRectangle

namespace DiracRectangle

open Set MeasureTheory OMA.S_arxiv_2103_08881

noncomputable def fieldMass (a b : ℝ) (u : SpinorField) :=
  ∫ z, normSq (u z) ∂rectangleMeasure a b

noncomputable def sideMass (s : Bool) (a b : ℝ) (u d : SpinorField) :=
  ∫ z, axisFlux s (u z) (d z) ∂rectangleMeasure a b

noncomputable def greenDensity (x y : Spinor) :=
  2*(Complex.I*(x.2*star y.2-x.1*star y.1)).re

def GreenCancellation (a b : ℝ) : Prop :=
  ∀ u x y : SpinorField, IsDiracDomain a b u x y →
    (∫ z, greenDensity (x z) (y z) ∂rectangleMeasure a b) = 0

theorem fieldMass_nonneg (a b : ℝ) (u : SpinorField) : 0 ≤ fieldMass a b u :=
  integral_nonneg (fun _ => add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

theorem normSq_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → Spinor} (hu : MemLp u 2 μ) : Integrable (fun z => normSq (u z)) μ := by
  have H := integrable_finsetSum (f := fun j z => boundaryCoord j (u z)^2)
    Finset.univ (fun j _ => ((boundaryCoord j).comp_memLp' hu).integrable_sq)
  simp only [coord_squares] at H
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)) _).mp H

theorem green_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {x y : α → Spinor} (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) :
    Integrable (fun z => greenDensity (x z) (y z)) μ := by
  have prodI (L : Spinor →L[ℝ] ℂ) : Integrable (fun z => L (x z)*star (L (y z))) μ :=
    (L.comp_memLp' hx).integrable_mul (L.comp_memLp' hy).star
  have H := (prodI (ContinuousLinearMap.snd ℝ ℂ ℂ)).sub (prodI (ContinuousLinearMap.fst ℝ ℂ ℂ))
  exact (Complex.reCLM.integrable_comp (H.const_mul Complex.I)).const_mul 2

theorem integrated_energy {a b : ℝ} (m : ℝ) {u x y : SpinorField} (h : IsDiracDomain a b u x y) :
    (∫ z, normSq (dirac m (u z) (x z) (y z)) ∂rectangleMeasure a b) =
      m^2*fieldMass a b u + fieldMass a b x + fieldMass a b y +
      (∫ z, greenDensity (x z) (y z) ∂rectangleMeasure a b) +
      m*(sideMass true a b u x + sideMass false a b u y) := by
  let μ := rectangleMeasure a b
  let M := fun z => m^2*normSq (u z)
  let X := fun z => normSq (x z)
  let Y := fun z => normSq (y z)
  let C := fun z => greenDensity (x z) (y z)
  let P := fun z => axisFlux true (u z) (x z)
  let T := fun z => axisFlux false (u z) (y z)
  have he (z) : normSq (dirac m (u z) (x z) (y z)) =
      (M+X+Y+C+m • (P+T)) z := by
    rw [dirac_energy_density]
    simp only [M,X,Y,C,P,T,greenDensity,axisFlux_x,axisFlux_y,fluxX,fluxY,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hM : Integrable M μ := (normSq_integrable h.1).const_mul _
  have hX : Integrable X μ := normSq_integrable h.2.1
  have hY : Integrable Y μ := normSq_integrable h.2.2.1
  have hC : Integrable C μ := green_integrable h.2.1 h.2.2.1
  have hP : Integrable P μ := axisFlux_integrable h.1 h.2.1 _
  have hT : Integrable T μ := axisFlux_integrable h.1 h.2.2.1 _
  simp_rw [he]
  rw [integral_add' (((hM.add hX).add hY).add hC) ((hP.add hT).smul m),
    integral_add' ((hM.add hX).add hY) hC,integral_add' (hM.add hX) hY,
    integral_add' hM hX]
  simp only [Pi.smul_apply,integral_smul]
  rw [integral_add' hP hT]
  simp only [M,integral_const_mul,smul_eq_mul]
  rfl

theorem boundary_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {u x y : SpinorField}
    (h : IsDiracDomain a b u x y) :
    0 ≤ sideMass true a b u x ∧ 0 ≤ sideMass false a b u y := by
  simpa only [sideMass,axisFlux_x,axisFlux_y] using boundary_mass_nonneg ha hb h

private theorem scale_line_bound {s p N A : ℝ} (hs : 0 < s) (hN : 0 ≤ N) (hA : 0 ≤ A)
    (h : ∀ k : ℝ, 0 < k → k*s < Real.pi →
      0 < k*Real.cos (k*s)+p*Real.sin (k*s) → k^2*N ≤ A) :
    lineBound (p*s)*N ≤ 2*s^2*A := by
  apply lineBound_energy hN (by positivity)
  intro x hx hπ hr
  have he : x/s*s=x := div_mul_cancel₀ _ hs.ne'
  have H := h (x/s) (div_pos hx hs) (by rwa [he]) (by
    rw [he]
    rw [show x/s*Real.cos x+p*Real.sin x = (x*Real.cos x+p*s*Real.sin x)/s by field_simp]
    exact div_pos hr hs)
  have H' := mul_le_mul_of_nonneg_right H (sq_nonneg s)
  field_simp at H'
  linarith only [H']

theorem directional_bounds {a b m : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 ≤ m)
    {u x y : SpinorField} (h : IsDiracDomain a b u x y) :
    lineBound (m*a)*fieldMass a b u ≤ 2*a^2*(fieldMass a b x+m*sideMass true a b u x) ∧
    lineBound (m*b)*fieldMass a b u ≤ 2*b^2*(fieldMass a b y+m*sideMass false a b u y) := by
  obtain ⟨hP,hT⟩ := boundary_pos ha.le hb.le h
  constructor
  · apply scale_line_bound ha (fieldMass_nonneg ..) (add_nonneg (fieldMass_nonneg ..) (mul_nonneg hm hP))
    intro k hk hπ hs
    simpa only [sideMass,axisFlux_x,fieldMass] using directional_x ha.le hb.le hk hπ hs h
  · apply scale_line_bound hb (fieldMass_nonneg ..) (add_nonneg (fieldMass_nonneg ..) (mul_nonneg hm hT))
    intro k hk hπ hs
    simpa only [sideMass,axisFlux_y,fieldMass] using directional_y hb.le hk hπ hs h

theorem rectangle_lower {a b m : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 ≤ m)
    (hG : GreenCancellation a b) :
    m^2+(lineBound (m*a)/a^2+lineBound (m*b)/b^2)/2 ≤ lowestEigenvalueSq m a b := by
  apply le_csInf (rayleigh_nonempty m ha hb)
  rintro r ⟨u,x,y,h,hn,rfl⟩
  apply (le_div_iff₀ hn).mpr
  rw [integrated_energy m h,hG _ _ _ h,add_zero]
  change _*fieldMass a b u ≤ _
  obtain ⟨h₁,h₂⟩ := directional_bounds ha hb hm h
  have hl (s d N A : ℝ) (hs : 0 < s) (H : d*N ≤ 2*s^2*A) : d/s^2*N ≤ 2*A := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hs)]
    linarith only [H]
  linarith only [hl _ _ _ _ ha h₁,hl _ _ _ _ hb h₂]

theorem far_comparison {a m : ℝ} (ha : 8/5 ≤ a) (ha' : a ≤ 3) (hm : 0 ≤ m)
    (hG : GreenCancellation a a⁻¹) (hT : TrialBounds m (lowestEigenvalueSq m 1 1-m^2)) :
    lowestEigenvalueSq m 1 1 ≤ lowestEigenvalueSq m a a⁻¹ := by
  have hp : 0 < a := by linarith
  have H := rectangle_lower hp (inv_pos.mpr hp) hm hG
  have F := far_certificate concrete_frequencies hT hm ha ha'
  simp only [← div_eq_mul_inv,inv_pow,div_inv_eq_mul,mul_comm (lineBound (m/a))] at H
  linarith only [H,F]

theorem lineBound_zero_penalty {p : ℝ} (hp : 0 ≤ p) : 2*(Real.pi/2)^2 ≤ lineBound p := by
  let s := Ioo 0 (Real.pi/2)
  have hpi : 0 < Real.pi/2 := by positivity
  have hc : Real.pi/2 ∈ closure s := by
    rw [show s = Ioo 0 (Real.pi/2) from rfl,closure_Ioo hpi.ne]
    exact ⟨hpi.le,le_rfl⟩
  apply ContinuousWithinAt.closure_le (f := fun x => 2*x^2) (g := fun _ => lineBound p) hc
    (by fun_prop) continuousWithinAt_const
  intro x hx
  obtain ⟨hx₀,hx₁⟩ := hx
  have hπ : x < Real.pi := by linarith
  apply concrete_frequencies.line hp hx₀ hπ
  exact add_pos_of_pos_of_nonneg (mul_pos hx₀ (Real.cos_pos_of_mem_Ioo ⟨by linarith,hx₁⟩))
    (mul_nonneg hp (Real.sin_pos_of_pos_of_lt_pi hx₀ hπ).le)

theorem elongated_comparison {a m : ℝ} (ha : 3 ≤ a) (hm : 0 ≤ m)
    (hG : GreenCancellation a a⁻¹) : lowestEigenvalueSq m 1 1 ≤ lowestEigenvalueSq m a a⁻¹ := by
  have hp : 0 < a := by linarith
  have H := rectangle_lower hp (inv_pos.mpr hp) hm hG
  have h₁ := div_le_div_of_nonneg_right (lineBound_zero_penalty (mul_nonneg hm hp.le)) (sq_nonneg a)
  have h₂ := div_le_div_of_nonneg_right (lineBound_zero_penalty (mul_nonneg hm (inv_pos.mpr hp).le)) (sq_nonneg a⁻¹)
  have e := elongated_bound ha
  have he : 2*(Real.pi/2)^2/a^2+2*(Real.pi/2)^2/a⁻¹^2 = 2*((a^2+a⁻¹^2)*(Real.pi/2)^2) := by
    field_simp; ring
  linarith only [lowest_le_witness (cosine_rayleigh m),h₁,h₂,H,e,he]

private theorem continuous_line_flux {a : ℝ} (ha : 0 < a) (s : Bool)
    {g d : ℝ → Spinor} (hg : Continuous g)
    (ht : HasLineTraces a g d (axisLower s) (-axisLower s))
    (hu : MemLp g 2 (volume.restrict (sideInterval a)))
    (hd : MemLp d 2 (volume.restrict (sideInterval a))) :
    (∫ t in sideInterval a, axisFlux s (g t) (d t)) =
      normSq (g (-(a/2))) + normSq (g (a/2)) := by
  obtain ⟨v,_,he,_,hF⟩ := line_boundary_mass ha.le s ht hu hd
  have hab : -(a/2) < a/2 := by linarith
  change g =ᵐ[volume.restrict (Ioo (-(a/2)) (a/2))] _ at he
  rw [restrict_Ioo_eq_restrict_Icc] at he
  have hc := intervalIntegral.continuousOn_primitive_interval' ht.1 left_mem_uIcc
  rw [uIcc_of_le hab.le] at hc
  have E := Measure.eqOn_Icc_of_ae_eq volume hab.ne he hg.continuousOn (continuousOn_const.add hc)
  have hl := E (left_mem_Icc.mpr hab.le)
  have hr := E (right_mem_Icc.mpr hab.le)
  simpa only [hl,hr,intervalIntegral.integral_same,add_zero] using hF

theorem continuous_sideMass {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u x y : SpinorField}
    (h : IsDiracDomain a b u x y) (hu : Continuous u) :
    sideMass true a b u x = (∫ t in sideInterval b, normSq (u (-(a/2),t))+normSq (u (a/2,t))) ∧
    sideMass false a b u y = (∫ t in sideInterval a, normSq (u (t,-(b/2)))+normSq (u (t,b/2))) := by
  have X := axisFlux_integrable h.1 h.2.1 true
  have Y := axisFlux_integrable h.1 h.2.2.1 false
  rw [rectangle_prod] at X Y
  simp only [sideMass,rectangle_prod]
  rw [integral_prod_symm _ X,integral_prod _ Y]
  constructor
  · apply integral_congr_ae
    filter_upwards [h.2.2.2.1,(memLp_slices h.1).2,(memLp_slices h.2.1).2] with t ht hu' hd
    exact continuous_line_flux ha true (hu.comp (continuous_id.prodMk continuous_const))
      (by simpa [axisLower] using ht) hu' hd
  · apply integral_congr_ae
    filter_upwards [h.2.2.2.2,(memLp_slices h.1).1,(memLp_slices h.2.2.1).1] with t ht hu' hd
    exact continuous_line_flux hb false (hu.comp (continuous_const.prodMk continuous_id))
      (by simpa [axisLower] using ht) hu' hd

end DiracRectangle

namespace DiracRectangle

open Set MeasureTheory OMA.S_arxiv_2103_08881

noncomputable def unitJet (a b : ℝ) (j : Jets) : Jets :=
  (unitPull a b j.1,fun z => a • unitPull a b j.2.1 z,fun z => b • unitPull a b j.2.2 z)

theorem unitJet_inverse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j : Jets) :
    unitJet a⁻¹ b⁻¹ (unitJet a b j) = j := by
  have move (s t c : ℝ) (u : SpinorField) (z) :
      unitPull s t (fun w => c • u w) z = c • unitPull s t u z := smul_comm _ _ _
  have he (f : SpinorField) (z) := congrFun (unitPull_inverse ha hb f) z
  apply Prod.ext
  · exact unitPull_inverse ha hb _
  · apply Prod.ext <;> funext z <;> simp [unitJet,move,smul_smul,ha.ne',hb.ne',he]

theorem unitJet_lift {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j : squareSpace) :
    ∃ (q : Jets), IsDiracDomain a b q.1 q.2.1 q.2.2 ∧ unitJet a b q = j.val := by
  have hr : IsDiracDomain (a⁻¹*a) (b⁻¹*b) j.val.1 j.val.2.1 j.val.2.2 := by
    rw [inv_mul_cancel₀ ha.ne',inv_mul_cancel₀ hb.ne']
    exact j.property
  have h := domain_smul (domain_dilate (inv_pos.mpr ha) (inv_pos.mpr hb) hr) (Real.sqrt (a⁻¹*b⁻¹))
  refine ⟨unitJet a⁻¹ b⁻¹ j.val,?_,?_⟩
  · change IsDiracDomain a b (fun z => Real.sqrt (a⁻¹*b⁻¹) • dilate a⁻¹ b⁻¹ j.val.1 z) _ _
    simpa only [unitJet,unitPull,smul_comm (Real.sqrt (a⁻¹*b⁻¹))] using h
  · simpa only [inv_inv] using unitJet_inverse (inv_pos.mpr ha) (inv_pos.mpr hb) j.val

theorem axisFlux_smul (s : Bool) (c d : ℝ) (u v : Spinor) :
    axisFlux s (c • u) (d • v) = (c*d)*axisFlux s u v := by
  unfold axisFlux
  simp only [map_smul]
  generalize axisPhase s u = U
  generalize axisPhase s v = V
  change -2*(star ((d : ℂ)*V.1)*((c : ℂ)*U.2)+star ((c : ℂ)*U.1)*((d : ℂ)*V.2)).re = _
  simp [fluxY,Complex.mul_re,Complex.mul_im]; ring

theorem pull_sideMass (s : Bool) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (u v : SpinorField) (c : ℝ) :
    sideMass s 1 1 (unitPull a b u) (fun z => c • unitPull a b v z) = c*sideMass s a b u v := by
  simp only [sideMass,unitPull,smul_smul,axisFlux_smul,integral_const_mul,
    dilate,integral_dilate 1 1 ha hb (fun z => axisFlux s (u z) (v z)),mul_one]
  rw [show Real.sqrt (a*b)*(c*Real.sqrt (a*b)) = c*(a*b) by
    nlinarith only [congrArg (fun r : ℝ => c*r) (Real.sq_sqrt (mul_pos ha hb).le)]]
  field_simp

theorem pull_derivMass {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (v : SpinorField) (c : ℝ) :
    fieldMass 1 1 (fun z => c • unitPull a b v z) = c^2*fieldMass a b v := by
  simp only [fieldMass,normSq_smul,integral_const_mul,unitPull_norm ha hb]

noncomputable def modelNumerator (m a b : ℝ) (j : Jets) :=
  m^2*fieldMass 1 1 j.1 + fieldMass 1 1 j.2.1/a^2 + fieldMass 1 1 j.2.2/b^2 +
    m*(sideMass true 1 1 j.1 j.2.1/a + sideMass false 1 1 j.1 j.2.2/b)

theorem pull_model {m a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hG : GreenCancellation a b)
    {j : Jets} (h : IsDiracDomain a b j.1 j.2.1 j.2.2) :
    (∫ z, normSq (dirac m (j.1 z) (j.2.1 z) (j.2.2 z)) ∂rectangleMeasure a b) =
      modelNumerator m a b (unitJet a b j) := by
  rw [integrated_energy m h,hG _ _ _ h,add_zero]
  have hN : fieldMass 1 1 (unitPull a b j.1) = fieldMass a b j.1 := unitPull_norm ha hb _
  simp only [modelNumerator,unitJet,pull_derivMass ha hb,pull_sideMass _ ha hb,hN]
  field_simp

theorem rayleigh_square_model {m a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hG : GreenCancellation a b) :
    rayleighSet m a b = {r | ∃ j : squareSpace, 0 < fieldMass 1 1 j.val.1 ∧
      r = modelNumerator m a b j.val / fieldMass 1 1 j.val.1} := by
  ext r
  constructor
  · rintro ⟨u,x,y,h,hn,rfl⟩
    let j : Jets := (u,x,y)
    have hM : fieldMass 1 1 (unitJet a b j).1 = fieldMass a b u := unitPull_norm ha hb u
    refine ⟨⟨unitJet a b j,domain_unitPull ha hb h⟩,hM.symm ▸ hn,?_⟩
    change _ = modelNumerator m a b (unitJet a b j) / fieldMass 1 1 (unitJet a b j).1
    rw [hM,← pull_model (j := j) ha hb hG h]
    rfl
  · rintro ⟨j,hn,rfl⟩
    obtain ⟨q,hq,hj⟩ := unitJet_lift ha hb j
    have hM : fieldMass 1 1 j.val.1 = fieldMass a b q.1 := hj ▸ unitPull_norm ha hb q.1
    refine ⟨q.1,q.2.1,q.2.2,hq,show 0 < fieldMass a b q.1 by rwa [← hM],?_⟩
    rw [pull_model ha hb hG hq,hj,hM]
    rfl

theorem lowest_side_mono {m a b c : ℝ} (hm : 0 ≤ m) (ha : 0 < a) (hb : 0 < b) (hbc : b ≤ c)
    (hG : GreenCancellation a b) (hG' : GreenCancellation a c) :
    lowestEigenvalueSq m a c ≤ lowestEigenvalueSq m a b := by
  have hc := hb.trans_le hbc
  apply le_csInf (rayleigh_nonempty m ha hb)
  intro r hr
  rw [rayleigh_square_model ha hb hG] at hr
  obtain ⟨j,hN,rfl⟩ := hr
  have hw : modelNumerator m a c j.val / fieldMass 1 1 j.val.1 ∈ rayleighSet m a c := by
    rw [rayleigh_square_model ha hc hG']
    exact ⟨j,hN,rfl⟩
  apply (lowest_le_witness hw).trans
  apply div_le_div_of_nonneg_right _ hN.le
  have hY := fieldMass_nonneg 1 1 j.val.2.2
  have hT := (boundary_pos zero_le_one zero_le_one j.property).2
  unfold modelNumerator
  gcongr

theorem area_implies_perimeter {m : ℝ} (hm : 0 ≤ m)
    (green : ∀ a b : ℝ, 0 < a → 0 < b → GreenCancellation a b)
    (area : ∀ a : ℝ, 0 < a → lowestEigenvalueSq m 1 1 ≤ lowestEigenvalueSq m a a⁻¹) :
    ∀ a : ℝ, 0 < a → a < 2 → lowestEigenvalueSq m 1 1 ≤ lowestEigenvalueSq m a (2-a) := by
  intro a ha ha'
  have hb : 0 < 2-a := by linarith
  exact (area a ha).trans (lowest_side_mono hm ha hb (perimeter_side ha)
    (green _ _ ha hb) (green _ _ ha (inv_pos.mpr ha)))

/-- Global reduction to the near-square area comparison. -/
theorem assemble_rectangle_comparisons
    (green : ∀ a b : ℝ, 0 < a → 0 < b → GreenCancellation a b)
    (trials : ∀ m : ℝ, 0 ≤ m → TrialBounds m (lowestEigenvalueSq m 1 1 - m^2))
    (near : ∀ m a : ℝ, 0 ≤ m → 1 < a → a < 8/5 →
      lowestEigenvalueSq m 1 1 ≤ lowestEigenvalueSq m a a⁻¹) :
    ∀ m : ℝ, 0 ≤ m →
      (∀ a : ℝ, 0 < a → lowestEigenvalueSq m 1 1 ≤ lowestEigenvalueSq m a a⁻¹) ∧
      (∀ a : ℝ, 0 < a → a < 2 → lowestEigenvalueSq m 1 1 ≤ lowestEigenvalueSq m a (2-a)) := by
  intro m hm
  have large (a : ℝ) (ha : 1 ≤ a) : lowestEigenvalueSq m 1 1 ≤ lowestEigenvalueSq m a a⁻¹ := by
    rcases ha.eq_or_lt with rfl | ha
    · simp
    have hp : 0 < a := by linarith
    have hG := green a a⁻¹ hp (inv_pos.mpr hp)
    rcases lt_or_ge a (8/5) with h | h
    · exact near m a hm ha h
    rcases le_or_gt a 3 with h' | h'
    · exact far_comparison h h' hm hG (trials m hm)
    · exact elongated_comparison h'.le hm hG
  have area (a : ℝ) (ha : 0 < a) : lowestEigenvalueSq m 1 1 ≤ lowestEigenvalueSq m a a⁻¹ := by
    rcases le_or_gt 1 a with h | h
    · exact large a h
    · rw [lowest_swap m ha.le (inv_nonneg.mpr ha.le)]
      simpa only [inv_inv] using large a⁻¹ ((one_le_inv₀ ha).2 h.le)
  exact ⟨area,area_implies_perimeter hm green area⟩

end DiracRectangle

namespace DiracRectangle

open Set MeasureTheory OMA.S_arxiv_2103_08881

noncomputable def boundaryCurrent (u v : Spinor) := (star u.2*v.2-star u.1*v.1).im

private theorem current_deriv {f g : ℝ → Spinor} {df dg : Spinor} {t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s => boundaryCurrent (f s) (g s))
      (boundaryCurrent df (g t)+boundaryCurrent (f t) dg) t := by
  let derivCoord (L : Spinor →L[ℝ] ℂ) := ((L.hasFDerivAt.comp_hasDerivAt t hf).star.mul
    (L.hasFDerivAt.comp_hasDerivAt t hg))
  have H := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
    ((derivCoord (ContinuousLinearMap.snd ℝ ℂ ℂ)).sub (derivCoord (ContinuousLinearMap.fst ℝ ℂ ℂ)))
  apply H.congr_deriv
  simp [boundaryCurrent,Complex.mul_im]; ring

private theorem current_edge {k : ℂ} (hk : star k*k = 1) {f : ℝ → Spinor} {v : Spinor} {a t : ℝ}
    (ht : t ∈ sideInterval a) (h : ∀ z ∈ sideInterval a, (f z).2 = k*(f z).1)
    (hd : HasDerivAt f v t) : boundaryCurrent (f t) v = 0 := by
  have H := ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hd).const_mul k
  have he : (fun z => (f z).2) =ᶠ[nhds t] (fun z => k*(f z).1) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz using h z hz
  have hv : v.2 = k*v.1 := ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hd).unique
    (H.congr_of_eventuallyEq he)
  simp only [boundaryCurrent,h t ht,hv,star_mul']
  rw [show star k * star (f t).1 * (k*v.1) = (star k*k)*(star (f t).1*v.1) by ring,hk]
  simp

private theorem current_diff (x y : Spinor) :
    boundaryCurrent x y - boundaryCurrent y x = greenDensity x y := by
  simp [boundaryCurrent,greenDensity,Complex.mul_re,Complex.mul_im]; ring

private theorem rectangle_integrable_cont {a b : ℝ} {f : ℝ × ℝ → ℝ} (hc : Continuous f) :
    Integrable f (rectangleMeasure a b) := by
  apply (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

/-- Green cancellation for classical jets with commuting mixed derivatives and
the four prescribed boundary values. The tangential conditions are derived by
differentiating along each open side. -/
theorem smooth_green {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {u x y w : SpinorField}
    (hu : Continuous u) (hx : Continuous x) (hy : Continuous y) (hw : Continuous w)
    (hux : ∀ s t, HasDerivAt (fun z => u (z,t)) (x (s,t)) s)
    (huy : ∀ s t, HasDerivAt (fun z => u (s,z)) (y (s,t)) t)
    (hyx : ∀ s t, HasDerivAt (fun z => y (z,t)) (w (s,t)) s)
    (hxy : ∀ s t, HasDerivAt (fun z => x (s,z)) (w (s,t)) t)
    (hl : ∀ t ∈ sideInterval b, (u (-(a/2),t)).2 = -Complex.I*(u (-(a/2),t)).1)
    (hr : ∀ t ∈ sideInterval b, (u (a/2,t)).2 = Complex.I*(u (a/2,t)).1)
    (hd : ∀ s ∈ sideInterval a, (u (s,-(b/2))).2 = 1*(u (s,-(b/2))).1)
    (ht : ∀ s ∈ sideInterval a, (u (s,b/2)).2 = -1*(u (s,b/2)).1) :
    (∫ z, greenDensity (x z) (y z) ∂rectangleMeasure a b) = 0 := by
  let A := fun z => boundaryCurrent (x z) (y z)+boundaryCurrent (u z) (w z)
  let B := fun z => boundaryCurrent (y z) (x z)+boundaryCurrent (u z) (w z)
  have cc {f g : SpinorField} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun z => boundaryCurrent (f z) (g z)) :=
    Complex.continuous_im.comp ((hf.snd.star.mul hg.snd).sub (hf.fst.star.mul hg.fst))
  have cA : Continuous A := (cc hx hy).add (cc hu hw)
  have cB : Continuous B := (cc hy hx).add (cc hu hw)
  have hA := rectangle_integrable_cont (a := a) (b := b) cA
  have hB := rectangle_integrable_cont (a := a) (b := b) cB
  have he (z) : greenDensity (x z) (y z) = A z-B z := by
    simp [A,B,← current_diff]
  simp_rw [he]
  rw [integral_sub hA hB, rectangle_prod] at *
  rw [integral_prod_symm _ hA, integral_prod _ hB]
  have h₁ : ∀ᵐ t ∂volume.restrict (sideInterval b), (∫ s in sideInterval a, A (s,t)) = 0 := by
    filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet (sideInterval b) from measurableSet_Ioo)] with t hmem
    rw [side_integral a ha,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => current_deriv (hux z t) (hyx z t)) ((cA.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
    rw [current_edge (k := Complex.I) (by simp) hmem hr (huy _ _),
      current_edge (k := -Complex.I) (by simp) hmem hl (huy _ _), sub_zero]
  have h₂ : ∀ᵐ s ∂volume.restrict (sideInterval a), (∫ t in sideInterval b, B (s,t)) = 0 := by
    filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet (sideInterval a) from measurableSet_Ioo)] with s hmem
    rw [side_integral b hb,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => current_deriv (huy s z) (hxy s z)) ((cB.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
    rw [current_edge (k := -1) (by simp) hmem ht (hux _ _),
      current_edge (k := 1) (by simp) hmem hd (hux _ _), sub_zero]
  rw [integral_congr_ae (g := fun _ => 0) h₁,integral_congr_ae (g := fun _ => 0) h₂]
  simp

noncomputable def traceDefect (k : ℂ) (z : Spinor) := z.2-k*z.1

theorem corner_coercivity {k l : ℂ} (hl : ‖l‖ = 1) (hkl : 1 ≤ ‖k-l‖) (z : Spinor) :
    ‖z‖^2 ≤ 8*(‖traceDefect k z‖^2 + ‖traceDefect l z‖^2) := by
  let K := ‖traceDefect k z‖
  let L := ‖traceDefect l z‖
  have he : (k-l)*z.1 = traceDefect l z-traceDefect k z := by unfold traceDefect; ring
  have h₁ : ‖z.1‖ ≤ L+K := by
    calc
      _ ≤ ‖k-l‖*‖z.1‖ := le_mul_of_one_le_left (norm_nonneg _) hkl
      _ = ‖traceDefect l z-traceDefect k z‖ := by rw [← norm_mul,he]
      _ ≤ _ := norm_sub_le _ _
  have h₂ : ‖z.2‖ ≤ L+‖z.1‖ := by
    calc
      _ = ‖traceDefect l z+l*z.1‖ := by simp [traceDefect]
      _ ≤ L+‖l*z.1‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul,hl,one_mul]
  have h : ‖z‖ ≤ 2*(K+L) := by
    rw [Prod.norm_def,max_le_iff]
    constructor <;> linarith only [h₁,h₂,show 0 ≤ K from norm_nonneg _,show 0 ≤ L from norm_nonneg _]
  have hs := mul_self_le_mul_self (norm_nonneg _) h
  change _ ≤ 8*(K^2+L^2)
  nlinarith only [hs,sq_nonneg (K-L)]

theorem primitive_norm_sq {a b : ℝ} (hab : a < b) (d : ℝ → Spinor)
    (hd : IntervalIntegrable d volume a b)
    (hd₂ : IntervalIntegrable (fun z => ‖d z‖^2) volume a b) :
    ‖∫ z in a..b, d z‖^2 ≤ (b-a)*(∫ z in a..b, ‖d z‖^2) := by
  let B := ∫ z in a..b, ‖d z‖
  let r := b-a
  let q := B/r
  have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := d) hab.le
  have hsq := mul_self_le_mul_self (norm_nonneg _) hn
  have hn' := hd.norm
  have H := intervalIntegral.integral_nonneg (μ := volume) hab.le
    (f := fun z => ‖d z‖^2-2*q*‖d z‖+q^2) (fun z _ => by nlinarith only [sq_nonneg (‖d z‖-q)])
  rw [intervalIntegral.integral_add (hd₂.sub (hn'.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hd₂ (hn'.const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul] at H
  change 0 ≤ _ - 2*q*B+r*q^2 at H
  have hr : 0 < r := sub_pos.mpr hab
  have hq : r*q=B := by dsimp [q]; field_simp
  have he : r*(2*q*B)-r*(r*q^2) = B^2 := by rw [← hq]; ring
  change ‖∫ z in a..b, d z‖^2 ≤ r*_
  nlinarith only [hsq,he,mul_nonneg hr.le H]

theorem line_defect_estimate {a t r : ℝ} (hat : a < t) (htr : t ≤ a+r)
    {k : ℂ} (hk : ‖k‖ = 1) {u v : Spinor} {d : ℝ → Spinor}
    (hv : v.2 = k*v.1) (hu : u = v+∫ s in a..t, d s)
    (hd : IntervalIntegrable d volume a t)
    (hd₂ : IntervalIntegrable (fun s => ‖d s‖^2) volume a (a+r)) :
    ‖traceDefect k u‖^2 ≤ 4*r*(∫ s in a..a+r, ‖d s‖^2) := by
  let w := ∫ s in a..t, d s
  have hsub : uIcc a t ⊆ uIcc a (a+r) := by
    rw [uIcc_of_le hat.le,uIcc_of_le (hat.le.trans htr)]
    exact Icc_subset_Icc_right htr
  have H := primitive_norm_sq hat d hd (hd₂.mono_set hsub)
  have he : traceDefect k u = w.2-k*w.1 := by simp [hu,traceDefect,mul_add,hv,w]
  have hnorm : ‖traceDefect k u‖ ≤ 2*‖w‖ := by
    rw [he]
    have hn := norm_sub_le w.2 (k*w.1)
    rw [norm_mul,hk,one_mul] at hn
    linarith [norm_snd_le w,norm_fst_le w]
  have hmono := intervalIntegral.integral_mono_interval le_rfl hat.le htr
    (Filter.Eventually.of_forall fun s => sq_nonneg ‖d s‖) hd₂
  have hnon := intervalIntegral.integral_nonneg (μ := volume) hat.le (f := fun s => ‖d s‖^2)
    (fun s _ => sq_nonneg _)
  have hp := mul_le_mul (show t-a ≤ r by linarith) hmono hnon (show 0 ≤ r by linarith)
  change ‖w‖^2 ≤ _ at H
  nlinarith only [H,hp,mul_self_le_mul_self (norm_nonneg _) hnorm]

def cornerInterval (a r : ℝ) := Ioo (-(a/2)) (-(a/2)+r)

private theorem corner_sub {a r : ℝ} (h : r ≤ a) : cornerInterval a r ⊆ sideInterval a :=
  Ioo_subset_Ioo_right (by linarith)

private theorem corner_slice {a r : ℝ} (hr : 0 < r) (ha : r ≤ a) {k l : ℂ} (hk : ‖k‖ = 1)
    {g d : ℝ → Spinor} (h : HasLineTraces a g d k l)
    (hi : IntegrableOn (fun t => ‖traceDefect k (g t)‖^2) (cornerInterval a r))
    (hd : IntegrableOn (fun t => ‖d t‖^2) (cornerInterval a r)) :
    (∫ t in cornerInterval a r, ‖traceDefect k (g t)‖^2) ≤
      4*r^2*(∫ t in cornerInterval a r, ‖d t‖^2) := by
  let c := -(a/2)
  have hc : c ≤ c+r := by linarith
  have hd₂ : IntervalIntegrable (fun t => ‖d t‖^2) volume c (c+r) := by
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hc,IntegrableOn,← restrict_Ioo_eq_restrict_Ioc]
  obtain ⟨hI,v,hv,hg,_⟩ := h
  have H := ae_mono (Measure.restrict_mono (corner_sub ha) le_rfl) hg
  have H' : ∀ᵐ t ∂volume.restrict (cornerInterval a r),
      ‖traceDefect k (g t)‖^2 ≤ 4*r*(∫ z in c..c+r, ‖d z‖^2) := by
    filter_upwards [H,ae_restrict_mem (μ := volume) (show MeasurableSet (cornerInterval a r) from measurableSet_Ioo)] with t ht ht'
    apply line_defect_estimate ht'.1 ht'.2.le hk hv ht _ hd₂
    apply hI.mono_set
    rw [uIcc_of_le ht'.1.le,uIcc_of_le (by linarith : -(a/2) ≤ a/2)]
    exact Icc_subset_Icc_right ((corner_sub ha ht').2.le)
  have hm := integral_mono_ae hi (integrableOn_const (by simp [cornerInterval])) H'
  rw [setIntegral_const,show cornerInterval a r = Ioo c (c+r) from rfl,Real.volume_real_Ioo_of_le hc,intervalIntegral.integral_of_le hc,
    ← restrict_Ioo_eq_restrict_Ioc] at hm
  change (∫ t in Ioo c (c+r), ‖traceDefect k (g t)‖^2) ≤ 4*r^2*(∫ t in Ioo c (c+r), ‖d t‖^2)
  change _ ≤ ((c+r)-c)*(4*r*(∫ t in Ioo c (c+r), ‖d t‖^2)) at hm
  linarith only [hm]

noncomputable def cornerMeasure (a b r : ℝ) :=
  (volume.restrict (cornerInterval a r)).prod (volume.restrict (cornerInterval b r))

/-- The lower-left corner estimate on the actual OMA domain. Both derivatives
are measured on the small square itself. -/
theorem corner_square_estimate {a b r : ℝ} (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b)
    {u x y : SpinorField} (h : IsDiracDomain a b u x y) :
    (∫ z, ‖u z‖^2 ∂cornerMeasure a b r) ≤ 32*r^2*
      ((∫ z, ‖x z‖^2 ∂cornerMeasure a b r)+(∫ z, ‖y z‖^2 ∂cornerMeasure a b r)) := by
  let μ := cornerMeasure a b r
  have hμ : μ ≤ rectangleMeasure a b := by
    unfold μ cornerMeasure rectangleMeasure
    rw [Measure.prod_restrict]
    exact Measure.restrict_mono (Set.prod_mono (corner_sub ha) (corner_sub hb)) le_rfl
  obtain ⟨hu,hx,hy,hTx,hTy⟩ := h
  have hu' := hu.mono_measure hμ
  have sqI {v : SpinorField} (h : MemLp v 2 μ) := (memLp_two_iff_integrable_sq_norm h.1).mp h
  have D (k : ℂ) : Integrable (fun z => ‖traceDefect k (u z)‖^2) μ := by
    let L := ContinuousLinearMap.snd ℂ ℂ ℂ-k • ContinuousLinearMap.fst ℂ ℂ ℂ
    have H := L.comp_memLp' hu'
    exact (memLp_two_iff_integrable_sq_norm H.1).mp H
  have hkl : 1 ≤ ‖(-Complex.I : ℂ)-1‖ := by
    have H := Complex.abs_re_le_norm (-Complex.I-1)
    simpa using H
  have H := integral_mono (sqI hu') (((D (-Complex.I)).add (D 1)).const_mul 8)
    (fun z => corner_coercivity (k := -Complex.I) (l := 1) (by simp) hkl (u z))
  simp only [Pi.add_apply,integral_const_mul,integral_add (D (-Complex.I)) (D 1)] at H
  have X := sqI (hx.mono_measure hμ)
  have Y := sqI (hy.mono_measure hμ)
  have L := D (-Complex.I)
  have B := D 1
  change Integrable _ ((volume.restrict (cornerInterval a r)).prod (volume.restrict (cornerInterval b r))) at X Y L B
  have Hx := integral_mono_ae L.integral_prod_right (X.integral_prod_right.const_mul (4*r^2)) (by
    filter_upwards [ae_mono (Measure.restrict_mono (corner_sub hb) le_rfl) hTx,
      L.prod_left_ae,X.prod_left_ae] with t ht hL hX
    exact corner_slice hr ha (by simp) ht hL hX)
  have Hy := integral_mono_ae B.integral_prod_left (Y.integral_prod_left.const_mul (4*r^2)) (by
    filter_upwards [ae_mono (Measure.restrict_mono (corner_sub ha) le_rfl) hTy,
      B.prod_right_ae,Y.prod_right_ae] with t ht hB hY
    exact corner_slice hr hb (by simp) ht hB hY)
  rw [integral_const_mul,← integral_prod_symm _ L,← integral_prod_symm _ X] at Hx
  rw [integral_const_mul,← integral_prod _ B,← integral_prod _ Y] at Hy
  change (∫ z, ‖u z‖^2 ∂μ) ≤ 32*r^2*((∫ z, ‖x z‖^2 ∂μ)+(∫ z, ‖y z‖^2 ∂μ))
  change (∫ z, ‖traceDefect (-Complex.I) (u z)‖^2 ∂μ) ≤ 4*r^2*(∫ z, ‖x z‖^2 ∂μ) at Hx
  change (∫ z, ‖traceDefect 1 (u z)‖^2 ∂μ) ≤ 4*r^2*(∫ z, ‖y z‖^2 ∂μ) at Hy
  linarith only [H,Hx,Hy]

theorem corner_integral_vanishes {ι : Type*} {l : Filter ι} {r : ι → ℝ} {a b : ℝ}
    (hr : Filter.Tendsto r l (nhds 0)) (ha : ∀ i, r i ≤ a) (hb : ∀ i, r i ≤ b)
    {f : ℝ × ℝ → ℝ} (hf : Integrable f (rectangleMeasure a b)) :
    Filter.Tendsto (fun i => ∫ z, f z ∂cornerMeasure a b (r i)) l (nhds 0) := by
  let S := fun i => cornerInterval a (r i) ×ˢ cornerInterval b (r i)
  have hsub (i) : S i ⊆ sideInterval a ×ˢ sideInterval b := Set.prod_mono (corner_sub (ha i)) (corner_sub (hb i))
  have hs (i) : MeasurableSet (S i) := measurableSet_Ioo.prod measurableSet_Ioo
  have he (i) : (rectangleMeasure a b).restrict (S i) = cornerMeasure a b (r i) := by
    rw [rectangleMeasure,Measure.restrict_restrict_of_subset (hsub i),cornerMeasure,Measure.prod_restrict]
    rfl
  have hvol (i) : rectangleMeasure a b (S i) = ENNReal.ofReal (r i)^2 := by
    rw [rectangleMeasure,Measure.restrict_apply (hs i),inter_eq_left.mpr (hsub i)]
    change (volume.prod volume) (_ ×ˢ _) = _
    rw [Measure.prod_prod]
    simp [cornerInterval,Real.volume_Ioo,pow_two]
  have hv : Filter.Tendsto (fun i => ENNReal.ofReal (r i)^2) l (nhds 0) := by
    simpa [Function.comp_def] using (((ENNReal.continuous_pow 2).tendsto (ENNReal.ofReal 0)).comp (ENNReal.tendsto_ofReal hr))
  simpa only [he] using hf.tendsto_setIntegral_nhds_zero (s := S) (by simpa only [Function.comp_def,hvol] using hv)

theorem corner_cutoff_error {ι : Type*} {l : Filter ι} {r : ι → ℝ} {a b : ℝ}
    (hr : Filter.Tendsto r l (nhds 0)) (hp : ∀ i, 0 < r i) (ha : ∀ i, r i ≤ a) (hb : ∀ i, r i ≤ b)
    {u x y : SpinorField} (h : IsDiracDomain a b u x y) :
    Filter.Tendsto (fun i => (∫ z, ‖u z‖^2 ∂cornerMeasure a b (r i))/(r i)^2) l (nhds 0) := by
  have X := corner_integral_vanishes hr ha hb ((memLp_two_iff_integrable_sq_norm h.2.1.1).mp h.2.1)
  have Y := corner_integral_vanishes hr ha hb ((memLp_two_iff_integrable_sq_norm h.2.2.1.1).mp h.2.2.1)
  apply squeeze_zero (fun i => div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (sq_nonneg _))
    (fun i => (div_le_iff₀ (sq_pos_of_pos (hp i))).mpr ?_) (by simpa using (X.add Y).const_mul 32)
  linarith only [corner_square_estimate (hp i) (ha i) (hb i) h]

end DiracRectangle

namespace DiracRectangle

open Set MeasureTheory OMA.S_arxiv_2103_08881

private theorem current_right {f g : ℝ → Spinor} {df dg : Spinor} {t : ℝ}
    (hf : HasDerivWithinAt f df (Ioi t) t) (hg : HasDerivWithinAt g dg (Ioi t) t) :
    HasDerivWithinAt (fun s => boundaryCurrent (f s) (g s))
      (boundaryCurrent df (g t)+boundaryCurrent (f t) dg) (Ioi t) t := by
  let D (L : Spinor →L[ℝ] ℂ) := ((L.hasFDerivAt.comp_hasDerivWithinAt t hf).star.mul
    (L.hasFDerivAt.comp_hasDerivWithinAt t hg))
  have H := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t
    ((D (ContinuousLinearMap.snd ℝ ℂ ℂ)).sub (D (ContinuousLinearMap.fst ℝ ℂ ℂ)))
  apply H.congr_deriv
  simp [boundaryCurrent,Complex.mul_im]; ring

private theorem current_int {μ : Measure (ℝ × ℝ)} {f g : SpinorField}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun z => boundaryCurrent (f z) (g z)) μ := by
  have P (L : Spinor →L[ℝ] ℂ) := ((L.comp_memLp' hf).star).integrable_mul (L.comp_memLp' hg)
  exact Complex.imCLM.integrable_comp ((P (ContinuousLinearMap.snd ℝ ℂ ℂ)).sub (P (ContinuousLinearMap.fst ℝ ℂ ℂ)))

private theorem tensor_dx (F : Fin 9 → ℝ → ℝ) (v : Grid) (s t : ℝ) :
    HasDerivWithinAt (fun r => tensorField basisV F v (r,t)) (tensorField basisD F v (s,t)) (Ioi s) s :=
  HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
    (((meshArc i).rightDer s).mul_const (F j t)).smul_const (v i j)

private theorem tensor_dy (F : Fin 9 → ℝ → ℝ) (v : Grid) (s t : ℝ) :
    HasDerivWithinAt (fun r => tensorField F basisV v (s,r)) (tensorField F basisD v (s,t)) (Ioi t) t :=
  HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
    (((meshArc j).rightDer t).const_mul (F i s)).smul_const (v i j)

private theorem tensor_edge_x (F : Fin 9 → ℝ → ℝ) {v : Nodes} (he : edgeOK v = true) (t : ℝ) :
    let U := tensorField basisV F (nodeSpin v)
    (U (-(1/2),t)).2 = -Complex.I*(U (-(1/2),t)).1 ∧
    (U (1/2,t)).2 = Complex.I*(U (1/2,t)).1 := by
  dsimp only
  constructor
  · simp only [tensorField,basisV,left_node]
    simpa [Finset.sum_ite_irrel,ite_mul,ite_smul] using
      trace_sum_edge (-Complex.I) (nodeSpin v 0) (fun j => (edge_relations he j).1) (fun j => F j t)
  · simp only [tensorField,basisV,right_node]
    simpa [Finset.sum_ite_irrel,ite_mul,ite_smul] using
      trace_sum_edge Complex.I (nodeSpin v 8) (fun j => (edge_relations he j).2.1) (fun j => F j t)

private theorem tensor_edge_y (F : Fin 9 → ℝ → ℝ) {v : Nodes} (he : edgeOK v = true) (t : ℝ) :
    let U := tensorField F basisV (nodeSpin v)
    (U (t,-(1/2))).2 = 1*(U (t,-(1/2))).1 ∧
    (U (t,1/2)).2 = -1*(U (t,1/2)).1 := by
  dsimp only
  constructor
  · simp only [tensorField,basisV,left_node]
    simpa [mul_ite,ite_smul] using
      trace_sum_edge 1 (fun i => nodeSpin v i 0) (fun i => (edge_relations he i).2.2.1) (fun i => F i t)
  · simp only [tensorField,basisV,right_node]
    simpa [mul_ite,ite_smul] using
      trace_sum_edge (-1) (fun i => nodeSpin v i 8) (fun i => (edge_relations he i).2.2.2) (fun i => F i t)

private theorem current_match {u v : Spinor} {k : ℂ} (hk : star k*k = 1)
    (hu : u.2 = k*u.1) (hv : v.2 = k*v.1) : boundaryCurrent u v = 0 := by
  simp only [boundaryCurrent,hu,hv,star_mul']
  rw [show star k * star u.1 * (k*v.1) = (star k*k)*(star u.1*v.1) by ring,hk]
  simp

private theorem current_slice {f g df dg : ℝ → Spinor} (hf : Continuous f) (hg : Continuous g)
    (hdf : ∀ t, HasDerivWithinAt f (df t) (Ioi t) t) (hdg : ∀ t, HasDerivWithinAt g (dg t) (Ioi t) t)
    (hl : boundaryCurrent (f (-(1/2))) (g (-(1/2))) = 0)
    (hr : boundaryCurrent (f (1/2)) (g (1/2)) = 0)
    (hi : IntegrableOn (fun t => boundaryCurrent (df t) (g t)+boundaryCurrent (f t) (dg t)) (sideInterval 1)) :
    (∫ t in sideInterval 1, boundaryCurrent (df t) (g t)+boundaryCurrent (f t) (dg t)) = 0 := by
  have C : Continuous (fun t => boundaryCurrent (f t) (g t)) :=
    Complex.continuous_im.comp ((hf.snd.star.mul hg.snd).sub (hf.fst.star.mul hg.fst))
  have I : IntervalIntegrable (fun t => boundaryCurrent (df t) (g t)+boundaryCurrent (f t) (dg t))
      volume (-(1/2)) (1/2) := by
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : -(1/2 : ℝ) ≤ 1/2),
      IntegrableOn,← restrict_Ioo_eq_restrict_Ioc]
  rw [side_integral 1 zero_le_one,intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (by norm_num) C.continuousOn (fun t _ => current_right (hdf t) (hdg t)) I,hl,hr,sub_zero]

theorem mesh_green {v : Nodes} (he : edgeOK v = true) :
    (∫ z, greenDensity (tensorField basisD basisV (nodeSpin v) z)
      (tensorField basisV basisD (nodeSpin v) z) ∂rectangleMeasure 1 1) = 0 := by
  let c := nodeSpin v
  let u := tensorField basisV basisV c
  let x := tensorField basisD basisV c
  let y := tensorField basisV basisD c
  let w := tensorField basisD basisD c
  let A := fun z => boundaryCurrent (x z) (y z)+boundaryCurrent (u z) (w z)
  let B := fun z => boundaryCurrent (y z) (x z)+boundaryCurrent (u z) (w z)
  have V (i) := arc_mem (meshArc i)
  have D (i) := (meshArc i).slopeSq
  have C := current_int (tensor_mem V V c) (tensor_mem D D c)
  have hA : Integrable A (rectangleMeasure 1 1) :=
    (current_int (tensor_mem D V c) (tensor_mem V D c)).add C
  have hB : Integrable B (rectangleMeasure 1 1) :=
    (current_int (tensor_mem V D c) (tensor_mem D V c)).add C
  have eq (z) : greenDensity (x z) (y z) = A z-B z := by
    dsimp only [A,B]
    simp [boundaryCurrent,greenDensity,Complex.mul_re,Complex.mul_im]; ring
  change (∫ z, greenDensity (x z) (y z) ∂rectangleMeasure 1 1) = 0
  simp_rw [eq]
  rw [integral_sub hA hB,rectangle_prod] at *
  rw [integral_prod_symm _ hA,integral_prod _ hB]
  have contX (F : Fin 9 → ℝ → ℝ) (t : ℝ) : Continuous (fun s => tensorField basisV F c (s,t)) := by
    simp only [tensorField]
    have hc (i) : Continuous (basisV i) := (meshArc i).cont
    fun_prop
  have contY (F : Fin 9 → ℝ → ℝ) (t : ℝ) : Continuous (fun s => tensorField F basisV c (t,s)) := by
    simp only [tensorField]
    have hc (i) : Continuous (basisV i) := (meshArc i).cont
    fun_prop
  have X : ∀ᵐ t ∂volume.restrict (sideInterval 1), (∫ s in sideInterval 1, A (s,t)) = 0 := by
    filter_upwards [hA.prod_left_ae] with t ht
    exact current_slice (contX basisV t) (contX basisD t)
      (fun s => tensor_dx basisV c s t) (fun s => tensor_dx basisD c s t)
      (current_match (by simp) (tensor_edge_x basisV he t).1 (tensor_edge_x basisD he t).1)
      (current_match (by simp) (tensor_edge_x basisV he t).2 (tensor_edge_x basisD he t).2) ht
  have Y : ∀ᵐ s ∂volume.restrict (sideInterval 1), (∫ t in sideInterval 1, B (s,t)) = 0 := by
    filter_upwards [hB.prod_right_ae] with s hs
    exact current_slice (contY basisV s) (contY basisD s)
      (tensor_dy basisV c s) (tensor_dy basisD c s)
      (current_match (by simp) (tensor_edge_y basisV he s).1 (tensor_edge_y basisD he s).1)
      (current_match (by simp) (tensor_edge_y basisV he s).2 (tensor_edge_y basisD he s).2) hs
  rw [integral_congr_ae (g := fun _ => 0) X,integral_congr_ae (g := fun _ => 0) Y,sub_self]

end DiracRectangle

namespace DiracRectangle

open Set MeasureTheory Filter OMA.S_arxiv_2103_08881

noncomputable def greenPair {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (x y : Lp Spinor 2 μ) : ℝ :=
  let f := (ContinuousLinearMap.fst ℂ ℂ ℂ).compLpL 2 μ
  let g := (ContinuousLinearMap.snd ℂ ℂ ℂ).compLpL 2 μ
  2*(Complex.I*(inner ℂ (g y) (g x)-inner ℂ (f y) (f x))).re

theorem greenPair_continuous {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    Continuous (fun z : Lp Spinor 2 μ × Lp Spinor 2 μ => greenPair μ z.1 z.2) := by
  unfold greenPair
  fun_prop

theorem greenPair_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {x y : α → Spinor} (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) :
    greenPair μ (hx.toLp x) (hy.toLp y) = ∫ z, greenDensity (x z) (y z) ∂μ := by
  have H (L : Spinor →L[ℂ] ℂ) : inner ℂ ((L.compLpL 2 μ) (hy.toLp y)) ((L.compLpL 2 μ) (hx.toLp x)) =
      ∫ z, L (x z)*star (L (y z)) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [L.coeFn_compLpL (hy.toLp y),L.coeFn_compLpL (hx.toLp x),
      hx.coeFn_toLp,hy.coeFn_toLp] with z h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₃,h₄,RCLike.inner_apply]
    rfl
  have prodI (L : Spinor →L[ℂ] ℂ) : Integrable (fun z => L (x z)*star (L (y z))) μ :=
    (L.comp_memLp' hx).integrable_mul (L.comp_memLp' hy).star
  let f := ContinuousLinearMap.fst ℂ ℂ ℂ
  let g := ContinuousLinearMap.snd ℂ ℂ ℂ
  have hI := ((prodI g).sub (prodI f)).const_mul Complex.I
  dsimp only [greenPair]
  rw [H g,H f,← integral_sub (prodI g) (prodI f)]
  have hr := Complex.reCLM.integral_comp_comm hI
  unfold greenDensity
  rw [integral_const_mul]
  apply congrArg (fun r : ℝ => 2*r)
  have hf (v : Spinor) : f v = v.1 := rfl
  have hg (v : Spinor) : g v = v.2 := rfl
  simpa only [integral_const_mul,Pi.sub_apply,Complex.reCLM_apply,hf,hg] using hr.symm

/-- It suffices to approximate the pair of derivative fields together in
the product of the two L² spaces. -/
theorem green_of_closure {a b : ℝ} {S : Set (Lp Spinor 2 (rectangleMeasure a b) × Lp Spinor 2 (rectangleMeasure a b))}
    (hS : ∀ z ∈ S, greenPair (rectangleMeasure a b) z.1 z.2 = 0)
    (hclose : ∀ u x y : SpinorField, ∀ h : IsDiracDomain a b u x y,
      (h.2.1.toLp x,h.2.2.1.toLp y) ∈ closure S) : GreenCancellation a b := by
  intro u x y h
  apply (greenPair_integral h.2.1 h.2.2.1).symm.trans
  let μ := rectangleMeasure a b
  let T := {z : Lp Spinor 2 μ × Lp Spinor 2 μ | greenPair μ z.1 z.2 = 0}
  have hc : IsClosed T := isClosed_eq (greenPair_continuous μ) continuous_const
  have hsub : S ⊆ T := by intro z hz; exact hS z hz
  have he : (h.2.1.toLp x,h.2.2.1.toLp y) ∈ T := (closure_minimal hsub hc) (hclose u x y h)
  exact he

end DiracRectangle

namespace DiracRectangle
open Set MeasureTheory OMA.S_arxiv_2103_08881

noncomputable abbrev endpointMeasure : Measure ℝ :=
  Measure.dirac (-(1/2)) + Measure.dirac (1/2)

private theorem end_integrable (f : ℝ → ℝ) : Integrable f endpointMeasure :=
  (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))

theorem end_integral (f : ℝ → ℝ) : (∫ t, f t ∂endpointMeasure) = f (-(1/2))+f (1/2) := by
  rw [endpointMeasure,integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp

theorem basis_endpoint_mem (i : Fin 9) : MemLp (basisV i) 2 endpointMeasure :=
  (memLp_two_iff_integrable_sq (meshArc i).cont.aestronglyMeasurable).mpr (end_integrable _)

theorem endpoint_gram (i j : Fin 9) :
    (∫ t, basisV i t*basisV j t ∂endpointMeasure) = (endpointEntry i j : ℝ) := by
  rw [end_integral]
  change (meshArc i).val _*(meshArc j).val _+(meshArc i).val _*(meshArc j).val _ = _
  rw [left_node,left_node,right_node,right_node]
  simp only [endpointEntry,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,← Fin.ext_iff]
  split_ifs <;> simp_all
  omega

theorem mesh_side_measures {v : Nodes} (he : edgeOK v = true) :
    let u := tensorField basisV basisV (nodeSpin v)
    let x := tensorField basisD basisV (nodeSpin v)
    let y := tensorField basisV basisD (nodeSpin v)
    let μ := volume.restrict (sideInterval 1)
    sideMass true 1 1 u x = (∫ z, normSq (u z) ∂endpointMeasure.prod μ) ∧
    sideMass false 1 1 u y = (∫ z, normSq (u z) ∂μ.prod endpointMeasure) := by
  dsimp only
  have C : Continuous (tensorField basisV basisV (nodeSpin v)) := by
    unfold tensorField
    have H (k) : Continuous (basisV k) := (meshArc k).cont
    fun_prop
  have H := continuous_sideMass zero_lt_one zero_lt_one (mesh_domain he) C
  have V (i) := arc_mem (meshArc i)
  have L := normSq_integrable (tensor_mem_prod basis_endpoint_mem V (nodeSpin v))
  have R := normSq_integrable (tensor_mem_prod V basis_endpoint_mem (nodeSpin v))
  rw [integral_prod_symm _ L,integral_prod _ R]
  simpa only [end_integral] using H

private theorem coord_node (v : Nodes) (k : Fin 4) (i : Fin 9 × Fin 9) :
    spinCoord k (nodeSpin v i.1 i.2) = (nodeEntry v k i : ℝ) := by
  fin_cases k <;> rfl

private theorem tensor_scaled {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {F G : Fin 9 → ℝ → ℝ} (hF : ∀ i, MemLp (F i) 2 μ) (hG : ∀ i, MemLp (G i) 2 ν)
    (X Y : ℕ → ℕ → ℤ) (s t : ℝ)
    (hX : ∀ i j : Fin 9, (∫ x, F i x*F j x ∂μ) = (X i j : ℝ)/s)
    (hY : ∀ i j : Fin 9, (∫ x, G i x*G j x ∂ν) = (Y i j : ℝ)/t)
    (v : Nodes) (hv : v.size = 4) :
    (∫ z, normSq (tensorField F G (nodeSpin v) z) ∂μ.prod ν) =
      (tensorForm (matrixRows X) (matrixRows Y) v : ℝ)/(s*t) := by
  rw [tensor_mass_prod hF hG,tensorForm_dense X Y v hv]
  push_cast
  simp only [div_eq_mul_inv,Finset.sum_mul,hX,hY,coord_node]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_inv_rev]
  ring

theorem trial_rayleigh {v : Nodes} {g b : ℚ} (h : trialOK v g b = true)
    (m : ℝ) :
    m^2+g+m*b ∈ rayleighSet m 1 1 := by
  let M := matrixRows (assembled true)
  let K := matrixRows (assembled false)
  let B := matrixRows endpointEntry
  let q := fun X Y => (tensorForm X Y v : ℝ)
  have hc := h
  simp only [trialOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hv,_⟩,he⟩,hN⟩,_⟩,hg⟩,hb⟩ := hc
  have hn : 0 < q M M := by dsimp [q,M]; exact_mod_cast hN
  have hG : 80*(q K M + q M K) = g*q M M := by
    dsimp [q,K,M]; push_cast at hg; exact_mod_cast hg
  have hB : 720*(q B M + q M B) = b*q M M := by
    dsimp [q,B,M]; push_cast at hb; exact_mod_cast hb
  let u := tensorField basisV basisV (nodeSpin v)
  let x := tensorField basisD basisV (nodeSpin v)
  let y := tensorField basisV basisD (nodeSpin v)
  have V (i) := arc_mem (meshArc i)
  have D (i) := (meshArc i).slopeSq
  have E (i j : Fin 9) : (∫ t, basisV i t*basisV j t ∂endpointMeasure) = (endpointEntry i j : ℝ)/1 :=
    (endpoint_gram i j).trans (div_one _).symm
  have HN : fieldMass 1 1 u = q M M/(720*720) := by
    rw [fieldMass,rectangle_prod]
    exact tensor_scaled V V _ _ _ _ mass_gram mass_gram v hv
  have HX : fieldMass 1 1 x = q K M/(9*720) := by
    rw [fieldMass,rectangle_prod]
    exact tensor_scaled D V _ _ _ _ stiffness_gram mass_gram v hv
  have HY : fieldMass 1 1 y = q M K/(720*9) := by
    rw [fieldMass,rectangle_prod]
    exact tensor_scaled V D _ _ _ _ mass_gram stiffness_gram v hv
  have S := mesh_side_measures he
  have SX : sideMass true 1 1 u x = q B M/(1*720) :=
    S.1.trans (tensor_scaled basis_endpoint_mem V _ _ _ _ E mass_gram v hv)
  have SY : sideMass false 1 1 u y = q M B/(720*1) :=
    S.2.trans (tensor_scaled V basis_endpoint_mem _ _ _ _ mass_gram E v hv)
  have hd : IsDiracDomain 1 1 u x y := trial_domain h
  have hp : 0 < fieldMass 1 1 u := HN ▸ div_pos hn (by norm_num)
  refine ⟨u,x,y,hd,hp,?_⟩
  apply (eq_div_iff (ne_of_gt hp)).mpr
  change _ * fieldMass 1 1 u = _
  rw [integrated_energy m hd,mesh_green he,SX,SY,HX,HY,HN]
  linarith only [hG,congrArg (fun z : ℝ => m*z) hB]

theorem concrete_trials (m : ℝ) : TrialBounds m (lowestEigenvalueSq m 1 1 - m^2) := by
  refine ⟨cosine_cap m,?_⟩
  intro i r hr
  have bound {v : Nodes} {g b : ℚ} (h : trialOK v g b = true) :
      lowestEigenvalueSq m 1 1 - m^2 ≤ ((g+r*b : ℚ) : ℝ) := by
    have H := lowest_le_witness (trial_rayleigh h m)
    simp only [trialOK,Bool.and_eq_true,decide_eq_true_eq] at h
    have hb : (0 : ℝ) ≤ b := by exact_mod_cast h.1.1.2
    push_cast
    linarith only [H,mul_le_mul_of_nonneg_right hr hb]
  match i with
  | 0 => exact bound trial0_checked
  | 1 => exact bound trial2_checked
  | 2 => exact bound trial4_checked
  | 3 => exact bound trial7_checked
  | _+4 => simpa [upperLine] using cosine_cap m

end DiracRectangle

namespace DiracRectangle

open Set MeasureTheory Filter OMA.S_arxiv_2103_08881

theorem greenDensity_smul (a b : ℝ) (x y : Spinor) :
    greenDensity (a • x) (b • y) = (a*b)*greenDensity x y := by
  change 2*(Complex.I*(((a : ℂ)*x.2)*star ((b : ℂ)*y.2)-
    ((a : ℂ)*x.1)*star ((b : ℂ)*y.1))).re = _
  simp [greenDensity,Complex.mul_re,Complex.mul_im]
  ring

/-- For the unnormalized pullback the derivative factors cancel the Jacobian. -/
theorem green_of_square (hG : GreenCancellation 1 1) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : GreenCancellation a b := by
  intro u x y h
  have h' : IsDiracDomain (a*1) (b*1) u x y := by simpa using h
  have H := hG _ _ _ (domain_dilate ha hb h')
  simpa only [greenDensity_smul,dilate,integral_const_mul,
    integral_dilate 1 1 ha hb (fun z => greenDensity (x z) (y z)), mul_one,
    ← mul_assoc,mul_inv_cancel₀ (mul_pos ha hb).ne',one_mul] using H

/-- The lower-left corner square after n counterclockwise quarter turns. -/
noncomputable def turnedCorner (n : ℕ) (r : ℝ) :=
  Measure.map (turnEquiv^[n]) (cornerMeasure 1 1 r)

private theorem norm_rotate_iterate (u : SpinorField) (n : ℕ) (z : ℝ × ℝ) :
    ‖(rotate^[n]) u z‖ = ‖u ((turnEquiv^[n]) z)‖ := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    change max ‖Complex.I*((rotate^[n]) u (turnEquiv z)).1‖
      ‖((rotate^[n]) u (turnEquiv z)).2‖ = _
    rw [norm_mul,Complex.norm_I,one_mul]
    exact ih _

private theorem turn_domain_iterate (n : ℕ) (j : squareSpace) :
    ((squareTurn^[n]) j).val.1 = (rotate^[n]) j.val.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg rotate ih

theorem turned_corner_cutoff_error {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r l (nhds 0)) (hp : ∀ i, 0 < r i) (hs : ∀ i, r i ≤ 1)
    (n : ℕ) (j : squareSpace) :
    Tendsto (fun i => (∫ z, ‖j.val.1 z‖^2 ∂turnedCorner n (r i))/(r i)^2) l (nhds 0) := by
  have emb : MeasurableEmbedding (turnEquiv^[n]) := by
    induction n with
    | zero => exact MeasurableEmbedding.id
    | succ k ih => rw [Function.iterate_succ']
                   exact turnEquiv.measurableEmbedding.comp ih
  have H := corner_cutoff_error hr hp hs hs ((squareTurn^[n]) j).property
  simpa only [turnedCorner,emb.integral_map,turn_domain_iterate,norm_rotate_iterate] using H

end DiracRectangle

namespace DiracRectangle

open Set MeasureTheory OMA.S_arxiv_2103_08881

theorem square_reduction (green : GreenCancellation 1 1)
    (near : ∀ m a : ℝ, 0 ≤ m → 1 < a → a < 8/5 →
      lowestEigenvalueSq m 1 1 ≤ lowestEigenvalueSq m a a⁻¹) :
    type_of% @OMA.S_arxiv_2103_08881.main :=
  assemble_rectangle_comparisons (fun _ _ => green_of_square green) (fun m _ => concrete_trials m) near


def swapAxis (k : Fin 5) : Fin 5 := ![0,2,1,4,3] k

private noncomputable def shapeDensity (k : Fin 5) (j : Jets) (z : ℝ × ℝ) : ℝ :=
  ![normSq (j.1 z),normSq (j.2.1 z),normSq (j.2.2 z),
    fluxX (j.1 z) (j.2.1 z),fluxY (j.1 z) (j.2.2 z)] k

noncomputable def squareForm (k : Fin 5) (j : squareSpace) :=
  ∫ z, shapeDensity k j.val z ∂rectangleMeasure 1 1

private theorem density_int (k : Fin 5) (j : squareSpace) :
    Integrable (shapeDensity k j.val) (rectangleMeasure 1 1) := by
  obtain ⟨hu,hx,hy,_⟩ := j.property
  fin_cases k
  · exact normSq_integrable hu
  · exact normSq_integrable hx
  · exact normSq_integrable hy
  · change Integrable (fun z => fluxX (j.val.1 z) (j.val.2.1 z)) _
    simpa only [axisFlux_x] using axisFlux_integrable hu hx true
  · exact axisFlux_integrable hu hy false

theorem squareForm_combo (k : Fin 5) (u v : squareSpace) (t : ℝ) :
    squareForm k (u+(t : ℂ) • v) = squareForm k u+
      t*(squareForm k (u+v)-squareForm k u-squareForm k v)+t^2*squareForm k v := by
  let d := fun (j : squareSpace) => shapeDensity k j.val
  have E (z) : d (u+(t : ℂ) • v) z = d u z+t*(d (u+v) z-d u z-d v z)+t^2*d v z := by
    fin_cases k <;> simp [d,shapeDensity,normSq,fluxX,fluxY,Complex.normSq_apply,
      Complex.mul_re,Complex.mul_im] <;> ring
  have I (j : squareSpace) : Integrable (d j) (rectangleMeasure 1 1) := density_int k j
  change (∫ z, d (u+(t : ℂ) • v) z ∂rectangleMeasure 1 1) = _
  simp_rw [E]
  have C : Integrable (fun z => t*(d (u+v) z-d u z-d v z)) (rectangleMeasure 1 1) :=
    (((I (u+v)).sub (I u)).sub (I v)).const_mul t
  have B : Integrable (fun z => d u z+t*(d (u+v) z-d u z-d v z)) (rectangleMeasure 1 1) := (I u).add C
  have J : Integrable (fun z => d (u+v) z-d u z) (rectangleMeasure 1 1) := (I (u+v)).sub (I u)
  rw [integral_add B ((I v).const_mul _),integral_add (I u) C,integral_const_mul,
    integral_sub J (I v),integral_sub (I (u+v)) (I u),integral_const_mul]
  rfl

theorem squareForm_turn (k : Fin 5) (j : squareSpace) :
    squareForm k (squareTurn j) = squareForm (swapAxis k) j := by
  apply Eq.trans _ (rotate_integral 1 1 (shapeDensity (swapAxis k) j.val))
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  change shapeDensity k (rotate j.val.1,rotate j.val.2.2,fun z => -rotate j.val.2.1 z) z = _
  fin_cases k <;> simp [shapeDensity,swapAxis,rotate,
    fluxX,fluxY,spinPhase,normSq,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;> ring

theorem squareForm_I (k : Fin 5) (j : squareSpace) :
    squareForm k (Complex.I • j) = squareForm k j := by
  unfold squareForm
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  fin_cases k <;> simp [shapeDensity,normSq,fluxX,fluxY,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;> ring

private theorem squareForm_neg (k : Fin 5) (j : squareSpace) :
    squareForm k (-j) = squareForm k j := by
  unfold squareForm
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  fin_cases k <;> simp [shapeDensity,normSq,fluxX,fluxY]

private theorem turn_twice_form (k : Fin 5) (j : squareSpace) :
    squareForm k (squareTurn (squareTurn j)) = squareForm k j := by
  rw [squareForm_turn,squareForm_turn]
  have h : ∀ k, swapAxis (swapAxis k) = k := by decide
  rw [h]

private theorem central_split {u v : squareSpace}
    (hu : squareTurn (squareTurn u) = u) (hv : squareTurn (squareTurn v) = -v)
    (k : Fin 5) : squareForm k (u+v) = squareForm k u+squareForm k v := by
  have H := turn_twice_form k (u+v)
  rw [map_add,map_add,hu,hv] at H
  have C := squareForm_combo k u v (-1)
  simp only [Complex.ofReal_neg,Complex.ofReal_one] at C
  rw [show (-1 : ℂ) • v = -v from neg_one_smul ℂ v] at C
  linarith only [C,H]

private noncomputable def mixedForm (k : Fin 5) (l r : squareSpace) : ℝ :=
  squareForm k (l+r)-squareForm k l-squareForm k r

private theorem opposite_forms {w : ℂ} {l r : squareSpace}
    (hl : squareTurn l = w • l) (hr : squareTurn r = -(w • r))
    (hw : ∀ k j, squareForm k (w • j) = squareForm k j) (k : Fin 5) :
    squareForm (swapAxis k) l = squareForm k l ∧
    squareForm (swapAxis k) r = squareForm k r ∧ mixedForm (swapAxis k) l r = -mixedForm k l r := by
  have L := (squareForm_turn k l).symm
  have R := (squareForm_turn k r).symm
  rw [hl,hw] at L
  rw [hr,squareForm_neg,hw] at R
  refine ⟨L,R,?_⟩
  have C := squareForm_turn k (l+r)
  rw [map_add,hl,hr,← smul_neg w r,← smul_add,hw] at C
  have H := squareForm_combo k l r (-1)
  simp only [Complex.ofReal_neg,Complex.ofReal_one] at H
  rw [show (-1 : ℂ) • r = -r from neg_one_smul ℂ r] at H
  unfold mixedForm
  linarith only [C,H,L,R]

noncomputable def gradSum (j : squareSpace) := squareForm 1 j+squareForm 2 j
noncomputable def sideSum (j : squareSpace) := squareForm 3 j+squareForm 4 j

private theorem form_vals (j : squareSpace) :
    squareForm 0 j = fieldMass 1 1 j.val.1 ∧
    squareForm 1 j = fieldMass 1 1 j.val.2.1 ∧ squareForm 2 j = fieldMass 1 1 j.val.2.2 ∧
    squareForm 3 j = sideMass true 1 1 j.val.1 j.val.2.1 ∧
    squareForm 4 j = sideMass false 1 1 j.val.1 j.val.2.2 := by
  refine ⟨rfl,rfl,rfl,?_,rfl⟩
  simp only [sideMass,axisFlux_x]
  rfl

private theorem form_mass_pos (j : squareSpace) : 0 ≤ squareForm 0 j := fieldMass_nonneg ..

private theorem form_side_pos (j : squareSpace) : 0 ≤ sideSum j := by
  have H := boundary_pos zero_le_one zero_le_one j.property
  obtain ⟨_,_,_,P,T⟩ := form_vals j
  simpa only [sideSum,P,T] using add_nonneg H.1 H.2

private theorem square_lower_form {m : ℝ} (hm : 0 ≤ m) (hg : GreenCancellation 1 1) (j : squareSpace) :
    (lowestEigenvalueSq m 1 1-m^2)*squareForm 0 j ≤ gradSum j+m*sideSum j := by
  have N := form_mass_pos j
  have B := form_side_pos j
  have G : 0 ≤ gradSum j := add_nonneg (fieldMass_nonneg ..) (fieldMass_nonneg ..)
  rcases N.eq_or_lt with hn | hn
  · rw [← hn,mul_zero]
    exact add_nonneg G (mul_nonneg hm B)
  obtain ⟨h0,h1,h2,h3,h4⟩ := form_vals j
  have H : modelNumerator m 1 1 j.val / fieldMass 1 1 j.val.1 ∈ rayleighSet m 1 1 := by
    rw [rayleigh_square_model zero_lt_one zero_lt_one hg]
    exact ⟨j,h0 ▸ hn,rfl⟩
  have W := (le_div_iff₀ (h0 ▸ hn)).mp (lowest_le_witness H)
  simp only [modelNumerator,one_pow,div_one,← h0,← h1,← h2,← h3,← h4] at W
  unfold gradSum sideSum
  linarith only [W]

private theorem form_direction {q : ℝ} (hq : 0 ≤ q) (j : squareSpace) :
    lineBound q*squareForm 0 j ≤ 2*(squareForm 1 j+q*squareForm 3 j) := by
  obtain ⟨h0,h1,_,h3,_⟩ := form_vals j
  simpa only [mul_one,one_pow,h0,h1,h3] using (directional_bounds zero_lt_one zero_lt_one hq j.property).1

private noncomputable def shiftedForm (q d : ℝ) (j : squareSpace) :=
  gradSum j+q*sideSum j-d*squareForm 0 j

/-- Only the individual high characters enter this hypothesis. -/
def HighCharacterBound : Prop := ∀ (p : ℝ), 0 ≤ p → ∀ j : squareSpace,
    (squareTurn j = -j ∨ squareTurn j = -(Complex.I • j)) →
    highBound p*squareForm 0 j ≤ gradSum j+p*sideSum j

private theorem opposite_cross {w : ℂ} {l r : squareSpace}
    (hl : squareTurn l = w • l) (hr : squareTurn r = -(w • r))
    (hw : ∀ k j, squareForm k (w • j) = squareForm k j) {q : ℝ} (hq : 0 ≤ q) :
    let d := lineBound q
    let x := mixedForm 1 l r+q*mixedForm 3 l r
    0 ≤ shiftedForm q d l ∧ 0 ≤ shiftedForm q d r ∧ x^2 ≤ shiftedForm q d l*shiftedForm q d r := by
  obtain ⟨L₁,R₁,_⟩ := opposite_forms hl hr hw 1
  obtain ⟨L₃,R₃,_⟩ := opposite_forms hl hr hw 3
  have N := (opposite_forms hl hr hw 0).2.2
  change mixedForm 0 l r = -mixedForm 0 l r at N
  have N₀ : mixedForm 0 l r = 0 := by linarith
  change squareForm 2 l = _ at L₁
  change squareForm 2 r = _ at R₁
  change squareForm 4 l = _ at L₃
  change squareForm 4 r = _ at R₃
  simp only [shiftedForm,gradSum,sideSum,L₁,L₃,R₁,R₃]
  refine ⟨by linarith only [form_direction hq l],by linarith only [form_direction hq r],?_⟩
  apply mixed_discriminant
  intro t
  have H := form_direction hq (l+(t : ℂ) • r)
  have ex (k) : squareForm k (l+(t : ℂ) • r) = squareForm k l+t*mixedForm k l r+t^2*squareForm k r :=
    squareForm_combo k l r t
  simp only [ex,N₀,mul_zero,add_zero] at H
  linarith only [H]

private noncomputable def shapeCost (c h m s q : ℝ) (j : squareSpace) :=
  c*gradSum j+h*m*sideSum j+s*(squareForm 2 j-squareForm 1 j+q*(squareForm 4 j-squareForm 3 j))

private theorem opposite_cost {w : ℂ} {l r : squareSpace}
    (hl : squareTurn l = w • l) (hr : squareTurn r = -(w • r))
    (hw : ∀ k j, squareForm k (w • j) = squareForm k j) (c h m s q : ℝ) :
    shapeCost c h m s q (l+r) =
      c*gradSum l+h*m*sideSum l+(c*gradSum r+h*m*sideSum r)-
      2*s*(mixedForm 1 l r+q*mixedForm 3 l r) := by
  have E (k) : squareForm k (l+r) = squareForm k l+squareForm k r+mixedForm k l r := by
    unfold mixedForm; ring
  obtain ⟨L,R,C⟩ := opposite_forms hl hr hw 1
  obtain ⟨P,T,B⟩ := opposite_forms hl hr hw 3
  change squareForm 2 l = _ at L
  change squareForm 2 r = _ at R
  change mixedForm 2 l r = _ at C
  change squareForm 4 l = _ at P
  change squareForm 4 r = _ at T
  change mixedForm 4 l r = _ at B
  simp only [shapeCost,gradSum,sideSum,E,L,R,C,P,T,B]
  ring

private theorem opposite_comparison (green : GreenCancellation 1 1) (high : HighCharacterBound)
    {w : ℂ} {l r : squareSpace} (hl : squareTurn l = w • l) (hr : squareTurn r = -(w • r))
    (hw : ∀ k j, squareForm k (w • j) = squareForm k j)
    (modeR : squareTurn r = -r ∨ squareTurn r = -(Complex.I • r))
    {m a : ℝ} (hm : 0 ≤ m) (ha : 1 < a) (ha' : a < 8/5) :
    (lowestEigenvalueSq m 1 1-m^2)*squareForm 0 (l+r) ≤
      shapeCost (aspectC a) (aspectH a) m (aspectS a) (m/(2*aspectH a)) (l+r) := by
  let c := aspectC a
  let h := aspectH a
  let q := m/(2*h)
  let d := lineBound q
  let E := lowestEigenvalueSq m 1 1-m^2
  let t := (c^2-1)/(alpha*c)
  have ap : 0 < a := by linarith
  have hh : 0 < h := by dsimp [h,aspectH]; positivity
  have hc : 1 < c := by
    have H := sq_pos_of_pos (show 0 < a-a⁻¹ by
      apply sub_pos.mpr; rw [← one_div,div_lt_iff₀ ap]; nlinarith [sq_nonneg (a-1)])
    dsimp [c,aspectC]
    nlinarith only [H,mul_inv_cancel₀ ap.ne']
  have hq : 0 ≤ q := div_nonneg hm (by positivity)
  have hα : 0 < alpha := by norm_num [alpha]
  have hA : 0 < (1-alpha)*c := mul_pos (by norm_num [alpha]) (by linarith)
  have ht : 0 ≤ t := div_nonneg (by nlinarith [sq_nonneg (c-1)]) (by positivity)
  have hE : 0 ≤ E := by
    have L := rectangle_lower zero_lt_one zero_lt_one hm green
    have D := lineBound_zero_penalty hm
    simp only [mul_one,one_pow,div_one] at L
    dsimp [E]
    linarith only [L,D,sq_nonneg (Real.pi/2)]
  have cert := near_certificate concrete_frequencies (concrete_trials m) hE hm ha.le ha'.le
  have wt := sector_weights ha.le ha'.le
  have L := low_sector hc hm (form_side_pos l) (form_mass_pos l)
    (square_lower_form hm green l) (le_refl E) cert.1 wt.1 wt.2.1
  have hp : 0 ≤ m*((1-alpha)*h+alpha/(2*h))/((1-alpha)*c) :=
    div_nonneg (mul_nonneg hm (add_nonneg (mul_nonneg (by norm_num [alpha]) hh.le)
      (div_nonneg hα.le (by positivity)))) hA.le
  have R := high_sector (by linarith : 0 < c) (form_mass_pos r) (le_refl E)
    (high _ hp r modeR) cert.2 (aspectC_eq a ap) hh
  have X := opposite_cross hl hr hw hq
  have cross := mixed_energy_penalty (s := aspectS a)
    (cross := -(mixedForm 1 l r+q*mixedForm 3 l r)) X.1 X.2.1 ht (mul_nonneg hα.le (by linarith : 0 ≤ c))
    wt.2.2 (by simpa only [neg_sq] using X.2.2)
  have hn := (opposite_forms hl hr hw 0).2.2
  change mixedForm 0 l r = -mixedForm 0 l r at hn
  have N : squareForm 0 (l+r) = squareForm 0 l+squareForm 0 r := by unfold mixedForm at hn; linarith
  change E*squareForm 0 (l+r) ≤ shapeCost c h m (aspectS a) q (l+r)
  rw [N,opposite_cost hl hr hw]
  change E*squareForm 0 l ≤ c*gradSum l+h*m*sideSum l-t*shiftedForm q d l at L
  change E*squareForm 0 r ≤ c*gradSum r+h*m*sideSum r-alpha*c*shiftedForm q d r at R
  linarith only [L,R,cross]

private theorem all_character_comparison (green : GreenCancellation 1 1) (high : HighCharacterBound)
    {m a : ℝ} (hm : 0 ≤ m) (ha : 1 < a) (ha' : a < 8/5) (j : squareSpace) :
    (lowestEigenvalueSq m 1 1-m^2)*squareForm 0 j ≤
      shapeCost (aspectC a) (aspectH a) m (aspectS a) (m/(2*aspectH a)) j := by
  let l := mode squareTurn 1 j
  let r := mode squareTurn (-1) j
  let u := mode squareTurn Complex.I j
  let v := mode squareTurn (-Complex.I) j
  have L : squareTurn l = l := by simpa [l] using square_character_mode (w := 1) (by norm_num) j
  have R : squareTurn r = -r := by
    exact (square_character_mode (w := -1) (by norm_num) j).trans (neg_one_smul ℂ r)
  have U : squareTurn u = Complex.I • u := square_character_mode (by norm_num [Complex.I_sq,pow_succ]) j
  have V : squareTurn v = -(Complex.I • v) := by
    exact (square_character_mode (w := -Complex.I) (by norm_num [Complex.I_sq,pow_succ]) j).trans (neg_smul Complex.I v)
  have C₁ := opposite_comparison (w := 1) green high (L.trans (one_smul ℂ l).symm)
    (by simpa only [one_smul] using R) (by intro k z; rw [one_smul]) (Or.inl R) hm ha ha'
  have C₂ := opposite_comparison green high U V squareForm_I (Or.inr V) hm ha ha'
  have h₁ : squareTurn (squareTurn (l+r)) = l+r := by simp only [map_add,L,R,map_neg,neg_neg]
  have h₂ : squareTurn (squareTurn (u+v)) = -(u+v) := by
    simp only [map_add,U,V,map_neg,map_smul,smul_neg,neg_neg,smul_smul,Complex.I_mul_I,neg_one_smul ℂ,neg_add]
  have decomp : (l+r)+(u+v) = j := by
    rw [← four_modes squareTurn j]
    change _ = l+u+r+v
    abel
  have Q (k) : squareForm k j = squareForm k (l+r)+squareForm k (u+v) :=
    decomp ▸ central_split h₁ h₂ k
  unfold shapeCost gradSum sideSum at *
  simp only [Q]
  linarith only [C₁,C₂]

private theorem model_cost {a : ℝ} (ha : 0 < a) (m : ℝ) (j : squareSpace) :
    modelNumerator m a a⁻¹ j.val = m^2*squareForm 0 j+
      shapeCost (aspectC a) (aspectH a) m (aspectS a) (m/(2*aspectH a)) j := by
  obtain ⟨N,X,Y,P,T⟩ := form_vals j
  have h : 0 < a^2+1 := by positivity
  simp only [modelNumerator,shapeCost,gradSum,sideSum,N,X,Y,P,T,aspectC,aspectH,aspectS]
  field_simp
  ring

theorem near_of_high_character (green : GreenCancellation 1 1) (high : HighCharacterBound)
    {m a : ℝ} (hm : 0 ≤ m) (ha : 1 < a) (ha' : a < 8/5) :
    lowestEigenvalueSq m 1 1 ≤ lowestEigenvalueSq m a a⁻¹ := by
  have ap : 0 < a := by linarith
  apply le_csInf (rayleigh_nonempty m ap (inv_pos.mpr ap))
  intro e he
  rw [rayleigh_square_model ap (inv_pos.mpr ap) (green_of_square green ap (inv_pos.mpr ap))] at he
  obtain ⟨j,hN,rfl⟩ := he
  apply (le_div_iff₀ hN).mpr
  rw [model_cost ap,← (form_vals j).1]
  linarith only [all_character_comparison green high hm ha ha' j]

theorem rectangle_of_square_estimates (green : GreenCancellation 1 1) (high : HighCharacterBound) :
    type_of% @OMA.S_arxiv_2103_08881.main :=
  square_reduction green (fun _ _ => near_of_high_character green high)

end DiracRectangle

namespace DiracRectangle

open Set MeasureTheory MeasureTheory.Measure OMA.S_arxiv_2103_08881

noncomputable abbrev squareSide := volume.restrict (sideInterval 1)

theorem vector_primitive_ac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℝ → E} {a b c : ℝ} (hd : IntervalIntegrable d volume a b) (hc : c ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun t => ∫ s in c..t, d s) a b := by
  have H := hd.norm.absolutelyContinuousOnInterval_intervalIntegral hc
  rw [absolutelyContinuousOnInterval_iff] at H ⊢
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := H ε hε
  refine ⟨δ,hδ,fun I hi hlen => lt_of_le_of_lt (Finset.sum_le_sum fun i hit => ?_) (H I hi hlen)⟩
  have hs := hd.mono_set (uIcc_subset_uIcc hc (hi.1 i hit).1)
  have ht := hd.mono_set (uIcc_subset_uIcc hc (hi.1 i hit).2)
  rw [dist_eq_norm,Real.dist_eq,intervalIntegral.integral_interval_sub_left hs ht,
    intervalIntegral.integral_interval_sub_left hs.norm ht.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

private theorem measurable_row_primitive {d : SpinorField} (hd : Measurable d) (a : ℝ) :
    Measurable (fun z : ℝ × ℝ => ∫ s in a..z.2, d (z.1,s)) := by
  let F (z : (ℝ × ℝ) × ℝ) := d (z.1.1,z.2)
  have hF : StronglyMeasurable F :=
    (hd.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  let A := {z : (ℝ × ℝ) × ℝ | a < z.2 ∧ z.2 ≤ z.1.2}
  let B := {z : (ℝ × ℝ) × ℝ | z.1.2 < z.2 ∧ z.2 ≤ a}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
  have hB : MeasurableSet B := (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)
  have h := ((hF.indicator hA).integral_prod_right' (ν := volume)).sub
    ((hF.indicator hB).integral_prod_right' (ν := volume))
  convert h.measurable using 1
  funext z
  change _ = (∫ s, (Ioc a z.2).indicator (fun t => d (z.1,t)) s) -
    ∫ s, (Ioc z.2 a).indicator (fun t => d (z.1,t)) s
  rw [integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioc]
  rfl

set_option maxHeartbeats 1500000 in
/-- A jointly measurable choice of the continuous vertical representatives, including
both endpoint values. Averaging the difference from the primitive recovers the
integration constant on each good row because the interval has length one. -/
theorem square_rows (j : squareSpace) :
    ∃ f : SpinorField, Measurable f ∧ f =ᵐ[rectangleMeasure 1 1] j.val.1 ∧
      ∀ᵐ x ∂squareSide,
        AbsolutelyContinuousOnInterval (fun t => f (x,t)) (-(1/2)) (1/2) ∧
        (∀ᵐ t ∂squareSide, HasDerivAt (fun s => f (x,s)) (j.val.2.2 (x,t)) t) ∧
        (f (x,-(1/2))).2 = (f (x,-(1/2))).1 ∧
        (f (x,1/2)).2 = -(f (x,1/2)).1 ∧
        (∫ t, fluxY (j.val.1 (x,t)) (j.val.2.2 (x,t)) ∂squareSide) =
          normSq (f (x,-(1/2))) + normSq (f (x,1/2)) := by
  let a : ℝ := -(1/2)
  let b : ℝ := 1/2
  have hab : a ≤ b := by norm_num [a,b]
  obtain ⟨hu,_,hd,_,hT⟩ := j.property
  let u := hu.1.mk j.val.1
  let d := hd.1.mk j.val.2.2
  have hU : Measurable u := hu.1.stronglyMeasurable_mk.measurable
  have hD : Measurable d := hd.1.stronglyMeasurable_mk.measurable
  let P := fun z : ℝ × ℝ => ∫ s in a..z.2, d (z.1,s)
  have hP : Measurable P := measurable_row_primitive hD a
  let C := fun x => ∫ t, u (x,t)-P (x,t) ∂squareSide
  have hC : Measurable C := (hU.sub hP).stronglyMeasurable.integral_prod_right'.measurable
  let f := fun z : ℝ × ℝ => C z.1 + P z
  have hf : Measurable f := (hC.comp measurable_fst).add hP
  have eu : j.val.1 =ᵐ[rectangleMeasure 1 1] u := hu.1.ae_eq_mk
  have ed : j.val.2.2 =ᵐ[rectangleMeasure 1 1] d := hd.1.ae_eq_mk
  rw [rectangle_prod] at eu ed
  have good : ∀ᵐ x ∂squareSide, (∀ᵐ t ∂squareSide, f (x,t) = j.val.1 (x,t)) ∧
      AbsolutelyContinuousOnInterval (fun t => f (x,t)) a b ∧
      (∀ᵐ t ∂squareSide, HasDerivAt (fun s => f (x,s)) (j.val.2.2 (x,t)) t) ∧
      (f (x,a)).2 = (f (x,a)).1 ∧ (f (x,b)).2 = -(f (x,b)).1 ∧
      (∫ t, fluxY (j.val.1 (x,t)) (j.val.2.2 (x,t)) ∂squareSide) =
        normSq (f (x,a)) + normSq (f (x,b)) := by
    filter_upwards [hT,(memLp_slices hu).1,(memLp_slices hd).1,ae_ae_of_ae_prod eu,
      ae_ae_of_ae_prod ed] with x ht hu' hd' hux hdx
    obtain ⟨v,hv,hg,hw,he⟩ := line_boundary_mass zero_le_one false ht hu' hd'
    have hI := ht.1
    have H (t : ℝ) (ht' : t ∈ Icc a b) : P (x,t) = ∫ s in a..t, j.val.2.2 (x,s) := by
      apply intervalIntegral.integral_congr_ae
      have hh := (ae_restrict_iff' measurableSet_Ioo).mp hdx
      filter_upwards [hh,show ∀ᵐ s : ℝ ∂volume, s ≠ b from volume.ae_ne b] with s h hb hs
      rw [uIoc_of_le ht'.1] at hs
      exact (h ⟨hs.1,lt_of_le_of_ne (hs.2.trans ht'.2) hb⟩).symm
    have hmem : ∀ᵐ t ∂squareSide, t ∈ Ioo a b := ae_restrict_mem measurableSet_Ioo
    have hx : C x = v := by
      have E : ∀ᵐ t ∂squareSide, u (x,t)-P (x,t) = v := by
        filter_upwards [hux,hg,hmem] with t h₁ h₂ h₃
        change j.val.1 (x,t) = u (x,t) at h₁
        rw [← h₁,H t (Ioo_subset_Icc_self h₃),h₂]
        abel
      change (∫ t, u (x,t)-P (x,t) ∂squareSide) = v
      rw [integral_congr_ae E,integral_const]
      norm_num [squareSide,sideInterval,Measure.real,Real.volume_Ioo]
    have hdI : IntervalIntegrable (fun s => d (x,s)) volume a b := by
      apply (intervalIntegrable_congr_ae _).mp hI
      rw [uIoc_of_le hab,← restrict_Ioo_eq_restrict_Ioc]
      exact hdx
    have fa : f (x,a) = v := by simp [f,P,hx]
    have fb : f (x,b) = v+∫ s in a..b, j.val.2.2 (x,s) := by
      dsimp only [f]; rw [hx,H b ⟨hab,le_rfl⟩]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · filter_upwards [hg,hmem] with t h h'
      exact (congrArg₂ (·+·) hx (H t (Ioo_subset_Icc_self h'))).trans h.symm
    · change AbsolutelyContinuousOnInterval ((fun _ : ℝ => C x) + (fun t => ∫ s in a..t, d (x,s))) a b
      exact (show AbsolutelyContinuousOnInterval (fun _ : ℝ => C x) a b from
        contDiff_const.contDiffOn.absolutelyContinuousOnInterval).add
          (vector_primitive_ac (c := a) hdI left_mem_uIcc)
    · filter_upwards [ae_restrict_of_ae (s := sideInterval 1) hdI.ae_hasDerivAt_integral,
        hdx,hmem] with t ht' he' hm
      change HasDerivAt (fun r => C x + ∫ s in a..r, d (x,s)) (j.val.2.2 (x,t)) t
      apply HasDerivAt.congr_deriv _ (show d (x,t) = _ from he'.symm)
      exact (ht' (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hm) a (by simp)).const_add (C x)
    · rw [fa]; exact hv.trans (one_mul _)
    · rw [fb]; exact hw.trans (neg_one_mul _)
    · rw [fa,fb]; exact he
  refine ⟨f,hf,?_,good.mono fun _ h => h.2⟩
  rw [rectangle_prod]
  apply Filter.EventuallyEq.trans _ eu.symm
  apply (ae_prod_iff_ae_ae (measurableSet_eq_fun hf hU)).mpr
  filter_upwards [good,ae_ae_of_ae_prod eu] with x h he
  filter_upwards [h.1,he] with t A B using A.trans B

end DiracRectangle

namespace DiracRectangle

open Set MeasureTheory OMA.S_arxiv_2103_08881

set_option maxHeartbeats 1500000 in
private theorem ac_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (hab : a ≤ b) {F D : ℝ → E}
    (hF : AbsolutelyContinuousOnInterval F a b) (hD : IntervalIntegrable D volume a b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt F (D t) t) :
    ∀ t ∈ Icc a b, F t = F a + ∫ s in a..t, D s := by
  let G := fun t => F t - ∫ s in a..t, D s
  have hg : AbsolutelyContinuousOnInterval G a b :=
    hF.sub (vector_primitive_ac (c := a) hD left_mem_uIcc)
  obtain ⟨c,hc⟩ := hg.const_of_ae_hasDerivAt_zero (by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hd,hD.ae_hasDerivAt_integral,
      volume.ae_ne a,volume.ae_ne b] with t H H' h₁ h₂ ht
    have Ht : t ∈ Icc a b := by rwa [uIcc_of_le hab] at ht
    change HasDerivAt (F - fun x => ∫ s in a..x, D s) 0 t
    simpa only [sub_self] using
      (H ⟨lt_of_le_of_ne Ht.1 h₁.symm,lt_of_le_of_ne Ht.2 h₂⟩).sub (H' ht a (by simp)))
  intro t ht
  have H := (hc t (by rwa [uIcc_of_le hab])).trans (hc a (by simp)).symm
  simpa [G,sub_eq_iff_eq_add] using H

set_option maxHeartbeats 1500000 in
/-- Scalar localization preserves each endpoint subspace and differentiates by
the product rule on the original almost-everywhere line representative. -/
theorem cutoff_trace {a : ℝ} (ha : 0 ≤ a) {u d : ℝ → Spinor} {k l : ℂ}
    (h : HasLineTraces a u d k l) {g g' : ℝ → ℝ}
    (hg : AbsolutelyContinuousOnInterval g (-(a/2)) (a/2))
    (hg' : ∀ t, HasDerivAt g (g' t) t)
    (hi : IntervalIntegrable (fun t => g' t • u t + g t • d t) volume (-(a/2)) (a/2)) :
    HasLineTraces a (fun t => g t • u t) (fun t => g' t • u t + g t • d t) k l := by
  let A := -(a/2)
  let B := a/2
  have hab : A ≤ B := by dsimp [A,B]; linarith
  obtain ⟨hI,v,hv,hu,hw⟩ := h
  let U := fun t => v + ∫ s in A..t, d s
  have hU : AbsolutelyContinuousOnInterval U A B :=
    (show AbsolutelyContinuousOnInterval (fun _ : ℝ => v) A B from
      contDiff_const.contDiffOn.absolutelyContinuousOnInterval).add
        (vector_primitive_ac (c := A) hI left_mem_uIcc)
  have hder : ∀ᵐ t ∂volume.restrict (sideInterval a),
      HasDerivAt (fun s => g s • U s) (g' t • u t + g t • d t) t := by
    filter_upwards [hu,ae_restrict_of_ae (s := sideInterval a) hI.ae_hasDerivAt_integral,
      ae_restrict_mem (μ := volume) (show MeasurableSet (sideInterval a) from measurableSet_Ioo)]
      with t hut ht hmem
    have hd : HasDerivAt U (d t) t :=
      (ht (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hmem) A left_mem_uIcc).const_add v
    change HasDerivAt (g • U) _ t
    apply ((hg' t).smul hd).congr_deriv
    change g t • d t + g' t • U t = _
    rw [show u t = U t from hut,add_comm]
  have H := ac_primitive hab (hg.smul hU) hi hder
  have val (t : ℝ) (ht : t ∈ Icc A B) : g t • U t =
      g A • v + ∫ s in A..t, g' s • u s + g s • d s := by
    have eq := H t ht
    change g t • U t = g A • (v + ∫ s in A..A, d s) + _ at eq
    simpa only [intervalIntegral.integral_same,add_zero] using eq
  have edge (c : ℝ) {v : Spinor} {k : ℂ} (hv : v.2 = k*v.1) :
      (c • v).2 = k*(c • v).1 := by
    change (c : ℂ)*v.2 = k*((c : ℂ)*v.1)
    rw [hv]; ring
  refine ⟨hi,g A • v,edge _ hv,?_,?_⟩
  · filter_upwards [hu,ae_restrict_mem (μ := volume)
      (show MeasurableSet (sideInterval a) from measurableSet_Ioo)] with t hut ht
    rw [hut]; exact val t (Ioo_subset_Icc_self ht)
  · change (g A • v + _).2 = l*(g A • v + _).1
    rw [← val B ⟨hab,le_rfl⟩]
    exact edge _ hw

private theorem square_bounded {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    MemLp f ⊤ (rectangleMeasure 1 1) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hf.continuousOn (s := Icc (-(1/2)) (1/2) ×ˢ Icc (-(1/2)) (1/2)))
  apply memLp_top_of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo.prod measurableSet_Ioo :
    MeasurableSet (sideInterval 1 ×ˢ sideInterval 1))] with z hz
  exact hC z (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hz)

theorem cutoff_square (j : squareSpace) {g gx gy : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hx : Continuous gx) (hy : Continuous gy)
    (hX : ∀ s t, HasDerivAt (fun r => g (r,t)) (gx (s,t)) s)
    (hY : ∀ s t, HasDerivAt (fun r => g (s,r)) (gy (s,t)) t) :
    IsDiracDomain 1 1 (g • j.val.1) (gx • j.val.1 + g • j.val.2.1)
      (gy • j.val.1 + g • j.val.2.2) := by
  obtain ⟨hu,hdx,hdy,htx,hty⟩ := j.property
  have b := square_bounded hg.continuous
  have X : MemLp (gx • j.val.1 + g • j.val.2.1) 2 (rectangleMeasure 1 1) :=
    (hu.smul (square_bounded hx)).add (hdx.smul b)
  have Y : MemLp (gy • j.val.1 + g • j.val.2.2) 2 (rectangleMeasure 1 1) :=
    (hu.smul (square_bounded hy)).add (hdy.smul b)
  have I {f : ℝ → Spinor} (h : MemLp f 2 (volume.restrict (sideInterval 1))) :
      IntervalIntegrable f volume (-(1/2)) (1/2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num),IntegrableOn,
      ← restrict_Ioo_eq_restrict_Ioc]
    let : IsFiniteMeasure (volume.restrict (sideInterval 1)) := ⟨by simp [sideInterval]⟩
    exact h.integrable (by norm_num)
  refine ⟨hu.smul b,X,Y,?_,?_⟩
  · filter_upwards [htx,(memLp_slices X).2] with t ht hi
    exact cutoff_trace zero_le_one ht
      ((hg.comp (contDiff_id.prodMk contDiff_const)).contDiffOn.absolutelyContinuousOnInterval)
      (fun s => hX s t) (I hi)
  · filter_upwards [hty,(memLp_slices Y).1] with s ht hi
    exact cutoff_trace zero_le_one ht
      ((hg.comp (contDiff_const.prodMk contDiff_id)).contDiffOn.absolutelyContinuousOnInterval)
      (hY s) (I hi)

private noncomputable def baseBump : ContDiffBump (0 : ℝ) := ⟨1,3/2,by norm_num,by norm_num⟩

private noncomputable def cornerFactor (r t : ℝ) := baseBump ((t+1/2)/r)

noncomputable def cornerWeight (r : ℝ) (z : ℝ × ℝ) :=
  1-cornerFactor r z.1*cornerFactor r z.2

private theorem factor_smooth (r : ℝ) : ContDiff ℝ 2 (cornerFactor r) :=
  (baseBump.contDiff (n := 2)).comp (show ContDiff ℝ 2 (fun t : ℝ => (t+1/2)/r) by fun_prop)

private theorem factor_range (r t : ℝ) : cornerFactor r t ∈ Icc 0 1 :=
  ⟨baseBump.nonneg,baseBump.le_one⟩

private theorem factor_out {r t : ℝ} (hr : 0 < r) (ht : 2*r ≤ t+1/2) :
    cornerFactor r t = 0 ∧ deriv (cornerFactor r) t = 0 := by
  have H (s : ℝ) (hs : 3/2*r < s+1/2) : cornerFactor r s = 0 := by
    apply baseBump.zero_of_le_dist
    rw [Real.dist_0_eq_abs]
    exact ((le_div_iff₀ hr).2 hs.le).trans (le_abs_self _)
  have he : cornerFactor r =ᶠ[nhds t] (fun _ => 0) := by
    filter_upwards [lt_mem_nhds (show 3/2*r-1/2 < t by linarith)] with s hs using H s (by linarith)
  exact ⟨he.eq_of_nhds,he.deriv_eq.trans (deriv_const _ _)⟩

private theorem factor_slope_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ r > 0, ∀ t,
    |deriv (cornerFactor r) t| ≤ C/r := by
  obtain ⟨C,hC⟩ := baseBump.hasCompactSupport.deriv.exists_bound_of_continuous
    ((baseBump.contDiff (n := 1)).continuous_deriv (by norm_num))
  refine ⟨C,(norm_nonneg _).trans (hC 0),?_⟩
  intro r hr t
  have h := (baseBump.contDiff (n := 1)).differentiable (by norm_num) ((t+1/2)/r)
  have h' := h.hasDerivAt.comp t (((hasDerivAt_id t).add_const (1/2)).div_const r)
  change |deriv (fun s => baseBump ((s+1/2)/r)) t| ≤ _
  rw [show deriv (fun s => baseBump ((s+1/2)/r)) t = _ from h'.deriv,abs_mul,abs_div,
    abs_one,abs_of_pos hr]
  simpa only [one_div,div_eq_mul_inv,one_mul,Real.norm_eq_abs] using
    mul_le_mul_of_nonneg_right (hC ((t+1/2)/r)) (inv_nonneg.mpr hr.le)

private noncomputable def cornerSlope (r : ℝ) (z : ℝ × ℝ) :=
  -(deriv (cornerFactor r) z.1)*cornerFactor r z.2

theorem corner_weight_domain (j : squareSpace) (r : ℝ) :
    IsDiracDomain 1 1 (cornerWeight r • j.val.1)
      (cornerSlope r • j.val.1 + cornerWeight r • j.val.2.1)
      ((fun z : ℝ × ℝ => cornerSlope r z.swap) • j.val.1 + cornerWeight r • j.val.2.2) := by
  have h := factor_smooth r
  have H : Continuous (cornerSlope r) :=
    ((h.continuous_deriv (by norm_num)).comp continuous_fst).neg.mul (h.continuous.comp continuous_snd)
  refine cutoff_square j ?_ H (H.comp continuous_swap) ?_ ?_
  · unfold cornerWeight
    exact contDiff_const.sub (((h.of_le (m := 1) (by norm_num)).comp contDiff_fst).mul
      ((h.of_le (m := 1) (by norm_num)).comp contDiff_snd))
  · intro s t
    have d := ((h.differentiable (by norm_num)) s).hasDerivAt.mul_const (cornerFactor r t)
    simpa [cornerWeight,cornerSlope] using (hasDerivAt_const s (1 : ℝ)).fun_sub d
  · intro s t
    have d := ((h.differentiable (by norm_num)) t).hasDerivAt.const_mul (cornerFactor r s)
    simpa [cornerWeight,cornerSlope,mul_comm] using (hasDerivAt_const t (1 : ℝ)).fun_sub d

theorem corner_weight_zero {r : ℝ} (hr : 0 < r) {z : ℝ × ℝ}
    (hz : z ∈ cornerInterval 1 r ×ˢ cornerInterval 1 r) : cornerWeight r z = 0 := by
  have H (t : ℝ) (ht : t ∈ cornerInterval 1 r) : cornerFactor r t = 1 := by
    apply baseBump.one_of_mem_closedBall
    change dist ((t+1/2)/r) 0 ≤ 1
    rw [Real.dist_0_eq_abs,abs_le]
    obtain ⟨h₁,h₂⟩ := ht
    constructor
    · apply (le_div_iff₀ hr).mpr; linarith
    · apply (div_le_iff₀ hr).mpr; linarith
  simp [cornerWeight,H z.1 hz.1,H z.2 hz.2]

private theorem corner_outside {r : ℝ} (hr : 0 < r) {z : ℝ × ℝ}
    (hz : z ∈ sideInterval 1 ×ˢ sideInterval 1)
    (h : z ∉ cornerInterval 1 (2*r) ×ˢ cornerInterval 1 (2*r)) :
    cornerWeight r z = 1 ∧ cornerSlope r z = 0 ∧ cornerSlope r z.swap = 0 := by
  have hor : 2*r ≤ z.1+1/2 ∨ 2*r ≤ z.2+1/2 := by
    by_contra! hh
    exact h ⟨⟨hz.1.1,by linarith [hh.1]⟩,⟨hz.2.1,by linarith [hh.2]⟩⟩
  rcases hor with hx|hy
  · obtain ⟨hu,hd⟩ := factor_out hr hx
    simp [cornerWeight,cornerSlope,hu,hd]
  · obtain ⟨hu,hd⟩ := factor_out hr hy
    simp [cornerWeight,cornerSlope,hu,hd]

private theorem localized_mass {r C : ℝ} (hr : r ≤ 1) {f : SpinorField}
    (hf : MemLp f 2 (rectangleMeasure 1 1)) {g : ℝ × ℝ → ℝ}
    (hg : MemLp (g • f) 2 (rectangleMeasure 1 1))
    (hC : ∀ z, |g z| ≤ C)
    (hz : ∀ z ∈ sideInterval 1 ×ˢ sideInterval 1,
      z ∉ cornerInterval 1 r ×ˢ cornerInterval 1 r → g z = 0) :
    (∫ z, ‖g z • f z‖^2 ∂rectangleMeasure 1 1) ≤ C^2*(∫ z, ‖f z‖^2 ∂cornerMeasure 1 1 r) := by
  let S := cornerInterval 1 r ×ˢ cornerInterval 1 r
  let μ := rectangleMeasure 1 1
  have mS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : cornerInterval 1 r ⊆ sideInterval 1 := Ioo_subset_Ioo_right (by linarith)
  have he : μ.restrict S = cornerMeasure 1 1 r := by
    dsimp only [μ]
    rw [rectangleMeasure,Measure.restrict_restrict_of_subset (Set.prod_mono hsub hsub),
      cornerMeasure,Measure.prod_restrict]
    rfl
  have I := (memLp_two_iff_integrable_sq_norm hf.1).mp hf
  have J := (memLp_two_iff_integrable_sq_norm hg.1).mp hg
  rw [← he,← integral_const_mul,← integral_indicator mS]
  apply integral_mono_ae J (((I.const_mul (C^2)).indicator mS))
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo.prod measurableSet_Ioo :
    MeasurableSet (sideInterval 1 ×ˢ sideInterval 1))] with z hmem
  by_cases hin : z ∈ S
  · rw [indicator_of_mem hin]
    change ‖g z • f z‖^2 ≤ C^2*‖f z‖^2
    rw [norm_smul,mul_pow,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hC z) 2) (sq_nonneg _)
  · rw [indicator_of_notMem hin]
    change ‖g z • f z‖^2 ≤ 0
    simp [hz z hmem hin]

private theorem weighted_corner_limits {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr : Filter.Tendsto r l (nhds 0)) (hp : ∀ i, 0 < r i) (hs : ∀ i, 2*r i ≤ 1)
    (j : squareSpace) {g : ι → ℝ × ℝ → ℝ} (hg : ∀ i, Continuous (g i))
    (hz : ∀ i z, z ∈ sideInterval 1 ×ˢ sideInterval 1 →
      z ∉ cornerInterval 1 (2*r i) ×ˢ cornerInterval 1 (2*r i) → g i z = 0) :
    (∀ C : ℝ, (∀ i z, |g i z| ≤ C/(r i)) →
      Filter.Tendsto (fun i => ∫ z, ‖g i z • j.val.1 z‖^2 ∂rectangleMeasure 1 1) l (nhds 0)) ∧
    (∀ f : SpinorField, MemLp f 2 (rectangleMeasure 1 1) → ∀ C : ℝ, (∀ i z, |g i z| ≤ C) →
      Filter.Tendsto (fun i => ∫ z, ‖g i z • f z‖^2 ∂rectangleMeasure 1 1) l (nhds 0)) := by
  have hr' : Filter.Tendsto (fun i => 2*r i) l (nhds 0) := by simpa using hr.const_mul 2
  constructor
  · intro C hC
    have H := corner_cutoff_error hr' (fun i => mul_pos (by norm_num) (hp i)) hs hs j.property
    apply squeeze_zero (fun i => integral_nonneg fun _ => sq_nonneg _) _ (by simpa using H.const_mul (4*C^2))
    intro i
    have e := localized_mass (hs i) j.property.1 (j.property.1.smul (square_bounded (hg i))) (hC i) (hz i)
    convert e using 1
    field_simp
    ring
  · intro f hf C hC
    have H := corner_integral_vanishes hr' hs hs ((memLp_two_iff_integrable_sq_norm hf.1).mp hf)
    apply squeeze_zero (fun i => integral_nonneg fun _ => sq_nonneg _) _ (by simpa using H.const_mul (C^2))
    exact fun i => localized_mass (hs i) hf (hf.smul (square_bounded (hg i))) (hC i) (hz i)

/-- The cutoff vanishes on the lower-left corner square of radius r. Its
product-rule derivative errors and its field error all tend to zero in L². -/
theorem corner_weight_approx {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr : Filter.Tendsto r l (nhds 0)) (hp : ∀ i, 0 < r i) (hs : ∀ i, 2*r i ≤ 1)
    (j : squareSpace) :
    let μ := rectangleMeasure 1 1
    let W := fun i => cornerWeight (r i)
    let X := fun i => cornerSlope (r i)
    let Y := fun i (z : ℝ × ℝ) => cornerSlope (r i) z.swap
    Filter.Tendsto (fun i => ∫ z, ‖W i z • j.val.1 z - j.val.1 z‖^2 ∂μ) l (nhds 0) ∧
    Filter.Tendsto (fun i => ∫ z, ‖X i z • j.val.1 z + W i z • j.val.2.1 z - j.val.2.1 z‖^2 ∂μ) l (nhds 0) ∧
    Filter.Tendsto (fun i => ∫ z, ‖Y i z • j.val.1 z + W i z • j.val.2.2 z - j.val.2.2 z‖^2 ∂μ) l (nhds 0) := by
  let W := fun i z => cornerWeight (r i) z - 1
  have cW (i) : Continuous (W i) := by
    unfold W cornerWeight
    have h := (factor_smooth (r i)).continuous
    exact (continuous_const.sub ((h.comp continuous_fst).mul (h.comp continuous_snd))).sub continuous_const
  have cX (i) : Continuous (cornerSlope (r i)) := by
    have h := factor_smooth (r i)
    exact ((h.continuous_deriv (by norm_num)).comp continuous_fst).neg.mul (h.continuous.comp continuous_snd)
  have H (f : SpinorField) (hf : MemLp f 2 (rectangleMeasure 1 1)) :=
    (weighted_corner_limits hr hp hs j cW (fun i z hz he => sub_eq_zero.mpr
      (corner_outside (hp i) hz he).1)).2 f hf 1 (fun i z => by
        dsimp [W,cornerWeight]
        rw [sub_sub_cancel_left,abs_neg,abs_mul,abs_of_nonneg (factor_range _ _).1,
          abs_of_nonneg (factor_range _ _).1]
        exact mul_le_one₀ (factor_range _ _).2 (factor_range _ _).1 (factor_range _ _).2)
  obtain ⟨C,_,hC⟩ := factor_slope_bound
  have X (i) (z : ℝ × ℝ) : |cornerSlope (r i) z| ≤ C/(r i) := by
    rw [cornerSlope,abs_mul,abs_neg,abs_of_nonneg (factor_range _ _).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (factor_range _ _).2).trans (hC _ (hp i) _)
  have ex := (weighted_corner_limits hr hp hs j cX (fun i z hz he =>
    (corner_outside (hp i) hz he).2.1)).1 C X
  have ey := (weighted_corner_limits hr hp hs j (fun i => (cX i).comp continuous_swap)
    (fun i z hz he => (corner_outside (hp i) hz he).2.2)).1 C (fun i z => X i z.swap)
  have A {g : ι → ℝ × ℝ → ℝ} (cg : ∀ i, Continuous (g i))
      {d : SpinorField} (hd : MemLp d 2 (rectangleMeasure 1 1))
      (eg : Filter.Tendsto (fun i => ∫ z, ‖g i z • j.val.1 z‖^2 ∂rectangleMeasure 1 1) l (nhds 0)) :
      Filter.Tendsto (fun i => ∫ z, ‖g i z • j.val.1 z + W i z • d z‖^2 ∂rectangleMeasure 1 1) l (nhds 0) := by
    apply squeeze_zero (fun i => integral_nonneg fun _ => sq_nonneg _) _
      (by simpa using (eg.add (H d hd)).const_mul 2)
    intro i
    have G : MemLp (g i • j.val.1) 2 (rectangleMeasure 1 1) := j.property.1.smul (square_bounded (cg i))
    have D : MemLp (W i • d) 2 (rectangleMeasure 1 1) := hd.smul (square_bounded (cW i))
    have S := G.add D
    have GI := (memLp_two_iff_integrable_sq_norm G.1).mp G
    have DI := (memLp_two_iff_integrable_sq_norm D.1).mp D
    change Integrable (fun z => ‖g i z • j.val.1 z‖^2) _ at GI
    change Integrable (fun z => ‖W i z • d z‖^2) _ at DI
    rw [← integral_add GI DI,← integral_const_mul]
    apply integral_mono ((memLp_two_iff_integrable_sq_norm S.1).mp S) ((GI.add DI).const_mul 2)
    intro z
    let v := g i z • j.val.1 z
    let w := W i z • d z
    change ‖v+w‖^2 ≤ 2*(‖v‖^2+‖w‖^2)
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v w) 2,sq_nonneg (‖v‖-‖w‖)]
  simpa only [Function.comp_apply,W,sub_smul,one_smul,← add_sub_assoc] using
    And.intro (H _ j.property.1) (And.intro (A cX j.property.2.1 ex)
      (A (fun i => (cX i).comp continuous_swap) j.property.2.2.1 ey))

theorem toLp_tendsto_sq {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {l : Filter ι} {f : α → Spinor} {g : ι → α → Spinor}
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (h : Filter.Tendsto (fun i => ∫ z, ‖g i z - f z‖^2 ∂μ) l (nhds 0)) :
    Filter.Tendsto (fun i => (hg i).toLp (g i)) l (nhds (hf.toLp f)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have E (i) : dist ((hg i).toLp (g i)) (hf.toLp f) = Real.sqrt (∫ z, ‖g i z - f z‖^2 ∂μ) := by
    rw [dist_eq_norm,← MemLp.toLp_sub,Lp.norm_toLp,toReal_eLpNorm ((hg i).sub hf).1,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) ((hg i).sub hf).1,Real.sqrt_eq_rpow]
    norm_num
  simpa only [E,Real.sqrt_zero] using! (Real.continuous_sqrt.tendsto 0).comp h

private noncomputable def cutJet (j : squareSpace) (r : ℝ) : squareSpace :=
  ⟨(cornerWeight r • j.val.1,cornerSlope r • j.val.1 + cornerWeight r • j.val.2.1,
    (fun z : ℝ × ℝ => cornerSlope r z.swap) • j.val.1 + cornerWeight r • j.val.2.2),corner_weight_domain j r⟩

noncomputable def squareGreen (j : squareSpace) :=
  ∫ z, greenDensity (j.val.2.1 z) (j.val.2.2 z) ∂rectangleMeasure 1 1

private theorem cutoff_green_limit (j : squareSpace)
    (H : ∀ r > 0, squareGreen (cutJet j r) = 0) : squareGreen j = 0 := by
  let r := fun n : ℕ => ((n : ℝ)+2)⁻¹
  have hr : Filter.Tendsto r Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have hp (n) : 0 < r n := by dsimp [r]; positivity
  have hs (n) : 2*r n ≤ 1 := by
    dsimp [r]; rw [← div_eq_mul_inv]; apply (div_le_one (by positivity)).mpr; linarith [Nat.cast_nonneg (α := ℝ) n]
  let K := fun n => cutJet j (r n)
  have h := corner_weight_approx hr hp hs j
  have X := toLp_tendsto_sq j.property.2.1 (fun n => (K n).property.2.1) h.2.1
  have Y := toLp_tendsto_sq j.property.2.2.1 (fun n => (K n).property.2.2.1) h.2.2
  have L := ((greenPair_continuous (rectangleMeasure 1 1)).tendsto _).comp (X.prodMk_nhds Y)
  simp only [Function.comp_def,greenPair_integral] at L
  change Filter.Tendsto (fun n => squareGreen (K n)) Filter.atTop (nhds (squareGreen j)) at L
  symm
  simpa only [show (fun n => squareGreen (K n)) = fun _ => 0 from funext (fun n => H _ (hp n)),
    tendsto_const_nhds_iff] using L

/-- The field vanishes on an open corner square after n clockwise rotations
of that square. The radius can be different at each corner. -/
def cornerClear (n : ℕ) (j : squareSpace) : Prop :=
  ∃ r > 0, ∀ z ∈ cornerInterval 1 r ×ˢ cornerInterval 1 r,
    j.val.1 ((turnEquiv.symm^[n]) z) = 0

theorem squareGreen_turn (j : squareSpace) : squareGreen (squareTurn j) = squareGreen j := by
  apply Eq.trans _ (rotate_integral 1 1 (fun z => greenDensity (j.val.2.1 z) (j.val.2.2 z)))
  apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change greenDensity (spinPhase (j.val.2.2 (-z.2,z.1))) (-(spinPhase (j.val.2.1 (-z.2,z.1)))) = _
  simp [greenDensity,spinPhase,Complex.mul_re,Complex.mul_im]
  ring

/-- Cancellation on arbitrary jets follows from cancellation on jets whose
field vanishes in a neighborhood of each of the four corners. -/
theorem green_of_clear_corners
    (H : ∀ j : squareSpace, (∀ n < 4, cornerClear n j) → squareGreen j = 0) :
    GreenCancellation 1 1 := by
  let P (n : ℕ) := ∀ j : squareSpace, (∀ k < n, cornerClear k j) → squareGreen j = 0
  have down (n : ℕ) (h : P (n+1)) : P n := by
    intro j hj
    rw [← squareGreen_turn j]
    apply cutoff_green_limit
    intro r hr
    apply h
    intro k hk
    cases k with
    | zero =>
      refine ⟨r,hr,fun z hz => ?_⟩
      change cornerWeight r z • (squareTurn j).val.1 z = 0
      rw [corner_weight_zero hr hz,zero_smul]
    | succ k =>
      obtain ⟨s,hs,hz⟩ := hj k (by omega)
      refine ⟨s,hs,fun z he => ?_⟩
      let t := (turnEquiv.symm^[k]) z
      rw [Function.iterate_succ_apply']
      change cornerWeight r (turnEquiv.symm t) • spinPhase (j.val.1 (turnEquiv (turnEquiv.symm t))) = 0
      rw [turnEquiv.apply_symm_apply,hz z he,map_zero,smul_zero]
  have F : P 0 := down 0 (down 1 (down 2 (down 3 H)))
  intro u x y h
  exact F ⟨(u,x,y),h⟩ (fun n hn => by omega)

/-- Reflection of spinors across a side with trace multiplier k. -/
noncomputable def sideMirror (k : ℂ) : Spinor →L[ℂ] Spinor :=
  ((star k) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod (k • ContinuousLinearMap.fst ℂ ℂ ℂ)

theorem sideMirror_fixed {k : ℂ} (hk : star k*k = 1) (v : Spinor) :
    sideMirror k v = v ↔ v.2 = k*v.1 := by
  constructor
  · intro h
    exact (congrArg Prod.snd h).symm
  · intro h
    apply Prod.ext
    · change star k * v.2 = v.1
      rw [h,← mul_assoc,hk,one_mul]
    · exact h.symm

theorem sideMirror_twice {k : ℂ} (hk : star k*k = 1) (v : Spinor) :
    sideMirror k (sideMirror k v) = v := by
  apply Prod.ext
  · change star k*(k*v.1) = _
    rw [← mul_assoc,hk,one_mul]
  · change k*(star k*v.2) = _
    rw [← mul_assoc,mul_comm k,hk,one_mul]

noncomputable def reflectNormal (J : Spinor →L[ℂ] Spinor) (u : ℝ → Spinor) (t : ℝ) :=
  if t < 0 then J (u (-t)) else u t

noncomputable def reflectDerivative (J : Spinor →L[ℂ] Spinor) (d : ℝ → Spinor) (t : ℝ) :=
  if t < 0 then -J (d (-t)) else d t

/-- Gluing across a flat side, written in the normal coordinate with the
interface at zero. The same primitive passes through the interface and has the
reflected derivative with the required minus sign on the negative half. -/
theorem reflect_normal_primitive {L : ℝ} (hL : 0 ≤ L) {u d : ℝ → Spinor}
    (J : Spinor →L[ℂ] Spinor) (id' : IntervalIntegrable d volume 0 L)
    (fixed : J (u 0) = u 0) (h : ∀ t ∈ Icc 0 L, u t = u 0 + ∫ s in 0..t, d s) :
    IntervalIntegrable (reflectDerivative J d) volume (-L) L ∧
    ∀ t ∈ Icc (-L) L, reflectNormal J u t = u 0 + ∫ s in 0..t, reflectDerivative J d s := by
  have posPart {b : ℝ} (hb : 0 ≤ b) :
      reflectDerivative J d =ᵐ[volume.restrict (uIoc 0 b)] d := by
    rw [uIoc_of_le hb]
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := b))]
      with t ht using if_neg (not_lt.mpr ht.1.le)
  have negPart {b : ℝ} (hb : b ≤ 0) :
      reflectDerivative J d =ᵐ[volume.restrict (uIoc 0 b)] fun s => -J (d (-s)) := by
    rw [uIoc_comm,uIoc_of_le hb]
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := b) (b := 0)),
      ae_restrict_of_ae (s := Ioc b 0) (volume.ae_ne 0)]
      with t ht hn using if_pos (lt_of_le_of_ne ht.2 hn)
  have JI : IntervalIntegrable (fun s => J (d s)) volume 0 L :=
    ⟨J.integrable_comp id'.1,J.integrable_comp id'.2⟩
  have negI : IntervalIntegrable (fun s => -J (d (-s))) volume 0 (-L) := by
    simpa only [neg_zero,Pi.neg_def] using ((IntervalIntegrable.iff_comp_neg).mp JI).neg
  refine ⟨((intervalIntegrable_congr_ae (negPart (neg_nonpos.mpr hL))).mpr negI).symm.trans
    ((intervalIntegrable_congr_ae (posPart hL)).mpr id'),?_⟩
  intro t ht
  by_cases hn : t < 0
  · have hm : -t ∈ Icc 0 L := ⟨neg_nonneg.mpr hn.le,neg_le.mp ht.1⟩
    have hi : IntervalIntegrable d volume 0 (-t) :=
      id'.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le hL]))
    rw [reflectNormal,if_pos hn,h (-t) hm,map_add,fixed,← J.intervalIntegral_comp_comm hi,
      intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp (negPart hn.le)),
      intervalIntegral.integral_neg,intervalIntegral.integral_comp_neg (fun s => J (d s)),neg_zero,intervalIntegral.integral_symm (-t) 0]
  · rw [reflectNormal,if_neg hn,h t ⟨le_of_not_gt hn,ht.2⟩,
      intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp (posPart (le_of_not_gt hn)))]

/-- At a center on the flat side, averaging a reflected spinor with a kernel
even in the normal variable preserves the exact trace multiplier. -/
theorem reflected_average_trace {k : ℂ} (hk : star k*k = 1) {u : SpinorField}
    {w : ℝ × ℝ → ℝ} (hw : ∀ z : ℝ × ℝ, w (-z.1,z.2) = w z)
    (hu : ∀ᵐ z ∂volume, u (-z.1,z.2) = sideMirror k (u z))
    (hi : Integrable (fun z => w z • u z)) :
    let v := ∫ z, w z • u z
    v.2 = k*v.1 := by
  apply (sideMirror_fixed hk _).1
  let J := (sideMirror k).restrictScalars ℝ
  change J (∫ z, w z • u z) = _
  rw [← J.integral_comp_comm hi]
  have N := (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id (volume : Measure ℝ))
  have e : MeasurableEmbedding (id : ℝ → ℝ) := MeasurableEmbedding.id
  apply Eq.trans _ (N.integral_comp (measurableEmbedding_neg.prodMap e) (fun z => w z • u z))
  apply integral_congr_ae
  filter_upwards [hu] with z h
  change J (w z • u z) = w (-z.1,z.2) • u (-z.1,z.2)
  rw [map_smul,hw,h]
  rfl

/-- For a compactly supported row kernel the derivative can be moved from
the kernel to the given weak line derivative. The endpoint terms vanish
whenever the translated kernel is zero at the integration endpoints. -/
theorem row_kernel_derivative {a b s : ℝ} (hab : a ≤ b) {u d : ℝ → Spinor}
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt u (d t) t)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (ha : φ (s-a) = 0) (hb : φ (s-b) = 0)
    (I : IntervalIntegrable (fun t => deriv φ (s-t) • u t) volume a b)
    (J : IntervalIntegrable (fun t => φ (s-t) • d t) volume a b) :
    (∫ t in a..b, deriv φ (s-t) • u t) = ∫ t in a..b, φ (s-t) • d t := by
  let ψ := fun t => φ (s-t)
  have hc : ContDiff ℝ 1 ψ := hφ.comp (contDiff_const.sub contDiff_id)
  have F : AbsolutelyContinuousOnInterval (ψ • u) a b :=
    hc.contDiffOn.absolutelyContinuousOnInterval.smul hu
  let A := fun t => deriv φ (s-t) • u t
  let B := fun t => ψ t • d t
  have H : ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt (ψ • u) ((B-A) t) t := by
    filter_upwards [hd] with t ht
    have dψ : HasDerivAt ψ (-(deriv φ (s-t))) t := by
      simpa only [zero_sub,mul_neg,mul_one,Function.comp_def,Pi.sub_apply,id_eq] using
        ((hφ.differentiable (by norm_num) (s-t)).hasDerivAt.comp t ((hasDerivAt_const t s).sub (hasDerivAt_id t)))
    apply (dψ.smul ht).congr_deriv
    simp [A,B,sub_eq_add_neg]
  have E := ac_primitive hab F (J.sub I) H b ⟨hab,le_rfl⟩
  have E' : (0 : Spinor) = (∫ t in a..b, B t)-(∫ t in a..b, A t) := by
    change φ (s-b) • u b = φ (s-a) • u a + ∫ t in a..b, B t-A t at E
    rw [intervalIntegral.integral_sub (show IntervalIntegrable B volume a b from J)
      (show IntervalIntegrable A volume a b from I)] at E
    simpa only [ha,hb,zero_smul,zero_add] using E
  exact (sub_eq_zero.mp E'.symm).symm

open Filter

private abbrev Plane := ℝ × ℝ

private noncomputable def translated (v : Lp Spinor 2 (volume : Measure Plane)) (t : Plane) :=
  Lp.compMeasurePreserving (fun z => z-t) (measurePreserving_sub_right volume t) v

private theorem translated_continuous (v : Lp Spinor 2 (volume : Measure Plane)) :
    Continuous (translated v) := by
  let G := fun t : Plane => (⟨fun z => z-t,continuous_id.sub continuous_const⟩ : C(Plane,Plane))
  have hG : Continuous G := ContinuousMap.continuous_of_continuous_uncurry G (continuous_snd.sub continuous_fst)
  exact (continuous_const (y := v)).compMeasurePreservingLp hG (fun t => measurePreserving_sub_right volume t) (by norm_num)

private theorem translation_mass {f : SpinorField} (hf : MemLp f 2 volume) (t : Plane) :
    (∫ z, ‖f (z-t)-f z‖^2) = dist (translated (hf.toLp f) t) (hf.toLp f)^2 := by
  let h := hf.comp_measurePreserving (measurePreserving_sub_right volume t)
  change _ = dist (h.toLp _) (hf.toLp f)^2
  rw [dist_eq_norm,← MemLp.toLp_sub,Lp.norm_toLp,toReal_eLpNorm (h.sub hf).1,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) (h.sub hf).1]
  have H := Real.sq_sqrt (integral_nonneg (μ := (volume : Measure Plane)) (fun z => sq_nonneg ‖f (z-t)-f z‖))
  rw [Real.sqrt_eq_rpow] at H
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Function.comp_apply,Pi.sub_apply,one_div] using H.symm

private theorem average_square_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {g : α → Spinor} (hg : MemLp g 2 ν) :
    ‖∫ t, g t ∂ν‖^2 ≤ ∫ t, ‖g t‖^2 ∂ν := by
  let m := ∫ t, ‖g t‖ ∂ν
  have I := (hg.integrable (by norm_num)).norm
  have S := (memLp_two_iff_integrable_sq_norm hg.1).mp hg
  have h := integral_nonneg (μ := ν) (f := fun t => ‖g t‖^2-2*m*‖g t‖+m^2)
    (fun t => by dsimp; nlinarith only [sq_nonneg (‖g t‖-m)])
  have SI : Integrable (fun t => ‖g t‖^2-2*m*‖g t‖) ν := S.sub (I.const_mul _)
  rw [integral_add SI (integrable_const _),
    integral_sub S (I.const_mul _),integral_const_mul,integral_const] at h
  simp only [probReal_univ, one_smul] at h
  nlinarith only [h,pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm (μ := ν) g) 2,
    show (∫ t, ‖g t‖ ∂ν) = m from rfl]

/-- A normalized average of shrinking translates converges in L². The fixed
probability law may in particular be a smooth even product mollifier. -/
theorem square_average_translation_limit {f : SpinorField} (hf : Measurable f)
    (h₂ : MemLp f 2 volume) (ν : Measure Plane) [IsProbabilityMeasure ν]
    {r : ℕ → ℝ} (hr : Tendsto r atTop (nhds 0)) :
    Tendsto (fun n => ∫ z, ‖(∫ t, f (z - r n • t) ∂ν) - f z‖^2) atTop (nhds 0) := by
  let V := h₂.toLp f
  let D := fun t : Plane => dist (translated V t) V^2
  have cD : Continuous D := ((translated_continuous V).dist continuous_const).pow 2
  have D₀ : D 0 = 0 := by
    rw [show D 0 = _ from (translation_mass h₂ 0).symm]
    simp
  have bound (t : Plane) : D t ≤ (2*‖V‖)^2 := by
    apply pow_le_pow_left₀ dist_nonneg
    have H := dist_le_norm_add_norm (translated V t) V
    have N : ‖translated V t‖ = ‖V‖ := Lp.norm_compMeasurePreserving _ _
    linarith
  have limit : Tendsto (fun n => ∫ t : Plane, D (r n • t) ∂ν) atTop (nhds 0) := by
    have hc (n) : Continuous (fun t : Plane => D (r n • t)) := cD.comp (continuous_id.const_smul (r n))
    have H := tendsto_integral_of_dominated_convergence (μ := ν) (f := fun _ => (0 : ℝ))
      (fun _ => (2*‖V‖)^2) (fun n => (hc n).aestronglyMeasurable) (integrable_const _)
      (fun n => Filter.Eventually.of_forall fun t => by
        simpa only [Real.norm_eq_abs,abs_sq,D] using bound (r n • t))
      (Filter.Eventually.of_forall fun t => by
        simpa only [Function.comp_def,zero_smul,D₀] using (cD.tendsto (0 • t)).comp (hr.smul_const t))
    simpa using H
  apply squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) _ limit
  intro n
  let F := fun w : Plane × Plane => f (w.2-r n • w.1) - f w.2
  have mF : Measurable F := (hf.comp (measurable_snd.sub (measurable_fst.const_smul (r n)))).sub
    (hf.comp measurable_snd)
  have I : Integrable (fun w => ‖F w‖^2) (ν.prod volume) := by
    apply (integrable_prod_iff (mF.norm.pow_const 2).aestronglyMeasurable).mpr
    constructor
    · apply Filter.Eventually.of_forall
      intro t
      have h := (h₂.comp_measurePreserving (measurePreserving_sub_right volume (r n • t))).sub h₂
      exact (memLp_two_iff_integrable_sq_norm h.1).mp h
    · simp only [F,Real.norm_eq_abs,abs_sq,translation_mass h₂]
      have h := cD.comp (continuous_id.const_smul (r n))
      apply (integrable_const ((2*‖V‖)^2) : Integrable _ ν).mono' h.aestronglyMeasurable
      apply Filter.Eventually.of_forall
      intro t
      change ‖D (r n • t)‖ ≤ _
      simpa only [D,Real.norm_eq_abs,abs_sq] using bound (r n • t)
  have H : ∀ᵐ z ∂volume,
      ‖(∫ t, f (z-r n • t) ∂ν)-f z‖^2 ≤ ∫ t, ‖F (t,z)‖^2 ∂ν := by
    filter_upwards [I.prod_left_ae] with z hz
    have A : MemLp (fun t => F (t,z)) 2 ν := (memLp_two_iff_integrable_sq_norm ((mF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)).mpr hz
    have AI := A.integrable (by norm_num)
    have B : Integrable (fun t => f (z-r n • t)) ν := by
      simpa only [Pi.add_apply,Pi.add_def,F,sub_add_cancel] using AI.add (integrable_const (f z))
    have R := average_square_le A
    simpa only [F,integral_sub B (integrable_const _),integral_const,probReal_univ,one_smul] using R
  have mA : Measurable (fun z : Plane => ∫ t, f (z-r n • t) ∂ν) :=
    ((hf.comp (measurable_fst.sub (measurable_snd.const_smul (r n)))).stronglyMeasurable.integral_prod_right').measurable
  have J := I.integral_prod_right
  have HI := J.mono' ((mA.sub hf).norm.pow_const 2).aestronglyMeasurable
    (by simpa only [Pi.sub_apply,Real.norm_eq_abs,abs_sq] using H)
  have E := integral_mono_ae HI J H
  rw [← integral_prod_symm _ I,integral_prod _ I] at E
  simpa only [Pi.sub_apply,F,D,V,translation_mass h₂] using E

end DiracRectangle

namespace DiracRectangle

open scoped Classical
open Set MeasureTheory MeasureTheory.Measure Filter OMA.S_arxiv_2103_08881

private noncomputable abbrev lo : ℝ := -(1/2)
private noncomputable abbrev hi : ℝ := 1/2
private abbrev box := sideInterval 1 ×ˢ sideInterval 1
private noncomputable abbrev zeroExt (f : SpinorField) := box.indicator f

private theorem zeroExt_mem {f : SpinorField} (hf : MemLp f 2 (rectangleMeasure 1 1)) :
    MemLp (zeroExt f) 2 volume :=
  (memLp_indicator_iff_restrict (measurableSet_Ioo.prod measurableSet_Ioo)).2 hf

private noncomputable def coordG (i : Fin 4) : Spinor →L[ℝ] ℝ :=
  (![Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ),
     Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ),
     Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ),
     Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)] : Fin 4 → Spinor →L[ℝ] ℝ) i

private noncomputable def coordH (i : Fin 4) : Spinor →L[ℝ] ℝ :=
  (![-(2 • coordG 1),2 • coordG 0,2 • coordG 3,-(2 • coordG 2)] : Fin 4 → Spinor →L[ℝ] ℝ) i

private theorem green_coords (v w : Spinor) :
    (∑ i, coordG i v * coordH i w) = greenDensity v w := by
  simp [Fin.sum_univ_four,coordG,coordH,greenDensity,Complex.mul_re,Complex.mul_im]
  ring

private theorem green_skew (v w : Spinor) : greenDensity v w = -greenDensity w v := by
  simp [greenDensity,Complex.mul_re,Complex.mul_im]; ring

/-- Product integration on two vertical lines. Their top traces belong to one common
line in spinor space, and their bottom traces belong to another. -/
private theorem row_cross {f d g e : ℝ → Spinor}
    (hf : HasLineTraces 1 f d 1 (-1)) (hg : HasLineTraces 1 g e 1 (-1))
    (F : MemLp f 2 squareSide) (D : MemLp d 2 squareSide)
    (G : MemLp g 2 squareSide) (E : MemLp e 2 squareSide) :
    (∫ t, greenDensity (f t) (e t) ∂squareSide) =
      ∫ t, greenDensity (g t) (d t) ∂squareSide := by
  obtain ⟨id,v,hv,ef,hv'⟩ := hf
  obtain ⟨ie,w,hw,eg,hw'⟩ := hg
  let v' := v + ∫ t in lo..hi, d t
  let w' := w + ∫ t in lo..hi, e t
  let T (i : Fin 4) (t : ℝ) := coordG i (d t)*coordH i (g t)+coordG i (f t)*coordH i (e t)
  have I (i) : Integrable (T i) squareSide :=
    (((coordG i).comp_memLp' D).integrable_mul ((coordH i).comp_memLp' G)).add
      (((coordG i).comp_memLp' F).integrable_mul ((coordH i).comp_memLp' E))
  have H (i) : (∫ t, T i t ∂squareSide) = coordG i v'*coordH i w'-coordG i v*coordH i w := by
    obtain ⟨p,hp,p₀,p₁,pd⟩ := project_line (by norm_num : lo ≤ hi) id ef (coordG i)
    obtain ⟨q,hq,q₀,q₁,qd⟩ := project_line (by norm_num : lo ≤ hi) ie eg (coordH i)
    rw [show (∫ t, T i t ∂squareSide) = ∫ t in lo..hi, T i t from side_integral 1 zero_le_one _]
    refine (intervalIntegral.integral_congr_ae ?_).trans ((hp.integral_deriv_mul_eq_sub hq).trans ?_)
    · apply (ae_restrict_iff' measurableSet_uIoc).mp
      filter_upwards [pd,qd] with t a b
      simp only [T,a.1,a.2,b.1,b.2]
    · rw [p₀,p₁,q₀,q₁]
  have sum := congrArg (fun a : Fin 4 → ℝ => ∑ i, a i) (funext H)
  simp only [← integral_finsetSum Finset.univ (fun i _ => I i),Finset.sum_sub_distrib,
    green_coords] at sum
  have P (t) : (∑ i, T i t) = greenDensity (d t) (g t)+greenDensity (f t) (e t) := by
    simp only [T,Finset.sum_add_distrib,green_coords]
  have Z (k : ℂ) (hk : k=1 ∨ k= -1) (a b : Spinor) (ha : a.2=k*a.1) (hb : b.2=k*b.1) :
      greenDensity a b = 0 := by rcases hk with rfl|rfl <;> simp [greenDensity,ha,hb]
  simp only [P,integral_add (green_integrable D G) (green_integrable F E),
    Z _ (Or.inl rfl) _ _ hv hw,Z _ (Or.inr rfl) v' w' hv' hw',sub_self] at sum
  rw [show (fun t => greenDensity (d t) (g t)) = fun t => -greenDensity (g t) (d t) from
    funext fun _ => green_skew _ _,integral_neg] at sum
  linarith

private noncomputable def column (f : SpinorField) (x : ℝ) : ℝ → Spinor :=
  if x ∈ sideInterval 1 then fun y => f (x,y) else 0

private theorem extended_column (f : SpinorField) (x y : ℝ) :
    zeroExt f (x,y) = (sideInterval 1).indicator (column f x) y := by
  by_cases hx : x ∈ sideInterval 1 <;> by_cases hy : y ∈ sideInterval 1 <;>
    simp [Set.indicator,column,hx,hy,box]

private theorem column_good (j : squareSpace) :
    ∀ᵐ x : ℝ ∂volume, HasLineTraces 1 (column j.val.1 x) (column j.val.2.2 x) 1 (-1) ∧
      MemLp (column j.val.1 x) 2 squareSide ∧ MemLp (column j.val.2.2 x) 2 squareSide := by
  have H := j.property.2.2.2.2.and
    (((memLp_slices j.property.1).1).and ((memLp_slices j.property.2.2.1).1))
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp H] with x hx
  by_cases h : x ∈ sideInterval 1
  · simpa only [column,if_pos h] using hx h
  · simp only [column,if_neg h]
    exact ⟨⟨intervalIntegrable_const,0,by simp,by simp,by simp⟩,MemLp.zero,MemLp.zero⟩

private noncomputable def shiftG (h : ℝ) (f : SpinorField) (z : ℝ × ℝ) :=
  f (z+(h,0))

private theorem shift_mem {f : SpinorField} (hf : MemLp f 2 volume) (h : ℝ) :
    MemLp (shiftG h f) 2 volume := hf.comp_measurePreserving (measurePreserving_add_right volume (h,0))

/-- Integration on the vertical rows and translation of the horizontal coordinate
make the two opposite shifts give the same mixed integral. -/
private theorem shift_pair (j : squareSpace) (h : ℝ) :
    let U := zeroExt j.val.1
    let Y := zeroExt j.val.2.2
    (∫ z, greenDensity (shiftG h U z) (Y z)) = ∫ z, greenDensity (shiftG (-h) U z) (Y z) := by
  intro U Y
  have F := zeroExt_mem j.property.1
  have D := zeroExt_mem j.property.2.2.1
  have row (x b : ℝ) :
      (∫ t, greenDensity (U (x,t)) (Y (b,t))) =
        ∫ t, greenDensity (column j.val.1 x t) (column j.val.2.2 b t) ∂squareSide := by
    change _ = ∫ t in sideInterval 1, _
    rw [← integral_indicator (show MeasurableSet (sideInterval 1) from measurableSet_Ioo)]
    apply integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only [U,Y]
    rw [extended_column,extended_column]
    by_cases ht : t ∈ sideInterval 1 <;> simp [ht,greenDensity]
  have C : (∫ z, greenDensity (shiftG h U z) (Y z)) = ∫ z, greenDensity (U z) (shiftG h Y z) := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      integral_prod _ (green_integrable (shift_mem F h) D),integral_prod _ (green_integrable F (shift_mem D h))]
    apply integral_congr_ae
    filter_upwards [column_good j,(measurePreserving_add_right volume h).quasiMeasurePreserving.ae (column_good j)] with x a b
    change (∫ t, greenDensity (U (x+h,t+0)) (Y (x,t))) = ∫ t, greenDensity (U (x,t)) (Y (x+h,t+0))
    simp only [add_zero,row]
    exact row_cross b.1 a.1 b.2.1 b.2.2 a.2.1 a.2.2
  rw [C,← integral_add_right_eq_self (fun z => greenDensity (U z) (shiftG h Y z)) (-h,0)]
  simp [shiftG,add_assoc,← Prod.zero_eq_mk]

private def flatMargin (j : squareSpace) : Prop :=
  ∃ r > 0, ∀ z ∈ box, z.1 < lo+r ∨ hi-r < z.1 → j.val.1 z = 0

private theorem extended_primitive {u d : ℝ → Spinor} {k l : ℂ}
    (ht : HasLineTraces 1 u d k l) {r : ℝ} (hr : 0 < r)
    (hu : ∀ t ∈ sideInterval 1, t < lo+r ∨ hi-r < t → u t = 0) :
    let D := (sideInterval 1).indicator d
    Integrable D ∧ (∀ᵐ t : ℝ ∂volume, (sideInterval 1).indicator u t = ∫ s in lo..t, D s) := by
  intro D
  obtain ⟨hI,v,_,he,_⟩ := ht
  have I : Integrable D := by
    apply (integrable_indicator_iff (show MeasurableSet (sideInterval 1) from measurableSet_Ioo)).2
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : lo ≤ hi),IntegrableOn,
      ← restrict_Ioo_eq_restrict_Ioc] at hI
  let P := fun t => v + ∫ s in lo..t, D s
  have cP : Continuous P := continuous_const.add (I.continuous_primitive lo)
  have eP : ∀ᵐ t ∂squareSide, u t = P t := by
    filter_upwards [he,ae_restrict_mem (μ := volume) (show MeasurableSet (sideInterval 1) from measurableSet_Ioo)] with t h ht
    rw [h]; congr 1
    apply intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
    rw [uIoc_of_le ht.1.le] at hs
    exact (indicator_of_mem (show s ∈ sideInterval 1 from ⟨hs.1,hs.2.trans_lt ht.2⟩) d).symm
  let R := min r (1/4)
  have hR : 0 < R := lt_min hr (by norm_num)
  have hR' : R ≤ r := min_le_left _ _
  have small : R ≤ 1/4 := min_le_right _ _
  have Z (a b : ℝ) (ab : a < b) (hs : Ioo a b ⊆ sideInterval 1)
      (hz : ∀ t ∈ Ioo a b, u t = 0) : EqOn P (fun _ => 0) (Icc a b) := by
    rw [← closure_Ioo ab.ne]
    apply EqOn.closure _ cP continuous_const
    apply Measure.eqOn_of_ae_eq (μ := volume) _ cP.continuousOn continuousOn_const
    · simp [isOpen_Ioo.interior_eq,subset_closure]
    · filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) eP,
        ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b))] with t he ht using he.symm.trans (hz t ht)
  have A := Z lo (lo+R) (by linarith) (Ioo_subset_Ioo_right (by dsimp [lo,hi] at *; linarith))
    (fun t ht => hu t ⟨ht.1,by dsimp [lo,hi] at *; linarith [ht.2]⟩ (Or.inl (by linarith [ht.2])))
    (left_mem_Icc.mpr (by linarith))
  have B := Z (hi-R) hi (by linarith) (Ioo_subset_Ioo_left (by dsimp [lo,hi] at *; linarith))
    (fun t ht => hu t ⟨by dsimp [lo,hi] at *; linarith [ht.1],ht.2⟩ (Or.inr (by linarith [ht.1])))
    (right_mem_Icc.mpr (by linarith))
  have v0 : v = 0 := by simpa [P] using A
  have tot : (∫ s in lo..hi, D s) = 0 := by simpa [P,v0] using B
  refine ⟨I,?_⟩
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp eP] with t ht
  by_cases hm : t ∈ sideInterval 1
  · simpa only [indicator_of_mem hm,P,v0,zero_add] using ht hm
  rw [indicator_of_notMem hm]
  have zeroI (a b : ℝ) (ab : a ≤ b) (dis : ∀ s ∈ Ioc a b, s ∉ sideInterval 1) :
      (∫ s in a..b, D s) = 0 := by
    rw [intervalIntegral.integral_of_le ab]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro s hs
    exact indicator_of_notMem (dis s hs) _
  by_cases ha : t ≤ lo
  · rw [intervalIntegral.integral_symm,zeroI t lo ha (fun _ hs h => hs.2.not_gt h.1),neg_zero]
  · have hb : hi ≤ t := le_of_not_gt (fun h => hm ⟨lt_of_not_ge ha,h⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals (a := lo) (b := hi) (c := t)
      I.intervalIntegrable I.intervalIntegrable,tot,zeroI _ _ hb (fun _ hs h => hs.1.not_gt h.2),add_zero]

private theorem primitive_rows (j : squareSpace) (hm : flatMargin j) :
    let U := zeroExt j.val.1
    let D := zeroExt j.val.2.1
    ∀ᵐ y : ℝ ∂volume, Integrable (fun x => D (x,y)) ∧
      ∀ᵐ x : ℝ ∂volume, U (x,y) = ∫ s in lo..x, D (s,y) := by
  intro U D
  obtain ⟨r,hr,hz⟩ := hm
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp j.property.2.2.2.1] with y H
  by_cases hy : y ∈ sideInterval 1
  · have eq (f : SpinorField) (x : ℝ) :
        zeroExt f (x,y) = (sideInterval 1).indicator (fun s => f (s,y)) x := by
      by_cases hx : x ∈ sideInterval 1 <;> simp [box,indicator,hx,hy]
    simpa only [U,D,eq] using extended_primitive (H hy) hr (fun t ht => hz (t,y) ⟨ht,hy⟩)
  · have eq (f : SpinorField) (x : ℝ) : zeroExt f (x,y) = 0 :=
      indicator_of_notMem (fun h => hy h.2) _
    simp [U,D,eq]

private noncomputable def secant (h : ℝ) (u : SpinorField) :=
  h⁻¹ • (shiftG (h/2) u - shiftG (-(h/2)) u)

private theorem secant_mem {u : SpinorField} (hu : MemLp u 2 volume) (h : ℝ) :
    MemLp (secant h u) 2 volume :=
  ((shift_mem hu _).sub (shift_mem hu _)).const_smul _

private noncomputable def lineLaw : Measure (ℝ × ℝ) :=
  squareSide.map (fun t => (t,(0 : ℝ)))

private theorem law_prob : IsProbabilityMeasure lineLaw := by
  let : IsProbabilityMeasure squareSide := ⟨by norm_num [squareSide,sideInterval,Real.volume_Ioo]⟩
  exact Measure.isProbabilityMeasure_map (measurable_id.prodMk measurable_const).aemeasurable

/-- For a field with a horizontal support margin, its horizontal secant is the
uniform line average of its extended derivative. -/
private theorem average_secant (j : squareSpace) (hm : flatMargin j) {h : ℝ} (hh : 0 < h)
    {d : SpinorField} (md : Measurable d) (ed : zeroExt j.val.2.1 =ᵐ[volume] d) :
    (fun z => ∫ t, d (z-h • t) ∂lineLaw) =ᵐ[volume] secant h (zeroExt j.val.1) := by
  let : IsProbabilityMeasure lineLaw := law_prob
  let U := zeroExt j.val.1
  have FU := zeroExt_mem j.property.1
  let f := FU.1.mk U
  have mf : Measurable f := FU.1.stronglyMeasurable_mk.measurable
  have ef : U =ᵐ[volume] f := FU.1.ae_eq_mk
  let A (z : ℝ × ℝ) := ∫ t, d (z-h • t) ∂lineLaw
  have mA : Measurable A :=
    (md.comp (measurable_fst.sub (measurable_snd.const_smul h))).stronglyMeasurable.integral_prod_right'.measurable
  have ms (k : ℝ) : Measurable (shiftG k f) := mf.comp (measurable_id.add measurable_const)
  have mS : Measurable (secant h f) := ((ms _).sub (ms _)).const_smul _
  have roweq {F G : SpinorField} (H : F =ᵐ[volume] G) :
      ∀ᵐ y : ℝ ∂volume, ∀ᵐ x : ℝ ∂volume, F (x,y) = G (x,y) :=
    ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae H)
  have E : A =ᵐ[volume] secant h f := by
    apply (ae_prod_iff_ae_ae (measurableSet_eq_fun mA mS)).2
    apply (ae_ae_comm (p := fun x y => A (x,y) = secant h f (x,y)) (measurableSet_eq_fun mA mS)).2
    filter_upwards [primitive_rows j hm,roweq ed,roweq ef] with y H eD eU
    let P (x : ℝ) := ∫ s in lo..x, d (s,y)
    have I : Integrable (fun s => d (s,y)) := H.1.congr eD
    have ep : ∀ᵐ x : ℝ ∂volume, f (x,y) = P x := by
      filter_upwards [eU,H.2] with x hx h'
      exact hx.symm.trans (h'.trans (intervalIntegral.integral_congr_ae (eD.mono fun _ he _ => he)))
    have T (k : ℝ) := (measurePreserving_add_right volume k).quasiMeasurePreserving.ae ep
    filter_upwards [T (h/2),T (-(h/2))] with x ha hb
    change A (x,y) = h⁻¹ • (f (x+h/2,y+0)-f (x+ -(h/2),y+0))
    simp only [add_zero,ha,hb,P,intervalIntegral.integral_interval_sub_left I.intervalIntegrable I.intervalIntegrable]
    unfold A lineLaw
    rw [integral_map (μ := squareSide) (φ := fun t : ℝ => (t,(0 : ℝ)))
      (f := fun t => d ((x,y)-h • t)) (measurable_id.prodMk measurable_const).aemeasurable
      ((md.comp (measurable_const.sub (measurable_id.const_smul h))).aestronglyMeasurable)]
    change (∫ t, d (x-h*t,y-h*0) ∂squareSide) = _
    simp only [mul_zero,sub_zero]
    have iEq (g : ℝ → Spinor) : (∫ t, g t ∂squareSide) = ∫ t in lo..hi, g t := by
      rw [intervalIntegral.integral_of_le (by norm_num : lo ≤ hi),squareSide,
        sideInterval,restrict_Ioo_eq_restrict_Ioc]
    rw [iEq]
    rw [intervalIntegral.integral_comp_mul_left (fun s => d (x-s,y)) hh.ne',
      intervalIntegral.integral_comp_sub_left (fun s => d (s,y))]
    congr 2 <;> ring
  have tEq (k : ℝ) := (measurePreserving_add_right volume ((k,0) : ℝ × ℝ)).quasiMeasurePreserving.ae ef
  filter_upwards [E,tEq (h/2),tEq (-(h/2))] with z he ha hb
  exact he.trans (congrArg (fun w : Spinor => h⁻¹ • w) (congrArg₂ (·-·) ha.symm hb.symm))

private theorem flat_green (j : squareSpace) (hm : flatMargin j) : squareGreen j = 0 := by
  let : IsProbabilityMeasure lineLaw := law_prob
  let U := zeroExt j.val.1
  let X := zeroExt j.val.2.1
  let Y := zeroExt j.val.2.2
  have FU := zeroExt_mem j.property.1
  have FX := zeroExt_mem j.property.2.1
  have FY := zeroExt_mem j.property.2.2.1
  let d := FX.1.mk X
  have ed : X =ᵐ[volume] d := FX.1.ae_eq_mk
  have md : Measurable d := FX.1.stronglyMeasurable_mk.measurable
  let r := fun n : ℕ => ((n : ℝ)+2)⁻¹
  have hr : Tendsto r atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have hp (n) : 0 < r n := by dsimp [r]; positivity
  have H := square_average_translation_limit md (FX.ae_eq ed) lineLaw hr
  have E (n) := average_secant j hm (hp n) md ed
  have M (n) := secant_mem FU (r n)
  have L := toLp_tendsto_sq FX M (H.congr fun n => integral_congr_ae (by
    filter_upwards [E n,ed] with z h h' using congrArg (fun w : Spinor => ‖w‖^2) (congrArg₂ (·-·) h h'.symm)))
  have C := ((greenPair_continuous (volume : Measure (ℝ × ℝ))).tendsto _).comp
    (L.prodMk_nhds (tendsto_const_nhds (x := FY.toLp Y)))
  simp only [Function.comp_def,greenPair_integral] at C
  have Z (n) : (∫ z, greenDensity (secant (r n) U z) (Y z)) = 0 := by
    let k := r n/2
    have e (z) : greenDensity (secant (r n) U z) (Y z) =
        (r n)⁻¹*(greenDensity (shiftG k U z) (Y z)-greenDensity (shiftG (-k) U z) (Y z)) := by
      change greenDensity ((r n)⁻¹ • (shiftG k U z-shiftG (-k) U z)) (Y z) = _
      simp [greenDensity,Complex.mul_re,Complex.mul_im,k]; ring
    simp_rw [e]
    rw [integral_const_mul,integral_sub (green_integrable (shift_mem FU _) FY)
      (green_integrable (shift_mem FU _) FY),shift_pair j k,sub_self,mul_zero]
  have V : (∫ z, greenDensity (X z) (Y z)) = 0 := by
    change Tendsto (fun n => ∫ z, greenDensity (secant (r n) U z) (Y z)) atTop
      (nhds (∫ z, greenDensity (X z) (Y z))) at C
    symm
    simpa only [Z,tendsto_const_nhds_iff] using C
  rw [← V]
  unfold squareGreen rectangleMeasure
  rw [← integral_indicator (show MeasurableSet box from measurableSet_Ioo.prod measurableSet_Ioo)]
  apply integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ box <;> simp [X,Y,indicator,hz,greenDensity]

private theorem common_clear {j : squareSpace} (hj : ∀ n < 4, cornerClear n j) :
    ∃ r > 0, r ≤ 1/8 ∧ ∀ z ∈ box, (z.1 < lo+r ∨ hi-r < z.1) →
      (z.2 < lo+r ∨ hi-r < z.2) → j.val.1 z = 0 := by
  obtain ⟨a,ha,A⟩ := hj 0 (by decide)
  obtain ⟨b,hb,B⟩ := hj 1 (by decide)
  obtain ⟨c,hc,C⟩ := hj 2 (by decide)
  obtain ⟨d,hd,D⟩ := hj 3 (by decide)
  let r := min (min a b) (min (min c d) (1/8))
  have small : r ≤ min c d := (min_le_right _ _).trans (min_le_left _ _)
  have ra : r ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have rb : r ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have rc : r ≤ c := small.trans (min_le_left _ _)
  have rd : r ≤ d := small.trans (min_le_right _ _)
  refine ⟨r,lt_min (lt_min ha hb) (lt_min (lt_min hc hd) (by norm_num)),
    (min_le_right _ _).trans (min_le_right _ _),?_⟩
  rintro ⟨x,y⟩ ⟨⟨xl,xh⟩,⟨yl,yh⟩⟩ (hx|hx) (hy|hy)
  all_goals change lo < x at xl; change x < hi at xh; change lo < y at yl; change y < hi at yh
  all_goals dsimp only [Prod.fst,Prod.snd] at hx hy
  · exact A (x,y) ⟨⟨xl,by dsimp [lo,hi] at *; linarith⟩,⟨yl,by dsimp [lo,hi] at *; linarith⟩⟩
  · have H := B (-y,x) ⟨⟨by dsimp [lo,hi] at *; linarith,by dsimp [lo,hi] at *; linarith⟩,
        ⟨xl,by dsimp [lo,hi] at *; linarith⟩⟩
    change j.val.1 (x,- -y) = 0 at H
    simpa only [neg_neg] using H
  · have H := D (y,-x) ⟨⟨yl,by dsimp [lo,hi] at *; linarith⟩,
        ⟨by dsimp [lo,hi] at *; linarith,by dsimp [lo,hi] at *; linarith⟩⟩
    change j.val.1 (- -x,- -y) = 0 at H
    simpa only [neg_neg] using H
  · have H := C (-x,-y) ⟨⟨by dsimp [lo,hi] at *; linarith,by dsimp [lo,hi] at *; linarith⟩,
        ⟨by dsimp [lo,hi] at *; linarith,by dsimp [lo,hi] at *; linarith⟩⟩
    change j.val.1 (- -x,- -y) = 0 at H
    simpa only [neg_neg] using H

private noncomputable def xWeight (j : squareSpace) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    squareSpace :=
  let w := fun z : ℝ × ℝ => g z.1
  let d := fun z : ℝ × ℝ => deriv g z.1
  ⟨(w • j.val.1,d • j.val.1 + w • j.val.2.1,w • j.val.2.2),by
    have H := cutoff_square j (hg.comp contDiff_fst) ((hg.continuous_deriv le_rfl).comp continuous_fst)
      (continuous_const (y := (0 : ℝ)))
      (fun s _ => (hg.differentiable (by norm_num) s).hasDerivAt)
      (fun s t => hasDerivAt_const t (g s))
    change IsDiracDomain 1 1 _ _ _
    simp only [← Pi.zero_def,zero_smul,zero_add] at H
    exact H⟩

private theorem density_partition (a b p : ℝ) (ab : a^2+b^2=1) (u x y : Spinor) :
    greenDensity ((b*p) • u+a • x) (a • y) +
      greenDensity ((-(a*p)) • u+b • x) (b • y) = greenDensity x y := by
  simp [greenDensity,Complex.mul_re,Complex.mul_im]
  linear_combination ab *
    (2*(x.2.re*y.2.im-x.2.im*y.2.re-x.1.re*y.1.im+x.1.im*y.1.re))

/-- A sine and cosine of a cutoff have squares summing to one. The mixed
terms containing the derivative of the cutoff cancel. The second piece has a
horizontal support margin after a quarter turn because the four corners are clear. -/
theorem clear_corner_green (j : squareSpace) (hj : ∀ n < 4, cornerClear n j) :
    squareGreen j = 0 := by
  obtain ⟨r,hr,hr',hz⟩ := common_clear hj
  let b : ContDiffBump (0 : ℝ) := ⟨hi-r,hi-r/2,by dsimp [hi]; linarith,by linarith⟩
  let θ := fun s => (Real.pi/2)*b s
  have H : ContDiff ℝ 1 θ := contDiff_const.mul b.contDiff
  let S := fun s => Real.sin (θ s)
  let C := fun s => Real.cos (θ s)
  have hS : ContDiff ℝ 1 S := H.sin
  have hC : ContDiff ℝ 1 C := H.cos
  let J := xWeight j hS
  let K := xWeight j hC
  have ZJ : squareGreen J = 0 := by
    apply flat_green
    refine ⟨r/2,by positivity,?_⟩
    intro z _ h
    change Real.sin ((Real.pi/2)*b z.1) • j.val.1 z = 0
    have B : b z.1 = 0 := by
      apply b.zero_of_le_dist
      rw [Real.dist_0_eq_abs]
      change hi-r/2 ≤ |z.1|
      rcases h with h|h
      · exact le_trans (by dsimp [lo,hi] at *; linarith : hi-r/2 ≤ -z.1) (neg_le_abs _)
      · exact h.le.trans (le_abs_self _)
    simp [B]
  have ZK : squareGreen K = 0 := by
    rw [← squareGreen_turn]
    apply flat_green
    refine ⟨r,hr,?_⟩
    rintro ⟨x,y⟩ ⟨⟨xl,xh⟩,⟨yl,yh⟩⟩ h
    change spinPhase (C (-y) • j.val.1 (-y,x)) = 0
    suffices E : C (-y) • j.val.1 (-y,x) = 0 by rw [E,map_zero]
    by_cases h' : -y < lo+r ∨ hi-r < -y
    · have e := hz (-y,x) ⟨⟨by dsimp [lo,hi] at *; linarith,by dsimp [lo,hi] at *; linarith⟩,⟨xl,xh⟩⟩ h' h
      rw [e,smul_zero]
    · have e : b (-y) = 1 := by
        apply b.one_of_mem_closedBall
        change dist (-y) 0 ≤ hi-r
        rw [Real.dist_0_eq_abs,abs_le]
        push Not at h'
        constructor <;> dsimp [lo,hi] at * <;> linarith
      simp [C,θ,e]
  have E (z) : greenDensity (J.val.2.1 z) (J.val.2.2 z) +
      greenDensity (K.val.2.1 z) (K.val.2.2 z) = greenDensity (j.val.2.1 z) (j.val.2.2 z) := by
    have hd := (H.differentiable (by norm_num) z.1).hasDerivAt
    change greenDensity (deriv S z.1 • _ + S z.1 • _) (S z.1 • _) +
      greenDensity (deriv C z.1 • _ + C z.1 • _) (C z.1 • _) = _
    simpa only [S,C,hd.sin.deriv,hd.cos.deriv,neg_mul] using
      density_partition (S z.1) (C z.1) (deriv θ z.1) (Real.sin_sq_add_cos_sq _) (j.val.1 z) (j.val.2.1 z) (j.val.2.2 z)
  have e : squareGreen J + squareGreen K = squareGreen j := by
    unfold squareGreen
    rw [← integral_add (green_integrable J.property.2.1 J.property.2.2.1)
      (green_integrable K.property.2.1 K.property.2.2.1)]
    exact integral_congr_ae (Eventually.of_forall E)
  linarith

end DiracRectangle

namespace DiracRectangle

open Set MeasureTheory OMA.S_arxiv_2103_08881

private def paritySign (odd : Bool) : ℂ := if odd then -1 else 1

/-- On one quadrant these four sums give an orthogonal change of coordinates
on the four reflected values. The first flag selects odd parity in x. -/
noncomputable def parityField (i j : Bool) (u : SpinorField) (z : ℝ × ℝ) : Spinor :=
  (2 : ℂ)⁻¹ • (u z + paritySign i • u (-z.1,z.2) + paritySign j • u (z.1,-z.2) +
    (paritySign i * paritySign j) • u (-z.1,-z.2))

theorem parity_field_energy (u : SpinorField) (x y : ℝ) :
    normSq (parityField false false u (x,y)) + normSq (parityField true false u (x,y)) +
      normSq (parityField false true u (x,y)) + normSq (parityField true true u (x,y)) =
    normSq (u (x,y)) + normSq (u (-x,y)) + normSq (u (x,-y)) + normSq (u (-x,-y)) := by
  simp [parityField,paritySign,normSq,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem parity_axis_zero (i : Bool) (u : SpinorField) (x : ℝ) :
    parityField i true u (x,0) = 0 := by
  cases i <;> simp [parityField,paritySign]

private theorem parity_character_swap {w : ℂ} {u : SpinorField}
    (h : ∀ x y, spinPhase (u (-y,x)) = w • u (x,y)) (i j : Bool) (x y : ℝ) :
    spinPhase (parityField j i u (y,x)) = (paritySign j * w) • parityField i j u (x,y) := by
  have H := h x (-y)
  have K := h (-x) (-y)
  simp only [neg_neg] at H K
  cases i <;> cases j <;> simp only [parityField,paritySign,Bool.false_eq_true,↓reduceIte,
    one_mul,mul_one,neg_mul,neg_neg,one_smul,map_smul,map_add,map_neg,
    H,K,h,neg_smul,smul_smul,smul_add,smul_neg, mul_comm w] <;> module

private theorem parity_character_ee {u : SpinorField} {w : ℂ}
    (hw : w = -1 ∨ w = -Complex.I) (h : ∀ x y, spinPhase (u (-y,x)) = w • u (x,y))
    (x y : ℝ) : parityField false false u (y,x) = -parityField false false u (x,y) := by
  let A := parityField false false u (x,y)
  let B := parityField false false u (y,x)
  have H : spinPhase B = w • A := by simpa [A,B,paritySign] using parity_character_swap h false false x y
  have K : spinPhase A = w • B := by simpa [A,B,paritySign] using parity_character_swap h false false y x
  have h₁ : Complex.I*B.1 = w*A.1 := congrArg Prod.fst H
  have k₁ : Complex.I*A.1 = w*B.1 := congrArg Prod.fst K
  have h₂ : B.2 = w*A.2 := congrArg Prod.snd H
  have k₂ : A.2 = w*B.2 := congrArg Prod.snd K
  change B = -A
  rcases hw with rfl | rfl
  · apply Prod.ext
    · change B.1 = -A.1
      linear_combination ((1-Complex.I)/2)*(h₁+k₁) + ((B.1+A.1)/2)*Complex.I_mul_I
    · change B.2 = -A.2
      simpa only [neg_one_mul] using h₂
  · apply Prod.ext
    · change B.1 = -A.1
      linear_combination -Complex.I*h₁ + (B.1+A.1)*Complex.I_mul_I
    · change B.2 = -A.2
      linear_combination ((1-Complex.I)/2)*(h₂+k₂) + ((B.2+A.2)/2)*Complex.I_mul_I

theorem high_parity_laws {j : squareSpace}
    (h : squareTurn j = -j ∨ squareTurn j = -(Complex.I • j)) (x y : ℝ) :
    parityField false false j.val.1 (y,x) = -parityField false false j.val.1 (x,y) ∧
    normSq (parityField true false j.val.1 (y,x)) = normSq (parityField false true j.val.1 (x,y)) := by
  obtain ⟨w,hw,hj⟩ : ∃ w : ℂ, (w = -1 ∨ w = -Complex.I) ∧ squareTurn j = w • j := by
    rcases h with H|H
    · exact ⟨-1,Or.inl rfl,H.trans (neg_one_smul ℂ j).symm⟩
    · exact ⟨-Complex.I,Or.inr rfl,H.trans (neg_smul Complex.I j).symm⟩
  have rot (s t : ℝ) : spinPhase (j.val.1 (-t,s)) = w • j.val.1 (s,t) :=
    congrArg (fun q : squareSpace => q.val.1 (s,t)) hj
  refine ⟨parity_character_ee hw rot x y,?_⟩
  have H := congrArg normSq (parity_character_swap rot false true x y)
  rw [phase_norm] at H
  rcases hw with rfl | rfl <;> simpa [paritySign,normSq] using H

/-- The ground cosine estimate on the positive half of the interval. Its
Riccati multiplier vanishes at zero, so no value there needs to be prescribed. -/
theorem half_cosine_robin {L k p : ℝ} (hL : 0 ≤ L) (hk : 0 ≤ k)
    (hangle : k*L < Real.pi/2) (hs : 0 ≤ p*Real.cos (k*L)-k*Real.sin (k*L))
    {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 L)
    (hd : IntervalIntegrable (fun t => deriv f t^2) volume 0 L) :
    k^2*(∫ t in 0..L, f t^2) ≤ (∫ t in 0..L, deriv f t^2)+p*f L^2 := by
  let r := fun t : ℝ => -(k*Real.sin (k*t))/Real.cos (k*t)
  have hc (t : ℝ) (ht : t ∈ Icc 0 L) : 0 < Real.cos (k*t) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,mul_nonneg hk ht.1],
      (mul_le_mul_of_nonneg_left ht.2 hk).trans_lt hangle⟩
  have hr : ContDiffOn ℝ 1 r (uIcc 0 L) := by
    apply ContDiffOn.div
    · fun_prop
    · fun_prop
    · intro t ht; exact (hc t (by rwa [uIcc_of_le hL] at ht)).ne'
  have ode (t : ℝ) (ht : t ∈ Icc 0 L) : HasDerivAt r (-(k^2)-r t^2) t := by
    have H : HasDerivAt (fun z : ℝ => k*z) k t := by simpa using (hasDerivAt_id t).const_mul k
    apply (((H.sin.const_mul k).neg).div H.cos (hc t ht).ne').congr_deriv
    unfold r
    field_simp [(hc t ht).ne']
    simp only [Pi.neg_apply]
    ring
  have E := riccati_energy hL hf hr.absolutelyContinuousOnInterval hd ode
  have hend : -p ≤ r L := by
    apply (le_div_iff₀ (hc L ⟨hL,le_rfl⟩)).mpr
    linarith
  rw [show r 0 = 0 by simp [r],zero_mul,sub_zero] at E
  linarith only [E,mul_le_mul_of_nonneg_right hend (sq_nonneg (f L))]

/-- At each fixed horizontal position the odd vertical part vanishes at zero.
After Fubini, each odd row gets the sine frequency and every row gets the
cosine frequency. -/
theorem quadrant_robin_rows {L k p : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ → ℝ) (d : ℝ × ℝ → ℝ)
    (hc : ∀ᵐ x ∂quadrantMeasure L, AbsolutelyContinuousOnInterval (f x) 0 L)
    (hf : Integrable (fun z : ℝ × ℝ => f z.1 z.2^2) ((quadrantMeasure L).prod (quadrantMeasure L)))
    (hder : ∀ᵐ x ∂quadrantMeasure L, ∀ᵐ t ∂quadrantMeasure L, deriv (f x) t = d (x,t))
    (hd : Integrable (fun z : ℝ × ℝ => d z^2) ((quadrantMeasure L).prod (quadrantMeasure L)))
    (hb : Integrable (fun x => f x L^2) (quadrantMeasure L))
    (hfreq : (0 ≤ k ∧ k*L < Real.pi/2 ∧ 0 ≤ p*Real.cos (k*L)-k*Real.sin (k*L)) ∨
      (0 < k ∧ k*L < Real.pi ∧ 0 < k*Real.cos (k*L)+p*Real.sin (k*L) ∧
        ∀ᵐ x ∂quadrantMeasure L, f x 0 = 0)) :
    k^2*(∫ z, f z.1 z.2^2 ∂(quadrantMeasure L).prod (quadrantMeasure L)) ≤
      (∫ z, d z^2 ∂(quadrantMeasure L).prod (quadrantMeasure L))+
        p*(∫ x, f x L^2 ∂quadrantMeasure L) := by
  rw [integral_prod _ hf,integral_prod _ hd,← integral_const_mul,← integral_const_mul,
    ← integral_add hd.integral_prod_left (hb.const_mul p)]
  apply integral_mono_ae (hf.integral_prod_left.const_mul _) (hd.integral_prod_left.add (hb.const_mul p))
  have H (x : ℝ) (hI : Integrable (fun t => d (x,t)^2) (quadrantMeasure L))
      (he : ∀ᵐ t ∂quadrantMeasure L, deriv (f x) t = d (x,t)) :
      IntervalIntegrable (fun t => deriv (f x) t^2) volume 0 L ∧
        (∫ t in 0..L, deriv (f x) t^2) = ∫ t, d (x,t)^2 ∂quadrantMeasure L := by
    have hh : (fun t => deriv (f x) t^2) =ᵐ[quadrantMeasure L] fun t => d (x,t)^2 :=
      he.mono (fun t h => congrArg (·^2) h)
    exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mpr (hI.congr hh.symm),
      (intervalIntegral.integral_of_le hL).trans (integral_congr_ae hh)⟩
  rcases hfreq with ⟨hk,hπ,hs⟩|⟨hk,hπ,hs,hz⟩
  · filter_upwards [hc,hd.prod_right_ae,hder] with x hx hI he
    obtain ⟨hI',he'⟩ := H x hI he
    simpa only [he',intervalIntegral.integral_of_le hL,Pi.add_apply,quadrantMeasure] using
      half_cosine_robin hL hk hπ hs hx hI'
  · filter_upwards [hc,hd.prod_right_ae,hz,hder] with x hx hI hh he
    obtain ⟨hI',he'⟩ := H x hI he
    simpa only [he',intervalIntegral.integral_of_le hL,Pi.add_apply,quadrantMeasure] using
      dirichlet_robin_energy hL hk (by simpa using hπ) (by simpa using hs) hx hh hI'

private theorem ac_neg_arg {E : Type*} [PseudoMetricSpace E] {f : ℝ → E} {L : ℝ}
    (h : AbsolutelyContinuousOnInterval f (-L) L) :
    AbsolutelyContinuousOnInterval (fun t => f (-t)) (-L) L := by
  rw [absolutelyContinuousOnInterval_iff] at h ⊢
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := h ε hε
  refine ⟨δ,hδ,fun ⟨n,I⟩ hi hl => ?_⟩
  let J := fun i => (-(I i).1,-(I i).2)
  have he {t : ℝ} (ht : t ∈ uIcc (-L) L) : -t ∈ uIcc (-L) L := by
    rw [mem_uIcc] at ht ⊢
    grind
  apply H (n,J)
  · refine ⟨fun i hi' => ⟨he (hi.1 i hi').1,he (hi.1 i hi').2⟩,?_⟩
    intro i hi' j hj hij
    have e := hi.2 hi' hj hij
    change Disjoint (uIoc (-(I i).1) (-(I i).2)) (uIoc (-(I j).1) (-(I j).2))
    simp only [uIoc,Ioc_disjoint_Ioc,min_neg_neg,max_neg_neg,neg_le_neg_iff] at *
    exact e
  · simpa [J] using hl

private theorem ac_comp_coordinate {f : ℝ → Spinor} {a b : ℝ}
    (h : AbsolutelyContinuousOnInterval f a b) (L : Spinor →L[ℝ] ℝ) :
    AbsolutelyContinuousOnInterval (fun t => L (f t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at h ⊢
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := h (ε/(‖L‖+1)) (by positivity)
  refine ⟨δ,hδ,fun I hi hlen => ?_⟩
  have E := (lt_div_iff₀ (by positivity : 0 < ‖L‖+1)).mp (H I hi hlen)
  calc
    _ ≤ ∑ i ∈ Finset.range I.1, ‖L‖ * dist (f (I.2 i).1) (f (I.2 i).2) :=
      Finset.sum_le_sum fun i _ => L.lipschitz.dist_le_mul _ _
    _ < ε := by
      rw [← Finset.mul_sum]
      nlinarith only [E,Finset.sum_nonneg (s := Finset.range I.1)
        (f := fun i => dist (f (I.2 i).1) (f (I.2 i).2)) (fun _ _ => dist_nonneg)]

private theorem parity_ac {f : SpinorField} {x L : ℝ}
    (h : AbsolutelyContinuousOnInterval (fun t => f (x,t)) (-L) L)
    (h' : AbsolutelyContinuousOnInterval (fun t => f (-x,t)) (-L) L)
    (i j : Bool) : AbsolutelyContinuousOnInterval (fun t => parityField i j f (x,t)) (-L) L := by
  exact (((h.add (h'.const_smul (paritySign i))).add
    ((ac_neg_arg h).const_smul (paritySign j))).add
    ((ac_neg_arg h').const_smul (paritySign i * paritySign j))).const_smul (2 : ℂ)⁻¹

private theorem parity_mem {u : SpinorField} (hu : MemLp u 2 (rectangleMeasure 1 1)) (i j : Bool) :
    MemLp (parityField i j u) 2 (rectangleMeasure 1 1) := by
  rw [rectangle_prod] at hu ⊢
  have n := side_neg 1
  have idp := MeasurePreserving.id squareSide
  exact (((hu.add ((hu.comp_measurePreserving (n.prod idp)).const_smul (paritySign i))).add
    ((hu.comp_measurePreserving (idp.prod n)).const_smul (paritySign j))).add
    ((hu.comp_measurePreserving (n.prod n)).const_smul (paritySign i * paritySign j))).const_smul (2 : ℂ)⁻¹

private theorem parity_congr {f u : SpinorField} (hf : f =ᵐ[rectangleMeasure 1 1] u) (i j : Bool) :
    parityField i j f =ᵐ[rectangleMeasure 1 1] parityField i j u := by
  rw [rectangle_prod] at hf ⊢
  have n := side_neg 1
  have idp := MeasurePreserving.id squareSide
  filter_upwards [hf,(n.prod idp).quasiMeasurePreserving.ae hf,(idp.prod n).quasiMeasurePreserving.ae hf,
    (n.prod n).quasiMeasurePreserving.ae hf] with z h e g k
  change f (-z.1,z.2) = _ at e
  change f (z.1,-z.2) = _ at g
  change f (-z.1,-z.2) = _ at k
  simp only [parityField,h,e,g,k]
  rfl

private theorem quadrant_sub : quadrantMeasure (1/2) ≤ squareSide := by
  rw [quadrantMeasure,← restrict_Ioo_eq_restrict_Ioc]
  exact Measure.restrict_mono (Ioo_subset_Ioo_left (by norm_num : -(1/2 : ℝ) ≤ 0)) le_rfl

private theorem ee_antisymmetric {j : squareSpace}
    (hj : squareTurn j = -j ∨ squareTurn j = -(Complex.I • j)) {f : SpinorField}
    (hf : f =ᵐ[rectangleMeasure 1 1] j.val.1) (L : Spinor →L[ℝ] ℝ) :
    ∀ᵐ x ∂quadrantMeasure (1/2), ∀ᵐ t ∂quadrantMeasure (1/2),
      L (parityField false false f (x,t)) = -L (parityField false false f (t,x)) := by
  have eq := parity_congr hf false false
  rw [rectangle_prod] at eq
  have H := ae_mono (Measure.prod_mono quadrant_sub quadrant_sub) eq
  have S := Measure.measurePreserving_swap (μ := quadrantMeasure (1/2)) (ν := quadrantMeasure (1/2))
  apply Measure.ae_ae_of_ae_prod (p := fun z => L (parityField false false f z) = -L (parityField false false f z.swap))
  filter_upwards [H,S.quasiMeasurePreserving.ae H] with z he he'
  rw [he,show parityField false false f z.swap = _ from he',Prod.swap,
    (high_parity_laws hj z.1 z.2).1,map_neg,neg_neg]

/-- For the measurable continuous representatives of a high jet, the even-even
projection has a genuine zero diagonal trace on almost every positive row. -/
theorem high_even_diagonal {j : squareSpace}
    (hj : squareTurn j = -j ∨ squareTurn j = -(Complex.I • j)) {f : SpinorField}
    (hf : f =ᵐ[rectangleMeasure 1 1] j.val.1)
    (hc : ∀ᵐ x ∂squareSide, AbsolutelyContinuousOnInterval (fun t => f (x,t)) (-(1/2)) (1/2))
    (L : Spinor →L[ℝ] ℝ) :
    ∀ᵐ x ∂quadrantMeasure (1/2), L (parityField false false f (x,x)) = 0 := by
  apply antisymmetric_diagonal_ae (f := fun x t => L (parityField false false f (x,t)))
  · exact ee_antisymmetric hj hf L
  · have ac := hc.and ((side_neg 1).quasiMeasurePreserving.ae hc)
    have mem : ∀ᵐ x ∂quadrantMeasure (1/2), x ∈ Ioo 0 (1/2) := by
      rw [quadrantMeasure,← restrict_Ioo_eq_restrict_Ioc]; exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [ae_mono quadrant_sub ac,mem] with x hx hmem
    apply (ac_comp_coordinate (parity_ac hx.1 hx.2 false false) L).continuousOn.continuousAt
    rw [uIcc_of_le (by norm_num : -(1/2 : ℝ) ≤ 1/2)]
    exact Icc_mem_nhds (by linarith [hmem.1]) hmem.2

private noncomputable abbrev halfSide := quadrantMeasure (1/2)
private noncomputable abbrev halfSquare := halfSide.prod halfSide
private noncomputable abbrev reflectedHalf := Measure.map Neg.neg halfSide

private theorem side_halves : squareSide = halfSide + reflectedHalf := by
  have he : Neg.neg ⁻¹' Ioo (-(1/2 : ℝ)) 0 = Ioo 0 (1/2) := by
    ext x; simp [mem_Ioo]
  have hm := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
    (measurableSet_Ioo (a := -(1/2 : ℝ)) (b := 0))
  rw [he,restrict_Ioo_eq_restrict_Ioc,restrict_Ioo_eq_restrict_Ioc] at hm
  change _ = _ + Measure.map Neg.neg (volume.restrict (Ioc 0 (1/2)))
  rw [hm.map_eq,add_comm,← Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
    Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)]
  exact restrict_Ioo_eq_restrict_Ioc

private theorem fold_side {f : ℝ → ℝ} (hf : Integrable f squareSide) :
    (∫ x, f x ∂squareSide) = ∫ x, f x+f (-x) ∂halfSide := by
  rw [side_halves] at hf ⊢
  obtain ⟨A,B⟩ := integrable_add_measure.mp hf
  rw [integral_add_measure A B,reflectedHalf,measurableEmbedding_neg.integral_map]
  exact (integral_add A (show Integrable (fun x => f (-x)) halfSide from measurableEmbedding_neg.integrable_map_iff.mp B)).symm

private theorem integral_four {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b c d : α → ℝ}
    (A : Integrable a μ) (B : Integrable b μ) (C : Integrable c μ) (D : Integrable d μ) :
    (∫ x, a x + b x + c x + d x ∂μ) = (∫ x, a x ∂μ)+(∫ x, b x ∂μ)+(∫ x, c x ∂μ)+(∫ x, d x ∂μ) := by
  have AB : Integrable (fun x => a x + b x) μ := A.add B
  have ABC : Integrable (fun x => a x + b x + c x) μ := AB.add C
  rw [integral_add ABC D,integral_add AB C,integral_add A B]

private theorem fold_square {f : ℝ × ℝ → ℝ} (hf : Integrable f (rectangleMeasure 1 1)) :
    (∫ z, f z ∂rectangleMeasure 1 1) =
      ∫ z, f z + f (-z.1,z.2) + f (z.1,-z.2) + f (-z.1,-z.2) ∂halfSquare := by
  have negH : MeasurePreserving Neg.neg halfSide reflectedHalf := ⟨measurable_neg,rfl⟩
  have idH := MeasurePreserving.id halfSide
  have e : MeasurableEmbedding (id : ℝ → ℝ) := MeasurableEmbedding.id
  have n : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := measurableEmbedding_neg
  rw [rectangle_prod,show volume.restrict (sideInterval 1) = halfSide+reflectedHalf from side_halves,
    Measure.add_prod,Measure.prod_add,Measure.prod_add] at hf ⊢
  obtain ⟨h₁,h₂⟩ := integrable_add_measure.mp hf
  obtain ⟨A,C⟩ := integrable_add_measure.mp h₁
  obtain ⟨B,D⟩ := integrable_add_measure.mp h₂
  have mb := negH.prod idH
  have mc := idH.prod negH
  have md := negH.prod negH
  have IB := mb.integrable_comp_of_integrable B
  have IC := mc.integrable_comp_of_integrable C
  have ID := md.integrable_comp_of_integrable D
  rw [integral_add_measure h₁ h₂,integral_add_measure A C,integral_add_measure B D,
    ← mb.integral_comp (n.prodMap e) f,← mc.integral_comp (e.prodMap n) f,
    ← md.integral_comp (n.prodMap n) f]
  change _ = ∫ z, ((f z + (f ∘ Prod.map Neg.neg id) z) + (f ∘ Prod.map id Neg.neg) z) +
    (f ∘ Prod.map Neg.neg Neg.neg) z ∂halfSquare
  rw [integral_four A IB IC ID]
  simp only [Function.comp_apply]
  abel

private noncomputable def quadrantMass (u : SpinorField) := ∫ z, normSq (u z) ∂halfSquare
private noncomputable def edgeMass (u : SpinorField) := ∫ x, normSq (u (x,1/2)) ∂halfSide

private theorem quad_mem {u : SpinorField} (hu : MemLp u 2 (rectangleMeasure 1 1)) :
    MemLp u 2 halfSquare := by
  rw [rectangle_prod] at hu
  exact hu.mono_measure (Measure.prod_mono quadrant_sub quadrant_sub)

theorem mass_parity_split {u : SpinorField} (hu : MemLp u 2 (rectangleMeasure 1 1)) :
    fieldMass 1 1 u = quadrantMass (parityField false false u) + quadrantMass (parityField true false u) +
      quadrantMass (parityField false true u) + quadrantMass (parityField true true u) := by
  have I (i k) := normSq_integrable (quad_mem (parity_mem hu i k))
  unfold fieldMass quadrantMass
  rw [fold_square (normSq_integrable hu),← integral_four (I false false) (I true false) (I false true) (I true true)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => (parity_field_energy u z.1 z.2).symm)

private theorem parity_meas {f : SpinorField} (hf : Measurable f) (i k : Bool) :
    Measurable (parityField i k f) := by
  have A := hf.comp (measurable_fst.neg.prodMk measurable_snd)
  have B := hf.comp (measurable_fst.prodMk measurable_snd.neg)
  have D := hf.comp (measurable_fst.neg.prodMk measurable_snd.neg)
  exact (((hf.add (A.const_smul (paritySign i))).add (B.const_smul (paritySign k))).add
    (D.const_smul (paritySign i*paritySign k))).const_smul (2 : ℂ)⁻¹

private theorem spin_nonneg (v : Spinor) : 0 ≤ normSq v :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

private theorem edge_parity_data {j : squareSpace} {f : SpinorField} (hf : Measurable f)
    (hB : ∀ᵐ x ∂squareSide, (∫ t, fluxY (j.val.1 (x,t)) (j.val.2.2 (x,t)) ∂squareSide) =
      normSq (f (x,-(1/2)))+normSq (f (x,1/2))) :
    (∀ i k, Integrable (fun x => normSq (parityField i k f (x,1/2))) halfSide) ∧
    squareForm 4 j = edgeMass (parityField false false f) + edgeMass (parityField true false f) +
      edgeMass (parityField false true f) + edgeMass (parityField true true f) := by
  let R := fun x : ℝ => normSq (f (x,-(1/2)))+normSq (f (x,1/2))
  let F := fun z : ℝ × ℝ => fluxY (j.val.1 z) (j.val.2.2 z)
  have I : Integrable F (rectangleMeasure 1 1) := axisFlux_integrable j.property.1 j.property.2.2.1 false
  rw [rectangle_prod] at I
  have RI : Integrable R squareSide := I.integral_prod_left.congr hB
  have K : Integrable (fun x => R x+R (-x)) halfSide :=
    (RI.add ((side_neg 1).integrable_comp_of_integrable RI)).mono_measure quadrant_sub
  let V := fun i k (x : ℝ) => normSq (parityField i k f (x,1/2))
  have pos (i k x) : 0 ≤ V i k x := spin_nonneg _
  have E (x) : V false false x + V true false x + V false true x + V true true x = R x + R (-x) := by
    unfold V R
    rw [parity_field_energy]
    abel
  have A (i k) : Integrable (V i k) halfSide := by
    apply K.mono'
    · have h := (parity_meas hf i k).comp (measurable_id.prodMk (measurable_const (a := (1/2 : ℝ))))
      exact ((Complex.continuous_normSq.measurable.comp h.fst).add
        (Complex.continuous_normSq.measurable.comp h.snd)).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs,abs_of_nonneg (pos i k x),← E]
      cases i <;> cases k <;> linarith only [pos false false x,pos true false x,pos false true x,pos true true x]
  refine ⟨A,?_⟩
  change (∫ z, F z ∂rectangleMeasure 1 1) = _
  rw [rectangle_prod,integral_prod _ I,integral_congr_ae hB,fold_side RI]
  unfold edgeMass
  change _ = (∫ x, V false false x ∂halfSide)+(∫ x, V true false x ∂halfSide)+
    (∫ x, V false true x ∂halfSide)+(∫ x, V true true x ∂halfSide)
  rw [← integral_four (A false false) (A true false) (A false true) (A true true)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => (E x).symm)

private theorem parity_deriv {f d : SpinorField} (H : ∀ᵐ x ∂squareSide, ∀ᵐ t ∂squareSide,
    HasDerivAt (fun s => f (x,s)) (d (x,t)) t) (i k : Bool) :
    ∀ᵐ x ∂halfSide, ∀ᵐ t ∂halfSide, HasDerivAt (fun s => parityField i k f (x,s))
      (parityField i (!k) d (x,t)) t := by
  have n := (side_neg 1).quasiMeasurePreserving
  filter_upwards [ae_mono quadrant_sub H,ae_mono quadrant_sub (n.ae H)] with x hx hnx
  filter_upwards [ae_mono quadrant_sub hx,ae_mono quadrant_sub hnx,
    ae_mono quadrant_sub (n.ae hx),ae_mono quadrant_sub (n.ae hnx)] with t h₁ h₂ h₃ h₄
  have Neg {g : ℝ → Spinor} {v : Spinor} (h : HasDerivAt g v (-t)) :
      HasDerivAt (fun s => g (-s)) (-v) t := by
    simpa only [one_smul,neg_smul,Function.comp_def] using h.scomp t (hasDerivAt_id t).neg
  have scale (c : ℂ) {g : ℝ → Spinor} {v} (h : HasDerivAt g v t) :
      HasDerivAt (fun s => c • g s) (c • v) t :=
    ((c • ContinuousLinearMap.id ℂ Spinor).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
  have ht := scale (2 : ℂ)⁻¹ (((h₁.add (scale (paritySign i) h₂)).add (scale (paritySign k) (Neg h₃))).add
    (scale (paritySign i*paritySign k) (Neg h₄)))
  apply ht.congr_deriv
  cases i <;> cases k <;> simp [parityField,paritySign]

private theorem spin_squares (v : Spinor) : normSq v = ∑ n, (spinCoord n v)^2 := by
  simp [normSq,spinCoord,Fin.sum_univ_four,Complex.normSq_apply]; ring

private theorem component_edge {f : SpinorField} (hf : Measurable f)
    (hi : Integrable (fun x => normSq (f (x,1/2))) halfSide) (n : Fin 4) :
    Integrable (fun x => spinCoord n (f (x,1/2))^2) halfSide := by
  apply hi.mono' ((((spinCoord n).continuous.measurable.comp
    (hf.comp (measurable_id.prodMk measurable_const))).pow_const 2).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),spin_squares]
  exact Finset.single_le_sum (f := fun k => spinCoord k (f (x,1/2))^2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ n)

private theorem component_sum {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → Spinor)
    (I : ∀ n : Fin 4, Integrable (fun z => spinCoord n (f z)^2) μ) :
    (∫ z, normSq (f z) ∂μ) = ∑ n, ∫ z, spinCoord n (f z)^2 ∂μ := by
  simp_rw [spin_squares]
  exact integral_finsetSum _ (fun n _ => I n)

private theorem lift_quadrant_bound {c v p : ℝ} {f d : SpinorField} (hF : MemLp f 2 halfSquare)
    (hD : MemLp d 2 halfSquare) (hf : Measurable f) (hB : Integrable (fun x => normSq (f (x,1/2))) halfSide)
    (hc : ∀ n : Fin 4, c*(∫ z, spinCoord n (f z)^2 ∂halfSquare) ≤
      v*((∫ z, spinCoord n (d z)^2 ∂halfSquare)+p*(∫ x, spinCoord n (f (x,1/2))^2 ∂halfSide))) :
    c*quadrantMass f ≤ v*(quadrantMass d+p*edgeMass f) := by
  unfold quadrantMass edgeMass
  rw [component_sum f (fun n => ((spinCoord n).comp_memLp' hF).integrable_sq),
    component_sum d (fun n => ((spinCoord n).comp_memLp' hD).integrable_sq),
    component_sum _ (component_edge hf hB)]
  rw [Finset.mul_sum,Finset.mul_sum (a := p),← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ => hc n

private theorem high_quadrant {j : squareSpace} {f : SpinorField} (hj : squareTurn j = -j ∨ squareTurn j = -(Complex.I • j))
    (hf : Measurable f) (hu : f =ᵐ[rectangleMeasure 1 1] j.val.1)
    (hc : ∀ᵐ x ∂squareSide, AbsolutelyContinuousOnInterval (fun t => f (x,t)) (-(1/2)) (1/2))
    (hd : ∀ᵐ x ∂squareSide, ∀ᵐ t ∂squareSide, HasDerivAt (fun s => f (x,s)) (j.val.2.2 (x,t)) t)
    (i k : Bool) (hb : Integrable (fun x => normSq (parityField i k f (x,1/2))) halfSide)
    {e o p c v : ℝ} (he : 0 ≤ e) (hπe : e*(1/2) < Real.pi/2)
    (hs : 0 ≤ p*Real.cos (e*(1/2))-e*Real.sin (e*(1/2)))
    (ho : 0 < o) (hπo : o*(1/2) < Real.pi) (ht : 0 < o*Real.cos (o*(1/2))+p*Real.sin (o*(1/2)))
    (mode : (c = e^2 ∧ v = 1) ∨ (k = true ∧ c = o^2 ∧ v = 1) ∨
      (i = false ∧ k = false ∧ c = e^2+o^2 ∧ v = 2)) :
    c*quadrantMass (parityField i k f) ≤ v*(quadrantMass (parityField i (!k) j.val.2.2)+p*edgeMass (parityField i k f)) := by
  let F := parityField i k f
  let D := parityField i (!k) j.val.2.2
  have MF : MemLp F 2 halfSquare := quad_mem (parity_mem (j.property.1.ae_eq hu.symm) i k)
  have MD : MemLp D 2 halfSquare := quad_mem (parity_mem j.property.2.2.1 i (!k))
  apply lift_quadrant_bound MF MD (parity_meas hf i k) hb
  intro n
  let L := spinCoord n
  let g := fun x t => L (F (x,t))
  let d := fun z => L (D z)
  have A : ∀ᵐ x ∂halfSide, AbsolutelyContinuousOnInterval (g x) 0 (1/2) := by
    filter_upwards [ae_mono quadrant_sub hc,ae_mono quadrant_sub ((side_neg 1).quasiMeasurePreserving.ae hc)]
      with x hx hnx
    exact (ac_comp_coordinate (parity_ac hx hnx i k) L).mono (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1/2),uIcc_of_le (by norm_num : -(1/2 : ℝ) ≤ 1/2)]
      exact Icc_subset_Icc_left (by norm_num))
  have E : ∀ᵐ x ∂halfSide, ∀ᵐ t ∂halfSide, deriv (g x) t = d (x,t) := by
    filter_upwards [parity_deriv hd i k] with x hx
    filter_upwards [hx] with t ht'
    exact (L.hasFDerivAt.comp_hasDerivAt t ht').deriv
  have I : Integrable (fun z : ℝ × ℝ => g z.1 z.2^2) halfSquare := (L.comp_memLp' MF).integrable_sq
  have J : Integrable (fun z => d z^2) halfSquare := (L.comp_memLp' MD).integrable_sq
  have B := component_edge (parity_meas hf i k) hb n
  rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · rw [one_mul]
    exact quadrant_robin_rows (by norm_num) g d A I E J B (Or.inl ⟨he,hπe,hs⟩)
  · rw [one_mul]
    apply quadrant_robin_rows (by norm_num) g d A I E J B
    refine Or.inr ⟨ho,hπo,ht,Filter.Eventually.of_forall fun x => ?_⟩
    change L (parityField i true f (x,0)) = 0
    rw [parity_axis_zero,map_zero]
  · exact antisymmetric_robin_square_with_derivative (by norm_num) he hπe ho hπo ht g d
      (ee_antisymmetric hj hu L) A I E J B

private theorem high_isotropic {j : squareSpace} (hj : squareTurn j = -j ∨ squareTurn j = -(Complex.I • j)) :
    gradSum j = 2*squareForm 2 j ∧ sideSum j = 2*squareForm 4 j := by
  have negF (k : Fin 5) (v : squareSpace) : squareForm k (-v) = squareForm k v := by
    have H := (squareForm_I k (Complex.I • v)).trans (squareForm_I k v)
    rwa [smul_smul,Complex.I_mul_I,neg_one_smul ℂ] at H
  have E (k : Fin 5) : squareForm k j = squareForm (swapAxis k) j := by
    have H := squareForm_turn k j
    rcases hj with h|h
    · rwa [h,negF] at H
    · rwa [h,negF,squareForm_I] at H
  have X : squareForm 1 j = squareForm 2 j := E 1
  have Y : squareForm 3 j = squareForm 4 j := E 3
  simp only [gradSum,sideSum,X,Y,two_mul,and_self]

theorem high_character_bound : HighCharacterBound := by
  intro p hp j hj
  obtain ⟨f,hf,hu,hrows⟩ := square_rows j
  have hc := hrows.mono (fun _ h => h.1)
  have hd := hrows.mono (fun _ h => h.2.1)
  obtain ⟨hB,hBsum⟩ := edge_parity_data hf (hrows.mono (fun _ h => h.2.2.2.2))
  obtain ⟨hgrad,hside⟩ := high_isotropic hj
  let M := fun i k => quadrantMass (parityField i k f)
  let D := fun i k => quadrantMass (parityField i (!k) j.val.2.2)
  let B := fun i k => edgeMass (parityField i k f)
  have eq (i k) : M i k = quadrantMass (parityField i k j.val.1) := by
    apply integral_congr_ae
    have H := parity_congr hu i k
    rw [rectangle_prod] at H
    filter_upwards [ae_mono (Measure.prod_mono quadrant_sub quadrant_sub) H] with z h using congrArg normSq h
  have swap : M true false = M false true := by
    rw [eq,eq]
    let F := fun z => normSq (parityField true false j.val.1 z)
    have H := MeasurePreserving.integral_comp (μ := halfSquare) Measure.measurePreserving_swap
      MeasurableEquiv.prodComm.measurableEmbedding F
    apply H.symm.trans
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => (high_parity_laws hj z.1 z.2).2)
  have mass : squareForm 0 j = M false false + M true false + M false true + M true true := by
    simp only [eq]
    exact mass_parity_split j.property.1
  have grad : squareForm 2 j = D false true + D true true + D false false + D true false :=
    mass_parity_split j.property.2.2.1
  have side : squareForm 4 j = B false false + B true false + B false true + B true true := hBsum
  apply highBound_energy (fieldMass_nonneg ..)
  · have H := (boundary_pos zero_le_one zero_le_one j.property).2
    rw [hgrad,hside]
    exact add_nonneg (mul_nonneg (by norm_num) (fieldMass_nonneg ..))
      (mul_nonneg hp (mul_nonneg (by norm_num) H))
  intro x y hx hπx hs hy hπy ht
  let e := 2*x
  let o := 2*y
  have ex : e*(1/2) = x := by dsimp [e]; ring
  have oy : o*(1/2) = y := by dsimp [o]; ring
  have Q (i k : Bool) {c v : ℝ} (h : (c = e^2 ∧ v = 1) ∨ (k = true ∧ c = o^2 ∧ v = 1) ∨
      (i = false ∧ k = false ∧ c = e^2+o^2 ∧ v = 2)) :
      c*M i k ≤ v*(D i k+p*B i k) :=
    high_quadrant hj hf hu hc hd i k (hB i k) (e := e) (o := o) (by dsimp [e]; positivity)
      (by rwa [ex]) (by rwa [ex]) (by dsimp [o]; positivity) (by rwa [oy]) (by rwa [oy]) h
  have A := Q false false (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl⟩))
  have C := Q true false (Or.inl ⟨rfl,rfl⟩)
  have F := Q false true (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
  have G := Q true true (Or.inl ⟨rfl,rfl⟩)
  have T := Q true true (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
  change (e^2+o^2)*squareForm 0 j ≤ _
  rw [hgrad,hside,mass,grad,side,swap]
  rw [swap] at C
  linarith only [A,C,F,G,T]

theorem rectangle_of_clear_corner_green
    (green : ∀ j : squareSpace, (∀ n < 4, cornerClear n j) → squareGreen j = 0) :
    type_of% @OMA.S_arxiv_2103_08881.main :=
  rectangle_of_square_estimates (green_of_clear_corners green) high_character_bound

end DiracRectangle

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_08881.main :=
  DiracRectangle.rectangle_of_clear_corner_green DiracRectangle.clear_corner_green
