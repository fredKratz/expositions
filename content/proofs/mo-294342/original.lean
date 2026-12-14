-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_294342

open MeasureTheory
open scoped RealInnerProductSpace

namespace MO294342Proof

abbrev Space := OMA.S_mo_294342.Space

noncomputable def mkVec (a b c : ℝ) : Space := WithLp.toLp 2 ![a, b, c]

@[simp] lemma mkVec_0 (a b c : ℝ) : mkVec a b c 0 = a := rfl
@[simp] lemma mkVec_1 (a b c : ℝ) : mkVec a b c 1 = b := rfl
@[simp] lemma mkVec_2 (a b c : ℝ) : mkVec a b c 2 = c := rfl

lemma space_ext {x y : Space} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma space_inner (x y : Space) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

lemma space_norm_sq (x : Space) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, space_inner]
  ring

noncomputable def north : Space := mkVec 0 0 1
noncomputable def south : Space := mkVec 0 0 (-1)

lemma norm_north : ‖north‖ = 1 := by
  have h : ‖north‖ ^ 2 = 1 := by rw [space_norm_sq]; simp [north]
  nlinarith [norm_nonneg north]

lemma norm_south : ‖south‖ = 1 := by
  have h : ‖south‖ ^ 2 = 1 := by rw [space_norm_sq]; simp [south]
  nlinarith [norm_nonneg south]

lemma south_eq_neg_north : south = -north := by
  apply space_ext <;> simp [south, north]

noncomputable def unitVec (z φ : ℝ) : Space :=
  mkVec (Real.sqrt (1 - z ^ 2) * Real.cos φ) (Real.sqrt (1 - z ^ 2) * Real.sin φ) z

lemma norm_unitVec {z φ : ℝ} (hz : |z| ≤ 1) : ‖unitVec z φ‖ = 1 := by
  have h1 : 0 ≤ 1 - z ^ 2 := by nlinarith [abs_le.mp hz]
  have hsq : ‖unitVec z φ‖ ^ 2 = 1 := by
    rw [space_norm_sq]
    simp only [unitVec, mkVec_0, mkVec_1, mkVec_2]
    have hs2 : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt h1
    have hsc := Real.sin_sq_add_cos_sq φ
    calc (Real.sqrt (1 - z ^ 2) * Real.cos φ) ^ 2 + (Real.sqrt (1 - z ^ 2) * Real.sin φ) ^ 2 + z ^ 2
        = Real.sqrt (1 - z ^ 2) ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) + z ^ 2 := by ring
      _ = 1 := by rw [hs2, hsc]; ring
  nlinarith [norm_nonneg (unitVec z φ)]

lemma continuous_unitVec : Continuous (fun p : ℝ × ℝ => unitVec p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ => unitVec p.1 p.2) =
      fun p => (Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2) • mkVec 1 0 0 +
        (Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2) • mkVec 0 1 0 +
        p.1 • mkVec 0 0 1 := by
    ext p i; fin_cases i <;> simp [unitVec, mkVec]
  rw [hfun]
  fun_prop

/-! ### 120-degree rotation symmetry around the z-axis -/

noncomputable def rot120Fun (x : Space) : Space :=
  mkVec (-(1 / 2 : ℝ) * x 0 - Real.sqrt 3 / 2 * x 1)
        (Real.sqrt 3 / 2 * x 0 - (1 / 2 : ℝ) * x 1)
        (x 2)

noncomputable def rot120Lin : Space →ₗ[ℝ] Space where
  toFun := rot120Fun
  map_add' x y := by
    apply space_ext <;> simp [rot120Fun] <;> ring
  map_smul' c x := by
    apply space_ext <;> simp [rot120Fun] <;> ring

noncomputable def rot120 : Space ≃ₗᵢ[ℝ] Space :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := rot120Lin
      norm_map' := fun x => by
        have hsq : ‖rot120Lin x‖ ^ 2 = ‖x‖ ^ 2 := by
          simp only [space_norm_sq, rot120Lin, LinearMap.coe_mk, AddHom.coe_mk, rot120Fun,
            mkVec_0, mkVec_1, mkVec_2]
          have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          linear_combination ((1 / 4 : ℝ) * x 0 ^ 2 + (1 / 4 : ℝ) * x 1 ^ 2) * h3
        nlinarith [norm_nonneg (rot120Lin x), norm_nonneg x] }
    (by
      intro y
      refine ⟨mkVec (-(1 / 2 : ℝ) * y 0 + Real.sqrt 3 / 2 * y 1)
                    (-(Real.sqrt 3 / 2) * y 0 - (1 / 2 : ℝ) * y 1)
                    (y 2), ?_⟩
      apply space_ext
      · simp only [LinearIsometry.coe_mk, rot120Lin, LinearMap.coe_mk, AddHom.coe_mk, rot120Fun,
          mkVec_0, mkVec_1, mkVec_2]
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        linear_combination (1 / 4 : ℝ) * y 0 * h3
      · simp only [LinearIsometry.coe_mk, rot120Lin, LinearMap.coe_mk, AddHom.coe_mk, rot120Fun,
          mkVec_0, mkVec_1, mkVec_2]
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        linear_combination (1 / 4 : ℝ) * y 1 * h3
      · simp [rot120Lin, rot120Fun])

lemma rot120_apply (x : Space) : rot120 x = rot120Fun x := rfl

lemma rot120_fixed_xy {v : Space} (hv : rot120 v = v) : v 0 = 0 ∧ v 1 = 0 := by
  have h0 : -(1 / 2 : ℝ) * v 0 - Real.sqrt 3 / 2 * v 1 = v 0 := by
    have := congr_arg (fun w : Space => w 0) hv
    simpa [rot120_apply, rot120Fun] using this
  have h1 : Real.sqrt 3 / 2 * v 0 - (1 / 2 : ℝ) * v 1 = v 1 := by
    have := congr_arg (fun w : Space => w 1) hv
    simpa [rot120_apply, rot120Fun] using this
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hA : 3 * v 0 = -(Real.sqrt 3 * v 1) := by linarith
  have hB : Real.sqrt 3 * v 0 = 3 * v 1 := by linarith
  have hC : 9 * v 0 = -(Real.sqrt 3 ^ 2 * v 0) := by
    linear_combination 3 * hA + Real.sqrt 3 * hB
  rw [h3] at hC
  have hv0 : v 0 = 0 := by linarith
  have hv1 : v 1 = 0 := by rw [hv0, mul_zero] at hB; linarith
  exact ⟨hv0, hv1⟩

/-! ### Section 1: Explicit rational odd perturbation family f_K -/

noncomputable def hPoly (z : ℝ) : ℝ :=
  (1 / 32 : ℝ) * z + (9009 / 256 : ℝ) * (z ^ 11 / 11 - z ^ 13 / 26)

noncomputable def hPoly' (z : ℝ) : ℝ :=
  (1 / 32 : ℝ) + (9009 / 256 : ℝ) * z ^ 10 * (1 - z ^ 2 / 2)

lemma hasDerivAt_hPoly (z : ℝ) : HasDerivAt hPoly (hPoly' z) z := by
  unfold hPoly hPoly'
  have h1 : HasDerivAt (fun t : ℝ => (1 / 32 : ℝ) * t) (1 / 32 : ℝ) z :=
    ((hasDerivAt_id z).const_mul (1 / 32 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => t ^ 11 / 11) (z ^ 10) z :=
    ((hasDerivAt_pow 11 z).div_const (11 : ℝ)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun t : ℝ => t ^ 13 / 26) (z ^ 12 / 2) z :=
    ((hasDerivAt_pow 13 z).div_const (26 : ℝ)).congr_deriv (by ring)
  exact (h1.add ((h2.sub h3).const_mul (9009 / 256 : ℝ))).congr_deriv (by ring)

lemma hPoly_neg (z : ℝ) : hPoly (-z) = -hPoly z := by
  unfold hPoly; ring

lemma hPoly_one_pos : 0 < hPoly 1 := by
  unfold hPoly; norm_num

noncomputable def bPoly (z : ℝ) : ℝ :=
  1 + (3 / 2 : ℝ) * z ^ 2 + (15 / 8 : ℝ) * z ^ 4 + (35 / 16 : ℝ) * z ^ 6 +
    (315 / 128 : ℝ) * z ^ 8 + (693 / 256 : ℝ) * z ^ 10

noncomputable def bPoly' (z : ℝ) : ℝ :=
  3 * z + (15 / 2 : ℝ) * z ^ 3 + (105 / 8 : ℝ) * z ^ 5 +
    (315 / 16 : ℝ) * z ^ 7 + (3465 / 128 : ℝ) * z ^ 9

lemma hasDerivAt_bPoly (z : ℝ) : HasDerivAt bPoly (bPoly' z) z := by
  unfold bPoly bPoly'
  have h0 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 z := hasDerivAt_const z 1
  have h2 : HasDerivAt (fun t : ℝ => (3 / 2 : ℝ) * t ^ 2) (3 * z) z :=
    ((hasDerivAt_pow 2 z).const_mul (3 / 2 : ℝ)).congr_deriv (by ring)
  have h4 : HasDerivAt (fun t : ℝ => (15 / 8 : ℝ) * t ^ 4) ((15 / 2 : ℝ) * z ^ 3) z :=
    ((hasDerivAt_pow 4 z).const_mul (15 / 8 : ℝ)).congr_deriv (by ring)
  have h6 : HasDerivAt (fun t : ℝ => (35 / 16 : ℝ) * t ^ 6) ((105 / 8 : ℝ) * z ^ 5) z :=
    ((hasDerivAt_pow 6 z).const_mul (35 / 16 : ℝ)).congr_deriv (by ring)
  have h8 : HasDerivAt (fun t : ℝ => (315 / 128 : ℝ) * t ^ 8) ((315 / 16 : ℝ) * z ^ 7) z :=
    ((hasDerivAt_pow 8 z).const_mul (315 / 128 : ℝ)).congr_deriv (by ring)
  have h10 : HasDerivAt (fun t : ℝ => (693 / 256 : ℝ) * t ^ 10) ((3465 / 128 : ℝ) * z ^ 9) z :=
    ((hasDerivAt_pow 10 z).const_mul (693 / 256 : ℝ)).congr_deriv (by ring)
  exact (((((h0.add h2).add h4).add h6).add h8).add h10).congr_deriv (by ring)

lemma bPoly_neg (z : ℝ) : bPoly (-z) = bPoly z := by
  unfold bPoly; ring

lemma bPoly_ge_one (z : ℝ) : 1 ≤ bPoly z := by
  unfold bPoly
  have : 0 ≤ z ^ 2 := sq_nonneg z
  have : 0 ≤ z ^ 4 := by positivity
  have : 0 ≤ z ^ 6 := by positivity
  have : 0 ≤ z ^ 8 := by positivity
  have : 0 ≤ z ^ 10 := by positivity
  linarith

noncomputable def Bfun (z : ℝ) : ℝ :=
  (1 - z ^ 2) * Real.sqrt (1 - z ^ 2) * bPoly z

lemma Bfun_neg (z : ℝ) : Bfun (-z) = Bfun z := by
  unfold Bfun; rw [neg_sq, bPoly_neg]

lemma Bfun_nonneg {z : ℝ} (hz : |z| ≤ 1) : 0 ≤ Bfun z := by
  unfold Bfun
  have h1 : 0 ≤ 1 - z ^ 2 := by nlinarith [abs_le.mp hz]
  have h2 : 0 ≤ Real.sqrt (1 - z ^ 2) := Real.sqrt_nonneg _
  have h3 : 0 ≤ bPoly z := by linarith [bPoly_ge_one z]
  positivity

lemma Bfun_pos {z : ℝ} (hz : |z| < 1) : 0 < Bfun z := by
  unfold Bfun
  have h1 : 0 < 1 - z ^ 2 := by nlinarith [abs_lt.mp hz]
  have h2 : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr h1
  have h3 : 0 < bPoly z := by linarith [bPoly_ge_one z]
  positivity

lemma hasDerivAt_Bfun {z : ℝ} (hz : |z| < 1) :
    HasDerivAt Bfun (-(9009 / 256 : ℝ) * z ^ 11 * Real.sqrt (1 - z ^ 2)) z := by
  unfold Bfun
  have h1 : 0 < 1 - z ^ 2 := by nlinarith [abs_lt.mp hz]
  have hne : 1 - z ^ 2 ≠ 0 := ne_of_gt h1
  have hsq : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (le_of_lt h1)
  have hsq_ne : Real.sqrt (1 - z ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1)
  have hu : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * z) z :=
    ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_pow 2 z)).congr_deriv (by ring)
  have hsr : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      ((-2 * z) / (2 * Real.sqrt (1 - z ^ 2))) z :=
    (hu.sqrt hne).congr_deriv (by ring)
  have hprod := (hu.mul hsr).mul (hasDerivAt_bPoly z)
  refine hprod.congr_deriv ?_
  simp only [Pi.mul_apply]
  unfold bPoly bPoly'
  field_simp [hsq_ne]
  ring_nf
  rw [hsq]
  ring

lemma Bfun_antitoneOn : AntitoneOn Bfun (Set.Icc (0 : ℝ) 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
  · have hcont : Continuous Bfun := by unfold Bfun bPoly; fun_prop
    exact hcont.continuousOn
  · intro z hz
    rw [interior_Icc] at hz
    have hz_abs : |z| < 1 := abs_lt.mpr ⟨by linarith [hz.1], hz.2⟩
    exact (hasDerivAt_Bfun hz_abs).differentiableAt.differentiableWithinAt
  · intro z hz
    rw [interior_Icc] at hz
    have hz_abs : |z| < 1 := abs_lt.mpr ⟨by linarith [hz.1], hz.2⟩
    rw [(hasDerivAt_Bfun hz_abs).deriv]
    have hnn : 0 ≤ (9009 / 256 : ℝ) * z ^ 11 * Real.sqrt (1 - z ^ 2) := by
      have hz0 : 0 ≤ z := le_of_lt hz.1
      have hsr : 0 ≤ Real.sqrt (1 - z ^ 2) := Real.sqrt_nonneg _
      positivity
    linarith

lemma hPoly'_gt_abs_Bfun' {z : ℝ} (hz : |z| ≤ 1) :
    |(9009 / 256 : ℝ) * z ^ 11 * Real.sqrt (1 - z ^ 2)| < hPoly' z := by
  have hz1 : -1 ≤ z ∧ z ≤ 1 := abs_le.mp hz
  have h1 : 0 ≤ 1 - z ^ 2 := by nlinarith
  have hsr_nn : 0 ≤ Real.sqrt (1 - z ^ 2) := Real.sqrt_nonneg _
  have hsr_le : Real.sqrt (1 - z ^ 2) ≤ 1 - z ^ 2 / 2 := by
    have hsq : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt h1
    have hpos : 0 ≤ 1 - z ^ 2 / 2 := by nlinarith
    nlinarith [sq_nonneg (z ^ 2)]
  have hz11 : |z ^ 11| ≤ z ^ 10 := by
    rw [abs_pow]
    have h10 : |z| ^ 10 = z ^ 10 := by
      have : |z| ^ 2 = z ^ 2 := sq_abs z
      calc |z| ^ 10 = (|z| ^ 2) ^ 5 := by ring
        _ = (z ^ 2) ^ 5 := by rw [this]
        _ = z ^ 10 := by ring
    calc |z| ^ 11 = |z| ^ 10 * |z| := by ring
      _ ≤ |z| ^ 10 * 1 := by gcongr
      _ = z ^ 10 := by rw [mul_one, h10]
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9009 / 256),
      abs_of_nonneg hsr_nn]
  unfold hPoly'
  have h10_nn : 0 ≤ z ^ 10 := by positivity
  have hprod : |z ^ 11| * Real.sqrt (1 - z ^ 2) ≤ z ^ 10 * (1 - z ^ 2 / 2) :=
    mul_le_mul hz11 hsr_le hsr_nn h10_nn
  linarith

noncomputable def r2 (x : Space) : ℝ := x 0 ^ 2 + x 1 ^ 2
noncomputable def r6 (x : Space) : ℝ := r2 x ^ 3
noncomputable def Pfun (x : Space) : ℝ := x 0 ^ 3 - 3 * x 0 * x 1 ^ 2
noncomputable def Qfun (x : Space) : ℝ := 3 * x 0 ^ 2 * x 1 - x 1 ^ 3

lemma Pfun_sq_add_Qfun_sq (x : Space) : Pfun x ^ 2 + Qfun x ^ 2 = r6 x := by
  unfold Pfun Qfun r6 r2; ring

noncomputable def Dfun (K : ℝ) (x : Space) : ℝ :=
  1 + (1 / 3 : ℝ) * K ^ 2 * x 2 ^ 2 * r6 x

noncomputable def numFun (K : ℝ) (x : Space) : ℝ :=
  (Dfun K x ^ 2 + K ^ 2 * x 2 ^ 2 * r6 x) * Pfun x + 2 * Dfun K x * K * x 2 * r6 x

noncomputable def denFun (K : ℝ) (x : Space) : ℝ :=
  Dfun K x ^ 2 + 2 * Dfun K x * K * x 2 * Pfun x + K ^ 2 * x 2 ^ 2 * r6 x

lemma denFun_ge (K : ℝ) (x : Space) : (1 / 16 : ℝ) ≤ denFun K x := by
  unfold denFun Dfun
  set s : ℝ := K ^ 2 * x 2 ^ 2 * r6 x
  have hr6_nn : 0 ≤ r6 x := by unfold r6 r2; positivity
  have hs_nn : 0 ≤ s := by positivity
  set a : ℝ := Real.sqrt s
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg s
  have ha_sq : a ^ 2 = s := Real.sq_sqrt hs_nn
  have hPsq : Pfun x ^ 2 ≤ r6 x := by
    nlinarith [Pfun_sq_add_Qfun_sq x, sq_nonneg (Qfun x)]
  have hprod_sq : (K * x 2 * Pfun x) ^ 2 ≤ a ^ 2 := by
    rw [ha_sq]
    have : (K * x 2 * Pfun x) ^ 2 = K ^ 2 * x 2 ^ 2 * Pfun x ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hPsq (by positivity)
  have hbound : -a ≤ K * x 2 * Pfun x := by
    nlinarith [sq_nonneg (a + K * x 2 * Pfun x)]
  have hD_pos : 0 < 1 + (1 / 3 : ℝ) * s := by linarith
  have hD_sub : (1 / 4 : ℝ) ≤ (1 + (1 / 3 : ℝ) * s) - a := by
    nlinarith [sq_nonneg (a - 3 / 2), ha_sq]
  nlinarith [mul_le_mul_of_nonneg_left hbound (le_of_lt hD_pos)]

lemma denFun_ne_zero (K : ℝ) (x : Space) : denFun K x ≠ 0 := by
  linarith [denFun_ge K x]

noncomputable def f (K : ℝ) (x : Space) : ℝ :=
  hPoly (x 2) + bPoly (x 2) * (numFun K x / denFun K x)

lemma f_neg (K : ℝ) (x : Space) : f K (-x) = -f K x := by
  have hr2 : r2 (-x) = r2 x := by unfold r2; simp
  have hr6 : r6 (-x) = r6 x := by unfold r6; rw [hr2]
  have hP : Pfun (-x) = -Pfun x := by unfold Pfun; simp; ring
  have hD : Dfun K (-x) = Dfun K x := by unfold Dfun; rw [hr6]; simp
  have hnum : numFun K (-x) = -numFun K x := by
    unfold numFun; rw [hD, hr6, hP]; simp; ring
  have hden : denFun K (-x) = denFun K x := by
    unfold denFun; rw [hD, hr6, hP]; simp
  unfold f
  rw [hnum, hden]
  simp only [PiLp.neg_apply, hPoly_neg, bPoly_neg]
  ring

lemma f_rot120 (K : ℝ) (x : Space) : f K (rot120 x) = f K x := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : rot120 x 2 = x 2 := rfl
  have hr2 : r2 (rot120 x) = r2 x := by
    unfold r2; simp only [rot120_apply, rot120Fun, mkVec_0, mkVec_1]
    linear_combination ((1 / 4 : ℝ) * x 0 ^ 2 + (1 / 4 : ℝ) * x 1 ^ 2) * h3
  have hr6 : r6 (rot120 x) = r6 x := by unfold r6; rw [hr2]
  have hP : Pfun (rot120 x) = Pfun x := by
    unfold Pfun; simp only [rot120_apply, rot120Fun, mkVec_0, mkVec_1]
    have h3' : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
      calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
        _ = 3 * Real.sqrt 3 := by rw [h3]
    ring_nf
    rw [h3', h3]
    ring
  have hD : Dfun K (rot120 x) = Dfun K x := by unfold Dfun; rw [hr6, h2]
  have hnum : numFun K (rot120 x) = numFun K x := by unfold numFun; rw [hD, hr6, hP, h2]
  have hden : denFun K (rot120 x) = denFun K x := by unfold denFun; rw [hD, hr6, hP, h2]
  unfold f; rw [h2, hnum, hden]

lemma f_north (K : ℝ) : f K north = hPoly 1 := by
  unfold f numFun denFun Dfun Pfun r6 r2 north
  simp

lemma f_south (K : ℝ) : f K south = -hPoly 1 := by
  rw [south_eq_neg_north, f_neg, f_north]

lemma contDiff_coord (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Space => p.2 i) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).comp contDiff_snd

lemma contDiff_f : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Space => f p.1 p.2) := by
  have hK : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Space => p.1) := contDiff_fst
  have hx0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Space => p.2 0) := contDiff_coord 0
  have hx1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Space => p.2 1) := contDiff_coord 1
  have hx2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Space => p.2 2) := contDiff_coord 2
  have hh : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Space => hPoly (p.2 2)) := by
    unfold hPoly; fun_prop
  have hb : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Space => bPoly (p.2 2)) := by
    unfold bPoly; fun_prop
  have hr2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Space => r2 p.2) := by
    unfold r2; fun_prop
  have hr6 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Space => r6 p.2) := by
    unfold r6; exact hr2.pow 3
  have hP : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Space => Pfun p.2) := by
    unfold Pfun; fun_prop
  have hD : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Space => Dfun p.1 p.2) := by
    unfold Dfun; fun_prop
  have hnum : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Space => numFun p.1 p.2) := by
    unfold numFun; fun_prop
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Space => denFun p.1 p.2) := by
    unfold denFun; fun_prop
  unfold f
  exact hh.add (hb.mul (hnum.div hden (fun p => denFun_ne_zero p.1 p.2)))

lemma contDiff_f_fixed (K : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (f K) :=
  contDiff_f.comp (contDiff_const.prodMk contDiff_id)

/-! ### Critical points of f_K on the unit sphere are exactly north and south -/

noncomputable def mobiusCos (lam c : ℝ) : ℝ :=
  ((1 + lam ^ 2) * c + 2 * lam) / (1 + lam ^ 2 + 2 * lam * c)

noncomputable def lamFun (K z : ℝ) : ℝ :=
  K * z * ((1 - z ^ 2) * Real.sqrt (1 - z ^ 2)) /
    (1 + (1 / 3 : ℝ) * K ^ 2 * z ^ 2 * (1 - z ^ 2) ^ 3)

lemma lamFun_neg (K z : ℝ) : lamFun K (-z) = -lamFun K z := by
  unfold lamFun; ring

lemma lamFun_abs_lt_one (K z : ℝ) (hz : |z| ≤ 1) : |lamFun K z| < 1 := by
  unfold lamFun
  have h1 : 0 ≤ 1 - z ^ 2 := by nlinarith [abs_le.mp hz]
  set t : ℝ := K * z * ((1 - z ^ 2) * Real.sqrt (1 - z ^ 2))
  have ht2 : t ^ 2 = K ^ 2 * z ^ 2 * (1 - z ^ 2) ^ 3 := by
    have hsq : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt h1
    calc t ^ 2 = K ^ 2 * z ^ 2 * (1 - z ^ 2) ^ 2 * Real.sqrt (1 - z ^ 2) ^ 2 := by ring
      _ = K ^ 2 * z ^ 2 * (1 - z ^ 2) ^ 3 := by rw [hsq]; ring
  have hden_eq : 1 + (1 / 3 : ℝ) * K ^ 2 * z ^ 2 * (1 - z ^ 2) ^ 3 = 1 + (1 / 3 : ℝ) * t ^ 2 := by
    rw [ht2]; ring
  have hden_pos : 0 < 1 + (1 / 3 : ℝ) * K ^ 2 * z ^ 2 * (1 - z ^ 2) ^ 3 := by positivity
  rw [abs_div, abs_of_pos hden_pos, div_lt_one hden_pos, hden_eq]
  have : |t| ^ 2 = t ^ 2 := sq_abs t
  nlinarith [sq_nonneg (|t| - 3 / 2)]

lemma mobiusCos_den_pos {lam c : ℝ} (hlam : |lam| < 1) (hc : |c| ≤ 1) :
    0 < 1 + lam ^ 2 + 2 * lam * c := by
  have h1 : -1 ≤ c ∧ c ≤ 1 := abs_le.mp hc
  have h2 : -1 < lam ∧ lam < 1 := abs_lt.mp hlam
  have h3 : -(2 * |lam|) ≤ 2 * lam * c := by
    have : |2 * lam * c| ≤ 2 * |lam| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [abs_nonneg lam]
    linarith [(abs_le.mp this).1]
  have : |lam| ^ 2 = lam ^ 2 := sq_abs lam
  nlinarith [sq_nonneg (1 - |lam|)]

lemma f_unit_eq_mobius (K z φ : ℝ) (hz : |z| ≤ 1) :
    f K (unitVec z φ) =
      hPoly z + Bfun z * mobiusCos (lamFun K z) (Real.cos (3 * φ)) := by
  unfold unitVec
  set s := Real.sqrt (1 - z ^ 2)
  have h1 : 0 ≤ 1 - z ^ 2 := by nlinarith [abs_le.mp hz]
  have hs2 : s ^ 2 = 1 - z ^ 2 := Real.sq_sqrt h1
  set x := mkVec (s * Real.cos φ) (s * Real.sin φ) z
  have hr2 : r2 x = 1 - z ^ 2 := by
    unfold r2 x
    simp only [mkVec_0, mkVec_1]
    have hsc := Real.sin_sq_add_cos_sq φ
    calc (s * Real.cos φ) ^ 2 + (s * Real.sin φ) ^ 2
        = s ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
      _ = 1 - z ^ 2 := by rw [hsc, hs2]; ring
  have hr6 : r6 x = (1 - z ^ 2) ^ 3 := by unfold r6; rw [hr2]
  have hP : Pfun x = (1 - z ^ 2) * s * Real.cos (3 * φ) := by
    unfold Pfun x
    simp only [mkVec_0, mkVec_1]
    have hcos3 : Real.cos (3 * φ) = Real.cos φ ^ 3 - 3 * Real.cos φ * Real.sin φ ^ 2 := by
      rw [show 3 * φ = 2 * φ + φ by ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
      have hsc := Real.sin_sq_add_cos_sq φ
      linear_combination Real.cos φ * hsc
    rw [hcos3]
    calc (s * Real.cos φ) ^ 3 - 3 * (s * Real.cos φ) * (s * Real.sin φ) ^ 2
        = s ^ 2 * s * (Real.cos φ ^ 3 - 3 * Real.cos φ * Real.sin φ ^ 2) := by ring
      _ = (1 - z ^ 2) * s * (Real.cos φ ^ 3 - 3 * Real.cos φ * Real.sin φ ^ 2) := by rw [hs2]
  have hD : Dfun K x = 1 + (1 / 3 : ℝ) * K ^ 2 * z ^ 2 * (1 - z ^ 2) ^ 3 := by
    unfold Dfun; rw [hr6]; rfl
  have hD_pos : 0 < Dfun K x := by rw [hD]; positivity
  have hD_ne : Dfun K x ≠ 0 := ne_of_gt hD_pos
  have hden_ne : denFun K x ≠ 0 := denFun_ne_zero K x
  set lam := lamFun K z
  have hlam_mul : lam * Dfun K x = K * z * ((1 - z ^ 2) * s) := by
    unfold lam lamFun; rw [← hD]; field_simp [hD_ne]; rfl
  have hmden_ne : 1 + lam ^ 2 + 2 * lam * Real.cos (3 * φ) ≠ 0 :=
    ne_of_gt (mobiusCos_den_pos (lamFun_abs_lt_one K z hz) (Real.abs_cos_le_one _))
  unfold f Bfun mobiusCos
  simp only [x, mkVec_2]
  congr 1
  have hnum_eq : numFun K x / denFun K x =
      (1 - z ^ 2) * s * (((1 + lam ^ 2) * Real.cos (3 * φ) + 2 * lam) /
        (1 + lam ^ 2 + 2 * lam * Real.cos (3 * φ))) := by
    rw [eq_comm, ← mul_div_assoc, div_eq_div_iff hmden_ne hden_ne]
    unfold numFun denFun
    rw [hr6, hP]
    simp only [x, mkVec_2]
    have hsq3 : ((1 - z ^ 2) * s) ^ 2 = (1 - z ^ 2) ^ 3 := by
      calc ((1 - z ^ 2) * s) ^ 2 = (1 - z ^ 2) ^ 2 * s ^ 2 := by ring
        _ = (1 - z ^ 2) ^ 3 := by rw [hs2]; ring
    have hlam2 : (lam * Dfun K x) ^ 2 = K ^ 2 * z ^ 2 * (1 - z ^ 2) ^ 3 := by
      rw [hlam_mul]
      calc (K * z * ((1 - z ^ 2) * s)) ^ 2 = K ^ 2 * z ^ 2 * ((1 - z ^ 2) * s) ^ 2 := by ring
        _ = K ^ 2 * z ^ 2 * (1 - z ^ 2) ^ 3 := by rw [hsq3]
    have hD2_ne : Dfun K x ^ 2 ≠ 0 := pow_ne_zero 2 hD_ne
    apply mul_right_cancel₀ hD2_ne
    have hL : (1 - z ^ 2) * s * ((1 + lam ^ 2) * Real.cos (3 * φ) + 2 * lam) *
        (Dfun K x ^ 2 + 2 * Dfun K x * K * z * ((1 - z ^ 2) * s * Real.cos (3 * φ)) +
          K ^ 2 * z ^ 2 * (1 - z ^ 2) ^ 3) * Dfun K x ^ 2 =
        (1 - z ^ 2) * s * ((Dfun K x ^ 2 + (lam * Dfun K x) ^ 2) * Real.cos (3 * φ) +
          2 * Dfun K x * (lam * Dfun K x)) *
        (Dfun K x ^ 2 + 2 * Dfun K x * K * z * ((1 - z ^ 2) * s * Real.cos (3 * φ)) +
          K ^ 2 * z ^ 2 * (1 - z ^ 2) ^ 3) := by ring
    have hR : ((Dfun K x ^ 2 + K ^ 2 * z ^ 2 * (1 - z ^ 2) ^ 3) *
          ((1 - z ^ 2) * s * Real.cos (3 * φ)) +
          2 * Dfun K x * K * z * (1 - z ^ 2) ^ 3) *
        (1 + lam ^ 2 + 2 * lam * Real.cos (3 * φ)) * Dfun K x ^ 2 =
        ((Dfun K x ^ 2 + K ^ 2 * z ^ 2 * (1 - z ^ 2) ^ 3) *
          ((1 - z ^ 2) * s * Real.cos (3 * φ)) +
          2 * Dfun K x * K * z * (1 - z ^ 2) ^ 3) *
        (Dfun K x ^ 2 + (lam * Dfun K x) ^ 2 + 2 * Dfun K x * (lam * Dfun K x) * Real.cos (3 * φ)) := by ring
    rw [hL, hR, hlam2, hlam_mul]
    have hs3 : s ^ 3 = (1 - z ^ 2) * s := by
      calc s ^ 3 = s ^ 2 * s := by ring
        _ = (1 - z ^ 2) * s := by rw [hs2]
    ring_nf
    rw [hs3, hs2]
    ring
  rw [hnum_eq]
  ring

lemma fderiv_f_north_tangent (K : ℝ) {w : Space} (hw : ⟪w, north⟫ = 0) :
    fderiv ℝ (f K) north w = 0 := by
  have hw2 : w 2 = 0 := by
    rw [space_inner] at hw; simp [north] at hw; exact hw
  have hγ : HasDerivAt (fun t : ℝ => north + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add north
  have hcomp : HasDerivAt (fun t : ℝ => f K (north + t • w)) (fderiv ℝ (f K) north w) 0 := by
    have hd : HasFDerivAt (f K) (fderiv ℝ (f K) north) (north + (0 : ℝ) • w) := by
      simpa using ((contDiff_f_fixed K).differentiable (by simp) north).hasFDerivAt
    exact hd.comp_hasDerivAt 0 hγ
  have h0 : HasDerivAt (fun t : ℝ => f K (north + t • w)) 0 0 := by
    have hval : (fun t : ℝ => f K (north + t • w)) =
        fun t : ℝ => hPoly 1 + bPoly 1 *
          (numFun K (north + t • w) / denFun K (north + t • w)) := by
      ext t; unfold f; simp [north, hw2]
    rw [hval]
    have hr2_eq : ∀ t : ℝ, r2 (north + t • w) = t ^ 2 * (w 0 ^ 2 + w 1 ^ 2) := by
      intro t; unfold r2; simp [north]; ring
    have hr6_eq : ∀ t : ℝ, r6 (north + t • w) = t ^ 6 * (w 0 ^ 2 + w 1 ^ 2) ^ 3 := by
      intro t; unfold r6; rw [hr2_eq]; ring
    have hP_eq : ∀ t : ℝ, Pfun (north + t • w) = t ^ 3 * (w 0 ^ 3 - 3 * w 0 * w 1 ^ 2) := by
      intro t; unfold Pfun; simp [north]; ring
    have hD_eq : ∀ t : ℝ, Dfun K (north + t • w) =
        1 + (1 / 3 : ℝ) * K ^ 2 * (t ^ 6 * (w 0 ^ 2 + w 1 ^ 2) ^ 3) := by
      intro t; unfold Dfun; rw [hr6_eq]; simp [north, hw2]
    let rest : ℝ → ℝ := fun t =>
      ((Dfun K (north + t • w)) ^ 2 + K ^ 2 * (t ^ 6 * (w 0 ^ 2 + w 1 ^ 2) ^ 3)) *
        (w 0 ^ 3 - 3 * w 0 * w 1 ^ 2) +
      2 * Dfun K (north + t • w) * K * t ^ 3 * (w 0 ^ 2 + w 1 ^ 2) ^ 3
    have hnum_eq : (fun t : ℝ => numFun K (north + t • w)) = fun t : ℝ => t ^ 3 * rest t := by
      ext t; unfold numFun rest; rw [hr6_eq, hP_eq]; simp [north, hw2]; ring
    have ht3 : HasDerivAt (fun t : ℝ => t ^ 3) 0 0 :=
      (hasDerivAt_pow 3 (0 : ℝ)).congr_deriv (by norm_num)
    have hrest_diff : DifferentiableAt ℝ rest 0 := by
      change DifferentiableAt ℝ (fun t =>
        ((Dfun K (north + t • w)) ^ 2 + K ^ 2 * (t ^ 6 * (w 0 ^ 2 + w 1 ^ 2) ^ 3)) *
          (w 0 ^ 3 - 3 * w 0 * w 1 ^ 2) +
        2 * Dfun K (north + t • w) * K * t ^ 3 * (w 0 ^ 2 + w 1 ^ 2) ^ 3) 0
      simp_rw [hD_eq]; fun_prop
    have hnum_d : HasDerivAt (fun t : ℝ => numFun K (north + t • w)) 0 0 := by
      rw [hnum_eq]
      exact (ht3.mul hrest_diff.hasDerivAt).congr_deriv (by simp)
    have hden_diff : DifferentiableAt ℝ (fun t : ℝ => denFun K (north + t • w)) 0 := by
      have : (fun t : ℝ => denFun K (north + t • w)) =
          fun t : ℝ => Dfun K (north + t • w) ^ 2 +
            2 * Dfun K (north + t • w) * K * 1 * (t ^ 3 * (w 0 ^ 3 - 3 * w 0 * w 1 ^ 2)) +
            K ^ 2 * 1 ^ 2 * (t ^ 6 * (w 0 ^ 2 + w 1 ^ 2) ^ 3) := by
        ext t; unfold denFun; rw [hr6_eq, hP_eq]; simp [north, hw2]
      rw [this]; simp_rw [hD_eq]; fun_prop
    have hnum0 : numFun K north = 0 := by
      have := congr_fun hnum_eq 0
      simpa using this
    have hdiv_d : HasDerivAt (fun t : ℝ => numFun K (north + t • w) / denFun K (north + t • w))
        0 0 :=
      (hnum_d.div hden_diff.hasDerivAt (denFun_ne_zero K _)).congr_deriv (by simp [hnum0])
    exact ((hdiv_d.const_mul (bPoly 1)).const_add (hPoly 1)).congr_deriv (by ring)
  exact hcomp.unique h0

lemma fderiv_f_south_tangent (K : ℝ) {w : Space} (hw : ⟪w, south⟫ = 0) :
    fderiv ℝ (f K) south w = 0 := by
  have hw' : ⟪w, north⟫ = 0 := by
    rw [south_eq_neg_north, inner_neg_right, neg_eq_zero] at hw; exact hw
  have hneg : f K = fun x => -(f K (-x)) := by
    ext x; rw [f_neg, neg_neg]
  have hd : HasFDerivAt (f K) (fderiv ℝ (f K) north) north :=
    ((contDiff_f_fixed K).differentiable (by simp) north).hasFDerivAt
  have hd_neg : HasFDerivAt (fun x : Space => -(f K (-x)))
      (-((fderiv ℝ (f K) north).comp (-ContinuousLinearMap.id ℝ Space))) south := by
    have h1 : HasFDerivAt (fun x : Space => -x) (-ContinuousLinearMap.id ℝ Space) south :=
      (hasFDerivAt_id south).neg
    have h2 : HasFDerivAt (f K) (fderiv ℝ (f K) north) (-south) := by
      simpa [south_eq_neg_north] using hd
    exact (h2.comp south h1).neg
  rw [← hneg] at hd_neg
  rw [hd_neg.fderiv]
  simp [fderiv_f_north_tangent K hw']

lemma hasDerivAt_mkVec {a b c : ℝ → ℝ} {a' b' c' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s => mkVec (a s) (b s) (c s)) (mkVec a' b' c') t := by
  have h : (fun s => mkVec (a s) (b s) (c s)) =
      fun s => a s • mkVec 1 0 0 + b s • mkVec 0 1 0 + c s • mkVec 0 0 1 := by
    ext s i; fin_cases i <;> simp [mkVec]
  have hv : mkVec a' b' c' = a' • mkVec 1 0 0 + b' • mkVec 0 1 0 + c' • mkVec 0 0 1 := by
    apply space_ext <;> simp [mkVec]
  rw [h, hv]
  exact ((ha.smul_const _).add (hb.smul_const _)).add (hc.smul_const _)

lemma crit_sin3_eq_zero (K z φ : ℝ) (hz : |z| < 1)
    (hcrit : ∀ w : Space, ⟪w, unitVec z φ⟫ = 0 → fderiv ℝ (f K) (unitVec z φ) w = 0) :
    Real.sin (3 * φ) = 0 := by
  set s := Real.sqrt (1 - z ^ 2)
  set u := unitVec z φ
  have hdf : HasFDerivAt (f K) (fderiv ℝ (f K) u) u :=
    ((contDiff_f_fixed K).differentiable (by simp) u).hasFDerivAt
  let γ₁ : ℝ → Space := fun t => unitVec z (φ + t)
  let v₁ : Space := mkVec (-(s * Real.sin φ)) (s * Real.cos φ) 0
  have hγ₁0 : γ₁ 0 = u := by simp [γ₁, u]
  have hγ₁_deriv : HasDerivAt γ₁ v₁ 0 := by
    have hc : HasDerivAt (fun t : ℝ => s * Real.cos (φ + t)) (-(s * Real.sin φ)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add φ).cos.const_mul s).congr_deriv (by simp)
    have hs' : HasDerivAt (fun t : ℝ => s * Real.sin (φ + t)) (s * Real.cos φ) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add φ).sin.const_mul s).congr_deriv (by simp)
    have hz' : HasDerivAt (fun _ : ℝ => z) 0 0 := hasDerivAt_const 0 z
    exact hasDerivAt_mkVec hc hs' hz'
  have hv₁_orth : ⟪v₁, u⟫ = 0 := by
    rw [space_inner]; simp [v₁, u, unitVec, s]; ring
  have hcomp₁ : HasDerivAt (fun t => f K (γ₁ t)) 0 0 := by
    have hdf' : HasFDerivAt (f K) (fderiv ℝ (f K) u) (γ₁ 0) := by rwa [hγ₁0]
    have h := hdf'.comp_hasDerivAt 0 hγ₁_deriv
    rw [hcrit v₁ hv₁_orth] at h
    exact h
  have hγ₁_val : (fun t => f K (γ₁ t)) =
      fun t => hPoly z + Bfun z * mobiusCos (lamFun K z) (Real.cos (3 * (φ + t))) := by
    ext t; exact f_unit_eq_mobius K z (φ + t) (le_of_lt hz)
  set lam := lamFun K z
  have hlam : |lam| < 1 := lamFun_abs_lt_one K z (le_of_lt hz)
  have hcos3_d : HasDerivAt (fun t : ℝ => Real.cos (3 * (φ + t))) (-3 * Real.sin (3 * φ)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 3 * (φ + t)) 3 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add φ).const_mul (3 : ℝ)).congr_deriv (by ring)
    exact h1.cos.congr_deriv (by simp; ring)
  have hmob_d : HasDerivAt (fun t : ℝ => mobiusCos lam (Real.cos (3 * (φ + t))))
      ((1 - lam ^ 2) ^ 2 / (1 + lam ^ 2 + 2 * lam * Real.cos (3 * φ)) ^ 2 *
        (-3 * Real.sin (3 * φ))) 0 := by
    unfold mobiusCos
    have hnum_d : HasDerivAt (fun t : ℝ => (1 + lam ^ 2) * Real.cos (3 * (φ + t)) + 2 * lam)
        ((1 + lam ^ 2) * (-3 * Real.sin (3 * φ))) 0 :=
      (hcos3_d.const_mul (1 + lam ^ 2)).add_const (2 * lam)
    have hden_d : HasDerivAt (fun t : ℝ => 1 + lam ^ 2 + 2 * lam * Real.cos (3 * (φ + t)))
        (2 * lam * (-3 * Real.sin (3 * φ))) 0 :=
      (hcos3_d.const_mul (2 * lam)).const_add (1 + lam ^ 2)
    have hden_ne : 1 + lam ^ 2 + 2 * lam * Real.cos (3 * (φ + 0)) ≠ 0 := by
      rw [add_zero]
      exact ne_of_gt (mobiusCos_den_pos hlam (Real.abs_cos_le_one _))
    refine (hnum_d.div hden_d hden_ne).congr_deriv ?_
    have hne : 1 + lam ^ 2 + 2 * lam * Real.cos (3 * φ) ≠ 0 := by simpa using hden_ne
    simp only [add_zero]
    field_simp [hne]
    ring
  have hcomp₁' : HasDerivAt (fun t => f K (γ₁ t))
      (Bfun z * ((1 - lam ^ 2) ^ 2 / (1 + lam ^ 2 + 2 * lam * Real.cos (3 * φ)) ^ 2 *
        (-3 * Real.sin (3 * φ)))) 0 := by
    rw [hγ₁_val]
    exact (hmob_d.const_mul (Bfun z)).const_add (hPoly z)
  have hderiv₁_zero := hcomp₁'.unique hcomp₁
  have hBpos : 0 < Bfun z := Bfun_pos hz
  have h1mlam_pos : 0 < (1 - lam ^ 2) ^ 2 := by
    have : lam ^ 2 < 1 := by nlinarith [abs_lt.mp hlam]
    positivity
  have hmden_pos : 0 < (1 + lam ^ 2 + 2 * lam * Real.cos (3 * φ)) ^ 2 := by
    have := mobiusCos_den_pos hlam (Real.abs_cos_le_one (3 * φ))
    positivity
  have hfactor_pos : 0 < Bfun z * ((1 - lam ^ 2) ^ 2 /
      (1 + lam ^ 2 + 2 * lam * Real.cos (3 * φ)) ^ 2) := by positivity
  nlinarith

lemma crit_meridian_absurd (K z φ : ℝ) (hz : |z| < 1)
    (hcos3 : Real.cos (3 * φ) = 1 ∨ Real.cos (3 * φ) = -1)
    (hcrit : ∀ w : Space, ⟪w, unitVec z φ⟫ = 0 → fderiv ℝ (f K) (unitVec z φ) w = 0) :
    False := by
  set s := Real.sqrt (1 - z ^ 2)
  have h1mz2 : 0 < 1 - z ^ 2 := by nlinarith [abs_lt.mp hz]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1mz2
  set u := unitVec z φ
  have hdf : HasFDerivAt (f K) (fderiv ℝ (f K) u) u :=
    ((contDiff_f_fixed K).differentiable (by simp) u).hasFDerivAt
  let γ₂ : ℝ → Space := fun t => unitVec t φ
  let v₂ : Space := mkVec (-z / s * Real.cos φ) (-z / s * Real.sin φ) 1
  have hsr_d : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2)) (-z / s) z := by
    have hu' : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * z) z :=
      ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_pow 2 z)).congr_deriv (by ring)
    refine (hu'.sqrt (ne_of_gt h1mz2)).congr_deriv ?_
    have hs_eq : Real.sqrt (1 - z ^ 2) = s := rfl
    rw [hs_eq]
    field_simp [ne_of_gt hs_pos]
  have hγ₂_deriv : HasDerivAt γ₂ v₂ z :=
    hasDerivAt_mkVec (hsr_d.mul_const (Real.cos φ)) (hsr_d.mul_const (Real.sin φ)) (hasDerivAt_id z)
  have hv₂_orth : ⟪v₂, u⟫ = 0 := by
    rw [space_inner]
    simp only [v₂, u, unitVec, mkVec_0, mkVec_1, mkVec_2]
    have hsc := Real.sin_sq_add_cos_sq φ
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hs_eq : Real.sqrt (1 - z ^ 2) = s := rfl
    rw [hs_eq]
    field_simp [hs_ne]
    linear_combination -z * hsc
  have hcomp₂ : HasDerivAt (fun t => f K (γ₂ t)) 0 z := by
    have h := hdf.comp_hasDerivAt z hγ₂_deriv
    rw [hcrit v₂ hv₂_orth] at h
    exact h
  have hnhds : ∀ᶠ t in nhds z, |t| < 1 :=
    (continuous_abs.isOpen_preimage (Set.Iio 1) isOpen_Iio).mem_nhds hz
  rcases hcos3 with hcos1 | hcosm1
  · have hev : (fun t => f K (γ₂ t)) =ᶠ[nhds z] fun t => hPoly t + Bfun t := by
      filter_upwards [hnhds] with t ht
      change f K (unitVec t φ) = _
      rw [f_unit_eq_mobius K t φ (le_of_lt ht), hcos1]
      have hlam_t : |lamFun K t| < 1 := lamFun_abs_lt_one K t (le_of_lt ht)
      have hmob1 : mobiusCos (lamFun K t) 1 = 1 := by
        unfold mobiusCos
        have hd : 1 + lamFun K t ^ 2 + 2 * lamFun K t * 1 ≠ 0 := by nlinarith [abs_lt.mp hlam_t]
        rw [div_eq_iff hd]; ring
      rw [hmob1, mul_one]
    have hcomp₂' := ((hasDerivAt_hPoly z).add (hasDerivAt_Bfun hz)).congr_of_eventuallyEq hev
    have h0 := hcomp₂'.unique hcomp₂
    have hlt := hPoly'_gt_abs_Bfun' (le_of_lt hz)
    linarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2]
  · have hev : (fun t => f K (γ₂ t)) =ᶠ[nhds z] fun t => hPoly t - Bfun t := by
      filter_upwards [hnhds] with t ht
      change f K (unitVec t φ) = _
      rw [f_unit_eq_mobius K t φ (le_of_lt ht), hcosm1]
      have hlam_t : |lamFun K t| < 1 := lamFun_abs_lt_one K t (le_of_lt ht)
      have hmobm1 : mobiusCos (lamFun K t) (-1) = -1 := by
        unfold mobiusCos
        have hd : 1 + lamFun K t ^ 2 + 2 * lamFun K t * (-1) ≠ 0 := by nlinarith [abs_lt.mp hlam_t]
        rw [div_eq_iff hd]; ring
      rw [hmobm1]; ring
    have hcomp₂' := ((hasDerivAt_hPoly z).sub (hasDerivAt_Bfun hz)).congr_of_eventuallyEq hev
    have h0 := hcomp₂'.unique hcomp₂
    have hlt := hPoly'_gt_abs_Bfun' (le_of_lt hz)
    linarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2]

lemma fderiv_f_tangent_eq_zero_iff (K : ℝ) {u : Space} (hu : ‖u‖ = 1) :
    (∀ w : Space, ⟪w, u⟫ = 0 → fderiv ℝ (f K) u w = 0) ↔ u = north ∨ u = south := by
  constructor
  · intro hcrit
    by_contra hns
    push Not at hns
    set z : ℝ := u 2
    have hnorm : u 0 ^ 2 + u 1 ^ 2 + z ^ 2 = 1 := by
      have := space_norm_sq u; rw [hu, one_pow] at this; linarith
    have hz_lt : |z| < 1 := by
      have hz_le : z ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      have hne1 : z ≠ 1 := by
        intro h1
        have h00 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
        have h01 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
        exact hns.1 (space_ext h00 h01 h1)
      have hnem1 : z ≠ -1 := by
        intro h1
        have h00 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
        have h01 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
        exact hns.2 (space_ext h00 h01 h1)
      have hlt1 : z ^ 2 < 1 := by
        refine lt_of_le_of_ne hz_le ?_
        intro heq
        have : (z - 1) * (z + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact hne1 (by linarith)
        · exact hnem1 (by linarith)
      rw [abs_lt]; constructor <;> nlinarith
    have h1mz2 : 0 < 1 - z ^ 2 := by nlinarith [abs_lt.mp hz_lt]
    set s : ℝ := Real.sqrt (1 - z ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr h1mz2
    have hs2 : s ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (le_of_lt h1mz2)
    have hcs_sq : (u 0 / s) ^ 2 + (u 1 / s) ^ 2 = 1 := by
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      field_simp [hs_ne]; nlinarith [hs2]
    set c : ℂ := ⟨u 0 / s, u 1 / s⟩
    set φ : ℝ := Complex.arg c
    have hnorm_c : ‖c‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have hre : c.re = u 0 / s := rfl
      have him : c.im = u 1 / s := rfl
      rw [hre, him, show u 0 / s * (u 0 / s) + u 1 / s * (u 1 / s) = 1 by nlinarith [hcs_sq]]
      exact Real.sqrt_one
    have hc_ne : c ≠ 0 := by intro h; rw [h, norm_zero] at hnorm_c; norm_num at hnorm_c
    have hcos : Real.cos φ = u 0 / s := by simpa [c, hnorm_c] using Complex.cos_arg hc_ne
    have hsin : Real.sin φ = u 1 / s := by simpa [c, hnorm_c] using Complex.sin_arg c
    have hu0 : s * Real.cos φ = u 0 := by rw [hcos]; field_simp [ne_of_gt hs_pos]
    have hu1 : s * Real.sin φ = u 1 := by rw [hsin]; field_simp [ne_of_gt hs_pos]
    have hu_eq : unitVec z φ = u := by
      apply space_ext <;> simp [unitVec, s, hu0, hu1, z]
    have hcrit' : ∀ w : Space, ⟪w, unitVec z φ⟫ = 0 → fderiv ℝ (f K) (unitVec z φ) w = 0 := by
      simpa [hu_eq] using hcrit
    have hsin3 : Real.sin (3 * φ) = 0 := crit_sin3_eq_zero K z φ hz_lt hcrit'
    have hcos3 : Real.cos (3 * φ) = 1 ∨ Real.cos (3 * φ) = -1 := by
      have hsc := Real.sin_sq_add_cos_sq (3 * φ)
      rw [hsin3] at hsc
      have : (Real.cos (3 * φ) - 1) * (Real.cos (3 * φ) + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    exact crit_meridian_absurd K z φ hz_lt hcos3 hcrit'
  · rintro (rfl | rfl)
    · intro w hw; exact fderiv_f_north_tangent K hw
    · intro w hw; exact fderiv_f_south_tangent K hw

/-! ### Section 2: 1-homogeneous extension F, gradient gradF, and uniform bounds -/

noncomputable def F (K : ℝ) (v : Space) : ℝ :=
  if v = 0 then 0 else ‖v‖ * f K (‖v‖⁻¹ • v)

lemma F_unit (K : ℝ) {u : Space} (hu : ‖u‖ = 1) : F K u = f K u := by
  have hne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  simp [F, hne, hu]

lemma F_smul_pos (K : ℝ) {t : ℝ} (ht : 0 < t) (v : Space) : F K (t • v) = t * F K v := by
  by_cases hv : v = 0
  · simp [F, hv]
  · have htv : t • v ≠ 0 := smul_ne_zero (ne_of_gt ht) hv
    simp only [F, htv, hv, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_inv,
      smul_smul]
    have hinv : t⁻¹ * ‖v‖⁻¹ * t = ‖v‖⁻¹ := by field_simp [ne_of_gt ht]
    rw [hinv]
    ring

lemma contDiffOn_F :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Space => F p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ {v : Space | v ≠ 0}) := by
  have hraw : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Space => ‖p.2‖ * f p.1 (‖p.2‖⁻¹ • p.2))
      ((Set.univ : Set ℝ) ×ˢ {v : Space | v ≠ 0}) := by
    intro p hp
    have hp2 : p.2 ≠ 0 := hp.2
    have hnorm : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × Space => ‖q.2‖) p :=
      (contDiffAt_norm ℝ hp2).comp p (contDiffAt_snd (E := ℝ) (F := Space))
    have hnorm_ne : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.mpr hp2
    have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × Space => ‖q.2‖⁻¹) p :=
      hnorm.inv hnorm_ne
    have hunit : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × Space => ‖q.2‖⁻¹ • q.2) p :=
      hinv.smul (contDiffAt_snd (E := ℝ) (F := Space))
    have hf_comp : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × Space => f q.1 (‖q.2‖⁻¹ • q.2)) p :=
      contDiff_f.contDiffAt.comp p ((contDiffAt_fst (E := ℝ) (F := Space)).prodMk hunit)
    exact (hnorm.mul hf_comp).contDiffWithinAt
  refine hraw.congr ?_
  intro p hp
  have hp2 : p.2 ≠ 0 := hp.2
  simp [F, hp2]

lemma contDiffAt_F_fixed (K : ℝ) {v : Space} (hv : v ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (F K) v := by
  have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ {w : Space | w ≠ 0}) := isOpen_univ.prod isOpen_ne
  have hat : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × Space => F p.1 p.2) (K, v) :=
    contDiffOn_F.contDiffAt (hopen.mem_nhds ⟨trivial, hv⟩)
  exact hat.comp v ((contDiffAt_const (c := K)).prodMk contDiffAt_id)

noncomputable def gradF (K : ℝ) (v : Space) : Space :=
  (InnerProductSpace.toDual ℝ Space).symm (fderiv ℝ (F K) v)

lemma inner_gradF (K : ℝ) (v w : Space) : ⟪gradF K v, w⟫ = fderiv ℝ (F K) v w := by
  unfold gradF
  exact InnerProductSpace.toDual_symm_apply

lemma hasFDerivAt_F_gradF (K : ℝ) {u : Space} (hu : ‖u‖ = 1) :
    HasFDerivAt (F K) (InnerProductSpace.toDual ℝ Space (gradF K u)) u := by
  have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  have hd := ((contDiffAt_F_fixed K hu_ne).differentiableAt (by simp)).hasFDerivAt
  simpa [gradF] using hd

lemma continuousOn_gradF_sphere (K : ℝ) :
    ContinuousOn (gradF K) (Metric.sphere (0 : Space) 1) := by
  have hopen : IsOpen {v : Space | v ≠ 0} := isOpen_ne
  have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (F K) {v : Space | v ≠ 0} :=
    fun v hv => (contDiffAt_F_fixed K hv).contDiffWithinAt
  have hdf : ContinuousOn (fderiv ℝ (F K)) {v : Space | v ≠ 0} :=
    hcd.continuousOn_fderiv_of_isOpen hopen (by simp)
  have hsub : Metric.sphere (0 : Space) 1 ⊆ {v : Space | v ≠ 0} := by
    intro v hv h0
    simp only [Metric.mem_sphere, dist_zero_right] at hv
    rw [h0, norm_zero] at hv; norm_num at hv
  exact (InnerProductSpace.toDual ℝ Space).symm.continuous.comp_continuousOn (hdf.mono hsub)

lemma inner_gradF_self (K : ℝ) {u : Space} (hu : ‖u‖ = 1) : ⟪gradF K u, u⟫ = f K u := by
  rw [inner_gradF]
  have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  have hd : HasFDerivAt (F K) (fderiv ℝ (F K) u) u :=
    ((contDiffAt_F_fixed K hu_ne).differentiableAt (by simp)).hasFDerivAt
  have hγ : HasDerivAt (fun t : ℝ => t • u) u 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const u
  have hcomp : HasDerivAt (fun t : ℝ => F K (t • u)) (fderiv ℝ (F K) u u) 1 := by
    have hd' : HasFDerivAt (F K) (fderiv ℝ (F K) u) ((1 : ℝ) • u) := by simpa using hd
    exact hd'.comp_hasDerivAt 1 hγ
  have hev : (fun t : ℝ => F K (t • u)) =ᶠ[nhds (1 : ℝ)] fun t : ℝ => t * f K u := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    rw [F_smul_pos K ht u, F_unit K hu]
  have hlin : HasDerivAt (fun t : ℝ => F K (t • u)) (f K u) 1 :=
    (((hasDerivAt_id (1 : ℝ)).mul_const (f K u)).congr_deriv (by ring)).congr_of_eventuallyEq hev
  exact hcomp.unique hlin

lemma inner_gradF_tangent (K : ℝ) {u w : Space} (hu : ‖u‖ = 1) (hw : ⟪w, u⟫ = 0) :
    ⟪gradF K u, w⟫ = fderiv ℝ (f K) u w := by
  rw [inner_gradF]
  have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  have hdF : HasFDerivAt (F K) (fderiv ℝ (F K) u) (u + (0 : ℝ) • w) := by
    simpa using ((contDiffAt_F_fixed K hu_ne).differentiableAt (by simp)).hasFDerivAt
  have hγ : HasDerivAt (fun t : ℝ => u + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u
  have hcomp1 : HasDerivAt (fun t : ℝ => F K (u + t • w)) (fderiv ℝ (F K) u w) 0 := by
    exact hdF.comp_hasDerivAt 0 hγ
  have hnorm_sq_eq : ∀ t : ℝ, ‖u + t • w‖ ^ 2 = 1 + t ^ 2 * ‖w‖ ^ 2 := by
    intro t
    have hwu : ⟪u, w⟫ = 0 := by rw [real_inner_comm]; exact hw
    rw [norm_add_sq_real, hu, inner_smul_right, hwu, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hnorm_eq : ∀ t : ℝ, ‖u + t • w‖ = Real.sqrt (1 + t ^ 2 * ‖w‖ ^ 2) := by
    intro t; rw [← Real.sqrt_sq (norm_nonneg (u + t • w)), hnorm_sq_eq t]
  have hnorm_pos : ∀ t : ℝ, 0 < ‖u + t • w‖ := by
    intro t; rw [hnorm_eq t]; exact Real.sqrt_pos.mpr (by positivity)
  have hnorm_d : HasDerivAt (fun t : ℝ => ‖u + t • w‖) 0 0 := by
    simp_rw [hnorm_eq]
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * ‖w‖ ^ 2) 0 0 :=
      (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖w‖ ^ 2)).const_add 1).congr_deriv (by simp)
    exact (h1.sqrt (by norm_num)).congr_deriv (by simp)
  have hinv_d : HasDerivAt (fun t : ℝ => ‖u + t • w‖⁻¹) 0 0 := by
    have h0 : ‖u + (0 : ℝ) • w‖ ≠ 0 := ne_of_gt (hnorm_pos 0)
    exact (hnorm_d.inv h0).congr_deriv (by simp)
  have hunit_d : HasDerivAt (fun t : ℝ => ‖u + t • w‖⁻¹ • (u + t • w)) w 0 :=
    (hinv_d.smul hγ).congr_deriv (by simp [hu])
  have hdf : HasFDerivAt (f K) (fderiv ℝ (f K) u) (‖u + (0 : ℝ) • w‖⁻¹ • (u + (0 : ℝ) • w)) := by
    simpa [hu] using ((contDiff_f_fixed K).differentiable (by simp) u).hasFDerivAt
  have hf_d : HasDerivAt (fun t : ℝ => f K (‖u + t • w‖⁻¹ • (u + t • w)))
      (fderiv ℝ (f K) u w) 0 := by
    exact hdf.comp_hasDerivAt 0 hunit_d
  have hprod_d : HasDerivAt (fun t : ℝ => ‖u + t • w‖ * f K (‖u + t • w‖⁻¹ • (u + t • w)))
      (fderiv ℝ (f K) u w) 0 :=
    (hnorm_d.mul hf_d).congr_deriv (by simp [hu])
  have heq : (fun t : ℝ => F K (u + t • w)) =
      fun t : ℝ => ‖u + t • w‖ * f K (‖u + t • w‖⁻¹ • (u + t • w)) := by
    ext t
    have hne : u + t • w ≠ 0 := norm_pos_iff.mp (hnorm_pos t)
    simp [F, hne]
  rw [← heq] at hprod_d
  exact hcomp1.unique hprod_d

lemma gradF_eq_smul_iff (K : ℝ) {u : Space} (hu : ‖u‖ = 1) :
    gradF K u = f K u • u ↔ u = north ∨ u = south := by
  rw [← fderiv_f_tangent_eq_zero_iff K hu]
  constructor
  · intro heq w hw
    have hwu : ⟪u, w⟫ = 0 := by rw [real_inner_comm]; exact hw
    rw [← inner_gradF_tangent K hu hw, heq, inner_smul_left, hwu]
    simp
  · intro hcrit
    set d : Space := gradF K u - f K u • u
    have hdu : ⟪d, u⟫ = 0 := by
      simp only [d, inner_sub_left, inner_gradF_self K hu, inner_smul_left,
        real_inner_self_eq_norm_sq, hu]
      simp
    have hud : ⟪u, d⟫ = 0 := by rw [real_inner_comm]; exact hdu
    have hdd : ⟪d, d⟫ = 0 := by
      calc ⟪d, d⟫ = ⟪gradF K u, d⟫ - ⟪f K u • u, d⟫ := by simp only [d, inner_sub_left]
        _ = fderiv ℝ (f K) u d - f K u * ⟪u, d⟫ := by
            rw [inner_gradF_tangent K hu hdu, inner_smul_left]; simp
        _ = 0 := by rw [hcrit d hdu, hud]; ring
    have hd0 : d = 0 := inner_self_eq_zero.mp hdd
    exact sub_eq_zero.mp hd0

noncomputable def Fpair (p : ℝ × Space) : ℝ := F p.1 p.2

noncomputable def eDir (i : Fin 3) : ℝ × Space :=
  match i with
  | 0 => (0, mkVec 1 0 0)
  | 1 => (0, mkVec 0 1 0)
  | 2 => (0, mkVec 0 0 1)

noncomputable def phiDir (i : Fin 3) (p : ℝ × Space) : ℝ := fderiv ℝ Fpair p (eDir i)

def annSet : Set Space := {w : Space | (1 / 2 : ℝ) ≤ ‖w‖ ∧ ‖w‖ ≤ 2}

lemma annSet_compact : IsCompact annSet := by
  have hclosed : IsClosed annSet :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hsub : annSet ⊆ Metric.closedBall (0 : Space) 2 := by
    intro w hw; simp [Metric.mem_closedBall, dist_zero_right, hw.2]
  exact (isCompact_closedBall (0 : Space) 2).of_isClosed_subset hclosed hsub

lemma annSet_sub_open :
    Set.Icc (-9 : ℝ) 0 ×ˢ annSet ⊆ (Set.univ : Set ℝ) ×ˢ {v : Space | v ≠ 0} := by
  rintro ⟨K, w⟩ ⟨_, hw⟩
  refine ⟨trivial, ?_⟩
  intro h0
  change w = 0 at h0
  have h1 : (1 / 2 : ℝ) ≤ ‖w‖ := hw.1
  rw [h0, norm_zero] at h1
  linarith

lemma contDiffOn_phiDir (i : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (phiDir i) ((Set.univ : Set ℝ) ×ˢ {v : Space | v ≠ 0}) := by
  have hopen_U : IsOpen ((Set.univ : Set ℝ) ×ˢ {v : Space | v ≠ 0}) := isOpen_univ.prod isOpen_ne
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ Fpair) ((Set.univ : Set ℝ) ×ˢ {v : Space | v ≠ 0}) :=
    contDiffOn_F.fderiv_of_isOpen hopen_U (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (eDir i)).contDiff.comp_contDiffOn h1

lemma segment_mem_annSet {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hle : ‖v - u‖ ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    u + t • (v - u) ∈ annSet := by
  rcases ht with ⟨ht0, ht1⟩
  have hw_eq : u + t • (v - u) = (1 - t) • u + t • v := by module
  have hupper : ‖u + t • (v - u)‖ ≤ 2 := by
    calc ‖u + t • (v - u)‖ = ‖(1 - t) • u + t • v‖ := by rw [hw_eq]
      _ ≤ ‖(1 - t) • u‖ + ‖t • v‖ := norm_add_le _ _
      _ = (1 - t) * ‖u‖ + t * ‖v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
      _ = 1 := by rw [hu, hv]; ring
      _ ≤ 2 := by norm_num
  have hinner_uv : 2 * ⟪u, v⟫ = 2 - ‖v - u‖ ^ 2 := by
    have : ‖v - u‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪u, v⟫ + ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v u]
      ring
    rw [hu, hv] at this; linarith
  have hcomm : ⟪v, u⟫ = ⟪u, v⟫ := real_inner_comm u v
  have hsq : ‖u + t • (v - u)‖ ^ 2 = 1 - t * (1 - t) * ‖v - u‖ ^ 2 := by
    rw [hw_eq, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv, hcomm]
    simp only [starRingEnd_apply, star_trivial]
    linear_combination t * (1 - t) * hinner_uv
  have hlower : (1 / 2 : ℝ) ≤ ‖u + t • (v - u)‖ := by
    have hd2 : ‖v - u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (v - u)]
    have htprod : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hsq_ge : (1 / 4 : ℝ) ≤ ‖u + t • (v - u)‖ ^ 2 := by nlinarith [sq_nonneg ‖v - u‖]
    nlinarith [norm_nonneg (u + t • (v - u))]
  exact ⟨hlower, hupper⟩

lemma hasDerivAt_const_prod {K t : ℝ} {w : ℝ → Space} {d : Space} (hw : HasDerivAt w d t) :
    HasDerivAt (fun s : ℝ => (K, w s)) ((0 : ℝ), d) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((0 : ℝ), w s)) ((0 : ℝ), d) t :=
    (ContinuousLinearMap.inr ℝ ℝ Space).hasFDerivAt.comp_hasDerivAt t hw
  have h2 := h1.const_add (K, (0 : Space))
  simpa only [Prod.mk_add_mk, add_zero, zero_add] using h2

lemma F_quadratic_bound_small {C2_0 C2_1 C2_2 : ℝ}
    (hC2_0 : ∀ p ∈ Set.Icc (-9 : ℝ) 0 ×ˢ annSet, ‖fderiv ℝ (phiDir 0) p‖ ≤ C2_0)
    (hC2_1 : ∀ p ∈ Set.Icc (-9 : ℝ) 0 ×ˢ annSet, ‖fderiv ℝ (phiDir 1) p‖ ≤ C2_1)
    (hC2_2 : ∀ p ∈ Set.Icc (-9 : ℝ) 0 ×ˢ annSet, ‖fderiv ℝ (phiDir 2) p‖ ≤ C2_2)
    {K : ℝ} (hK : K ∈ Set.Icc (-9 : ℝ) 0)
    {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hle : ‖v - u‖ ≤ 1) :
    |F K v - F K u - ⟪gradF K u, v - u⟫| ≤
      (max C2_0 0 + max C2_1 0 + max C2_2 0) * ‖v - u‖ ^ 2 := by
  have hopen_U : IsOpen ((Set.univ : Set ℝ) ×ˢ {v : Space | v ≠ 0}) := isOpen_univ.prod isOpen_ne
  let d : Space := v - u
  let w : ℝ → Space := fun t => u + t • d
  let γ : ℝ → ℝ × Space := fun t => (K, w t)
  let vdir : ℝ × Space := (0, d)
  have hw_deriv : ∀ t : ℝ, HasDerivAt w d t := fun t =>
    (((hasDerivAt_id t).smul_const d).const_add u).congr_deriv (by simp)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ vdir t := fun t =>
    hasDerivAt_const_prod (hw_deriv t)
  let g : ℝ → ℝ := fun t => Fpair (γ t)
  let g' : ℝ → ℝ := fun t => fderiv ℝ Fpair (γ t) vdir
  let g'' : ℝ → ℝ := fun t =>
    d 0 * fderiv ℝ (phiDir 0) (γ t) vdir + d 1 * fderiv ℝ (phiDir 1) (γ t) vdir +
      d 2 * fderiv ℝ (phiDir 2) (γ t) vdir
  have hvdir_decomp : vdir = d 0 • eDir 0 + d 1 • eDir 1 + d 2 • eDir 2 := by
    ext i
    · simp [vdir, eDir]
    · fin_cases i <;> simp [vdir, eDir, mkVec]
  have hg'_eq : g' = fun t => d 0 * phiDir 0 (γ t) + d 1 * phiDir 1 (γ t) + d 2 * phiDir 2 (γ t) := by
    ext t
    simp only [g', phiDir]
    conv_lhs => rw [hvdir_decomp]
    simp [map_add, map_smul, smul_eq_mul]
  have hmem_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.Icc (-9 : ℝ) 0 ×ˢ annSet :=
    fun t ht => ⟨hK, segment_mem_annSet hu hv hle ht⟩
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    have hat : ContDiffAt ℝ (⊤ : ℕ∞) Fpair (γ t) :=
      contDiffOn_F.contDiffAt (hopen_U.mem_nhds (annSet_sub_open (hmem_seg t ht)))
    exact (hat.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hg'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t := by
    intro t ht
    rw [hg'_eq]
    have hcomp : ∀ i : Fin 3, HasDerivAt (fun s => phiDir i (γ s)) (fderiv ℝ (phiDir i) (γ t) vdir) t := by
      intro i
      have hat : ContDiffAt ℝ (⊤ : ℕ∞) (phiDir i) (γ t) :=
        (contDiffOn_phiDir i).contDiffAt (hopen_U.mem_nhds (annSet_sub_open (hmem_seg t ht)))
      exact (hat.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    exact (((hcomp 0).const_mul (d 0)).add ((hcomp 1).const_mul (d 1))).add
      ((hcomp 2).const_mul (d 2))
  have hg0 : g 0 = F K u := by simp [g, Fpair, γ, w]
  have hg1 : g 1 = F K v := by simp [g, Fpair, γ, w, d]
  have hg'0 : g' 0 = ⟪gradF K u, d⟫ := by
    rw [inner_gradF]
    have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
    have hF1 : HasDerivAt (fun t : ℝ => F K (w t)) (fderiv ℝ (F K) u d) 0 := by
      have hd : HasFDerivAt (F K) (fderiv ℝ (F K) u) (w 0) := by
        simpa [w] using ((contDiffAt_F_fixed K hu_ne).differentiableAt (by simp)).hasFDerivAt
      exact hd.comp_hasDerivAt 0 (hw_deriv 0)
    exact (hg_deriv 0 ⟨le_rfl, zero_le_one⟩).unique hF1
  let ψ : ℝ → ℝ := fun t => g t - g 0 - t * g' 0
  have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (g' t - g' 0) t := by
    intro t ht
    exact (((hg_deriv t ht).sub_const (g 0)).sub
      (((hasDerivAt_id t).mul_const (g' 0)).congr_deriv (by ring)))
  obtain ⟨c, ⟨hc0, hc1⟩, hψc⟩ := exists_hasDerivAt_eq_slope ψ (fun t => g' t - g' 0)
    (by norm_num : (0 : ℝ) < 1)
    (fun t ht => (hψ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht => hψ_deriv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
  obtain ⟨c', ⟨hc'0, hc'c⟩, hg'c⟩ := exists_hasDerivAt_eq_slope g' g'' hc0
    (fun t ht => (hg'_deriv t ⟨ht.1, le_trans ht.2 (le_of_lt hc1)⟩).continuousAt.continuousWithinAt)
    (fun t ht => hg'_deriv t ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) (le_of_lt hc1)⟩)
  have hc'_mem : γ c' ∈ Set.Icc (-9 : ℝ) 0 ×ˢ annSet :=
    ⟨hK, segment_mem_annSet hu hv hle ⟨le_of_lt hc'0, le_trans (le_of_lt hc'c) (le_of_lt hc1)⟩⟩
  have hvdir_norm : ‖vdir‖ = ‖d‖ := by simp [vdir, Prod.norm_def]
  have hdi : ∀ i : Fin 3, |d i| ≤ ‖d‖ := by
    intro i
    have hsq := space_norm_sq d
    match i with
    | 0 => nlinarith [sq_abs (d 0), sq_nonneg (d 1), sq_nonneg (d 2), norm_nonneg d]
    | 1 => nlinarith [sq_nonneg (d 0), sq_abs (d 1), sq_nonneg (d 2), norm_nonneg d]
    | 2 => nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_abs (d 2), norm_nonneg d]
  have hterm : ∀ i : Fin 3, ∀ C : ℝ, ‖fderiv ℝ (phiDir i) (γ c')‖ ≤ C →
      |d i * fderiv ℝ (phiDir i) (γ c') vdir| ≤ max C 0 * ‖d‖ ^ 2 := by
    intro i C hC
    rw [abs_mul, ← Real.norm_eq_abs (fderiv ℝ (phiDir i) (γ c') vdir)]
    have h1 : ‖fderiv ℝ (phiDir i) (γ c') vdir‖ ≤ max C 0 * ‖d‖ := by
      calc ‖fderiv ℝ (phiDir i) (γ c') vdir‖
          ≤ ‖fderiv ℝ (phiDir i) (γ c')‖ * ‖vdir‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (phiDir i) (γ c')‖ * ‖d‖ := by rw [hvdir_norm]
        _ ≤ max C 0 * ‖d‖ := mul_le_mul_of_nonneg_right (le_trans hC (le_max_left C 0)) (norm_nonneg d)
    have h2 := mul_le_mul (hdi i) h1 (norm_nonneg _) (norm_nonneg d)
    nlinarith
  have ht0 := hterm 0 C2_0 (hC2_0 (γ c') hc'_mem)
  have ht1 := hterm 1 C2_1 (hC2_1 (γ c') hc'_mem)
  have ht2 := hterm 2 C2_2 (hC2_2 (γ c') hc'_mem)
  have hg''_le : |g'' c'| ≤ (max C2_0 0 + max C2_1 0 + max C2_2 0) * ‖d‖ ^ 2 := by
    have htri : |g'' c'| ≤ |d 0 * fderiv ℝ (phiDir 0) (γ c') vdir| +
        |d 1 * fderiv ℝ (phiDir 1) (γ c') vdir| + |d 2 * fderiv ℝ (phiDir 2) (γ c') vdir| := by
      simp only [g'']
      linarith [abs_add_le (d 0 * fderiv ℝ (phiDir 0) (γ c') vdir + d 1 * fderiv ℝ (phiDir 1) (γ c') vdir)
        (d 2 * fderiv ℝ (phiDir 2) (γ c') vdir),
        abs_add_le (d 0 * fderiv ℝ (phiDir 0) (γ c') vdir) (d 1 * fderiv ℝ (phiDir 1) (γ c') vdir)]
    nlinarith
  have hdiff_eq : F K v - F K u - ⟪gradF K u, v - u⟫ = c * g'' c' := by
    have h1 : ψ 1 - ψ 0 = g' c - g' 0 := by simpa using hψc.symm
    have h2 : g' c - g' 0 = c * g'' c' := by
      have hc_ne : c ≠ 0 := ne_of_gt hc0
      rw [sub_zero] at hg'c
      field_simp [hc_ne] at hg'c
      linarith
    have h3 : ψ 1 - ψ 0 = F K v - F K u - ⟪gradF K u, d⟫ := by
      simp only [ψ, hg0, hg1, hg'0]; ring
    linarith
  rw [hdiff_eq, abs_mul, abs_of_pos hc0]
  have hnn : 0 ≤ (max C2_0 0 + max C2_1 0 + max C2_2 0) * ‖d‖ ^ 2 := by positivity
  nlinarith

lemma exists_uniform_bounds :
    ∃ (M₀ M₁ M₂ M_K : ℝ), 0 < M₀ ∧ 0 < M₁ ∧ 0 < M₂ ∧ 0 < M_K ∧
      (∀ K ∈ Set.Icc (-9 : ℝ) 0, ∀ u : Space, ‖u‖ = 1 → |f K u| ≤ M₀) ∧
      (∀ K ∈ Set.Icc (-9 : ℝ) 0, ∀ u v : Space, ‖u‖ = 1 → ‖v‖ = 1 →
        |f K u - f K v| ≤ M₁ * ‖u - v‖) ∧
      (∀ K ∈ Set.Icc (-9 : ℝ) 0, ∀ u v : Space, ‖u‖ = 1 → ‖v‖ = 1 →
        |F K v - F K u - ⟪gradF K u, v - u⟫| ≤ M₂ * ‖v - u‖ ^ 2) ∧
      (∀ K₁ ∈ Set.Icc (-9 : ℝ) 0, ∀ K₂ ∈ Set.Icc (-9 : ℝ) 0, ∀ u : Space, ‖u‖ = 1 →
        |f K₁ u - f K₂ u| ≤ M_K * |K₁ - K₂|) := by
  have hS_ball : IsCompact (Set.Icc (-9 : ℝ) 0 ×ˢ Metric.closedBall (0 : Space) 1) :=
    isCompact_Icc.prod (isCompact_closedBall (0 : Space) 1)
  have hS_ball_conv : Convex ℝ (Set.Icc (-9 : ℝ) 0 ×ˢ Metric.closedBall (0 : Space) 1) :=
    (convex_Icc (-9 : ℝ) 0).prod (convex_closedBall (0 : Space) 1)
  obtain ⟨C₀, hC₀⟩ := hS_ball.exists_bound_of_continuousOn contDiff_f.continuous.continuousOn
  have hDf_cont : Continuous (fun p : ℝ × Space => fderiv ℝ (fun q : ℝ × Space => f q.1 q.2) p) :=
    contDiff_f.continuous_fderiv (by simp)
  obtain ⟨C₁, hC₁⟩ := hS_ball.exists_bound_of_continuousOn hDf_cont.continuousOn
  have hS_ann : IsCompact (Set.Icc (-9 : ℝ) 0 ×ˢ annSet) := isCompact_Icc.prod annSet_compact
  have hopen_U : IsOpen ((Set.univ : Set ℝ) ×ˢ {v : Space | v ≠ 0}) := isOpen_univ.prod isOpen_ne
  have hDF_cont : ContinuousOn (fderiv ℝ Fpair) (Set.Icc (-9 : ℝ) 0 ×ˢ annSet) :=
    (contDiffOn_F.continuousOn_fderiv_of_isOpen hopen_U (by simp)).mono annSet_sub_open
  have hDphi_cont : ∀ i : Fin 3, ContinuousOn (fderiv ℝ (phiDir i)) (Set.Icc (-9 : ℝ) 0 ×ˢ annSet) :=
    fun i => ((contDiffOn_phiDir i).continuousOn_fderiv_of_isOpen hopen_U (by simp)).mono annSet_sub_open
  obtain ⟨C_G, hC_G⟩ := hS_ann.exists_bound_of_continuousOn hDF_cont
  obtain ⟨C2_0, hC2_0⟩ := hS_ann.exists_bound_of_continuousOn (hDphi_cont 0)
  obtain ⟨C2_1, hC2_1⟩ := hS_ann.exists_bound_of_continuousOn (hDphi_cont 1)
  obtain ⟨C2_2, hC2_2⟩ := hS_ann.exists_bound_of_continuousOn (hDphi_cont 2)
  set C_2 : ℝ := max C2_0 0 + max C2_1 0 + max C2_2 0
  refine ⟨max C₀ 0 + 1, max C₁ 0 + 1, max C_2 (2 * (max C₀ 0 + 1) + (max C_G 0 + 1)) + 1,
    max C₁ 0 + 1, by positivity, by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · intro K hK u hu
    have hmem : (K, u) ∈ Set.Icc (-9 : ℝ) 0 ×ˢ Metric.closedBall (0 : Space) 1 :=
      ⟨hK, by simp [Metric.mem_closedBall, dist_zero_right, hu]⟩
    have := hC₀ (K, u) hmem
    rw [Real.norm_eq_abs] at this
    linarith [le_max_left C₀ 0]
  · intro K hK u v hu hv
    have hmem_u : (K, u) ∈ Set.Icc (-9 : ℝ) 0 ×ˢ Metric.closedBall (0 : Space) 1 :=
      ⟨hK, by simp [Metric.mem_closedBall, dist_zero_right, hu]⟩
    have hmem_v : (K, v) ∈ Set.Icc (-9 : ℝ) 0 ×ˢ Metric.closedBall (0 : Space) 1 :=
      ⟨hK, by simp [Metric.mem_closedBall, dist_zero_right, hv]⟩
    have hlip := hS_ball_conv.norm_image_sub_le_of_norm_fderiv_le
      (f := fun p : ℝ × Space => f p.1 p.2) (C := max C₁ 0 + 1)
      (fun p _ => contDiff_f.differentiable (by simp) p)
      (fun p hp => by linarith [hC₁ p hp, le_max_left C₁ 0])
      hmem_v hmem_u
    rw [Real.norm_eq_abs] at hlip
    have hdist : ‖(K, u) - (K, v)‖ = ‖u - v‖ := by rw [Prod.norm_def]; simp
    rwa [hdist] at hlip
  · intro K hK u v hu hv
    set M₀' := max C₀ 0 + 1
    set M_G' := max C_G 0 + 1
    set M₂' := max C_2 (2 * M₀' + M_G') + 1
    by_cases hle : ‖v - u‖ ≤ 1
    · have hq := F_quadratic_bound_small hC2_0 hC2_1 hC2_2 hK hu hv hle
      have hC2_le : C_2 ≤ M₂' := by linarith [le_max_left C_2 (2 * M₀' + M_G')]
      nlinarith [sq_nonneg ‖v - u‖]
    · push Not at hle
      have hF_u : F K u = f K u := F_unit K hu
      have hF_v : F K v = f K v := F_unit K hv
      have hfu : |f K u| ≤ M₀' := by
        have := hC₀ (K, u) ⟨hK, by simp [Metric.mem_closedBall, dist_zero_right, hu]⟩
        rw [Real.norm_eq_abs] at this; linarith [le_max_left C₀ 0]
      have hfv : |f K v| ≤ M₀' := by
        have := hC₀ (K, v) ⟨hK, by simp [Metric.mem_closedBall, dist_zero_right, hv]⟩
        rw [Real.norm_eq_abs] at this; linarith [le_max_left C₀ 0]
      have hgrad_le : ‖gradF K u‖ ≤ M_G' := by
        have hu_ann : (K, u) ∈ Set.Icc (-9 : ℝ) 0 ×ˢ annSet := ⟨hK, by simp [annSet, hu]; norm_num⟩
        have hG_bound := hC_G (K, u) hu_ann
        have hnorm_eq : ‖gradF K u‖ = ‖fderiv ℝ (F K) u‖ := by
          unfold gradF; exact LinearIsometryEquiv.norm_map _ _
        rw [hnorm_eq]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w => ?_)
        have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
        have hpair : fderiv ℝ (F K) u w = fderiv ℝ Fpair (K, u) (0, w) := by
          have hat : ContDiffAt ℝ (⊤ : ℕ∞) Fpair (K, u) :=
            contDiffOn_F.contDiffAt (hopen_U.mem_nhds (annSet_sub_open hu_ann))
          have hw_d : HasDerivAt (fun t : ℝ => u + t • w) w 0 :=
            (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u).congr_deriv (by simp)
          have h1 : HasDerivAt (fun t : ℝ => Fpair (K, u + t • w)) (fderiv ℝ Fpair (K, u) (0, w)) 0 := by
            have hd : HasFDerivAt Fpair (fderiv ℝ Fpair (K, u)) (K, u + (0 : ℝ) • w) := by
              simpa using (hat.differentiableAt (by simp)).hasFDerivAt
            exact hd.comp_hasDerivAt 0 (hasDerivAt_const_prod hw_d)
          have h2 : HasDerivAt (fun t : ℝ => F K (u + t • w)) (fderiv ℝ (F K) u w) 0 := by
            have hd : HasFDerivAt (F K) (fderiv ℝ (F K) u) (u + (0 : ℝ) • w) := by
              simpa using ((contDiffAt_F_fixed K hu_ne).differentiableAt (by simp)).hasFDerivAt
            exact hd.comp_hasDerivAt 0 hw_d
          exact h2.unique h1
        rw [hpair]
        calc ‖fderiv ℝ Fpair (K, u) (0, w)‖
            ≤ ‖fderiv ℝ Fpair (K, u)‖ * ‖((0 : ℝ), w)‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ Fpair (K, u)‖ * ‖w‖ := by simp [Prod.norm_def]
          _ ≤ M_G' * ‖w‖ := by gcongr; linarith [le_max_left C_G 0]
      have hcs : |⟪gradF K u, v - u⟫| ≤ M_G' * ‖v - u‖ := by
        calc |⟪gradF K u, v - u⟫| ≤ ‖gradF K u‖ * ‖v - u‖ := abs_real_inner_le_norm _ _
          _ ≤ M_G' * ‖v - u‖ := mul_le_mul_of_nonneg_right hgrad_le (norm_nonneg _)
      have htri : |F K v - F K u - ⟪gradF K u, v - u⟫| ≤
          |F K v| + |F K u| + |⟪gradF K u, v - u⟫| := by
        linarith [abs_sub (F K v - F K u) ⟪gradF K u, v - u⟫, abs_sub (F K v) (F K u)]
      rw [hF_v, hF_u] at htri ⊢
      have hm : 2 * M₀' + M_G' ≤ M₂' := by linarith [le_max_right C_2 (2 * M₀' + M_G')]
      have hM0_pos : 0 < M₀' := by positivity
      have hMG_pos : 0 < M_G' := by positivity
      have h1_le : 1 ≤ ‖v - u‖ ^ 2 := by nlinarith
      have hle_sq : ‖v - u‖ ≤ ‖v - u‖ ^ 2 := by nlinarith
      nlinarith
  · intro K₁ hK₁ K₂ hK₂ u hu
    have hmem₁ : (K₁, u) ∈ Set.Icc (-9 : ℝ) 0 ×ˢ Metric.closedBall (0 : Space) 1 :=
      ⟨hK₁, by simp [Metric.mem_closedBall, dist_zero_right, hu]⟩
    have hmem₂ : (K₂, u) ∈ Set.Icc (-9 : ℝ) 0 ×ˢ Metric.closedBall (0 : Space) 1 :=
      ⟨hK₂, by simp [Metric.mem_closedBall, dist_zero_right, hu]⟩
    have hlip := hS_ball_conv.norm_image_sub_le_of_norm_fderiv_le
      (f := fun p : ℝ × Space => f p.1 p.2) (C := max C₁ 0 + 1)
      (fun p _ => contDiff_f.differentiable (by simp) p)
      (fun p hp => by linarith [hC₁ p hp, le_max_left C₁ 0])
      hmem₂ hmem₁
    rw [Real.norm_eq_abs] at hlip
    have hdist : ‖(K₁, u) - (K₂, u)‖ = |K₁ - K₂| := by rw [Prod.norm_def]; simp [Real.norm_eq_abs]
    rwa [hdist] at hlip

/-! ### Section 3: Convex body, constant width 2, and equilibrium characterization -/

section BodyGeometry

variable (f₀ F₀ : Space → ℝ) (gF₀ : Space → Space) (ε M₀ M₁ M₂ : ℝ)

def body : Set Space :=
  {x : Space | ∀ u : Space, ‖u‖ = 1 → ⟪x, u⟫ ≤ 1 + ε * f₀ u}

noncomputable def bdyPt (u : Space) : Space :=
  u + ε • gF₀ u

noncomputable def rad (v : Space) : ℝ :=
  sInf {r : ℝ | ∃ u : Space, ‖u‖ = 1 ∧ 0 < ⟪v, u⟫ ∧ r = (1 + ε * f₀ u) / ⟪v, u⟫}

lemma isClosed_body : IsClosed (body f₀ ε) := by
  have hEq : body f₀ ε = ⋂ u : {u : Space // ‖u‖ = 1}, {x : Space | ⟪x, u.1⟫ ≤ 1 + ε * f₀ u.1} := by
    ext x; simp [body]
  rw [hEq]
  refine isClosed_iInter (fun u => ?_)
  exact isClosed_le (continuous_id.inner continuous_const) continuous_const

lemma convex_body : Convex ℝ (body f₀ ε) := by
  intro x hx y hy a b ha hb hab u hu
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [starRingEnd_apply, star_trivial]
  have h1 := hx u hu
  have h2 := hy u hu
  calc a * ⟪x, u⟫ + b * ⟪y, u⟫
      ≤ a * (1 + ε * f₀ u) + b * (1 + ε * f₀ u) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = 1 + ε * f₀ u := by rw [← add_mul, hab, one_mul]

lemma ball_half_sub_body (hε_pos : 0 < ε) (hM₀ : ∀ u, ‖u‖ = 1 → |f₀ u| ≤ M₀)
    (hεM₀ : ε * M₀ ≤ 1 / 4) :
    Metric.ball (0 : Space) (1 / 2) ⊆ body f₀ ε := by
  intro x hx u hu
  simp only [Metric.mem_ball, dist_zero_right] at hx
  have h1 : ⟪x, u⟫ ≤ ‖x‖ := by
    calc ⟪x, u⟫ ≤ |⟪x, u⟫| := le_abs_self _
      _ ≤ ‖x‖ * ‖u‖ := abs_real_inner_le_norm x u
      _ = ‖x‖ := by rw [hu, mul_one]
  have h2 : -M₀ ≤ f₀ u := (abs_le.mp (hM₀ u hu)).1
  nlinarith

lemma zero_mem_interior_body (hε_pos : 0 < ε) (hM₀ : ∀ u, ‖u‖ = 1 → |f₀ u| ≤ M₀)
    (hεM₀ : ε * M₀ ≤ 1 / 4) :
    (0 : Space) ∈ interior (body f₀ ε) :=
  interior_maximal (ball_half_sub_body f₀ ε M₀ hε_pos hM₀ hεM₀) Metric.isOpen_ball
    (Metric.mem_ball_self (by norm_num))

lemma body_sub_closedBall (hε_pos : 0 < ε) (hM₀ : ∀ u, ‖u‖ = 1 → |f₀ u| ≤ M₀)
    (hεM₀ : ε * M₀ ≤ 1 / 4) :
    body f₀ ε ⊆ Metric.closedBall (0 : Space) (3 / 2) := by
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right]
  by_cases h0 : x = 0
  · rw [h0, norm_zero]; norm_num
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr h0
    set u : Space := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ (ne_of_gt hpos)]
    have hinner : ⟪x, u⟫ = ‖x‖ := by
      simp only [u, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [ne_of_gt hpos]
    have hle := hx u hu
    have hf_le : f₀ u ≤ M₀ := (abs_le.mp (hM₀ u hu)).2
    nlinarith

lemma isCompact_body (hε_pos : 0 < ε) (hM₀ : ∀ u, ‖u‖ = 1 → |f₀ u| ≤ M₀)
    (hεM₀ : ε * M₀ ≤ 1 / 4) :
    IsCompact (body f₀ ε) :=
  (isCompact_closedBall (0 : Space) (3 / 2)).of_isClosed_subset (isClosed_body f₀ ε)
    (body_sub_closedBall f₀ ε M₀ hε_pos hM₀ hεM₀)

lemma support_gap (hε_pos : 0 < ε)
    (hF_unit : ∀ u, ‖u‖ = 1 → F₀ u = f₀ u)
    (hgradF_self : ∀ u, ‖u‖ = 1 → ⟪gF₀ u, u⟫ = f₀ u)
    (hF_taylor : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |F₀ v - F₀ u - ⟪gF₀ u, v - u⟫| ≤ M₂ * ‖v - u‖ ^ 2)
    (hεM₂ : ε * M₂ ≤ 1 / 4)
    {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (1 / 4 : ℝ) * ‖v - u‖ ^ 2 ≤ 1 + ε * f₀ v - ⟪bdyPt gF₀ ε u, v⟫ := by
  have huv_norm : 1 - ⟪u, v⟫ = (1 / 2 : ℝ) * ‖v - u‖ ^ 2 := by
    have : ‖v - u‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪u, v⟫ + ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v u]
      ring
    rw [hu, hv] at this; linarith
  have h1 : 1 + ε * f₀ v - ⟪bdyPt gF₀ ε u, v⟫ =
      (1 - ⟪u, v⟫) + ε * (F₀ v - F₀ u - ⟪gF₀ u, v - u⟫) := by
    unfold bdyPt
    rw [inner_add_left, inner_smul_left, hF_unit u hu, hF_unit v hv, inner_sub_right,
      hgradF_self u hu]
    simp only [starRingEnd_apply, star_trivial]
    ring
  rw [h1, huv_norm]
  have ht := (abs_le.mp (hF_taylor u v hu hv)).1
  nlinarith [sq_nonneg ‖v - u‖]

lemma bdyPt_mem_body (hε_pos : 0 < ε)
    (hF_unit : ∀ u, ‖u‖ = 1 → F₀ u = f₀ u)
    (hgradF_self : ∀ u, ‖u‖ = 1 → ⟪gF₀ u, u⟫ = f₀ u)
    (hF_taylor : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |F₀ v - F₀ u - ⟪gF₀ u, v - u⟫| ≤ M₂ * ‖v - u‖ ^ 2)
    (hεM₂ : ε * M₂ ≤ 1 / 4)
    {u : Space} (hu : ‖u‖ = 1) :
    bdyPt gF₀ ε u ∈ body f₀ ε := by
  intro v hv
  have hg := support_gap f₀ F₀ gF₀ ε M₂ hε_pos hF_unit hgradF_self hF_taylor hεM₂ hu hv
  nlinarith [sq_nonneg ‖v - u‖]

lemma inner_bdyPt_self (hgradF_self : ∀ u, ‖u‖ = 1 → ⟪gF₀ u, u⟫ = f₀ u)
    {u : Space} (hu : ‖u‖ = 1) :
    ⟪bdyPt gF₀ ε u, u⟫ = 1 + ε * f₀ u := by
  unfold bdyPt
  rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hu, hgradF_self u hu]
  simp

lemma bdyPt_mem_frontier (hε_pos : 0 < ε)
    (hF_unit : ∀ u, ‖u‖ = 1 → F₀ u = f₀ u)
    (hgradF_self : ∀ u, ‖u‖ = 1 → ⟪gF₀ u, u⟫ = f₀ u)
    (hF_taylor : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |F₀ v - F₀ u - ⟪gF₀ u, v - u⟫| ≤ M₂ * ‖v - u‖ ^ 2)
    (hεM₂ : ε * M₂ ≤ 1 / 4)
    {u : Space} (hu : ‖u‖ = 1) :
    bdyPt gF₀ ε u ∈ frontier (body f₀ ε) := by
  have hmem := bdyPt_mem_body f₀ F₀ gF₀ ε M₂ hε_pos hF_unit hgradF_self hF_taylor hεM₂ hu
  refine ⟨subset_closure hmem, ?_⟩
  intro hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨δ, hδ_pos, hball⟩ := hint
  have hpt : bdyPt gF₀ ε u + (δ / 2) • u ∈ Metric.ball (bdyPt gF₀ ε u) δ := by
    simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      hu, mul_one]
    rw [abs_of_pos (half_pos hδ_pos)]
    linarith
  have hle := hball hpt u hu
  rw [inner_add_left, inner_bdyPt_self f₀ gF₀ ε hgradF_self hu, inner_smul_left,
    real_inner_self_eq_norm_sq, hu] at hle
  simp at hle
  linarith

lemma width_body (hε_pos : 0 < ε)
    (hf_neg : ∀ x, f₀ (-x) = -f₀ x)
    (hF_unit : ∀ u, ‖u‖ = 1 → F₀ u = f₀ u)
    (hgradF_self : ∀ u, ‖u‖ = 1 → ⟪gF₀ u, u⟫ = f₀ u)
    (hF_taylor : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |F₀ v - F₀ u - ⟪gF₀ u, v - u⟫| ≤ M₂ * ‖v - u‖ ^ 2)
    (hεM₂ : ε * M₂ ≤ 1 / 4)
    {u : Space} (hu : ‖u‖ = 1) :
    OMA.S_mo_294342.width (body f₀ ε) u = 2 := by
  unfold OMA.S_mo_294342.width
  have hu_neg : ‖-u‖ = 1 := by rw [norm_neg]; exact hu
  have hmem_u := bdyPt_mem_body f₀ F₀ gF₀ ε M₂ hε_pos hF_unit hgradF_self hF_taylor hεM₂ hu
  have hmem_nu := bdyPt_mem_body f₀ F₀ gF₀ ε M₂ hε_pos hF_unit hgradF_self hF_taylor hεM₂ hu_neg
  have hsup : sSup ((fun x => ⟪x, u⟫) '' body f₀ ε) = 1 + ε * f₀ u := by
    apply le_antisymm
    · refine csSup_le ⟨⟪bdyPt gF₀ ε u, u⟫, bdyPt gF₀ ε u, hmem_u, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hy u hu
    · refine le_csSup ?_ ⟨bdyPt gF₀ ε u, hmem_u, inner_bdyPt_self f₀ gF₀ ε hgradF_self hu⟩
      exact ⟨1 + ε * f₀ u, by rintro _ ⟨y, hy, rfl⟩; exact hy u hu⟩
  have hinf : sInf ((fun x => ⟪x, u⟫) '' body f₀ ε) = -1 + ε * f₀ u := by
    have hval_nu : ⟪bdyPt gF₀ ε (-u), u⟫ = -1 + ε * f₀ u := by
      have := inner_bdyPt_self f₀ gF₀ ε hgradF_self hu_neg
      rw [inner_neg_right, hf_neg u] at this
      linarith
    apply le_antisymm
    · refine csInf_le ?_ ⟨bdyPt gF₀ ε (-u), hmem_nu, hval_nu⟩
      refine ⟨-1 + ε * f₀ u, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have h1 := hy (-u) hu_neg
      rw [inner_neg_right, hf_neg u] at h1
      linarith
    · refine le_csInf ⟨⟪bdyPt gF₀ ε (-u), u⟫, bdyPt gF₀ ε (-u), hmem_nu, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have h1 := hy (-u) hu_neg
      rw [inner_neg_right, hf_neg u] at h1
      linarith
  rw [hsup, hinf]
  ring

lemma outward_normal_unique (hε_pos : 0 < ε)
    (hF_unit : ∀ u, ‖u‖ = 1 → F₀ u = f₀ u)
    (hgradF_self : ∀ u, ‖u‖ = 1 → ⟪gF₀ u, u⟫ = f₀ u)
    (hF_taylor : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |F₀ v - F₀ u - ⟪gF₀ u, v - u⟫| ≤ M₂ * ‖v - u‖ ^ 2)
    (hεM₂ : ε * M₂ ≤ 1 / 4)
    {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hsupp : ∀ y ∈ body f₀ ε, ⟪y - bdyPt gF₀ ε u, v⟫ ≤ 0) :
    v = u := by
  have hmem_v := bdyPt_mem_body f₀ F₀ gF₀ ε M₂ hε_pos hF_unit hgradF_self hF_taylor hεM₂ hv
  have hle := hsupp (bdyPt gF₀ ε v) hmem_v
  rw [inner_sub_left, inner_bdyPt_self f₀ gF₀ ε hgradF_self hv] at hle
  have hgap := support_gap f₀ F₀ gF₀ ε M₂ hε_pos hF_unit hgradF_self hF_taylor hεM₂ hu hv
  have hnorm0 : ‖v - u‖ = 0 := by nlinarith [norm_nonneg (v - u)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

lemma bdyPt_injOn (hε_pos : 0 < ε)
    (hF_unit : ∀ u, ‖u‖ = 1 → F₀ u = f₀ u)
    (hgradF_self : ∀ u, ‖u‖ = 1 → ⟪gF₀ u, u⟫ = f₀ u)
    (hF_taylor : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |F₀ v - F₀ u - ⟪gF₀ u, v - u⟫| ≤ M₂ * ‖v - u‖ ^ 2)
    (hεM₂ : ε * M₂ ≤ 1 / 4) :
    Set.InjOn (bdyPt gF₀ ε) (Metric.sphere (0 : Space) 1) := by
  intro u hu v hv heq
  simp only [Metric.mem_sphere, dist_zero_right] at hu hv
  refine (outward_normal_unique f₀ F₀ gF₀ ε M₂ hε_pos hF_unit hgradF_self hF_taylor hεM₂
    hu hv ?_).symm
  intro y hy
  rw [heq, inner_sub_left, inner_bdyPt_self f₀ gF₀ ε hgradF_self hv]
  linarith [hy v hv]

lemma body_eq_closure_interior (hε_pos : 0 < ε) (hM₀ : ∀ u, ‖u‖ = 1 → |f₀ u| ≤ M₀)
    (hεM₀ : ε * M₀ ≤ 1 / 4) :
    body f₀ ε ⊆ closure (interior (body f₀ ε)) := by
  intro z hz
  rw [Metric.mem_closure_iff]
  intro δ hδ
  set t : ℝ := max (1 / 2) (1 - δ / (2 * (‖z‖ + 1)))
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht_lt1 : t < 1 := by
    apply max_lt (by norm_num)
    have : 0 < δ / (2 * (‖z‖ + 1)) := div_pos hδ (by positivity)
    linarith
  have ht_sub : 1 - t ≤ δ / (2 * (‖z‖ + 1)) := by
    have := le_max_right (1 / 2 : ℝ) (1 - δ / (2 * (‖z‖ + 1)))
    linarith
  refine ⟨t • z, ?_, ?_⟩
  · rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨(1 - t) / 2, by linarith, ?_⟩
    intro y hy u hu
    simp only [Metric.mem_ball, dist_eq_norm] at hy
    have hdiff : ⟪y - t • z, u⟫ ≤ (1 - t) / 2 := by
      calc ⟪y - t • z, u⟫ ≤ |⟪y - t • z, u⟫| := le_abs_self _
        _ ≤ ‖y - t • z‖ * ‖u‖ := abs_real_inner_le_norm _ _
        _ = ‖y - t • z‖ := by rw [hu, mul_one]
        _ ≤ (1 - t) / 2 := le_of_lt hy
    have htz : ⟪t • z, u⟫ ≤ t * (1 + ε * f₀ u) := by
      rw [inner_smul_left]; simp only [starRingEnd_apply, star_trivial]
      exact mul_le_mul_of_nonneg_left (hz u hu) (le_of_lt ht_pos)
    have hf_lo : (1 / 2 : ℝ) ≤ 1 + ε * f₀ u := by
      have := (abs_le.mp (hM₀ u hu)).1
      nlinarith
    have hy_split : ⟪y, u⟫ = ⟪y - t • z, u⟫ + ⟪t • z, u⟫ := by
      rw [inner_sub_left]; ring
    nlinarith
  · rw [dist_eq_norm, show z - t • z = (1 - t) • z by module, norm_smul,
      Real.norm_of_nonneg (by linarith)]
    have h1 : (1 - t) * ‖z‖ ≤ δ / (2 * (‖z‖ + 1)) * ‖z‖ :=
      mul_le_mul_of_nonneg_right ht_sub (norm_nonneg z)
    have h2 : δ / (2 * (‖z‖ + 1)) * ‖z‖ < δ := by
      have hpos : 0 < 2 * (‖z‖ + 1) := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
      nlinarith [norm_nonneg z]
    linarith

lemma bdyPt_surjOn_frontier (hε_pos : 0 < ε)
    (hM₀ : ∀ u, ‖u‖ = 1 → |f₀ u| ≤ M₀) (hεM₀ : ε * M₀ ≤ 1 / 4)
    (hF_unit : ∀ u, ‖u‖ = 1 → F₀ u = f₀ u)
    (hF_smul_pos : ∀ {t : ℝ}, 0 < t → ∀ v, F₀ (t • v) = t * F₀ v)
    (hF_hasFDeriv : ∀ u, ‖u‖ = 1 → HasFDerivAt F₀ (InnerProductSpace.toDual ℝ Space (gF₀ u)) u)
    (hgradF_self : ∀ u, ‖u‖ = 1 → ⟪gF₀ u, u⟫ = f₀ u)
    (hF_taylor : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |F₀ v - F₀ u - ⟪gF₀ u, v - u⟫| ≤ M₂ * ‖v - u‖ ^ 2)
    (hεM₂ : ε * M₂ ≤ 1 / 4) :
    ∀ y ∈ frontier (body f₀ ε), ∃ u : Space, ‖u‖ = 1 ∧ bdyPt gF₀ ε u = y := by
  intro y hy
  have hyK : y ∈ body f₀ ε := by
    have := hy.1; rwa [(isClosed_body f₀ ε).closure_eq] at this
  have hyNotInt : y ∉ interior (body f₀ ε) := hy.2
  obtain ⟨L, hL⟩ := geometric_hahn_banach_point_open (convex_body f₀ ε).interior isOpen_interior hyNotInt
  set a : Space := -((InnerProductSpace.toDual ℝ Space).symm L)
  have ha_lt : ∀ z ∈ interior (body f₀ ε), ⟪z, a⟫ < ⟪y, a⟫ := by
    intro z hz
    have h1 : L y < L z := hL z hz
    have hLy : L y = -⟪y, a⟫ := by
      simp only [a, inner_neg_right, neg_neg]
      rw [real_inner_comm]
      exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Space)).symm
    have hLz : L z = -⟪z, a⟫ := by
      simp only [a, inner_neg_right, neg_neg]
      rw [real_inner_comm]
      exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Space)).symm
    linarith
  have ha_ne : a ≠ 0 := by
    intro h0
    have := ha_lt 0 (zero_mem_interior_body f₀ ε M₀ hε_pos hM₀ hεM₀)
    simp [h0] at this
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  set u : Space := ‖a‖⁻¹ • a
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (ne_of_gt ha_pos)]
  have hu_le_int : ∀ z ∈ interior (body f₀ ε), ⟪z, u⟫ ≤ ⟪y, u⟫ := by
    intro z hz
    simp only [u, inner_smul_right]
    exact mul_le_mul_of_nonneg_left (le_of_lt (ha_lt z hz)) (inv_nonneg.mpr (le_of_lt ha_pos))
  have hu_le : ∀ z ∈ body f₀ ε, ⟪z, u⟫ ≤ ⟪y, u⟫ := by
    intro z hz
    have hcl := body_eq_closure_interior f₀ ε M₀ hε_pos hM₀ hεM₀ hz
    have hclosed : IsClosed {z : Space | ⟪z, u⟫ ≤ ⟪y, u⟫} :=
      isClosed_le (continuous_id.inner continuous_const) continuous_const
    exact (hclosed.closure_subset_iff.mpr hu_le_int) hcl
  have hyu : ⟪y, u⟫ = 1 + ε * f₀ u := by
    apply le_antisymm (hyK u hu)
    have hmem_u := bdyPt_mem_body f₀ F₀ gF₀ ε M₂ hε_pos hF_unit hgradF_self hF_taylor hεM₂ hu
    have h1 := hu_le (bdyPt gF₀ ε u) hmem_u
    rwa [inner_bdyPt_self f₀ gF₀ ε hgradF_self hu] at h1
  set w : Space := y - bdyPt gF₀ ε u
  have hwu : ⟪w, u⟫ = 0 := by
    simp only [w, inner_sub_left, hyu, inner_bdyPt_self f₀ gF₀ ε hgradF_self hu, sub_self]
  have huw : ⟪u, w⟫ = 0 := by rw [real_inner_comm]; exact hwu
  let g : ℝ → ℝ := fun t => ‖u + t • w‖ + ε * F₀ (u + t • w)
  have hnorm_sq : ∀ t : ℝ, ‖u + t • w‖ ^ 2 = 1 + t ^ 2 * ‖w‖ ^ 2 := by
    intro t
    rw [norm_add_sq_real, hu, inner_smul_right, huw, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hnorm_eq : ∀ t : ℝ, ‖u + t • w‖ = Real.sqrt (1 + t ^ 2 * ‖w‖ ^ 2) := by
    intro t; rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq t]
  have hnorm_pos : ∀ t : ℝ, 0 < ‖u + t • w‖ := by
    intro t; rw [hnorm_eq t]; exact Real.sqrt_pos.mpr (by positivity)
  have hnorm_d : HasDerivAt (fun t : ℝ => ‖u + t • w‖) 0 0 := by
    simp_rw [hnorm_eq]
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * ‖w‖ ^ 2) 0 0 :=
      (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖w‖ ^ 2)).const_add 1).congr_deriv (by simp)
    exact (h1.sqrt (by norm_num)).congr_deriv (by simp)
  have hγ : HasDerivAt (fun t : ℝ => u + t • w) w 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u).congr_deriv (by simp)
  have hF_d : HasDerivAt (fun t : ℝ => F₀ (u + t • w)) ⟪gF₀ u, w⟫ 0 := by
    have hd : HasFDerivAt F₀ (InnerProductSpace.toDual ℝ Space (gF₀ u)) (u + (0 : ℝ) • w) := by
      simpa using hF_hasFDeriv u hu
    have hc : HasDerivAt (fun t : ℝ => F₀ (u + t • w)) ((InnerProductSpace.toDual ℝ Space (gF₀ u)) w) 0 := by
      exact hd.comp_hasDerivAt 0 hγ
    exact hc.congr_deriv (InnerProductSpace.toDual_apply_apply)
  have hg_d : HasDerivAt g ⟪bdyPt gF₀ ε u, w⟫ 0 := by
    have h1 := hnorm_d.add (hF_d.const_mul ε)
    refine h1.congr_deriv ?_
    unfold bdyPt
    rw [inner_add_left, huw, inner_smul_left]
    simp
  have hg0 : g 0 = 1 + ε * f₀ u := by
    simp [g, hu, hF_unit u hu]
  have hslope_bound : ∀ t : ℝ, 0 < t → ‖w‖ ^ 2 ≤ (g t - g 0) / t - ⟪bdyPt gF₀ ε u, w⟫ := by
    intro t ht
    have hnt_pos : 0 < ‖u + t • w‖ := hnorm_pos t
    set vt : Space := ‖u + t • w‖⁻¹ • (u + t • w)
    have hvt : ‖vt‖ = 1 := by
      rw [show vt = ‖u + t • w‖⁻¹ • (u + t • w) from rfl, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hnt_pos, inv_mul_cancel₀ (ne_of_gt hnt_pos)]
    have hle1 := hyK vt hvt
    have hle2 : ⟪y, u + t • w⟫ ≤ g t := by
      have hmul := mul_le_mul_of_nonneg_left hle1 (le_of_lt hnt_pos)
      have hL : ‖u + t • w‖ * ⟪y, vt⟫ = ⟪y, u + t • w⟫ := by
        simp only [vt, inner_smul_right]
        field_simp [ne_of_gt hnt_pos]
      have hR : ‖u + t • w‖ * (1 + ε * f₀ vt) = g t := by
        have hF_eq : F₀ (u + t • w) = ‖u + t • w‖ * f₀ vt := by
          have : u + t • w = ‖u + t • w‖ • vt := by
            simp only [vt, smul_smul, mul_inv_cancel₀ (ne_of_gt hnt_pos), one_smul]
          conv_lhs => rw [this]
          rw [hF_smul_pos hnt_pos vt, hF_unit vt hvt]
        simp only [g, hF_eq]; ring
      linarith
    have hLHS : ⟪y, u + t • w⟫ = g 0 + t * (⟪bdyPt gF₀ ε u, w⟫ + ‖w‖ ^ 2) := by
      have hy_eq : y = bdyPt gF₀ ε u + w := by simp [w]
      rw [inner_add_right, hyu, inner_smul_right, hg0]
      conv_lhs => rw [hy_eq]
      rw [inner_add_left, real_inner_self_eq_norm_sq]
    rw [le_sub_iff_add_le, le_div_iff₀ ht]
    linarith
  have htend : Filter.Tendsto (fun t : ℝ => (g t - g 0) / t - ⟪bdyPt gF₀ ε u, w⟫)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 := hg_d.tendsto_slope_zero_right
    have h2 : (fun t : ℝ => t⁻¹ • (g (0 + t) - g 0)) = fun t : ℝ => (g t - g 0) / t := by
      ext t; simp [div_eq_inv_mul]
    rw [h2] at h1
    simpa using h1.sub_const ⟪bdyPt gF₀ ε u, w⟫
  have hw_sq_le : ‖w‖ ^ 2 ≤ 0 := by
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hslope_bound t ht
  have hw0 : w = 0 := by
    have : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
    exact norm_eq_zero.mp this
  exact ⟨u, hu, (sub_eq_zero.mp hw0).symm⟩

lemma bdyPt_north_eq (hgradF_eq_smul_iff : ∀ u, ‖u‖ = 1 → (gF₀ u = f₀ u • u ↔ u = north ∨ u = south)) :
    bdyPt gF₀ ε north = (1 + ε * f₀ north) • north := by
  have hg := (hgradF_eq_smul_iff north norm_north).mpr (Or.inl rfl)
  unfold bdyPt; rw [hg]; module

lemma bdyPt_south_eq (hgradF_eq_smul_iff : ∀ u, ‖u‖ = 1 → (gF₀ u = f₀ u • u ↔ u = north ∨ u = south)) :
    bdyPt gF₀ ε south = (1 + ε * f₀ south) • south := by
  have hg := (hgradF_eq_smul_iff south norm_south).mpr (Or.inr rfl)
  unfold bdyPt; rw [hg]; module

lemma equilibria_body_zero (hε_pos : 0 < ε)
    (hM₀ : ∀ u, ‖u‖ = 1 → |f₀ u| ≤ M₀) (hεM₀ : ε * M₀ ≤ 1 / 4)
    (hF_unit : ∀ u, ‖u‖ = 1 → F₀ u = f₀ u)
    (hF_smul_pos : ∀ {t : ℝ}, 0 < t → ∀ v, F₀ (t • v) = t * F₀ v)
    (hF_hasFDeriv : ∀ u, ‖u‖ = 1 → HasFDerivAt F₀ (InnerProductSpace.toDual ℝ Space (gF₀ u)) u)
    (hgradF_self : ∀ u, ‖u‖ = 1 → ⟪gF₀ u, u⟫ = f₀ u)
    (hgradF_eq_smul_iff : ∀ u, ‖u‖ = 1 → (gF₀ u = f₀ u • u ↔ u = north ∨ u = south))
    (hF_taylor : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |F₀ v - F₀ u - ⟪gF₀ u, v - u⟫| ≤ M₂ * ‖v - u‖ ^ 2)
    (hεM₂ : ε * M₂ ≤ 1 / 4) :
    OMA.S_mo_294342.equilibria (body f₀ ε) 0 = {bdyPt gF₀ ε north, bdyPt gF₀ ε south} := by
  ext x
  simp only [OMA.S_mo_294342.equilibria, Set.mem_ofPred_eq, sub_zero, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx_fr, hx_supp⟩
    obtain ⟨u, hu, rfl⟩ := bdyPt_surjOn_frontier f₀ F₀ gF₀ ε M₀ M₂ hε_pos hM₀ hεM₀
      hF_unit hF_smul_pos hF_hasFDeriv hgradF_self hF_taylor hεM₂ x hx_fr
    have hx_ne : bdyPt gF₀ ε u ≠ 0 := by
      intro h0
      have h1 := inner_bdyPt_self f₀ gF₀ ε hgradF_self hu
      rw [h0, inner_zero_left] at h1
      have h2 := (abs_le.mp (hM₀ u hu)).1
      nlinarith
    have hx_pos : 0 < ‖bdyPt gF₀ ε u‖ := norm_pos_iff.mpr hx_ne
    set v : Space := ‖bdyPt gF₀ ε u‖⁻¹ • bdyPt gF₀ ε u
    have hv : ‖v‖ = 1 := by
      simp [v, norm_smul, inv_mul_cancel₀ (ne_of_gt hx_pos)]
    have hv_supp : ∀ y ∈ body f₀ ε, ⟪y - bdyPt gF₀ ε u, v⟫ ≤ 0 := by
      intro y hy
      simp only [v, inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hx_pos)) (hx_supp y hy)
    have hvu : v = u :=
      outward_normal_unique f₀ F₀ gF₀ ε M₂ hε_pos hF_unit hgradF_self hF_taylor hεM₂ hu hv hv_supp
    have hx_eq_smul : bdyPt gF₀ ε u = ‖bdyPt gF₀ ε u‖ • u := by
      calc bdyPt gF₀ ε u = ‖bdyPt gF₀ ε u‖ • v := by
            simp [v, smul_smul, mul_inv_cancel₀ (ne_of_gt hx_pos)]
        _ = ‖bdyPt gF₀ ε u‖ • u := by rw [hvu]
    have hnorm_val : ‖bdyPt gF₀ ε u‖ = 1 + ε * f₀ u := by
      have h1 := inner_bdyPt_self f₀ gF₀ ε hgradF_self hu
      rw [hx_eq_smul, inner_smul_left, real_inner_self_eq_norm_sq, hu] at h1
      simpa using h1
    have hgrad_eq : gF₀ u = f₀ u • u := by
      have h1 : u + ε • gF₀ u = (1 + ε * f₀ u) • u := by
        rw [hnorm_val] at hx_eq_smul; exact hx_eq_smul
      have h2 : ε • gF₀ u = ε • (f₀ u • u) := by
        rw [add_smul, one_smul, ← smul_smul] at h1
        exact add_left_cancel h1
      exact smul_right_injective Space (ne_of_gt hε_pos) h2
    rcases (hgradF_eq_smul_iff u hu).mp hgrad_eq with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨bdyPt_mem_frontier f₀ F₀ gF₀ ε M₂ hε_pos hF_unit hgradF_self hF_taylor hεM₂ norm_north, ?_⟩
      intro y hy
      rw [bdyPt_north_eq f₀ gF₀ ε hgradF_eq_smul_iff, inner_sub_left, inner_smul_right,
        inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_north]
      simp only [starRingEnd_apply, star_trivial, one_pow, mul_one]
      have hpos : 0 < 1 + ε * f₀ north := by nlinarith [(abs_le.mp (hM₀ north norm_north)).1]
      have hle := hy north norm_north
      nlinarith
    · refine ⟨bdyPt_mem_frontier f₀ F₀ gF₀ ε M₂ hε_pos hF_unit hgradF_self hF_taylor hεM₂ norm_south, ?_⟩
      intro y hy
      rw [bdyPt_south_eq f₀ gF₀ ε hgradF_eq_smul_iff, inner_sub_left, inner_smul_right,
        inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_south]
      simp only [starRingEnd_apply, star_trivial, one_pow, mul_one]
      have hpos : 0 < 1 + ε * f₀ south := by nlinarith [(abs_le.mp (hM₀ south norm_south)).1]
      have hle := hy south norm_south
      nlinarith

lemma global_min_mem_equilibria (hε_pos : 0 < ε)
    (hM₀ : ∀ u, ‖u‖ = 1 → |f₀ u| ≤ M₀) (hεM₀ : ε * M₀ ≤ 1 / 4)
    (hF_unit : ∀ u, ‖u‖ = 1 → F₀ u = f₀ u)
    (hF_smul_pos : ∀ {t : ℝ}, 0 < t → ∀ v, F₀ (t • v) = t * F₀ v)
    (hF_hasFDeriv : ∀ u, ‖u‖ = 1 → HasFDerivAt F₀ (InnerProductSpace.toDual ℝ Space (gF₀ u)) u)
    (hgradF_self : ∀ u, ‖u‖ = 1 → ⟪gF₀ u, u⟫ = f₀ u)
    (hF_taylor : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |F₀ v - F₀ u - ⟪gF₀ u, v - u⟫| ≤ M₂ * ‖v - u‖ ^ 2)
    (hεM₂ : ε * M₂ ≤ 1 / 4)
    {x₀ : Space} (hx₀ : x₀ ∈ frontier (body f₀ ε))
    (hmin : ∀ y ∈ frontier (body f₀ ε), ‖x₀‖ ≤ ‖y‖) :
    x₀ ∈ OMA.S_mo_294342.equilibria (body f₀ ε) 0 := by
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0; rw [h0] at hx₀; exact hx₀.2 (zero_mem_interior_body f₀ ε M₀ hε_pos hM₀ hεM₀)
  set R := ‖x₀‖
  have hR_pos : 0 < R := norm_pos_iff.mpr hx₀_ne
  have hball_sub : Metric.ball (0 : Space) R ⊆ body f₀ ε := by
    intro z hz
    simp only [Metric.mem_ball, dist_zero_right] at hz
    by_contra hz_not
    set S_t : Set ℝ := {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ t • z ∉ body f₀ ε}
    have hS_ne : S_t.Nonempty := ⟨1, zero_le_one, le_rfl, by simpa using hz_not⟩
    have hS_bdd : BddBelow S_t := ⟨0, fun t ht => ht.1⟩
    set t₀ := sInf S_t
    have ht₀_ge0 : 0 ≤ t₀ := le_csInf hS_ne (fun t ht => ht.1)
    have ht₀_le1 : t₀ ≤ 1 := csInf_le hS_bdd ⟨zero_le_one, le_rfl, by simpa using hz_not⟩
    have ht₀_fr : t₀ • z ∈ frontier (body f₀ ε) := by
      constructor
      · by_cases ht0 : t₀ = 0
        · rw [ht0, zero_smul]
          exact subset_closure (interior_subset (zero_mem_interior_body f₀ ε M₀ hε_pos hM₀ hεM₀))
        · have ht0_pos : 0 < t₀ := lt_of_le_of_ne ht₀_ge0 (Ne.symm ht0)
          rw [Metric.mem_closure_iff]
          intro δ hδ
          set s := max (t₀ / 2) (t₀ - δ / (2 * (‖z‖ + 1)))
          have hs_lt : s < t₀ := by
            apply max_lt (by linarith)
            have : 0 < δ / (2 * (‖z‖ + 1)) := div_pos hδ (by positivity)
            linarith
          have hs_nn : 0 ≤ s := le_trans (by linarith) (le_max_left _ _)
          have hs_mem : s • z ∈ body f₀ ε := by
            by_contra hs_not
            have : t₀ ≤ s := csInf_le hS_bdd ⟨hs_nn, by linarith, hs_not⟩
            linarith
          refine ⟨s • z, hs_mem, ?_⟩
          rw [dist_eq_norm, show t₀ • z - s • z = (t₀ - s) • z by module, norm_smul,
            Real.norm_of_nonneg (by linarith)]
          have hsub : t₀ - s ≤ δ / (2 * (‖z‖ + 1)) := by
            have := le_max_right (t₀ / 2) (t₀ - δ / (2 * (‖z‖ + 1)))
            linarith
          have hpos : 0 < 2 * (‖z‖ + 1) := by positivity
          have h1 : (t₀ - s) * ‖z‖ ≤ δ / (2 * (‖z‖ + 1)) * ‖z‖ :=
            mul_le_mul_of_nonneg_right hsub (norm_nonneg z)
          have h2 : δ / (2 * (‖z‖ + 1)) * ‖z‖ < δ := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]; nlinarith [norm_nonneg z]
          linarith
      · intro hint
        rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
        obtain ⟨δ, hδ, hball⟩ := hint
        obtain ⟨t, htS, ht_lt⟩ := Real.lt_sInf_add_pos hS_ne
          (div_pos hδ (by positivity : (0 : ℝ) < 2 * (‖z‖ + 1)))
        have ht_ge : t₀ ≤ t := csInf_le hS_bdd htS
        have hdist : dist (t • z) (t₀ • z) < δ := by
          rw [dist_eq_norm, show t • z - t₀ • z = (t - t₀) • z by module, norm_smul,
            Real.norm_of_nonneg (by linarith)]
          have hpos : 0 < 2 * (‖z‖ + 1) := by positivity
          have h1 : (t - t₀) * ‖z‖ ≤ (δ / (2 * (‖z‖ + 1))) * ‖z‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
          have h2 : (δ / (2 * (‖z‖ + 1))) * ‖z‖ < δ := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]; nlinarith [norm_nonneg z]
          linarith
        exact htS.2.2 (hball hdist)
    have hle := hmin (t₀ • z) ht₀_fr
    rw [norm_smul, Real.norm_of_nonneg ht₀_ge0] at hle
    have hlt : t₀ * ‖z‖ < R := by nlinarith [norm_nonneg z]
    linarith
  have hclosedBall_sub : Metric.closedBall (0 : Space) R ⊆ body f₀ ε := by
    intro z hz
    have hcl : z ∈ closure (Metric.ball (0 : Space) R) := by
      simp only [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_closure_iff]
      intro δ hδ
      set s : ℝ := max (1 / 2) (1 - δ / (2 * (R + 1)))
      have hs_pos : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hs_lt1 : s < 1 := max_lt (by norm_num)
        (by linarith [div_pos hδ (by positivity : (0 : ℝ) < 2 * (R + 1))])
      have hs_sub : 1 - s ≤ δ / (2 * (R + 1)) := by
        linarith [le_max_right (1 / 2 : ℝ) (1 - δ / (2 * (R + 1)))]
      refine ⟨s • z, ?_, ?_⟩
      · simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
        nlinarith [norm_nonneg z]
      · rw [dist_eq_norm, show z - s • z = (1 - s) • z by module, norm_smul,
          Real.norm_of_nonneg (by linarith)]
        have hpos : 0 < 2 * (R + 1) := by positivity
        have h1 : (1 - s) * ‖z‖ ≤ δ / (2 * (R + 1)) * R :=
          mul_le_mul hs_sub hz (norm_nonneg z) (div_nonneg (le_of_lt hδ) (le_of_lt hpos))
        have h2 : δ / (2 * (R + 1)) * R < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]; nlinarith
        linarith
    exact (isClosed_body f₀ ε).closure_subset_iff.mpr hball_sub hcl
  obtain ⟨u, hu, rfl⟩ := bdyPt_surjOn_frontier f₀ F₀ gF₀ ε M₀ M₂ hε_pos hM₀ hεM₀
    hF_unit hF_smul_pos hF_hasFDeriv hgradF_self hF_taylor hεM₂ x₀ hx₀
  have hRu_mem : R • u ∈ body f₀ ε := by
    apply hclosedBall_sub
    simp [Metric.mem_closedBall, dist_zero_right, norm_smul, abs_of_pos hR_pos, hu]
  have hle1 : R ≤ ⟪bdyPt gF₀ ε u, u⟫ := by
    have h1 := hRu_mem u hu
    rw [inner_smul_left, real_inner_self_eq_norm_sq, hu] at h1
    simp only [starRingEnd_apply, star_trivial, one_pow, mul_one] at h1
    rw [inner_bdyPt_self f₀ gF₀ ε hgradF_self hu]
    exact h1
  have hle2 : ⟪bdyPt gF₀ ε u, u⟫ ≤ R := by
    calc ⟪bdyPt gF₀ ε u, u⟫ ≤ |⟪bdyPt gF₀ ε u, u⟫| := le_abs_self _
      _ ≤ ‖bdyPt gF₀ ε u‖ * ‖u‖ := abs_real_inner_le_norm _ _
      _ = R := by rw [hu, mul_one]
  have heq_inner : ⟪bdyPt gF₀ ε u, u⟫ = R := le_antisymm hle2 hle1
  have hdiff_sq : ‖bdyPt gF₀ ε u - R • u‖ ^ 2 = 0 := by
    have hiu : ⟪u, bdyPt gF₀ ε u⟫ = R := by rw [real_inner_comm]; exact heq_inner
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, heq_inner, hiu]
    simp only [starRingEnd_apply, star_trivial, one_pow, mul_one]
    change R ^ 2 - R * R - (R * R - R * R) = 0
    ring
  have hx_eq : bdyPt gF₀ ε u = R • u :=
    sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (bdyPt gF₀ ε u - R • u)]))
  refine ⟨hx₀, ?_⟩
  intro y hy
  rw [sub_zero, hx_eq, inner_sub_left, inner_smul_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, hu]
  simp only [starRingEnd_apply, star_trivial, one_pow, mul_one]
  have h1 : ⟪y, u⟫ ≤ R := by
    have := hy u hu
    rw [← inner_bdyPt_self f₀ gF₀ ε hgradF_self hu, heq_inner] at this
    exact this
  nlinarith

lemma global_max_mem_equilibria (hε_pos : 0 < ε)
    (hM₀ : ∀ u, ‖u‖ = 1 → |f₀ u| ≤ M₀) (hεM₀ : ε * M₀ ≤ 1 / 4)
    {x₁ : Space} (hx₁ : x₁ ∈ frontier (body f₀ ε))
    (hmax : ∀ y ∈ frontier (body f₀ ε), ‖y‖ ≤ ‖x₁‖) :
    x₁ ∈ OMA.S_mo_294342.equilibria (body f₀ ε) 0 := by
  have hmax_body : ∀ y ∈ body f₀ ε, ‖y‖ ≤ ‖x₁‖ := by
    intro y hy
    by_cases hy0 : y = 0
    · rw [hy0, norm_zero]; exact norm_nonneg _
    · set T : Set ℝ := {t : ℝ | 0 ≤ t ∧ t • y ∈ body f₀ ε}
      have hT_ne : T.Nonempty := ⟨1, zero_le_one, by simpa using hy⟩
      have hT_bdd : BddAbove T := by
        refine ⟨(3 / 2) / ‖y‖, ?_⟩
        rintro t ⟨ht0, ht_mem⟩
        have hle := body_sub_closedBall f₀ ε M₀ hε_pos hM₀ hεM₀ ht_mem
        simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht0] at hle
        exact (le_div_iff₀ (norm_pos_iff.mpr hy0)).mpr hle
      set t₁ := sSup T
      have ht₁_ge1 : 1 ≤ t₁ := le_csSup hT_bdd ⟨zero_le_one, by simpa using hy⟩
      have ht₁_mem : t₁ • y ∈ body f₀ ε := by
        have hcl : t₁ ∈ closure T := csSup_mem_closure hT_ne hT_bdd
        have hT_closed : IsClosed T :=
          (isClosed_le continuous_const continuous_id).inter
            ((isClosed_body f₀ ε).preimage (continuous_id.smul continuous_const))
        rw [hT_closed.closure_eq] at hcl
        exact hcl.2
      have ht₁_fr : t₁ • y ∈ frontier (body f₀ ε) := by
        refine ⟨subset_closure ht₁_mem, ?_⟩
        intro hint
        rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
        obtain ⟨δ, hδ, hball⟩ := hint
        set s := t₁ + δ / (2 * (‖y‖ + 1))
        have hs_dist : dist (s • y) (t₁ • y) < δ := by
          rw [dist_eq_norm, show s • y - t₁ • y = (δ / (2 * (‖y‖ + 1))) • y by simp [s]; module,
            norm_smul, Real.norm_of_nonneg (div_nonneg (le_of_lt hδ) (by positivity))]
          have hpos : 0 < 2 * (‖y‖ + 1) := by positivity
          rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]; nlinarith [norm_nonneg y]
        have hs_mem : s ∈ T :=
          ⟨by linarith [div_pos hδ (by positivity : (0 : ℝ) < 2 * (‖y‖ + 1))], hball hs_dist⟩
        have hs_le : s ≤ t₁ := le_csSup hT_bdd hs_mem
        have : 0 < δ / (2 * (‖y‖ + 1)) := div_pos hδ (by positivity)
        linarith
      have hle := hmax (t₁ • y) ht₁_fr
      rw [norm_smul, Real.norm_of_nonneg (by linarith)] at hle
      nlinarith [norm_nonneg y]
  refine ⟨hx₁, ?_⟩
  intro y hy
  rw [sub_zero]
  have hle := hmax_body y hy
  have h1 : ‖y - x₁‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, x₁⟫ + ‖x₁‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x₁ y]
    ring
  rw [inner_sub_left, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖y - x₁‖, norm_nonneg y, norm_nonneg x₁]

lemma body_equilibria_extrema (hε_pos : 0 < ε)
    (hf_neg : ∀ x, f₀ (-x) = -f₀ x)
    (hf_north_pos : 0 < f₀ north)
    (hM₀ : ∀ u, ‖u‖ = 1 → |f₀ u| ≤ M₀) (hεM₀ : ε * M₀ ≤ 1 / 4)
    (hF_unit : ∀ u, ‖u‖ = 1 → F₀ u = f₀ u)
    (hF_smul_pos : ∀ {t : ℝ}, 0 < t → ∀ v, F₀ (t • v) = t * F₀ v)
    (hF_hasFDeriv : ∀ u, ‖u‖ = 1 → HasFDerivAt F₀ (InnerProductSpace.toDual ℝ Space (gF₀ u)) u)
    (hgradF_self : ∀ u, ‖u‖ = 1 → ⟪gF₀ u, u⟫ = f₀ u)
    (hgradF_eq_smul_iff : ∀ u, ‖u‖ = 1 → (gF₀ u = f₀ u • u ↔ u = north ∨ u = south))
    (hgradF_cont : ContinuousOn gF₀ (Metric.sphere (0 : Space) 1))
    (hF_taylor : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |F₀ v - F₀ u - ⟪gF₀ u, v - u⟫| ≤ M₂ * ‖v - u‖ ^ 2)
    (hεM₂ : ε * M₂ ≤ 1 / 4) :
    (OMA.S_mo_294342.equilibria (body f₀ ε) 0).Finite ∧
    (∃! x, x ∈ OMA.S_mo_294342.equilibria (body f₀ ε) 0 ∧
      IsLocalMinOn (fun y => dist y 0) (frontier (body f₀ ε)) x) ∧
    (∃! x, x ∈ OMA.S_mo_294342.equilibria (body f₀ ε) 0 ∧
      IsLocalMaxOn (fun y => dist y 0) (frontier (body f₀ ε)) x) := by
  have heq_set := equilibria_body_zero f₀ F₀ gF₀ ε M₀ M₂ hε_pos hM₀ hεM₀ hF_unit hF_smul_pos
    hF_hasFDeriv hgradF_self hgradF_eq_smul_iff hF_taylor hεM₂
  have hN_fr := bdyPt_mem_frontier f₀ F₀ gF₀ ε M₂ hε_pos hF_unit hgradF_self hF_taylor hεM₂ norm_north
  have hS_fr := bdyPt_mem_frontier f₀ F₀ gF₀ ε M₂ hε_pos hF_unit hgradF_self hF_taylor hεM₂ norm_south
  have hN_norm : ‖bdyPt gF₀ ε north‖ = 1 + ε * f₀ north := by
    rw [bdyPt_north_eq f₀ gF₀ ε hgradF_eq_smul_iff, norm_smul, norm_north, mul_one,
      Real.norm_of_nonneg (by nlinarith [(abs_le.mp (hM₀ north norm_north)).1])]
  have hS_norm : ‖bdyPt gF₀ ε south‖ = 1 - ε * f₀ north := by
    have hfs : f₀ south = -f₀ north := by rw [south_eq_neg_north, hf_neg]
    rw [bdyPt_south_eq f₀ gF₀ ε hgradF_eq_smul_iff, hfs, norm_smul, norm_south, mul_one,
      Real.norm_of_nonneg (by nlinarith [(abs_le.mp (hM₀ north norm_north)).2])]
    ring
  have hS_lt_N : ‖bdyPt gF₀ ε south‖ < ‖bdyPt gF₀ ε north‖ := by linarith [mul_pos hε_pos hf_north_pos]
  have hfr_sub : frontier (body f₀ ε) ⊆ body f₀ ε :=
    frontier_subset_closure.trans (isClosed_body f₀ ε).closure_eq.subset
  have hfr_compact : IsCompact (frontier (body f₀ ε)) :=
    (isCompact_body f₀ ε M₀ hε_pos hM₀ hεM₀).of_isClosed_subset isClosed_frontier hfr_sub
  have hfr_ne : (frontier (body f₀ ε)).Nonempty := ⟨bdyPt gF₀ ε north, hN_fr⟩
  obtain ⟨x_min, hx_min_fr, hx_min⟩ :=
    hfr_compact.exists_isMinOn hfr_ne (continuous_norm (E := Space)).continuousOn
  obtain ⟨x_max, hx_max_fr, hx_max⟩ :=
    hfr_compact.exists_isMaxOn hfr_ne (continuous_norm (E := Space)).continuousOn
  have hx_min_le : ∀ y ∈ frontier (body f₀ ε), ‖x_min‖ ≤ ‖y‖ := fun y hy => isMinOn_iff.mp hx_min y hy
  have hx_max_ge : ∀ y ∈ frontier (body f₀ ε), ‖y‖ ≤ ‖x_max‖ := fun y hy => isMaxOn_iff.mp hx_max y hy
  have hx_min_eq : x_min ∈ OMA.S_mo_294342.equilibria (body f₀ ε) 0 :=
    global_min_mem_equilibria f₀ F₀ gF₀ ε M₀ M₂ hε_pos hM₀ hεM₀ hF_unit hF_smul_pos
      hF_hasFDeriv hgradF_self hF_taylor hεM₂ hx_min_fr hx_min_le
  have hx_max_eq : x_max ∈ OMA.S_mo_294342.equilibria (body f₀ ε) 0 :=
    global_max_mem_equilibria f₀ ε M₀ hε_pos hM₀ hεM₀ hx_max_fr hx_max_ge
  have hxmin_is_S : x_min = bdyPt gF₀ ε south := by
    rw [heq_set] at hx_min_eq
    rcases hx_min_eq with rfl | rfl
    · exfalso; linarith [hx_min_le _ hS_fr]
    · rfl
  have hxmax_is_N : x_max = bdyPt gF₀ ε north := by
    rw [heq_set] at hx_max_eq
    rcases hx_max_eq with rfl | rfl
    · rfl
    · exfalso; linarith [hx_max_ge _ hN_fr]
  subst hxmin_is_S; subst hxmax_is_N
  have hS_min : IsLocalMinOn (fun y => dist y 0) (frontier (body f₀ ε)) (bdyPt gF₀ ε south) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [dist_zero_right]
    exact hx_min_le y hy
  have hN_max : IsLocalMaxOn (fun y => dist y 0) (frontier (body f₀ ε)) (bdyPt gF₀ ε north) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [dist_zero_right]
    exact hx_max_ge y hy
  have hbdy_cont : ContinuousOn (bdyPt gF₀ ε) (Metric.sphere (0 : Space) 1) :=
    continuousOn_id.add (hgradF_cont.const_smul ε)
  have hN_not_min : ¬ IsLocalMinOn (fun y => dist y 0) (frontier (body f₀ ε)) (bdyPt gF₀ ε north) := by
    intro hminN
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hminN
    obtain ⟨δ, hδ_pos, hδ⟩ := hminN
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousOn_iff.mp hbdy_cont north
      (by simp [norm_north]) δ hδ_pos
    set t : ℝ := min (η / 4) (1 / 2)
    have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
    have ht_le : t ≤ 1 / 2 := min_le_right _ _
    have ht_lt : t ≤ η / 4 := min_le_left _ _
    have h1mt : 0 ≤ 1 - t ^ 2 := by nlinarith
    set u : Space := mkVec t 0 (Real.sqrt (1 - t ^ 2))
    have hu : ‖u‖ = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by
        rw [space_norm_sq]; simp only [u, mkVec_0, mkVec_1, mkVec_2]
        rw [Real.sq_sqrt h1mt]; ring
      nlinarith [norm_nonneg u]
    have hu_dist : dist u north < η := by
      rw [dist_eq_norm]
      have hsr_ge : 1 - t ^ 2 ≤ Real.sqrt (1 - t ^ 2) := by
        have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1mt
        nlinarith [Real.sqrt_nonneg (1 - t ^ 2)]
      have hsq : ‖u - north‖ ^ 2 ≤ 2 * t ^ 2 := by
        rw [space_norm_sq]
        simp only [u, north, PiLp.sub_apply, mkVec_0, mkVec_1, mkVec_2, sub_zero]
        have hsq' : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1mt
        nlinarith
      nlinarith [norm_nonneg (u - north)]
    have hbdy_dist : dist (bdyPt gF₀ ε u) (bdyPt gF₀ ε north) < δ :=
      hη u (by simp [hu]) hu_dist
    have hu_fr := bdyPt_mem_frontier f₀ F₀ gF₀ ε M₂ hε_pos hF_unit hgradF_self hF_taylor hεM₂ hu
    have hge_N : ‖bdyPt gF₀ ε north‖ ≤ ‖bdyPt gF₀ ε u‖ := by
      simpa only [dist_zero_right] using hδ hbdy_dist hu_fr
    have hu_eq : bdyPt gF₀ ε u ∈ OMA.S_mo_294342.equilibria (body f₀ ε) 0 :=
      global_max_mem_equilibria f₀ ε M₀ hε_pos hM₀ hεM₀ hu_fr
        (fun y hy => le_trans (hx_max_ge y hy) hge_N)
    rw [heq_set] at hu_eq
    have hinj := bdyPt_injOn f₀ F₀ gF₀ ε M₂ hε_pos hF_unit hgradF_self hF_taylor hεM₂
    have hu_ns : u = north ∨ u = south := by
      rcases hu_eq with h | h
      · exact Or.inl (hinj (by simp [hu]) (by simp [norm_north]) h)
      · exact Or.inr (hinj (by simp [hu]) (by simp [norm_south]) h)
    rcases hu_ns with h | h
    · have := congr_arg (fun v : Space => v 0) h
      simp [u, north] at this; linarith
    · have := congr_arg (fun v : Space => v 0) h
      simp [u, south] at this; linarith
  have hS_not_max : ¬ IsLocalMaxOn (fun y => dist y 0) (frontier (body f₀ ε)) (bdyPt gF₀ ε south) := by
    intro hmaxS
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmaxS
    obtain ⟨δ, hδ_pos, hδ⟩ := hmaxS
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousOn_iff.mp hbdy_cont south
      (by simp [norm_south]) δ hδ_pos
    set t : ℝ := min (η / 4) (1 / 2)
    have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
    have ht_le : t ≤ 1 / 2 := min_le_right _ _
    have ht_lt : t ≤ η / 4 := min_le_left _ _
    have h1mt : 0 ≤ 1 - t ^ 2 := by nlinarith
    set u : Space := mkVec t 0 (-Real.sqrt (1 - t ^ 2))
    have hu : ‖u‖ = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by
        rw [space_norm_sq]; simp only [u, mkVec_0, mkVec_1, mkVec_2]
        rw [neg_sq, Real.sq_sqrt h1mt]; ring
      nlinarith [norm_nonneg u]
    have hu_dist : dist u south < η := by
      rw [dist_eq_norm]
      have hsr_ge : 1 - t ^ 2 ≤ Real.sqrt (1 - t ^ 2) := by
        have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1mt
        nlinarith [Real.sqrt_nonneg (1 - t ^ 2)]
      have hsq : ‖u - south‖ ^ 2 ≤ 2 * t ^ 2 := by
        rw [space_norm_sq]
        simp only [u, south, PiLp.sub_apply, mkVec_0, mkVec_1, mkVec_2, sub_zero]
        have hsq' : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1mt
        nlinarith
      nlinarith [norm_nonneg (u - south)]
    have hbdy_dist : dist (bdyPt gF₀ ε u) (bdyPt gF₀ ε south) < δ :=
      hη u (by simp [hu]) hu_dist
    have hu_fr := bdyPt_mem_frontier f₀ F₀ gF₀ ε M₂ hε_pos hF_unit hgradF_self hF_taylor hεM₂ hu
    have hle_S : ‖bdyPt gF₀ ε u‖ ≤ ‖bdyPt gF₀ ε south‖ := by
      simpa only [dist_zero_right] using hδ hbdy_dist hu_fr
    have hu_eq : bdyPt gF₀ ε u ∈ OMA.S_mo_294342.equilibria (body f₀ ε) 0 :=
      global_min_mem_equilibria f₀ F₀ gF₀ ε M₀ M₂ hε_pos hM₀ hεM₀ hF_unit hF_smul_pos
        hF_hasFDeriv hgradF_self hF_taylor hεM₂ hu_fr
        (fun y hy => le_trans hle_S (hx_min_le y hy))
    rw [heq_set] at hu_eq
    have hinj := bdyPt_injOn f₀ F₀ gF₀ ε M₂ hε_pos hF_unit hgradF_self hF_taylor hεM₂
    have hu_ns : u = north ∨ u = south := by
      rcases hu_eq with h | h
      · exact Or.inl (hinj (by simp [hu]) (by simp [norm_north]) h)
      · exact Or.inr (hinj (by simp [hu]) (by simp [norm_south]) h)
    rcases hu_ns with h | h
    · have := congr_arg (fun v : Space => v 0) h
      simp [u, north] at this; linarith
    · have := congr_arg (fun v : Space => v 0) h
      simp [u, south] at this; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [heq_set]
    exact (Set.finite_singleton _).insert _
  · refine ⟨bdyPt gF₀ ε south, ⟨by rw [heq_set]; simp, hS_min⟩, ?_⟩
    rintro y ⟨hy_eq, hy_min⟩
    rw [heq_set] at hy_eq
    rcases hy_eq with rfl | rfl
    · exact absurd hy_min hN_not_min
    · rfl
  · refine ⟨bdyPt gF₀ ε north, ⟨by rw [heq_set]; simp, hN_max⟩, ?_⟩
    rintro y ⟨hy_eq, hy_max⟩
    rw [heq_set] at hy_eq
    rcases hy_eq with rfl | rfl
    · rfl
    · exact absurd hy_max hS_not_max

lemma rad_mem_iff (hε_pos : 0 < ε) (hM₀ : ∀ u, ‖u‖ = 1 → |f₀ u| ≤ M₀) (hεM₀ : ε * M₀ ≤ 1 / 4)
    {v : Space} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    r • v ∈ body f₀ ε ↔ r ≤ rad f₀ ε v := by
  let S : Set ℝ := {s : ℝ | ∃ u : Space, ‖u‖ = 1 ∧ 0 < ⟪v, u⟫ ∧ s = (1 + ε * f₀ u) / ⟪v, u⟫}
  have hS_ne : S.Nonempty := ⟨1 + ε * f₀ v, v, hv, by rw [real_inner_self_eq_norm_sq, hv]; norm_num,
    by rw [real_inner_self_eq_norm_sq, hv]; simp⟩
  have hS_bdd : BddBelow S := by
    refine ⟨1 / 2, ?_⟩
    rintro s ⟨u, hu, hvu, rfl⟩
    have hf_lo : (1 / 2 : ℝ) ≤ 1 + ε * f₀ u := by nlinarith [(abs_le.mp (hM₀ u hu)).1]
    have hvu_le : ⟪v, u⟫ ≤ 1 := by
      calc ⟪v, u⟫ ≤ |⟪v, u⟫| := le_abs_self _
        _ ≤ ‖v‖ * ‖u‖ := abs_real_inner_le_norm v u
        _ = 1 := by rw [hv, hu, mul_one]
    rw [le_div_iff₀ hvu]; linarith
  constructor
  · intro hmem
    refine le_csInf hS_ne ?_
    rintro s ⟨u, hu, hvu, rfl⟩
    have h1 := hmem u hu
    rw [inner_smul_left] at h1
    simp only [starRingEnd_apply, star_trivial] at h1
    exact (le_div_iff₀ hvu).mpr h1
  · intro hle u hu
    rw [inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    by_cases hvu : 0 < ⟪v, u⟫
    · have hmemS : (1 + ε * f₀ u) / ⟪v, u⟫ ∈ S := ⟨u, hu, hvu, rfl⟩
      have h1 : r ≤ (1 + ε * f₀ u) / ⟪v, u⟫ := le_trans hle (csInf_le hS_bdd hmemS)
      exact (le_div_iff₀ hvu).mp h1
    · push Not at hvu
      have h1 : r * ⟪v, u⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr hvu
      have h2 : (1 / 2 : ℝ) ≤ 1 + ε * f₀ u := by nlinarith [(abs_le.mp (hM₀ u hu)).1]
      linarith

lemma rad_sandwich (hε_pos : 0 < ε) (hM₀ : ∀ u, ‖u‖ = 1 → |f₀ u| ≤ M₀) (hεM₀ : ε * M₀ ≤ 1 / 4)
    (hM₁ : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |f₀ u - f₀ v| ≤ M₁ * ‖u - v‖)
    (hεM₁ : ε ^ 2 * M₁ ^ 2 ≤ 1 / 4)
    {v : Space} (hv : ‖v‖ = 1) :
    1 + ε * f₀ v - M₁ ^ 2 * ε ^ 2 ≤ rad f₀ ε v ∧ rad f₀ ε v ≤ 1 + ε * f₀ v := by
  let S : Set ℝ := {s : ℝ | ∃ u : Space, ‖u‖ = 1 ∧ 0 < ⟪v, u⟫ ∧ s = (1 + ε * f₀ u) / ⟪v, u⟫}
  have hS_bdd : BddBelow S := by
    refine ⟨1 / 2, ?_⟩
    rintro s ⟨u, hu, hvu, rfl⟩
    have hf_lo : (1 / 2 : ℝ) ≤ 1 + ε * f₀ u := by nlinarith [(abs_le.mp (hM₀ u hu)).1]
    have hvu_le : ⟪v, u⟫ ≤ 1 := by
      calc ⟪v, u⟫ ≤ |⟪v, u⟫| := le_abs_self _
        _ ≤ ‖v‖ * ‖u‖ := abs_real_inner_le_norm v u
        _ = 1 := by rw [hv, hu, mul_one]
    rw [le_div_iff₀ hvu]; linarith
  constructor
  · set r₀ : ℝ := 1 + ε * f₀ v - M₁ ^ 2 * ε ^ 2
    have hr₀_ge : (1 / 2 : ℝ) ≤ r₀ := by
      have hf_lo := (abs_le.mp (hM₀ v hv)).1
      nlinarith
    rw [← rad_mem_iff f₀ ε M₀ hε_pos hM₀ hεM₀ hv (by linarith : 0 ≤ r₀)]
    intro u hu
    rw [inner_smul_left]; simp only [starRingEnd_apply, star_trivial]
    by_cases hvu : 0 < ⟪v, u⟫
    · have hvu_eq : ⟪v, u⟫ = 1 - (1 / 2 : ℝ) * ‖u - v‖ ^ 2 := by
        have : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪v, u⟫ + ‖v‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u v]
          ring
        rw [hu, hv] at this; linarith
      have hlip := (abs_le.mp (hM₁ u v hu hv)).1
      have hsq_nn : 0 ≤ (M₁ * ε - (1 / 2 : ℝ) * ‖u - v‖) ^ 2 := sq_nonneg _
      have hterm : r₀ * ((1 / 2 : ℝ) * ‖u - v‖ ^ 2) ≥ (1 / 4 : ℝ) * ‖u - v‖ ^ 2 := by
        nlinarith [sq_nonneg ‖u - v‖]
      rw [hvu_eq]
      nlinarith
    · push Not at hvu
      have hf_lo : (1 / 2 : ℝ) ≤ 1 + ε * f₀ u := by nlinarith [(abs_le.mp (hM₀ u hu)).1]
      nlinarith
  · exact csInf_le hS_bdd ⟨v, hv, by rw [real_inner_self_eq_norm_sq, hv]; norm_num,
      by rw [real_inner_self_eq_norm_sq, hv]; simp⟩

lemma rad_bounds (hε_pos : 0 < ε) (hM₀ : ∀ u, ‖u‖ = 1 → |f₀ u| ≤ M₀) (hεM₀ : ε * M₀ ≤ 1 / 4)
    (hM₁ : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |f₀ u - f₀ v| ≤ M₁ * ‖u - v‖)
    (hεM₁ : ε ^ 2 * M₁ ^ 2 ≤ 1 / 4)
    {v : Space} (hv : ‖v‖ = 1) :
    (1 / 2 : ℝ) ≤ rad f₀ ε v ∧ rad f₀ ε v ≤ 3 / 2 := by
  obtain ⟨hlo, hhi⟩ := rad_sandwich f₀ ε M₀ M₁ hε_pos hM₀ hεM₀ hM₁ hεM₁ hv
  obtain ⟨hf_lo, hf_hi⟩ := abs_le.mp (hM₀ v hv)
  exact ⟨by nlinarith, by nlinarith⟩

lemma rad_lip_sphere (hε_pos : 0 < ε) (hM₀ : ∀ u, ‖u‖ = 1 → |f₀ u| ≤ M₀) (hεM₀ : ε * M₀ ≤ 1 / 4)
    (hM₁ : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |f₀ u - f₀ v| ≤ M₁ * ‖u - v‖)
    (hεM₁ : ε ^ 2 * M₁ ^ 2 ≤ 1 / 4)
    {v₁ v₂ : Space} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) :
    |rad f₀ ε v₁ - rad f₀ ε v₂| ≤ 6 * ‖v₁ - v₂‖ := by
  have hone : ∀ w₁ w₂ : Space, ‖w₁‖ = 1 → ‖w₂‖ = 1 →
      rad f₀ ε w₁ - rad f₀ ε w₂ ≤ 6 * ‖w₁ - w₂‖ := by
    intro w₁ w₂ hw₁ hw₂
    by_cases heq : w₁ = w₂
    · rw [heq, sub_self, sub_self, norm_zero, mul_zero]
    · have hd_pos : 0 < ‖w₂ - w₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm heq))
      obtain ⟨hr₁_lo, hr₁_hi⟩ := rad_bounds f₀ ε M₀ M₁ hε_pos hM₀ hεM₀ hM₁ hεM₁ hw₁
      set r₁ := rad f₀ ε w₁
      set lam : ℝ := 1 / (1 + 4 * ‖w₂ - w₁‖)
      have hden_pos : 0 < 1 + 4 * ‖w₂ - w₁‖ := by positivity
      have hlam_pos : 0 < lam := div_pos one_pos hden_pos
      have h1mlam : 1 - lam = 4 * ‖w₂ - w₁‖ / (1 + 4 * ‖w₂ - w₁‖) := by
        unfold lam
        rw [eq_div_iff (ne_of_gt hden_pos), sub_mul, one_mul, one_div_mul_cancel (ne_of_gt hden_pos)]
        ring
      have h1mlam_pos : 0 < 1 - lam := by rw [h1mlam]; positivity
      set z : Space := (r₁ / (4 * ‖w₂ - w₁‖)) • (w₂ - w₁)
      have hz_mem : z ∈ body f₀ ε := by
        apply ball_half_sub_body f₀ ε M₀ hε_pos hM₀ hεM₀
        simp only [Metric.mem_ball, dist_zero_right, z, norm_smul, Real.norm_eq_abs]
        have hr_nn : 0 ≤ r₁ / (4 * ‖w₂ - w₁‖) := by positivity
        rw [abs_of_nonneg hr_nn]
        have hcalc : r₁ / (4 * ‖w₂ - w₁‖) * ‖w₂ - w₁‖ = r₁ / 4 := by
          field_simp [ne_of_gt hd_pos]
        rw [hcalc]
        linarith
      have hw₁_mem : r₁ • w₁ ∈ body f₀ ε :=
        (rad_mem_iff f₀ ε M₀ hε_pos hM₀ hεM₀ hw₁ (by linarith)).mpr le_rfl
      have hcomb_mem : lam • (r₁ • w₁) + (1 - lam) • z ∈ body f₀ ε :=
        convex_body f₀ ε hw₁_mem hz_mem (le_of_lt hlam_pos) (le_of_lt h1mlam_pos) (by ring)
      have hcomb_eq : lam • (r₁ • w₁) + (1 - lam) • z = (lam * r₁) • w₂ := by
        have hcoeff : (1 - lam) * (r₁ / (4 * ‖w₂ - w₁‖)) = lam * r₁ := by
          rw [h1mlam]; unfold lam; field_simp [ne_of_gt hden_pos, ne_of_gt hd_pos]
        simp only [z, smul_smul, hcoeff]
        rw [smul_sub]
        abel
      rw [hcomb_eq] at hcomb_mem
      have hle : lam * r₁ ≤ rad f₀ ε w₂ :=
        (rad_mem_iff f₀ ε M₀ hε_pos hM₀ hεM₀ hw₂ (by positivity)).mp hcomb_mem
      have hsub_le : r₁ - rad f₀ ε w₂ ≤ (1 - lam) * r₁ := by linarith
      have h1mlam_le : 1 - lam ≤ 4 * ‖w₂ - w₁‖ := by
        rw [h1mlam, div_le_iff₀ hden_pos]; nlinarith [norm_nonneg (w₂ - w₁)]
      have hnorm_symm : ‖w₂ - w₁‖ = ‖w₁ - w₂‖ := norm_sub_rev w₂ w₁
      rw [hnorm_symm] at h1mlam_le
      nlinarith
  rw [abs_le]
  refine ⟨?_, hone v₁ v₂ hv₁ hv₂⟩
  have := hone v₂ v₁ hv₂ hv₁
  rw [norm_sub_rev] at this
  linarith

end BodyGeometry

/-! ### Section 4: Poisson integral, spherical coordinates, and centroid = 0 -/

lemma integral_mobiusCos (lam : ℝ) (hlam : |lam| < 1) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), mobiusCos lam (Real.cos (3 * φ)) = 2 * Real.pi * lam := by
  by_cases h0 : lam = 0
  · subst h0
    have hEq : (fun φ : ℝ => mobiusCos 0 (Real.cos (3 * φ))) = fun φ => Real.cos (3 * φ) := by
      ext φ; unfold mobiusCos; simp
    rw [hEq, mul_zero]
    have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => Real.sin (3 * t) / 3) (Real.cos (3 * φ)) φ := by
      intro φ _
      have h1 : HasDerivAt (fun t : ℝ => 3 * t) 3 φ :=
        ((hasDerivAt_id φ).const_mul 3).congr_deriv (by ring)
      exact (h1.sin.div_const 3).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun φ : ℝ => Real.cos (3 * φ)) volume 0 (2 * Real.pi) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsin : Real.sin (3 * (2 * Real.pi)) = 0 := by
      rw [show 3 * (2 * Real.pi) = (6 : ℕ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi 6
    simp [hsin]
  · let G : ℝ → ℝ := fun φ =>
      (1 - lam ^ 2) / (3 * lam) *
        Real.arctan (lam * Real.sin (3 * φ) / (1 + lam * Real.cos (3 * φ)))
    have hden1_pos : ∀ φ : ℝ, 0 < 1 + lam * Real.cos (3 * φ) := by
      intro φ
      have hc := Real.abs_cos_le_one (3 * φ)
      have h1 : |lam * Real.cos (3 * φ)| ≤ |lam| := by
        rw [abs_mul]; nlinarith [abs_nonneg lam]
      linarith [(abs_le.mp h1).1, (abs_lt.mp hlam).2]
    have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt G (mobiusCos lam (Real.cos (3 * φ)) - lam) φ := by
      intro φ _
      have h3 : HasDerivAt (fun t : ℝ => 3 * t) 3 φ :=
        ((hasDerivAt_id φ).const_mul 3).congr_deriv (by ring)
      have hnum : HasDerivAt (fun t : ℝ => lam * Real.sin (3 * t)) (3 * lam * Real.cos (3 * φ)) φ :=
        (h3.sin.const_mul lam).congr_deriv (by ring)
      have hden : HasDerivAt (fun t : ℝ => 1 + lam * Real.cos (3 * t))
          (-3 * lam * Real.sin (3 * φ)) φ :=
        ((h3.cos.const_mul lam).const_add 1).congr_deriv (by ring)
      have hq := hnum.div hden (ne_of_gt (hden1_pos φ))
      have hat := (Real.hasDerivAt_arctan _).comp φ hq
      have hG := hat.const_mul ((1 - lam ^ 2) / (3 * lam))
      refine hG.congr_deriv ?_
      simp only [Pi.div_apply]
      unfold mobiusCos
      have hd1 : 1 + lam * Real.cos (3 * φ) ≠ 0 := ne_of_gt (hden1_pos φ)
      have hd2 : 1 + lam ^ 2 + 2 * lam * Real.cos (3 * φ) ≠ 0 :=
        ne_of_gt (mobiusCos_den_pos hlam (Real.abs_cos_le_one _))
      have h1u : 1 + (lam * Real.sin (3 * φ) / (1 + lam * Real.cos (3 * φ))) ^ 2 =
          (1 + lam ^ 2 + 2 * lam * Real.cos (3 * φ)) / (1 + lam * Real.cos (3 * φ)) ^ 2 := by
        field_simp [hd1]
        have hsc := Real.sin_sq_add_cos_sq (3 * φ)
        linear_combination lam ^ 2 * hsc
      have hinner : 3 * lam * Real.cos (3 * φ) * (1 + lam * Real.cos (3 * φ)) -
          lam * Real.sin (3 * φ) * (-3 * lam * Real.sin (3 * φ)) =
          3 * lam * (Real.cos (3 * φ) + lam) := by
        have hsc := Real.sin_sq_add_cos_sq (3 * φ)
        linear_combination 3 * lam ^ 2 * hsc
      rw [h1u, hinner]
      have hsimp : (1 - lam ^ 2) / (3 * lam) *
          (1 / ((1 + lam ^ 2 + 2 * lam * Real.cos (3 * φ)) / (1 + lam * Real.cos (3 * φ)) ^ 2) *
            (3 * lam * (Real.cos (3 * φ) + lam) / (1 + lam * Real.cos (3 * φ)) ^ 2)) =
          (1 - lam ^ 2) * (Real.cos (3 * φ) + lam) / (1 + lam ^ 2 + 2 * lam * Real.cos (3 * φ)) := by
        field_simp [hd1, hd2, h0]
      rw [hsimp, div_eq_iff hd2, sub_mul _ lam, div_mul_cancel₀ _ hd2]
      ring
    have hcont : Continuous (fun φ : ℝ => mobiusCos lam (Real.cos (3 * φ))) := by
      unfold mobiusCos
      refine Continuous.div ?_ ?_ (fun φ => ne_of_gt (mobiusCos_den_pos hlam (Real.abs_cos_le_one _)))
      · fun_prop
      · fun_prop
    have hint1 : IntervalIntegrable (fun φ : ℝ => mobiusCos lam (Real.cos (3 * φ)))
        volume 0 (2 * Real.pi) := hcont.intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun _ : ℝ => lam) volume 0 (2 * Real.pi) :=
      continuous_const.intervalIntegrable _ _
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
    have hsin : Real.sin (3 * (2 * Real.pi)) = 0 := by
      rw [show 3 * (2 * Real.pi) = (6 : ℕ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi 6
    have hGdiff : G (2 * Real.pi) - G 0 = 0 := by simp [G, hsin]
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, hGdiff] at hsub
    linarith

noncomputable def sph (p : Space) : Space :=
  mkVec (p 2 * Real.sqrt (1 - p 0 ^ 2) * Real.cos (p 1))
        (p 2 * Real.sqrt (1 - p 0 ^ 2) * Real.sin (p 1))
        (p 2 * p 0)

def sphDom : Set Space :=
  {p : Space | p 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ p 1 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) ∧
    p 2 ∈ Set.Ioo (0 : ℝ) 2}

lemma measurableSet_sphDom : MeasurableSet sphDom := by
  have h0 : MeasurableSet {p : Space | p 0 ∈ Set.Ioo (-1 : ℝ) 1} :=
    measurableSet_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable
  have h1 : MeasurableSet {p : Space | p 1 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)} :=
    measurableSet_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable
  have h2 : MeasurableSet {p : Space | p 2 ∈ Set.Ioo (0 : ℝ) 2} :=
    measurableSet_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.measurable
  exact h0.inter (h1.inter h2)

lemma sph_eq_smul_unitVec (p : Space) : sph p = p 2 • unitVec (p 0) (p 1) := by
  apply space_ext <;> simp [sph, unitVec, mul_assoc]

lemma norm_sph {p : Space} (hp : p ∈ sphDom) : ‖sph p‖ = p 2 := by
  rw [sph_eq_smul_unitVec, norm_smul, Real.norm_of_nonneg (le_of_lt hp.2.2.1),
    norm_unitVec (abs_le.mpr ⟨le_of_lt hp.1.1, le_of_lt hp.1.2⟩), mul_one]

lemma injOn_sph : Set.InjOn sph sphDom := by
  intro p hp q hq heq
  have hr : p 2 = q 2 := by rw [← norm_sph hp, ← norm_sph hq, heq]
  have hr_ne : p 2 ≠ 0 := ne_of_gt hp.2.2.1
  have hz : p 0 = q 0 := by
    have h2 : p 2 * p 0 = q 2 * q 0 := by
      have := congr_arg (fun w : Space => w 2) heq
      simpa [sph] using this
    rw [← hr] at h2
    exact mul_left_cancel₀ hr_ne h2
  have hs_pos : 0 < Real.sqrt (1 - p 0 ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [hp.1.1, hp.1.2])
  have hrs_ne : p 2 * Real.sqrt (1 - p 0 ^ 2) ≠ 0 := mul_ne_zero hr_ne (ne_of_gt hs_pos)
  have hcos : Real.cos (p 1) = Real.cos (q 1) := by
    have h0 : p 2 * Real.sqrt (1 - p 0 ^ 2) * Real.cos (p 1) =
        q 2 * Real.sqrt (1 - q 0 ^ 2) * Real.cos (q 1) := by
      have := congr_arg (fun w : Space => w 0) heq
      simpa [sph] using this
    rw [← hr, ← hz] at h0
    exact mul_left_cancel₀ hrs_ne h0
  have hsin : Real.sin (p 1) = Real.sin (q 1) := by
    have h1 : p 2 * Real.sqrt (1 - p 0 ^ 2) * Real.sin (p 1) =
        q 2 * Real.sqrt (1 - q 0 ^ 2) * Real.sin (q 1) := by
      have := congr_arg (fun w : Space => w 1) heq
      simpa [sph] using this
    rw [← hr, ← hz] at h1
    exact mul_left_cancel₀ hrs_ne h1
  have hphi : p 1 = q 1 := by
    have hsub : Real.cos (p 1 - q 1) = 1 := by
      rw [Real.cos_sub, hcos, hsin]
      nlinarith [Real.sin_sq_add_cos_sq (q 1)]
    rw [Real.cos_eq_one_iff] at hsub
    obtain ⟨k, hk⟩ := hsub
    have hlt : -2 * Real.pi < p 1 - q 1 := by linarith [hp.2.1.1, hq.2.1.2]
    have hgt : p 1 - q 1 < 2 * Real.pi := by linarith [hp.2.1.2, hq.2.1.1]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hk_lt : (k : ℝ) < 1 := by nlinarith
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith
    have hk0 : k = 0 := by
      have h1 : k < 1 := by exact_mod_cast hk_lt
      have h2 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
      omega
    rw [hk0] at hk
    simp at hk
    linarith
  exact space_ext hz hphi hr

noncomputable def sphMat (p : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    let s := Real.sqrt (1 - p 0 ^ 2)
    let c := Real.cos (p 1)
    let sn := Real.sin (p 1)
    match i, j with
    | 0, 0 => -p 2 * p 0 / s * c
    | 0, 1 => -p 2 * s * sn
    | 0, 2 => s * c
    | 1, 0 => -p 2 * p 0 / s * sn
    | 1, 1 => p 2 * s * c
    | 1, 2 => s * sn
    | 2, 0 => p 2
    | 2, 1 => 0
    | 2, 2 => p 0

noncomputable def sphDeriv (p : Space) : Space →L[ℝ] Space :=
  (Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (sphMat p)).toContinuousLinearMap

lemma sphDeriv_det {p : Space} (hp : p ∈ sphDom) : (sphDeriv p).det = -(p 2 ^ 2) := by
  have h1 : 0 < 1 - p 0 ^ 2 := by nlinarith [hp.1.1, hp.1.2]
  have hs_ne : Real.sqrt (1 - p 0 ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1)
  have hs2 : Real.sqrt (1 - p 0 ^ 2) ^ 2 = 1 - p 0 ^ 2 := Real.sq_sqrt (le_of_lt h1)
  have hsc := Real.sin_sq_add_cos_sq (p 1)
  change LinearMap.det (Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (sphMat p)) = -(p 2 ^ 2)
  rw [LinearMap.det_toLin, Matrix.det_fin_three]
  simp only [sphMat]
  field_simp [hs_ne]
  ring_nf
  rw [hs2]
  linear_combination -(p 2 ^ 2) * hsc

lemma hasFDerivAt_mkVec {a b c : Space → ℝ} {a' b' c' : Space →L[ℝ] ℝ} {p : Space}
    (ha : HasFDerivAt a a' p) (hb : HasFDerivAt b b' p) (hc : HasFDerivAt c c' p) :
    HasFDerivAt (fun x => mkVec (a x) (b x) (c x))
      (a'.smulRight (mkVec 1 0 0) + b'.smulRight (mkVec 0 1 0) + c'.smulRight (mkVec 0 0 1)) p := by
  have h : (fun x => mkVec (a x) (b x) (c x)) =
      fun x => a x • mkVec 1 0 0 + b x • mkVec 0 1 0 + c x • mkVec 0 0 1 := by
    ext x i; fin_cases i <;> simp [mkVec]
  rw [h]
  exact ((ha.smul_const _).add (hb.smul_const _)).add (hc.smul_const _)

lemma hasFDerivAt_sph {p : Space} (hp : p ∈ sphDom) : HasFDerivAt sph (sphDeriv p) p := by
  have h1 : 0 < 1 - p 0 ^ 2 := by nlinarith [hp.1.1, hp.1.2]
  set s := Real.sqrt (1 - p 0 ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hp0 : HasFDerivAt (fun x : Space => x 0) (EuclideanSpace.proj (𝕜 := ℝ) 0) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun x : Space => x 1) (EuclideanSpace.proj (𝕜 := ℝ) 1) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
  have hp2 : HasFDerivAt (fun x : Space => x 2) (EuclideanSpace.proj (𝕜 := ℝ) 2) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt
  have hsr : HasFDerivAt (fun x : Space => Real.sqrt (1 - x 0 ^ 2))
      ((-p 0 / s) • EuclideanSpace.proj (𝕜 := ℝ) 0) p := by
    have hu : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2)) (-p 0 / s) (p 0) := by
      have hq : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * p 0) (p 0) :=
        ((hasDerivAt_const (p 0) (1 : ℝ)).sub (hasDerivAt_pow 2 (p 0))).congr_deriv (by ring)
      refine (hq.sqrt (ne_of_gt h1)).congr_deriv ?_
      have hs_eq : Real.sqrt (1 - p 0 ^ 2) = s := rfl
      rw [hs_eq]
      field_simp [hs_ne]
    have hcomp := hu.comp_hasFDerivAt p hp0
    exact hcomp
  have hcos : HasFDerivAt (fun x : Space => Real.cos (x 1))
      ((-Real.sin (p 1)) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
    exact (Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p hp1
  have hsin : HasFDerivAt (fun x : Space => Real.sin (x 1))
      ((Real.cos (p 1)) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
    exact (Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p hp1
  have hc0 : HasFDerivAt (fun x : Space => x 2 * Real.sqrt (1 - x 0 ^ 2) * Real.cos (x 1))
      ((-p 2 * p 0 / s * Real.cos (p 1)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
       (-p 2 * s * Real.sin (p 1)) • EuclideanSpace.proj (𝕜 := ℝ) 1 +
       (s * Real.cos (p 1)) • EuclideanSpace.proj (𝕜 := ℝ) 2) p := by
    refine ((hp2.mul hsr).mul hcos).congr_fderiv ?_
    ext w
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,
      PiLp.proj_apply, smul_eq_mul]
    have hs_eq : Real.sqrt (1 - p 0 ^ 2) = s := rfl
    rw [hs_eq]
    field_simp [hs_ne]
    ring
  have hc1 : HasFDerivAt (fun x : Space => x 2 * Real.sqrt (1 - x 0 ^ 2) * Real.sin (x 1))
      ((-p 2 * p 0 / s * Real.sin (p 1)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
       (p 2 * s * Real.cos (p 1)) • EuclideanSpace.proj (𝕜 := ℝ) 1 +
       (s * Real.sin (p 1)) • EuclideanSpace.proj (𝕜 := ℝ) 2) p := by
    refine ((hp2.mul hsr).mul hsin).congr_fderiv ?_
    ext w
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,
      PiLp.proj_apply, smul_eq_mul]
    have hs_eq : Real.sqrt (1 - p 0 ^ 2) = s := rfl
    rw [hs_eq]
    field_simp [hs_ne]
    ring
  have hc2 : HasFDerivAt (fun x : Space => x 2 * x 0)
      ((p 2) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
       (p 0) • EuclideanSpace.proj (𝕜 := ℝ) 2) p := by
    refine (hp2.mul hp0).congr_fderiv ?_
    ext w
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      PiLp.proj_apply, smul_eq_mul]
  refine (hasFDerivAt_mkVec hc0 hc1 hc2).congr_fderiv ?_
  ext w i
  simp only [FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.smulRight_apply,
    Pi.add_apply, Pi.smul_apply, PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    sphDeriv, LinearMap.coe_toContinuousLinearMap', Matrix.toLin_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, sphMat]
  fin_cases i <;> simp [mkVec, s]

lemma subset_sph_image_union_plane {S : Set Space}
    (hS_sub : S ⊆ Metric.closedBall (0 : Space) (3 / 2)) :
    S \ sph '' sphDom ⊆ {x : Space | x 1 = 0} := by
  intro x ⟨hxS, hxNot⟩
  by_contra hx1
  have hr_pos : 0 < ‖x‖ := by
    rw [norm_pos_iff]
    intro h0; rw [h0] at hx1; exact hx1 rfl
  have hr_le : ‖x‖ ≤ 3 / 2 := by
    have := hS_sub hxS
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  have hr_lt2 : ‖x‖ < 2 := by linarith
  set r := ‖x‖
  set z := x 2 / r
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hnorm_sq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = r ^ 2 := (space_norm_sq x).symm
  have hx1_sq_pos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
  have hz_sq_lt : z ^ 2 < 1 := by
    unfold z
    rw [div_pow, div_lt_one (sq_pos_of_pos hr_pos)]
    nlinarith [sq_nonneg (x 0)]
  have hz_mem : z ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  set s := Real.sqrt (1 - z ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs2 : s ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by linarith)
  have hrs_pos : 0 < r * s := mul_pos hr_pos hs_pos
  have hrs_ne : r * s ≠ 0 := ne_of_gt hrs_pos
  have hrs_sq : (r * s) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    calc (r * s) ^ 2 = r ^ 2 * s ^ 2 := by ring
      _ = r ^ 2 * (1 - (x 2 / r) ^ 2) := by rw [hs2]
      _ = r ^ 2 - x 2 ^ 2 := by field_simp [hr_ne]
      _ = x 0 ^ 2 + x 1 ^ 2 := by linarith
  set c : ℂ := ⟨x 0 / (r * s), x 1 / (r * s)⟩
  have hnorm_c : ‖c‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hre : c.re = x 0 / (r * s) := rfl
    have him : c.im = x 1 / (r * s) := rfl
    rw [hre, him]
    have h1 : x 0 / (r * s) * (x 0 / (r * s)) + x 1 / (r * s) * (x 1 / (r * s)) = 1 := by
      field_simp [hrs_ne]; linarith
    rw [h1]; exact Real.sqrt_one
  have hc_ne : c ≠ 0 := by intro h; rw [h, norm_zero] at hnorm_c; norm_num at hnorm_c
  set θ := Complex.arg c
  have hsin_ne : Real.sin θ ≠ 0 := by
    rw [Complex.sin_arg c, hnorm_c, div_one]
    exact div_ne_zero hx1 hrs_ne
  have hθ_ne0 : θ ≠ 0 := by intro h; rw [h, Real.sin_zero] at hsin_ne; exact hsin_ne rfl
  have hθ_nepi : θ ≠ Real.pi := by intro h; rw [h, Real.sin_pi] at hsin_ne; exact hsin_ne rfl
  have hθ_le : θ ≤ Real.pi := Complex.arg_le_pi c
  have hθ_gt : -Real.pi < θ := Complex.neg_pi_lt_arg c
  set φ : ℝ := if 0 < θ then θ else θ + 2 * Real.pi
  have hφ_mem : φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
    unfold φ
    split_ifs with hpos
    · exact ⟨hpos, by linarith [Real.pi_pos]⟩
    · have hneg : θ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hθ_ne0
      exact ⟨by linarith, by linarith⟩
  have hcos_φ : Real.cos φ = x 0 / (r * s) := by
    have h1 : Real.cos φ = Real.cos θ := by
      unfold φ; split_ifs
      · rfl
      · exact Real.cos_add_two_pi θ
    rw [h1, Complex.cos_arg hc_ne, hnorm_c, div_one]
  have hsin_φ : Real.sin φ = x 1 / (r * s) := by
    have h1 : Real.sin φ = Real.sin θ := by
      unfold φ; split_ifs
      · rfl
      · exact Real.sin_add_two_pi θ
    rw [h1, Complex.sin_arg c, hnorm_c, div_one]
  apply hxNot
  refine ⟨mkVec z φ r, ⟨hz_mem, hφ_mem, ⟨hr_pos, hr_lt2⟩⟩, ?_⟩
  apply space_ext
  · simp only [sph, mkVec_0, mkVec_1, mkVec_2]
    change r * s * Real.cos φ = x 0
    rw [hcos_φ]; field_simp [hrs_ne]
  · simp only [sph, mkVec_0, mkVec_1, mkVec_2]
    change r * s * Real.sin φ = x 1
    rw [hsin_φ]; field_simp [hrs_ne]
  · simp only [sph, mkVec_0, mkVec_1, mkVec_2]
    unfold z; field_simp [hr_ne]

lemma volume_plane_y_zero : volume ({x : Space | x 1 = 0} : Set Space) = 0 := by
  let sub : Submodule ℝ Space := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) 1).toLinearMap
  have hset : ({x : Space | x 1 = 0} : Set Space) = ↑sub := by
    ext x; simp [sub]
  rw [hset]
  apply Measure.addHaar_submodule
  intro htop
  have hmem : mkVec 0 1 0 ∈ sub := by rw [htop]; trivial
  have : (mkVec 0 1 0) 1 = 0 := hmem
  norm_num at this

noncomputable def spaceToProd3 : Space ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)

lemma volume_preserving_spaceToProd3 : MeasurePreserving spaceToProd3 volume volume := by
  unfold spaceToProd3
  refine MeasurePreserving.trans ?_
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ))
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)

lemma spaceToProd3_symm_apply (a b c : ℝ) : spaceToProd3.symm (a, (b, c)) = mkVec a b c := by
  apply space_ext <;> rfl

lemma spherical_integral_z (S : Set Space) (ρ : Space → ℝ)
    (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ Metric.closedBall (0 : Space) (3 / 2))
    (hρ_bounds : ∀ v, ‖v‖ = 1 → (1 / 2 : ℝ) ≤ ρ v ∧ ρ v ≤ 3 / 2)
    (hρ_iff : ∀ v, ‖v‖ = 1 → ∀ r : ℝ, 0 ≤ r → (r • v ∈ S ↔ r ≤ ρ v)) :
    ∫ x in S, x 2 ∂volume =
      (1 / 4 : ℝ) * ∫ z in (-1 : ℝ)..1,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), (ρ (unitVec z φ)) ^ 4 * z := by
  have hdiff_zero : volume (S \ sph '' sphDom) = 0 :=
    measure_mono_null (subset_sph_image_union_plane hS_sub) volume_plane_y_zero
  have hS_ae : (S : Set Space) =ᵐ[volume] ((sph '' sphDom) ∩ S : Set Space) := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨?_, ?_⟩
    · have hsub : S \ (sph '' sphDom ∩ S) ⊆ S \ sph '' sphDom := by
        intro x hx; exact ⟨hx.1, fun h => hx.2 ⟨h, hx.1⟩⟩
      exact measure_mono_null hsub hdiff_zero
    · rw [show (sph '' sphDom ∩ S) \ S = ∅ by ext x; simp]
      exact measure_empty
  rw [setIntegral_congr_set hS_ae, ← setIntegral_indicator hS_meas]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_sphDom
    (fun p hp => (hasFDerivAt_sph hp).hasFDerivWithinAt) injOn_sph]
  let G : Space → ℝ := fun p => p 2 ^ 2 * S.indicator (fun y => y 2) (sph p)
  have hcongr : ∫ p in sphDom, |(sphDeriv p).det| • S.indicator (fun y => y 2) (sph p) ∂volume =
      ∫ p in sphDom, G p ∂volume := by
    refine setIntegral_congr_fun measurableSet_sphDom (fun p hp => ?_)
    simp only [G, smul_eq_mul, sphDeriv_det hp, abs_neg, abs_of_nonneg (sq_nonneg (p 2))]
  rw [hcongr]
  set Q : Set (ℝ × (ℝ × ℝ)) :=
    Set.Ioo (-1 : ℝ) 1 ×ˢ (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) 2)
  have hpre : spaceToProd3.symm ⁻¹' sphDom = Q := by
    ext ⟨z, φ, r⟩
    simp [Q, sphDom, spaceToProd3_symm_apply]
  have hpush : ∫ p in sphDom, G p ∂volume =
      ∫ q in Q, G (spaceToProd3.symm q) ∂volume := by
    rw [← hpre]
    exact (volume_preserving_spaceToProd3.symm.setIntegral_preimage_emb
      spaceToProd3.symm.measurableEmbedding G sphDom).symm
  rw [hpush]
  have hQ_fin : volume Q ≠ ⊤ := by
    unfold Q
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod]
    simp only [Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hsph_meas : Measurable sph := by
    have hc0 : Measurable (fun p : Space => p 2 * Real.sqrt (1 - p 0 ^ 2) * Real.cos (p 1)) := by
      have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable
      have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable
      have hp2 := (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.measurable
      fun_prop
    have hc1 : Measurable (fun p : Space => p 2 * Real.sqrt (1 - p 0 ^ 2) * Real.sin (p 1)) := by
      have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable
      have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable
      have hp2 := (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.measurable
      fun_prop
    have hc2 : Measurable (fun p : Space => p 2 * p 0) := by
      have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable
      have hp2 := (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.measurable
      fun_prop
    have hfun : sph = fun p => (p 2 * Real.sqrt (1 - p 0 ^ 2) * Real.cos (p 1)) • mkVec 1 0 0 +
        (p 2 * Real.sqrt (1 - p 0 ^ 2) * Real.sin (p 1)) • mkVec 0 1 0 +
        (p 2 * p 0) • mkVec 0 0 1 := by
      ext p i; fin_cases i <;> simp [sph, mkVec]
    rw [hfun]
    exact ((hc0.smul_const _).add (hc1.smul_const _)).add (hc2.smul_const _)
  have hG_meas : Measurable G := by
    unfold G
    have hp2 : Measurable (fun p : Space => p 2) := (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.measurable
    have hind : Measurable (S.indicator (fun y : Space => y 2)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.measurable.indicator hS_meas
    exact (hp2.pow_const 2).mul (Measurable.comp hind hsph_meas)
  have hIntQ : IntegrableOn (fun q => G (spaceToProd3.symm q)) Q volume := by
    refine IntegrableOn.of_bound hQ_fin.lt_top
      (hG_meas.comp spaceToProd3.symm.measurable).aestronglyMeasurable 8 ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))] with q hq
    rcases q with ⟨z, φ, r⟩
    rcases hq with ⟨⟨hz1, hz2⟩, ⟨hφ1, hφ2⟩, ⟨hr1, hr2⟩⟩
    dsimp only at hz1 hz2 hφ1 hφ2 hr1 hr2
    rw [spaceToProd3_symm_apply]
    simp only [G, mkVec_2, Real.norm_eq_abs]
    by_cases hmem : sph (mkVec z φ r) ∈ S
    · rw [Set.indicator_of_mem hmem]
      simp only [sph, mkVec_0, mkVec_2]
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r), abs_of_pos hr1]
      have hz_abs : |z| ≤ 1 := abs_le.mpr ⟨le_of_lt hz1, le_of_lt hz2⟩
      have hr2_le : r ^ 2 ≤ 4 := by nlinarith
      have hrz_le : r * |z| ≤ 2 := by nlinarith [abs_nonneg z]
      nlinarith [sq_nonneg r]
    · rw [Set.indicator_of_notMem hmem, mul_zero, abs_zero]
      norm_num
  rw [Measure.volume_eq_prod, setIntegral_prod _ (by simpa [Measure.volume_eq_prod] using hIntQ)]
  have hInt_inner : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      IntegrableOn (fun p : ℝ × ℝ => G (spaceToProd3.symm (z, p)))
        (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) 2) volume := by
    intro z hz
    have hfin : volume (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) 2) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp only [Real.volume_Ioo]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hmeas_z : Measurable (fun p : ℝ × ℝ => G (spaceToProd3.symm (z, p))) :=
      (hG_meas.comp spaceToProd3.symm.measurable).comp (measurable_const.prodMk measurable_id)
    refine IntegrableOn.of_bound hfin.lt_top hmeas_z.aestronglyMeasurable 8 ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ⟨φ, r⟩ ⟨_, ⟨hr1, hr2⟩⟩
    dsimp only at hr1 hr2
    rw [spaceToProd3_symm_apply]
    simp only [G, mkVec_2, Real.norm_eq_abs]
    by_cases hmem : sph (mkVec z φ r) ∈ S
    · rw [Set.indicator_of_mem hmem]
      simp only [sph, mkVec_0, mkVec_2]
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r), abs_of_pos hr1]
      have hz_abs : |z| ≤ 1 := abs_le.mpr ⟨le_of_lt hz.1, le_of_lt hz.2⟩
      have hr2_le : r ^ 2 ≤ 4 := by nlinarith
      have hrz_le : r * |z| ≤ 2 := by nlinarith [abs_nonneg z]
      nlinarith [sq_nonneg r]
    · rw [Set.indicator_of_notMem hmem, mul_zero, abs_zero]
      norm_num
  have hstep1 : ∫ z in Set.Ioo (-1 : ℝ) 1,
        ∫ p in Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) 2,
          G (spaceToProd3.symm (z, p)) ∂volume ∂volume =
      ∫ z in Set.Ioo (-1 : ℝ) 1,
        ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          (1 / 4 : ℝ) * ((ρ (unitVec z φ)) ^ 4 * z) ∂volume ∂volume := by
    refine setIntegral_congr_fun measurableSet_Ioo (fun z hz => ?_)
    rw [Measure.volume_eq_prod,
      setIntegral_prod _ (by simpa [Measure.volume_eq_prod] using hInt_inner z hz)]
    refine setIntegral_congr_fun measurableSet_Ioo (fun φ _ => ?_)
    have hz_abs : |z| ≤ 1 := abs_le.mpr ⟨le_of_lt hz.1, le_of_lt hz.2⟩
    have hnorm_u : ‖unitVec z φ‖ = 1 := norm_unitVec hz_abs
    obtain ⟨hρ_lo, hρ_hi⟩ := hρ_bounds (unitVec z φ) hnorm_u
    set ρ0 := ρ (unitVec z φ)
    have hEq_r : ∀ r ∈ Set.Ioo (0 : ℝ) 2,
        G (spaceToProd3.symm (z, (φ, r))) =
          (Set.Ioc (0 : ℝ) ρ0).indicator (fun t : ℝ => t ^ 3 * z) r := by
      intro r ⟨hr0, _⟩
      rw [spaceToProd3_symm_apply]
      simp only [G, mkVec_2]
      have hsph_r : sph (mkVec z φ r) = r • unitVec z φ := sph_eq_smul_unitVec (mkVec z φ r)
      have hmem_iff : sph (mkVec z φ r) ∈ S ↔ r ≤ ρ0 := by
        rw [hsph_r]; exact hρ_iff (unitVec z φ) hnorm_u r (le_of_lt hr0)
      by_cases hrle : r ≤ ρ0
      · have hSmem : sph (mkVec z φ r) ∈ S := hmem_iff.mpr hrle
        rw [Set.indicator_of_mem hSmem, Set.indicator_of_mem (show r ∈ Set.Ioc 0 ρ0 from ⟨hr0, hrle⟩)]
        simp only [sph, mkVec_0, mkVec_2]; ring
      · have hSnot : sph (mkVec z φ r) ∉ S := by rwa [hmem_iff]
        have hInot : r ∉ Set.Ioc (0 : ℝ) ρ0 := fun h => hrle h.2
        rw [Set.indicator_of_notMem hSnot, Set.indicator_of_notMem hInot, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioo hEq_r, setIntegral_indicator measurableSet_Ioc]
    have hinter : Set.Ioo (0 : ℝ) 2 ∩ Set.Ioc (0 : ℝ) ρ0 = Set.Ioc (0 : ℝ) ρ0 := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc]
      exact ⟨fun h => h.2, fun h => ⟨⟨h.1, by linarith⟩, h⟩⟩
    rw [hinter, ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ ρ0)]
    rw [intervalIntegral.integral_mul_const, integral_pow]
    ring
  rw [hstep1]
  simp_rw [integral_const_mul]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  congr 1
  refine intervalIntegral.integral_congr (fun z _ => ?_)
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi)]

/-! ### Section 5: First-order moment J₀(K), exact signs at K = 0 and K = -9, and zero centroid -/

lemma integral_hPoly_mul_z :
    ∫ z in (0 : ℝ)..1, hPoly z * z = 1277 / 7680 := by
  have hEq : (fun z : ℝ => hPoly z * z) =
      fun z : ℝ => (1 / 32 : ℝ) * z ^ 2 + ((9009 / 256 / 11 : ℝ) * z ^ 12 -
        (9009 / 256 / 26 : ℝ) * z ^ 14) := by
    ext z; unfold hPoly; ring
  rw [hEq]
  have i2 : IntervalIntegrable (fun z : ℝ => (1 / 32 : ℝ) * z ^ 2) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have i12 : IntervalIntegrable (fun z : ℝ => (9009 / 256 / 11 : ℝ) * z ^ 12) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have i14 : IntervalIntegrable (fun z : ℝ => (9009 / 256 / 26 : ℝ) * z ^ 14) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add i2 (i12.sub i14),
    intervalIntegral.integral_sub i12 i14,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  norm_num

lemma Bfun_four_fifths : Bfun (4 / 5 : ℝ) = 1056001131 / 1220703125 := by
  unfold Bfun bPoly
  have hsr : Real.sqrt (1 - (4 / 5 : ℝ) ^ 2) = 3 / 5 := by
    rw [show (1 - (4 / 5 : ℝ) ^ 2) = (3 / 5 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [hsr]
  norm_num

lemma lamFun_neg9_le_neg_three_fourths {z : ℝ} (hz1 : (1 / 5 : ℝ) ≤ z) (hz2 : z ≤ 4 / 5) :
    lamFun (-9) z ≤ -(3 / 4 : ℝ) := by
  unfold lamFun
  have h1 : 0 ≤ 1 - z ^ 2 := by nlinarith
  set t : ℝ := 9 * z * ((1 - z ^ 2) * Real.sqrt (1 - z ^ 2))
  have ht_nn : 0 ≤ t := by
    have : 0 ≤ Real.sqrt (1 - z ^ 2) := Real.sqrt_nonneg _
    positivity
  have hsq : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt h1
  have ht2 : t ^ 2 = 81 * z ^ 2 * (1 - z ^ 2) ^ 3 := by
    calc t ^ 2 = 81 * z ^ 2 * (1 - z ^ 2) ^ 2 * Real.sqrt (1 - z ^ 2) ^ 2 := by ring
      _ = 81 * z ^ 2 * (1 - z ^ 2) ^ 3 := by rw [hsq]; ring
  have hnum_eq : (-9 : ℝ) * z * ((1 - z ^ 2) * Real.sqrt (1 - z ^ 2)) = -t := by
    unfold t; ring
  have hden_eq : 1 + (1 / 3 : ℝ) * (-9 : ℝ) ^ 2 * z ^ 2 * (1 - z ^ 2) ^ 3 =
      1 + (1 / 3 : ℝ) * t ^ 2 := by rw [ht2]; ring
  have hden_pos : 0 < 1 + (1 / 3 : ℝ) * t ^ 2 := by positivity
  rw [hnum_eq, hden_eq, div_le_iff₀ hden_pos]
  have ht2_le9 : t ^ 2 ≤ 9 := by
    rw [ht2]
    set u := z ^ 2
    have hpoly : 256 * u * (1 - u) ^ 3 ≤ 27 := by
      have : 27 - 256 * u * (1 - u) ^ 3 = (4 * u - 1) ^ 2 * (16 * u ^ 2 - 40 * u + 27) := by ring
      have hpos : 0 ≤ 16 * u ^ 2 - 40 * u + 27 := by
        nlinarith [sq_nonneg (4 * u - 5)]
      nlinarith [sq_nonneg (4 * u - 1)]
    linarith
  have ht2_ge1 : 1 ≤ t ^ 2 := by
    rw [ht2]
    by_cases h12 : z ≤ 1 / 2
    · have hzsq : (1 / 25 : ℝ) ≤ z ^ 2 := by nlinarith
      have h1m : (3 / 4 : ℝ) ≤ 1 - z ^ 2 := by nlinarith
      have h1m3 : (27 / 64 : ℝ) ≤ (1 - z ^ 2) ^ 3 := by nlinarith [sq_nonneg (1 - z ^ 2)]
      nlinarith
    · push Not at h12
      by_cases h710 : z ≤ 7 / 10
      · have hzsq : (1 / 4 : ℝ) ≤ z ^ 2 := by nlinarith
        have h1m : (51 / 100 : ℝ) ≤ 1 - z ^ 2 := by nlinarith
        have h1m3 : (51 / 100 : ℝ) ^ 3 ≤ (1 - z ^ 2) ^ 3 := by nlinarith [sq_nonneg (1 - z ^ 2)]
        nlinarith
      · push Not at h710
        have hzsq : (49 / 100 : ℝ) ≤ z ^ 2 := by nlinarith
        have h1m : (9 / 25 : ℝ) ≤ 1 - z ^ 2 := by nlinarith
        have h1m3 : (9 / 25 : ℝ) ^ 3 ≤ (1 - z ^ 2) ^ 3 := by nlinarith [sq_nonneg (1 - z ^ 2)]
        nlinarith
  have ht_ge1 : 1 ≤ t := by nlinarith
  have ht_le3 : t ≤ 3 := by nlinarith
  nlinarith

noncomputable def J0 (K : ℝ) : ℝ :=
  ∫ z in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), f K (unitVec z φ) * z

lemma J0_eq_1d (K : ℝ) :
    J0 K = 4 * Real.pi * ∫ z in (0 : ℝ)..1, (hPoly z + Bfun z * lamFun K z) * z := by
  unfold J0
  have hinner : ∀ z ∈ Set.uIcc (-1 : ℝ) 1,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), f K (unitVec z φ) * z) =
        2 * Real.pi * ((hPoly z + Bfun z * lamFun K z) * z) := by
    intro z hz
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
    have hz_abs : |z| ≤ 1 := abs_le.mpr hz
    rw [intervalIntegral.integral_mul_const]
    have hEq : (fun φ : ℝ => f K (unitVec z φ)) =
        fun φ => hPoly z + Bfun z * mobiusCos (lamFun K z) (Real.cos (3 * φ)) := by
      ext φ; exact f_unit_eq_mobius K z φ hz_abs
    rw [hEq]
    have hlam := lamFun_abs_lt_one K z hz_abs
    have hcont : Continuous (fun φ : ℝ => mobiusCos (lamFun K z) (Real.cos (3 * φ))) := by
      unfold mobiusCos
      refine Continuous.div ?_ ?_ (fun φ => ne_of_gt (mobiusCos_den_pos hlam (Real.abs_cos_le_one _)))
      · fun_prop
      · fun_prop
    have hi1 : IntervalIntegrable (fun _ : ℝ => hPoly z) volume 0 (2 * Real.pi) :=
      continuous_const.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun φ : ℝ => Bfun z * mobiusCos (lamFun K z) (Real.cos (3 * φ)))
        volume 0 (2 * Real.pi) := (continuous_const.mul hcont).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_mobiusCos (lamFun K z) hlam, sub_zero,
      smul_eq_mul]
    ring
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_const_mul]
  let g : ℝ → ℝ := fun z => (hPoly z + Bfun z * lamFun K z) * z
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) := by
    have hh : ContinuousOn hPoly (Set.Icc (-1 : ℝ) 1) := by unfold hPoly; fun_prop
    have hB : ContinuousOn Bfun (Set.Icc (-1 : ℝ) 1) := by unfold Bfun bPoly; fun_prop
    have hlam : ContinuousOn (lamFun K) (Set.Icc (-1 : ℝ) 1) := by
      unfold lamFun
      refine ContinuousOn.div (by fun_prop) (by fun_prop) (fun z hz => ?_)
      have h1 : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
      positivity
    exact (hh.add (hB.mul hlam)).mul continuousOn_id
  have hsplit : (∫ z in (-1 : ℝ)..1, g z) = (∫ z in (-1 : ℝ)..0, g z) + ∫ z in (0 : ℝ)..1, g z :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hg_cont.mono (Set.Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable_of_Icc (by norm_num))
      ((hg_cont.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc (by norm_num))).symm
  have heven : ∫ z in (-1 : ℝ)..0, g z = ∫ z in (0 : ℝ)..1, g z := by
    have h1 := intervalIntegral.integral_comp_neg (f := g) (a := (0 : ℝ)) (b := 1)
    have h2 : (fun z => g (-z)) = g := by
      ext z; simp only [g, hPoly_neg, Bfun_neg, lamFun_neg]; ring
    rw [h2, neg_zero] at h1
    exact h1.symm
  change 2 * Real.pi * ∫ z in (-1 : ℝ)..1, g z = 4 * Real.pi * ∫ z in (0 : ℝ)..1, g z
  rw [hsplit, heven]
  ring

lemma J0_zero_pos : 0 < J0 0 := by
  rw [J0_eq_1d]
  have hlam0 : ∀ z : ℝ, lamFun 0 z = 0 := fun z => by unfold lamFun; simp
  simp_rw [hlam0, mul_zero, add_zero]
  rw [integral_hPoly_mul_z]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

lemma J0_neg9_neg : J0 (-9) < 0 := by
  rw [J0_eq_1d]
  let q : ℝ → ℝ := fun z => Bfun z * lamFun (-9) z * z
  have hq_cont : ContinuousOn q (Set.Icc (0 : ℝ) 1) := by
    have hB : ContinuousOn Bfun (Set.Icc (0 : ℝ) 1) := by unfold Bfun bPoly; fun_prop
    have hlam : ContinuousOn (lamFun (-9)) (Set.Icc (0 : ℝ) 1) := by
      unfold lamFun
      refine ContinuousOn.div (by fun_prop) (by fun_prop) (fun z hz => ?_)
      have h1 : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
      positivity
    exact (hB.mul hlam).mul continuousOn_id
  have hq_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable q volume a b :=
    fun a b ha hab hb => (hq_cont.mono (Set.Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hh_cont : Continuous (fun z => hPoly z * z) := by unfold hPoly; fun_prop
  have hsplit_sum : (∫ z in (0 : ℝ)..1, (hPoly z + Bfun z * lamFun (-9) z) * z) =
      (∫ z in (0 : ℝ)..1, hPoly z * z) + ∫ z in (0 : ℝ)..1, q z := by
    have hEq : (fun z => (hPoly z + Bfun z * lamFun (-9) z) * z) = fun z => hPoly z * z + q z := by
      ext z; simp only [q]; ring
    rw [hEq, intervalIntegral.integral_add (hh_cont.intervalIntegrable 0 1)
      (hq_int 0 1 le_rfl (by norm_num) le_rfl)]
  have hq_nonpos : ∀ z ∈ Set.Icc (0 : ℝ) 1, q z ≤ 0 := by
    intro z ⟨hz0, hz1⟩
    have hz_abs : |z| ≤ 1 := abs_le.mpr ⟨by linarith, hz1⟩
    have hB_nn : 0 ≤ Bfun z := Bfun_nonneg hz_abs
    have hlam_np : lamFun (-9) z ≤ 0 := by
      unfold lamFun
      have h1 : 0 ≤ 1 - z ^ 2 := by nlinarith
      have hden_pos : 0 < 1 + (1 / 3 : ℝ) * (-9 : ℝ) ^ 2 * z ^ 2 * (1 - z ^ 2) ^ 3 := by positivity
      rw [div_nonpos_iff]
      right
      refine ⟨?_, le_of_lt hden_pos⟩
      have hsr : 0 ≤ Real.sqrt (1 - z ^ 2) := Real.sqrt_nonneg _
      have hprod : 0 ≤ z * ((1 - z ^ 2) * Real.sqrt (1 - z ^ 2)) := by positivity
      linarith
    have h1 : Bfun z * lamFun (-9) z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB_nn hlam_np
    exact mul_nonpos_of_nonpos_of_nonneg h1 hz0
  have hq_split : (∫ z in (0 : ℝ)..1, q z) =
      (∫ z in (0 : ℝ)..(1 / 5), q z) + (∫ z in (1 / 5 : ℝ)..(4 / 5), q z) +
        ∫ z in (4 / 5 : ℝ)..1, q z := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hq_int 0 (1 / 5) le_rfl (by norm_num) (by norm_num))
      (hq_int (1 / 5) (4 / 5) (by norm_num) (by norm_num) (by norm_num))).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hq_int 0 (4 / 5) le_rfl (by norm_num) (by norm_num))
      (hq_int (4 / 5) 1 (by norm_num) (by norm_num) le_rfl)).symm
    linarith
  have hi1_np : ∫ z in (0 : ℝ)..(1 / 5), q z ≤ 0 := by
    have h := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 5)
      (hq_int 0 (1 / 5) le_rfl (by norm_num) (by norm_num))
      (continuous_const.intervalIntegrable _ _)
      (fun z hz => hq_nonpos z ⟨hz.1, by linarith [hz.2]⟩)
    simpa using h
  have hi3_np : ∫ z in (4 / 5 : ℝ)..1, q z ≤ 0 := by
    have h := intervalIntegral.integral_mono_on (by norm_num : (4 / 5 : ℝ) ≤ 1)
      (hq_int (4 / 5) 1 (by norm_num) (by norm_num) le_rfl)
      (continuous_const.intervalIntegrable _ _)
      (fun z hz => hq_nonpos z ⟨by linarith [hz.1], hz.2⟩)
    simpa using h
  have hi2_le : ∫ z in (1 / 5 : ℝ)..(4 / 5), q z ≤ -(9504010179 / 48828125000 : ℝ) := by
    have hpt : ∀ z ∈ Set.Icc (1 / 5 : ℝ) (4 / 5),
        q z ≤ (-(3 / 4 : ℝ) * Bfun (4 / 5 : ℝ)) * z := by
      intro z ⟨hz1, hz2⟩
      have hB_ge : Bfun (4 / 5 : ℝ) ≤ Bfun z :=
        Bfun_antitoneOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ hz2
      have hB_nn : 0 ≤ Bfun (4 / 5 : ℝ) := by rw [Bfun_four_fifths]; norm_num
      have hlam_le : lamFun (-9) z ≤ -(3 / 4 : ℝ) := lamFun_neg9_le_neg_three_fourths hz1 hz2
      have h1 : Bfun z * lamFun (-9) z ≤ -(3 / 4 : ℝ) * Bfun (4 / 5 : ℝ) := by nlinarith
      have hz0 : 0 ≤ z := by linarith
      unfold q
      nlinarith
    have hlin_int : IntervalIntegrable (fun z : ℝ => (-(3 / 4 : ℝ) * Bfun (4 / 5 : ℝ)) * z)
        volume (1 / 5) (4 / 5) :=
      (continuous_id.const_mul (-(3 / 4 : ℝ) * Bfun (4 / 5 : ℝ))).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 / 5 : ℝ) ≤ 4 / 5)
      (hq_int (1 / 5) (4 / 5) (by norm_num) (by norm_num) (by norm_num)) hlin_int hpt
    have hrhs : ∫ z in (1 / 5 : ℝ)..(4 / 5), (-(3 / 4 : ℝ) * Bfun (4 / 5 : ℝ)) * z =
        -(9504010179 / 48828125000 : ℝ) := by
      rw [intervalIntegral.integral_const_mul, Bfun_four_fifths]
      have hid : ∫ z in (1 / 5 : ℝ)..(4 / 5), z = 3 / 10 := by
        rw [integral_id]
        norm_num
      rw [hid]
      norm_num
    linarith
  have hsum_neg : (∫ z in (0 : ℝ)..1, (hPoly z + Bfun z * lamFun (-9) z) * z) < 0 := by
    rw [hsplit_sum, integral_hPoly_mul_z, hq_split]
    linarith
  have hpi : 0 < 4 * Real.pi := by linarith [Real.pi_pos]
  exact mul_neg_of_pos_of_neg hpi hsum_neg

noncomputable def momZ (K ε : ℝ) : ℝ :=
  ∫ x in body (f K) ε, x 2 ∂volume

lemma continuous_rad_unitVec_phi {K ε M₀ M₁ : ℝ}
    (hε_pos : 0 < ε) (hM₀ : ∀ u, ‖u‖ = 1 → |f K u| ≤ M₀) (hεM₀ : ε * M₀ ≤ 1 / 4)
    (hM₁ : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |f K u - f K v| ≤ M₁ * ‖u - v‖)
    (hεM₁ : ε ^ 2 * M₁ ^ 2 ≤ 1 / 4) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    Continuous (fun φ : ℝ => rad (f K) ε (unitVec z φ)) := by
  have hc_uv : Continuous (fun φ : ℝ => unitVec z φ) :=
    continuous_unitVec.comp (continuous_const.prodMk continuous_id)
  rw [Metric.continuous_iff]
  intro φ δ hδ
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuous_iff.mp hc_uv φ (δ / 6) (by linarith)
  refine ⟨η, hη_pos, fun φ' hdist => ?_⟩
  have hlip := rad_lip_sphere (f K) ε M₀ M₁ hε_pos hM₀ hεM₀ hM₁ hεM₁
    (norm_unitVec (z := z) (φ := φ') (abs_le.mpr hz))
    (norm_unitVec (z := z) (φ := φ) (abs_le.mpr hz))
  have hd := hη φ' hdist
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hd
  linarith

lemma continuousOn_rad_unitVec_z {K ε M₀ M₁ : ℝ}
    (hε_pos : 0 < ε) (hM₀ : ∀ u, ‖u‖ = 1 → |f K u| ≤ M₀) (hεM₀ : ε * M₀ ≤ 1 / 4)
    (hM₁ : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |f K u - f K v| ≤ M₁ * ‖u - v‖)
    (hεM₁ : ε ^ 2 * M₁ ^ 2 ≤ 1 / 4) (φ : ℝ) :
    ContinuousOn (fun z : ℝ => rad (f K) ε (unitVec z φ)) (Set.Icc (-1 : ℝ) 1) := by
  have hc_uv : Continuous (fun z : ℝ => unitVec z φ) :=
    continuous_unitVec.comp (continuous_id.prodMk continuous_const)
  rw [Metric.continuousOn_iff]
  intro z hz δ hδ
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuous_iff.mp hc_uv z (δ / 6) (by linarith)
  refine ⟨η, hη_pos, fun z' hz' hdist => ?_⟩
  have hlip := rad_lip_sphere (f K) ε M₀ M₁ hε_pos hM₀ hεM₀ hM₁ hεM₁
    (norm_unitVec (z := z') (φ := φ) (abs_le.mpr hz'))
    (norm_unitVec (z := z) (φ := φ) (abs_le.mpr hz))
  have hd := hη z' hdist
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hd
  linarith

lemma continuousOn_outer_rad_integral {K ε M₀ M₁ : ℝ}
    (hε_pos : 0 < ε) (hM₀ : ∀ u, ‖u‖ = 1 → |f K u| ≤ M₀) (hεM₀ : ε * M₀ ≤ 1 / 4)
    (hM₁ : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |f K u - f K v| ≤ M₁ * ‖u - v‖)
    (hεM₁ : ε ^ 2 * M₁ ^ 2 ≤ 1 / 4) :
    ContinuousOn
      (fun z : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), (rad (f K) ε (unitVec z φ)) ^ 4 * z)
      (Set.Icc (-1 : ℝ) 1) := by
  have hEq : (fun z : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), (rad (f K) ε (unitVec z φ)) ^ 4 * z) =
      fun z : ℝ => ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), (rad (f K) ε (unitVec z φ)) ^ 4 * z := by
    ext z; exact intervalIntegral.integral_of_le (by linarith [Real.pi_pos])
  rw [hEq]
  refine MeasureTheory.continuousOn_of_dominated (bound := fun _ : ℝ => (6 : ℝ)) ?_ ?_ ?_ ?_
  · intro z hz
    have hc := continuous_rad_unitVec_phi hε_pos hM₀ hεM₀ hM₁ hεM₁ hz
    exact ((hc.pow 4).mul continuous_const).aestronglyMeasurable
  · intro z hz
    filter_upwards with φ
    obtain ⟨hr_lo, hr_hi⟩ := rad_bounds (f K) ε M₀ M₁ hε_pos hM₀ hεM₀ hM₁ hεM₁
      (norm_unitVec (z := z) (φ := φ) (abs_le.mpr hz))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ rad (f K) ε (unitVec z φ) ^ 4)]
    have hz_abs : |z| ≤ 1 := abs_le.mpr hz
    have hr4 : rad (f K) ε (unitVec z φ) ^ 4 ≤ (3 / 2 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by linarith) hr_hi 4
    nlinarith [abs_nonneg z]
  · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  · filter_upwards with φ
    have hc := continuousOn_rad_unitVec_z hε_pos hM₀ hεM₀ hM₁ hεM₁ φ
    exact (hc.pow 4).mul continuousOn_id

lemma momZ_eq_double_integral {K ε M₀ M₁ : ℝ}
    (hε_pos : 0 < ε) (hM₀ : ∀ u, ‖u‖ = 1 → |f K u| ≤ M₀) (hεM₀ : ε * M₀ ≤ 1 / 4)
    (hM₁ : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |f K u - f K v| ≤ M₁ * ‖u - v‖)
    (hεM₁ : ε ^ 2 * M₁ ^ 2 ≤ 1 / 4) :
    momZ K ε = (1 / 4 : ℝ) * ∫ z in (-1 : ℝ)..1,
      ∫ φ in (0 : ℝ)..(2 * Real.pi), (rad (f K) ε (unitVec z φ)) ^ 4 * z :=
  spherical_integral_z (body (f K) ε) (rad (f K) ε)
    (isClosed_body (f K) ε).measurableSet
    (body_sub_closedBall (f K) ε M₀ hε_pos hM₀ hεM₀)
    (fun _ hv => rad_bounds (f K) ε M₀ M₁ hε_pos hM₀ hεM₀ hM₁ hεM₁ hv)
    (fun _ hv _ hr => rad_mem_iff (f K) ε M₀ hε_pos hM₀ hεM₀ hv hr)

lemma rad_lip_K {K₁ K₂ ε M₀ M₁ M_K : ℝ}
    (hε_pos : 0 < ε)
    (hM₀_1 : ∀ u, ‖u‖ = 1 → |f K₁ u| ≤ M₀) (hM₀_2 : ∀ u, ‖u‖ = 1 → |f K₂ u| ≤ M₀)
    (hεM₀ : ε * M₀ ≤ 1 / 4)
    (hM₁_1 : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |f K₁ u - f K₁ v| ≤ M₁ * ‖u - v‖)
    (hM₁_2 : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |f K₂ u - f K₂ v| ≤ M₁ * ‖u - v‖)
    (hεM₁ : ε ^ 2 * M₁ ^ 2 ≤ 1 / 4)
    (hM_K : ∀ u, ‖u‖ = 1 → |f K₁ u - f K₂ u| ≤ M_K * |K₁ - K₂|) (hMK_nn : 0 ≤ M_K)
    {v : Space} (hv : ‖v‖ = 1) :
    |rad (f K₁) ε v - rad (f K₂) ε v| ≤ 3 * ε * M_K * |K₁ - K₂| := by
  have hone : ∀ (A B : ℝ), (∀ u, ‖u‖ = 1 → |f A u| ≤ M₀) → (∀ u, ‖u‖ = 1 → |f B u| ≤ M₀) →
      (∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |f A u - f A v| ≤ M₁ * ‖u - v‖) →
      (∀ u, ‖u‖ = 1 → |f A u - f B u| ≤ M_K * |A - B|) →
      rad (f A) ε v - rad (f B) ε v ≤ 3 * ε * M_K * |A - B| := by
    intro A B hMA hMB hM1A hdiff
    obtain ⟨hrA_lo, hrA_hi⟩ := rad_bounds (f A) ε M₀ M₁ hε_pos hMA hεM₀ hM1A hεM₁ hv
    set rA := rad (f A) ε v
    set α : ℝ := 1 + 2 * ε * M_K * |A - B|
    have hα_ge : 1 ≤ α := by
      have : 0 ≤ 2 * ε * M_K * |A - B| := by positivity
      linarith
    have hα_pos : 0 < α := by linarith
    have hrA_mem : rA • v ∈ body (f A) ε :=
      (rad_mem_iff (f A) ε M₀ hε_pos hMA hεM₀ hv (by linarith)).mpr le_rfl
    have hscaled_mem : (α⁻¹ * rA) • v ∈ body (f B) ε := by
      intro u hu
      have h1 : ⟪rA • v, u⟫ ≤ 1 + ε * f A u := hrA_mem u hu
      have h2 : f A u - f B u ≤ M_K * |A - B| := (abs_le.mp (hdiff u hu)).2
      have h3 : (1 / 2 : ℝ) ≤ 1 + ε * f B u := by nlinarith [(abs_le.mp (hMB u hu)).1]
      have h4 : 1 + ε * f A u ≤ α * (1 + ε * f B u) := by
        have hnn : 0 ≤ ε * M_K * |A - B| := by positivity
        have hmul : ε * M_K * |A - B| ≤ 2 * ε * M_K * |A - B| * (1 + ε * f B u) := by nlinarith
        have hsub_le : ε * f A u - ε * f B u ≤ ε * M_K * |A - B| := by nlinarith
        unfold α; linarith
      rw [← smul_smul, inner_smul_left]
      simp only [starRingEnd_apply, star_trivial]
      rw [inv_mul_le_iff₀ hα_pos]
      exact le_trans h1 h4
    have hle : α⁻¹ * rA ≤ rad (f B) ε v :=
      (rad_mem_iff (f B) ε M₀ hε_pos hMB hεM₀ hv (by positivity)).mp hscaled_mem
    have hsub : 1 - α⁻¹ ≤ α - 1 := by
      have : 0 ≤ (α - 1) ^ 2 / α := by positivity
      have hEq : (α - 1) - (1 - α⁻¹) = (α - 1) ^ 2 / α := by
        field_simp [ne_of_gt hα_pos]
      linarith
    have h1 : rA - rad (f B) ε v ≤ (1 - α⁻¹) * rA := by linarith
    have h2 : (1 - α⁻¹) * rA ≤ (α - 1) * (3 / 2) := by
      have hnn : 0 ≤ 1 - α⁻¹ := by
        have : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα_ge
        linarith
      nlinarith
    have h3 : (α - 1) * (3 / 2) = 3 * ε * M_K * |A - B| := by unfold α; ring
    linarith
  rw [abs_le]
  refine ⟨?_, hone K₁ K₂ hM₀_1 hM₀_2 hM₁_1 hM_K⟩
  have hsymm : ∀ u, ‖u‖ = 1 → |f K₂ u - f K₁ u| ≤ M_K * |K₂ - K₁| := by
    intro u hu; rw [abs_sub_comm (f K₂ u), abs_sub_comm K₂ K₁]; exact hM_K u hu
  have := hone K₂ K₁ hM₀_2 hM₀_1 hM₁_2 hsymm
  rw [abs_sub_comm K₂ K₁] at this
  linarith

lemma momZ_asymptotic_pt {K ε M₀ M₁ : ℝ}
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    (hM₀ : ∀ u, ‖u‖ = 1 → |f K u| ≤ M₀) (hεM₀ : ε * M₀ ≤ 1 / 4)
    (hM₁ : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |f K u - f K v| ≤ M₁ * ‖u - v‖)
    (hεM₁ : ε ^ 2 * M₁ ^ 2 ≤ 1 / 4) {z φ : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    |(1 / 4 : ℝ) * ((rad (f K) ε (unitVec z φ)) ^ 4 * z) -
      ((1 / 4 : ℝ) * z + ε * (f K (unitVec z φ) * z))| ≤
      (M₁ ^ 2 + 3 * (M₀ + M₁ ^ 2) ^ 2) * ε ^ 2 := by
  set C_pt : ℝ := M₁ ^ 2 + 3 * (M₀ + M₁ ^ 2) ^ 2
  have hC_nn : 0 ≤ C_pt := by positivity
  have hz_abs : |z| ≤ 1 := abs_le.mpr hz
  have hu : ‖unitVec z φ‖ = 1 := norm_unitVec hz_abs
  obtain ⟨hlo, hhi⟩ := rad_sandwich (f K) ε M₀ M₁ hε_pos hM₀ hεM₀ hM₁ hεM₁ hu
  set r := rad (f K) ε (unitVec z φ)
  set fv := f K (unitVec z φ)
  set δ := r - (1 + ε * fv)
  set x := ε * fv + δ
  have hfv_le : |fv| ≤ M₀ := hM₀ (unitVec z φ) hu
  have hδ_le : |δ| ≤ M₁ ^ 2 * ε ^ 2 := by
    rw [abs_le]; exact ⟨by linarith, by linarith [sq_nonneg M₁, sq_nonneg ε]⟩
  have hx_le1 : |x| ≤ (M₀ + M₁ ^ 2) * ε := by
    have h1 : |x| ≤ |ε * fv| + |δ| := abs_add_le _ _
    have h2 : |ε * fv| ≤ M₀ * ε := by
      rw [abs_mul, abs_of_pos hε_pos]; nlinarith
    nlinarith [sq_nonneg M₁]
  have hx_le_half : |x| ≤ 1 / 2 := by
    have h1 : |x| ≤ |ε * fv| + |δ| := abs_add_le _ _
    have h2 : |ε * fv| ≤ 1 / 4 := by rw [abs_mul, abs_of_pos hε_pos]; nlinarith
    linarith
  have hpoly : (1 / 4 : ℝ) * r ^ 4 - (1 / 4 + ε * fv) =
      δ + (1 / 4 : ℝ) * (6 * x ^ 2 + 4 * x ^ 3 + x ^ 4) := by
    have hr_eq : r = 1 + x := by dsimp only [x, δ]; ring
    have hfv_eq : ε * fv = x - δ := by dsimp only [x]; ring
    rw [hr_eq, hfv_eq]; ring
  have hdiff_eq : (1 / 4 : ℝ) * (r ^ 4 * z) - ((1 / 4 : ℝ) * z + ε * (fv * z)) =
      ((1 / 4 : ℝ) * r ^ 4 - (1 / 4 + ε * fv)) * z := by ring
  rw [hdiff_eq, abs_mul, hpoly]
  have hrem : |δ + (1 / 4 : ℝ) * (6 * x ^ 2 + 4 * x ^ 3 + x ^ 4)| ≤ C_pt * ε ^ 2 := by
    have htri : |δ + (1 / 4 : ℝ) * (6 * x ^ 2 + 4 * x ^ 3 + x ^ 4)| ≤
        |δ| + (1 / 4 : ℝ) * (6 * x ^ 2 + 4 * |x| ^ 3 + x ^ 4) := by
      have h1 := abs_add_le δ ((1 / 4 : ℝ) * (6 * x ^ 2 + 4 * x ^ 3 + x ^ 4))
      have h2 : |(1 / 4 : ℝ) * (6 * x ^ 2 + 4 * x ^ 3 + x ^ 4)| ≤
          (1 / 4 : ℝ) * (6 * x ^ 2 + 4 * |x| ^ 3 + x ^ 4) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        have ha := abs_add_le (6 * x ^ 2 + 4 * x ^ 3) (x ^ 4)
        have hb := abs_add_le (6 * x ^ 2) (4 * x ^ 3)
        have hc1 : |6 * x ^ 2| = 6 * x ^ 2 := abs_of_nonneg (by positivity)
        have hc2 : |4 * x ^ 3| = 4 * |x| ^ 3 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
        have hc3 : |x ^ 4| = x ^ 4 := abs_of_nonneg (by positivity)
        linarith
      linarith
    have hx2 : x ^ 2 ≤ (M₀ + M₁ ^ 2) ^ 2 * ε ^ 2 := by
      have : |x| ^ 2 ≤ ((M₀ + M₁ ^ 2) * ε) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg x) hx_le1 2
      rw [sq_abs] at this; linarith
    have hx3 : |x| ^ 3 ≤ x ^ 2 := by
      have : |x| ^ 3 = |x| ^ 2 * |x| := by ring
      rw [this, sq_abs]; nlinarith [sq_nonneg x]
    have hx4 : x ^ 4 ≤ x ^ 2 := by
      have : x ^ 2 ≤ 1 := by
        have : |x| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx_le_half 2
        rw [sq_abs] at this; linarith
      nlinarith [sq_nonneg x]
    unfold C_pt
    linarith [sq_nonneg x]
  calc |δ + (1 / 4 : ℝ) * (6 * x ^ 2 + 4 * x ^ 3 + x ^ 4)| * |z|
      ≤ C_pt * ε ^ 2 * 1 := mul_le_mul hrem hz_abs (abs_nonneg z) (by positivity)
    _ = C_pt * ε ^ 2 := mul_one _

lemma continuous_f_unitVec_phi (K z : ℝ) :
    Continuous (fun φ : ℝ => f K (unitVec z φ)) :=
  (contDiff_f_fixed K).continuous.comp
    (continuous_unitVec.comp (continuous_const.prodMk continuous_id))

lemma continuous_f_unitVec_z (K φ : ℝ) :
    Continuous (fun z : ℝ => f K (unitVec z φ)) :=
  (contDiff_f_fixed K).continuous.comp
    (continuous_unitVec.comp (continuous_id.prodMk continuous_const))

lemma continuousOn_outer_f_integral {K ε M₀ : ℝ}
    (hε_pos : 0 < ε) (hM₀ : ∀ u, ‖u‖ = 1 → |f K u| ≤ M₀) :
    ContinuousOn
      (fun z : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), ((1 / 4 : ℝ) * z + ε * (f K (unitVec z φ) * z)))
      (Set.Icc (-1 : ℝ) 1) := by
  have hEq : (fun z : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), ((1 / 4 : ℝ) * z + ε * (f K (unitVec z φ) * z))) =
      fun z : ℝ => ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), ((1 / 4 : ℝ) * z + ε * (f K (unitVec z φ) * z)) := by
    ext z; exact intervalIntegral.integral_of_le (by linarith [Real.pi_pos])
  rw [hEq]
  refine MeasureTheory.continuousOn_of_dominated
    (bound := fun _ : ℝ => (1 : ℝ) + ε * M₀) ?_ ?_ ?_ ?_
  · intro z _
    have hc := continuous_f_unitVec_phi K z
    exact (continuous_const.add (continuous_const.mul (hc.mul continuous_const))).aestronglyMeasurable
  · intro z hz
    filter_upwards with φ
    have hfv := hM₀ (unitVec z φ) (norm_unitVec (z := z) (φ := φ) (abs_le.mpr hz))
    have hz_abs : |z| ≤ 1 := abs_le.mpr hz
    rw [Real.norm_eq_abs]
    have h1 := abs_add_le ((1 / 4 : ℝ) * z) (ε * (f K (unitVec z φ) * z))
    have h2 : |(1 / 4 : ℝ) * z| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith
    have h3 : |ε * (f K (unitVec z φ) * z)| ≤ ε * M₀ := by
      rw [abs_mul, abs_mul, abs_of_pos hε_pos]
      have : |f K (unitVec z φ)| * |z| ≤ M₀ * 1 :=
        mul_le_mul hfv hz_abs (abs_nonneg z) (le_trans (abs_nonneg _) hfv)
      nlinarith
    linarith
  · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  · filter_upwards with φ
    have hc := continuous_f_unitVec_z K φ
    exact ((continuous_const.mul continuous_id).add
      (continuous_const.mul (hc.mul continuous_id))).continuousOn

lemma momZ_asymptotic_rhs {K ε M₀ : ℝ}
    (hM₀ : ∀ u, ‖u‖ = 1 → |f K u| ≤ M₀) :
    (∫ z in (-1 : ℝ)..1,
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ((1 / 4 : ℝ) * z + ε * (f K (unitVec z φ) * z))) = ε * J0 K := by
  have hinner : ∀ z ∈ Set.uIcc (-1 : ℝ) 1,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ((1 / 4 : ℝ) * z + ε * (f K (unitVec z φ) * z))) =
        (Real.pi / 2) * z + ε * ∫ φ in (0 : ℝ)..(2 * Real.pi), f K (unitVec z φ) * z := by
    intro z _
    have hc : Continuous (fun φ : ℝ => f K (unitVec z φ) * z) :=
      (continuous_f_unitVec_phi K z).mul continuous_const
    have hi1 : IntervalIntegrable (fun _ : ℝ => (1 / 4 : ℝ) * z) volume 0 (2 * Real.pi) :=
      continuous_const.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun φ : ℝ => ε * (f K (unitVec z φ) * z)) volume 0 (2 * Real.pi) :=
      (hc.const_mul ε).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_congr hinner]
  have hJ0_cont : ContinuousOn (fun z : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), f K (unitVec z φ) * z)
      (Set.Icc (-1 : ℝ) 1) := by
    have hEq : (fun z : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), f K (unitVec z φ) * z) =
        fun z : ℝ => ∫ φ in Set.Ioc (0 : ℝ) (2 * Real.pi), f K (unitVec z φ) * z := by
      ext z; exact intervalIntegral.integral_of_le (by linarith [Real.pi_pos])
    rw [hEq]
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ : ℝ => M₀) ?_ ?_ ?_ ?_
    · intro z _
      exact ((continuous_f_unitVec_phi K z).mul continuous_const).aestronglyMeasurable
    · intro z hz
      filter_upwards with φ
      rw [Real.norm_eq_abs, abs_mul]
      have hfv := hM₀ (unitVec z φ) (norm_unitVec (z := z) (φ := φ) (abs_le.mpr hz))
      have hz_abs : |z| ≤ 1 := abs_le.mpr hz
      have hM0_nn : 0 ≤ M₀ := le_trans (abs_nonneg _) hfv
      calc |f K (unitVec z φ)| * |z| ≤ M₀ * 1 := mul_le_mul hfv hz_abs (abs_nonneg z) hM0_nn
        _ = M₀ := mul_one _
    · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    · filter_upwards with φ
      exact ((continuous_f_unitVec_z K φ).mul continuous_id).continuousOn
  have hi1 : IntervalIntegrable (fun z : ℝ => (Real.pi / 2) * z) volume (-1) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun z : ℝ => ε * ∫ φ in (0 : ℝ)..(2 * Real.pi), f K (unitVec z φ) * z)
      volume (-1) 1 :=
    (continuousOn_const.mul hJ0_cont).intervalIntegrable_of_Icc (by norm_num)
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hz0 : ∫ z in (-1 : ℝ)..1, z = 0 := by rw [integral_id]; norm_num
  rw [hz0, mul_zero, zero_add]
  rfl

lemma momZ_asymptotic {K ε M₀ M₁ : ℝ}
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    (hM₀ : ∀ u, ‖u‖ = 1 → |f K u| ≤ M₀) (hεM₀ : ε * M₀ ≤ 1 / 4)
    (hM₁ : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |f K u - f K v| ≤ M₁ * ‖u - v‖)
    (hεM₁ : ε ^ 2 * M₁ ^ 2 ≤ 1 / 4) :
    |momZ K ε - ε * J0 K| ≤ 4 * Real.pi * (M₁ ^ 2 + 3 * (M₀ + M₁ ^ 2) ^ 2) * ε ^ 2 := by
  set C_pt : ℝ := M₁ ^ 2 + 3 * (M₀ + M₁ ^ 2) ^ 2
  rw [momZ_eq_double_integral hε_pos hM₀ hεM₀ hM₁ hεM₁]
  have hinner_int_r : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      IntervalIntegrable (fun φ => (1 / 4 : ℝ) * ((rad (f K) ε (unitVec z φ)) ^ 4 * z))
        volume 0 (2 * Real.pi) := by
    intro z hz
    have hc := continuous_rad_unitVec_phi hε_pos hM₀ hεM₀ hM₁ hεM₁ hz
    exact (continuous_const.mul ((hc.pow 4).mul continuous_const)).intervalIntegrable _ _
  have hinner_int_f : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      IntervalIntegrable (fun φ => (1 / 4 : ℝ) * z + ε * (f K (unitVec z φ) * z))
        volume 0 (2 * Real.pi) := by
    intro z _
    have hc := continuous_f_unitVec_phi K z
    exact (continuous_const.add (continuous_const.mul (hc.mul continuous_const))).intervalIntegrable _ _
  have houter_cont_r : ContinuousOn
      (fun z : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), (1 / 4 : ℝ) * ((rad (f K) ε (unitVec z φ)) ^ 4 * z))
      (Set.Icc (-1 : ℝ) 1) := by
    have hEq : (fun z : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), (1 / 4 : ℝ) * ((rad (f K) ε (unitVec z φ)) ^ 4 * z)) =
        fun z : ℝ => (1 / 4 : ℝ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), (rad (f K) ε (unitVec z φ)) ^ 4 * z := by
      ext z; rw [intervalIntegral.integral_const_mul]
    rw [hEq]
    exact continuousOn_const.mul (continuousOn_outer_rad_integral hε_pos hM₀ hεM₀ hM₁ hεM₁)
  have houter_cont_f := continuousOn_outer_f_integral hε_pos hM₀
  have hrhs_eq := momZ_asymptotic_rhs (ε := ε) hM₀
  have hlhs_eq : (1 / 4 : ℝ) * ∫ z in (-1 : ℝ)..1,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), (rad (f K) ε (unitVec z φ)) ^ 4 * z =
      ∫ z in (-1 : ℝ)..1,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), (1 / 4 : ℝ) * ((rad (f K) ε (unitVec z φ)) ^ 4 * z) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun z _ => ?_)
    rw [intervalIntegral.integral_const_mul]
  rw [hlhs_eq, ← hrhs_eq,
    ← intervalIntegral.integral_sub (houter_cont_r.intervalIntegrable_of_Icc (by norm_num))
      (houter_cont_f.intervalIntegrable_of_Icc (by norm_num)),
    ← Real.norm_eq_abs]
  have hbound_outer : ∀ z ∈ Set.uIoc (-1 : ℝ) 1,
      ‖(∫ φ in (0 : ℝ)..(2 * Real.pi), (1 / 4 : ℝ) * ((rad (f K) ε (unitVec z φ)) ^ 4 * z)) -
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ((1 / 4 : ℝ) * z + ε * (f K (unitVec z φ) * z))‖ ≤
        2 * Real.pi * (C_pt * ε ^ 2) := by
    intro z hz
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
    have hzIcc : z ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_of_lt hz.1, hz.2⟩
    rw [← intervalIntegral.integral_sub (hinner_int_r z hzIcc) (hinner_int_f z hzIcc)]
    calc ‖∫ φ in (0 : ℝ)..(2 * Real.pi),
            ((1 / 4 : ℝ) * ((rad (f K) ε (unitVec z φ)) ^ 4 * z) -
              ((1 / 4 : ℝ) * z + ε * (f K (unitVec z φ) * z)))‖
        ≤ C_pt * ε ^ 2 * |(2 * Real.pi) - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (fun φ _ => by
            rw [Real.norm_eq_abs]
            exact momZ_asymptotic_pt hε_pos hε_le1 hM₀ hεM₀ hM₁ hεM₁ hzIcc)
      _ = 2 * Real.pi * (C_pt * ε ^ 2) := by
          rw [sub_zero, abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)]; ring
  have hfinal := intervalIntegral.norm_integral_le_of_norm_le_const hbound_outer
  have hlen : |(1 : ℝ) - (-1)| = 2 := by norm_num
  rw [hlen] at hfinal
  linarith

lemma momZ_continuousOn {ε M₀ M₁ M_K : ℝ}
    (hε_pos : 0 < ε) (hMK_nn : 0 ≤ M_K)
    (hM₀ : ∀ K ∈ Set.Icc (-9 : ℝ) 0, ∀ u, ‖u‖ = 1 → |f K u| ≤ M₀) (hεM₀ : ε * M₀ ≤ 1 / 4)
    (hM₁ : ∀ K ∈ Set.Icc (-9 : ℝ) 0, ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |f K u - f K v| ≤ M₁ * ‖u - v‖)
    (hεM₁ : ε ^ 2 * M₁ ^ 2 ≤ 1 / 4)
    (hM_K : ∀ K₁ ∈ Set.Icc (-9 : ℝ) 0, ∀ K₂ ∈ Set.Icc (-9 : ℝ) 0, ∀ u, ‖u‖ = 1 →
      |f K₁ u - f K₂ u| ≤ M_K * |K₁ - K₂|) :
    ContinuousOn (fun K : ℝ => momZ K ε) (Set.Icc (-9 : ℝ) 0) := by
  -- Prove uniform Lipschitz bound |momZ K₁ ε - momZ K₂ ε| ≤ L * |K₁ - K₂|
  have hlip : ∀ K₁ ∈ Set.Icc (-9 : ℝ) 0, ∀ K₂ ∈ Set.Icc (-9 : ℝ) 0,
      |momZ K₁ ε - momZ K₂ ε| ≤ (42 * Real.pi * ε * M_K) * |K₁ - K₂| := by
    intro K₁ hK₁ K₂ hK₂
    rw [momZ_eq_double_integral hε_pos (hM₀ K₁ hK₁) hεM₀ (hM₁ K₁ hK₁) hεM₁,
      momZ_eq_double_integral hε_pos (hM₀ K₂ hK₂) hεM₀ (hM₁ K₂ hK₂) hεM₁]
    have hint_in : ∀ (K : ℝ) (hK : K ∈ Set.Icc (-9 : ℝ) 0) (z : ℝ), z ∈ Set.Icc (-1 : ℝ) 1 →
        IntervalIntegrable (fun φ => (rad (f K) ε (unitVec z φ)) ^ 4 * z) volume 0 (2 * Real.pi) := by
      intro K hK z hz
      have hc := continuous_rad_unitVec_phi hε_pos (hM₀ K hK) hεM₀ (hM₁ K hK) hεM₁ hz
      exact ((hc.pow 4).mul continuous_const).intervalIntegrable _ _
    have hcont_out1 := continuousOn_outer_rad_integral hε_pos (hM₀ K₁ hK₁) hεM₀ (hM₁ K₁ hK₁) hεM₁
    have hcont_out2 := continuousOn_outer_rad_integral hε_pos (hM₀ K₂ hK₂) hεM₀ (hM₁ K₂ hK₂) hεM₁
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      ← intervalIntegral.integral_sub (hcont_out1.intervalIntegrable_of_Icc (by norm_num))
        (hcont_out2.intervalIntegrable_of_Icc (by norm_num)),
      ← Real.norm_eq_abs]
    have hbound : ∀ z ∈ Set.uIoc (-1 : ℝ) 1,
        ‖(∫ φ in (0 : ℝ)..(2 * Real.pi), (rad (f K₁) ε (unitVec z φ)) ^ 4 * z) -
          ∫ φ in (0 : ℝ)..(2 * Real.pi), (rad (f K₂) ε (unitVec z φ)) ^ 4 * z‖ ≤
          2 * Real.pi * (42 * ε * M_K * |K₁ - K₂|) := by
      intro z hz
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
      have hzIcc : z ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_of_lt hz.1, hz.2⟩
      rw [← intervalIntegral.integral_sub (hint_in K₁ hK₁ z hzIcc) (hint_in K₂ hK₂ z hzIcc)]
      calc ‖∫ φ in (0 : ℝ)..(2 * Real.pi),
              ((rad (f K₁) ε (unitVec z φ)) ^ 4 * z - (rad (f K₂) ε (unitVec z φ)) ^ 4 * z)‖
          ≤ 42 * ε * M_K * |K₁ - K₂| * |(2 * Real.pi) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const (fun φ _ => by
              rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
              have hu := norm_unitVec (z := z) (φ := φ) (abs_le.mpr hzIcc)
              obtain ⟨hr1_lo, hr1_hi⟩ := rad_bounds (f K₁) ε M₀ M₁ hε_pos (hM₀ K₁ hK₁) hεM₀ (hM₁ K₁ hK₁) hεM₁ hu
              obtain ⟨hr2_lo, hr2_hi⟩ := rad_bounds (f K₂) ε M₀ M₁ hε_pos (hM₀ K₂ hK₂) hεM₀ (hM₁ K₂ hK₂) hεM₁ hu
              have hrlip := rad_lip_K hε_pos (hM₀ K₁ hK₁) (hM₀ K₂ hK₂) hεM₀ (hM₁ K₁ hK₁) (hM₁ K₂ hK₂)
                hεM₁ (hM_K K₁ hK₁ K₂ hK₂) hMK_nn hu
              set r1 := rad (f K₁) ε (unitVec z φ)
              set r2 := rad (f K₂) ε (unitVec z φ)
              have hfact : r1 ^ 4 - r2 ^ 4 = (r1 - r2) * ((r1 + r2) * (r1 ^ 2 + r2 ^ 2)) := by ring
              rw [hfact, abs_mul]
              have hr1_nn : 0 ≤ r1 := by linarith
              have hr2_nn : 0 ≤ r2 := by linarith
              have hpos_f : 0 ≤ (r1 + r2) * (r1 ^ 2 + r2 ^ 2) := by positivity
              have hsum_le : r1 + r2 ≤ 3 := by linarith
              have hsq_le : r1 ^ 2 + r2 ^ 2 ≤ 9 / 2 := by nlinarith
              have hf_le : (r1 + r2) * (r1 ^ 2 + r2 ^ 2) ≤ 14 := by nlinarith
              rw [abs_of_nonneg hpos_f]
              have hprod : |r1 - r2| * ((r1 + r2) * (r1 ^ 2 + r2 ^ 2)) ≤ 42 * ε * M_K * |K₁ - K₂| := by
                have hmul := mul_le_mul hrlip hf_le hpos_f (by positivity)
                linarith
              have hz_abs : |z| ≤ 1 := abs_le.mpr hzIcc
              calc |r1 - r2| * ((r1 + r2) * (r1 ^ 2 + r2 ^ 2)) * |z|
                  ≤ 42 * ε * M_K * |K₁ - K₂| * 1 := mul_le_mul hprod hz_abs (abs_nonneg z) (by positivity)
                _ = 42 * ε * M_K * |K₁ - K₂| := mul_one _)
        _ = 2 * Real.pi * (42 * ε * M_K * |K₁ - K₂|) := by
            rw [sub_zero, abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)]; ring
    have hfin := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    have hlen : |(1 : ℝ) - (-1)| = 2 := by norm_num
    rw [hlen] at hfin
    nlinarith [Real.pi_pos]
  rw [Metric.continuousOn_iff]
  intro K hK δ hδ
  set L : ℝ := 42 * Real.pi * ε * M_K + 1
  have hL_pos : 0 < L := by positivity
  refine ⟨δ / L, div_pos hδ hL_pos, ?_⟩
  intro K' hK' hdist
  rw [Real.dist_eq] at hdist ⊢
  have h1 := hlip K' hK' K hK
  have h2 : (42 * Real.pi * ε * M_K) * |K' - K| ≤ L * |K' - K| := by
    have : 42 * Real.pi * ε * M_K ≤ L := by unfold L; linarith
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have h3 : L * |K' - K| < δ := by
    rwa [lt_div_iff₀' hL_pos] at hdist
  linarith

lemma centroid_eq_zero_of_momZ_eq_zero {K ε M₀ : ℝ}
    (hε_pos : 0 < ε) (hM₀ : ∀ u, ‖u‖ = 1 → |f K u| ≤ M₀) (hεM₀ : ε * M₀ ≤ 1 / 4)
    (hmom : momZ K ε = 0) :
    OMA.S_mo_294342.centroid (body (f K) ε) = 0 := by
  unfold OMA.S_mo_294342.centroid
  set Kset : Set Space := body (f K) ε
  have hK_comp : IsCompact Kset := isCompact_body (f K) ε M₀ hε_pos hM₀ hεM₀
  have hInt : IntegrableOn (fun x : Space => x) Kset volume :=
    continuousOn_id.integrableOn_compact hK_comp
  have hK_rot : rot120 ⁻¹' Kset = Kset := by
    ext x
    simp only [Set.mem_preimage, Kset, body, Set.mem_ofPred_eq]
    constructor
    · intro h u hu
      have h1 := h (rot120 u) (by rw [rot120.norm_map]; exact hu)
      rwa [rot120.inner_map_map, f_rot120] at h1
    · intro h u hu
      have h1 := h (rot120.symm u) (by rw [rot120.symm.norm_map]; exact hu)
      have h2 : ⟪rot120 x, u⟫ = ⟪x, rot120.symm u⟫ := by
        simpa using rot120.inner_map_map x (rot120.symm u)
      have h3 : f K (rot120.symm u) = f K u := by
        simpa using (f_rot120 K (rot120.symm u)).symm
      rw [h2, ← h3]; exact h1
  set I : Space := ∫ x in Kset, x ∂volume
  have hrot_I : rot120 I = I := by
    calc rot120 I
        = rot120.toContinuousLinearEquiv.toContinuousLinearMap (∫ x in Kset, x ∂volume) := rfl
      _ = ∫ x in Kset, rot120 x ∂volume :=
          (rot120.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hInt).symm
      _ = ∫ x in rot120 ⁻¹' Kset, rot120 x ∂volume := by rw [hK_rot]
      _ = ∫ y in Kset, y ∂volume :=
          rot120.measurePreserving.setIntegral_preimage_emb
            rot120.toHomeomorph.measurableEmbedding (fun y => y) Kset
  obtain ⟨hI0, hI1⟩ := rot120_fixed_xy hrot_I
  have hI2 : I 2 = 0 := by
    calc I 2 = (EuclideanSpace.proj (𝕜 := ℝ) 2) (∫ x in Kset, x ∂volume) := rfl
      _ = ∫ x in Kset, x 2 ∂volume :=
          ((EuclideanSpace.proj (𝕜 := ℝ) 2).integral_comp_comm hInt).symm
      _ = momZ K ε := rfl
      _ = 0 := hmom
  have hI_zero : I = 0 := space_ext hI0 hI1 hI2
  rw [hI_zero, smul_zero]

/-! ### Section 6: Final assembly -/

theorem main_proof : ∃ (K : Set Space) (w : ℝ), IsCompact K ∧ Convex ℝ K ∧
    (interior K).Nonempty ∧ 0 < w ∧
    (∀ u : Space, ‖u‖ = 1 → OMA.S_mo_294342.width K u = w) ∧
    let c := OMA.S_mo_294342.centroid K
    let radius := fun x => dist x c
    (OMA.S_mo_294342.equilibria K c).Finite ∧
    (∃! x, x ∈ OMA.S_mo_294342.equilibria K c ∧ IsLocalMinOn radius (frontier K) x) ∧
    (∃! x, x ∈ OMA.S_mo_294342.equilibria K c ∧ IsLocalMaxOn radius (frontier K) x) := by
  obtain ⟨M₀, M₁, M₂, M_K, hM₀_pos, hM₁_pos, hM₂_pos, hMK_pos, hM₀, hM₁, hM₂, hM_K⟩ :=
    exists_uniform_bounds
  set C_err : ℝ := 4 * Real.pi * (M₁ ^ 2 + 3 * (M₀ + M₁ ^ 2) ^ 2) + 1
  have hCerr_pos : 0 < C_err := by
    have hpi := Real.pi_pos
    positivity
  have hJ0_pos : 0 < J0 0 := J0_zero_pos
  have hJm9_pos : 0 < -J0 (-9) := neg_pos.mpr J0_neg9_neg
  set ε : ℝ := min (min (min (1 / 2) (1 / (4 * M₀))) (min (1 / (4 * M₂)) (1 / (2 * M₁))))
    (min (J0 0 / (2 * C_err)) ((-J0 (-9)) / (2 * C_err)))
  have hε_pos : 0 < ε := by
    apply lt_min
    · apply lt_min
      · exact lt_min (by norm_num) (by positivity)
      · exact lt_min (by positivity) (by positivity)
    · exact lt_min (by positivity) (by positivity)
  have hε_le1 : ε ≤ 1 := by
    have : ε ≤ 1 / 2 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    linarith
  have hεM₀ : ε * M₀ ≤ 1 / 4 := by
    have h1 : ε ≤ 1 / (4 * M₀) :=
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hM₀_pos)
    have h3 : 1 / (4 * M₀) * M₀ = 1 / 4 := by field_simp [ne_of_gt hM₀_pos]
    linarith
  have hεM₂ : ε * M₂ ≤ 1 / 4 := by
    have h1 : ε ≤ 1 / (4 * M₂) :=
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hM₂_pos)
    have h3 : 1 / (4 * M₂) * M₂ = 1 / 4 := by field_simp [ne_of_gt hM₂_pos]
    linarith
  have hεM₁ : ε ^ 2 * M₁ ^ 2 ≤ 1 / 4 := by
    have h1 : ε ≤ 1 / (2 * M₁) :=
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have h2 : ε * M₁ ≤ 1 / 2 := by
      have h3 := mul_le_mul_of_nonneg_right h1 (le_of_lt hM₁_pos)
      have h4 : 1 / (2 * M₁) * M₁ = 1 / 2 := by field_simp [ne_of_gt hM₁_pos]
      linarith
    nlinarith [mul_nonneg (le_of_lt hε_pos) (le_of_lt hM₁_pos)]
  have hε_J0 : C_err * ε < J0 0 := by
    have h1 : ε ≤ J0 0 / (2 * C_err) := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hCerr_pos)
    have h3 : C_err * (J0 0 / (2 * C_err)) = J0 0 / 2 := by field_simp [ne_of_gt hCerr_pos]
    linarith
  have hε_Jm9 : C_err * ε < -J0 (-9) := by
    have h1 : ε ≤ (-J0 (-9)) / (2 * C_err) := le_trans (min_le_right _ _) (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hCerr_pos)
    have h3 : C_err * ((-J0 (-9)) / (2 * C_err)) = (-J0 (-9)) / 2 := by field_simp [ne_of_gt hCerr_pos]
    linarith
  have hmom0_pos : 0 < momZ 0 ε := by
    have hmem0 : (0 : ℝ) ∈ Set.Icc (-9 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
    have hasym := momZ_asymptotic hε_pos hε_le1 (hM₀ 0 hmem0) hεM₀ (hM₁ 0 hmem0) hεM₁
    have hlo := (abs_le.mp hasym).1
    have hlt : 4 * Real.pi * (M₁ ^ 2 + 3 * (M₀ + M₁ ^ 2) ^ 2) * ε ^ 2 < ε * J0 0 := by
      have h1 : 4 * Real.pi * (M₁ ^ 2 + 3 * (M₀ + M₁ ^ 2) ^ 2) ≤ C_err := by unfold C_err; linarith
      have h2 : 4 * Real.pi * (M₁ ^ 2 + 3 * (M₀ + M₁ ^ 2) ^ 2) * ε ^ 2 ≤ C_err * ε * ε := by
        nlinarith [sq_nonneg ε]
      have h3 : C_err * ε * ε < J0 0 * ε := mul_lt_mul_of_pos_right hε_J0 hε_pos
      linarith
    linarith
  have hmom9_neg : momZ (-9) ε < 0 := by
    have hmem9 : (-9 : ℝ) ∈ Set.Icc (-9 : ℝ) 0 := ⟨le_rfl, by norm_num⟩
    have hasym := momZ_asymptotic hε_pos hε_le1 (hM₀ (-9) hmem9) hεM₀ (hM₁ (-9) hmem9) hεM₁
    have hhi := (abs_le.mp hasym).2
    have hlt : 4 * Real.pi * (M₁ ^ 2 + 3 * (M₀ + M₁ ^ 2) ^ 2) * ε ^ 2 < ε * (-J0 (-9)) := by
      have h1 : 4 * Real.pi * (M₁ ^ 2 + 3 * (M₀ + M₁ ^ 2) ^ 2) ≤ C_err := by unfold C_err; linarith
      have h2 : 4 * Real.pi * (M₁ ^ 2 + 3 * (M₀ + M₁ ^ 2) ^ 2) * ε ^ 2 ≤ C_err * ε * ε := by
        nlinarith [sq_nonneg ε]
      have h3 : C_err * ε * ε < (-J0 (-9)) * ε := mul_lt_mul_of_pos_right hε_Jm9 hε_pos
      linarith
    linarith
  have hcont_mom := momZ_continuousOn hε_pos (le_of_lt hMK_pos) hM₀ hεM₀ hM₁ hεM₁ hM_K
  have h0_mem : (0 : ℝ) ∈ Set.Icc (momZ (-9) ε) (momZ 0 ε) := ⟨le_of_lt hmom9_neg, le_of_lt hmom0_pos⟩
  obtain ⟨Kstar, hKstar_mem, hKstar_zero⟩ :=
    intermediate_value_Icc (by norm_num : (-9 : ℝ) ≤ 0) hcont_mom h0_mem
  refine ⟨body (f Kstar) ε, 2,
    isCompact_body (f Kstar) ε M₀ hε_pos (hM₀ Kstar hKstar_mem) hεM₀,
    convex_body (f Kstar) ε,
    ⟨0, zero_mem_interior_body (f Kstar) ε M₀ hε_pos (hM₀ Kstar hKstar_mem) hεM₀⟩,
    by norm_num,
    fun u hu => width_body (f Kstar) (F Kstar) (gradF Kstar) ε M₂ hε_pos (f_neg Kstar)
      (fun v hv => F_unit Kstar hv) (fun v hv => inner_gradF_self Kstar hv)
      (hM₂ Kstar hKstar_mem) hεM₂ hu,
    ?_⟩
  have hcent : OMA.S_mo_294342.centroid (body (f Kstar) ε) = 0 :=
    centroid_eq_zero_of_momZ_eq_zero hε_pos (hM₀ Kstar hKstar_mem) hεM₀ hKstar_zero
  dsimp only
  rw [hcent]
  exact body_equilibria_extrema (f Kstar) (F Kstar) (gradF Kstar) ε M₀ M₂ hε_pos
    (f_neg Kstar) (by rw [f_north]; exact hPoly_one_pos)
    (hM₀ Kstar hKstar_mem) hεM₀
    (fun v hv => F_unit Kstar hv) (fun ht v => F_smul_pos Kstar ht v)
    (fun v hv => hasFDerivAt_F_gradF Kstar hv)
    (fun v hv => inner_gradF_self Kstar hv)
    (fun v hv => gradF_eq_smul_iff Kstar hv)
    (continuousOn_gradF_sphere Kstar)
    (hM₂ Kstar hKstar_mem) hεM₂

end MO294342Proof

theorem OMA.solution : type_of% @OMA.S_mo_294342.main := MO294342Proof.main_proof
