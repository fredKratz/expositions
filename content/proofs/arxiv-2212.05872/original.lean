-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2212_05872
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic

namespace OMA_2212_05872_Proof

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval Laplacian

noncomputable section

/-! ### Part 1: 1D smooth domain and transverse eigenfunction with m = 1 -/

abbrev Space1 := OMA.S_arxiv_2212_05872.Space 1

def coord0 : Space1 ≃ₗᵢ[ℝ] ℝ :=
  { (EuclideanSpace.equiv (Fin 1) ℝ).toLinearEquiv.trans (LinearEquiv.funUnique (Fin 1) ℝ ℝ) with
    norm_map' := fun x => by
      rw [EuclideanSpace.norm_eq]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] }

lemma coord0_apply (x : Space1) : coord0 x = x 0 := rfl

def dom1 : Set Space1 := {x : Space1 | (x 0) ^ 2 - (Real.pi / 2) ^ 2 < 0}

def rho1 (x : Space1) : ℝ := (x 0) ^ 2 - (Real.pi / 2) ^ 2

def phi1 (x : Space1) : ℝ := Real.sqrt (2 / Real.pi) * Real.cos (x 0)

lemma dom1_eq_preimage : dom1 = coord0 ⁻¹' Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  ext x
  simp only [dom1, mem_ofPred_eq, mem_preimage, mem_Ioo, coord0_apply]
  have hpi : 0 < Real.pi / 2 := by positivity
  constructor
  · intro h
    have h1 : (x 0) ^ 2 < (Real.pi / 2) ^ 2 := by linarith
    have h2 : |x 0| < Real.pi / 2 := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hpi.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
    exact abs_lt.mp h2
  · intro ⟨h1, h2⟩
    have h4 : (x 0) ^ 2 < (Real.pi / 2) ^ 2 := sq_lt_sq' (by linarith) h2
    linarith

lemma frontier_dom1 : frontier dom1 = coord0 ⁻¹' {-(Real.pi / 2), Real.pi / 2} := by
  rw [dom1_eq_preimage]
  have hfn : (⇑coord0 : Space1 → ℝ) = ⇑coord0.toHomeomorph := rfl
  rw [hfn, ← coord0.toHomeomorph.preimage_frontier, frontier_Ioo (by linarith [Real.pi_pos])]

lemma dom1_smooth : OMA.S_arxiv_2212_05872.IsSmoothDomain dom1 := by
  refine ⟨?_, ?_, ?_, rho1, ?_, rfl, ?_⟩
  · rw [dom1_eq_preimage]
    exact isOpen_Ioo.preimage coord0.continuous
  · rw [dom1_eq_preimage]
    have hconn : IsConnected (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
      isConnected_Ioo (by linarith [Real.pi_pos])
    have himg : coord0 ⁻¹' Ioo (-(Real.pi / 2)) (Real.pi / 2) =
        coord0.symm '' Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      ext x
      simp [coord0.symm_apply_eq]
    rw [himg]
    exact hconn.image _ coord0.symm.continuous.continuousOn
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.pi / 2, fun x hx => ?_⟩
    rw [dom1_eq_preimage, mem_preimage, mem_Ioo] at hx
    simp only [Metric.mem_closedBall, dist_zero_right]
    rw [← coord0.norm_map x, Real.norm_eq_abs]
    exact (abs_lt.mpr hx).le
  · have hproj : ContDiff ℝ ∞ (fun x : Space1 => coord0 x) := coord0.toContinuousLinearMap.contDiff
    exact (hproj.pow 2).sub contDiff_const
  · intro x hx hzero
    have hderiv : HasFDerivAt rho1 ((2 * coord0 x) • coord0.toContinuousLinearMap) x := by
      have h1 : HasFDerivAt (fun y : Space1 => coord0 y) coord0.toContinuousLinearMap x :=
        coord0.toContinuousLinearMap.hasFDerivAt
      have h2 := (h1.pow 2).sub (hasFDerivAt_const ((Real.pi / 2) ^ 2) x)
      refine h2.congr_fderiv ?_
      ext v
      simp [mul_comm]
    have heq : fderiv ℝ rho1 x = (2 * coord0 x) • coord0.toContinuousLinearMap := hderiv.fderiv
    rw [heq] at hzero
    have heval := congr_arg (fun L => L (coord0.symm 1)) hzero
    simp only [smul_apply, zero_apply, smul_eq_mul] at heval
    have h1 : coord0.toContinuousLinearMap (coord0.symm 1) = 1 := coord0.apply_symm_apply 1
    rw [h1, mul_one] at heval
    have hcx : coord0 x = 0 := by linarith
    rw [frontier_dom1, mem_preimage, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with h1 | h2
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]

lemma phi1_integral_sq : (∫ x in dom1, phi1 x ^ 2) = 1 := by
  rw [dom1_eq_preimage]
  have hmp : MeasurePreserving coord0 volume volume := coord0.measurePreserving
  have hfun : (∫ x in coord0 ⁻¹' Ioo (-(Real.pi / 2)) (Real.pi / 2), phi1 x ^ 2) =
      ∫ x in coord0 ⁻¹' Ioo (-(Real.pi / 2)) (Real.pi / 2),
        (fun t : ℝ => (Real.sqrt (2 / Real.pi) * Real.cos t) ^ 2) (coord0 x) := rfl
  rw [hfun, hmp.setIntegral_preimage_emb coord0.toHomeomorph.measurableEmbedding
    (fun t : ℝ => (Real.sqrt (2 / Real.pi) * Real.cos t) ^ 2)]
  have hpi : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hpi]
  have hanti : ∀ t ∈ uIcc (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt (fun s : ℝ => (2 / Real.pi) * (s / 2 + Real.sin (2 * s) / 4))
        ((Real.sqrt (2 / Real.pi) * Real.cos t) ^ 2) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => s / 2 + Real.sin (2 * s) / 4)
        (1 / 2 + Real.cos (2 * t) * 2 / 4) t := by
      have ha : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
      have hb : HasDerivAt (fun s : ℝ => Real.sin (2 * s) / 4)
          (Real.cos (2 * t) * 2 / 4) t := by
        have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
          simpa using (hasDerivAt_id t).const_mul 2
        exact hlin.sin.div_const 4
      exact ha.add hb
    have h2 := h1.const_mul (2 / Real.pi)
    refine h2.congr_deriv ?_
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / Real.pi)]
    have hcos : Real.cos (2 * t) = 2 * Real.cos t ^ 2 - 1 := Real.cos_two_mul t
    rw [hcos]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti]
  · have hsin1 : Real.sin (2 * (Real.pi / 2)) = 0 := by
      rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
    have hsin2 : Real.sin (2 * -(Real.pi / 2)) = 0 := by
      rw [show 2 * -(Real.pi / 2) = -Real.pi by ring, Real.sin_neg, Real.sin_pi, neg_zero]
    rw [hsin1, hsin2]
    have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
    ring
  · exact ((continuous_const.mul Real.continuous_cos).pow 2).intervalIntegrable _ _

lemma laplacian_phi1 (x : Space1) : -(Δ phi1) x = 1 * phi1 x := by
  let L : Space1 →L[ℝ] ℝ := coord0.toContinuousLinearMap
  let g : Space1 → ℝ := fun y => -(Real.sqrt (2 / Real.pi) * Real.sin (coord0 y))
  have hdf1 : ∀ y, HasFDerivAt phi1 (g y • L) y := fun y => by
    have h1 : HasDerivAt (fun t : ℝ => Real.sqrt (2 / Real.pi) * Real.cos t) (g y) (coord0 y) := by
      have := (Real.hasDerivAt_cos (coord0 y)).const_mul (Real.sqrt (2 / Real.pi))
      exact this.congr_deriv (by dsimp only [g]; ring)
    exact h1.comp_hasFDerivAt y L.hasFDerivAt
  have hdg : HasFDerivAt g ((-phi1 x) • L) x := by
    have h1 : HasDerivAt (fun t : ℝ => -(Real.sqrt (2 / Real.pi) * Real.sin t)) (-phi1 x) (coord0 x) := by
      have := ((Real.hasDerivAt_sin (coord0 x)).const_mul (Real.sqrt (2 / Real.pi))).neg
      exact this.congr_deriv (by unfold phi1; rw [coord0_apply])
    exact h1.comp_hasFDerivAt x L.hasFDerivAt
  have hfderiv1 : fderiv ℝ phi1 = fun y => g y • L :=
    funext fun y => (hdf1 y).fderiv
  have hdf2 : HasFDerivAt (fderiv ℝ phi1) (((-phi1 x) • L).smulRight L) x := by
    rw [hfderiv1]
    exact hdg.smul_const L
  unfold Laplacian.laplacian InnerProductSpace.instLaplacian
    tensorIteratedFDerivTwo InnerProductSpace.canonicalCovariantTensor
  dsimp only
  rw [map_sum]
  have hterm : ∀ i : Fin (Module.finrank ℝ Space1),
      (TensorProduct.lift (bilinearIteratedFDerivTwo ℝ phi1 x))
        ((stdOrthonormalBasis ℝ Space1) i ⊗ₜ[ℝ] (stdOrthonormalBasis ℝ Space1) i) = -phi1 x := by
    intro i
    rw [TensorProduct.lift.tmul]
    have hbil : bilinearIteratedFDerivTwo ℝ phi1 x
        ((stdOrthonormalBasis ℝ Space1) i) ((stdOrthonormalBasis ℝ Space1) i) =
        fderiv ℝ (fderiv ℝ phi1) x ((stdOrthonormalBasis ℝ Space1) i) ((stdOrthonormalBasis ℝ Space1) i) := by
      simp [bilinearIteratedFDerivTwo]
    rw [hbil, hdf2.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    have hLv : L ((stdOrthonormalBasis ℝ Space1) i) = coord0 ((stdOrthonormalBasis ℝ Space1) i) := rfl
    rw [hLv]
    have hnorm : ‖(stdOrthonormalBasis ℝ Space1) i‖ = 1 :=
      (stdOrthonormalBasis ℝ Space1).orthonormal.1 i
    have hsq : coord0 ((stdOrthonormalBasis ℝ Space1) i) ^ 2 = 1 := by
      have h1 : |coord0 ((stdOrthonormalBasis ℝ Space1) i)| = 1 := by
        rw [← Real.norm_eq_abs, coord0.norm_map, hnorm]
      rw [← sq_abs, h1, one_pow]
    linear_combination (-phi1 x) * hsq
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrank : Module.finrank ℝ Space1 = 1 := by
    rw [coord0.toLinearEquiv.finrank_eq, Module.finrank_self]
  rw [hrank]
  simp

lemma transverse_eigenvalue_one :
    OMA.S_arxiv_2212_05872.IsTransverseEigenvalue dom1 1 := by
  refine ⟨zero_lt_one, phi1, ?_, ?_, ?_, phi1_integral_sq, fun x _ => laplacian_phi1 x⟩
  · have hproj : ContDiff ℝ ∞ (fun x : Space1 => coord0 x) :=
      coord0.toContinuousLinearMap.contDiff
    exact (contDiff_const.mul (Real.contDiff_cos.comp hproj)).contDiffOn
  · have hcont : Continuous phi1 :=
      continuous_const.mul (Real.continuous_cos.comp coord0.continuous)
    exact hcont.continuousOn
  · intro x hx
    rw [frontier_dom1, mem_preimage, mem_insert_iff, mem_singleton_iff] at hx
    unfold phi1
    rw [← coord0_apply]
    rcases hx with h1 | h2
    · rw [h1, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
    · rw [h2, Real.cos_pi_div_two, mul_zero]

/-! ### Part 2: Continuous nonconstant positive coefficient c on [0, 2] -/

def aSeq (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 2)
def bSeq (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 1)
def LSeq (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 2)
def epsSeq (k : ℕ) : ℝ := (1 / 2000 : ℝ) * (1 / 2 : ℝ) ^ k
def HSeq (k : ℕ) : ℕ := (4 * k + 40) * 2 ^ (k + 13)
def NSeq (k : ℕ) : ℕ := 2 * HSeq k
def omegaSeq (k : ℕ) : ℝ := 2 * Real.pi * (NSeq k : ℝ) / LSeq k
def TSeq (k : ℕ) : ℝ := Real.pi / omegaSeq k

lemma aSeq_pos (k : ℕ) : 0 < aSeq k := by unfold aSeq; positivity
lemma bSeq_pos (k : ℕ) : 0 < bSeq k := by unfold bSeq; positivity
lemma LSeq_pos (k : ℕ) : 0 < LSeq k := by unfold LSeq; positivity
lemma epsSeq_pos (k : ℕ) : 0 < epsSeq k := by unfold epsSeq; positivity
lemma HSeq_pos (k : ℕ) : 0 < HSeq k := by unfold HSeq; positivity
lemma NSeq_pos (k : ℕ) : 0 < NSeq k := by unfold NSeq; have := HSeq_pos k; omega
lemma omegaSeq_pos (k : ℕ) : 0 < omegaSeq k := by
  unfold omegaSeq
  have hN : (0 : ℝ) < NSeq k := Nat.cast_pos.mpr (NSeq_pos k)
  have hL : 0 < LSeq k := LSeq_pos k
  positivity
lemma TSeq_pos (k : ℕ) : 0 < TSeq k := by
  unfold TSeq
  exact div_pos Real.pi_pos (omegaSeq_pos k)

lemma bSeq_sub_aSeq (k : ℕ) : bSeq k - aSeq k = LSeq k := by
  unfold bSeq aSeq LSeq
  rw [pow_succ]
  ring

lemma aSeq_lt_bSeq (k : ℕ) : aSeq k < bSeq k := by
  linarith [bSeq_sub_aSeq k, LSeq_pos k]

lemma bSeq_le_half (k : ℕ) : bSeq k ≤ 1 / 2 := by
  unfold bSeq
  calc (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 2 := pow_one _

lemma omegaSeq_mul_TSeq (k : ℕ) : omegaSeq k * TSeq k = Real.pi := by
  unfold TSeq
  exact mul_div_cancel₀ Real.pi (omegaSeq_pos k).ne'

lemma two_NSeq_mul_TSeq (k : ℕ) : 2 * (NSeq k : ℝ) * TSeq k = LSeq k := by
  unfold TSeq omegaSeq
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hN : (NSeq k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NSeq_pos k).ne'
  have hL : LSeq k ≠ 0 := (LSeq_pos k).ne'
  field_simp

lemma two_omegaSeq_mul_LSeq (k : ℕ) :
    2 * omegaSeq k * LSeq k = ((4 * NSeq k : ℕ) : ℝ) * Real.pi := by
  unfold omegaSeq
  have hL : LSeq k ≠ 0 := (LSeq_pos k).ne'
  push_cast
  field_simp
  ring

def bump (k : ℕ) (y : ℝ) : ℝ :=
  if y ∈ Icc (aSeq k) (bSeq k) then
    epsSeq k * Real.sin (2 * omegaSeq k * (y - aSeq k))
  else 0

lemma bump_at_aSeq (k : ℕ) : bump k (aSeq k) = 0 := by
  simp [bump, sub_self, mul_zero, Real.sin_zero]

lemma bump_at_bSeq (k : ℕ) : bump k (bSeq k) = 0 := by
  unfold bump
  rw [if_pos ⟨(aSeq_lt_bSeq k).le, le_rfl⟩, bSeq_sub_aSeq, two_omegaSeq_mul_LSeq,
      Real.sin_nat_mul_pi, mul_zero]

lemma continuous_bump (k : ℕ) : Continuous (bump k) := by
  unfold bump
  refine Continuous.if ?_ ?_ continuous_const
  · intro y hy
    change y ∈ frontier (Icc (aSeq k) (bSeq k)) at hy
    rw [frontier_Icc (aSeq_lt_bSeq k).le, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · simp [sub_self, mul_zero, Real.sin_zero]
    · rw [bSeq_sub_aSeq, two_omegaSeq_mul_LSeq, Real.sin_nat_mul_pi, mul_zero]
  · exact continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul (continuous_id.sub continuous_const)))

lemma norm_bump_le (k : ℕ) (y : ℝ) : ‖bump k y‖ ≤ epsSeq k := by
  unfold bump
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (epsSeq_pos k)]
    calc epsSeq k * |Real.sin _| ≤ epsSeq k * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (epsSeq_pos k).le
      _ = epsSeq k := mul_one _
  · rw [norm_zero]
    exact (epsSeq_pos k).le

lemma summable_epsSeq : Summable epsSeq := by
  unfold epsSeq
  exact (summable_geometric_two).mul_left (1 / 2000 : ℝ)

lemma epsSeq_le (k : ℕ) : epsSeq k ≤ 1 / 2000 := by
  unfold epsSeq
  have h : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

def pFun (y : ℝ) : ℝ := 1 + ∑' k : ℕ, bump k y

lemma continuous_pFun : Continuous pFun :=
  continuous_const.add (continuous_tsum continuous_bump summable_epsSeq norm_bump_le)

lemma bump_eq_zero_of_ne {j k : ℕ} (hjk : j ≠ k) {y : ℝ} (hy : y ∈ Icc (aSeq k) (bSeq k)) :
    bump j y = 0 := by
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hba : bSeq k ≤ aSeq j := by
      unfold bSeq aSeq
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hya : y ≤ aSeq j := hy.2.trans hba
    rcases eq_or_lt_of_le hya with rfl | hylt
    · exact bump_at_aSeq j
    · unfold bump
      rw [if_neg]
      intro hmem
      linarith [hmem.1]
  · have hba : bSeq j ≤ aSeq k := by
      unfold bSeq aSeq
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hby : bSeq j ≤ y := hba.trans hy.1
    rcases eq_or_lt_of_le hby with rfl | hblt
    · exact bump_at_bSeq j
    · unfold bump
      rw [if_neg]
      intro hmem
      linarith [hmem.2]

lemma pFun_eq_on_Icc (k : ℕ) {y : ℝ} (hy : y ∈ Icc (aSeq k) (bSeq k)) :
    pFun y = 1 + epsSeq k * Real.sin (2 * omegaSeq k * (y - aSeq k)) := by
  unfold pFun
  rw [tsum_eq_single k (fun j hj => bump_eq_zero_of_ne hj hy)]
  unfold bump
  rw [if_pos hy]

lemma pFun_eq_one_of_ge_half {y : ℝ} (hy : 1 / 2 ≤ y) : pFun y = 1 := by
  unfold pFun
  have hzero : ∀ k : ℕ, bump k y = 0 := by
    intro k
    have hby : bSeq k ≤ y := (bSeq_le_half k).trans hy
    rcases eq_or_lt_of_le hby with rfl | hblt
    · exact bump_at_bSeq k
    · unfold bump
      rw [if_neg]
      intro hmem
      linarith [hmem.2]
  simp [hzero]

lemma pFun_bounds (y : ℝ) : 1 - 1 / 2000 ≤ pFun y ∧ pFun y ≤ 1 + 1 / 2000 := by
  by_cases h : ∃ k : ℕ, bump k y ≠ 0
  · rcases h with ⟨k, hk⟩
    have hy : y ∈ Icc (aSeq k) (bSeq k) := by
      by_contra hnot
      apply hk
      unfold bump
      rw [if_neg hnot]
    have hp : pFun y = 1 + bump k y := by
      unfold pFun
      rw [tsum_eq_single k (fun j hj => bump_eq_zero_of_ne hj hy)]
    have hnorm : |bump k y| ≤ 1 / 2000 := by
      calc |bump k y| = ‖bump k y‖ := (Real.norm_eq_abs _).symm
        _ ≤ epsSeq k := norm_bump_le k y
        _ ≤ 1 / 2000 := epsSeq_le k
    rw [abs_le] at hnorm
    constructor <;> linarith
  · push Not at h
    have hp : pFun y = 1 := by simp [pFun, h]
    constructor <;> linarith

def cFun (y : ℝ) : ℝ := (pFun y)⁻¹

lemma pFun_pos (y : ℝ) : 0 < pFun y := by linarith [(pFun_bounds y).1]

lemma continuous_cFun : Continuous cFun :=
  continuous_pFun.inv₀ (fun y => (pFun_pos y).ne')

lemma cFun_bounds (y : ℝ) : 1 / 2 ≤ cFun y ∧ cFun y ≤ 2 := by
  unfold cFun
  have hb := pFun_bounds y
  have hp : 0 < pFun y := pFun_pos y
  constructor
  · rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) hp]
    linarith
  · rw [inv_le_comm₀ hp (by norm_num : (0 : ℝ) < 2)]
    linarith

lemma cFun_pos (y : ℝ) : 0 < cFun y := by linarith [(cFun_bounds y).1]

lemma cFun_nonconst : ∃ y ∈ Icc (0 : ℝ) 2, ∃ z ∈ Icc (0 : ℝ) 2, cFun y < cFun z := by
  refine ⟨aSeq 0 + TSeq 0 / 4, ?_, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
  · have hT : TSeq 0 / 4 ≤ LSeq 0 := by
      have h1 := two_NSeq_mul_TSeq 0
      have hN : (1 : ℝ) ≤ NSeq 0 := by exact_mod_cast (NSeq_pos 0)
      have hTp := TSeq_pos 0
      nlinarith
    have ha := aSeq_pos 0
    have hTp := TSeq_pos 0
    have hb := bSeq_le_half 0
    have hba := bSeq_sub_aSeq 0
    constructor <;> linarith
  · have hyIcc : aSeq 0 + TSeq 0 / 4 ∈ Icc (aSeq 0) (bSeq 0) := by
      have h1 := two_NSeq_mul_TSeq 0
      have hN : (1 : ℝ) ≤ NSeq 0 := by exact_mod_cast (NSeq_pos 0)
      have hTp := TSeq_pos 0
      have hba := bSeq_sub_aSeq 0
      constructor <;> nlinarith
    have hp1 : pFun (aSeq 0 + TSeq 0 / 4) = 1 + epsSeq 0 := by
      rw [pFun_eq_on_Icc 0 hyIcc]
      have harg : 2 * omegaSeq 0 * (aSeq 0 + TSeq 0 / 4 - aSeq 0) = Real.pi / 2 := by
        have := omegaSeq_mul_TSeq 0
        linarith
      rw [harg, Real.sin_pi_div_two, mul_one]
    have hp2 : pFun 1 = 1 := pFun_eq_one_of_ge_half (by norm_num)
    unfold cFun
    rw [hp1, hp2, inv_one]
    have he := epsSeq_pos 0
    rw [inv_lt_one_iff₀]
    right
    linarith

lemma cM_le_two : sSup (cFun '' Icc (0 : ℝ) 2) ≤ 2 := by
  refine csSup_le ⟨cFun 0, 0, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
  rintro _ ⟨y, _, rfl⟩
  exact (cFun_bounds y).2

/-! ### Part 3: Global Picard ODE solver and joint continuity -/

def qFun (lam y : ℝ) : ℝ := lam * pFun y - 1

lemma continuous_qFun : Continuous (fun p : ℝ × ℝ => qFun p.1 p.2) :=
  (continuous_fst.mul (continuous_pFun.comp continuous_snd)).sub continuous_const

lemma continuous_intervalIntegral_prod {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    Continuous (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..p.2, F (p.1, t)) := by
  rw [Metric.continuous_iff]
  rintro ⟨a₀, b₀⟩ ε hε
  let K : Set (ℝ × ℝ) := Icc (a₀ - 1) (a₀ + 1) ×ˢ Icc (min 0 b₀ - 1) (max 0 b₀ + 1)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM : ∀ x ∈ K, ‖F x‖ ≤ M := fun x hx => (hM₀ x hx).trans (le_max_left _ _)
  have huc := hK.uniformContinuousOn_of_continuous hF.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  have hε1 : 0 < ε / (2 * (|b₀| + 1)) := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := huc (ε / (2 * (|b₀| + 1))) hε1
  refine ⟨min (min 1 δ₁) (ε / (2 * M)), by positivity, ?_⟩
  rintro ⟨a, b⟩ hdist
  have ha_dist : |a - a₀| < min (min 1 δ₁) (ε / (2 * M)) := by
    have h1 : dist a a₀ ≤ dist (a, b) (a₀, b₀) := le_max_left _ _
    rw [Real.dist_eq] at h1
    exact lt_of_le_of_lt h1 hdist
  have hb_dist : |b - b₀| < min (min 1 δ₁) (ε / (2 * M)) := by
    have h1 : dist b b₀ ≤ dist (a, b) (a₀, b₀) := le_max_right _ _
    rw [Real.dist_eq] at h1
    exact lt_of_le_of_lt h1 hdist
  have ha1 : |a - a₀| < 1 := lt_of_lt_of_le ha_dist ((min_le_left _ _).trans (min_le_left _ _))
  have haδ : |a - a₀| < δ₁ := lt_of_lt_of_le ha_dist ((min_le_left _ _).trans (min_le_right _ _))
  have hb1 : |b - b₀| < 1 := lt_of_lt_of_le hb_dist ((min_le_left _ _).trans (min_le_left _ _))
  have hbε : |b - b₀| < ε / (2 * M) := lt_of_lt_of_le hb_dist (min_le_right _ _)
  have hint1 : IntervalIntegrable (fun t => F (a, t)) volume 0 b₀ :=
    (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t => F (a, t)) volume b₀ b :=
    (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hint0 : IntervalIntegrable (fun t => F (a₀, t)) volume 0 b₀ :=
    (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hsplit : (∫ t in (0 : ℝ)..b, F (a, t)) - (∫ t in (0 : ℝ)..b₀, F (a₀, t)) =
      (∫ t in (0 : ℝ)..b₀, (F (a, t) - F (a₀, t))) + ∫ t in b₀..b, F (a, t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
        intervalIntegral.integral_sub hint1 hint0]
    ring
  rw [Real.dist_eq, hsplit]
  have hterm1 : |∫ t in (0 : ℝ)..b₀, (F (a, t) - F (a₀, t))| ≤
      (ε / (2 * (|b₀| + 1))) * |b₀ - 0| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    have ht' : t ∈ Icc (min 0 b₀) (max 0 b₀) := Ioc_subset_Icc_self ht
    have hxK : (a, t) ∈ K := by
      refine ⟨⟨by linarith [(abs_lt.mp ha1).1], by linarith [(abs_lt.mp ha1).2]⟩,
        ⟨by linarith [ht'.1], by linarith [ht'.2]⟩⟩
    have hyK : (a₀, t) ∈ K := by
      refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith [ht'.1], by linarith [ht'.2]⟩⟩
    have hdt : dist (a, t) (a₀, t) < δ₁ := by
      simp [Prod.dist_eq, Real.dist_eq, haδ]
    have := hδ₁ (a, t) hxK (a₀, t) hyK hdt
    rw [Real.dist_eq] at this
    simpa [Real.norm_eq_abs] using this.le
  have hterm2 : |∫ t in b₀..b, F (a, t)| ≤ M * |b - b₀| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    have ht' : t ∈ Icc (min b₀ b) (max b₀ b) := Ioc_subset_Icc_self ht
    have hxK : (a, t) ∈ K := by
      refine ⟨⟨by linarith [(abs_lt.mp ha1).1], by linarith [(abs_lt.mp ha1).2]⟩,
        ⟨?_, ?_⟩⟩
      · have : min 0 b₀ - 1 ≤ min b₀ b := by
          simp only [le_min_iff]
          constructor
          · linarith [min_le_right 0 b₀]
          · linarith [min_le_right 0 b₀, (abs_lt.mp hb1).1]
        linarith [ht'.1]
      · have : max b₀ b ≤ max 0 b₀ + 1 := by
          simp only [max_le_iff]
          constructor
          · linarith [le_max_right 0 b₀]
          · linarith [le_max_right 0 b₀, (abs_lt.mp hb1).2]
        linarith [ht'.2]
    exact hM (a, t) hxK
  have h1lt : (ε / (2 * (|b₀| + 1))) * |b₀ - 0| < ε / 2 := by
    rw [sub_zero]
    have hpos : (0 : ℝ) < |b₀| + 1 := by positivity
    have hlt : |b₀| / (|b₀| + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
    calc (ε / (2 * (|b₀| + 1))) * |b₀| = (ε / 2) * (|b₀| / (|b₀| + 1)) := by
            field_simp
      _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = ε / 2 := mul_one _
  have h2lt : M * |b - b₀| < ε / 2 := by
    calc M * |b - b₀| < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hbε hM_pos
      _ = ε / 2 := by field_simp
  calc |(∫ t in (0 : ℝ)..b₀, (F (a, t) - F (a₀, t))) + ∫ t in b₀..b, F (a, t)|
      ≤ |∫ t in (0 : ℝ)..b₀, (F (a, t) - F (a₀, t))| + |∫ t in b₀..b, F (a, t)| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt hterm1 h1lt) (lt_of_le_of_lt hterm2 h2lt)
    _ = ε := by ring

def picardTerm : ℕ → ℝ → ℝ → ℝ
  | 0, _, y => y
  | n + 1, lam, y => - ∫ t in (0 : ℝ)..y, (y - t) * qFun lam t * picardTerm n lam t

lemma picardTerm_continuous (n : ℕ) : Continuous (fun p : ℝ × ℝ => picardTerm n p.1 p.2) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    have heq : (fun p : ℝ × ℝ => picardTerm (n + 1) p.1 p.2) =
        fun p => -(p.2 * (∫ t in (0 : ℝ)..p.2, qFun p.1 t * picardTerm n p.1 t) -
          ∫ t in (0 : ℝ)..p.2, t * qFun p.1 t * picardTerm n p.1 t) := by
      ext ⟨lam, y⟩
      simp only [picardTerm]
      have h1 : IntervalIntegrable (fun t => y * (qFun lam t * picardTerm n lam t)) volume 0 y :=
        (continuous_const.mul ((continuous_qFun.comp (continuous_const.prodMk continuous_id)).mul
          (ih.comp (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun t => t * qFun lam t * picardTerm n lam t) volume 0 y :=
        (((continuous_id.mul (continuous_qFun.comp (continuous_const.prodMk continuous_id))).mul
          (ih.comp (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _
      have hfun : (fun t => (y - t) * qFun lam t * picardTerm n lam t) =
          fun t => y * (qFun lam t * picardTerm n lam t) - t * qFun lam t * picardTerm n lam t := by
        ext t; ring
      rw [hfun, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
    rw [heq]
    have hF1 : Continuous (fun p : ℝ × ℝ => qFun p.1 p.2 * picardTerm n p.1 p.2) :=
      continuous_qFun.mul ih
    have hF2 : Continuous (fun p : ℝ × ℝ => p.2 * qFun p.1 p.2 * picardTerm n p.1 p.2) :=
      (continuous_snd.mul continuous_qFun).mul ih
    exact ((continuous_snd.mul (continuous_intervalIntegral_prod hF1)).sub
      (continuous_intervalIntegral_prod hF2)).neg

lemma integral_pow_zero (n : ℕ) (a : ℝ) :
    (∫ t in (0 : ℝ)..a, t ^ n) = a ^ (n + 1) / (n + 1 : ℝ) := by
  have hanti : ∀ t ∈ uIcc (0 : ℝ) a,
      HasDerivAt (fun s : ℝ => s ^ (n + 1) / (n + 1 : ℝ)) (t ^ n) t := by
    intro t _
    have h1 := (hasDerivAt_pow (n + 1) t).div_const (n + 1 : ℝ)
    refine h1.congr_deriv ?_
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti ((continuous_pow n).intervalIntegrable _ _)]
  simp [zero_pow (Nat.succ_ne_zero n)]

lemma abs_integral_abs_pow_le {f : ℝ → ℝ} {C : ℝ} {n : ℕ} {y : ℝ}
    (hf : Continuous f) (_hC : 0 ≤ C)
    (hbound : ∀ t ∈ uIcc (0 : ℝ) y, |f t| ≤ C * |t| ^ n) :
    |∫ t in (0 : ℝ)..y, f t| ≤ C * |y| ^ (n + 1) / (n + 1 : ℝ) := by
  rcases le_total 0 y with hy | hy
  · have hle : |∫ t in (0 : ℝ)..y, f t| ≤ ∫ t in (0 : ℝ)..y, C * t ^ n := by
      calc |∫ t in (0 : ℝ)..y, f t|
          = ‖∫ t in (0 : ℝ)..y, f t‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ t in (0 : ℝ)..y, ‖f t‖ := intervalIntegral.norm_integral_le_integral_norm hy
        _ ≤ ∫ t in (0 : ℝ)..y, C * t ^ n := by
            refine intervalIntegral.integral_mono_on hy (hf.norm.intervalIntegrable _ _)
              ((continuous_const.mul (continuous_pow n)).intervalIntegrable _ _) fun t ht => ?_
            rw [Real.norm_eq_abs]
            have ht' : t ∈ uIcc (0 : ℝ) y := by rwa [uIcc_of_le hy]
            have := hbound t ht'
            rwa [abs_of_nonneg ht.1] at this
    rw [intervalIntegral.integral_const_mul, integral_pow_zero, ← mul_div_assoc] at hle
    rw [abs_of_nonneg hy]
    exact hle
  · rw [intervalIntegral.integral_symm, abs_neg]
    have hle : |∫ t in y..(0 : ℝ), f t| ≤ ∫ t in y..(0 : ℝ), C * (-t) ^ n := by
      calc |∫ t in y..(0 : ℝ), f t|
          = ‖∫ t in y..(0 : ℝ), f t‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ t in y..(0 : ℝ), ‖f t‖ := intervalIntegral.norm_integral_le_integral_norm hy
        _ ≤ ∫ t in y..(0 : ℝ), C * (-t) ^ n := by
            refine intervalIntegral.integral_mono_on hy (hf.norm.intervalIntegrable _ _)
              ((continuous_const.mul ((continuous_neg).pow n)).intervalIntegrable _ _) fun t ht => ?_
            rw [Real.norm_eq_abs]
            have ht' : t ∈ uIcc (0 : ℝ) y := by rwa [uIcc_comm, uIcc_of_le hy]
            have := hbound t ht'
            rwa [abs_of_nonpos ht.2] at this
    have hcomp : (∫ t in y..(0 : ℝ), C * (-t) ^ n) = ∫ s in (0 : ℝ)..(-y), C * s ^ n := by
      have := intervalIntegral.integral_comp_neg (f := fun s : ℝ => C * s ^ n) (a := y) (b := 0)
      simpa using this
    rw [hcomp, intervalIntegral.integral_const_mul, integral_pow_zero, ← mul_div_assoc] at hle
    rw [abs_of_nonpos hy]
    exact hle

lemma picardTerm_bound {Λ R : ℝ} (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) (n : ℕ) :
    ∀ {lam y : ℝ}, |lam| ≤ Λ → |y| ≤ R →
      |picardTerm n lam y| ≤ R * ((2 * Λ + 1) * R) ^ n * |y| ^ n / (n.factorial : ℝ) := by
  let Q : ℝ := 2 * Λ + 1
  have hQ : 0 ≤ Q := by positivity
  induction n with
  | zero =>
    intro lam y _ hy
    simp [picardTerm, hy]
  | succ n ih =>
    intro lam y hlam hy
    simp only [picardTerm, abs_neg]
    have hcont : Continuous (fun t => (y - t) * qFun lam t * picardTerm n lam t) :=
      ((continuous_const.sub continuous_id).mul
        (continuous_qFun.comp (continuous_const.prodMk continuous_id))).mul
        ((picardTerm_continuous n).comp (continuous_const.prodMk continuous_id))
    let C : ℝ := R * (Q * R) ^ (n + 1) / (n.factorial : ℝ)
    have hC : 0 ≤ C := by positivity
    have hbound : ∀ t ∈ uIcc (0 : ℝ) y,
        |(y - t) * qFun lam t * picardTerm n lam t| ≤ C * |t| ^ n := by
      intro t ht
      have hyt : |y - t| ≤ R := by
        rcases le_total 0 y with hy0 | hy0
        · rw [uIcc_of_le hy0] at ht
          rw [abs_of_nonneg (by linarith [ht.2])]
          linarith [ht.1, (abs_le.mp hy).2]
        · rw [uIcc_comm, uIcc_of_le hy0] at ht
          rw [abs_of_nonpos (by linarith [ht.1])]
          linarith [ht.2, (abs_le.mp hy).1]
      have htR : |t| ≤ R := by
        rcases le_total 0 y with hy0 | hy0
        · rw [uIcc_of_le hy0] at ht
          rw [abs_of_nonneg ht.1]
          linarith [ht.2, (abs_le.mp hy).2]
        · rw [uIcc_comm, uIcc_of_le hy0] at ht
          rw [abs_of_nonpos ht.2]
          linarith [ht.1, (abs_le.mp hy).1]
      have hq : |qFun lam t| ≤ Q := by
        unfold qFun
        have hp := pFun_bounds t
        have hpabs : |pFun t| ≤ 2 := by rw [abs_le]; constructor <;> linarith
        calc |lam * pFun t - 1| ≤ |lam * pFun t| + |1| := abs_sub _ _
          _ = |lam| * |pFun t| + 1 := by rw [abs_mul, abs_one]
          _ ≤ Λ * 2 + 1 := by nlinarith [abs_nonneg lam, abs_nonneg (pFun t)]
          _ = Q := by ring
      have hS := ih hlam htR
      calc |(y - t) * qFun lam t * picardTerm n lam t|
          = |y - t| * |qFun lam t| * |picardTerm n lam t| := by rw [abs_mul, abs_mul]
        _ ≤ R * Q * (R * (Q * R) ^ n * |t| ^ n / (n.factorial : ℝ)) := by
            gcongr
        _ = C * |t| ^ n := by
            dsimp only [C]
            rw [pow_succ]
            ring
    have hint := abs_integral_abs_pow_le hcont hC hbound
    calc |∫ t in (0 : ℝ)..y, (y - t) * qFun lam t * picardTerm n lam t|
        ≤ C * |y| ^ (n + 1) / (n + 1 : ℝ) := hint
      _ = R * (Q * R) ^ (n + 1) * |y| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          dsimp only [C]
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have hf0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp

def uSol (lam y : ℝ) : ℝ := ∑' n : ℕ, picardTerm n lam y

def uDeriv (lam y : ℝ) : ℝ := 1 - ∫ t in (0 : ℝ)..y, qFun lam t * uSol lam t

lemma summable_picardTerm (lam y : ℝ) : Summable (fun n => picardTerm n lam y) := by
  let Λ := |lam|
  let R := |y|
  have hsum : Summable (fun n => R * ((2 * Λ + 1) * R ^ 2) ^ n / (n.factorial : ℝ)) := by
    simpa [mul_div_assoc] using (Real.summable_pow_div_factorial ((2 * Λ + 1) * R ^ 2)).mul_left R
  refine Summable.of_norm_bounded hsum fun n => ?_
  rw [Real.norm_eq_abs]
  calc |picardTerm n lam y|
      ≤ R * ((2 * Λ + 1) * R) ^ n * |y| ^ n / (n.factorial : ℝ) :=
        picardTerm_bound (abs_nonneg lam) (abs_nonneg y) n le_rfl le_rfl
    _ = R * ((2 * Λ + 1) * R ^ 2) ^ n / (n.factorial : ℝ) := by
        dsimp only [R]
        rw [mul_assoc R, ← mul_pow, mul_assoc, ← sq]

lemma continuous_uSol : Continuous (fun p : ℝ × ℝ => uSol p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨lam₀, y₀⟩
  let Λ : ℝ := |lam₀| + 1
  let R : ℝ := |y₀| + 1
  let B : Set (ℝ × ℝ) := Icc (-Λ) Λ ×ˢ Icc (-R) R
  have hB_nhds : B ∈ 𝓝 (lam₀, y₀) := by
    have h1 : Icc (-Λ) Λ ∈ 𝓝 lam₀ :=
      Icc_mem_nhds (by linarith [neg_abs_le lam₀]) (by linarith [le_abs_self lam₀])
    have h2 : Icc (-R) R ∈ 𝓝 y₀ :=
      Icc_mem_nhds (by linarith [neg_abs_le y₀]) (by linarith [le_abs_self y₀])
    exact prod_mem_nhds h1 h2
  have hsum : Summable (fun n => R * ((2 * Λ + 1) * R ^ 2) ^ n / (n.factorial : ℝ)) := by
    simpa [mul_div_assoc] using (Real.summable_pow_div_factorial ((2 * Λ + 1) * R ^ 2)).mul_left R
  have hcontOn : ContinuousOn (fun p : ℝ × ℝ => uSol p.1 p.2) B := by
    refine continuousOn_tsum (fun n => (picardTerm_continuous n).continuousOn) hsum ?_
    intro n ⟨lam, y⟩ ⟨hlam, hy⟩
    rw [Real.norm_eq_abs]
    have hlam' : |lam| ≤ Λ := abs_le.mpr hlam
    have hy' : |y| ≤ R := abs_le.mpr hy
    calc |picardTerm n lam y|
        ≤ R * ((2 * Λ + 1) * R) ^ n * |y| ^ n / (n.factorial : ℝ) :=
          picardTerm_bound (by positivity) (by positivity) n hlam' hy'
      _ ≤ R * ((2 * Λ + 1) * R) ^ n * R ^ n / (n.factorial : ℝ) := by gcongr
      _ = R * ((2 * Λ + 1) * R ^ 2) ^ n / (n.factorial : ℝ) := by
          rw [mul_assoc R, ← mul_pow, mul_assoc, ← sq]
  exact hcontOn.continuousAt hB_nhds

lemma continuous_uDeriv : Continuous (fun p : ℝ × ℝ => uDeriv p.1 p.2) :=
  continuous_const.sub (continuous_intervalIntegral_prod (continuous_qFun.mul continuous_uSol))

lemma uSol_integral_eq (lam y : ℝ) :
    uSol lam y = y - ∫ t in (0 : ℝ)..y, (y - t) * qFun lam t * uSol lam t := by
  let Λ : ℝ := |lam|
  let R : ℝ := |y|
  let Q : ℝ := 2 * Λ + 1
  let U : ℕ → ℝ → ℝ := fun N t => ∑ k ∈ Finset.range N, picardTerm k lam t
  let bTerm : ℕ → ℝ := fun k => R * (Q * R ^ 2) ^ k / (k.factorial : ℝ)
  have hsumB : Summable bTerm := by
    simpa [bTerm, mul_div_assoc] using (Real.summable_pow_div_factorial (Q * R ^ 2)).mul_left R
  have hU_tendsto : ∀ t, Tendsto (fun N => U N t) atTop (𝓝 (uSol lam t)) :=
    fun t => (summable_picardTerm lam t).hasSum.tendsto_sum_nat
  have htail_bound : ∀ N t, |t| ≤ R →
      |uSol lam t - U N t| ≤ (∑' k : ℕ, bTerm k) - ∑ k ∈ Finset.range N, bTerm k := by
    intro N t ht
    have hdiff_tendsto : Tendsto (fun M => ∑ k ∈ Finset.range M, picardTerm k lam t - U N t)
        atTop (𝓝 (uSol lam t - U N t)) := (hU_tendsto t).sub tendsto_const_nhds
    have hbound_tendsto : Tendsto (fun M => ∑ k ∈ Finset.range M, bTerm k - ∑ k ∈ Finset.range N, bTerm k)
        atTop (𝓝 ((∑' k : ℕ, bTerm k) - ∑ k ∈ Finset.range N, bTerm k)) :=
      hsumB.hasSum.tendsto_sum_nat.sub tendsto_const_nhds
    refine le_of_tendsto_of_tendsto hdiff_tendsto.abs hbound_tendsto ?_
    filter_upwards [eventually_ge_atTop N] with M hNM
    have hsub1 : (∑ k ∈ Finset.range M, picardTerm k lam t) - U N t =
        ∑ k ∈ Finset.Ico N M, picardTerm k lam t := by
      dsimp only [U]
      rw [← Finset.sum_range_add_sum_Ico _ hNM]
      ring
    have hsub2 : (∑ k ∈ Finset.range M, bTerm k) - ∑ k ∈ Finset.range N, bTerm k =
        ∑ k ∈ Finset.Ico N M, bTerm k := by
      rw [← Finset.sum_range_add_sum_Ico _ hNM]
      ring
    rw [hsub1, hsub2]
    calc |∑ k ∈ Finset.Ico N M, picardTerm k lam t|
        ≤ ∑ k ∈ Finset.Ico N M, |picardTerm k lam t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico N M, bTerm k := by
          refine Finset.sum_le_sum fun k _ => ?_
          dsimp only [bTerm]
          calc |picardTerm k lam t|
              ≤ R * (Q * R) ^ k * |t| ^ k / (k.factorial : ℝ) :=
                picardTerm_bound (abs_nonneg lam) (abs_nonneg y) k le_rfl ht
            _ ≤ R * (Q * R) ^ k * R ^ k / (k.factorial : ℝ) := by gcongr
            _ = R * (Q * R ^ 2) ^ k / (k.factorial : ℝ) := by
                rw [mul_assoc R, ← mul_pow, mul_assoc, ← sq]
  let tail : ℕ → ℝ := fun N => (∑' k : ℕ, bTerm k) - ∑ k ∈ Finset.range N, bTerm k
  have htail_zero : Tendsto tail atTop (𝓝 0) := by
    have h : Tendsto (fun N => (∑' k : ℕ, bTerm k) - ∑ k ∈ Finset.range N, bTerm k)
        atTop (𝓝 ((∑' k : ℕ, bTerm k) - ∑' k : ℕ, bTerm k)) :=
      tendsto_const_nhds.sub hsumB.hasSum.tendsto_sum_nat
    simpa [tail] using h
  have hint_tendsto : Tendsto (fun N => ∫ t in (0 : ℝ)..y, (y - t) * qFun lam t * U N t)
      atTop (𝓝 (∫ t in (0 : ℝ)..y, (y - t) * qFun lam t * uSol lam t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun N => 2 * R * Q * tail N * |y - 0|)
      (fun _ => norm_nonneg _) (fun N => ?_) ?_
    · have hcontU : Continuous (fun t => (y - t) * qFun lam t * U N t) :=
        ((continuous_const.sub continuous_id).mul
          (continuous_qFun.comp (continuous_const.prodMk continuous_id))).mul
          (continuous_finsetSum _ fun k _ =>
            (picardTerm_continuous k).comp (continuous_const.prodMk continuous_id))
      have hcontu : Continuous (fun t => (y - t) * qFun lam t * uSol lam t) :=
        ((continuous_const.sub continuous_id).mul
          (continuous_qFun.comp (continuous_const.prodMk continuous_id))).mul
          (continuous_uSol.comp (continuous_const.prodMk continuous_id))
      rw [← intervalIntegral.integral_sub (hcontU.intervalIntegrable _ _) (hcontu.intervalIntegrable _ _)]
      refine intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * R * Q * tail N) fun t ht => ?_
      have ht' : t ∈ uIcc (0 : ℝ) y := Ioc_subset_Icc_self ht
      have htR : |t| ≤ R := by
        rcases le_total 0 y with hy0 | hy0
        · rw [uIcc_of_le hy0] at ht'
          rw [abs_of_nonneg ht'.1]; exact ht'.2.trans (le_abs_self y)
        · rw [uIcc_comm, uIcc_of_le hy0] at ht'
          rw [abs_of_nonpos ht'.2]; linarith [ht'.1, neg_abs_le y]
      have hyt : |y - t| ≤ 2 * R := by
        calc |y - t| ≤ |y| + |t| := abs_sub _ _
          _ ≤ R + R := add_le_add le_rfl htR
          _ = 2 * R := by ring
      have hq : |qFun lam t| ≤ Q := by
        unfold qFun
        have hp := pFun_bounds t
        have hpabs : |pFun t| ≤ 2 := by rw [abs_le]; constructor <;> linarith
        calc |lam * pFun t - 1| ≤ |lam * pFun t| + |1| := abs_sub _ _
          _ = |lam| * |pFun t| + 1 := by rw [abs_mul, abs_one]
          _ ≤ Λ * 2 + 1 := by nlinarith [abs_nonneg lam, abs_nonneg (pFun t)]
          _ = Q := by ring
      have hdiff : |U N t - uSol lam t| ≤ tail N := by
        rw [abs_sub_comm]
        exact htail_bound N t htR
      have hfac : (y - t) * qFun lam t * U N t - (y - t) * qFun lam t * uSol lam t =
          (y - t) * qFun lam t * (U N t - uSol lam t) := by ring
      rw [Real.norm_eq_abs, hfac, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hyt hq (abs_nonneg _) (by positivity)) hdiff (abs_nonneg _) (by positivity)
    · have h := ((tendsto_const_nhds (x := 2 * R * Q)).mul htail_zero).mul
        (tendsto_const_nhds (x := |y - 0|))
      simpa using h
  have hsum_eq : ∀ N, (∫ t in (0 : ℝ)..y, (y - t) * qFun lam t * U N t) = y - U (N + 1) y := by
    intro N
    have hfin : (∫ t in (0 : ℝ)..y, (y - t) * qFun lam t * U N t) =
        ∑ k ∈ Finset.range N, ∫ t in (0 : ℝ)..y, (y - t) * qFun lam t * picardTerm k lam t := by
      simp_rw [U, Finset.mul_sum]
      exact intervalIntegral.integral_finsetSum fun k _ =>
        (((continuous_const.sub continuous_id).mul
          (continuous_qFun.comp (continuous_const.prodMk continuous_id))).mul
          ((picardTerm_continuous k).comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    rw [hfin]
    have hshift : U (N + 1) y = y + ∑ k ∈ Finset.range N, picardTerm (k + 1) lam y := by
      dsimp only [U]
      rw [Finset.sum_range_succ']
      simp [picardTerm, add_comm]
    rw [hshift]
    simp only [picardTerm, Finset.sum_neg_distrib]
    ring
  have hlim2 : Tendsto (fun N => y - U (N + 1) y) atTop (𝓝 (y - uSol lam y)) :=
    tendsto_const_nhds.sub ((hU_tendsto y).comp (tendsto_add_atTop_nat 1))
  simp_rw [hsum_eq] at hint_tendsto
  have heq := tendsto_nhds_unique hint_tendsto hlim2
  linarith

lemma hasDerivAt_uSol (lam y : ℝ) : HasDerivAt (uSol lam) (uDeriv lam y) y := by
  have heq : uSol lam = fun z =>
      z - z * (∫ t in (0 : ℝ)..z, qFun lam t * uSol lam t) +
        ∫ t in (0 : ℝ)..z, t * qFun lam t * uSol lam t := by
    ext z
    rw [uSol_integral_eq lam z]
    have hcont1 : Continuous (fun t => qFun lam t * uSol lam t) :=
      (continuous_qFun.comp (continuous_const.prodMk continuous_id)).mul
        (continuous_uSol.comp (continuous_const.prodMk continuous_id))
    have h1 : IntervalIntegrable (fun t => z * (qFun lam t * uSol lam t)) volume 0 z :=
      (continuous_const.mul hcont1).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun t => t * qFun lam t * uSol lam t) volume 0 z :=
      ((continuous_id.mul (continuous_qFun.comp (continuous_const.prodMk continuous_id))).mul
        (continuous_uSol.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    have hfun : (fun t => (z - t) * qFun lam t * uSol lam t) =
        fun t => z * (qFun lam t * uSol lam t) - t * qFun lam t * uSol lam t := by
      ext t; ring
    rw [hfun, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
    ring
  rw [heq]
  have hcont1 : Continuous (fun t => qFun lam t * uSol lam t) :=
    (continuous_qFun.comp (continuous_const.prodMk continuous_id)).mul
      (continuous_uSol.comp (continuous_const.prodMk continuous_id))
  have hcont2 : Continuous (fun t => t * qFun lam t * uSol lam t) :=
    (continuous_id.mul (continuous_qFun.comp (continuous_const.prodMk continuous_id))).mul
      (continuous_uSol.comp (continuous_const.prodMk continuous_id))
  have hd1 : HasDerivAt (fun z => ∫ t in (0 : ℝ)..z, qFun lam t * uSol lam t)
      (qFun lam y * uSol lam y) y :=
    intervalIntegral.integral_hasDerivAt_right (hcont1.intervalIntegrable _ _)
      (hcont1.stronglyMeasurableAtFilter volume (𝓝 y)) hcont1.continuousAt
  have hd2 : HasDerivAt (fun z => ∫ t in (0 : ℝ)..z, t * qFun lam t * uSol lam t)
      (y * qFun lam y * uSol lam y) y :=
    intervalIntegral.integral_hasDerivAt_right (hcont2.intervalIntegrable _ _)
      (hcont2.stronglyMeasurableAtFilter volume (𝓝 y)) hcont2.continuousAt
  have hd := ((hasDerivAt_id y).sub ((hasDerivAt_id y).mul hd1)).add hd2
  exact hd.congr_deriv (by simp only [id_eq]; unfold uDeriv; ring)

lemma hasDerivAt_uDeriv (lam y : ℝ) :
    HasDerivAt (uDeriv lam) (-(qFun lam y * uSol lam y)) y := by
  have hcont1 : Continuous (fun t => qFun lam t * uSol lam t) :=
    (continuous_qFun.comp (continuous_const.prodMk continuous_id)).mul
      (continuous_uSol.comp (continuous_const.prodMk continuous_id))
  have hd1 : HasDerivAt (fun z => ∫ t in (0 : ℝ)..z, qFun lam t * uSol lam t)
      (qFun lam y * uSol lam y) y :=
    intervalIntegral.integral_hasDerivAt_right (hcont1.intervalIntegrable _ _)
      (hcont1.stronglyMeasurableAtFilter volume (𝓝 y)) hcont1.continuousAt
  have hd : HasDerivAt (fun z => (1 : ℝ) - ∫ t in (0 : ℝ)..z, qFun lam t * uSol lam t)
      (0 - qFun lam y * uSol lam y) y := (hasDerivAt_const y (1 : ℝ)).sub hd1
  exact hd.congr_deriv (by ring)

lemma uSol_zero (lam : ℝ) : uSol lam 0 = 0 := by
  rw [uSol_integral_eq]
  simp

lemma uDeriv_zero (lam : ℝ) : uDeriv lam 0 = 1 := by
  unfold uDeriv
  simp

lemma contDiff_uSol (lam : ℝ) : ContDiff ℝ 2 (uSol lam) := by
  change ContDiff ℝ ((1 : ℕ∞) + 1) (uSol lam)
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun y => (hasDerivAt_uSol lam y).differentiableAt, fun h => by simp at h, ?_⟩
  have hder : deriv (uSol lam) = uDeriv lam := funext fun y => (hasDerivAt_uSol lam y).deriv
  rw [hder]
  change ContDiff ℝ ((0 : ℕ∞) + 1) (uDeriv lam)
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun y => (hasDerivAt_uDeriv lam y).differentiableAt, fun h => by simp at h, ?_⟩
  have hder2 : deriv (uDeriv lam) = fun y => -(qFun lam y * uSol lam y) :=
    funext fun y => (hasDerivAt_uDeriv lam y).deriv
  rw [hder2]
  change ContDiff ℝ 0 (fun y => -(qFun lam y * uSol lam y))
  rw [contDiff_zero]
  exact ((continuous_qFun.comp (continuous_const.prodMk continuous_id)).mul
    (continuous_uSol.comp (continuous_const.prodMk continuous_id))).neg

lemma continuous_uSol_y (lam : ℝ) : Continuous (uSol lam) :=
  continuous_uSol.comp (continuous_const.prodMk continuous_id)

lemma continuous_uDeriv_y (lam : ℝ) : Continuous (uDeriv lam) :=
  continuous_uDeriv.comp (continuous_const.prodMk continuous_id)

/-! ### Part 4: Prufer angle and existence of Dirichlet eigenvalues -/

def R2 (lam y : ℝ) : ℝ := uSol lam y ^ 2 + uDeriv lam y ^ 2

lemma continuous_R2 : Continuous (fun p : ℝ × ℝ => R2 p.1 p.2) :=
  (continuous_uSol.pow 2).add (continuous_uDeriv.pow 2)

lemma hasDerivAt_R2 (lam y : ℝ) :
    HasDerivAt (R2 lam) (2 * (1 - qFun lam y) * uSol lam y * uDeriv lam y) y := by
  have h1 := (hasDerivAt_uSol lam y).pow 2
  have h2 := (hasDerivAt_uDeriv lam y).pow 2
  exact (h1.add h2).congr_deriv (by ring)

lemma R2_zero (lam : ℝ) : R2 lam 0 = 1 := by
  simp [R2, uSol_zero, uDeriv_zero]

lemma my_monotoneOn_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hf' : ContinuousOn f' (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hnn : ∀ t ∈ Icc a b, 0 ≤ f' t) :
    MonotoneOn f (Icc a b) := by
  intro x hx y hy hxy
  have hsub : uIcc x y ⊆ Icc a b := by
    rw [uIcc_of_le hxy]
    exact fun t ht => ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
  have hint : IntervalIntegrable f' volume x y :=
    (hf'.mono hsub).intervalIntegrable
  have hftc : (∫ t in x..y, f' t) = f y - f x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (hsub ht)) hint
  have hnonneg : 0 ≤ ∫ t in x..y, f' t :=
    intervalIntegral.integral_nonneg hxy (fun t ht => hnn t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩)
  linarith

lemma my_antitoneOn_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf' : ContinuousOn f' (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hnp : ∀ t ∈ Icc a b, f' t ≤ 0) :
    AntitoneOn f (Icc a b) := by
  have hm := my_monotoneOn_of_hasDerivAt_nonneg (f := fun t => -f t) (f' := fun t => -f' t)
    hf'.neg (fun t ht => (hd t ht).neg) (fun t ht => neg_nonneg.mpr (hnp t ht))
  intro x hx y hy hxy
  have := hm hx hy hxy
  linarith

lemma my_abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have hftc : (∫ t in y..x, Real.cos t) = Real.sin x - Real.sin y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Real.hasDerivAt_sin t)
      (Real.continuous_cos.intervalIntegrable _ _)
  rw [← hftc, ← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := 1)
    (f := Real.cos) (fun t _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one t)
  simpa using h

lemma R2_pos (lam y : ℝ) : 0 < R2 lam y := by
  let M : ℝ := 2 * |lam| + 2
  have hbound : ∀ t, |2 * (1 - qFun lam t) * uSol lam t * uDeriv lam t| ≤ M * R2 lam t := by
    intro t
    have hq : |1 - qFun lam t| ≤ M := by
      unfold qFun
      have hp := pFun_bounds t
      have hpabs : |pFun t| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      calc |1 - (lam * pFun t - 1)| = |2 - lam * pFun t| := by ring_nf
        _ ≤ |2| + |lam * pFun t| := abs_sub _ _
        _ = 2 + |lam| * |pFun t| := by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul]
        _ ≤ 2 + |lam| * 2 := by nlinarith [abs_nonneg lam]
        _ = M := by ring
    have hsq : |2 * uSol lam t * uDeriv lam t| ≤ R2 lam t := by
      unfold R2
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [sq_nonneg (|uSol lam t| - |uDeriv lam t|), sq_abs (uSol lam t), sq_abs (uDeriv lam t)]
    have hrearr : 2 * (1 - qFun lam t) * uSol lam t * uDeriv lam t =
        (1 - qFun lam t) * (2 * uSol lam t * uDeriv lam t) := by ring
    rw [hrearr, abs_mul]
    exact mul_le_mul hq hsq (abs_nonneg _) (by positivity)
  rcases le_total 0 y with hy | hy
  · let f : ℝ → ℝ := fun t => Real.exp (M * t) * R2 lam t
    have hdf : ∀ t, HasDerivAt f
        (Real.exp (M * t) * (M * R2 lam t + 2 * (1 - qFun lam t) * uSol lam t * uDeriv lam t)) t := by
      intro t
      have he : HasDerivAt (fun s => Real.exp (M * s)) (Real.exp (M * t) * M) t := by
        have hlin : HasDerivAt (fun s => M * s) M t := by
          simpa using (hasDerivAt_id t).const_mul M
        exact hlin.exp
      exact (he.mul (hasDerivAt_R2 lam t)).congr_deriv (by ring)
    have hmono : MonotoneOn f (Icc 0 y) := by
      have hf' : Continuous (fun t =>
          Real.exp (M * t) * (M * R2 lam t + 2 * (1 - qFun lam t) * uSol lam t * uDeriv lam t)) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          ((continuous_const.mul (continuous_R2.comp (continuous_const.prodMk continuous_id))).add
            (((continuous_const.mul (continuous_const.sub
              (continuous_qFun.comp (continuous_const.prodMk continuous_id)))).mul
              (continuous_uSol_y lam)).mul (continuous_uDeriv_y lam)))
      exact my_monotoneOn_of_hasDerivAt_nonneg hf'.continuousOn (fun t _ => hdf t) fun t _ =>
        mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.mp (hbound t)).1])
    have h0 : f 0 ≤ f y := hmono ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
    have hf0 : f 0 = 1 := by simp [f, R2_zero]
    rw [hf0] at h0
    have hexp : 0 < Real.exp (M * y) := Real.exp_pos _
    nlinarith
  · let f : ℝ → ℝ := fun t => Real.exp (-M * t) * R2 lam t
    have hdf : ∀ t, HasDerivAt f
        (Real.exp (-M * t) * (-M * R2 lam t + 2 * (1 - qFun lam t) * uSol lam t * uDeriv lam t)) t := by
      intro t
      have he : HasDerivAt (fun s => Real.exp (-M * s)) (Real.exp (-M * t) * (-M)) t := by
        have hlin : HasDerivAt (fun s => -M * s) (-M) t := by
          simpa using (hasDerivAt_id t).const_mul (-M)
        exact hlin.exp
      exact (he.mul (hasDerivAt_R2 lam t)).congr_deriv (by ring)
    have hanti : AntitoneOn f (Icc y 0) := by
      have hf' : Continuous (fun t =>
          Real.exp (-M * t) * (-M * R2 lam t + 2 * (1 - qFun lam t) * uSol lam t * uDeriv lam t)) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          ((continuous_const.mul (continuous_R2.comp (continuous_const.prodMk continuous_id))).add
            (((continuous_const.mul (continuous_const.sub
              (continuous_qFun.comp (continuous_const.prodMk continuous_id)))).mul
              (continuous_uSol_y lam)).mul (continuous_uDeriv_y lam)))
      exact my_antitoneOn_of_hasDerivAt_nonpos hf'.continuousOn (fun t _ => hdf t) fun t _ =>
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [(abs_le.mp (hbound t)).2])
    have h0 : f 0 ≤ f y := hanti ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
    have hf0 : f 0 = 1 := by simp [f, R2_zero]
    rw [hf0] at h0
    have hexp : 0 < Real.exp (-M * y) := Real.exp_pos _
    nlinarith

def theta (lam y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..y, (uDeriv lam t ^ 2 + qFun lam t * uSol lam t ^ 2) / R2 lam t

lemma continuous_theta : Continuous (fun p : ℝ × ℝ => theta p.1 p.2) := by
  unfold theta
  exact continuous_intervalIntegral_prod
    (F := fun p : ℝ × ℝ => (uDeriv p.1 p.2 ^ 2 + qFun p.1 p.2 * uSol p.1 p.2 ^ 2) / R2 p.1 p.2)
    (((continuous_uDeriv.pow 2).add (continuous_qFun.mul (continuous_uSol.pow 2))).div
      continuous_R2 (fun p => (R2_pos p.1 p.2).ne'))

lemma continuous_theta_y (lam : ℝ) : Continuous (theta lam) := by
  have h : theta lam = (fun p : ℝ × ℝ => theta p.1 p.2) ∘ (fun y => (lam, y)) := rfl
  rw [h]
  exact continuous_theta.comp (continuous_const.prodMk continuous_id)

lemma theta_zero (lam : ℝ) : theta lam 0 = 0 := by
  simp [theta]

lemma hasDerivAt_theta (lam y : ℝ) :
    HasDerivAt (theta lam) ((uDeriv lam y ^ 2 + qFun lam y * uSol lam y ^ 2) / R2 lam y) y := by
  have hcont : Continuous (fun t => (uDeriv lam t ^ 2 + qFun lam t * uSol lam t ^ 2) / R2 lam t) :=
    (((continuous_uDeriv_y lam).pow 2).add
      ((continuous_qFun.comp (continuous_const.prodMk continuous_id)).mul
        ((continuous_uSol_y lam).pow 2))).div
      (continuous_R2.comp (continuous_const.prodMk continuous_id)) (fun t => (R2_pos lam t).ne')
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 y)) hcont.continuousAt

def amp (lam y : ℝ) : ℝ :=
  uDeriv lam y * Real.cos (theta lam y) + uSol lam y * Real.sin (theta lam y)

def errB (lam y : ℝ) : ℝ :=
  uSol lam y * Real.cos (theta lam y) - uDeriv lam y * Real.sin (theta lam y)

lemma errB_eq_zero (lam y : ℝ) : errB lam y = 0 := by
  let g : ℝ → ℝ := fun t => errB lam t ^ 2 / R2 lam t
  have hdg : ∀ t, HasDerivAt g 0 t := by
    intro t
    have hdth := hasDerivAt_theta lam t
    have hdcos : HasDerivAt (fun s => Real.cos (theta lam s))
        (-Real.sin (theta lam t) * ((uDeriv lam t ^ 2 + qFun lam t * uSol lam t ^ 2) / R2 lam t)) t :=
      (Real.hasDerivAt_cos (theta lam t)).comp t hdth
    have hdsin : HasDerivAt (fun s => Real.sin (theta lam s))
        (Real.cos (theta lam t) * ((uDeriv lam t ^ 2 + qFun lam t * uSol lam t ^ 2) / R2 lam t)) t :=
      (Real.hasDerivAt_sin (theta lam t)).comp t hdth
    have hdB := ((hasDerivAt_uSol lam t).mul hdcos).sub ((hasDerivAt_uDeriv lam t).mul hdsin)
    have hdg' := (hdB.pow 2).div (hasDerivAt_R2 lam t) (R2_pos lam t).ne'
    refine hdg'.congr_deriv ?_
    have hR : R2 lam t ≠ 0 := (R2_pos lam t).ne'
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
    field_simp
    unfold R2
    ring
  have hconst : g y = g 0 := is_const_of_deriv_eq_zero (fun t => (hdg t).differentiableAt)
    (fun t => (hdg t).deriv) y 0
  have hg0 : g 0 = 0 := by simp [g, errB, uSol_zero, theta_zero]
  rw [hg0] at hconst
  have hsq : errB lam y ^ 2 = 0 := (div_eq_zero_iff.mp hconst).resolve_right (R2_pos lam y).ne'
  exact sq_eq_zero_iff.mp hsq

lemma amp_sq (lam y : ℝ) : amp lam y ^ 2 = R2 lam y := by
  have hB := errB_eq_zero lam y
  have htrig := Real.sin_sq_add_cos_sq (theta lam y)
  unfold amp R2
  unfold errB at hB
  nlinarith [sq_nonneg (uSol lam y), sq_nonneg (uDeriv lam y)]

lemma amp_pos (lam y : ℝ) : 0 < amp lam y := by
  have hcont : Continuous (amp lam) :=
    ((continuous_uDeriv_y lam).mul (Real.continuous_cos.comp (continuous_theta_y lam))).add
    ((continuous_uSol_y lam).mul (Real.continuous_sin.comp (continuous_theta_y lam)))
  have hne : ∀ t, amp lam t ≠ 0 := fun t h => by
    have := amp_sq lam t
    rw [h, zero_pow two_ne_zero] at this
    linarith [R2_pos lam t]
  have h0 : 0 < amp lam 0 := by simp [amp, uSol_zero, uDeriv_zero, theta_zero]
  by_contra hle
  push Not at hle
  have hmem : (0 : ℝ) ∈ Icc (amp lam y) (amp lam 0) := ⟨hle, h0.le⟩
  have hmem' : (0 : ℝ) ∈ uIcc (amp lam 0) (amp lam y) := by
    rw [uIcc_comm, uIcc_of_le (hle.trans h0.le)]
    exact hmem
  obtain ⟨t, _, ht⟩ := intermediate_value_uIcc hcont.continuousOn hmem'
  exact hne t ht

lemma uSol_eq_amp_sin (lam y : ℝ) : uSol lam y = amp lam y * Real.sin (theta lam y) := by
  have hB := errB_eq_zero lam y
  have htrig := Real.sin_sq_add_cos_sq (theta lam y)
  unfold amp
  unfold errB at hB
  linear_combination Real.cos (theta lam y) * hB - uSol lam y * htrig

lemma uDeriv_eq_amp_cos (lam y : ℝ) : uDeriv lam y = amp lam y * Real.cos (theta lam y) := by
  have hB := errB_eq_zero lam y
  have htrig := Real.sin_sq_add_cos_sq (theta lam y)
  unfold amp
  unfold errB at hB
  linear_combination -Real.sin (theta lam y) * hB - uDeriv lam y * htrig

lemma hasDerivAt_theta_trig (lam y : ℝ) :
    HasDerivAt (theta lam) (Real.cos (theta lam y) ^ 2 + qFun lam y * Real.sin (theta lam y) ^ 2) y := by
  refine (hasDerivAt_theta lam y).congr_deriv ?_
  rw [uSol_eq_amp_sin, uDeriv_eq_amp_cos, ← amp_sq]
  have ha : amp lam y ≠ 0 := (amp_pos lam y).ne'
  field_simp

lemma theta_mono_lam {lam1 lam2 : ℝ} (hlam : lam1 ≤ lam2) {y : ℝ} (hy : 0 ≤ y) :
    theta lam1 y ≤ theta lam2 y := by
  let D : ℝ → ℝ := fun t => theta lam2 t - theta lam1 t
  let M : ℝ := 4 * |lam1| + 4
  have hDcont : Continuous D := (continuous_theta_y lam2).sub (continuous_theta_y lam1)
  have hdD : ∀ t, HasDerivAt D
      ((qFun lam2 t - qFun lam1 t) * Real.sin (theta lam2 t) ^ 2 +
        (qFun lam1 t - 1) * (Real.sin (theta lam2 t) ^ 2 - Real.sin (theta lam1 t) ^ 2)) t := by
    intro t
    refine ((hasDerivAt_theta_trig lam2 t).sub (hasDerivAt_theta_trig lam1 t)).congr_deriv ?_
    have h1 := Real.sin_sq_add_cos_sq (theta lam1 t)
    have h2 := Real.sin_sq_add_cos_sq (theta lam2 t)
    linear_combination h2 - h1
  have hDprime : ∀ t, -M * |D t| ≤ deriv D t := by
    intro t
    rw [(hdD t).deriv]
    have hqdiff : 0 ≤ (qFun lam2 t - qFun lam1 t) * Real.sin (theta lam2 t) ^ 2 := by
      have : qFun lam2 t - qFun lam1 t = (lam2 - lam1) * pFun t := by unfold qFun; ring
      rw [this]
      exact mul_nonneg (mul_nonneg (by linarith) (pFun_pos t).le) (sq_nonneg _)
    have hq1 : |qFun lam1 t - 1| ≤ 2 * |lam1| + 2 := by
      unfold qFun
      have hp := pFun_bounds t
      have hpabs : |pFun t| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      calc |lam1 * pFun t - 1 - 1| = |lam1 * pFun t - 2| := by ring_nf
        _ ≤ |lam1 * pFun t| + |2| := abs_sub _ _
        _ = |lam1| * |pFun t| + 2 := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ |lam1| * 2 + 2 := by nlinarith [abs_nonneg lam1]
        _ = 2 * |lam1| + 2 := by ring
    have hsin : |Real.sin (theta lam2 t) ^ 2 - Real.sin (theta lam1 t) ^ 2| ≤ 2 * |D t| := by
      have hfac : Real.sin (theta lam2 t) ^ 2 - Real.sin (theta lam1 t) ^ 2 =
          (Real.sin (theta lam2 t) - Real.sin (theta lam1 t)) *
          (Real.sin (theta lam2 t) + Real.sin (theta lam1 t)) := by ring
      rw [hfac, abs_mul]
      have h1 : |Real.sin (theta lam2 t) - Real.sin (theta lam1 t)| ≤ |D t| :=
        my_abs_sin_sub_sin_le _ _
      have h2 : |Real.sin (theta lam2 t) + Real.sin (theta lam1 t)| ≤ 2 := by
        calc |Real.sin (theta lam2 t) + Real.sin (theta lam1 t)|
            ≤ |Real.sin (theta lam2 t)| + |Real.sin (theta lam1 t)| := abs_add_le _ _
          _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
          _ = 2 := by norm_num
      calc |Real.sin (theta lam2 t) - Real.sin (theta lam1 t)| *
              |Real.sin (theta lam2 t) + Real.sin (theta lam1 t)|
          ≤ |D t| * 2 := mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
        _ = 2 * |D t| := by ring
    have hprod : |(qFun lam1 t - 1) * (Real.sin (theta lam2 t) ^ 2 - Real.sin (theta lam1 t) ^ 2)| ≤
        M * |D t| := by
      rw [abs_mul]
      calc |qFun lam1 t - 1| * |Real.sin (theta lam2 t) ^ 2 - Real.sin (theta lam1 t) ^ 2|
          ≤ (2 * |lam1| + 2) * (2 * |D t|) := mul_le_mul hq1 hsin (abs_nonneg _) (by positivity)
        _ = M * |D t| := by dsimp only [M]; ring
    linarith [(abs_le.mp hprod).1]
  by_contra hlt
  push Not at hlt
  have hDy : D y < 0 := sub_lt_zero.mpr hlt
  let S : Set ℝ := {t ∈ Icc 0 y | 0 ≤ D t}
  have hS0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hy⟩, by simp [D, theta_zero]⟩
  have hSbdd : BddAbove S := ⟨y, fun t ht => ht.1.2⟩
  have hSclosed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hDcont)
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hSclosed.csSup_mem ⟨0, hS0⟩ hSbdd
  have ht₀_lt : t₀ < y := lt_of_le_of_ne ht₀_mem.1.2 (fun heq => by linarith [ht₀_mem.2, heq ▸ hDy])
  have hDneg_on : ∀ t ∈ Ioc t₀ y, D t < 0 := by
    intro t ht
    by_contra hge
    push Not at hge
    have hmem : t ∈ S := ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, hge⟩
    have hle : t ≤ t₀ := le_csSup hSbdd hmem
    linarith [ht.1]
  have hDt₀ : D t₀ = 0 := by
    apply le_antisymm _ ht₀_mem.2
    have htend : Tendsto (fun n : ℕ => t₀ + (y - t₀) / (n + 1 : ℝ)) atTop (𝓝 t₀) := by
      have h0 : Tendsto (fun n : ℕ => (y - t₀) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat (y - t₀)).comp (tendsto_add_atTop_nat 1)
      have h0' : Tendsto (fun n : ℕ => (y - t₀) / (n + 1 : ℝ)) atTop (𝓝 0) := by
        simpa [Nat.cast_add, Nat.cast_one] using h0
      simpa using tendsto_const_nhds.add h0'
    have hDlim : Tendsto (fun n : ℕ => D (t₀ + (y - t₀) / (n + 1 : ℝ))) atTop (𝓝 (D t₀)) :=
      hDcont.continuousAt.tendsto.comp htend
    refine le_of_tendsto hDlim (Eventually.of_forall fun n => ?_)
    have hpos : (0 : ℝ) < (y - t₀) / (n + 1 : ℝ) := div_pos (by linarith) (by positivity)
    have hle1 : (y - t₀) / (n + 1 : ℝ) ≤ y - t₀ :=
      div_le_self (by linarith) (by norm_cast; omega)
    exact (hDneg_on _ ⟨by linarith, by linarith⟩).le
  let g : ℝ → ℝ := fun t => Real.exp (-M * t) * D t
  have hdg : ∀ t, HasDerivAt g (Real.exp (-M * t) * (deriv D t - M * D t)) t := by
    intro t
    have he : HasDerivAt (fun s => Real.exp (-M * s)) (Real.exp (-M * t) * (-M)) t := by
      have hlin : HasDerivAt (fun s => -M * s) (-M) t := by
        simpa using (hasDerivAt_id t).const_mul (-M)
      exact hlin.exp
    have hD' : HasDerivAt D (deriv D t) t := (hdD t).differentiableAt.hasDerivAt
    exact (he.mul hD').congr_deriv (by ring)
  have hg_mono : MonotoneOn g (Icc t₀ y) := by
    have hD'_eq : ∀ t, deriv D t =
        (qFun lam2 t - qFun lam1 t) * Real.sin (theta lam2 t) ^ 2 +
          (qFun lam1 t - 1) * (Real.sin (theta lam2 t) ^ 2 - Real.sin (theta lam1 t) ^ 2) :=
      fun t => (hdD t).deriv
    have hD'_cont : Continuous (deriv D) := by
      rw [show deriv D = fun t =>
          (qFun lam2 t - qFun lam1 t) * Real.sin (theta lam2 t) ^ 2 +
            (qFun lam1 t - 1) * (Real.sin (theta lam2 t) ^ 2 - Real.sin (theta lam1 t) ^ 2) from
        funext hD'_eq]
      exact (((continuous_qFun.comp (continuous_const.prodMk continuous_id)).sub
          (continuous_qFun.comp (continuous_const.prodMk continuous_id))).mul
          ((Real.continuous_sin.comp (continuous_theta_y lam2)).pow 2)).add
        (((continuous_qFun.comp (continuous_const.prodMk continuous_id)).sub continuous_const).mul
          (((Real.continuous_sin.comp (continuous_theta_y lam2)).pow 2).sub
            ((Real.continuous_sin.comp (continuous_theta_y lam1)).pow 2)))
    have hg'_cont : Continuous (fun t => Real.exp (-M * t) * (deriv D t - M * D t)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hD'_cont.sub (continuous_const.mul hDcont))
    refine my_monotoneOn_of_hasDerivAt_nonneg hg'_cont.continuousOn (fun t _ => hdg t) fun t ht => ?_
    have hDt_le : D t ≤ 0 := by
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · exact hDt₀.le
      · exact (hDneg_on t ⟨hlt, ht.2⟩).le
    have habs : |D t| = -D t := abs_of_nonpos hDt_le
    have hp := hDprime t
    rw [habs] at hp
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hgle : g t₀ ≤ g y := hg_mono ⟨le_rfl, ht₀_lt.le⟩ ⟨ht₀_lt.le, le_rfl⟩ ht₀_lt.le
  have hgt0 : g t₀ = 0 := by simp [g, hDt₀]
  have hgy : g y < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hDy
  linarith

lemma theta_two_sub_one_approx {lam : ℝ} (hlam : 1 < lam) :
    |(theta lam 2 - theta lam 1) - Real.sqrt (lam - 1)| < Real.pi := by
  let om : ℝ := Real.sqrt (lam - 1)
  have hω_pos : 0 < om := Real.sqrt_pos.mpr (by linarith)
  have hω_sq : om ^ 2 = lam - 1 := Real.sq_sqrt (by linarith)
  let v : ℝ → ℝ := fun t =>
    uSol lam 1 * Real.cos (om * (t - 1)) + (uDeriv lam 1 / om) * Real.sin (om * (t - 1))
  let v' : ℝ → ℝ := fun t =>
    -om * uSol lam 1 * Real.sin (om * (t - 1)) + uDeriv lam 1 * Real.cos (om * (t - 1))
  have hdv : ∀ t, HasDerivAt v (v' t) t := by
    intro t
    have hlin : HasDerivAt (fun s => om * (s - 1)) om t := by
      simpa using ((hasDerivAt_id t).sub_const 1).const_mul om
    have h1 := ((Real.hasDerivAt_cos (om * (t - 1))).comp t hlin).const_mul (uSol lam 1)
    have h2 := ((Real.hasDerivAt_sin (om * (t - 1))).comp t hlin).const_mul (uDeriv lam 1 / om)
    refine (h1.add h2).congr_deriv ?_
    dsimp only [v']
    have hω0 : om ≠ 0 := hω_pos.ne'
    field_simp
  have hdv' : ∀ t, HasDerivAt v' (-(om ^ 2 * v t)) t := by
    intro t
    have hlin : HasDerivAt (fun s => om * (s - 1)) om t := by
      simpa using ((hasDerivAt_id t).sub_const 1).const_mul om
    have h1 := ((Real.hasDerivAt_sin (om * (t - 1))).comp t hlin).const_mul (-om * uSol lam 1)
    have h2 := ((Real.hasDerivAt_cos (om * (t - 1))).comp t hlin).const_mul (uDeriv lam 1)
    refine (h1.add h2).congr_deriv ?_
    dsimp only [v]
    have hω0 : om ≠ 0 := hω_pos.ne'
    field_simp
    ring
  let diffE : ℝ → ℝ := fun t => (uSol lam t - v t) ^ 2 + ((uDeriv lam t - v' t) / om) ^ 2
  have hddiffE : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt diffE 0 t := by
    intro t ht
    have hq : qFun lam t = om ^ 2 := by
      unfold qFun
      rw [pFun_eq_one_of_ge_half (by linarith [ht.1]), mul_one, hω_sq]
    have hd1 := ((hasDerivAt_uSol lam t).sub (hdv t)).pow 2
    have hd2 := (((hasDerivAt_uDeriv lam t).sub (hdv' t)).div_const om).pow 2
    refine (hd1.add hd2).congr_deriv ?_
    simp only [Pi.sub_apply]
    rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one, hq]
    have hω0 : om ≠ 0 := hω_pos.ne'
    field_simp [hω0]
    ring
  have hdiffE_zero : ∀ t ∈ Icc (1 : ℝ) 2, diffE t = 0 := by
    have hmono : MonotoneOn diffE (Icc (1 : ℝ) 2) :=
      my_monotoneOn_of_hasDerivAt_nonneg continuousOn_const hddiffE (fun _ _ => le_rfl)
    have hanti : AntitoneOn diffE (Icc (1 : ℝ) 2) :=
      my_antitoneOn_of_hasDerivAt_nonpos continuousOn_const hddiffE (fun _ _ => le_rfl)
    have h1 : diffE 1 = 0 := by simp [diffE, v, v']
    intro t ht
    have hle := hmono ⟨le_rfl, by norm_num⟩ ht ht.1
    have hge := hanti ⟨le_rfl, by norm_num⟩ ht ht.1
    linarith
  have huv : ∀ t ∈ Icc (1 : ℝ) 2, uSol lam t = v t ∧ uDeriv lam t = v' t := by
    intro t ht
    have hz := hdiffE_zero t ht
    dsimp only [diffE] at hz
    have h1 : (uSol lam t - v t) ^ 2 = 0 := by nlinarith [sq_nonneg (uSol lam t - v t), sq_nonneg ((uDeriv lam t - v' t) / om)]
    have h2 : ((uDeriv lam t - v' t) / om) ^ 2 = 0 := by nlinarith [sq_nonneg (uSol lam t - v t), sq_nonneg ((uDeriv lam t - v' t) / om)]
    have hu : uSol lam t = v t := sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
    have hdu : uDeriv lam t = v' t := by
      have := (div_eq_zero_iff.mp (sq_eq_zero_iff.mp h2)).resolve_right hω_pos.ne'
      exact sub_eq_zero.mp this
    exact ⟨hu, hdu⟩
  let z : ℂ := ⟨uDeriv lam 1 / om, uSol lam 1⟩
  have hz_ne : z ≠ 0 := by
    intro hz
    have hre : uDeriv lam 1 / om = 0 := by simpa [z] using congr_arg Complex.re hz
    have him : uSol lam 1 = 0 := by simpa [z] using congr_arg Complex.im hz
    have hdu : uDeriv lam 1 = 0 := (div_eq_zero_iff.mp hre).resolve_right hω_pos.ne'
    have hR := R2_pos lam 1
    unfold R2 at hR
    rw [him, hdu] at hR
    norm_num at hR
  let C : ℝ := ‖z‖
  have hC_pos : 0 < C := norm_pos_iff.mpr hz_ne
  let φ₀ : ℝ := z.arg
  have hCcos : C * Real.cos φ₀ = uDeriv lam 1 / om := by
    have h := Complex.cos_arg hz_ne
    have hre : z.re = uDeriv lam 1 / om := rfl
    rw [hre] at h
    dsimp only [C, φ₀]
    rw [h, mul_div_cancel₀ _ hC_pos.ne']
  have hCsin : C * Real.sin φ₀ = uSol lam 1 := by
    have h := Complex.sin_arg z
    have him : z.im = uSol lam 1 := rfl
    rw [him] at h
    dsimp only [C, φ₀]
    rw [h, mul_div_cancel₀ _ hC_pos.ne']
  let ψ : ℝ → ℝ := fun t => φ₀ + om * (t - 1)
  have hcos_pos : ∀ t ∈ Icc (1 : ℝ) 2, 0 < Real.cos (theta lam t - ψ t) := by
    intro t ht
    have ⟨hu, hdu⟩ := huv t ht
    have hu_psi : uSol lam t = C * Real.sin (ψ t) := by
      rw [hu]
      dsimp only [v, ψ]
      rw [Real.sin_add]
      linear_combination -(Real.cos (om * (t - 1)) * hCsin) - Real.sin (om * (t - 1)) * hCcos
    have hdu_psi : uDeriv lam t = om * C * Real.cos (ψ t) := by
      rw [hdu]
      dsimp only [v', ψ]
      rw [Real.cos_add]
      have hω0 : om ≠ 0 := hω_pos.ne'
      have hCcos' : om * C * Real.cos φ₀ = uDeriv lam 1 := by
        calc om * C * Real.cos φ₀ = om * (C * Real.cos φ₀) := by ring
          _ = om * (uDeriv lam 1 / om) := by rw [hCcos]
          _ = uDeriv lam 1 := mul_div_cancel₀ _ hω0
      linear_combination -(Real.cos (om * (t - 1)) * hCcos') + om * Real.sin (om * (t - 1)) * hCsin
    have ha_pos := amp_pos lam t
    have hcos_eq : Real.cos (theta lam t - ψ t) =
        (uDeriv lam t ^ 2 / om + uSol lam t ^ 2) / (amp lam t * C) := by
      rw [Real.cos_sub]
      have h1 : Real.cos (theta lam t) = uDeriv lam t / amp lam t := by
        rw [uDeriv_eq_amp_cos, mul_div_cancel_left₀ _ ha_pos.ne']
      have h2 : Real.sin (theta lam t) = uSol lam t / amp lam t := by
        rw [uSol_eq_amp_sin, mul_div_cancel_left₀ _ ha_pos.ne']
      have h3 : Real.cos (ψ t) = uDeriv lam t / (om * C) := by
        rw [hdu_psi, mul_div_cancel_left₀ _ (mul_pos hω_pos hC_pos).ne']
      have h4 : Real.sin (ψ t) = uSol lam t / C := by
        rw [hu_psi, mul_div_cancel_left₀ _ hC_pos.ne']
      rw [h1, h2, h3, h4]
      have ha0 : amp lam t ≠ 0 := ha_pos.ne'
      have hC0 : C ≠ 0 := hC_pos.ne'
      have hω0 : om ≠ 0 := hω_pos.ne'
      field_simp
    rw [hcos_eq]
    refine div_pos ?_ (mul_pos ha_pos hC_pos)
    have hR := R2_pos lam t
    unfold R2 at hR
    rcases eq_or_lt_of_le (sq_nonneg (uSol lam t)) with h0 | hpos
    · have hu0 : uSol lam t ^ 2 = 0 := h0.symm
      have hdu_pos : 0 < uDeriv lam t ^ 2 := by linarith
      have : 0 < uDeriv lam t ^ 2 / om := div_pos hdu_pos hω_pos
      linarith
    · have : 0 ≤ uDeriv lam t ^ 2 / om := div_nonneg (sq_nonneg _) hω_pos.le
      linarith
  let h : ℝ → ℝ := fun t => theta lam t - ψ t
  have hh_cont : Continuous h :=
    (continuous_theta_y lam).sub
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
  have hdiff_eq : h 2 - h 1 = (theta lam 2 - theta lam 1) - om := by
    dsimp only [h, ψ]; ring
  rw [← hdiff_eq]
  by_contra hge
  push Not at hge
  let m : ℤ := ⌊min (h 1) (h 2) / Real.pi - 1 / 2⌋ + 1
  let x₀ : ℝ := ((m : ℝ) + 1 / 2) * Real.pi
  have hpi := Real.pi_pos
  have hx_gt : min (h 1) (h 2) < x₀ := by
    have hlt : min (h 1) (h 2) / Real.pi - 1 / 2 < (m : ℝ) := by
      dsimp only [m]; push_cast; exact Int.lt_floor_add_one _
    have hlt2 : min (h 1) (h 2) / Real.pi < (m : ℝ) + 1 / 2 := by linarith
    have := (div_lt_iff₀ hpi).mp hlt2
    dsimp only [x₀]
    linarith
  have hx_le : x₀ ≤ max (h 1) (h 2) := by
    have hle : (m : ℝ) ≤ min (h 1) (h 2) / Real.pi + 1 / 2 := by
      dsimp only [m]
      push_cast
      have := Int.floor_le (min (h 1) (h 2) / Real.pi - 1 / 2)
      linarith
    have hle2 : ((m : ℝ) + 1 / 2) * Real.pi ≤ (min (h 1) (h 2) / Real.pi + 1) * Real.pi := by
      nlinarith
    have hdiv : (min (h 1) (h 2) / Real.pi + 1) * Real.pi = min (h 1) (h 2) + Real.pi := by
      field_simp
    have hmax : min (h 1) (h 2) + |h 2 - h 1| = max (h 1) (h 2) := by
      rcases le_total (h 1) (h 2) with h12 | h21
      · rw [min_eq_left h12, max_eq_right h12, abs_of_nonneg (by linarith)]; ring
      · rw [min_eq_right h21, max_eq_left h21, abs_of_nonpos (by linarith)]; ring
    dsimp only [x₀]
    linarith
  have hx_mem : x₀ ∈ uIcc (h 1) (h 2) := ⟨hx_gt.le, hx_le⟩
  obtain ⟨t, ht, hht⟩ := intermediate_value_uIcc (a := (1 : ℝ)) (b := 2) hh_cont.continuousOn hx_mem
  rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
  have hc0 : Real.cos (h t) = 0 := by
    rw [hht]
    dsimp only [x₀]
    rw [add_mul, one_div_mul_eq_div, Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]
  linarith [hcos_pos t ht]

lemma exists_eigenvalue_in_Icc {lam1 lam2 : ℝ} (h1 : 1 < lam1) (h12 : lam1 ≤ lam2)
    (hgap : 3 * Real.pi ≤ Real.sqrt (lam2 - 1) - Real.sqrt (lam1 - 1)) :
    ∃ lam ∈ Icc lam1 lam2, uSol lam 2 = 0 := by
  have h1_approx := theta_two_sub_one_approx h1
  have h2_approx := theta_two_sub_one_approx (lt_of_lt_of_le h1 h12)
  have hmono := theta_mono_lam h12 (by norm_num : (0 : ℝ) ≤ 1)
  have hdiff : Real.pi < theta lam2 2 - theta lam1 2 := by
    have h1u := (abs_lt.mp h1_approx).2
    have h2l := (abs_lt.mp h2_approx).1
    linarith
  let n : ℤ := ⌊theta lam1 2 / Real.pi⌋ + 1
  have hpi := Real.pi_pos
  have hn_gt : theta lam1 2 < (n : ℝ) * Real.pi := by
    have hlt : theta lam1 2 / Real.pi < (n : ℝ) := by
      dsimp only [n]; push_cast; exact Int.lt_floor_add_one _
    exact (div_lt_iff₀ hpi).mp hlt
  have hn_lt : (n : ℝ) * Real.pi < theta lam2 2 := by
    have hle : (n : ℝ) ≤ theta lam1 2 / Real.pi + 1 := by
      dsimp only [n]; push_cast
      linarith [Int.floor_le (theta lam1 2 / Real.pi)]
    have hmul : (n : ℝ) * Real.pi ≤ (theta lam1 2 / Real.pi + 1) * Real.pi := by nlinarith
    have hdiv : (theta lam1 2 / Real.pi + 1) * Real.pi = theta lam1 2 + Real.pi := by field_simp
    linarith
  have hcont : ContinuousOn (fun lam => theta lam 2) (Icc lam1 lam2) :=
    (continuous_theta.comp (continuous_id.prodMk continuous_const)).continuousOn
  obtain ⟨lam, hlam, hth⟩ := intermediate_value_Icc h12 hcont ⟨hn_gt.le, hn_lt.le⟩
  dsimp only at hth
  refine ⟨lam, hlam, ?_⟩
  rw [uSol_eq_amp_sin, hth, Real.sin_int_mul_pi, mul_zero]

/-! ### Part 5: Normalization, Floquet resonance, and minimal amplitude contradiction -/

lemma integral_uSol_sq_div_c_pos (lam : ℝ) :
    0 < ∫ y in (0 : ℝ)..2, uSol lam y ^ 2 / cFun y := by
  let f : ℝ → ℝ := fun y => uSol lam y ^ 2 / cFun y
  have hf_cont : Continuous f :=
    ((continuous_uSol_y lam).pow 2).div continuous_cFun (fun y => (cFun_pos y).ne')
  have hf_nn : ∀ y, 0 ≤ f y := fun y => div_nonneg (sq_nonneg _) (cFun_pos y).le
  have hu'0 : uDeriv lam 0 = 1 := uDeriv_zero lam
  have hnhds : {t : ℝ | 1 / 2 < uDeriv lam t} ∈ 𝓝 (0 : ℝ) :=
    (continuous_uDeriv_y lam).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by linarith))
  rw [Metric.mem_nhds_iff] at hnhds
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hnhds
  let δ : ℝ := min (δ₀ / 2) (1 / 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
  have huδ_pos : 0 < uSol lam δ := by
    have hftc : (∫ t in (0 : ℝ)..δ, uDeriv lam t) = uSol lam δ - uSol lam 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_uSol lam t)
        ((continuous_uDeriv_y lam).intervalIntegrable _ _)
    have hge : (∫ t in (0 : ℝ)..δ, (1 / 2 : ℝ)) ≤ ∫ t in (0 : ℝ)..δ, uDeriv lam t := by
      refine intervalIntegral.integral_mono_on hδ_pos.le intervalIntegrable_const
        ((continuous_uDeriv_y lam).intervalIntegrable _ _) fun t ht => ?_
      have hdist : dist t 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        have : δ ≤ δ₀ / 2 := min_le_left _ _
        linarith [ht.2]
      exact (hδ₀ hdist).le
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hge
    rw [uSol_zero, sub_zero] at hftc
    linarith
  have hfδ_pos : 0 < f δ := div_pos (pow_pos huδ_pos 2) (cFun_pos δ)
  have hf_nhds : {t : ℝ | f δ / 2 < f t} ∈ 𝓝 δ :=
    hf_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by linarith))
  rw [Metric.mem_nhds_iff] at hf_nhds
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hf_nhds
  let r : ℝ := min (r₀ / 2) (δ / 2)
  have hr_pos : 0 < r := by positivity
  have h0_le : 0 ≤ δ - r := by have : r ≤ δ / 2 := min_le_right _ _; linarith
  have hsub_le : δ - r ≤ δ + r := by linarith
  have hadd_le : δ + r ≤ 2 := by have : r ≤ δ / 2 := min_le_right _ _; linarith
  have hsplit : (∫ y in (0 : ℝ)..2, f y) =
      (∫ y in (0 : ℝ)..(δ - r), f y) + (∫ y in (δ - r)..(δ + r), f y) +
      (∫ y in (δ + r)..2, f y) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) 0 (δ - r))
      (hf_cont.intervalIntegrable (μ := volume) (δ - r) (δ + r))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) 0 (δ + r))
      (hf_cont.intervalIntegrable (μ := volume) (δ + r) 2)
    linarith
  have hI1 : 0 ≤ ∫ y in (0 : ℝ)..(δ - r), f y :=
    intervalIntegral.integral_nonneg h0_le (fun y _ => hf_nn y)
  have hI3 : 0 ≤ ∫ y in (δ + r)..2, f y :=
    intervalIntegral.integral_nonneg hadd_le (fun y _ => hf_nn y)
  have hI2 : (2 * r) * (f δ / 2) ≤ ∫ y in (δ - r)..(δ + r), f y := by
    have hge : (∫ _ in (δ - r)..(δ + r), (f δ / 2 : ℝ)) ≤ ∫ y in (δ - r)..(δ + r), f y := by
      refine intervalIntegral.integral_mono_on hsub_le intervalIntegrable_const
        (hf_cont.intervalIntegrable _ _) fun t ht => ?_
      have hdist : dist t δ < r₀ := by
        rw [Real.dist_eq, abs_lt]
        have : r ≤ r₀ / 2 := min_le_left _ _
        constructor <;> linarith [ht.1, ht.2]
      exact (hr₀ hdist).le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hge
    linarith
  have hprod_pos : 0 < (2 * r) * (f δ / 2) := by positivity
  linarith

lemma normalizedMode_of_uSol {lam : ℝ} (hzero : uSol lam 2 = 0) :
    let I := ∫ y in (0 : ℝ)..2, uSol lam y ^ 2 / cFun y
    let sc := (Real.sqrt I)⁻¹
    OMA.S_arxiv_2212_05872.IsNormalizedMode 2 cFun 1 lam (fun y => sc * uSol lam y) := by
  intro I sc
  have hI_pos : 0 < I := integral_uSol_sq_div_c_pos lam
  have hsqI : Real.sqrt I ^ 2 = I := Real.sq_sqrt hI_pos.le
  let slab : Set ℝ := Icc (0 : ℝ) 2
  have huniq : UniqueDiffOn ℝ slab := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2)
  refine ⟨(contDiff_const.mul (contDiff_uSol lam)).contDiffOn, ?_, ?_, ?_, ?_⟩
  · simp [uSol_zero]
  · simp [hzero]
  · have hfun : (fun y : ℝ => (sc * uSol lam y) ^ 2 / cFun y) =
        fun y => sc ^ 2 * (uSol lam y ^ 2 / cFun y) := by ext y; ring
    rw [hfun, intervalIntegral.integral_const_mul]
    have hsc2 : sc ^ 2 = I⁻¹ := by
      dsimp only [sc]
      rw [inv_pow, hsqI]
    rw [hsc2, inv_mul_cancel₀ hI_pos.ne']
  · intro y hy
    have hder1 : ∀ z ∈ slab, derivWithin (fun t => sc * uSol lam t) slab z = sc * uDeriv lam z := by
      intro z hz
      exact ((hasDerivAt_uSol lam z).const_mul sc).hasDerivWithinAt.derivWithin (huniq z hz)
    have hcongr : derivWithin (fun z => derivWithin (fun t => sc * uSol lam t) slab z) slab y =
        derivWithin (fun z => sc * uDeriv lam z) slab y :=
      derivWithin_congr hder1 (hder1 y (Ioo_subset_Icc_self hy))
    have hder2 : derivWithin (fun z => sc * uDeriv lam z) slab y =
        sc * (-(qFun lam y * uSol lam y)) :=
      ((hasDerivAt_uDeriv lam y).const_mul sc).hasDerivWithinAt.derivWithin
        (huniq y (Ioo_subset_Icc_self hy))
    rw [hcongr, hder2]
    unfold qFun cFun
    have hp0 : pFun y ≠ 0 := (pFun_pos y).ne'
    field_simp
    ring

/-! #### Elementary trig integrals over one period T = π / om -/

lemma int_sin_two_period {om T : ℝ} (hom : 0 < om) (hT : om * T = Real.pi) (s0 : ℝ) :
    (∫ s in s0..(s0 + T), Real.sin (2 * om * s)) = 0 := by
  have hanti : ∀ s ∈ uIcc s0 (s0 + T),
      HasDerivAt (fun t => -Real.cos (2 * om * t) / (2 * om)) (Real.sin (2 * om * s)) s := by
    intro s _
    have hlin : HasDerivAt (fun t => 2 * om * t) (2 * om) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * om)
    refine ((hlin.cos.neg).div_const (2 * om)).congr_deriv ?_
    have hne : 2 * om ≠ 0 := by positivity
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  have harg : 2 * om * (s0 + T) = 2 * om * s0 + 2 * Real.pi := by linarith
  rw [harg, Real.cos_add_two_pi, sub_self]

lemma int_cos_two_period {om T : ℝ} (hom : 0 < om) (hT : om * T = Real.pi) (s0 : ℝ) :
    (∫ s in s0..(s0 + T), Real.cos (2 * om * s)) = 0 := by
  have hanti : ∀ s ∈ uIcc s0 (s0 + T),
      HasDerivAt (fun t => Real.sin (2 * om * t) / (2 * om)) (Real.cos (2 * om * s)) s := by
    intro s _
    have hlin : HasDerivAt (fun t => 2 * om * t) (2 * om) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * om)
    refine (hlin.sin.div_const (2 * om)).congr_deriv ?_
    have hne : 2 * om ≠ 0 := by positivity
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  have harg : 2 * om * (s0 + T) = 2 * om * s0 + 2 * Real.pi := by linarith
  rw [harg, Real.sin_add_two_pi, sub_self]

lemma int_sin_four_period {om T : ℝ} (hom : 0 < om) (hT : om * T = Real.pi) (s0 : ℝ) :
    (∫ s in s0..(s0 + T), Real.sin (4 * om * s)) = 0 := by
  have hanti : ∀ s ∈ uIcc s0 (s0 + T),
      HasDerivAt (fun t => -Real.cos (4 * om * t) / (4 * om)) (Real.sin (4 * om * s)) s := by
    intro s _
    have hlin : HasDerivAt (fun t => 4 * om * t) (4 * om) s := by
      simpa using (hasDerivAt_id s).const_mul (4 * om)
    refine ((hlin.cos.neg).div_const (4 * om)).congr_deriv ?_
    have hne : 4 * om ≠ 0 := by positivity
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  have harg : 4 * om * (s0 + T) = (4 * om * s0 + 2 * Real.pi) + 2 * Real.pi := by linarith
  rw [harg, Real.cos_add_two_pi, Real.cos_add_two_pi, sub_self]

lemma int_sin_cos_two_period {om T : ℝ} (hom : 0 < om) (hT : om * T = Real.pi) (s0 : ℝ) :
    (∫ s in s0..(s0 + T), Real.sin (2 * om * s) * Real.cos (2 * om * s)) = 0 := by
  have hfun : (fun s => Real.sin (2 * om * s) * Real.cos (2 * om * s)) =
      fun s => (1 / 2 : ℝ) * Real.sin (4 * om * s) := by
    ext s
    have h := Real.sin_two_mul (2 * om * s)
    rw [show 2 * (2 * om * s) = 4 * om * s by ring] at h
    linarith
  rw [hfun, intervalIntegral.integral_const_mul, int_sin_four_period hom hT s0, mul_zero]

lemma int_sin_sq_two_period {om T : ℝ} (hom : 0 < om) (hT : om * T = Real.pi) (s0 : ℝ) :
    (∫ s in s0..(s0 + T), Real.sin (2 * om * s) ^ 2) = T / 2 := by
  have hanti : ∀ s ∈ uIcc s0 (s0 + T),
      HasDerivAt (fun t => t / 2 - Real.sin (4 * om * t) / (8 * om))
        (Real.sin (2 * om * s) ^ 2) s := by
    intro s _
    have ha : HasDerivAt (fun t => t / 2) (1 / 2) s := (hasDerivAt_id s).div_const 2
    have hlin : HasDerivAt (fun t => 4 * om * t) (4 * om) s := by
      simpa using (hasDerivAt_id s).const_mul (4 * om)
    have hb := hlin.sin.div_const (8 * om)
    refine (ha.sub hb).congr_deriv ?_
    have hne : om ≠ 0 := hom.ne'
    have hcos : Real.cos (4 * om * s) = 1 - 2 * Real.sin (2 * om * s) ^ 2 := by
      have h1 := Real.cos_two_mul (2 * om * s)
      have h2 := Real.sin_sq_add_cos_sq (2 * om * s)
      rw [show 2 * (2 * om * s) = 4 * om * s by ring] at h1
      linarith
    rw [hcos]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _)]
  have harg : 4 * om * (s0 + T) = (4 * om * s0 + 2 * Real.pi) + 2 * Real.pi := by linarith
  rw [harg, Real.sin_add_two_pi, Real.sin_add_two_pi]
  ring

lemma integral_sum_periods {f : ℝ → ℝ} (hf : Continuous f) (s0 T : ℝ) (n : ℕ) :
    (∫ s in s0..(s0 + (n : ℝ) * T), f s) =
      ∑ j ∈ Finset.range n, ∫ s in (s0 + (j : ℝ) * T)..(s0 + ((j + 1 : ℕ) : ℝ) * T), f s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm

/-! #### Spectral window parameters and numeric bounds -/

def deltaSeq (k : ℕ) : ℝ := (epsSeq k / 20) * omegaSeq k
def om1Seq (k : ℕ) : ℝ := omegaSeq k - deltaSeq k
def om2Seq (k : ℕ) : ℝ := omegaSeq k + deltaSeq k
def lam1Seq (k : ℕ) : ℝ := om1Seq k ^ 2 + 1
def lam2Seq (k : ℕ) : ℝ := om2Seq k ^ 2 + 1

lemma three_le_pi : (3 : ℝ) ≤ Real.pi := by
  have h1 := my_abs_sin_sub_sin_le (Real.pi / 6) 0
  rw [Real.sin_pi_div_six, Real.sin_zero, sub_zero, sub_zero,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (by positivity)] at h1
  linarith

lemma pi_lt_four : Real.pi < 4 := by
  have hg3 : ∀ x ∈ Icc (0 : ℝ) 2, Real.sin x - x ≤ 0 := by
    have hanti : AntitoneOn (fun x => Real.sin x - x) (Icc (0 : ℝ) 2) :=
      my_antitoneOn_of_hasDerivAt_nonpos
        (Real.continuous_cos.sub continuous_const).continuousOn
        (fun t _ => (Real.hasDerivAt_sin t).sub (hasDerivAt_id t))
        (fun t _ => by simp only [Pi.sub_apply]; linarith [Real.cos_le_one t])
    intro x hx
    have h := hanti ⟨le_rfl, by norm_num⟩ hx hx.1
    simpa using h
  have hg2 : ∀ x ∈ Icc (0 : ℝ) 2, 1 - Real.cos x - x ^ 2 / 2 ≤ 0 := by
    have hanti : AntitoneOn (fun x => 1 - Real.cos x - x ^ 2 / 2) (Icc (0 : ℝ) 2) :=
      my_antitoneOn_of_hasDerivAt_nonpos
        (Real.continuous_sin.sub continuous_id).continuousOn
        (fun t _ => by
          have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).sub
            ((hasDerivAt_pow 2 t).div_const 2)
          exact h1.congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring))
        (fun t ht => hg3 t ht)
    intro x hx
    have h := hanti ⟨le_rfl, by norm_num⟩ hx hx.1
    simpa using h
  have hg1 : ∀ x ∈ Icc (0 : ℝ) 2, x - Real.sin x - x ^ 3 / 6 ≤ 0 := by
    have hanti : AntitoneOn (fun x => x - Real.sin x - x ^ 3 / 6) (Icc (0 : ℝ) 2) :=
      my_antitoneOn_of_hasDerivAt_nonpos
        ((continuous_const.sub Real.continuous_cos).sub ((continuous_pow 2).div_const 2)).continuousOn
        (fun t _ => by
          have h1 := ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t)).sub
            ((hasDerivAt_pow 3 t).div_const 6)
          exact h1.congr_deriv (by simp only [Pi.sub_apply]; ring))
        (fun t ht => hg2 t ht)
    intro x hx
    have h := hanti ⟨le_rfl, by norm_num⟩ hx hx.1
    simpa using h
  have hg0 : ∀ x ∈ Icc (0 : ℝ) 2, Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24) ≤ 0 := by
    have hanti : AntitoneOn (fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)) (Icc (0 : ℝ) 2) :=
      my_antitoneOn_of_hasDerivAt_nonpos
        ((continuous_id.sub Real.continuous_sin).sub ((continuous_pow 3).div_const 6)).continuousOn
        (fun t _ => by
          have h1 := (Real.hasDerivAt_cos t).sub
            (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
              ((hasDerivAt_pow 4 t).div_const 24))
          exact h1.congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring))
        (fun t ht => hg1 t ht)
    intro x hx
    have h := hanti ⟨le_rfl, by norm_num⟩ hx hx.1
    simpa using h
  have hcos2 : Real.cos 2 < 0 := by
    have h := hg0 2 ⟨by norm_num, le_rfl⟩
    norm_num at h
    linarith
  by_contra hge
  push Not at hge
  have hnn : 0 ≤ Real.cos 2 :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  linarith

lemma omegaSeq_ge (k : ℕ) : 100000 ≤ omegaSeq k := by
  unfold omegaSeq NSeq HSeq LSeq
  have hpi : (3 : ℝ) ≤ Real.pi := three_le_pi
  have hpow1 : (8192 : ℝ) ≤ (2 : ℝ) ^ (k + 13) := by
    have h1 : (2 : ℕ) ^ 13 ≤ 2 ^ (k + 13) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (8192 : ℕ) ≤ 2 ^ (k + 13) := by simpa using h1
    exact_mod_cast h2
  have hL_le : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 4 := by
    calc (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  have hL_pos : 0 < (1 / 2 : ℝ) ^ (k + 2) := by positivity
  have hN_ge : (80 * 8192 : ℝ) ≤ ((2 * ((4 * k + 40) * 2 ^ (k + 13)) : ℕ) : ℝ) := by
    push_cast
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  rw [le_div_iff₀ hL_pos]
  nlinarith

lemma deltaSeq_ge (k : ℕ) : 2 * Real.pi ≤ deltaSeq k := by
  unfold deltaSeq epsSeq omegaSeq NSeq HSeq LSeq
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpow_one : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  have hL_le : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 4 := by
    calc (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  have hL_pos : 0 < (1 / 2 : ℝ) ^ (k + 2) := by positivity
  have hsimpl :
      1 / 2000 * (1 / 2 : ℝ) ^ k / 20 *
        (2 * Real.pi * ((2 * ((4 * k + 40) * 2 ^ (k + 13)) : ℕ) : ℝ) / (1 / 2 : ℝ) ^ (k + 2)) =
      Real.pi * (4 * (4 * (k : ℝ) + 40) * 8192 / 40000) / (1 / 2 : ℝ) ^ (k + 2) := by
    push_cast
    rw [pow_add]
    have h213 : (2 : ℝ) ^ 13 = 8192 := by norm_num
    rw [h213]
    have hfac :
        1 / 2000 * (1 / 2 : ℝ) ^ k / 20 *
          (2 * Real.pi * (2 * ((4 * (k : ℝ) + 40) * (2 ^ k * 8192))) / (1 / 2 : ℝ) ^ (k + 2)) =
        ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k) *
          (Real.pi * (4 * (4 * (k : ℝ) + 40) * 8192 / 40000) / (1 / 2 : ℝ) ^ (k + 2)) := by ring
    rw [hfac, hpow_one, one_mul]
  rw [hsimpl, le_div_iff₀ hL_pos]
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

lemma om1Seq_ge (k : ℕ) : (19 / 20 : ℝ) * omegaSeq k ≤ om1Seq k := by
  unfold om1Seq deltaSeq
  have he := epsSeq_le k
  have hom := omegaSeq_pos k
  nlinarith

lemma om1Seq_gt_two (k : ℕ) : 2 < om1Seq k := by
  linarith [om1Seq_ge k, omegaSeq_ge k]

lemma lam1Seq_ge_three (k : ℕ) : 3 ≤ lam1Seq k := by
  unfold lam1Seq
  nlinarith [om1Seq_gt_two k]

lemma exists_eigenvalue_in_window (k : ℕ) :
    ∃ lam ∈ Icc (lam1Seq k) (lam2Seq k), uSol lam 2 = 0 := by
  have h1_gt : 1 < lam1Seq k := by linarith [lam1Seq_ge_three k]
  have hom1_pos : 0 < om1Seq k := by linarith [om1Seq_gt_two k]
  have hom2_pos : 0 < om2Seq k := by
    unfold om2Seq deltaSeq
    have := epsSeq_pos k
    have := omegaSeq_pos k
    positivity
  have h12 : lam1Seq k ≤ lam2Seq k := by
    unfold lam1Seq lam2Seq om1Seq om2Seq
    have hd : 0 ≤ deltaSeq k := by linarith [deltaSeq_ge k, Real.pi_pos]
    have hom := omegaSeq_pos k
    nlinarith only [hd, hom]
  have hsq1 : Real.sqrt (lam1Seq k - 1) = om1Seq k := by
    unfold lam1Seq
    rw [add_sub_cancel_right, Real.sqrt_sq hom1_pos.le]
  have hsq2 : Real.sqrt (lam2Seq k - 1) = om2Seq k := by
    unfold lam2Seq
    rw [add_sub_cancel_right, Real.sqrt_sq hom2_pos.le]
  have hgap : 3 * Real.pi ≤ Real.sqrt (lam2Seq k - 1) - Real.sqrt (lam1Seq k - 1) := by
    rw [hsq1, hsq2]
    unfold om1Seq om2Seq
    linarith [deltaSeq_ge k, Real.pi_pos]
  exact exists_eigenvalue_in_Icc h1_gt h12 hgap

lemma exp_le_two_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) : Real.exp x ≤ 2 := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have hpos : 0 < Real.exp x := Real.exp_pos x
  rw [Real.exp_neg] at h1
  have h2 : (1 / 2 : ℝ) ≤ (Real.exp x)⁻¹ := by linarith
  have h3 := mul_le_mul_of_nonneg_right h2 hpos.le
  rw [inv_mul_cancel₀ hpos.ne'] at h3
  linarith

lemma lin_le_pow_two (k : ℕ) : (8 * (k : ℝ) + 80) ≤ 2 ^ (k + 7) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [show k + 1 + 7 = (k + 7) + 1 by omega, pow_succ]
    linarith

/-! #### Rotating-frame coordinates and modular Floquet estimates -/

def rotX (om0 : ℝ) (w w' : ℝ → ℝ) (s : ℝ) : ℝ :=
  w s * Real.cos (om0 * s) - (w' s / om0) * Real.sin (om0 * s)

def rotY (om0 : ℝ) (w w' : ℝ → ℝ) (s : ℝ) : ℝ :=
  w s * Real.sin (om0 * s) + (w' s / om0) * Real.cos (om0 * s)

def rotE (om0 : ℝ) (w w' : ℝ → ℝ) (s : ℝ) : ℝ :=
  rotX om0 w w' s ^ 2 + rotY om0 w w' s ^ 2

lemma rotE_eq (om0 : ℝ) (w w' : ℝ → ℝ) (s : ℝ) :
    rotE om0 w w' s = w s ^ 2 + (w' s / om0) ^ 2 := by
  dsimp only [rotE, rotX, rotY]
  have htrig := Real.sin_sq_add_cos_sq (om0 * s)
  nlinarith only [htrig, sq_nonneg (w s), sq_nonneg (w' s / om0)]

lemma rot_reconstruct (om0 : ℝ) (w w' : ℝ → ℝ) (s : ℝ) :
    w s = rotX om0 w w' s * Real.cos (om0 * s) + rotY om0 w w' s * Real.sin (om0 * s) := by
  dsimp only [rotX, rotY]
  have htrig := Real.sin_sq_add_cos_sq (om0 * s)
  linear_combination -w s * htrig

lemma rotE_nonneg (om0 : ℝ) (w w' : ℝ → ℝ) (s : ℝ) : 0 ≤ rotE om0 w w' s := by
  dsimp only [rotE]; positivity

lemma floquet_local_approx {om0 T L d_det a_amp K : ℝ} {w w' : ℝ → ℝ}
    (_hom0_pos : 0 < om0) (hT_pos : 0 < T) (ha_pos : 0 < a_amp)
    (hK_eq : K = |d_det| + a_amp) (hKT_small : K * T ≤ 1 / 400)
    (hcont_w : Continuous w) (hcont_w' : Continuous w')
    (hdX : ∀ s ∈ Icc (0 : ℝ) L,
      HasDerivAt (rotX om0 w w') ((d_det + a_amp * Real.sin (2 * om0 * s)) *
        (w s * Real.sin (om0 * s))) s)
    (hdY : ∀ s ∈ Icc (0 : ℝ) L,
      HasDerivAt (rotY om0 w w') (-(d_det + a_amp * Real.sin (2 * om0 * s)) *
        (w s * Real.cos (om0 * s))) s) :
    ∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L, |s - t| ≤ T →
      |w s - (rotX om0 w w' t * Real.cos (om0 * s) + rotY om0 w w' t * Real.sin (om0 * s))| ≤
        4 * K * T * Real.sqrt (rotE om0 w w' t) := by
  let X := rotX om0 w w'
  let Y := rotY om0 w w'
  let E := rotE om0 w w'
  have hK_pos : 0 < K := by linarith [abs_nonneg d_det]
  have hw_sq_le_E : ∀ s, w s ^ 2 ≤ E s := fun s => by
    dsimp only [E]; rw [rotE_eq]; linarith [sq_nonneg (w' s / om0)]
  have hE_nn : ∀ s, 0 ≤ E s := fun s => rotE_nonneg om0 w w' s
  have hcont_X : Continuous X :=
    (hcont_w.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).sub
      ((hcont_w'.div_const om0).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hcont_Y : Continuous Y :=
    (hcont_w.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).add
      ((hcont_w'.div_const om0).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hcont_E : Continuous E := (hcont_X.pow 2).add (hcont_Y.pow 2)
  have hdE : ∀ s ∈ Icc (0 : ℝ) L,
      HasDerivAt E (2 * (d_det + a_amp * Real.sin (2 * om0 * s)) * w s *
        (X s * Real.sin (om0 * s) - Y s * Real.cos (om0 * s))) s := fun s hs =>
    (((hdX s hs).pow 2).add ((hdY s hs).pow 2)).congr_deriv (by ring)
  have hcoeff_bound : ∀ s, |d_det + a_amp * Real.sin (2 * om0 * s)| ≤ K := fun s => by
    calc |d_det + a_amp * Real.sin (2 * om0 * s)|
        ≤ |d_det| + |a_amp * Real.sin (2 * om0 * s)| := abs_add_le _ _
      _ = |d_det| + a_amp * |Real.sin (2 * om0 * s)| := by
            rw [abs_mul, abs_of_pos ha_pos]
      _ ≤ |d_det| + a_amp * 1 := by gcongr; exact Real.abs_sin_le_one _
      _ = K := by linarith
  have hE'_bound : ∀ s,
      |2 * (d_det + a_amp * Real.sin (2 * om0 * s)) * w s *
        (X s * Real.sin (om0 * s) - Y s * Real.cos (om0 * s))| ≤ 2 * K * E s := by
    intro s
    have hcs1 : |w s| ≤ Real.sqrt (E s) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hw_sq_le_E s)
    have hcs2 : (X s * Real.sin (om0 * s) - Y s * Real.cos (om0 * s)) ^ 2 ≤ E s := by
      have htrig := Real.sin_sq_add_cos_sq (om0 * s)
      dsimp only [E, rotE, X, Y]
      nlinarith only [htrig, sq_nonneg (rotX om0 w w' s * Real.cos (om0 * s) + rotY om0 w w' s * Real.sin (om0 * s))]
    have hcs2' : |X s * Real.sin (om0 * s) - Y s * Real.cos (om0 * s)| ≤ Real.sqrt (E s) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs2
    have hprod : |w s| * |X s * Real.sin (om0 * s) - Y s * Real.cos (om0 * s)| ≤ E s := by
      calc |w s| * |X s * Real.sin (om0 * s) - Y s * Real.cos (om0 * s)|
          ≤ Real.sqrt (E s) * Real.sqrt (E s) :=
            mul_le_mul hcs1 hcs2' (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = E s := Real.mul_self_sqrt (hE_nn s)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * |d_det + a_amp * Real.sin (2 * om0 * s)| * |w s| *
            |X s * Real.sin (om0 * s) - Y s * Real.cos (om0 * s)|
        = 2 * |d_det + a_amp * Real.sin (2 * om0 * s)| *
            (|w s| * |X s * Real.sin (om0 * s) - Y s * Real.cos (om0 * s)|) := by ring
      _ ≤ 2 * K * E s := by
            have := mul_le_mul (mul_le_mul_of_nonneg_left (hcoeff_bound s) (by norm_num : (0 : ℝ) ≤ 2))
              hprod (by positivity) (by positivity)
            linarith
  have hE_gronwall : ∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L, |s - t| ≤ T → E s ≤ 2 * E t := by
    intro s hs t ht hst
    have hexp_le : Real.exp (2 * K * T) ≤ 2 := exp_le_two_of_le_half (by linarith)
    rcases le_total t s with hts | hst'
    · let f : ℝ → ℝ := fun u => Real.exp (-2 * K * u) * E u
      let f' : ℝ → ℝ := fun u => Real.exp (-2 * K * u) *
        (-2 * K * E u + 2 * (d_det + a_amp * Real.sin (2 * om0 * u)) * w u *
          (X u * Real.sin (om0 * u) - Y u * Real.cos (om0 * u)))
      have hf'_cont : Continuous f' :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          ((continuous_const.mul hcont_E).add
            (((continuous_const.mul (continuous_const.add
              (continuous_const.mul (Real.continuous_sin.comp
                (continuous_const.mul continuous_id))))).mul hcont_w).mul
              ((hcont_X.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).sub
                (hcont_Y.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))))
      have hanti : AntitoneOn f (Icc 0 L) :=
        my_antitoneOn_of_hasDerivAt_nonpos hf'_cont.continuousOn
          (fun u hu => by
            have he : HasDerivAt (fun z => Real.exp (-2 * K * z)) (Real.exp (-2 * K * u) * (-2 * K)) u := by
              have hlin : HasDerivAt (fun z => -2 * K * z) (-2 * K) u := by
                simpa using (hasDerivAt_id u).const_mul (-2 * K)
              exact hlin.exp
            exact (he.mul (hdE u hu)).congr_deriv (by dsimp only [f']; ring))
          (fun u _ => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
            (by linarith [(abs_le.mp (hE'_bound u)).2]))
      have hle := hanti ht hs hts
      dsimp only [f] at hle
      have hmul : E s ≤ Real.exp (2 * K * (s - t)) * E t := by
        have h1 := mul_le_mul_of_nonneg_left hle (Real.exp_pos (2 * K * s)).le
        have h2 : Real.exp (2 * K * s) * (Real.exp (-2 * K * s) * E s) = E s := by
          rw [← mul_assoc, ← Real.exp_add, show 2 * K * s + -2 * K * s = 0 by ring,
              Real.exp_zero, one_mul]
        have h3 : Real.exp (2 * K * s) * (Real.exp (-2 * K * t) * E t) =
            Real.exp (2 * K * (s - t)) * E t := by
          rw [← mul_assoc, ← Real.exp_add, show 2 * K * s + -2 * K * t = 2 * K * (s - t) by ring]
        linarith
      have hst_le : s - t ≤ T := by rw [abs_of_nonneg (by linarith)] at hst; exact hst
      have hexp2 : Real.exp (2 * K * (s - t)) ≤ 2 :=
        (Real.exp_le_exp.mpr (by nlinarith only [hst_le, hK_pos])).trans hexp_le
      nlinarith only [hmul, hexp2, hE_nn t]
    · let f : ℝ → ℝ := fun u => Real.exp (2 * K * u) * E u
      let f' : ℝ → ℝ := fun u => Real.exp (2 * K * u) *
        (2 * K * E u + 2 * (d_det + a_amp * Real.sin (2 * om0 * u)) * w u *
          (X u * Real.sin (om0 * u) - Y u * Real.cos (om0 * u)))
      have hf'_cont : Continuous f' :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          ((continuous_const.mul hcont_E).add
            (((continuous_const.mul (continuous_const.add
              (continuous_const.mul (Real.continuous_sin.comp
                (continuous_const.mul continuous_id))))).mul hcont_w).mul
              ((hcont_X.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).sub
                (hcont_Y.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))))
      have hmono : MonotoneOn f (Icc 0 L) :=
        my_monotoneOn_of_hasDerivAt_nonneg hf'_cont.continuousOn
          (fun u hu => by
            have he : HasDerivAt (fun z => Real.exp (2 * K * z)) (Real.exp (2 * K * u) * (2 * K)) u := by
              have hlin : HasDerivAt (fun z => 2 * K * z) (2 * K) u := by
                simpa using (hasDerivAt_id u).const_mul (2 * K)
              exact hlin.exp
            exact (he.mul (hdE u hu)).congr_deriv (by dsimp only [f']; ring))
          (fun u _ => mul_nonneg (Real.exp_pos _).le
            (by linarith [(abs_le.mp (hE'_bound u)).1]))
      have hle := hmono hs ht hst'
      dsimp only [f] at hle
      have hmul : E s ≤ Real.exp (2 * K * (t - s)) * E t := by
        have h1 := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-2 * K * s)).le
        have h2 : Real.exp (-2 * K * s) * (Real.exp (2 * K * s) * E s) = E s := by
          rw [← mul_assoc, ← Real.exp_add, show -2 * K * s + 2 * K * s = 0 by ring,
              Real.exp_zero, one_mul]
        have h3 : Real.exp (-2 * K * s) * (Real.exp (2 * K * t) * E t) =
            Real.exp (2 * K * (t - s)) * E t := by
          rw [← mul_assoc, ← Real.exp_add, show -2 * K * s + 2 * K * t = 2 * K * (t - s) by ring]
        linarith
      have hts_le : t - s ≤ T := by rw [abs_of_nonpos (by linarith)] at hst; linarith
      have hexp2 : Real.exp (2 * K * (t - s)) ≤ 2 :=
        (Real.exp_le_exp.mpr (by nlinarith only [hts_le, hK_pos])).trans hexp_le
      nlinarith only [hmul, hexp2, hE_nn t]
  intro s hs t ht hst
  have hsub : uIcc t s ⊆ Icc (0 : ℝ) L := by
    intro u hu
    rcases le_total t s with hts | hst'
    · rw [uIcc_of_le hts] at hu; exact ⟨ht.1.trans hu.1, hu.2.trans hs.2⟩
    · rw [uIcc_comm, uIcc_of_le hst'] at hu; exact ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
  have hu_dist : ∀ u ∈ uIcc t s, |u - t| ≤ T := by
    intro u hu
    rcases le_total t s with hts | hst'
    · rw [uIcc_of_le hts] at hu
      rw [abs_of_nonneg (by linarith [hu.1])]
      rw [abs_of_nonneg (by linarith)] at hst
      linarith [hu.2]
    · rw [uIcc_comm, uIcc_of_le hst'] at hu
      rw [abs_of_nonpos (by linarith [hu.2])]
      rw [abs_of_nonpos (by linarith)] at hst
      linarith [hu.1]
  have hX_diff : |X s - X t| ≤ 2 * K * T * Real.sqrt (E t) := by
    have hcont_dX : Continuous (fun u =>
        (d_det + a_amp * Real.sin (2 * om0 * u)) * (w u * Real.sin (om0 * u))) :=
      (continuous_const.add (continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).mul
        (hcont_w.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hdX u (hsub hu)) (hcont_dX.intervalIntegrable t s)
    rw [← hftc, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * K * Real.sqrt (E t))
      fun u hu => ?_).trans ?_
    · have hu' : u ∈ uIcc t s := Ioc_subset_Icc_self hu
      have hEu : E u ≤ 2 * E t := hE_gronwall u (hsub hu') t ht (hu_dist u hu')
      have hwu : |w u| ≤ 2 * Real.sqrt (E t) := by
        rw [← Real.sqrt_sq_eq_abs]
        calc Real.sqrt (w u ^ 2) ≤ Real.sqrt (E u) := Real.sqrt_le_sqrt (hw_sq_le_E u)
          _ ≤ Real.sqrt (4 * E t) := Real.sqrt_le_sqrt (by linarith [hE_nn t])
          _ = 2 * Real.sqrt (E t) := by
                rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |d_det + a_amp * Real.sin (2 * om0 * u)| * (|w u| * |Real.sin (om0 * u)|)
          ≤ K * (2 * Real.sqrt (E t) * 1) :=
            mul_le_mul (hcoeff_bound u)
              (mul_le_mul hwu (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity))
              (by positivity) hK_pos.le
        _ = 2 * K * Real.sqrt (E t) := by ring
    · calc 2 * K * Real.sqrt (E t) * |s - t|
          ≤ 2 * K * Real.sqrt (E t) * T := mul_le_mul_of_nonneg_left hst (by positivity)
        _ = 2 * K * T * Real.sqrt (E t) := by ring
  have hY_diff : |Y s - Y t| ≤ 2 * K * T * Real.sqrt (E t) := by
    have hcont_dY : Continuous (fun u =>
        -(d_det + a_amp * Real.sin (2 * om0 * u)) * (w u * Real.cos (om0 * u))) :=
      ((continuous_const.add (continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).neg).mul
        (hcont_w.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hdY u (hsub hu)) (hcont_dY.intervalIntegrable t s)
    rw [← hftc, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * K * Real.sqrt (E t))
      fun u hu => ?_).trans ?_
    · have hu' : u ∈ uIcc t s := Ioc_subset_Icc_self hu
      have hEu : E u ≤ 2 * E t := hE_gronwall u (hsub hu') t ht (hu_dist u hu')
      have hwu : |w u| ≤ 2 * Real.sqrt (E t) := by
        rw [← Real.sqrt_sq_eq_abs]
        calc Real.sqrt (w u ^ 2) ≤ Real.sqrt (E u) := Real.sqrt_le_sqrt (hw_sq_le_E u)
          _ ≤ Real.sqrt (4 * E t) := Real.sqrt_le_sqrt (by linarith [hE_nn t])
          _ = 2 * Real.sqrt (E t) := by
                rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul]
      calc |d_det + a_amp * Real.sin (2 * om0 * u)| * (|w u| * |Real.cos (om0 * u)|)
          ≤ K * (2 * Real.sqrt (E t) * 1) :=
            mul_le_mul (hcoeff_bound u)
              (mul_le_mul hwu (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
              (by positivity) hK_pos.le
        _ = 2 * K * Real.sqrt (E t) := by ring
    · calc 2 * K * Real.sqrt (E t) * |s - t|
          ≤ 2 * K * Real.sqrt (E t) * T := mul_le_mul_of_nonneg_left hst (by positivity)
        _ = 2 * K * T * Real.sqrt (E t) := by ring
  have hsplit : w s - (X t * Real.cos (om0 * s) + Y t * Real.sin (om0 * s)) =
      (X s - X t) * Real.cos (om0 * s) + (Y s - Y t) * Real.sin (om0 * s) := by
    rw [rot_reconstruct om0 w w' s]; ring
  rw [hsplit]
  calc |(X s - X t) * Real.cos (om0 * s) + (Y s - Y t) * Real.sin (om0 * s)|
      ≤ |(X s - X t) * Real.cos (om0 * s)| + |(Y s - Y t) * Real.sin (om0 * s)| := abs_add_le _ _
    _ = |X s - X t| * |Real.cos (om0 * s)| + |Y s - Y t| * |Real.sin (om0 * s)| := by
          rw [abs_mul, abs_mul]
    _ ≤ (2 * K * T * Real.sqrt (E t)) * 1 + (2 * K * T * Real.sqrt (E t)) * 1 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_sin_le_one _
    _ = 4 * K * T * Real.sqrt (E t) := by ring

lemma floquet_one_period_step {om0 T L d_det a_amp K r : ℝ} {w w' : ℝ → ℝ}
    (hom0_pos : 0 < om0) (hT_pos : 0 < T) (homT : om0 * T = Real.pi)
    (ha_pos : 0 < a_amp) (hK_eq : K = |d_det| + a_amp) (hr_eq : r = a_amp * T / 4)
    (hr_pos : 0 < r) (hr_lt1 : r < 1) (hdT_bound : |d_det| * T / 2 ≤ r / 4)
    (hKT_small : K * T ≤ 1 / 400) (hrem_small : 8 * (K * T) ^ 2 ≤ r / 10)
    (hcont_w : Continuous w) (hcont_w' : Continuous w')
    (hdX : ∀ s ∈ Icc (0 : ℝ) L,
      HasDerivAt (rotX om0 w w') ((d_det + a_amp * Real.sin (2 * om0 * s)) *
        (w s * Real.sin (om0 * s))) s)
    (hdY : ∀ s ∈ Icc (0 : ℝ) L,
      HasDerivAt (rotY om0 w w') (-(d_det + a_amp * Real.sin (2 * om0 * s)) *
        (w s * Real.cos (om0 * s))) s) :
    (∀ s0 : ℝ, 0 ≤ s0 → s0 + T ≤ L → |rotY om0 w w' s0| ≤ |rotX om0 w w' s0| →
      (1 + r / 2) * |rotX om0 w w' s0| ≤ |rotX om0 w w' (s0 + T)| ∧
      |rotY om0 w w' (s0 + T)| ≤ |rotX om0 w w' (s0 + T)|) ∧
    (∀ s0 : ℝ, 0 ≤ s0 → s0 + T ≤ L → |rotX om0 w w' (s0 + T)| ≤ |rotY om0 w w' (s0 + T)| →
      (1 + r / 2) * |rotY om0 w w' (s0 + T)| ≤ |rotY om0 w w' s0| ∧
      |rotX om0 w w' s0| ≤ |rotY om0 w w' s0|) ∧
    (∀ s0 : ℝ, 0 ≤ s0 → s0 + T ≤ L →
      (T / 5) * rotE om0 w w' s0 ≤ ∫ s in s0..(s0 + T), w s ^ 2) := by
  let X := rotX om0 w w'
  let Y := rotY om0 w w'
  let E := rotE om0 w w'
  have hK_pos : 0 < K := by linarith [abs_nonneg d_det]
  have hE_nn : ∀ s, 0 ≤ E s := fun s => rotE_nonneg om0 w w' s
  have hw_approx := floquet_local_approx hom0_pos hT_pos ha_pos hK_eq hKT_small hcont_w hcont_w' hdX hdY
  have hcoeff_bound : ∀ s, |d_det + a_amp * Real.sin (2 * om0 * s)| ≤ K := fun s => by
    calc |d_det + a_amp * Real.sin (2 * om0 * s)|
        ≤ |d_det| + |a_amp * Real.sin (2 * om0 * s)| := abs_add_le _ _
      _ = |d_det| + a_amp * |Real.sin (2 * om0 * s)| := by
            rw [abs_mul, abs_of_pos ha_pos]
      _ ≤ |d_det| + a_amp * 1 := by gcongr; exact Real.abs_sin_le_one _
      _ = K := by linarith
  have hstep : ∀ s0 t : ℝ, 0 ≤ s0 → s0 + T ≤ L → t ∈ Icc s0 (s0 + T) →
      |X (s0 + T) - X s0 - (r * X t + (d_det * T / 2) * Y t)| ≤ 4 * (K * T) ^ 2 * Real.sqrt (E t) ∧
      |Y (s0 + T) - Y s0 - (-(d_det * T / 2) * X t - r * Y t)| ≤ 4 * (K * T) ^ 2 * Real.sqrt (E t) := by
    intro s0 t hs0 hs0L ht
    have hsub : uIcc s0 (s0 + T) ⊆ Icc (0 : ℝ) L := by
      rw [uIcc_of_le (by linarith)]
      intro u hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have htL : t ∈ Icc (0 : ℝ) L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    let wt : ℝ → ℝ := fun s => X t * Real.cos (om0 * s) + Y t * Real.sin (om0 * s)
    have hmainX : (∫ s in s0..(s0 + T),
        (d_det + a_amp * Real.sin (2 * om0 * s)) * (wt s * Real.sin (om0 * s))) =
        r * X t + (d_det * T / 2) * Y t := by
      have hfun : (fun s => (d_det + a_amp * Real.sin (2 * om0 * s)) * (wt s * Real.sin (om0 * s))) =
          fun s =>
            ((d_det * X t / 2 + a_amp * Y t / 2) * Real.sin (2 * om0 * s) +
              (a_amp * X t / 2) * Real.sin (2 * om0 * s) ^ 2) +
            ((d_det * Y t / 2) * (1 : ℝ) +
              (-d_det * Y t / 2) * Real.cos (2 * om0 * s) +
              (-a_amp * Y t / 2) * (Real.sin (2 * om0 * s) * Real.cos (2 * om0 * s))) := by
        ext s
        dsimp only [wt]
        have hs2 : Real.sin (2 * om0 * s) = 2 * Real.sin (om0 * s) * Real.cos (om0 * s) := by
          simpa [mul_assoc] using Real.sin_two_mul (om0 * s)
        have hc2 : Real.cos (2 * om0 * s) = 1 - 2 * Real.sin (om0 * s) ^ 2 := by
          have h1 := Real.cos_two_mul (om0 * s)
          have h2 := Real.sin_sq_add_cos_sq (om0 * s)
          rw [show 2 * (om0 * s) = 2 * om0 * s by ring] at h1
          linarith
        have hsin_cos : Real.cos (om0 * s) * Real.sin (om0 * s) = Real.sin (2 * om0 * s) / 2 := by linarith
        have hsin_sq : Real.sin (om0 * s) ^ 2 = (1 - Real.cos (2 * om0 * s)) / 2 := by linarith
        have hws : wt s * Real.sin (om0 * s) =
            X t * (Real.sin (2 * om0 * s) / 2) + Y t * ((1 - Real.cos (2 * om0 * s)) / 2) := by
          dsimp only [wt]
          linear_combination X t * hsin_cos + Y t * hsin_sq
        rw [hws]; ring
      rw [hfun]
      have hi1 : IntervalIntegrable (fun s => (d_det * X t / 2 + a_amp * Y t / 2) * Real.sin (2 * om0 * s)) volume s0 (s0 + T) :=
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun s => (a_amp * X t / 2) * Real.sin (2 * om0 * s) ^ 2) volume s0 (s0 + T) :=
        (continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2)).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun _ : ℝ => (d_det * Y t / 2) * (1 : ℝ)) volume s0 (s0 + T) :=
        intervalIntegrable_const
      have hi4 : IntervalIntegrable (fun s => (-d_det * Y t / 2) * Real.cos (2 * om0 * s)) volume s0 (s0 + T) :=
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hi5 : IntervalIntegrable (fun s => (-a_amp * Y t / 2) * (Real.sin (2 * om0 * s) * Real.cos (2 * om0 * s))) volume s0 (s0 + T) :=
        (continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hi1.add hi2) ((hi3.add hi4).add hi5),
          intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_add (hi3.add hi4) hi5,
          intervalIntegral.integral_add hi3 hi4,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul,
          int_sin_two_period hom0_pos homT s0,
          int_sin_sq_two_period hom0_pos homT s0,
          int_cos_two_period hom0_pos homT s0,
          int_sin_cos_two_period hom0_pos homT s0,
          intervalIntegral.integral_const, smul_eq_mul, hr_eq]
      ring
    have hmainY : (∫ s in s0..(s0 + T),
        -(d_det + a_amp * Real.sin (2 * om0 * s)) * (wt s * Real.cos (om0 * s))) =
        -(d_det * T / 2) * X t - r * Y t := by
      have hfun : (fun s => -(d_det + a_amp * Real.sin (2 * om0 * s)) * (wt s * Real.cos (om0 * s))) =
          fun s =>
            ((-d_det * Y t / 2 - a_amp * X t / 2) * Real.sin (2 * om0 * s) +
              (-a_amp * Y t / 2) * Real.sin (2 * om0 * s) ^ 2) +
            ((-d_det * X t / 2) * (1 : ℝ) +
              (-d_det * X t / 2) * Real.cos (2 * om0 * s) +
              (-a_amp * X t / 2) * (Real.sin (2 * om0 * s) * Real.cos (2 * om0 * s))) := by
        ext s
        dsimp only [wt]
        have hs2 : Real.sin (2 * om0 * s) = 2 * Real.sin (om0 * s) * Real.cos (om0 * s) := by
          simpa [mul_assoc] using Real.sin_two_mul (om0 * s)
        have hc2 : Real.cos (2 * om0 * s) = 2 * Real.cos (om0 * s) ^ 2 - 1 := by
          simpa [mul_assoc] using Real.cos_two_mul (om0 * s)
        have hsin_cos : Real.sin (om0 * s) * Real.cos (om0 * s) = Real.sin (2 * om0 * s) / 2 := by linarith
        have hcos_sq : Real.cos (om0 * s) ^ 2 = (1 + Real.cos (2 * om0 * s)) / 2 := by linarith
        have hwc : wt s * Real.cos (om0 * s) =
            X t * ((1 + Real.cos (2 * om0 * s)) / 2) + Y t * (Real.sin (2 * om0 * s) / 2) := by
          dsimp only [wt]
          linear_combination X t * hcos_sq + Y t * hsin_cos
        rw [hwc]; ring
      rw [hfun]
      have hi1 : IntervalIntegrable (fun s => (-d_det * Y t / 2 - a_amp * X t / 2) * Real.sin (2 * om0 * s)) volume s0 (s0 + T) :=
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun s => (-a_amp * Y t / 2) * Real.sin (2 * om0 * s) ^ 2) volume s0 (s0 + T) :=
        (continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2)).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun _ : ℝ => (-d_det * X t / 2) * (1 : ℝ)) volume s0 (s0 + T) :=
        intervalIntegrable_const
      have hi4 : IntervalIntegrable (fun s => (-d_det * X t / 2) * Real.cos (2 * om0 * s)) volume s0 (s0 + T) :=
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hi5 : IntervalIntegrable (fun s => (-a_amp * X t / 2) * (Real.sin (2 * om0 * s) * Real.cos (2 * om0 * s))) volume s0 (s0 + T) :=
        (continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hi1.add hi2) ((hi3.add hi4).add hi5),
          intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_add (hi3.add hi4) hi5,
          intervalIntegral.integral_add hi3 hi4,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul,
          int_sin_two_period hom0_pos homT s0,
          int_sin_sq_two_period hom0_pos homT s0,
          int_cos_two_period hom0_pos homT s0,
          int_sin_cos_two_period hom0_pos homT s0,
          intervalIntegral.integral_const, smul_eq_mul, hr_eq]
      ring
    have hcont_wt : Continuous wt :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    have hcont_dX : Continuous (fun s =>
        (d_det + a_amp * Real.sin (2 * om0 * s)) * (w s * Real.sin (om0 * s))) :=
      (continuous_const.add (continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).mul
        (hcont_w.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    have hcont_mX : Continuous (fun s =>
        (d_det + a_amp * Real.sin (2 * om0 * s)) * (wt s * Real.sin (om0 * s))) :=
      (continuous_const.add (continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).mul
        (hcont_wt.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    have hcont_dY : Continuous (fun s =>
        -(d_det + a_amp * Real.sin (2 * om0 * s)) * (w s * Real.cos (om0 * s))) :=
      ((continuous_const.add (continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).neg).mul
        (hcont_w.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    have hcont_mY : Continuous (fun s =>
        -(d_det + a_amp * Real.sin (2 * om0 * s)) * (wt s * Real.cos (om0 * s))) :=
      ((continuous_const.add (continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).neg).mul
        (hcont_wt.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    constructor
    · have hftcX := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hdX s (hsub hs)) (hcont_dX.intervalIntegrable s0 (s0 + T))
      rw [← hftcX, ← hmainX,
          ← intervalIntegral.integral_sub (hcont_dX.intervalIntegrable _ _) (hcont_mX.intervalIntegrable _ _),
          ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * K ^ 2 * T * Real.sqrt (E t))
        fun s hs => ?_).trans ?_
      · have hs' : s ∈ Icc s0 (s0 + T) := by
          rw [uIoc_of_le (by linarith)] at hs; exact ⟨hs.1.le, hs.2⟩
        have hsL : s ∈ Icc (0 : ℝ) L := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
        have hst : |s - t| ≤ T := by
          rw [abs_le]; constructor <;> linarith [hs'.1, hs'.2, ht.1, ht.2]
        have hdiff := hw_approx s hsL t htL hst
        have hfac : (d_det + a_amp * Real.sin (2 * om0 * s)) * (w s * Real.sin (om0 * s)) -
            (d_det + a_amp * Real.sin (2 * om0 * s)) * (wt s * Real.sin (om0 * s)) =
            (d_det + a_amp * Real.sin (2 * om0 * s)) * ((w s - wt s) * Real.sin (om0 * s)) := by ring
        rw [Real.norm_eq_abs, hfac, abs_mul, abs_mul]
        calc |d_det + a_amp * Real.sin (2 * om0 * s)| * (|w s - wt s| * |Real.sin (om0 * s)|)
            ≤ K * (4 * K * T * Real.sqrt (E t) * 1) :=
              mul_le_mul (hcoeff_bound s)
                (mul_le_mul hdiff (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity))
                (by positivity) hK_pos.le
          _ = 4 * K ^ 2 * T * Real.sqrt (E t) := by ring
      · have hlen : |s0 + T - s0| = T := by rw [add_sub_cancel_left, abs_of_pos hT_pos]
        rw [hlen]
        exact le_of_eq (by ring)
    · have hftcY := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hdY s (hsub hs)) (hcont_dY.intervalIntegrable s0 (s0 + T))
      rw [← hftcY, ← hmainY,
          ← intervalIntegral.integral_sub (hcont_dY.intervalIntegrable _ _) (hcont_mY.intervalIntegrable _ _),
          ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * K ^ 2 * T * Real.sqrt (E t))
        fun s hs => ?_).trans ?_
      · have hs' : s ∈ Icc s0 (s0 + T) := by
          rw [uIoc_of_le (by linarith)] at hs; exact ⟨hs.1.le, hs.2⟩
        have hsL : s ∈ Icc (0 : ℝ) L := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
        have hst : |s - t| ≤ T := by
          rw [abs_le]; constructor <;> linarith [hs'.1, hs'.2, ht.1, ht.2]
        have hdiff := hw_approx s hsL t htL hst
        have hfac : -(d_det + a_amp * Real.sin (2 * om0 * s)) * (w s * Real.cos (om0 * s)) -
            -(d_det + a_amp * Real.sin (2 * om0 * s)) * (wt s * Real.cos (om0 * s)) =
            -(d_det + a_amp * Real.sin (2 * om0 * s)) * ((w s - wt s) * Real.cos (om0 * s)) := by ring
        rw [Real.norm_eq_abs, hfac, abs_mul, abs_neg, abs_mul]
        calc |d_det + a_amp * Real.sin (2 * om0 * s)| * (|w s - wt s| * |Real.cos (om0 * s)|)
            ≤ K * (4 * K * T * Real.sqrt (E t) * 1) :=
              mul_le_mul (hcoeff_bound s)
                (mul_le_mul hdiff (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
                (by positivity) hK_pos.le
          _ = 4 * K ^ 2 * T * Real.sqrt (E t) := by ring
      · have hlen : |s0 + T - s0| = T := by rw [add_sub_cancel_left, abs_of_pos hT_pos]
        rw [hlen]
        exact le_of_eq (by ring)
  refine ⟨?_, ?_, ?_⟩
  · intro s0 hs0 hs0L hcone
    have ⟨hXerr, hYerr⟩ := hstep s0 s0 hs0 hs0L ⟨le_rfl, by linarith⟩
    have hsqrtE : Real.sqrt (E s0) ≤ 2 * |X s0| := by
      have hle : E s0 ≤ (2 * |X s0|) ^ 2 := by
        dsimp only [E, rotE, X]
        have hYsq : Y s0 ^ 2 ≤ X s0 ^ 2 := sq_le_sq.mpr hcone
        nlinarith only [hYsq, sq_abs (X s0)]
      calc Real.sqrt (E s0) ≤ Real.sqrt ((2 * |X s0|) ^ 2) := Real.sqrt_le_sqrt hle
        _ = 2 * |X s0| := Real.sqrt_sq (by positivity)
    have hrem : 4 * (K * T) ^ 2 * Real.sqrt (E s0) ≤ (r / 10) * |X s0| := by
      calc 4 * (K * T) ^ 2 * Real.sqrt (E s0)
          ≤ 4 * (K * T) ^ 2 * (2 * |X s0|) := mul_le_mul_of_nonneg_left hsqrtE (by positivity)
        _ = (8 * (K * T) ^ 2) * |X s0| := by ring
        _ ≤ (r / 10) * |X s0| := mul_le_mul_of_nonneg_right hrem_small (abs_nonneg _)
    have hXlow : (1 + r / 2) * |X s0| ≤ |X (s0 + T)| := by
      have h1 : |(1 + r) * X s0| - |(d_det * T / 2) * Y s0| -
          |X (s0 + T) - X s0 - (r * X s0 + (d_det * T / 2) * Y s0)| ≤ |X (s0 + T)| := by
        have hrearr : (1 + r) * X s0 = X (s0 + T) - (d_det * T / 2) * Y s0 -
            (X (s0 + T) - X s0 - (r * X s0 + (d_det * T / 2) * Y s0)) := by ring
        have htri1 := abs_sub (X (s0 + T) - (d_det * T / 2) * Y s0)
          (X (s0 + T) - X s0 - (r * X s0 + (d_det * T / 2) * Y s0))
        have htri2 := abs_sub (X (s0 + T)) ((d_det * T / 2) * Y s0)
        rw [← hrearr] at htri1; linarith
      have h1a : |(1 + r) * X s0| = (1 + r) * |X s0| := by rw [abs_mul, abs_of_pos (by linarith)]
      have h1b : |(d_det * T / 2) * Y s0| ≤ (r / 4) * |X s0| := by
        rw [abs_mul, abs_div, abs_mul, abs_of_pos hT_pos, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul hdT_bound hcone (abs_nonneg _) (by positivity)
      nlinarith only [h1, h1a, h1b, hXerr, hrem, hr_pos, abs_nonneg (X s0)]
    have hYhigh : |Y (s0 + T)| ≤ |X (s0 + T)| := by
      have h1 : |Y (s0 + T)| ≤ |(1 - r) * Y s0| + |(d_det * T / 2) * X s0| +
          |Y (s0 + T) - Y s0 - (-(d_det * T / 2) * X s0 - r * Y s0)| := by
        have hrearr : Y (s0 + T) = (1 - r) * Y s0 - (d_det * T / 2) * X s0 +
            (Y (s0 + T) - Y s0 - (-(d_det * T / 2) * X s0 - r * Y s0)) := by ring
        have htri1 := abs_add_le ((1 - r) * Y s0 - (d_det * T / 2) * X s0)
          (Y (s0 + T) - Y s0 - (-(d_det * T / 2) * X s0 - r * Y s0))
        have htri2 := abs_sub ((1 - r) * Y s0) ((d_det * T / 2) * X s0)
        rw [← hrearr] at htri1; linarith
      have h1a : |(1 - r) * Y s0| ≤ (1 - r) * |X s0| := by
        rw [abs_mul, abs_of_pos (by linarith)]
        exact mul_le_mul_of_nonneg_left hcone (by linarith)
      have h1b : |(d_det * T / 2) * X s0| ≤ (r / 4) * |X s0| := by
        rw [abs_mul, abs_div, abs_mul, abs_of_pos hT_pos, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_right hdT_bound (abs_nonneg _)
      nlinarith only [h1, h1a, h1b, hYerr, hrem, hXlow, hr_pos, abs_nonneg (X s0)]
    exact ⟨hXlow, hYhigh⟩
  · intro s0 hs0 hs0L hcone
    let s1 : ℝ := s0 + T
    have ⟨hXerr, hYerr⟩ := hstep s0 s1 hs0 hs0L ⟨by linarith, le_rfl⟩
    change |X s1 - X s0 - (r * X s1 + (d_det * T / 2) * Y s1)| ≤ 4 * (K * T) ^ 2 * Real.sqrt (E s1) at hXerr
    change |Y s1 - Y s0 - (-(d_det * T / 2) * X s1 - r * Y s1)| ≤ 4 * (K * T) ^ 2 * Real.sqrt (E s1) at hYerr
    have hsqrtE : Real.sqrt (E s1) ≤ 2 * |Y s1| := by
      have hle : E s1 ≤ (2 * |Y s1|) ^ 2 := by
        dsimp only [E, rotE, Y]
        have hXsq : X s1 ^ 2 ≤ Y s1 ^ 2 := sq_le_sq.mpr hcone
        nlinarith only [hXsq, sq_abs (Y s1)]
      calc Real.sqrt (E s1) ≤ Real.sqrt ((2 * |Y s1|) ^ 2) := Real.sqrt_le_sqrt hle
        _ = 2 * |Y s1| := Real.sqrt_sq (by positivity)
    have hrem : 4 * (K * T) ^ 2 * Real.sqrt (E s1) ≤ (r / 10) * |Y s1| := by
      calc 4 * (K * T) ^ 2 * Real.sqrt (E s1)
          ≤ 4 * (K * T) ^ 2 * (2 * |Y s1|) := mul_le_mul_of_nonneg_left hsqrtE (by positivity)
        _ = (8 * (K * T) ^ 2) * |Y s1| := by ring
        _ ≤ (r / 10) * |Y s1| := mul_le_mul_of_nonneg_right hrem_small (abs_nonneg _)
    have hYlow : (1 + r / 2) * |Y s1| ≤ |Y s0| := by
      have h1 : |(1 + r) * Y s1| - |(d_det * T / 2) * X s1| -
          |Y s1 - Y s0 - (-(d_det * T / 2) * X s1 - r * Y s1)| ≤ |Y s0| := by
        have hrearr : (1 + r) * Y s1 = Y s0 - (d_det * T / 2) * X s1 +
            (Y s1 - Y s0 - (-(d_det * T / 2) * X s1 - r * Y s1)) := by ring
        have htri1 := abs_add_le (Y s0 - (d_det * T / 2) * X s1)
          (Y s1 - Y s0 - (-(d_det * T / 2) * X s1 - r * Y s1))
        have htri2 := abs_sub (Y s0) ((d_det * T / 2) * X s1)
        rw [← hrearr] at htri1; linarith
      have h1a : |(1 + r) * Y s1| = (1 + r) * |Y s1| := by rw [abs_mul, abs_of_pos (by linarith)]
      have h1b : |(d_det * T / 2) * X s1| ≤ (r / 4) * |Y s1| := by
        rw [abs_mul, abs_div, abs_mul, abs_of_pos hT_pos, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul hdT_bound hcone (abs_nonneg _) (by positivity)
      nlinarith only [h1, h1a, h1b, hYerr, hrem, hr_pos, abs_nonneg (Y s1)]
    have hXhigh : |X s0| ≤ |Y s0| := by
      have h1 : |X s0| ≤ |(1 - r) * X s1| + |(d_det * T / 2) * Y s1| +
          |X s1 - X s0 - (r * X s1 + (d_det * T / 2) * Y s1)| := by
        have hrearr : X s0 = (1 - r) * X s1 - (d_det * T / 2) * Y s1 -
            (X s1 - X s0 - (r * X s1 + (d_det * T / 2) * Y s1)) := by ring
        have htri1 := abs_sub ((1 - r) * X s1 - (d_det * T / 2) * Y s1)
          (X s1 - X s0 - (r * X s1 + (d_det * T / 2) * Y s1))
        have htri2 := abs_sub ((1 - r) * X s1) ((d_det * T / 2) * Y s1)
        rw [← hrearr] at htri1; linarith
      have h1a : |(1 - r) * X s1| ≤ (1 - r) * |Y s1| := by
        rw [abs_mul, abs_of_pos (by linarith)]
        exact mul_le_mul_of_nonneg_left hcone (by linarith)
      have h1b : |(d_det * T / 2) * Y s1| ≤ (r / 4) * |Y s1| := by
        rw [abs_mul, abs_div, abs_mul, abs_of_pos hT_pos, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_right hdT_bound (abs_nonneg _)
      nlinarith only [h1, h1a, h1b, hXerr, hrem, hYlow, hr_pos, abs_nonneg (Y s1)]
    exact ⟨hYlow, hXhigh⟩
  · intro s0 hs0 hs0L
    let w0 : ℝ → ℝ := fun s => X s0 * Real.cos (om0 * s) + Y s0 * Real.sin (om0 * s)
    have hcont_w0 : Continuous w0 :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    have hw0_int : (∫ s in s0..(s0 + T), w0 s ^ 2) = (T / 2) * E s0 := by
      have hfun : (fun s => w0 s ^ 2) = fun s =>
          (E s0 / 2) * (1 : ℝ) +
          ((X s0 ^ 2 - Y s0 ^ 2) / 2) * Real.cos (2 * om0 * s) +
          (X s0 * Y s0) * Real.sin (2 * om0 * s) := by
        ext s
        dsimp only [w0, E, rotE, X, Y]
        have hs2 : Real.sin (2 * om0 * s) = 2 * Real.sin (om0 * s) * Real.cos (om0 * s) := by
          simpa [mul_assoc] using Real.sin_two_mul (om0 * s)
        have hc2 : Real.cos (2 * om0 * s) = Real.cos (om0 * s) ^ 2 - Real.sin (om0 * s) ^ 2 := by
          have h1 := Real.cos_two_mul (om0 * s)
          have h2 := Real.sin_sq_add_cos_sq (om0 * s)
          rw [show 2 * (om0 * s) = 2 * om0 * s by ring] at h1
          linarith
        have htrig := Real.sin_sq_add_cos_sq (om0 * s)
        rw [hs2, hc2]
        linear_combination (rotX om0 w w' s0 ^ 2 + rotY om0 w w' s0 ^ 2) / 2 * htrig
      rw [hfun]
      have hi1 : IntervalIntegrable (fun _ : ℝ => (E s0 / 2) * (1 : ℝ)) volume s0 (s0 + T) :=
        intervalIntegrable_const
      have hi2 : IntervalIntegrable (fun s => ((X s0 ^ 2 - Y s0 ^ 2) / 2) * Real.cos (2 * om0 * s)) volume s0 (s0 + T) :=
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun s => (X s0 * Y s0) * Real.sin (2 * om0 * s)) volume s0 (s0 + T) :=
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
          intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul,
          int_cos_two_period hom0_pos homT s0,
          int_sin_two_period hom0_pos homT s0,
          intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hpt : ∀ s ∈ Icc s0 (s0 + T), (1 / 2 : ℝ) * w0 s ^ 2 - (1 / 10000 : ℝ) * E s0 ≤ w s ^ 2 := by
      intro s hs
      have hsL : s ∈ Icc (0 : ℝ) L := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hs0L' : s0 ∈ Icc (0 : ℝ) L := ⟨hs0, by linarith⟩
      have hst : |s - s0| ≤ T := by
        rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
      have hdiff := hw_approx s hsL s0 hs0L' hst
      have hdiff_small : |w s - w0 s| ≤ (1 / 100 : ℝ) * Real.sqrt (E s0) := by
        calc |w s - w0 s| ≤ 4 * K * T * Real.sqrt (E s0) := hdiff
          _ = 4 * (K * T) * Real.sqrt (E s0) := by ring
          _ ≤ 4 * (1 / 400) * Real.sqrt (E s0) :=
              mul_le_mul_of_nonneg_right (by linarith [hKT_small]) (Real.sqrt_nonneg _)
          _ = (1 / 100 : ℝ) * Real.sqrt (E s0) := by ring
      have hdiff_sq : (w s - w0 s) ^ 2 ≤ (1 / 10000 : ℝ) * E s0 := by
        have h1 : (w s - w0 s) ^ 2 ≤ ((1 / 100 : ℝ) * Real.sqrt (E s0)) ^ 2 := by
          rw [← sq_abs (w s - w0 s)]
          exact pow_le_pow_left₀ (abs_nonneg _) hdiff_small 2
        rw [mul_pow, Real.sq_sqrt (hE_nn s0)] at h1
        linarith
      nlinarith only [hdiff_sq, sq_nonneg (2 * w s - w0 s)]
    have hi_w0 : IntervalIntegrable (fun s => (1 / 2 : ℝ) * w0 s ^ 2) volume s0 (s0 + T) :=
      (continuous_const.mul (hcont_w0.pow 2)).intervalIntegrable _ _
    have hmono : (∫ s in s0..(s0 + T), ((1 / 2 : ℝ) * w0 s ^ 2 - (1 / 10000 : ℝ) * E s0)) ≤
        ∫ s in s0..(s0 + T), w s ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith : s0 ≤ s0 + T)
        (hi_w0.sub intervalIntegrable_const)
        ((hcont_w.pow 2).intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_sub hi_w0 intervalIntegrable_const,
        intervalIntegral.integral_const_mul, hw0_int,
        intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hsub : (s0 + T - s0) * ((1 / 10000 : ℝ) * E s0) = (T / 10000) * E s0 := by ring
    nlinarith only [hmono, hsub, hE_nn s0, hT_pos]

lemma floquet_L2_total_bound {om0 T L r : ℝ} {Hn Nn : ℕ} {w w' : ℝ → ℝ}
    (hT_pos : 0 < T) (hL_pos : 0 < L) (hr_pos : 0 < r)
    (hNn_eq : Nn = 2 * Hn) (h2NT : 2 * (Nn : ℝ) * T = L)
    (hcont_w : Continuous w)
    (hfwd : ∀ s0 : ℝ, 0 ≤ s0 → s0 + T ≤ L → |rotY om0 w w' s0| ≤ |rotX om0 w w' s0| →
      (1 + r / 2) * |rotX om0 w w' s0| ≤ |rotX om0 w w' (s0 + T)| ∧
      |rotY om0 w w' (s0 + T)| ≤ |rotX om0 w w' (s0 + T)|)
    (hbwd : ∀ s0 : ℝ, 0 ≤ s0 → s0 + T ≤ L → |rotX om0 w w' (s0 + T)| ≤ |rotY om0 w w' (s0 + T)| →
      (1 + r / 2) * |rotY om0 w w' (s0 + T)| ≤ |rotY om0 w w' s0| ∧
      |rotX om0 w w' s0| ≤ |rotY om0 w w' s0|)
    (hl2_period : ∀ s0 : ℝ, 0 ≤ s0 → s0 + T ≤ L →
      (T / 5) * rotE om0 w w' s0 ≤ ∫ s in s0..(s0 + T), w s ^ 2) :
    (L / 40) * (1 + r / 2) ^ (2 * Hn) * rotE om0 w w' ((Nn : ℝ) * T) ≤
      ∫ s in (0 : ℝ)..L, w s ^ 2 := by
  let X := rotX om0 w w'
  let Y := rotY om0 w w'
  let E := rotE om0 w w'
  let smid : ℝ := (Nn : ℝ) * T
  have hHT : (Hn : ℝ) * T = L / 4 := by
    have h1 : (Nn : ℝ) = 2 * (Hn : ℝ) := by exact_mod_cast hNn_eq
    rw [h1] at h2NT; linarith
  rcases le_total |Y smid| |X smid| with hcone | hcone
  · have hind : ∀ m : ℕ, m ≤ Nn →
        (1 + r / 2) ^ m * |X smid| ≤ |X (((Nn + m : ℕ) : ℝ) * T)| ∧
        |Y (((Nn + m : ℕ) : ℝ) * T)| ≤ |X (((Nn + m : ℕ) : ℝ) * T)| := by
      intro m
      induction m with
      | zero => intro _; simp [smid, hcone]
      | succ m ih =>
        intro hm
        have ⟨hXih, hYih⟩ := ih (by omega)
        have hs0_nn : 0 ≤ ((Nn + m : ℕ) : ℝ) * T := by positivity
        have hs0_le : ((Nn + m : ℕ) : ℝ) * T + T ≤ L := by
          have hle : ((Nn + m + 1 : ℕ) : ℝ) ≤ 2 * (Nn : ℝ) := by exact_mod_cast (by omega : Nn + m + 1 ≤ 2 * Nn)
          have heq : ((Nn + m : ℕ) : ℝ) * T + T = ((Nn + m + 1 : ℕ) : ℝ) * T := by push_cast; ring
          rw [heq]; nlinarith only [hle, hT_pos, h2NT]
        have ⟨hXf, hYf⟩ := hfwd (((Nn + m : ℕ) : ℝ) * T) hs0_nn hs0_le hYih
        have heq : ((Nn + (m + 1) : ℕ) : ℝ) * T = ((Nn + m : ℕ) : ℝ) * T + T := by push_cast; ring
        rw [heq]
        refine ⟨?_, hYf⟩
        calc (1 + r / 2) ^ (m + 1) * |X smid|
            = (1 + r / 2) * ((1 + r / 2) ^ m * |X smid|) := by rw [pow_succ']; ring
          _ ≤ (1 + r / 2) * |X (((Nn + m : ℕ) : ℝ) * T)| :=
              mul_le_mul_of_nonneg_left hXih (by linarith)
          _ ≤ |X (((Nn + m : ℕ) : ℝ) * T + T)| := hXf
    let sstart : ℝ := ((Nn + Hn : ℕ) : ℝ) * T
    have hsplitL : (∫ s in (0 : ℝ)..L, w s ^ 2) =
        (∫ s in (0 : ℝ)..sstart, w s ^ 2) + ∫ s in sstart..L, w s ^ 2 :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hcont_w.pow 2).intervalIntegrable _ _) ((hcont_w.pow 2).intervalIntegrable _ _)).symm
    have hfirst_nn : 0 ≤ ∫ s in (0 : ℝ)..sstart, w s ^ 2 :=
      intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)
    have hL_eq : L = sstart + (Hn : ℝ) * T := by
      dsimp only [sstart]
      have h1 : (Nn : ℝ) = 2 * (Hn : ℝ) := by exact_mod_cast hNn_eq
      push_cast; rw [h1]; linarith
    have hsum : (∫ s in sstart..L, w s ^ 2) =
        ∑ j ∈ Finset.range Hn,
          ∫ s in (sstart + (j : ℝ) * T)..(sstart + ((j + 1 : ℕ) : ℝ) * T), w s ^ 2 := by
      rw [hL_eq]; exact integral_sum_periods (hcont_w.pow 2) sstart T Hn
    have hXmid_sq : E smid / 2 ≤ X smid ^ 2 := by
      dsimp only [E, rotE, X]
      have : Y smid ^ 2 ≤ X smid ^ 2 := sq_le_sq.mpr hcone
      linarith
    have hterm_ge : ∀ j ∈ Finset.range Hn,
        (T / 5) * ((1 + r / 2) ^ (2 * Hn) * (E smid / 2)) ≤
          ∫ s in (sstart + (j : ℝ) * T)..(sstart + ((j + 1 : ℕ) : ℝ) * T), w s ^ 2 := by
      intro j hj
      have hjlt : j < Hn := Finset.mem_range.mp hj
      have hstep_eq : sstart + ((j + 1 : ℕ) : ℝ) * T = (sstart + (j : ℝ) * T) + T := by
        push_cast; ring
      rw [hstep_eq]
      have hsj_eq : sstart + (j : ℝ) * T = ((Nn + (Hn + j) : ℕ) : ℝ) * T := by
        dsimp only [sstart]; push_cast; ring
      have hsj_nn : 0 ≤ sstart + (j : ℝ) * T := by positivity
      have hsj_le : sstart + (j : ℝ) * T + T ≤ L := by
        rw [hL_eq]
        have hjle : (j : ℝ) + 1 ≤ (Hn : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ Hn)
        nlinarith only [hjle, hT_pos]
      have hper := hl2_period (sstart + (j : ℝ) * T) hsj_nn hsj_le
      have ⟨hXg, _⟩ := hind (Hn + j) (by omega)
      rw [← hsj_eq] at hXg
      have hbase_le : (1 + r / 2) ^ Hn ≤ (1 + r / 2) ^ (Hn + j) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hXg2 : (1 + r / 2) ^ Hn * |X smid| ≤ |X (sstart + (j : ℝ) * T)| :=
        (mul_le_mul_of_nonneg_right hbase_le (abs_nonneg _)).trans hXg
      have hEge : (1 + r / 2) ^ (2 * Hn) * (E smid / 2) ≤ E (sstart + (j : ℝ) * T) := by
        have hsq : ((1 + r / 2) ^ Hn * |X smid|) ^ 2 ≤ |X (sstart + (j : ℝ) * T)| ^ 2 :=
          pow_le_pow_left₀ (by positivity) hXg2 2
        rw [mul_pow, ← pow_mul, mul_comm Hn 2, sq_abs, sq_abs] at hsq
        have hEX : X (sstart + (j : ℝ) * T) ^ 2 ≤ E (sstart + (j : ℝ) * T) := by
          dsimp only [E, rotE, X]; linarith [sq_nonneg (Y (sstart + (j : ℝ) * T))]
        have hmid := mul_le_mul_of_nonneg_left hXmid_sq (by positivity : 0 ≤ (1 + r / 2) ^ (2 * Hn))
        linarith
      have := mul_le_mul_of_nonneg_left hEge (by positivity : 0 ≤ T / 5)
      linarith
    have hsum_ge : (Hn : ℝ) * ((T / 5) * ((1 + r / 2) ^ (2 * Hn) * (E smid / 2))) ≤
        ∫ s in sstart..L, w s ^ 2 := by
      rw [hsum]
      calc (Hn : ℝ) * ((T / 5) * ((1 + r / 2) ^ (2 * Hn) * (E smid / 2)))
          = ∑ _ ∈ Finset.range Hn, (T / 5) * ((1 + r / 2) ^ (2 * Hn) * (E smid / 2)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range Hn,
            ∫ s in (sstart + (j : ℝ) * T)..(sstart + ((j + 1 : ℕ) : ℝ) * T), w s ^ 2 :=
            Finset.sum_le_sum hterm_ge
    have hlhs : (Hn : ℝ) * ((T / 5) * ((1 + r / 2) ^ (2 * Hn) * (E smid / 2))) =
        (L / 40) * (1 + r / 2) ^ (2 * Hn) * E smid := by
      linear_combination ((1 + r / 2) ^ (2 * Hn) * E smid / 10) * hHT
    linarith
  · have hind : ∀ m : ℕ, m ≤ Nn →
        (1 + r / 2) ^ m * |Y smid| ≤ |Y (((Nn - m : ℕ) : ℝ) * T)| ∧
        |X (((Nn - m : ℕ) : ℝ) * T)| ≤ |Y (((Nn - m : ℕ) : ℝ) * T)| := by
      intro m
      induction m with
      | zero => intro _; simp [smid, hcone]
      | succ m ih =>
        intro hm
        have ⟨hYih, hXih⟩ := ih (by omega)
        have hs0_nn : 0 ≤ ((Nn - (m + 1) : ℕ) : ℝ) * T := by positivity
        have heq : ((Nn - (m + 1) : ℕ) : ℝ) * T + T = ((Nn - m : ℕ) : ℝ) * T := by
          have hnat : Nn - (m + 1) + 1 = Nn - m := by omega
          have hcast : ((Nn - (m + 1) : ℕ) : ℝ) + 1 = ((Nn - m : ℕ) : ℝ) := by exact_mod_cast hnat
          linear_combination T * hcast
        have hs0_le : ((Nn - (m + 1) : ℕ) : ℝ) * T + T ≤ L := by
          rw [heq]
          have hle : ((Nn - m : ℕ) : ℝ) ≤ 2 * (Nn : ℝ) := by exact_mod_cast (by omega : Nn - m ≤ 2 * Nn)
          nlinarith only [hle, hT_pos, h2NT]
        rw [← heq] at hXih hYih
        have ⟨hYb, hXb⟩ := hbwd (((Nn - (m + 1) : ℕ) : ℝ) * T) hs0_nn hs0_le hXih
        refine ⟨?_, hXb⟩
        calc (1 + r / 2) ^ (m + 1) * |Y smid|
            = (1 + r / 2) * ((1 + r / 2) ^ m * |Y smid|) := by rw [pow_succ']; ring
          _ ≤ (1 + r / 2) * |Y (((Nn - (m + 1) : ℕ) : ℝ) * T + T)| :=
              mul_le_mul_of_nonneg_left hYih (by linarith)
          _ ≤ |Y (((Nn - (m + 1) : ℕ) : ℝ) * T)| := hYb
    let send : ℝ := (Hn : ℝ) * T
    have hsplitL : (∫ s in (0 : ℝ)..L, w s ^ 2) =
        (∫ s in (0 : ℝ)..send, w s ^ 2) + ∫ s in send..L, w s ^ 2 :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hcont_w.pow 2).intervalIntegrable _ _) ((hcont_w.pow 2).intervalIntegrable _ _)).symm
    have hsec_nn : 0 ≤ ∫ s in send..L, w s ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith [hHT, hL_pos]) (fun _ _ => sq_nonneg _)
    have hsum : (∫ s in (0 : ℝ)..send, w s ^ 2) =
        ∑ j ∈ Finset.range Hn,
          ∫ s in ((0 : ℝ) + (j : ℝ) * T)..((0 : ℝ) + ((j + 1 : ℕ) : ℝ) * T), w s ^ 2 := by
      have hsend : send = (0 : ℝ) + (Hn : ℝ) * T := by dsimp only [send]; ring
      rw [hsend]; exact integral_sum_periods (hcont_w.pow 2) 0 T Hn
    have hYmid_sq : E smid / 2 ≤ Y smid ^ 2 := by
      dsimp only [E, rotE, Y]
      have : X smid ^ 2 ≤ Y smid ^ 2 := sq_le_sq.mpr hcone
      linarith
    have hterm_ge : ∀ j ∈ Finset.range Hn,
        (T / 5) * ((1 + r / 2) ^ (2 * Hn) * (E smid / 2)) ≤
          ∫ s in ((0 : ℝ) + (j : ℝ) * T)..((0 : ℝ) + ((j + 1 : ℕ) : ℝ) * T), w s ^ 2 := by
      intro j hj
      have hjlt : j < Hn := Finset.mem_range.mp hj
      have hstep_eq : (0 : ℝ) + ((j + 1 : ℕ) : ℝ) * T = ((0 : ℝ) + (j : ℝ) * T) + T := by
        push_cast; ring
      rw [hstep_eq]
      have hsj_nn : 0 ≤ (0 : ℝ) + (j : ℝ) * T := by positivity
      have hsj_le : (0 : ℝ) + (j : ℝ) * T + T ≤ L := by
        have hjle : (j : ℝ) + 1 ≤ (Hn : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ Hn)
        nlinarith only [hjle, hT_pos, hHT, hL_pos]
      have hper := hl2_period ((0 : ℝ) + (j : ℝ) * T) hsj_nn hsj_le
      have ⟨hYg, _⟩ := hind (Nn - j) (by omega)
      have hsub_eq : Nn - (Nn - j) = j := by omega
      rw [hsub_eq] at hYg
      have hsj_eq : (0 : ℝ) + (j : ℝ) * T = (j : ℝ) * T := zero_add _
      rw [← hsj_eq] at hYg
      have hbase_le : (1 + r / 2) ^ Hn ≤ (1 + r / 2) ^ (Nn - j) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hYg2 : (1 + r / 2) ^ Hn * |Y smid| ≤ |Y ((0 : ℝ) + (j : ℝ) * T)| :=
        (mul_le_mul_of_nonneg_right hbase_le (abs_nonneg _)).trans hYg
      have hEge : (1 + r / 2) ^ (2 * Hn) * (E smid / 2) ≤ E ((0 : ℝ) + (j : ℝ) * T) := by
        have hsq : ((1 + r / 2) ^ Hn * |Y smid|) ^ 2 ≤ |Y ((0 : ℝ) + (j : ℝ) * T)| ^ 2 :=
          pow_le_pow_left₀ (by positivity) hYg2 2
        rw [mul_pow, ← pow_mul, mul_comm Hn 2, sq_abs, sq_abs] at hsq
        have hEY : Y ((0 : ℝ) + (j : ℝ) * T) ^ 2 ≤ E ((0 : ℝ) + (j : ℝ) * T) := by
          dsimp only [E, rotE, Y]; linarith [sq_nonneg (X ((0 : ℝ) + (j : ℝ) * T))]
        have hmid := mul_le_mul_of_nonneg_left hYmid_sq (by positivity : 0 ≤ (1 + r / 2) ^ (2 * Hn))
        linarith
      have := mul_le_mul_of_nonneg_left hEge (by positivity : 0 ≤ T / 5)
      linarith
    have hsum_ge : (Hn : ℝ) * ((T / 5) * ((1 + r / 2) ^ (2 * Hn) * (E smid / 2))) ≤
        ∫ s in (0 : ℝ)..send, w s ^ 2 := by
      rw [hsum]
      calc (Hn : ℝ) * ((T / 5) * ((1 + r / 2) ^ (2 * Hn) * (E smid / 2)))
          = ∑ _ ∈ Finset.range Hn, (T / 5) * ((1 + r / 2) ^ (2 * Hn) * (E smid / 2)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range Hn,
            ∫ s in ((0 : ℝ) + (j : ℝ) * T)..((0 : ℝ) + ((j + 1 : ℕ) : ℝ) * T), w s ^ 2 :=
            Finset.sum_le_sum hterm_ge
    have hlhs : (Hn : ℝ) * ((T / 5) * ((1 + r / 2) ^ (2 * Hn) * (E smid / 2))) =
        (L / 40) * (1 + r / 2) ^ (2 * Hn) * E smid := by
      linear_combination ((1 + r / 2) ^ (2 * Hn) * E smid / 10) * hHT
    linarith

lemma floquet_power_bound (k : ℕ) :
    80 * omegaSeq k ^ 2 < LSeq k * (2 : ℝ) ^ (8 * k + 80) * (1 / 2 : ℝ) ^ k := by
  let om0 : ℝ := omegaSeq k
  have hom0_pos : 0 < om0 := omegaSeq_pos k
  have hom_eq : om0 = (8 * (k : ℝ) + 80) * (2 : ℝ) ^ (2 * k + 16) * Real.pi := by
    dsimp only [om0, omegaSeq, NSeq, HSeq, LSeq]
    have hL_eq : ((1 / 2 : ℝ) ^ (k + 2))⁻¹ = (2 : ℝ) ^ (k + 2) := by
      rw [one_div, inv_pow, inv_inv]
    rw [div_eq_mul_inv, hL_eq]
    push_cast
    have hpow : (2 : ℝ) ^ (k + 13) * (2 : ℝ) ^ (k + 2) * 2 = (2 : ℝ) ^ (2 * k + 16) := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    linear_combination (4 * (k : ℝ) + 40) * 2 * Real.pi * hpow
  have hlin := lin_le_pow_two k
  have hpi4 : Real.pi < 4 := pi_lt_four
  have hom_lt : om0 < (2 : ℝ) ^ (3 * k + 25) := by
    rw [hom_eq]
    have hpos2 : (0 : ℝ) < (8 * (k : ℝ) + 80) * (2 : ℝ) ^ (2 * k + 16) := by positivity
    have h1 : (8 * (k : ℝ) + 80) * (2 : ℝ) ^ (2 * k + 16) * Real.pi <
        (8 * (k : ℝ) + 80) * (2 : ℝ) ^ (2 * k + 16) * 4 := mul_lt_mul_of_pos_left hpi4 hpos2
    have h2 : (8 * (k : ℝ) + 80) * (2 : ℝ) ^ (2 * k + 16) * 4 ≤
        (2 : ℝ) ^ (k + 7) * (2 : ℝ) ^ (2 * k + 16) * 4 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlin (by positivity)) (by norm_num)
    have h3 : (2 : ℝ) ^ (k + 7) * (2 : ℝ) ^ (2 * k + 16) * 4 = (2 : ℝ) ^ (3 * k + 25) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h4, ← pow_add, ← pow_add]; congr 1; omega
    linarith
  have hom_sq_lt : om0 ^ 2 < (2 : ℝ) ^ (6 * k + 50) := by
    have h1 : om0 ^ 2 < ((2 : ℝ) ^ (3 * k + 25)) ^ 2 :=
      pow_lt_pow_left₀ hom_lt hom0_pos.le (by norm_num)
    rw [← pow_mul, show (3 * k + 25) * 2 = 6 * k + 50 by omega] at h1
    exact h1
  have hlhs_lt : 80 * om0 ^ 2 < (2 : ℝ) ^ (6 * k + 57) := by
    have h80 : (80 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
    have h1 : 80 * om0 ^ 2 < 80 * (2 : ℝ) ^ (6 * k + 50) := by linarith
    have h2 : 80 * (2 : ℝ) ^ (6 * k + 50) ≤ (2 : ℝ) ^ 7 * (2 : ℝ) ^ (6 * k + 50) :=
      mul_le_mul_of_nonneg_right h80 (by positivity)
    have h3 : (2 : ℝ) ^ 7 * (2 : ℝ) ^ (6 * k + 50) = (2 : ℝ) ^ (6 * k + 57) := by
      rw [← pow_add]; congr 1; omega
    linarith
  have hrhs_eq : LSeq k * (2 : ℝ) ^ (8 * k + 80) * (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ (6 * k + 78) := by
    unfold LSeq
    have h1 : (1 / 2 : ℝ) ^ (k + 2) * (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (2 * k + 2) := by
      rw [← pow_add]; congr 1; omega
    have h2 : (2 : ℝ) ^ (8 * k + 80) = (2 : ℝ) ^ (2 * k + 2) * (2 : ℝ) ^ (6 * k + 78) := by
      rw [← pow_add]; congr 1; omega
    calc (1 / 2 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (8 * k + 80) * (1 / 2 : ℝ) ^ k
        = ((1 / 2 : ℝ) ^ (k + 2) * (1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ (8 * k + 80) := by ring
      _ = (1 / 2 : ℝ) ^ (2 * k + 2) * ((2 : ℝ) ^ (2 * k + 2) * (2 : ℝ) ^ (6 * k + 78)) := by
            rw [h1, h2]
      _ = ((1 / 2 : ℝ) * 2) ^ (2 * k + 2) * (2 : ℝ) ^ (6 * k + 78) := by
            rw [← mul_assoc, ← mul_pow]
      _ = (2 : ℝ) ^ (6 * k + 78) := by norm_num
  rw [hrhs_eq]
  have hpow_lt : (2 : ℝ) ^ (6 * k + 57) < (2 : ℝ) ^ (6 * k + 78) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  linarith

lemma floquet_numeric_finish (k : ℕ) {r E_mid : ℝ}
    (hr_pos : 0 < r) (hr_lower : (1 / 2 : ℝ) * epsSeq k ≤ r)
    (hE_nn : 0 ≤ E_mid)
    (hbound : (LSeq k / 80) * (1 + r / 2) ^ (2 * HSeq k) * E_mid ≤ 1) :
    omegaSeq k ^ 2 * E_mid < (1 / 2 : ℝ) ^ k := by
  let om0 : ℝ := omegaSeq k
  let L : ℝ := LSeq k
  let Hn : ℕ := HSeq k
  have hL_pos : 0 < L := LSeq_pos k
  have hbern : (2 : ℝ) ^ (8 * k + 80) ≤ (1 + r / 2) ^ (2 * Hn) := by
    have h2H : 2 * Hn = 2 ^ (k + 13) * (8 * k + 80) := by dsimp only [Hn, HSeq]; ring
    rw [h2H, pow_mul]
    have hbase : (2 : ℝ) ≤ (1 + r / 2) ^ (2 ^ (k + 13)) := by
      have h1 : 1 + ((2 ^ (k + 13) : ℕ) : ℝ) * (r / 2) ≤ (1 + r / 2) ^ (2 ^ (k + 13)) :=
        one_add_mul_le_pow (by linarith) _
      have hr2 : (1 / 2 : ℝ) ^ (k + 13) ≤ r / 2 := by
        have h1' : (1 / 2 : ℝ) ^ (k + 13) = (1 / 8192 : ℝ) * (1 / 2 : ℝ) ^ k := by
          rw [pow_add]; norm_num; ring
        have h2' : (1 / 8000 : ℝ) * (1 / 2 : ℝ) ^ k ≤ r / 2 := by
          have h3 : (1 / 2 : ℝ) * epsSeq k = (1 / 4000 : ℝ) * (1 / 2 : ℝ) ^ k := by
            unfold epsSeq; ring
          linarith
        have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
        linarith
      have hmul : (1 : ℝ) ≤ ((2 ^ (k + 13) : ℕ) : ℝ) * (r / 2) := by
        have hprod : ((2 ^ (k + 13) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 13) = 1 := by
          push_cast; rw [← mul_pow]; norm_num
        calc (1 : ℝ) = ((2 ^ (k + 13) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 13) := hprod.symm
          _ ≤ ((2 ^ (k + 13) : ℕ) : ℝ) * (r / 2) := mul_le_mul_of_nonneg_left hr2 (by positivity)
      linarith
    exact pow_le_pow_left₀ (by norm_num) hbase _
  have hE_upper : E_mid * (L * (2 : ℝ) ^ (8 * k + 80)) ≤ 80 := by
    have h2 : (L / 80) * (2 : ℝ) ^ (8 * k + 80) * E_mid ≤
        (L / 80) * (1 + r / 2) ^ (2 * Hn) * E_mid :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbern (by positivity)) hE_nn
    have h3 : (L / 80) * (2 : ℝ) ^ (8 * k + 80) * E_mid ≤ 1 := h2.trans hbound
    have h4 : E_mid * (L * (2 : ℝ) ^ (8 * k + 80)) =
        80 * ((L / 80) * (2 : ℝ) ^ (8 * k + 80) * E_mid) := by ring
    linarith
  have hnum_lt : 80 * om0 ^ 2 < L * (2 : ℝ) ^ (8 * k + 80) * (1 / 2 : ℝ) ^ k :=
    floquet_power_bound k
  have hden_pos : 0 < L * (2 : ℝ) ^ (8 * k + 80) := by positivity
  have hfinal1 : (om0 ^ 2 * E_mid) * (L * (2 : ℝ) ^ (8 * k + 80)) ≤ 80 * om0 ^ 2 := by
    calc (om0 ^ 2 * E_mid) * (L * (2 : ℝ) ^ (8 * k + 80))
        = om0 ^ 2 * (E_mid * (L * (2 : ℝ) ^ (8 * k + 80))) := by ring
      _ ≤ om0 ^ 2 * 80 := mul_le_mul_of_nonneg_left hE_upper (sq_nonneg _)
      _ = 80 * om0 ^ 2 := by ring
  have hcomm : (1 / 2 : ℝ) ^ k * (L * (2 : ℝ) ^ (8 * k + 80)) =
      L * (2 : ℝ) ^ (8 * k + 80) * (1 / 2 : ℝ) ^ k := by ring
  have hfinal2 : (om0 ^ 2 * E_mid) * (L * (2 : ℝ) ^ (8 * k + 80)) <
      (1 / 2 : ℝ) ^ k * (L * (2 : ℝ) ^ (8 * k + 80)) := by linarith
  exact lt_of_mul_lt_mul_right hfinal2 hden_pos.le

lemma floquet_small_amplitude (k : ℕ) {lam : ℝ} (hlam : lam ∈ Icc (lam1Seq k) (lam2Seq k))
    {v v' : ℝ → ℝ}
    (hdv : ∀ y, HasDerivAt v (v' y) y)
    (hdv' : ∀ y, HasDerivAt v' (-(qFun lam y * v y)) y)
    (hnorm : (∫ y in (0 : ℝ)..2, v y ^ 2 / cFun y) = 1) :
    let yk := aSeq k + (NSeq k : ℝ) * TSeq k
    yk ∈ Icc (0 : ℝ) 2 ∧ v yk ^ 2 + v' yk ^ 2 < (1 / 2 : ℝ) ^ k := by
  intro yk
  let om0 : ℝ := omegaSeq k
  let T : ℝ := TSeq k
  let eps : ℝ := epsSeq k
  let L : ℝ := LSeq k
  let Hn : ℕ := HSeq k
  let Nn : ℕ := NSeq k
  have hom0_pos : 0 < om0 := omegaSeq_pos k
  have hom0_ge : 100000 ≤ om0 := omegaSeq_ge k
  have hT_pos : 0 < T := TSeq_pos k
  have heps_pos : 0 < eps := epsSeq_pos k
  have heps_le : eps ≤ 1 / 2000 := epsSeq_le k
  have hL_pos : 0 < L := LSeq_pos k
  have homT : om0 * T = Real.pi := omegaSeq_mul_TSeq k
  have h2NT : 2 * (Nn : ℝ) * T = L := two_NSeq_mul_TSeq k
  have hNn_eq : Nn = 2 * Hn := rfl
  have hyk_mem : yk ∈ Icc (0 : ℝ) 2 := by
    have ha := aSeq_pos k
    have hb := bSeq_le_half k
    have hba := bSeq_sub_aSeq k
    have hNT : (Nn : ℝ) * T = L / 2 := by linarith
    dsimp only [yk]
    constructor <;> linarith
  refine ⟨hyk_mem, ?_⟩
  have hlam_ge3 : 3 ≤ lam := (lam1Seq_ge_three k).trans hlam.1
  let om : ℝ := Real.sqrt (lam - 1)
  have hom_pos : 0 < om := Real.sqrt_pos.mpr (by linarith)
  have hom_sq : om ^ 2 = lam - 1 := Real.sq_sqrt (by linarith)
  have hom_bounds : om1Seq k ≤ om ∧ om ≤ om2Seq k := by
    have h1 : om1Seq k ^ 2 ≤ om ^ 2 := by unfold lam1Seq at hlam; linarith [hlam.1]
    have h2 : om ^ 2 ≤ om2Seq k ^ 2 := by unfold lam2Seq at hlam; linarith [hlam.2]
    have hom1_nn : 0 ≤ om1Seq k := by linarith [om1Seq_gt_two k]
    have hom2_nn : 0 ≤ om2Seq k := by unfold om2Seq deltaSeq; positivity
    exact ⟨by nlinarith only [h1, hom1_nn, hom_pos], by nlinarith only [h2, hom2_nn, hom_pos]⟩
  have hom_diff : |om - om0| ≤ (eps / 20) * om0 := by
    rw [abs_le]
    unfold om1Seq om2Seq deltaSeq at hom_bounds
    constructor <;> linarith [hom_bounds.1, hom_bounds.2]
  have hlam_ratio : (9 / 10 : ℝ) * om0 ^ 2 ≤ lam ∧ lam ≤ (11 / 10 : ℝ) * om0 ^ 2 := by
    have h1 : (19 / 20 : ℝ) * om0 ≤ om := (om1Seq_ge k).trans hom_bounds.1
    have h2 : om ≤ (101 / 100 : ℝ) * om0 := by
      have := (abs_le.mp hom_diff).2
      nlinarith only [this, heps_le, hom0_pos]
    have h2sq : om ^ 2 ≤ ((101 / 100 : ℝ) * om0) ^ 2 := pow_le_pow_left₀ hom_pos.le h2 2
    exact ⟨by nlinarith only [h1, hom_sq, hom0_pos],
           by nlinarith only [h2sq, hom_sq, hom0_ge]⟩
  let a_amp : ℝ := lam * eps / om0
  let d_det : ℝ := (om ^ 2 - om0 ^ 2) / om0
  let K : ℝ := |d_det| + a_amp
  let r : ℝ := a_amp * T / 4
  have ha_pos : 0 < a_amp := by positivity
  have ha_bounds : (9 / 10 : ℝ) * eps * om0 ≤ a_amp ∧ a_amp ≤ (11 / 10 : ℝ) * eps * om0 := by
    dsimp only [a_amp]
    constructor
    · rw [le_div_iff₀ hom0_pos]; nlinarith only [hlam_ratio.1, heps_pos]
    · rw [div_le_iff₀ hom0_pos]; nlinarith only [hlam_ratio.2, heps_pos]
  have haT_bounds : (27 / 10 : ℝ) * eps ≤ a_amp * T ∧ a_amp * T ≤ 11 / 5000 := by
    have hpi1 : (3 : ℝ) ≤ Real.pi := three_le_pi
    have hpi2 : Real.pi < 4 := pi_lt_four
    have h1 : (9 / 10 : ℝ) * eps * Real.pi ≤ a_amp * T := by
      calc (9 / 10 : ℝ) * eps * Real.pi = ((9 / 10 : ℝ) * eps * om0) * T := by rw [← homT]; ring
        _ ≤ a_amp * T := mul_le_mul_of_nonneg_right ha_bounds.1 hT_pos.le
    have h2 : a_amp * T ≤ (11 / 10 : ℝ) * eps * Real.pi := by
      calc a_amp * T ≤ ((11 / 10 : ℝ) * eps * om0) * T :=
            mul_le_mul_of_nonneg_right ha_bounds.2 hT_pos.le
        _ = (11 / 10 : ℝ) * eps * Real.pi := by rw [← homT]; ring
    exact ⟨by nlinarith only [h1, hpi1, heps_pos],
           by nlinarith only [h2, hpi2, heps_pos, heps_le]⟩
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hr_lt1 : r < 1 := by dsimp only [r]; linarith [haT_bounds.2]
  have hr_lower : (1 / 2 : ℝ) * eps ≤ r := by dsimp only [r]; linarith [haT_bounds.1]
  have hd_bound : |d_det| ≤ a_amp / 8 := by
    have hfac : om ^ 2 - om0 ^ 2 = (om - om0) * (om + om0) := by ring
    dsimp only [d_det]
    rw [hfac, abs_div, abs_mul, abs_of_pos hom0_pos, div_le_iff₀ hom0_pos]
    have hsum : |om + om0| ≤ (21 / 10 : ℝ) * om0 := by
      rw [abs_of_pos (by positivity)]
      nlinarith only [(abs_le.mp hom_diff).2, heps_le, hom0_pos]
    have hmul_a := mul_le_mul_of_nonneg_right ha_bounds.1 hom0_pos.le
    calc |om - om0| * |om + om0|
        ≤ ((eps / 20) * om0) * ((21 / 10 : ℝ) * om0) :=
          mul_le_mul hom_diff hsum (abs_nonneg _) (by positivity)
      _ ≤ (a_amp / 8) * om0 := by
          have heq1 : (eps / 20) * om0 * ((21 / 10 : ℝ) * om0) = (21 / 200 : ℝ) * (eps * om0 ^ 2) := by ring
          have heq2 : (9 / 10 : ℝ) * eps * om0 * om0 = (9 / 10 : ℝ) * (eps * om0 ^ 2) := by ring
          have hnn : 0 ≤ eps * om0 ^ 2 := by positivity
          linarith
  have hdT_bound : |d_det| * T / 2 ≤ r / 4 := by dsimp only [r]; nlinarith only [hd_bound, hT_pos]
  have hKT_le_r : K * T ≤ (9 / 2 : ℝ) * r := by dsimp only [K, r]; nlinarith only [hd_bound, hT_pos]
  have hKT_small : K * T ≤ 1 / 400 := by dsimp only [K]; nlinarith only [hd_bound, haT_bounds.2, hT_pos]
  have hrem_small : 8 * (K * T) ^ 2 ≤ r / 10 := by
    have h1 : (K * T) ^ 2 ≤ (1 / 400) * ((9 / 2 : ℝ) * r) := by
      calc (K * T) ^ 2 = (K * T) * (K * T) := sq _
        _ ≤ (1 / 400) * ((9 / 2 : ℝ) * r) :=
          mul_le_mul hKT_small hKT_le_r (by positivity) (by norm_num)
    linarith
  let w : ℝ → ℝ := fun s => v (aSeq k + s)
  let w' : ℝ → ℝ := fun s => v' (aSeq k + s)
  have hdw : ∀ s, HasDerivAt w (w' s) s := fun s =>
    ((hdv (aSeq k + s)).comp s ((hasDerivAt_id s).const_add (aSeq k))).congr_deriv (mul_one _)
  have hdw' : ∀ s, HasDerivAt w' (-(qFun lam (aSeq k + s) * w s)) s := fun s =>
    ((hdv' (aSeq k + s)).comp s ((hasDerivAt_id s).const_add (aSeq k))).congr_deriv (mul_one _)
  have hcont_w : Continuous w := continuous_iff_continuousAt.mpr fun s => (hdw s).continuousAt
  have hcont_w' : Continuous w' := continuous_iff_continuousAt.mpr fun s => (hdw' s).continuousAt
  have hq_on : ∀ s ∈ Icc (0 : ℝ) L,
      (qFun lam (aSeq k + s) - om0 ^ 2) / om0 = d_det + a_amp * Real.sin (2 * om0 * s) := by
    intro s hs
    have hmem : aSeq k + s ∈ Icc (aSeq k) (bSeq k) := by
      have hba := bSeq_sub_aSeq k; constructor <;> linarith [hs.1, hs.2]
    unfold qFun
    rw [pFun_eq_on_Icc k hmem, show aSeq k + s - aSeq k = s by ring]
    dsimp only [d_det, a_amp, om0, eps]
    have hlam_eq : lam - 1 = om ^ 2 := hom_sq.symm
    have hne : omegaSeq k ≠ 0 := hom0_pos.ne'
    field_simp
    linarith [hlam_eq]
  have hdX : ∀ s ∈ Icc (0 : ℝ) L,
      HasDerivAt (rotX om0 w w') ((d_det + a_amp * Real.sin (2 * om0 * s)) *
        (w s * Real.sin (om0 * s))) s := by
    intro s hs
    have hlin : HasDerivAt (fun t => om0 * t) om0 s := by
      simpa using (hasDerivAt_id s).const_mul om0
    have h1 := (hdw s).mul hlin.cos
    have h2 := ((hdw' s).div_const om0).mul hlin.sin
    refine (h1.sub h2).congr_deriv ?_
    rw [← hq_on s hs]
    have hne : om0 ≠ 0 := hom0_pos.ne'
    field_simp
    ring
  have hdY : ∀ s ∈ Icc (0 : ℝ) L,
      HasDerivAt (rotY om0 w w') (-(d_det + a_amp * Real.sin (2 * om0 * s)) *
        (w s * Real.cos (om0 * s))) s := by
    intro s hs
    have hlin : HasDerivAt (fun t => om0 * t) om0 s := by
      simpa using (hasDerivAt_id s).const_mul om0
    have h1 := (hdw s).mul hlin.sin
    have h2 := ((hdw' s).div_const om0).mul hlin.cos
    refine (h1.add h2).congr_deriv ?_
    rw [← hq_on s hs]
    have hne : om0 ≠ 0 := hom0_pos.ne'
    field_simp
    ring
  obtain ⟨hfwd, hbwd, hl2_period⟩ :=
    floquet_one_period_step hom0_pos hT_pos homT ha_pos rfl rfl hr_pos hr_lt1 hdT_bound hKT_small
      hrem_small hcont_w hcont_w' hdX hdY
  have hL2_total := floquet_L2_total_bound hT_pos hL_pos hr_pos hNn_eq h2NT hcont_w hfwd hbwd hl2_period
  have hnorm_ge : (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..L, w s ^ 2) ≤ 1 := by
    have hcont_v : Continuous v := continuous_iff_continuousAt.mpr fun y => (hdv y).continuousAt
    have hcont_vc : Continuous (fun y => v y ^ 2 / cFun y) :=
      (hcont_v.pow 2).div continuous_cFun (fun y => (cFun_pos y).ne')
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_vc.intervalIntegrable (μ := volume) 0 (aSeq k))
      (hcont_vc.intervalIntegrable (μ := volume) (aSeq k) (bSeq k))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_vc.intervalIntegrable (μ := volume) 0 (bSeq k))
      (hcont_vc.intervalIntegrable (μ := volume) (bSeq k) 2)
    have hI1 : 0 ≤ ∫ y in (0 : ℝ)..(aSeq k), v y ^ 2 / cFun y :=
      intervalIntegral.integral_nonneg (aSeq_pos k).le (fun y _ => div_nonneg (sq_nonneg _) (cFun_pos y).le)
    have hI3 : 0 ≤ ∫ y in (bSeq k)..2, v y ^ 2 / cFun y :=
      intervalIntegral.integral_nonneg (by linarith [bSeq_le_half k])
        (fun y _ => div_nonneg (sq_nonneg _) (cFun_pos y).le)
    have hI2 : (1 / 2 : ℝ) * (∫ y in (aSeq k)..(bSeq k), v y ^ 2) ≤
        ∫ y in (aSeq k)..(bSeq k), v y ^ 2 / cFun y := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (aSeq_lt_bSeq k).le
        ((continuous_const.mul (hcont_v.pow 2)).intervalIntegrable _ _)
        (hcont_vc.intervalIntegrable _ _) fun y _ => ?_
      have hc2 := (cFun_bounds y).2
      have hcp := cFun_pos y
      rw [le_div_iff₀ hcp]
      nlinarith only [hc2, sq_nonneg (v y)]
    have hshift : (∫ s in (0 : ℝ)..L, w s ^ 2) = ∫ y in (aSeq k)..(bSeq k), v y ^ 2 := by
      have h := intervalIntegral.integral_comp_add_left (f := fun y => v y ^ 2) (a := (0 : ℝ)) (b := L) (aSeq k)
      have hab : aSeq k + L = bSeq k := by linarith [bSeq_sub_aSeq k]
      rw [add_zero, hab] at h
      exact h
    linarith
  have hbound : (L / 80) * (1 + r / 2) ^ (2 * Hn) * rotE om0 w w' ((Nn : ℝ) * T) ≤ 1 := by
    have hhalf : (L / 80) * (1 + r / 2) ^ (2 * Hn) * rotE om0 w w' ((Nn : ℝ) * T) =
        (1 / 2 : ℝ) * ((L / 40) * (1 + r / 2) ^ (2 * Hn) * rotE om0 w w' ((Nn : ℝ) * T)) := by ring
    linarith
  have hamp_le : v yk ^ 2 + v' yk ^ 2 ≤ om0 ^ 2 * rotE om0 w w' ((Nn : ℝ) * T) := by
    have hvyk : v yk = w ((Nn : ℝ) * T) := rfl
    have hv'yk : v' yk = w' ((Nn : ℝ) * T) := rfl
    rw [hvyk, hv'yk, rotE_eq]
    have h1 : (1 : ℝ) ≤ om0 ^ 2 := by nlinarith only [hom0_ge]
    have h2 : om0 ^ 2 * (w' ((Nn : ℝ) * T) / om0) ^ 2 = w' ((Nn : ℝ) * T) ^ 2 := by
      have hne : om0 ≠ 0 := hom0_pos.ne'
      field_simp
    nlinarith only [h1, h2, sq_nonneg (w ((Nn : ℝ) * T))]
  exact lt_of_le_of_lt hamp_le
    (floquet_numeric_finish k hr_pos hr_lower (rotE_nonneg om0 w w' _) hbound)

lemma exists_small_mode (k : ℕ) :
    ∃ (lam : ℝ) (v : ℝ → ℝ),
      (sSup (cFun '' Icc (0 : ℝ) 2) + 1) * 1 ≤ lam ∧
      OMA.S_arxiv_2212_05872.IsNormalizedMode 2 cFun 1 lam v ∧
      ∃ y ∈ Icc (0 : ℝ) 2, v y ^ 2 + derivWithin v (Icc (0 : ℝ) 2) y ^ 2 < (1 / 2 : ℝ) ^ k := by
  obtain ⟨lam, hlam, hzero⟩ := exists_eigenvalue_in_window k
  let I : ℝ := ∫ y in (0 : ℝ)..2, uSol lam y ^ 2 / cFun y
  let sc : ℝ := (Real.sqrt I)⁻¹
  let v : ℝ → ℝ := fun y => sc * uSol lam y
  let v' : ℝ → ℝ := fun y => sc * uDeriv lam y
  have hmode : OMA.S_arxiv_2212_05872.IsNormalizedMode 2 cFun 1 lam v :=
    normalizedMode_of_uSol hzero
  have hlam_ge : (sSup (cFun '' Icc (0 : ℝ) 2) + 1) * 1 ≤ lam := by
    linarith [cM_le_two, lam1Seq_ge_three k, hlam.1]
  have hdv : ∀ y, HasDerivAt v (v' y) y := fun y => (hasDerivAt_uSol lam y).const_mul sc
  have hdv' : ∀ y, HasDerivAt v' (-(qFun lam y * v y)) y := fun y => by
    refine ((hasDerivAt_uDeriv lam y).const_mul sc).congr_deriv ?_
    dsimp only [v]; ring
  have hnorm : (∫ y in (0 : ℝ)..2, v y ^ 2 / cFun y) = 1 := hmode.2.2.2.1
  obtain ⟨hyk_mem, hsmall⟩ := floquet_small_amplitude k hlam hdv hdv' hnorm
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 2) := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2)
  have hder_eq : derivWithin v (Icc (0 : ℝ) 2) (aSeq k + (NSeq k : ℝ) * TSeq k) =
      v' (aSeq k + (NSeq k : ℝ) * TSeq k) :=
    (hdv _).hasDerivWithinAt.derivWithin (huniq _ hyk_mem)
  refine ⟨lam, v, hlam_ge, hmode, aSeq k + (NSeq k : ℝ) * TSeq k, hyk_mem, ?_⟩
  rw [hder_eq]
  exact hsmall

end

end OMA_2212_05872_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2212_05872.main) := by
  intro hmain
  have hmin := hmain 1 zero_lt_one OMA_2212_05872_Proof.dom1 OMA_2212_05872_Proof.dom1_smooth
    2 (by norm_num) OMA_2212_05872_Proof.cFun OMA_2212_05872_Proof.continuous_cFun.continuousOn
    (fun y _ => OMA_2212_05872_Proof.cFun_pos y) OMA_2212_05872_Proof.cFun_nonconst 1 zero_lt_one
  rcases hmin with ⟨lower, hlower_pos, hbound⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hlower_pos (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨lam, v, hlam, hmode, y, hy, hsmall⟩ := OMA_2212_05872_Proof.exists_small_mode k
  have hge := hbound 1 lam v OMA_2212_05872_Proof.transverse_eigenvalue_one hlam hmode y hy
  linarith
