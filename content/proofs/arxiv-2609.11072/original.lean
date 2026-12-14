/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @AkiRA-COM-FP (upstream commit 98d08ba50d4b18e5e10aad25fda9327c5e7430e8).
Proof from @apullin (PR #198725, commit 37c789d0354b3603721d64101719b11cdcb0d0d9).
Source: https://github.com/apullin/open-math-agents/blob/37c789d0354b3603721d64101719b11cdcb0d0d9/proofs/arxiv-2609.11072.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_2609_11072
import Mathlib

/-!
Problem: arxiv-2609.11072. Credit: @apullin.

Ce Xu and Jianqiang Zhao, Rational Approximations for Reciprocals of
Multiple Zeta Values and Trivariate Cauchy Numbers, arXiv:2609.11072v1,
Conjecture 1.3. Their contour method for small depths motivates the
coefficient extraction below.

The general argument first proves nonvanishing on the closed unit disk
away from 1 using successive primitives. In the variable w = -log(1-z),
the derivative recurrences give growth estimates across the strip up to
the upper edge of the cut. They yield a strict cut sign close to 1; a
local contour deformation then gives eventual negativity. Finally,
subtract the radial limit and take partial sums of the coefficients
to obtain all the strict lower bounds.
-/

open scoped BigOperators
open OMA.S_arxiv_2609_11072
namespace CauchySigns

theorem nestedSum_nonneg (ks : List ℕ) (n : ℕ) : 0 ≤ nestedSum ks n := by
  induction ks generalizing n with
  | nil => simp [nestedSum]
  | cons k ks ih =>
    exact Finset.sum_nonneg fun t _ ↦ div_nonneg (ih t) (by positivity)

theorem nestedSum_eq_zero_of_le_length (ks : List ℕ) (n : ℕ)
    (h : n ≤ ks.length) (hn : ks ≠ []) : nestedSum ks n = 0 := by
  induction ks generalizing n with
  | nil => contradiction
  | cons k ks ih =>
    rw [nestedSum]
    apply Finset.sum_eq_zero
    intro t ht
    have ht₀ := (Finset.mem_erase.mp ht).1
    have ht₁ := Finset.mem_range.mp (Finset.mem_erase.mp ht).2
    cases ks with
    | nil => simp at h; omega
    | cons j js => rw [ih t (by simp at h ⊢; omega) (by simp), zero_div]

theorem nestedSum_pos_of_length_lt (ks : List ℕ) (n : ℕ)
    (h : ks.length < n) : 0 < nestedSum ks n := by
  induction ks generalizing n with
  | nil => simp [nestedSum]
  | cons k ks ih =>
    rw [nestedSum]
    apply Finset.sum_pos'
    · exact fun t _ ↦ div_nonneg (nestedSum_nonneg ks t) (by positivity)
    · refine ⟨ks.length + 1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr ?_⟩, ?_⟩
      · simpa using h
      · exact div_pos (ih _ (by omega)) (by positivity)

theorem polylogCoeff_nonneg (ks : List ℕ) (n : ℕ) : 0 ≤ polylogCoeff ks n := by
  cases ks with
  | nil => simp [polylogCoeff]
  | cons k ks =>
    by_cases h : n = 0
    · simp [polylogCoeff, h]
    · simp only [polylogCoeff, if_neg h]
      exact div_nonneg (nestedSum_nonneg ks n) (by positivity)

theorem polylogCoeff_pos {k : ℕ} {ks : List ℕ} {n : ℕ}
    (h : ks.length < n) : 0 < polylogCoeff (k :: ks) n := by
  have hn : n ≠ 0 := by omega
  simp only [polylogCoeff, if_neg hn]
  exact div_pos (nestedSum_pos_of_length_lt ks n h) (by positivity)

theorem polylogCoeff_eq_zero_of_lt_length (ks : List ℕ) {n : ℕ}
    (h : n < ks.length) : polylogCoeff ks n = 0 := by
  cases ks with
  | nil => simp [polylogCoeff]
  | cons k ks =>
    by_cases h0 : n = 0
    · simp [polylogCoeff, h0]
    · simp at h
      have hn : ks ≠ [] := by rintro rfl; simp at h; omega
      simp [polylogCoeff, h0, nestedSum_eq_zero_of_le_length _ _ (by omega) hn]

theorem normalized_constant_pos (k : ℕ) (ks : List ℕ) :
    0 < PowerSeries.constantCoeff (normalizedPolylog (k :: ks)) := by
  rw [normalizedPolylog, PowerSeries.constantCoeff_mk, zero_add]
  exact polylogCoeff_pos (by simp)

theorem polylogCoeff_lower_head (k : ℕ) (ks : List ℕ) (n : ℕ) :
    (n : ℚ) * polylogCoeff ((k + 1) :: ks) n = polylogCoeff (k :: ks) n := by
  by_cases hn : n = 0
  · simp [hn, polylogCoeff]
  · simp only [polylogCoeff, if_neg hn, pow_succ]
    have hq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    field_simp

theorem nestedSum_erase_succ (ks : List ℕ) (n : ℕ) (hn : n ≠ 0) (k : ℕ) :
    nestedSum (k :: ks) (n + 1) = nestedSum (k :: ks) n + polylogCoeff (k :: ks) n := by
  simp only [nestedSum, polylogCoeff, if_neg hn, Finset.range_add_one]
  rw [Finset.erase_insert_of_ne hn, Finset.sum_insert (by simp)]
  ring

theorem nestedSum_le_pow (ks : List ℕ) (n : ℕ) :
    nestedSum ks n ≤ (n : ℚ) ^ ks.length := by
  induction ks generalizing n with
  | nil => simp [nestedSum]
  | cons k ks ih =>
    rw [nestedSum, List.length_cons, pow_succ]
    calc
      _ ≤ ∑ t ∈ (Finset.range n).erase 0, (n : ℚ) ^ ks.length := by
        apply Finset.sum_le_sum
        intro t ht
        have ht1 : (1 : ℚ) ≤ t := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finset.mem_erase.mp ht).1
        have htn : (t : ℚ) ≤ n := by exact_mod_cast (Finset.mem_range.mp (Finset.mem_erase.mp ht).2).le
        exact (div_le_self (nestedSum_nonneg ks t) (one_le_pow₀ ht1)).trans
          ((ih t).trans (pow_le_pow_left₀ (by positivity) htn _))
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_comm (↑((Finset.range n).erase 0).card : ℚ)]
        gcongr
        exact_mod_cast (Finset.card_erase_le (s := Finset.range n) (a := 0)).trans_eq (Finset.card_range n)

theorem polylogCoeff_le_pow (ks : List ℕ) (n : ℕ) :
    polylogCoeff ks n ≤ (n : ℚ) ^ ks.length := by
  cases ks with
  | nil => simp [polylogCoeff]
  | cons k ks =>
    by_cases hn : n = 0
    · simp [hn, polylogCoeff]
    · have h : (1 : ℚ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      simp only [polylogCoeff, if_neg hn, List.length_cons, pow_succ]
      exact (div_le_self (nestedSum_nonneg ks n) (one_le_pow₀ h)).trans
        ((nestedSum_le_pow ks n).trans (le_mul_of_one_le_right (by positivity) h))

theorem polylogCoeff_one_succ (ks : List ℕ) (n : ℕ) :
    ((n + 1 : ℕ) : ℚ) * polylogCoeff (1 :: ks) (n + 1) = nestedSum ks (n + 1) := by
  rw [polylogCoeff, if_neg (by omega), pow_one, mul_div_cancel₀]
  positivity

noncomputable def rawPolylog : List ℕ → PowerSeries ℚ
  | [] => 1
  | k :: ks => PowerSeries.mk (polylogCoeff (k :: ks))

theorem raw_eq_X_pow_mul (k : ℕ) (ks : List ℕ) :
    rawPolylog (k :: ks) = PowerSeries.X ^ (ks.length + 1) * normalizedPolylog (k :: ks) := by
  ext n
  rw [rawPolylog, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  split
  · rename_i h
    rw [normalizedPolylog, PowerSeries.coeff_mk, List.length_cons, Nat.sub_add_cancel h]
  · rename_i h
    exact polylogCoeff_eq_zero_of_lt_length _ (by simpa using Nat.lt_of_not_ge h)

theorem raw_deriv_head_one (ks : List ℕ) :
    (1 - PowerSeries.X) * PowerSeries.derivative ℚ (rawPolylog (1 :: ks)) = rawPolylog ks := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero =>
    simp only [PowerSeries.coeff_zero_X_mul, sub_zero, PowerSeries.coeff_derivative,
      rawPolylog, PowerSeries.coeff_mk]
    rw [mul_comm, ← Nat.cast_add_one, polylogCoeff_one_succ]
    cases ks <;> simp [nestedSum, polylogCoeff]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
    simp only [rawPolylog, PowerSeries.coeff_mk]
    simp only [← Nat.cast_add_one]; rw [mul_comm, polylogCoeff_one_succ, mul_comm, polylogCoeff_one_succ]
    cases ks with
    | nil => simp [nestedSum]
    | cons k ks =>
      rw [nestedSum_erase_succ _ _ (by omega), add_sub_cancel_left]
      simp

theorem raw_deriv_head_succ (k : ℕ) (ks : List ℕ) :
    PowerSeries.X * PowerSeries.derivative ℚ (rawPolylog ((k + 1) :: ks)) =
      rawPolylog (k :: ks) := by
  ext n
  cases n with
  | zero => simp [rawPolylog, polylogCoeff]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    simp only [rawPolylog, PowerSeries.coeff_mk]
    rw [mul_comm, ← Nat.cast_add_one, polylogCoeff_lower_head]

end CauchySigns

namespace CauchySigns

open Complex Set Filter Metric
open scoped Topology

/-- A first contact with the imaginary axis is impossible for the differential
equation of the quotient of a primitive by its Euler derivative. -/
theorem no_boundary_contact {U : Set ℂ} {w : ℂ → ℂ} {z a p : ℂ}
    (hU : U ∈ 𝓝 z) (hz : (w z).re = 0) (hd : HasDerivAt w a z)
    (hp : 0 < p.re) (he : z * a = 1 - p * w z)
    (hn : ∀ x ∈ U, ‖x‖ ≤ ‖z‖ → 0 ≤ (w x).re) : False := by
  let ang (t : ℝ) : ℂ := (t * I).exp * z
  have ha : HasDerivAt ang (I * z) 0 := by
    have h : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * I) I 0 := by
      simpa using! Complex.ofRealCLM.hasDerivAt (x := 0) |>.mul_const I
    simpa [ang] using (Complex.hasDerivAt_exp _).comp 0 h |>.mul_const z
  have ha0 : ang 0 = z := by simp [ang]
  have hang : IsLocalMin (fun t ↦ (w (ang t)).re) 0 := by
    have ht : ∀ᶠ t in 𝓝 0, ang t ∈ U := ha.continuousAt.tendsto (ha0 ▸ hU)
    filter_upwards [ht] with t ht
    have hnorm : ‖ang t‖ = ‖z‖ := by
      simp [ang, Complex.norm_exp, Complex.mul_re]
    simpa only [ha0, hz] using hn (ang t) ht hnorm.le
  have hda : HasDerivAt (fun t ↦ (w (ang t)).re) (-(z * a).im) 0 := by
    have hde : HasDerivAt w a (ang 0) := ha0.symm ▸ hd
    have h := reCLM.hasFDerivAt.comp_hasDerivAt 0 (hde.comp 0 ha)
    simpa [show a * (I * z) = z * a * I by ring, Complex.mul_re, Function.comp_def] using! h
  have him : (z * a).im = 0 := by linarith [hang.hasDerivAt_eq_zero hda]
  have hwi : (w z).im = 0 := by
    rw [he, Complex.sub_im, Complex.one_im, Complex.mul_im, hz] at him
    simp only [mul_zero, add_zero, zero_sub, neg_eq_zero, mul_eq_zero,
      ne_of_gt hp, false_or] at him
    exact him
  have hw : w z = 0 := Complex.ext (by simpa using hz) (by simpa using hwi)
  let rad (t : ℝ) : ℂ := (1 - (t : ℂ)) * z
  have hr : HasDerivAt rad (-z) 0 := by
    simpa [rad] using ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_sub (1 : ℂ)).mul_const z
  have hr0 : rad 0 = z := by simp [rad]
  have hrmin : IsLocalMinOn (fun t ↦ (w (rad t)).re) (Ici (0 : ℝ)) 0 := by
    have hu : ∀ᶠ t in 𝓝[≥] (0 : ℝ), rad t ∈ U :=
      nhdsWithin_le_nhds (hr.continuousAt.tendsto (hr0 ▸ hU))
    have ht : ∀ᶠ t in 𝓝[≥] (0 : ℝ), t ∈ Ico 0 1 :=
      Ico_mem_nhdsGE (by norm_num)
    filter_upwards [hu, ht] with t hu ht
    have hnorm : ‖rad t‖ ≤ ‖z‖ := by
      rw [show rad t = ((1 - t : ℝ) : ℂ) * z by simp [rad], norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
      exact mul_le_of_le_one_left (norm_nonneg z) (by linarith [ht.1])
    simpa only [hr0, hz] using hn (rad t) hu hnorm
  have hdr : HasDerivAt (fun t ↦ (w (rad t)).re) (-1 : ℝ) 0 := by
    have hde : HasDerivAt w a (rad 0) := hr0.symm ▸ hd
    have h := reCLM.hasFDerivAt.comp_hasDerivAt 0 (hde.comp 0 hr)
    rw [show a * (-z) = -(z * a) by ring, he, hw] at h
    simpa [Function.comp_def] using! h
  have htcone : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    simp only [zero_add]
    exact segment_subset_Icc (by norm_num) |>.trans Icc_subset_Ici_self
  have hbad := hrmin.hasFDerivWithinAt_nonneg hdr.hasFDerivAt.hasFDerivWithinAt htcone
  norm_num at hbad

theorem quotient_re_pos {U : Set ℂ} {w p : ℂ → ℂ}
    (hU : IsOpen U) (hsub : closedBall (0 : ℂ) 1 \ {1} ⊆ U)
    (hc : ContinuousOn w U) (h0 : 0 < (w 0).re)
    (hode : ∀ z ∈ closedBall (0 : ℂ) 1 \ {1}, z ≠ 0 →
      0 < (p z).re ∧ ∃ a, HasDerivAt w a z ∧ z * a = 1 - p z * w z) :
    ∀ z ∈ closedBall (0 : ℂ) 1 \ {1}, 0 < (w z).re := by
  have hball : ball (0 : ℂ) 1 ⊆ U := by
    intro z hz
    apply hsub
    refine ⟨ball_subset_closedBall hz, ?_⟩
    rintro (rfl : z = 1)
    simp at hz
  have hpos : ∀ z ∈ ball (0 : ℂ) 1, 0 < (w z).re := by
    intro z hz
    by_contra! hn
    let K := closedBall (0 : ℂ) ‖z‖ ∩ (fun x ↦ (w x).re) ⁻¹' Iic 0
    have hsmall : closedBall (0 : ℂ) ‖z‖ ⊆ ball 0 1 :=
      closedBall_subset_ball (by simpa using hz)
    have hK : IsCompact K :=
      (continuous_re.comp_continuousOn (hc.mono (hsmall.trans hball))).lowerSemicontinuousOn
        |>.isCompact_inter_preimage_Iic (isCompact_closedBall 0 ‖z‖) 0
    have hzK : z ∈ K := ⟨by simp, hn⟩
    obtain ⟨b, hbK, hbmin⟩ := hK.exists_isMinOn ⟨z, hzK⟩ continuous_norm.continuousOn
    have hbball : b ∈ ball (0 : ℂ) 1 := hsmall hbK.1
    have hbU : b ∈ U := hball hbball
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact h0.not_ge hbK.2
    have hbnorm : 0 < ‖b‖ := norm_pos_iff.mpr hb0
    have hnonpos : ∀ x ∈ ball (0 : ℂ) ‖b‖, 0 ≤ (w x).re := by
      intro x hx
      by_contra! h
      have hxb : ‖x‖ < ‖b‖ := by simpa using hx
      have hxbz : ‖x‖ ≤ ‖z‖ := hxb.le.trans (by simpa using hbK.1)
      exact hxb.not_ge (hbmin ⟨by simpa using hxbz, h.le⟩)
    have hcl : closedBall (0 : ℂ) ‖b‖ ⊆ closure (ball (0 : ℂ) ‖b‖) :=
      (closure_ball 0 hbnorm.ne').ge
    have hnon : ∀ x ∈ U, ‖x‖ ≤ ‖b‖ → 0 ≤ (w x).re := by
      intro x hx hxnorm
      have hxcl : x ∈ closure (ball (0 : ℂ) ‖b‖) := hcl (by simpa using hxnorm)
      have hcont := continuous_re.continuousAt.comp ((hc x hx).continuousAt (hU.mem_nhds hx))
      have h : (w x).re ∈ closure (Ici (0 : ℝ)) :=
        hcont.continuousWithinAt.mem_closure hxcl hnonpos
      simpa only [mem_Ici, (isClosed_Ici : IsClosed (Ici (0 : ℝ))).closure_eq] using h
    have hb : b ∈ closedBall (0 : ℂ) 1 \ {1} := by
      refine ⟨ball_subset_closedBall hbball, ?_⟩
      rintro (rfl : b = 1)
      simp at hbball
    obtain ⟨hp, a, ha, he⟩ := hode b hb hb0
    exact no_boundary_contact (hU.mem_nhds hbU) (le_antisymm hbK.2 (hnon b hbU le_rfl))
      ha hp he hnon
  intro z hz
  by_contra! hzle
  have hz0 : z ≠ 0 := fun h ↦ h0.not_ge (h ▸ hzle)
  have hzU := hsub hz
  have hnon : ∀ x ∈ U, ‖x‖ ≤ ‖z‖ → 0 ≤ (w x).re := by
    intro x hx hnorm
    have hxcl : x ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball 0 one_ne_zero]
      exact mem_closedBall_zero_iff.mpr (hnorm.trans (mem_closedBall_zero_iff.mp hz.1))
    have hcont := continuous_re.continuousAt.comp ((hc x hx).continuousAt (hU.mem_nhds hx))
    have h : (w x).re ∈ closure (Ici (0 : ℝ)) :=
      hcont.continuousWithinAt.mem_closure hxcl (fun y hy ↦ (hpos y hy).le)
    simpa only [mem_Ici, (isClosed_Ici : IsClosed (Ici (0 : ℝ))).closure_eq] using h
  obtain ⟨hp, a, ha, he⟩ := hode z hz hz0
  exact no_boundary_contact (hU.mem_nhds hzU) (le_antisymm hzle (hnon z hzU le_rfl)) ha hp he hnon

end CauchySigns

open Complex Set Filter Metric
open scoped Topology

namespace CauchySigns

noncomputable section

def logStrip : Set ℂ := {z | |z.im| < 2 * Real.pi}

theorem isOpen_logStrip : IsOpen logStrip := isOpen_lt continuous_im.abs continuous_const

theorem convex_logStrip : Convex ℝ logStrip := by
  have he : logStrip = imCLM ⁻¹' Ioo (- (2 * Real.pi)) (2 * Real.pi) := by
    ext z
    change |z.im| < 2 * Real.pi ↔ -(2 * Real.pi) < z.im ∧ z.im < 2 * Real.pi
    exact abs_lt
  rw [he]
  exact (convex_Ioo (-(2 * Real.pi)) (2 * Real.pi)).linear_preimage imCLM.toLinearMap

theorem zero_mem_logStrip : (0 : ℂ) ∈ logStrip := by
  simp [logStrip, Real.pi_pos]

theorem exp_sub_one_ne {z : ℂ} (hz : z ∈ logStrip) (hn : z ≠ 0) : z.exp - 1 ≠ 0 := by
  intro h
  obtain ⟨n, rfl⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h)
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsmall : |(n : ℝ)| < 1 := by
    simp only [logStrip, mem_ofPred, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.I_im, Complex.I_re, Complex.ofReal_im, Complex.ofReal_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, mul_zero, add_zero, mul_one, abs_mul] at hz
    exact lt_of_mul_lt_mul_right (by simpa [abs_of_pos Real.pi_pos] using hz) hpi.le
  have hn0 : n = 0 := by
    have hh := abs_lt.mp hsmall
    have h₁ : (-1 : ℤ) < n := by exact_mod_cast hh.1
    have h₂ : n < (1 : ℤ) := by exact_mod_cast hh.2
    omega
  simp [hn0] at hn

theorem zero_primitive_exists {f : ℂ → ℂ} (h : DifferentiableOn ℂ f logStrip) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧ ∀ z ∈ logStrip, HasDerivAt F (f z) z := by
  obtain ⟨P, hP⟩ := convex_logStrip.exists_forall_hasDerivWithinAt h
  refine ⟨fun z ↦ P z - P 0, sub_self _, fun z hz ↦ ?_⟩
  exact ((hP z hz).hasDerivAt (isOpen_logStrip.mem_nhds hz)).sub_const _

def prim (f : ℂ → ℂ) : ℂ → ℂ := by
  classical
  exact if h : DifferentiableOn ℂ f logStrip then (zero_primitive_exists h).choose else 0

theorem prim_zero (f : ℂ → ℂ) : prim f 0 = 0 := by
  classical
  unfold prim
  split
  · exact (zero_primitive_exists ‹_›).choose_spec.1
  · rfl

theorem hasDerivAt_prim {f : ℂ → ℂ} (h : DifferentiableOn ℂ f logStrip) {z : ℂ}
    (hz : z ∈ logStrip) : HasDerivAt (prim f) (f z) z := by
  classical
  unfold prim
  rw [dif_pos h]
  exact (zero_primitive_exists h).choose_spec.2 z hz

def divExp (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  dslope f 0 z / dslope Complex.exp 0 z

theorem divExp_eq {f : ℂ → ℂ} (h0 : f 0 = 0) {z : ℂ} (hz : z ≠ 0) :
    divExp f z = f z / (z.exp - 1) := by
  simp [divExp, dslope_of_ne _ hz, slope_def_field, h0, div_div_div_cancel_right₀ hz]

theorem differentiableOn_divExp {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f logStrip) (h0 : f 0 = 0) :
    DifferentiableOn ℂ (divExp f) logStrip := by
  intro z hz
  by_cases hz0 : z = 0
  · subst z
    have ha : AnalyticAt ℂ f 0 := hf.analyticAt (isOpen_logStrip.mem_nhds zero_mem_logStrip)
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := (differentiable_exp.analyticAt 0 : AnalyticAt ℂ Complex.exp 0)
    have hde : dslope Complex.exp 0 0 = 1 := by
      rw [dslope_same, (Complex.hasDerivAt_exp 0).deriv, Complex.exp_zero]
    exact ((hp.has_fpower_series_dslope_fslope.analyticAt.div
      hq.has_fpower_series_dslope_fslope.analyticAt (by rw [hde]; exact one_ne_zero)).differentiableAt).differentiableWithinAt
  · apply DifferentiableAt.differentiableWithinAt
    refine ((hf.differentiableAt (isOpen_logStrip.mem_nhds hz)).div
      (differentiable_exp z |>.sub_const 1) (exp_sub_one_ne hz hz0)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds (show z ∈ {0}ᶜ from hz0)] with w hw
    exact divExp_eq h0 hw

/-- The entries store weights minus one. The empty word is the constant one. -/
def stripLi : List ℕ → ℂ → ℂ
  | [] => 1
  | k :: ks => Nat.rec (prim (stripLi ks)) (fun _ f ↦ prim (divExp f)) k

@[simp] theorem stripLi_nil : stripLi [] = 1 := rfl

@[simp] theorem stripLi_zero_cons (k : ℕ) (ks : List ℕ) : stripLi (k :: ks) 0 = 0 := by
  cases k <;> exact prim_zero _

theorem differentiableOn_stripLi (ks : List ℕ) : DifferentiableOn ℂ (stripLi ks) logStrip := by
  induction ks with
  | nil => exact differentiableOn_const 1
  | cons k ks ih =>
    induction k with
    | zero => exact fun z hz ↦ (hasDerivAt_prim ih hz).differentiableAt.differentiableWithinAt
    | succ k hk =>
      exact fun z hz ↦
        (hasDerivAt_prim (differentiableOn_divExp hk (stripLi_zero_cons ..)) hz
          ).differentiableAt.differentiableWithinAt

theorem stripLi_deriv_one (ks : List ℕ) {z : ℂ} (hz : z ∈ logStrip) :
    HasDerivAt (stripLi (0 :: ks)) (stripLi ks z) z :=
  hasDerivAt_prim (differentiableOn_stripLi ks) hz

theorem stripLi_deriv_more (k : ℕ) (ks : List ℕ) {z : ℂ}
    (hz : z ∈ logStrip) (h0 : z ≠ 0) :
    HasDerivAt (stripLi ((k + 1) :: ks)) (stripLi (k :: ks) z / (z.exp - 1)) z := by
  rw [← divExp_eq (stripLi_zero_cons ..) h0]
  exact hasDerivAt_prim (differentiableOn_divExp (differentiableOn_stripLi _) (stripLi_zero_cons ..)) hz

end
end CauchySigns

open Complex Set MeasureTheory Filter Metric
open scoped Topology Interval ComplexConjugate NNReal

namespace CauchySigns

noncomputable section

def polarSeries (f : ℂ → ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  f w.exp * Complex.exp (-(n : ℂ) * w)

theorem polarSeries_norm (f : ℂ → ℂ) (n : ℕ) (w : ℂ) :
    ‖polarSeries f n w‖ = ‖f w.exp‖ * (Real.exp (-w.re)) ^ n := by
  rw [polarSeries, norm_mul, show -(n : ℂ) * w = (n : ℂ) * (-w) by ring,
    Complex.exp_nat_mul, norm_pow, Complex.norm_exp, Complex.neg_re]

theorem cauchy_polar (f : ℂ → ℂ) (n : ℕ) (a : ℝ) :
    (cauchyPowerSeries f 0 (Real.exp a) n fun _ ↦ (1 : ℂ)) =
    (2 * (Real.pi : ℂ))⁻¹ * ∫ t in 0..2 * Real.pi, polarSeries f n (a + t * I) := by
  rw [cauchyPowerSeries_apply, circleIntegral]
  have heq (t : ℝ) : circleMap 0 (Real.exp a) t = Complex.exp (a + t * I) := by
    simp [circleMap, ofReal_exp, exp_add]
  have h0 (t : ℂ) : t.exp ≠ 0 := exp_ne_zero t
  have hi : (I : ℂ) ≠ 0 := I_ne_zero
  simp only [deriv_circleMap, heq, sub_zero, one_div, smul_eq_mul, ← exp_neg, ← exp_nat_mul]
  have hp (t : ℝ) :
      cexp (↑a + ↑t * I) * I *
        (cexp (↑n * -(↑a + ↑t * I)) * (cexp (-(↑a + ↑t * I)) * f (cexp (↑a + ↑t * I)))) =
      I * polarSeries f n (↑a + ↑t * I) := by
    rw [polarSeries, exp_neg]
    field_simp
  simp_rw [hp]
  rw [intervalIntegral.integral_const_mul, mul_inv_rev]
  ring_nf
  rw [mul_inv_cancel₀ hi, one_mul]

theorem half_cauchy_real {f : ℂ → ℂ} {c : ℕ → ℝ} {a : ℝ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (c n : ℂ))) 0)
    (hd : DifferentiableOn ℂ f (closedBall 0 (Real.exp a)))
    (hs : ∀ z, ‖z‖ = Real.exp a → f (conj z) = conj (f z)) (n : ℕ) :
    ∫ t in 0..Real.pi, (polarSeries f n (a + t * I)).re = Real.pi * c n := by
  let R : ℝ≥0 := ⟨Real.exp a, (Real.exp_pos a).le⟩
  have hR : 0 < R := Real.exp_pos a
  have heq := hf.eq_formalMultilinearSeries (hd.hasFPowerSeriesOnBall (R := R) hR).hasFPowerSeriesAt
  have hc : (c n : ℂ) = (2 * (Real.pi : ℂ))⁻¹ *
      ∫ t in 0..2 * Real.pi, polarSeries f n (a + t * I) := by
    rw [← cauchy_polar, ← show (R : ℝ) = Real.exp a from rfl, ← heq]
    simp
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  have hc' := congrArg Complex.re ((eq_inv_mul_iff_mul_eq₀ hpi).mp hc)
  let F (t : ℝ) := polarSeries f n (a + t * I)
  have hFnorm (t : ℝ) : ‖Complex.exp (a + t * I)‖ = Real.exp a := by
    simp [Complex.norm_exp, Complex.mul_re]
  have hcont : Continuous F := by
    unfold F polarSeries
    apply Continuous.mul _ (by fun_prop)
    exact hd.continuousOn.comp_continuous (by fun_prop)
      (fun t ↦ by rw [mem_closedBall_zero_iff, hFnorm])
  have hrev (t : ℝ) : (F (2 * Real.pi - t)).re = (F t).re := by
    have hconj (x : ℂ) : conj (x.exp) = (conj x).exp := (Complex.exp_conj x).symm
    have harg : (↑a + ((2 * Real.pi - t : ℝ) : ℂ) * I) =
        (2 * Real.pi * I : ℂ) + conj (↑a + (t : ℂ) * I) := by
      push_cast
      simp
      ring
    have harg' : -(n : ℂ) * ((2 * Real.pi * I : ℂ) + conj (↑a + (t : ℂ) * I)) =
        -((n : ℂ) * (2 * Real.pi * I)) + conj (-(n : ℂ) * (↑a + (t : ℂ) * I)) := by
      simp
      ring
    have hneg (w : ℂ) :
        Complex.exp (-((n : ℂ) * (2 * Real.pi * I)) + w) = w.exp := by
      rw [exp_add, exp_neg, exp_nat_mul, exp_two_pi_mul_I, one_pow, inv_one, one_mul]
    simp only [F, polarSeries, harg, harg', hneg]
    rw [add_comm (2 * (Real.pi : ℂ) * I), Complex.exp_periodic, ← hconj,
      hs _ (hFnorm t), ← hconj, ← map_mul, Complex.conj_re]
  have hcr : ∫ t in 0..2 * Real.pi, (F t).re = 2 * Real.pi * c n := by
    change (∫ t in 0..2 * Real.pi, reCLM (F t)) = _
    rw [Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable _ _)]
    simpa [F, Complex.mul_re] using hc'.symm
  have hcontR : Continuous (fun t ↦ (F t).re) := continuous_re.comp hcont
  have hadd := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := Real.pi)
    (c := 2 * Real.pi) (μ := volume) (hcontR.intervalIntegrable _ _) (hcontR.intervalIntegrable _ _)
  have hrevI : (∫ t in Real.pi..2 * Real.pi, (F t).re) =
      ∫ t in 0..Real.pi, (F t).re := by
    have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi)
      (fun t ↦ (F t).re) (2 * Real.pi)
    simp_rw [hrev, sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at he
    exact he.symm
  change ∫ t in 0..Real.pi, (F t).re = _
  rw [hrevI, hcr] at hadd
  linarith

def polarRect (a b : ℝ) : Set ℂ := Icc a b ×ℂ Icc 0 Real.pi

theorem polar_rect_identity {F : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn F (polarRect a b))
    (hd : DifferentiableOn ℂ F (Ioo a b ×ℂ Ioo 0 Real.pi)) :
    (∫ y in 0..Real.pi, (F (a + y * I)).re) =
      (∫ y in 0..Real.pi, (F (b + y * I)).re) +
        (∫ x in a..b, (F (x : ℂ)).im) -
        (∫ x in a..b, (F (x + (Real.pi : ℂ) * I)).im) := by
  have hb₀ : ContinuousOn (fun x : ℝ ↦ F x) [[a, b]] :=
    hc.comp ((by fun_prop : Continuous (fun x : ℝ ↦ (x : ℂ))).continuousOn) (by
      intro x hx
      rw [uIcc_of_le hab] at hx
      exact ⟨by simpa using hx, by simp [Real.pi_nonneg]⟩)
  have hbπ : ContinuousOn (fun x : ℝ ↦ F (x + (Real.pi : ℂ) * I)) [[a, b]] :=
    hc.comp ((by fun_prop : Continuous (fun x : ℝ ↦ (x : ℂ) + (Real.pi : ℂ) * I)).continuousOn) (by
      intro x hx
      rw [uIcc_of_le hab] at hx
      exact ⟨by simpa [Complex.mul_re] using hx, by simp [Complex.mul_im, Real.pi_nonneg]⟩)
  have hv (x : ℝ) (hx : x ∈ Icc a b) :
      ContinuousOn (fun y : ℝ ↦ F (x + y * I)) [[0, Real.pi]] :=
    hc.comp ((by fun_prop : Continuous (fun y : ℝ ↦ (x : ℂ) + y * I)).continuousOn) (by
      intro y hy
      rw [uIcc_of_le Real.pi_nonneg] at hy
      exact ⟨by simpa [Complex.mul_re] using hx, by simpa [Complex.mul_im] using hy⟩)
  have h := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    F ⟨a, 0⟩ ⟨b, Real.pi⟩ (by simpa [polarRect, uIcc_of_le hab, uIcc_of_le Real.pi_nonneg] using hc)
    (by simpa [min_eq_left hab, max_eq_right hab, Real.pi_nonneg] using hd)
  have hm := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.add_im, smul_eq_mul, Complex.mul_im, I_re, I_im, zero_mul,
    one_mul, zero_add, Complex.zero_im, ofReal_zero, zero_mul, add_zero] at hm
  simp only [← Complex.imCLM_apply, ← Complex.reCLM_apply] at hm
  rw [← imCLM.intervalIntegral_comp_comm hb₀.intervalIntegrable,
    ← imCLM.intervalIntegral_comp_comm hbπ.intervalIntegrable,
    ← reCLM.intervalIntegral_comp_comm (hv b ⟨hab, le_rfl⟩).intervalIntegrable,
    ← reCLM.intervalIntegral_comp_comm (hv a ⟨le_rfl, hab⟩).intervalIntegrable] at hm
  simp only [Complex.imCLM_apply, Complex.reCLM_apply] at hm
  linarith

/-- The sign of the upper boundary values near the positive real singularity
dominates the outer circle after the Cauchy integral is deformed. -/
theorem eventually_negative_of_polar {f : ℂ → ℂ} {c : ℕ → ℝ} {a b : ℝ}
    (ha : a < 0) (hb : 0 < b)
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (c n : ℂ))) 0)
    (hf' : DifferentiableOn ℂ f (closedBall 0 (Real.exp a)))
    (hs : ∀ z, ‖z‖ = Real.exp a → f (conj z) = conj (f z))
    (F : ℂ → ℂ) (hF : ContinuousOn F (polarRect a b))
    (hFd : DifferentiableOn ℂ F (Ioo a b ×ℂ Ioo 0 Real.pi))
    (hleft : ∀ t ∈ Icc 0 Real.pi, F (a + t * I) = f (Complex.exp (a + t * I)))
    (htop : ∀ x ∈ Icc a b, (F (x + (Real.pi : ℂ) * I)).im = 0)
    (hbot : ∀ x ∈ Icc a 0, (F x).im = 0)
    (hneg : ∀ x ∈ Ioc 0 b, (F x).im < 0) :
    ∀ᶠ n in atTop, c n < 0 := by
  let B (x : ℝ) := -(F x).im
  let C (y : ℝ) := F (b + y * I)
  have hAB : a ≤ b := le_of_lt (ha.trans hb)
  have hBc : ContinuousOn B (Icc a b) := by
    apply (continuous_im.comp_continuousOn (hF.comp
      Complex.continuous_ofReal.continuousOn ?_)).neg
    intro x hx
    exact ⟨by simpa using hx, by simp [Real.pi_nonneg]⟩
  have hCc : ContinuousOn C (Icc 0 Real.pi) := hF.comp (by fun_prop) (by
    intro y hy
    exact ⟨by simp [Complex.mul_re, hAB], by simpa [Complex.mul_im] using hy⟩)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hCc
  let d := b / 2
  have hd0 : 0 < d := half_pos hb
  have hdb : d < b := half_lt_self hb
  have hBp : ∀ x ∈ Icc a b, 0 ≤ B x := by
    intro x hx
    by_cases h : x ≤ 0
    · simp [B, hbot x ⟨hx.1, h⟩]
    · exact neg_nonneg.mpr (hneg x ⟨lt_of_not_ge h, hx.2⟩).le
  let E := ∫ x in 0..d, B x
  have hEp : 0 < E :=
    intervalIntegral.integral_pos hd0 (hBc.mono (Icc_subset_Icc ha.le hdb.le))
      (fun x hx ↦ hBp x ⟨ha.le.trans hx.1.le, hx.2.trans hdb.le⟩)
      ⟨d, ⟨hd0.le, le_rfl⟩, neg_pos.mpr (hneg d ⟨hd0, hdb.le⟩)⟩
  have hsmall : ∀ᶠ n : ℕ in atTop,
      M * Real.pi * (Real.exp (-b)) ^ n < E * (Real.exp (-d)) ^ n := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.exp_nonneg (d - b)) (Real.exp_lt_one_iff.mpr (sub_neg.mpr hdb))
    have he : Tendsto (fun n : ℕ ↦ M * Real.pi * Real.exp (d - b) ^ n) atTop (𝓝 0) := by
      simpa using! tendsto_const_nhds.mul ht
    filter_upwards [he.eventually_lt_const hEp] with n hn
    rw [show d - b = -b - (-d) by ring, Real.exp_sub, div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at hn
    exact hn
  filter_upwards [hsmall] with n hn
  let J := fun w : ℂ ↦ F w * Complex.exp (-(n : ℂ) * w)
  have hJc : ContinuousOn J (polarRect a b) := hF.mul (by fun_prop)
  have hJd : DifferentiableOn ℂ J (Ioo a b ×ℂ Ioo 0 Real.pi) := hFd.mul (by fun_prop)
  have hid := polar_rect_identity hAB hJc hJd
  have hL : (∫ y in 0..Real.pi, (J (a + y * I)).re) = Real.pi * c n := by
    rw [← half_cauchy_real hf hf' hs n]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le Real.pi_nonneg] at ht
    simp [J, polarSeries, hleft t ht]
  have hT : (∫ x in a..b, (J (x + (Real.pi : ℂ) * I)).im) = 0 := by
    rw [← intervalIntegral.integral_zero (a := a) (b := b)]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hAB] at hx
    have he : ∀ w : ℂ, Complex.exp (-(n : ℂ) * w) =
        (Complex.exp (-w)) ^ n := by simp [← exp_nat_mul, neg_mul, mul_neg]
    have hex : Complex.exp (-(↑Real.pi * I)) = -1 := by
      rw [exp_neg, exp_pi_mul_I]; simp
    have heq : Complex.exp (-(↑x + ↑Real.pi * I)) = ((-(Real.exp (-x)) : ℝ) : ℂ) := by
      rw [neg_add, exp_add, hex]
      push_cast [ofReal_exp]
      ring
    change (F (_ : ℂ) * Complex.exp (-(n : ℂ) * (_ : ℂ))).im = 0
    rw [he, heq, ← ofReal_pow, Complex.mul_im, ofReal_im, htop x hx]
    simp
  have hBottomIntegrand (x : ℝ) :
      (J (x : ℂ)).im = -(B x * Real.exp (-x) ^ n) := by
    change (F (x : ℂ) * Complex.exp (-(n : ℂ) * (x : ℂ))).im = _
    have he : Complex.exp (-(x : ℂ)) = (Real.exp (-x) : ℂ) := by rw [ofReal_exp, ofReal_neg]
    rw [show -(n : ℂ) * (x : ℂ) = (n : ℂ) * -(x : ℂ) by ring, exp_nat_mul,
      he, ← ofReal_pow, Complex.mul_im]
    simp only [B, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, neg_mul, neg_neg]
  have hbotc : ContinuousOn (fun x : ℝ ↦ B x * Real.exp (-x) ^ n) (Icc a b) :=
    hBc.mul (by fun_prop)
  have hBi : (∫ x in a..b, (J (x : ℂ)).im) ≤ -(E * Real.exp (-d) ^ n) := by
    simp_rw [hBottomIntegrand, intervalIntegral.integral_neg, neg_le_neg_iff]
    rw [← intervalIntegral.integral_mul_const]
    refine (intervalIntegral.integral_mono_on hd0.le (by
        exact ((hBc.mono (Icc_subset_Icc ha.le hdb.le)).mul continuousOn_const).intervalIntegrable_of_Icc hd0.le)
      ((hbotc.mono (Icc_subset_Icc ha.le hdb.le)).intervalIntegrable_of_Icc hd0.le)
      (fun x hx ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr (by linarith [hx.2])) _)
        (hBp x ⟨ha.le.trans hx.1, hx.2.trans hdb.le⟩))).trans ?_
    exact intervalIntegral.integral_mono_interval ha.le hd0.le hdb.le
      ((ae_restrict_mem measurableSet_Ioc).mono (fun x hx ↦
        mul_nonneg (hBp x ⟨hx.1.le, hx.2⟩) (by positivity)))
      (hbotc.intervalIntegrable_of_Icc hAB)
  have hR : (∫ y in 0..Real.pi, (J (b + y * I)).re) ≤
      M * Real.pi * Real.exp (-b) ^ n := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs, show M * Real.pi * Real.exp (-b) ^ n =
      (M * Real.exp (-b) ^ n) * |Real.pi - 0| by rw [sub_zero, abs_of_nonneg Real.pi_nonneg]; ring]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    have hy' : y ∈ Icc 0 Real.pi := Ioc_subset_Icc_self (by simpa [uIoc_of_le Real.pi_nonneg] using hy)
    refine (Complex.abs_re_le_norm _).trans ?_
    change ‖F (b + y * I) * Complex.exp (-(n : ℂ) * (b + y * I))‖ ≤ _
    rw [norm_mul, show -(n : ℂ) * (↑b + ↑y * I) = (n : ℂ) * -(↑b + ↑y * I) by ring,
      exp_nat_mul, norm_pow, norm_exp]
    simpa [Complex.add_re, Complex.mul_re] using mul_le_mul_of_nonneg_right (hM y hy')
      (pow_nonneg (Real.exp_nonneg (-b)) n)
  rw [hL, hT, sub_zero] at hid
  exact lt_of_mul_lt_mul_left (by linarith) Real.pi_pos.le

end
end CauchySigns

open Complex Set Filter Metric
open scoped Topology NNReal ENNReal ComplexConjugate

namespace CauchySigns

noncomputable section

def scalarSeries (S : PowerSeries ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n S)

def Taylor (f : ℂ → ℂ) (S : PowerSeries ℂ) : Prop :=
  HasFPowerSeriesAt f (scalarSeries S) 0

def Evaluates (S : PowerSeries ℂ) (z v : ℂ) : Prop :=
  Summable (fun n ↦ ‖PowerSeries.coeff n S * z ^ n‖) ∧
    HasSum (fun n ↦ PowerSeries.coeff n S * z ^ n) v

theorem Evaluates.mul {S T : PowerSeries ℂ} {z u v : ℂ}
    (hS : Evaluates S z u) (hT : Evaluates T z v) : Evaluates (S * T) z (u * v) := by
  have he (n : ℕ) :
      PowerSeries.coeff n (S * T) * z ^ n =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          (PowerSeries.coeff p.1 S * z ^ p.1) * (PowerSeries.coeff p.2 T * z ^ p.2) := by
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]
    ring
  constructor
  · simpa only [he] using summable_norm_sum_mul_antidiagonal_of_summable_norm hS.1 hT.1
  · rw [← hS.2.tsum_eq, ← hT.2.tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hS.1 hT.1]
    exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hS.1 hT.1).of_norm.hasSum.congr_fun
      (fun n ↦ he n)

theorem Evaluates.sub {S T : PowerSeries ℂ} {z u v : ℂ}
    (hS : Evaluates S z u) (hT : Evaluates T z v) : Evaluates (S - T) z (u - v) := by
  simp only [Evaluates, map_sub, sub_mul]
  refine ⟨(hS.1.add hT.1).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_sub_le ..), ?_⟩
  exact hS.2.sub hT.2

theorem Evaluates.monomial (d : ℕ) (c z : ℂ) :
    Evaluates (PowerSeries.monomial d c) z (c * z ^ d) := by
  have he (n : ℕ) : PowerSeries.coeff n (PowerSeries.monomial d c) * z ^ n =
      if n = d then c * z ^ d else 0 := by
    rw [PowerSeries.coeff_monomial]
    split <;> simp_all
  constructor
  · simpa only [he, apply_ite, norm_zero] using
      (hasSum_ite_eq d ‖c * z ^ d‖).summable
  · simp only [he]
    exact hasSum_ite_eq d _

theorem Evaluates.const (c z : ℂ) : Evaluates (PowerSeries.C c) z c := by
  simpa using Evaluates.monomial 0 c z

theorem Evaluates.one (z : ℂ) : Evaluates 1 z 1 := by
  simpa only [map_one] using Evaluates.const 1 z

theorem Evaluates.X (z : ℂ) : Evaluates PowerSeries.X z z := by
  simpa [PowerSeries.X_eq] using Evaluates.monomial 1 1 z

theorem Taylor.eventually_evaluates {f : ℂ → ℂ} {S : PowerSeries ℂ} (h : Taylor f S) :
    ∀ᶠ z in 𝓝 0, Evaluates S z (f z) := by
  obtain ⟨r, hr⟩ := h
  filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hr.r_pos] with z hz
  have hh := (scalarSeries S).summable_norm_apply (Metric.eball_subset_eball hr.r_le hz)
  have hSum := hr.hasSum (by simpa using hz)
  exact ⟨by simpa only [scalarSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using hh,
    by simpa only [scalarSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using hSum⟩

theorem Taylor.of_eventually_evaluates {f : ℂ → ℂ} {S : PowerSeries ℂ}
    (h : ∀ᶠ z in 𝓝 0, Evaluates S z (f z)) : Taylor f S := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp h
  let R : ℝ≥0 := ⟨r / 2, (half_pos hr).le⟩
  have hR : 0 < R := half_pos hr
  have hpoint : (R : ℝ) < r := half_lt_self hr
  have hpoint' : ((R : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
    simpa [Complex.norm_of_nonneg R.coe_nonneg] using hpoint
  have hsum := (hball _ hpoint').1
  have hs : Summable (fun n ↦ ‖scalarSeries S n‖ * (R : ℝ) ^ n) := by
    simpa [scalarSeries, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
      Complex.norm_of_nonneg R.coe_nonneg] using hsum
  refine ⟨(R : ℝ≥0∞), (scalarSeries S).le_radius_of_summable_norm hs,
    ENNReal.coe_pos.mpr hR, ?_⟩
  intro z hz
  have hzn : ‖z‖ < R := by simpa [Metric.mem_eball, edist_eq_enorm_sub, enorm_eq_nnnorm] using hz
  have hzb : z ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr (hzn.trans hpoint)
  simpa only [scalarSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using (hball _ hzb).2

theorem Taylor.unique {f : ℂ → ℂ} {S T : PowerSeries ℂ} (hS : Taylor f S) (hT : Taylor f T) :
    S = T := by
  ext n
  simpa [scalarSeries, FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff n)
      (hS.eq_formalMultilinearSeries hT)

theorem Taylor.congr {f g : ℂ → ℂ} {S : PowerSeries ℂ}
    (hf : Taylor f S) (he : f =ᶠ[𝓝 0] g) : Taylor g S :=
  HasFPowerSeriesAt.congr hf he

theorem Taylor.mul {f g : ℂ → ℂ} {S T : PowerSeries ℂ}
    (hf : Taylor f S) (hg : Taylor g T) : Taylor (fun z ↦ f z * g z) (S * T) := by
  apply Taylor.of_eventually_evaluates
  filter_upwards [hf.eventually_evaluates, hg.eventually_evaluates] with z h₁ h₂
  exact h₁.mul h₂

theorem Taylor.sub {f g : ℂ → ℂ} {S T : PowerSeries ℂ}
    (hf : Taylor f S) (hg : Taylor g T) : Taylor (fun z ↦ f z - g z) (S - T) := by
  apply Taylor.of_eventually_evaluates
  filter_upwards [hf.eventually_evaluates, hg.eventually_evaluates] with z h₁ h₂
  exact h₁.sub h₂

theorem Taylor.const (c : ℂ) : Taylor (fun _ ↦ c) (PowerSeries.C c) :=
  Taylor.of_eventually_evaluates (.of_forall fun _ ↦ Evaluates.const ..)

theorem Taylor.one : Taylor (fun _ ↦ 1) 1 :=
  Taylor.of_eventually_evaluates (.of_forall Evaluates.one)

theorem Taylor.X : Taylor (fun z ↦ z) PowerSeries.X :=
  Taylor.of_eventually_evaluates (.of_forall Evaluates.X)

theorem Taylor.pow {f : ℂ → ℂ} {S : PowerSeries ℂ} (hf : Taylor f S) (n : ℕ) :
    Taylor (fun z ↦ f z ^ n) (S ^ n) := by
  induction n with
  | zero => simpa using Taylor.one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

def canonicalSeries (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n ↦ iteratedDeriv n f 0 / n.factorial)

theorem canonical_taylor {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) : Taylor f (canonicalSeries f) := by
  simpa only [Taylor, scalarSeries, canonicalSeries, PowerSeries.coeff_mk] using
    hf.hasFPowerSeriesAt

theorem Taylor.deriv {f : ℂ → ℂ} {S : PowerSeries ℂ} (hf : Taylor f S) :
    Taylor (deriv f) (PowerSeries.derivative ℂ S) := by
  have hs := hf.unique (canonical_taylor hf.analyticAt)
  have ht := canonical_taylor hf.analyticAt.deriv
  suffices canonicalSeries (_root_.deriv f) = PowerSeries.derivative ℂ S by simpa only [this] using ht
  ext n
  rw [hs, PowerSeries.coeff_derivative]
  simp only [canonicalSeries, PowerSeries.coeff_mk, ← iteratedDeriv_succ', Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ]
  field_simp

theorem Taylor.at_zero {f : ℂ → ℂ} {S : PowerSeries ℂ} (hf : Taylor f S) :
    f 0 = PowerSeries.constantCoeff S := by
  have hh := (Filter.Eventually.self_of_nhds hf.eventually_evaluates).2
  apply hh.unique
  apply (hasSum_ite_eq (0 : ℕ) (PowerSeries.constantCoeff S)).congr_fun
  intro n
  by_cases hn : n = 0
  · simp [hn, PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [hn, zero_pow hn]

theorem Taylor.inv {f : ℂ → ℂ} {S : PowerSeries ℂ} (hf : Taylor f S)
    (hc : PowerSeries.constantCoeff S ≠ 0) : Taylor (fun z ↦ (f z)⁻¹) S⁻¹ := by
  have hf₀ : f 0 ≠ 0 := hf.at_zero.symm ▸ hc
  have hk := canonical_taylor (hf.analyticAt.inv hf₀)
  have hp := (hk.mul hf).congr (by
    filter_upwards [hf.analyticAt.continuousAt.eventually_ne hf₀] with z hz
    exact inv_mul_cancel₀ hz)
  have he := hp.unique Taylor.one
  have he' : canonicalSeries f⁻¹ = S⁻¹ := by
    calc
      _ = (canonicalSeries f⁻¹ * S) * S⁻¹ := by rw [mul_assoc, PowerSeries.mul_inv_cancel _ hc, mul_one]
      _ = _ := by rw [he, one_mul]
  change Taylor f⁻¹ S⁻¹
  simpa only [he'] using hk

theorem Taylor.evaluates_of_disk {f : ℂ → ℂ} {S : PowerSeries ℂ} {z : ℂ} (hz : ‖z‖ < 1)
    (h : Taylor f S) (hd : DifferentiableOn ℂ f (ball 0 1)) : Evaluates S z (f z) := by
  let r : ℝ≥0 := ⟨(‖z‖ + 1) / 2, by positivity⟩
  have hr : (r : ℝ) < 1 := by change (‖z‖ + 1) / 2 < 1; linarith
  have hr₀ : 0 < r := by change 0 < (‖z‖ + 1) / 2; positivity
  have hzr : (‖z‖₊ : ℝ≥0∞) < r := by
    refine ENNReal.coe_lt_coe.mpr ?_
    change ‖z‖ < (‖z‖ + 1) / 2
    linarith
  have hd' := (hd.mono (closedBall_subset_ball hr)).hasFPowerSeriesOnBall (R := r) hr₀
  have hEq := h.eq_formalMultilinearSeries hd'.hasFPowerSeriesAt
  rw [← hEq] at hd'
  have hmem : z ∈ Metric.eball (0 : ℂ) r := by
    rw [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, enorm_eq_nnnorm]
    exact hzr
  have hs := (scalarSeries S).summable_norm_apply (Metric.eball_subset_eball hd'.r_le hmem)
  have hv := hd'.hasSum hmem
  exact ⟨by simpa only [scalarSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using hs,
    by simpa only [scalarSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using hv⟩

theorem map_inv_of_const_ne_zero {K L : Type*} [Field K] [Field L] (i : K →+* L)
    {S : PowerSeries K} (hS : PowerSeries.constantCoeff S ≠ 0) :
    PowerSeries.map i S⁻¹ = (PowerSeries.map i S)⁻¹ := by
  have h : PowerSeries.constantCoeff (PowerSeries.map i S) ≠ 0 := by
    simpa only [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, map_ne_zero] using hS
  have hmul := congrArg (PowerSeries.map i) (S.inv_mul_cancel hS)
  simp only [map_mul, map_one] at hmul
  calc
    _ = PowerSeries.map i S⁻¹ * (PowerSeries.map i S * (PowerSeries.map i S)⁻¹) := by
      rw [PowerSeries.mul_inv_cancel _ h, mul_one]
    _ = _ := by rw [← mul_assoc, hmul, one_mul]

theorem Evaluates.zero (S : PowerSeries ℂ) :
    Evaluates S 0 (PowerSeries.constantCoeff S) := by
  have he (n : ℕ) : PowerSeries.coeff n S * (0 : ℂ) ^ n =
      if n = 0 then PowerSeries.constantCoeff S else 0 := by
    by_cases hn : n = 0
    · simp [hn, PowerSeries.coeff_zero_eq_constantCoeff]
    · simp [hn, zero_pow hn]
  exact ⟨by simpa only [he, apply_ite, norm_zero] using
      (hasSum_ite_eq (0 : ℕ) ‖PowerSeries.constantCoeff S‖).summable,
    by simpa only [he] using hasSum_ite_eq (0 : ℕ) (PowerSeries.constantCoeff S)⟩

theorem Evaluates.shift {S : PowerSeries ℂ} {d : ℕ} {z v : ℂ} (hz : z ≠ 0)
    (h : Evaluates (PowerSeries.X ^ d * S) z v) : Evaluates S z (v / z ^ d) := by
  have he (n : ℕ) :
      PowerSeries.coeff (n + d) (PowerSeries.X ^ d * S) * z ^ (n + d) =
        PowerSeries.coeff n S * z ^ n * z ^ d := by
    rw [PowerSeries.coeff_X_pow_mul, pow_add, mul_assoc]
  have hlow (n : ℕ) (hn : n ∈ Finset.range d) :
      PowerSeries.coeff n (PowerSeries.X ^ d * S) * z ^ n = 0 := by
    rw [PowerSeries.coeff_X_pow_mul', if_neg (Nat.not_le_of_lt (Finset.mem_range.mp hn)), zero_mul]
  have hz' : z ^ d ≠ 0 := pow_ne_zero d hz
  constructor
  · have hnorm := (summable_nat_add_iff d).mpr h.1
    have hh := hnorm.mul_right ‖(z ^ d)⁻¹‖
    apply hh.congr
    intro n
    rw [he, ← norm_mul, mul_assoc, mul_inv_cancel₀ hz', mul_one]
  · have hs := (hasSum_nat_add_iff' d).mpr h.2
    rw [Finset.sum_eq_zero hlow, sub_zero] at hs
    have ht := hs.mul_right (z ^ d)⁻¹
    rw [div_eq_mul_inv]
    apply ht.congr_fun
    intro n
    rw [he, mul_assoc, mul_inv_cancel₀ hz', mul_one]

def shiftFun (f : ℂ → ℂ) (d : ℕ) (c : ℂ) (z : ℂ) : ℂ :=
  if z = 0 then c else f z / z ^ d

theorem Taylor.shift {f : ℂ → ℂ} {S : PowerSeries ℂ} {d : ℕ}
    (h : Taylor f (PowerSeries.X ^ d * S)) :
    Taylor (shiftFun f d (PowerSeries.constantCoeff S)) S := by
  apply Taylor.of_eventually_evaluates
  filter_upwards [h.eventually_evaluates] with z hz
  by_cases h0 : z = 0
  · subst z
    simpa [shiftFun] using Evaluates.zero S
  · simpa [shiftFun, h0] using hz.shift h0

theorem eq_of_derivative_eq {S T : PowerSeries ℂ}
    (h : PowerSeries.derivative ℂ S = PowerSeries.derivative ℂ T)
    (h₀ : PowerSeries.constantCoeff S = PowerSeries.constantCoeff T) : S = T := by
  ext n
  cases n with
  | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using h₀
  | succ n =>
    have hh := congrArg (PowerSeries.coeff n) h
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at hh
    exact mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n) hh

theorem map_derivative {S : PowerSeries ℚ} (i : ℚ →+* ℂ) :
    PowerSeries.map i (PowerSeries.derivative ℚ S) =
      PowerSeries.derivative ℂ (PowerSeries.map i S) := by
  ext n
  simp [PowerSeries.coeff_map, PowerSeries.coeff_derivative]

end
end CauchySigns

open Complex Set Filter Metric
open scoped Topology NNReal ENNReal ComplexConjugate

namespace CauchySigns

noncomputable section

def liDomain : Set ℂ := (fun z ↦ 1 - z) ⁻¹' Complex.slitPlane

theorem isOpen_liDomain : IsOpen liDomain := Complex.isOpen_slitPlane.preimage (by fun_prop)

theorem zero_mem_liDomain : (0 : ℂ) ∈ liDomain := by
  change 1 - (0 : ℂ) ∈ Complex.slitPlane
  simp [Complex.slitPlane]

theorem closed_disk_mem_liDomain : closedBall (0 : ℂ) 1 \ {1} ⊆ liDomain := by
  intro z hz
  have hz1 : z ≠ 1 := hz.2
  have hn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz.1
  change 0 < (1 - z).re ∨ (1 - z).im ≠ 0
  rw [sub_re, one_re, sub_im, one_im, zero_sub]
  by_cases hi : z.im = 0
  · left
    have hle := z.re_le_norm.trans hn
    refine sub_pos.mpr (lt_of_le_of_ne hle fun he ↦ hz1 ?_)
    exact Complex.ext (by simpa using he) (by simpa using hi)
  · exact Or.inr (neg_ne_zero.mpr hi)

theorem ball_mem_liDomain : ball (0 : ℂ) 1 ⊆ liDomain := by
  intro z hz
  apply closed_disk_mem_liDomain
  refine ⟨ball_subset_closedBall hz, ?_⟩
  rintro (rfl : z = 1)
  simp at hz

def clogOne (z : ℂ) : ℂ := -Complex.log (1 - z)

theorem clogOne_mem_strip (z : ℂ) : clogOne z ∈ logStrip := by
  change |(-Complex.log (1 - z)).im| < 2 * Real.pi
  rw [neg_im, abs_neg, abs_lt]
  constructor <;> linarith [Complex.neg_pi_lt_log_im (1 - z), Complex.log_im_le_pi (1 - z), Real.pi_pos]

theorem hasDerivAt_clogOne {z : ℂ} (hz : z ∈ liDomain) :
    HasDerivAt clogOne (1 - z)⁻¹ z := by
  have h := ((Complex.hasDerivAt_log hz).comp z ((hasDerivAt_id z).const_sub 1)).neg
  simpa [clogOne, Function.comp_def] using! h

theorem exp_clogOne {z : ℂ} (hz : z ∈ liDomain) : (clogOne z).exp = (1 - z)⁻¹ := by
  rw [clogOne, Complex.exp_neg, Complex.exp_log (Complex.slitPlane_ne_zero hz)]

theorem clogOne_ne_zero {z : ℂ} (hz : z ∈ liDomain) (h0 : z ≠ 0) : clogOne z ≠ 0 := by
  intro he
  have h := exp_clogOne hz
  rw [he, Complex.exp_zero, eq_comm, inv_eq_one, sub_eq_self] at h
  exact h0 h

def coreLi (ks : List ℕ) (z : ℂ) : ℂ := stripLi ks (clogOne z)

theorem coreLi_nil : coreLi [] = 1 := rfl

@[simp] theorem coreLi_zero_cons (k : ℕ) (ks : List ℕ) : coreLi (k :: ks) 0 = 0 := by
  simp [coreLi, clogOne]

theorem differentiableAt_coreLi (ks : List ℕ) {z : ℂ} (hz : z ∈ liDomain) :
    DifferentiableAt ℂ (coreLi ks) z :=
  ((differentiableOn_stripLi ks).differentiableAt
    (isOpen_logStrip.mem_nhds (clogOne_mem_strip z))).comp z
    (hasDerivAt_clogOne hz).differentiableAt

theorem analyticAt_coreLi (ks : List ℕ) {z : ℂ} (hz : z ∈ liDomain) :
    AnalyticAt ℂ (coreLi ks) z :=
  DifferentiableOn.analyticAt
    (fun _z hz ↦ (differentiableAt_coreLi ks hz).differentiableWithinAt :
      DifferentiableOn ℂ (coreLi ks) liDomain) (isOpen_liDomain.mem_nhds hz)

theorem coreLi_deriv_one (ks : List ℕ) {z : ℂ} (hz : z ∈ liDomain) :
    HasDerivAt (coreLi (0 :: ks)) (coreLi ks z / (1 - z)) z := by
  simpa only [coreLi, div_eq_mul_inv, Function.comp_def] using!
    (stripLi_deriv_one ks (clogOne_mem_strip z)).comp z (hasDerivAt_clogOne hz)

theorem coreLi_deriv_more (k : ℕ) (ks : List ℕ) {z : ℂ} (hz : z ∈ liDomain) (hz0 : z ≠ 0) :
    HasDerivAt (coreLi ((k + 1) :: ks)) (coreLi (k :: ks) z / z) z := by
  have h := (stripLi_deriv_more k ks (clogOne_mem_strip z) (clogOne_ne_zero hz hz0)).comp z
    (hasDerivAt_clogOne hz)
  rw [exp_clogOne hz] at h
  have h1 : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hz
  have he : stripLi (k :: ks) (clogOne z) / ((1 - z)⁻¹ - 1) * (1 - z)⁻¹ =
      coreLi (k :: ks) z / z := by
    rw [coreLi, show (1 - z)⁻¹ - 1 = z / (1-z) by field_simp; ring]
    field_simp
  simpa only [he, Function.comp_def, coreLi] using! h

def rawSeries (ks : List ℕ) : PowerSeries ℂ :=
  PowerSeries.map (Rat.castHom ℂ) (rawPolylog (ks.map Nat.succ))

theorem rawSeries_nil : rawSeries [] = 1 := by simp [rawSeries, rawPolylog]

@[simp] theorem rawSeries_const_cons (k : ℕ) (ks : List ℕ) :
    PowerSeries.constantCoeff (rawSeries (k :: ks)) = 0 := by
  simp [rawSeries, rawPolylog, ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_map, polylogCoeff]

theorem rawSeries_deriv_one (ks : List ℕ) :
    (1 - PowerSeries.X) * PowerSeries.derivative ℂ (rawSeries (0 :: ks)) = rawSeries ks := by
  have h := congrArg (PowerSeries.map (Rat.castHom ℂ)) (raw_deriv_head_one (ks.map Nat.succ))
  simpa [rawSeries, map_derivative, PowerSeries.map_X] using h

theorem rawSeries_deriv_more (k : ℕ) (ks : List ℕ) :
    PowerSeries.X * PowerSeries.derivative ℂ (rawSeries ((k + 1) :: ks)) = rawSeries (k :: ks) := by
  have h := congrArg (PowerSeries.map (Rat.castHom ℂ))
    (raw_deriv_head_succ (k + 1) (ks.map Nat.succ))
  simpa [rawSeries, map_derivative, PowerSeries.map_X] using h

theorem one_sub_X_ne_zero : (1 - PowerSeries.X : PowerSeries ℂ) ≠ 0 := by
  intro he
  have h := congrArg PowerSeries.constantCoeff he
  simp at h

theorem coreLi_taylor (ks : List ℕ) : Taylor (coreLi ks) (rawSeries ks) := by
  induction ks with
  | nil => rw [rawSeries_nil, coreLi_nil]; exact Taylor.one
  | cons k ks ih =>
    induction k with
    | zero =>
      let f := coreLi (0 :: ks)
      have hf := canonical_taylor (analyticAt_coreLi (0 :: ks) zero_mem_liDomain)
      have hh : Taylor (coreLi ks)
          ((1 - PowerSeries.X) * PowerSeries.derivative ℂ (canonicalSeries f)) := by
        apply ((Taylor.one.sub Taylor.X).mul hf.deriv).congr
        filter_upwards [isOpen_liDomain.mem_nhds zero_mem_liDomain] with z hz
        have h1 : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hz
        rw [(coreLi_deriv_one ks hz).deriv, mul_div_cancel₀]
        exact h1
      have hd := mul_left_cancel₀ one_sub_X_ne_zero ((hh.unique ih).trans (rawSeries_deriv_one ks).symm)
      have he := eq_of_derivative_eq hd (by rw [← hf.at_zero]; simp)
      change Taylor f (canonicalSeries f) at hf
      rw [he] at hf
      exact hf
    | succ k hk =>
      let f := coreLi ((k + 1) :: ks)
      have hf := canonical_taylor (analyticAt_coreLi ((k + 1) :: ks) zero_mem_liDomain)
      have hh : Taylor (coreLi (k :: ks))
          (PowerSeries.X * PowerSeries.derivative ℂ (canonicalSeries f)) := by
        apply (Taylor.X.mul hf.deriv).congr
        filter_upwards [isOpen_liDomain.mem_nhds zero_mem_liDomain] with z hz
        by_cases hz0 : z = 0
        · simp [hz0]
        · rw [(coreLi_deriv_more k ks hz hz0).deriv, mul_div_cancel₀ _ hz0]
      have hd := mul_left_cancel₀ PowerSeries.X_ne_zero
        ((hh.unique hk).trans (rawSeries_deriv_more k ks).symm)
      have he := eq_of_derivative_eq hd (by rw [← hf.at_zero]; simp)
      change Taylor f (canonicalSeries f) at hf
      rw [he] at hf
      exact hf

def normSeries : List ℕ → PowerSeries ℂ
  | [] => 1
  | k :: ks => PowerSeries.map (Rat.castHom ℂ) (OMA.S_arxiv_2609_11072.normalizedPolylog
      ((k + 1) :: ks.map Nat.succ))

theorem rawSeries_eq (ks : List ℕ) : rawSeries ks = PowerSeries.X ^ ks.length * normSeries ks := by
  cases ks with
  | nil => simp [rawSeries_nil, normSeries]
  | cons k ks =>
    have h := congrArg (PowerSeries.map (Rat.castHom ℂ))
      (raw_eq_X_pow_mul (k + 1) (ks.map Nat.succ))
    simpa [rawSeries, normSeries, PowerSeries.map_X] using h

theorem normSeries_const_re_pos (ks : List ℕ) :
    0 < (PowerSeries.constantCoeff (normSeries ks)).re := by
  cases ks with
  | nil => simp [normSeries]
  | cons k ks =>
    have h := normalized_constant_pos (k + 1) (ks.map Nat.succ)
    simpa [normSeries, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      Complex.ratCast_re] using h

def normCore (ks : List ℕ) : ℂ → ℂ :=
  shiftFun (coreLi ks) ks.length (PowerSeries.constantCoeff (normSeries ks))

theorem normCore_taylor (ks : List ℕ) : Taylor (normCore ks) (normSeries ks) :=
  Taylor.shift (rawSeries_eq ks ▸ coreLi_taylor ks)

theorem normCore_nil : normCore [] = 1 := by
  funext z
  by_cases hz : z = 0 <;> simp [normCore, shiftFun, normSeries, coreLi_nil, hz]

theorem coreLi_eq (ks : List ℕ) (z : ℂ) : coreLi ks z = z ^ ks.length * normCore ks z := by
  cases ks with
  | nil => simp [coreLi_nil, normCore_nil]
  | cons k ks =>
    by_cases hz : z = 0
    · simp [hz]
    · simp [normCore, shiftFun, hz, mul_div_cancel₀ _ (pow_ne_zero _ hz)]

theorem differentiableAt_normCore (ks : List ℕ) {z : ℂ} (hz : z ∈ liDomain) :
    DifferentiableAt ℂ (normCore ks) z := by
  by_cases h0 : z = 0
  · subst z
    exact (normCore_taylor ks).differentiableAt
  · refine ((differentiableAt_coreLi ks hz).div ((differentiableAt_id (x := z)).pow ks.length)
      (pow_ne_zero ks.length h0)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds (show z ∈ {0}ᶜ from h0)] with w hw
    simp [normCore, shiftFun, (show w ≠ 0 from hw)]

theorem normCore_const_re_pos (ks : List ℕ) : 0 < (normCore ks 0).re :=
  (normCore_taylor ks).at_zero ▸ normSeries_const_re_pos ks

end
end CauchySigns

open Complex Set Filter Metric
open scoped Topology NNReal ENNReal ComplexConjugate

namespace CauchySigns
noncomputable section

def closedDiskCut : Set ℂ := closedBall 0 1 \ {1}

theorem nonzero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
  rintro rfl
  simp at hz

theorem pos_re_inv_one_sub {z : ℂ} (hz : z ∈ closedDiskCut) : 0 < ((1 - z)⁻¹).re := by
  have hne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (closed_disk_mem_liDomain hz)
  have hre : 0 < (1 - z).re := by
    have hle : z.re ≤ 1 := z.re_le_norm.trans (mem_closedBall_zero_iff.mp hz.1)
    have hlt : z.re < 1 := by
      apply lt_of_le_of_ne hle
      intro he
      have hnn : normSq z ≤ 1 := by
        rw [normSq_eq_norm_sq]
        exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hz.1)
      have hi : z.im = 0 := by
        rw [Complex.normSq_apply, he] at hnn
        nlinarith
      exact hz.2 (Complex.ext (by simpa using he) (by simpa using hi))
    simp [sub_re, sub_pos.mpr hlt]
  rw [Complex.inv_re]
  exact div_pos hre ((normSq_pos).mpr hne)

theorem primitive_quotient {f g F G : ℂ → ℂ} {d : ℕ}
    (hF : ∀ z ∈ liDomain, DifferentiableAt ℂ F z)
    (hG : ∀ z ∈ liDomain, DifferentiableAt ℂ G z)
    (hG₀ : ∀ z ∈ closedDiskCut, G z ≠ 0)
    (h0 : 0 < (F 0 / G 0).re)
    (hf : ∀ z, f z = z ^ d * F z) (hg : ∀ z, g z = z ^ d * G z)
    (hder : ∀ z ∈ closedDiskCut, z ≠ 0 → HasDerivAt f (g z / z) z)
    (hp : ∀ z ∈ closedDiskCut, z ≠ 0 → 0 < (z * deriv g z / g z).re) :
    (∀ z ∈ closedDiskCut, F z ≠ 0) ∧
      (∀ z ∈ closedDiskCut, z ≠ 0 → 0 < (z * deriv f z / f z).re) := by
  let U := liDomain ∩ {z | G z ≠ 0}
  have hU : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun z hz ↦ inter_mem
      (isOpen_liDomain.mem_nhds hz.1) ?_
    exact (hG z hz.1).continuousAt.eventually_ne hz.2
  have hsub : closedDiskCut ⊆ U := fun z hz ↦ ⟨closed_disk_mem_liDomain hz, hG₀ z hz⟩
  let w (z : ℂ) := F z / G z
  have hw : ∀ z ∈ closedDiskCut, 0 < (w z).re := by
    apply quotient_re_pos (p := fun z ↦ z * deriv g z / g z) hU hsub
    · exact fun z hz ↦ ((hF z hz.1).div (hG z hz.1) hz.2).continuousAt.continuousWithinAt
    · exact h0
    intro z hz hz0
    refine ⟨hp z hz hz0, (g z / z * g z - f z * deriv g z) / g z ^ 2, ?_, ?_⟩
    · have hgz : g z ≠ 0 := by rw [hg]; exact mul_ne_zero (pow_ne_zero _ hz0) (hG₀ z hz)
      have hd : DifferentiableAt ℂ g z := by
        rw [show g = fun x ↦ x ^ d * G x from funext hg]
        exact (((differentiableAt_id (x := z)).pow d).mul (hG z (hsub hz).1))
      have h := (hder z hz hz0).div hd.hasDerivAt hgz
      apply h.congr_of_eventuallyEq
      filter_upwards [isOpen_compl_singleton.mem_nhds (show z ∈ {0}ᶜ from hz0)] with v hv
      have hv0 : v ≠ 0 := hv
      change w v = f v / g v
      rw [hf, hg, mul_div_mul_left _ _ (pow_ne_zero d hv0)]
    · have hgz : g z ≠ 0 := by rw [hg]; exact mul_ne_zero (pow_ne_zero _ hz0) (hG₀ z hz)
      have he : w z = f z / g z := by rw [hf, hg, mul_div_mul_left _ _ (pow_ne_zero d hz0)]
      rw [he]
      field_simp
  have hFnz : ∀ z ∈ closedDiskCut, F z ≠ 0 := by
    intro z hz hF0
    have h := hw z hz
    simp [w, hF0] at h
  refine ⟨hFnz, fun z hz hz0 ↦ ?_⟩
  have hFz : f z ≠ 0 := by rw [hf]; exact mul_ne_zero (pow_ne_zero _ hz0) (hFnz z hz)
  have h := hw z hz
  have he : (w z)⁻¹ = g z / f z := by
    change (F z / G z)⁻¹ = _
    rw [inv_div, hf, hg, mul_div_mul_left _ _ (pow_ne_zero d hz0)]
  rw [(hder z hz hz0).deriv, mul_div_cancel₀ _ hz0, ← he, Complex.inv_re]
  exact div_pos h (normSq_pos.mpr (nonzero_of_re_pos h))

theorem normCore_const_im (ks : List ℕ) : (normCore ks 0).im = 0 := by
  rw [(normCore_taylor ks).at_zero]
  cases ks <;> simp [normSeries, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map]

theorem div_re_pos_of_real_left {a b : ℂ} (ha : 0 < a.re) (ha' : a.im = 0)
    (hb : 0 < b.re) : 0 < (a / b).re := by
  rw [div_eq_mul_inv, mul_re, ha', zero_mul, sub_zero, inv_re]
  exact mul_pos ha (div_pos hb (normSq_pos.mpr (nonzero_of_re_pos hb)))

theorem normCore_starlike (ks : List ℕ) :
    (∀ z ∈ closedDiskCut, normCore ks z ≠ 0) ∧
    (∀ z ∈ closedDiskCut, z ≠ 0 → ks ≠ [] → 0 < (z * deriv (coreLi ks) z / coreLi ks z).re) := by
  induction ks with
  | nil => simp [normCore_nil, coreLi_nil]
  | cons k ks ih =>
    induction k with
    | zero =>
      let G (z : ℂ) := normCore ks z / (1 - z)
      let g (z : ℂ) := z * coreLi ks z / (1 - z)
      have hg : ∀ z, g z = z ^ (ks.length + 1) * G z := by
        intro z
        simp only [g, G, pow_succ]
        rw [coreLi_eq ks z]
        ring
      have h0 : 0 < (normCore (0 :: ks) 0 / G 0).re := by
        simpa [G] using div_re_pos_of_real_left (normCore_const_re_pos (0 :: ks))
          (normCore_const_im (0 :: ks)) (normCore_const_re_pos ks)
      have h := primitive_quotient (F := normCore (0 :: ks)) (G := G) (g := g)
        (fun z hz ↦ differentiableAt_normCore _ hz)
        (fun z hz ↦ (differentiableAt_normCore ks hz).div
          ((differentiableAt_id (x := z)).const_sub 1) (slitPlane_ne_zero hz))
        (fun z hz ↦ div_ne_zero (ih.1 z hz) (slitPlane_ne_zero (closed_disk_mem_liDomain hz))) h0
        (coreLi_eq (0 :: ks)) hg
        (fun z hz hz0 ↦ by
          have h := coreLi_deriv_one ks (closed_disk_mem_liDomain hz)
          convert h using 1
          dsimp [g]
          field_simp)
        (fun z hz hz0 ↦ by
          have hzD := closed_disk_mem_liDomain hz
          have h1 : 1 - z ≠ 0 := slitPlane_ne_zero hzD
          have ht : coreLi ks z ≠ 0 := by
            rw [coreLi_eq]
            exact mul_ne_zero (pow_ne_zero _ hz0) (ih.1 z hz)
          have hD := (hasDerivAt_id z).mul (differentiableAt_coreLi ks hzD).hasDerivAt
          have hder := hD.div ((hasDerivAt_id z).const_sub 1) h1
          have hd : deriv g z = _ := hder.deriv
          have he : z * deriv g z / g z =
              (1 - z)⁻¹ + z * deriv (coreLi ks) z / coreLi ks z := by
            rw [hd]
            dsimp [g]
            field_simp
            ring
          rw [he, add_re]
          apply add_pos_of_pos_of_nonneg (pos_re_inv_one_sub hz)
          by_cases hk : ks = []
          · simp [hk, coreLi_nil]
          · exact (ih.2 z hz hz0 hk).le)
      exact ⟨h.1, fun z hz hz0 _ ↦ h.2 z hz hz0⟩
    | succ k hk =>
      have h0 := div_re_pos_of_real_left (normCore_const_re_pos ((k+1) :: ks))
        (normCore_const_im ((k+1) :: ks)) (normCore_const_re_pos (k :: ks))
      have h := primitive_quotient (F := normCore ((k + 1) :: ks)) (G := normCore (k :: ks))
        (fun z hz ↦ differentiableAt_normCore _ hz) (fun z hz ↦ differentiableAt_normCore _ hz)
        hk.1 h0 (coreLi_eq ((k + 1) :: ks)) (coreLi_eq (k :: ks))
        (fun z hz hz0 ↦ coreLi_deriv_more k ks (closed_disk_mem_liDomain hz) hz0)
        (fun z hz hz0 ↦ hk.2 z hz hz0 (by simp))
      exact ⟨h.1, fun z hz hz0 _ ↦ h.2 z hz hz0⟩

end
end CauchySigns

open Complex Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal Interval ComplexConjugate

namespace CauchySigns
noncomputable section

def row (t y : ℝ) : ℂ := (t : ℂ) + (y : ℂ) * I

@[simp] theorem row_re (t y : ℝ) : (row t y).re = t := by simp [row, mul_re]
@[simp] theorem row_im (t y : ℝ) : (row t y).im = y := by simp [row, mul_im]
@[simp] theorem row_zero (t : ℝ) : row t 0 = t := by simp [row]

theorem row_mem_logStrip (t : ℝ) {y : ℝ} (hy : y ∈ Icc 0 Real.pi) :
    row t y ∈ logStrip := by
  change |(row t y).im| < 2 * Real.pi
  rw [row_im, abs_of_nonneg hy.1]
  linarith [hy.2, Real.pi_pos]

theorem real_mem_logStrip (t : ℝ) : (t : ℂ) ∈ logStrip := by
  simpa using row_mem_logStrip t ⟨le_rfl, Real.pi_nonneg⟩

theorem hasDerivAt_row_right (t y : ℝ) : HasDerivAt (row t) I y := by
  change HasDerivAt (fun x : ℝ ↦ (t : ℂ) + (x : ℂ) * I) I y
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (t : ℂ)

theorem hasDerivAt_row_left (t y : ℝ) : HasDerivAt (fun t ↦ row t y) 1 t := by
  simpa [row] using! (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((y : ℂ) * I)

theorem im_hasDeriv {F : ℝ → ℂ} {x : ℝ} {f : ℂ} (h : HasDerivAt F f x) :
    HasDerivAt (fun t ↦ (F t).im) f.im x := by
  simpa only [Function.comp_def, Complex.imCLM_apply] using!
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h

theorem re_hasDeriv {F : ℝ → ℂ} {x : ℝ} {f : ℂ} (h : HasDerivAt F f x) :
    HasDerivAt (fun t ↦ (F t).re) f.re x := by
  simpa only [Function.comp_def, Complex.reCLM_apply] using!
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

theorem prim_real {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f logStrip)
    (hr : ∀ t : ℝ, (f t).im = 0) (t : ℝ) : (prim f t).im = 0 := by
  let F (x : ℝ) := (prim f x).im
  have hd (x : ℝ) : HasDerivAt F 0 x := by
    simpa only [F, hr x] using im_hasDeriv (hasDerivAt_prim hf (real_mem_logStrip x)).comp_ofReal
  have he := isOpen_univ.eqOn_of_deriv_eq (f := F) (g := fun _ ↦ 0) isPreconnected_univ
    (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) (differentiableOn_const 0)
    (fun x _ ↦ by rw [(hd x).deriv, deriv_const]) (mem_univ (0 : ℝ)) (by simp [F, prim_zero])
  exact he (mem_univ t)

theorem divExp_real {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f logStrip) (h0 : f 0 = 0)
    (hr : ∀ t : ℝ, (f t).im = 0) (t : ℝ) : (divExp f t).im = 0 := by
  by_cases ht : t = 0
  · subst t
    have hder := (hd.differentiableAt (isOpen_logStrip.mem_nhds zero_mem_logStrip)).hasDerivAt
    have hh := im_hasDeriv (x := 0) (by simpa using! hder.comp_ofReal (z := 0))
    have hh' : HasDerivAt (fun t : ℝ ↦ (f t).im) 0 0 := by
      simp_rw [hr]
      exact hasDerivAt_const _ _
    have he : (deriv f 0).im = 0 := hh.unique hh'
    simpa [divExp, dslope_same, (Complex.hasDerivAt_exp 0).deriv] using he
  · rw [divExp_eq h0 (by exact_mod_cast ht), ← ofReal_exp, ← ofReal_one, ← ofReal_sub,
      div_eq_mul_inv, ← ofReal_inv, mul_im, ofReal_im, hr, mul_zero, zero_mul, zero_add]

theorem stripLi_real (ks : List ℕ) : ∀ t : ℝ, (stripLi ks t).im = 0 := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    induction k with
    | zero =>
      exact prim_real (differentiableOn_stripLi ks) ih
    | succ k hk =>
      have hdiff := differentiableOn_stripLi (k :: ks)
      have hz := stripLi_zero_cons k ks
      exact prim_real (differentiableOn_divExp hdiff hz) (divExp_real hdiff hz hk)

theorem real_re_div_exp_sub {f : ℂ → ℂ} (t : ℝ) :
    (f t / ((t : ℂ).exp - 1)).re = (f t).re / (Real.exp t - 1) := by
  rw [← ofReal_exp, ← ofReal_one, ← ofReal_sub, div_eq_mul_inv, ← ofReal_inv, mul_re,
    ofReal_im, ofReal_re, mul_zero, sub_zero, div_eq_mul_inv]

theorem stripLi_real_pos_mono (ks : List ℕ) :
    (∀ t : ℝ, 0 < t → 0 < (stripLi ks t).re) ∧
    MonotoneOn (fun t : ℝ ↦ (stripLi ks t).re) (Ici 0) := by
  have aux (k : ℕ) (ks : List ℕ)
      (hpos : ∀ t : ℝ, 0 < t → 0 < deriv (fun t : ℝ ↦ (stripLi (k :: ks) t).re) t) :
      (∀ t : ℝ, 0 < t → 0 < (stripLi (k :: ks) t).re) ∧
        MonotoneOn (fun t : ℝ ↦ (stripLi (k :: ks) t).re) (Ici 0) := by
    have hc : Continuous (fun t : ℝ ↦ (stripLi (k :: ks) t).re) := by
      apply continuous_re.comp
      exact (differentiableOn_stripLi (k :: ks)).continuousOn.comp_continuous
        Complex.continuous_ofReal real_mem_logStrip
    have hm := strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) hc.continuousOn (by
      simpa [interior_Ici] using hpos)
    exact ⟨fun t ht ↦ by simpa using hm (show (0 : ℝ) ∈ Ici 0 by simp) ht.le ht, hm.monotoneOn⟩
  induction ks with
  | nil => simp [MonotoneOn]
  | cons k ks ih =>
    induction k with
    | zero =>
      apply aux 0 ks
      intro t ht
      rw [(stripLi_deriv_one ks (real_mem_logStrip t)).real_of_complex.deriv]
      exact ih.1 t ht
    | succ k hk =>
      apply aux (k + 1) ks
      intro t ht
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      rw [(stripLi_deriv_more k ks (real_mem_logStrip t) ht0).real_of_complex.deriv, real_re_div_exp_sub]
      exact div_pos (hk.1 t ht) (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht))

theorem vertical_difference_le {f d : ℂ → ℂ} (t : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ y ∈ Icc 0 Real.pi, HasDerivAt f (d (row t y)) (row t y))
    (hb : ∀ y ∈ Icc 0 Real.pi, ‖d (row t y)‖ ≤ C) {y : ℝ} (hy : y ∈ Icc 0 Real.pi) :
    ‖f (row t y) - f t‖ ≤ C * Real.pi := by
  have h (u : ℝ) (hu : u ∈ Icc 0 Real.pi) :
      HasDerivWithinAt (fun v ↦ f (row t v)) (d (row t u) * I) (Icc 0 Real.pi) u :=
    ((hd u hu).comp u (hasDerivAt_row_right t u)).hasDerivWithinAt
  have hd' (u : ℝ) (hu : u ∈ Icc 0 Real.pi) : ‖d (row t u) * I‖ ≤ C := by
    simpa using hb u hu
  have hle := (convex_Icc (0 : ℝ) Real.pi).norm_image_sub_le_of_norm_hasDerivWithin_le h hd'
    (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_nonneg⟩) hy
  simp only [row_zero, sub_zero, Real.norm_of_nonneg hy.1] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left hy.2 hC)

def StripGrowth (f : ℂ → ℂ) (m : ℕ) : Prop :=
  ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧
    ∀ᶠ t : ℝ in atTop, 1 ≤ t ∧ A * t ^ m ≤ (f t).re ∧
      ∀ y ∈ Icc 0 Real.pi, ‖f (row t y)‖ ≤ B * t ^ m ∧
        ‖f (row t y) - f t‖ ≤ C * t ^ m / t

theorem StripGrowth.real_part_positive {f : ℂ → ℂ} {m : ℕ} (h : StripGrowth f m) :
    ∀ᶠ t : ℝ in atTop, ∀ y ∈ Icc 0 Real.pi, 0 < (f (row t y)).re := by
  obtain ⟨A, B, C, hA, hB, hC, ht⟩ := h
  filter_upwards [ht, Ioi_mem_atTop (C / A)] with t ⟨ht1, hlow, hb⟩ hbig y hy
  have ht0 : 0 < t := by linarith
  have hh : C * t ^ m / t < A * t ^ m := by
    change C / A < t at hbig
    rw [div_lt_iff₀ hA] at hbig
    rw [div_lt_iff₀ ht0]
    calc
      C * t ^ m < (t * A) * t ^ m := by
        exact mul_lt_mul_of_pos_right (by simpa [mul_comm] using hbig) (pow_pos ht0 _)
      _ = A * t ^ m * t := by ring
  have hd := (Complex.abs_re_le_norm (f (row t y) - f t)).trans (hb y hy).2
  rw [sub_re, abs_le] at hd
  linarith [hd.1]

end
end CauchySigns

namespace CauchySigns
noncomputable section

theorem strip_hasDerivAt (ks : List ℕ) {z : ℂ} (hz : z ∈ logStrip) :
    HasDerivAt (stripLi ks) (deriv (stripLi ks) z) z :=
  ((differentiableOn_stripLi ks).differentiableAt (isOpen_logStrip.mem_nhds hz)).hasDerivAt

theorem strip_real_diff (ks : List ℕ) : Differentiable ℝ (fun t : ℝ ↦ (stripLi ks t).re) :=
  fun t ↦ (strip_hasDerivAt ks (real_mem_logStrip t)).real_of_complex.differentiableAt

theorem strip_real_norm (ks : List ℕ) {t : ℝ} (ht : 0 < t) :
    ‖stripLi ks t‖ = (stripLi ks t).re := by
  rw [← Complex.re_add_im (stripLi ks t), stripLi_real, ofReal_zero, zero_mul, add_zero,
    Complex.norm_real, Real.norm_of_nonneg (stripLi_real_pos_mono ks |>.1 t ht).le]
  simp

theorem norm_le_real_add_diff (ks : List ℕ) {t y : ℝ} (ht : 0 < t) :
    ‖stripLi ks (row t y)‖ ≤ ‖stripLi ks (row t y) - stripLi ks t‖ + (stripLi ks t).re := by
  rw [← strip_real_norm ks ht]
  simpa using norm_add_le (stripLi ks (row t y) - stripLi ks t) (stripLi ks t)

theorem stripGrowth_one (ks : List ℕ) {m : ℕ} (h : StripGrowth (stripLi ks) m) :
    StripGrowth (stripLi (0 :: ks)) (m + 1) := by
  obtain ⟨A, B, C, hA, hB, hC, H⟩ := h
  obtain ⟨T, hT⟩ := eventually_atTop.mp H
  have hT1 := (hT T le_rfl).1
  let f : ℝ → ℝ := fun t ↦ (stripLi (0 :: ks) t).re
  have hfd : Differentiable ℝ f := strip_real_diff _
  have hdf (t : ℝ) : deriv f t = (stripLi ks t).re :=
    (stripLi_deriv_one ks (real_mem_logStrip t)).real_of_complex.deriv
  have hp (t : ℝ) (ht : 0 < t) : 0 < f t := (stripLi_real_pos_mono _).1 t ht
  have hfT := hp T (by linarith)
  refine ⟨A / (2 : ℝ) ^ (m + 1), f T + B + B * Real.pi, B * Real.pi,
    by positivity, by positivity, by positivity, ?_⟩
  filter_upwards [Ici_mem_atTop (2 * T)] with t ht
  change 2 * T ≤ t at ht
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hTt : T ≤ t := by linarith
  have hlow := (convex_Icc (t / 2) t).mul_sub_le_image_sub_of_le_deriv
    hfd.continuous.continuousOn hfd.differentiableOn (C := A * (t / 2) ^ m)
    (fun x hx ↦ by
      have h := interior_subset hx
      have hTx : T ≤ x := (show T ≤ t / 2 by linarith).trans h.1
      rw [hdf]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h.1 _) hA.le).trans
        (hT x hTx).2.1) (t / 2) ⟨le_rfl, by linarith⟩ t ⟨by linarith, le_rfl⟩ (by linarith)
  have hlo : A / (2 : ℝ) ^ (m + 1) * t ^ (m + 1) ≤ f t := by
    have he : A / (2 : ℝ) ^ (m + 1) * t ^ (m + 1) = A * (t / 2) ^ m * (t - t / 2) := by
      rw [pow_succ, pow_succ, div_pow]
      ring
    rw [he]
    linarith [hp (t / 2) (by positivity)]
  have hhi := (convex_Icc T t).image_sub_le_mul_sub_of_deriv_le
    hfd.continuous.continuousOn hfd.differentiableOn (C := B * t ^ m)
    (fun x hx ↦ by
      have h := interior_subset hx
      rw [hdf]
      have hb : ‖stripLi ks x‖ ≤ B * x ^ m := by
        simpa only [row_zero] using ((hT x h.1).2.2 0 ⟨le_rfl, Real.pi_nonneg⟩).1
      exact ((Complex.re_le_norm _).trans hb).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [h.1]) h.2 _) hB.le))
    T ⟨le_rfl, hTt⟩ t ⟨hTt, le_rfl⟩ hTt
  have hu : f t ≤ (f T + B) * t ^ (m + 1) := by
    have ha := mul_le_mul_of_nonneg_left (show t - T ≤ t by linarith) (show 0 ≤ B * t ^ m by positivity)
    have hb := mul_le_mul_of_nonneg_left (one_le_pow₀ ht1 (n := m + 1)) hfT.le
    rw [pow_succ] at hb ⊢
    nlinarith
  refine ⟨ht1, hlo, fun y hy ↦ ?_⟩
  have hv := vertical_difference_le t (show 0 ≤ B * t ^ m by positivity)
    (d := stripLi ks) (fun y hy ↦ stripLi_deriv_one ks (row_mem_logStrip t hy))
    (fun y hy ↦ (hT t hTt).2.2 y hy |>.1) hy
  refine ⟨?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ B * t ^ m * Real.pi by positivity)
    have hh' := norm_le_real_add_diff (0 :: ks) (y := y) ht0
    rw [pow_succ] at hu ⊢
    dsimp only [f] at hu
    nlinarith
  · convert hv using 1
    rw [pow_succ]
    field_simp

theorem stripGrowth_div_bound {f : ℂ → ℂ} {m : ℕ} (h : StripGrowth f m) :
    ∀ᶠ t : ℝ in atTop, ∀ y ∈ Icc 0 Real.pi,
      ‖f (row t y) / ((row t y).exp - 1)‖ ≤ 1 / t ^ 2 := by
  obtain ⟨A, B, C, hA, hB, hC, H⟩ := h
  have hlim : Tendsto (fun t : ℝ ↦ (2 * B) * (t ^ (m + 2) * Real.exp (-t))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 2))
  filter_upwards [H, hlim.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with t ⟨ht, _, hBnd⟩ he y hy
  have htpos : 0 < t := by linarith
  have hn : Real.exp t - 1 ≤ ‖(row t y).exp - 1‖ := by
    simpa [norm_exp] using norm_sub_norm_le ((row t y).exp) (1 : ℂ)
  have hhalf : Real.exp t ≤ 2 * ‖(row t y).exp - 1‖ := by
    linarith [Real.add_one_le_exp t]
  have hden : 0 < ‖(row t y).exp - 1‖ := by linarith [Real.exp_pos t]
  rw [Real.exp_neg, ← div_eq_mul_inv, ← mul_div_assoc, div_lt_iff₀ (Real.exp_pos t), one_mul,
    pow_add] at he
  rw [norm_div, div_le_div_iff₀ hden (by positivity), one_mul]
  have hmul := mul_le_mul_of_nonneg_right (hBnd y hy).1 (sq_nonneg t)
  nlinarith only [he, hhalf, hmul]

theorem stripGrowth_more (k : ℕ) (ks : List ℕ) {m : ℕ}
    (h : StripGrowth (stripLi (k :: ks)) m) : StripGrowth (stripLi ((k + 1) :: ks)) 0 := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (Filter.Eventually.and (show ∀ᶠ t : ℝ in atTop, 1 ≤ t from Ici_mem_atTop 1)
    (stripGrowth_div_bound h))
  have hT1 : 1 ≤ T := (hT T le_rfl).1
  let w := (k + 1) :: ks
  let f : ℝ → ℝ := fun t ↦ (stripLi w t).re
  have hfd := strip_real_diff w
  have hd (t : ℝ) (ht : T ≤ t) : deriv f t ≤ 1 / t ^ 2 := by
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (show 0 < t by linarith).ne'
    rw [(stripLi_deriv_more k ks (real_mem_logStrip t) ht0).real_of_complex.deriv]
    exact (Complex.re_le_norm _).trans (by simpa using (hT t ht).2 0 ⟨le_rfl, Real.pi_nonneg⟩)
  have hm : AntitoneOn (fun t ↦ f t + t⁻¹) (Ici T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici T) (hfd.continuous.continuousOn.add
      (continuousOn_id.inv₀ fun t (ht : T ≤ t) ↦ (show 0 < t by linarith).ne')) ?_ ?_
    · intro t ht
      have ht' : T ≤ t := interior_subset ht
      exact ((hfd t).add ((differentiableAt_id (x := t)).inv (show t ≠ 0 by linarith))).differentiableWithinAt
    · intro t ht
      have ht' : T ≤ t := interior_subset ht
      have ht0 : t ≠ 0 := (show 0 < t by linarith).ne'
      have hh : HasDerivAt (fun s ↦ f s + s⁻¹) (deriv f t + -(1 : ℝ) / t ^ 2) t :=
        (hfd t).hasDerivAt.add ((hasDerivAt_id t).inv ht0)
      rw [hh.deriv]
      simpa [div_eq_mul_inv, one_div] using sub_nonpos.mpr (hd t ht')
  have hA : 0 < f 1 := (stripLi_real_pos_mono w).1 1 one_pos
  have hfT : 0 < f T := (stripLi_real_pos_mono w).1 T (by linarith)
  refine ⟨f 1, f T + T⁻¹ + Real.pi, Real.pi, hA, by positivity, Real.pi_pos, ?_⟩
  filter_upwards [Ici_mem_atTop T] with t ht
  change T ≤ t at ht
  have ht1 := hT1.trans ht
  have ht0 : 0 < t := by linarith
  have hf : f t ≤ f T + T⁻¹ := by
    have hn := hm (show T ∈ Ici T by simp) (show t ∈ Ici T from ht) ht
    linarith [inv_nonneg.mpr ht0.le]
  refine ⟨ht1, ?_, fun y hy ↦ ?_⟩
  · simpa [f] using (stripLi_real_pos_mono w).2 (show (1 : ℝ) ∈ Ici 0 by simp)
      (show t ∈ Ici 0 from ht0.le) ht1
  · have hne (y : ℝ) : row t y ≠ 0 := fun he ↦ ht0.ne' (by simpa using congrArg Complex.re he)
    have hv := vertical_difference_le t (show 0 ≤ 1 / t ^ 2 by positivity)
      (d := fun z ↦ stripLi (k :: ks) z / (z.exp - 1))
      (fun y hy ↦ stripLi_deriv_more k ks (row_mem_logStrip t hy) (hne y)) (hT t ht).2 hy
    have hh : 1 / t ^ 2 * Real.pi ≤ Real.pi / t := by
      have hst : t ≤ t ^ 2 := by nlinarith
      rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_left Real.pi_nonneg ht0 hst
    refine ⟨?_, by simpa using hv.trans hh⟩
    have he : Real.pi / t ≤ Real.pi := (div_le_self Real.pi_nonneg ht1)
    have hn := norm_le_real_add_diff w (y := y) ht0
    simp only [pow_zero, mul_one]
    change ‖stripLi w (row t y) - stripLi w t‖ ≤ _ at hv
    change ‖stripLi w (row t y)‖ ≤ _
    dsimp only [f] at hf
    linarith

def leadingOnes : List ℕ → ℕ
  | [] => 0
  | 0 :: ks => leadingOnes ks + 1
  | (_ + 1) :: _ => 0

theorem strip_growth (ks : List ℕ) : StripGrowth (stripLi ks) (leadingOnes ks) := by
  induction ks with
  | nil =>
    refine ⟨1, 1, 1, one_pos, one_pos, one_pos, ?_⟩
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with t ht
    exact ⟨ht, by simp [leadingOnes], fun y hy ↦ by
      simp [leadingOnes, show (0 : ℝ) ≤ t from zero_le_one.trans ht]⟩
  | cons k ks ih =>
    induction k with
    | zero => exact stripGrowth_one ks ih
    | succ k hk => exact stripGrowth_more k ks hk

end
end CauchySigns

namespace CauchySigns
noncomputable section

theorem exp_row_pi (t : ℝ) : (row t Real.pi).exp = ((-Real.exp t : ℝ) : ℂ) := by
  simp [row, Complex.exp_add, Complex.exp_pi_mul_I]

theorem row_pi_ne_zero (t : ℝ) : row t Real.pi ≠ 0 := by
  intro h
  simpa using Real.pi_pos.ne' (by simpa using congrArg Complex.im h)

theorem strip_im_tendsto {f : ℂ → ℂ} (h : StripGrowth f 0) (hr : ∀ t : ℝ, (f t).im = 0) :
    Tendsto (fun t : ℝ ↦ (f (row t Real.pi)).im) atTop (𝓝 0) := by
  obtain ⟨A, B, C, _, _, _, he⟩ := h
  refine squeeze_zero_norm' ?_ (by
    simpa using (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ)))
  filter_upwards [he] with t ⟨ht, _, hb⟩
  have h := (Complex.abs_im_le_norm (f (row t Real.pi) - f t)).trans
    (hb Real.pi ⟨Real.pi_nonneg, le_rfl⟩).2
  simpa [hr, div_eq_mul_inv, Real.norm_eq_abs] using h

theorem strip_im_pos (k : ℕ) (ks : List ℕ) :
    ∀ᶠ t : ℝ in atTop, 0 < (stripLi (k :: ks) (row t Real.pi)).im := by
  induction k with
  | zero =>
    filter_upwards [(strip_growth ks).real_part_positive] with t ht
    let f (y : ℝ) := (stripLi (0 :: ks) (row t y)).im
    have hd (y : ℝ) (hy : y ∈ Icc 0 Real.pi) :
        HasDerivAt f (stripLi ks (row t y)).re y := by
      simpa [Complex.mul_im] using im_hasDeriv
        ((stripLi_deriv_one ks (row_mem_logStrip t hy)).comp y (hasDerivAt_row_right t y))
    have hm := strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) Real.pi)
      (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ by rw [(hd y (interior_subset hy)).deriv]; exact ht y (interior_subset hy))
    have hp := hm ⟨le_rfl, Real.pi_nonneg⟩ ⟨Real.pi_nonneg, le_rfl⟩ Real.pi_pos
    simpa [f, stripLi_real] using hp
  | succ k hk =>
    obtain ⟨T, hT⟩ := eventually_atTop.mp hk
    let f (t : ℝ) := (stripLi ((k + 1) :: ks) (row t Real.pi)).im
    have hd (t : ℝ) : HasDerivAt f
        ((stripLi (k :: ks) (row t Real.pi)).im / (-Real.exp t - 1)) t := by
      have h := im_hasDeriv ((stripLi_deriv_more k ks
        (row_mem_logStrip t ⟨Real.pi_nonneg, le_rfl⟩) (row_pi_ne_zero t)).comp t
          (hasDerivAt_row_left t Real.pi))
      simpa only [mul_one, exp_row_pi, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        div_eq_mul_inv, ← Complex.ofReal_inv, mul_im, ofReal_im, ofReal_re,
        mul_zero, zero_add, f, Function.comp_apply] using h
    have ha := strictAntiOn_of_deriv_neg (convex_Ici T)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [(hd t).deriv]
        exact div_neg_of_pos_of_neg (hT t (interior_subset ht)) (by linarith [Real.exp_pos t]))
    have hlim : Tendsto f atTop (𝓝 0) :=
      strip_im_tendsto (strip_growth ((k + 1) :: ks)) (stripLi_real _)
    filter_upwards [Ici_mem_atTop T] with t ht
    have ht' : t + 1 ∈ Ici T := show T ≤ t + 1 from le_trans ht (by linarith)
    have hnon : 0 ≤ f (t + 1) := by
      apply le_of_tendsto hlim
      filter_upwards [Ici_mem_atTop (t + 1)] with s hs
      exact ha.antitoneOn ht' (show s ∈ Ici T from (show T ≤ t + 1 from ht').trans hs) hs
    exact hnon.trans_lt (ha ht ht' (by linarith))

theorem strip_ratio_limit {α : Type*} {l : Filter α} {x y : α → ℝ}
    (hx : Tendsto x l atTop) (hy : ∀ᶠ u in l, y u ∈ Icc 0 Real.pi)
    {ks : List ℕ} {m : ℕ} (hg : StripGrowth (stripLi ks) m) :
    Tendsto (fun u ↦ stripLi ks (row (x u) (y u)) / stripLi ks (x u)) l (𝓝 1) := by
  obtain ⟨A, B, C, hA, _, hC, he⟩ := hg
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (g := fun u ↦ C / A * (x u)⁻¹) ?_ ?_ ?_)
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [hx.eventually he, hy] with u ⟨h1, hlo, hb⟩ hu
    have ht : 0 < x u := by linarith
    have hn := strip_real_norm ks ht
    have hnorm : 0 < ‖stripLi ks (x u)‖ := by
      rw [hn]
      exact (stripLi_real_pos_mono ks).1 (x u) ht
    rw [← div_self (norm_pos_iff.mp hnorm), ← sub_div, norm_div, hn]
    apply (div_le_div_of_nonneg_right (hb (y u) hu).2 (hn ▸ hnorm).le).trans
    have hp : 0 < A * x u ^ m := by positivity
    calc
      _ ≤ (C * x u ^ m / x u) / (A * x u ^ m) :=
        div_le_div_of_nonneg_left (by positivity) hp hlo
      _ = C / A * (x u)⁻¹ := by field_simp
  · simpa using (tendsto_const_nhds (x := C / A)).mul (tendsto_inv_atTop_zero.comp hx)

theorem strip_inv_pow_im_neg (k : ℕ) (ks : List ℕ) {ell : ℕ} (hell : 0 < ell) :
    ∀ᶠ t : ℝ in atTop, 0 < (stripLi (k :: ks) (row t Real.pi)).re ∧
      ((stripLi (k :: ks) (row t Real.pi) ^ ell)⁻¹).im < 0 := by
  let w (t : ℝ) := stripLi (k :: ks) (row t Real.pi)
  let v (t : ℝ) := stripLi (k :: ks) t
  let u (t : ℝ) := w t / v t
  have hu : Tendsto u atTop (𝓝 1) :=
    strip_ratio_limit tendsto_id (Eventually.of_forall fun _ ↦ ⟨Real.pi_nonneg, le_rfl⟩)
      (strip_growth _)
  have hpow (q : ℕ) : ∀ᶠ t in atTop, 0 < (u t ^ q).re := by
    have h : Tendsto (fun t ↦ (u t ^ q).re) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (Complex.continuous_re.tendsto ((1 : ℂ) ^ q)).comp (hu.pow q)
    exact h.eventually_const_lt one_pos
  have hall : ∀ᶠ t in atTop, ∀ q ∈ Finset.range (ell + 1), 0 < (u t ^ q).re :=
    (Finset.eventually_all _).mpr fun q _ ↦ hpow q
  filter_upwards [hall, strip_im_pos k ks, (strip_growth (k :: ks)).real_part_positive,
    Ioi_mem_atTop (0 : ℝ)] with t ht him hre ht0
  have hv (q : ℕ) : (w t ^ q).re = (u t ^ q).re * (v t).re ^ q := by
    have hvp : 0 < (v t).re := (stripLi_real_pos_mono _).1 t ht0
    have hev : v t = ((v t).re : ℂ) := Complex.ext rfl (by simp [v, stripLi_real])
    have hwv : w t = u t * v t := (div_mul_cancel₀ _ (nonzero_of_re_pos hvp)).symm
    have eq : w t ^ q = u t ^ q * ((v t).re : ℂ) ^ q := by rw [← hev, ← mul_pow, ← hwv]
    rw [eq, ← ofReal_pow, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  have hwp (q : ℕ) (hq : q ≤ ell) : 0 < (w t ^ q).re := by
    rw [hv]
    exact mul_pos (ht q (Finset.mem_range.mpr (by omega)))
      (pow_pos ((stripLi_real_pos_mono _).1 t ht0) q)
  have hi (q : ℕ) (hq : q < ell) : 0 < (w t ^ (q + 1)).im := by
    induction q with
    | zero => simpa [w] using him
    | succ q ih =>
      rw [pow_succ, Complex.mul_im]
      exact add_pos (mul_pos (hwp _ (by omega)) him)
        (mul_pos (ih (by omega)) (hre _ ⟨Real.pi_nonneg, le_rfl⟩))
  refine ⟨hre _ ⟨Real.pi_nonneg, le_rfl⟩, ?_⟩
  rw [Complex.inv_im]
  have hnum := hi (ell - 1) (by omega)
  rw [Nat.sub_add_cancel hell] at hnum
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum)
    (normSq_pos.mpr (nonzero_of_re_pos (hwp ell le_rfl)))

end
end CauchySigns

namespace CauchySigns
noncomputable section

def radial (t : ℝ) : ℝ := 1 - Real.exp (-t)

theorem radial_lt_one (t : ℝ) : radial t < 1 := sub_lt_self _ (Real.exp_pos _)

theorem radial_pos {t : ℝ} (ht : 0 < t) : 0 < radial t :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))

theorem radial_tendsto : Tendsto radial atTop (𝓝 1) := by
  change Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t)) atTop (𝓝 1)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero

theorem radial_tendsto_left : Tendsto radial atTop (𝓝[<] 1) :=
  tendsto_nhdsWithin_iff.mpr ⟨radial_tendsto, Eventually.of_forall radial_lt_one⟩

theorem core_radial (w : List ℕ) (t : ℝ) :
    coreLi w (radial t : ℂ) = stripLi w t := by
  have he : 1 - (radial t : ℂ) = (Real.exp (-t) : ℂ) := by push_cast [radial]; ring
  rw [coreLi, clogOne, he, ← Complex.ofReal_log (Real.exp_nonneg _), Real.log_exp, ofReal_neg, neg_neg]

def trueWeights (w : List ℕ) : List ℕ := w.map (· + 1)

@[simp] theorem trueWeights_length (w : List ℕ) : (trueWeights w).length = w.length := by
  simp [trueWeights]

def zeta (w : List ℕ) : ℝ := multipleZeta (trueWeights w)

def ncoef (w : List ℕ) (n : ℕ) : ℝ := (polylogCoeff (trueWeights w) (n + w.length) : ℝ)

theorem ncoef_pos (k : ℕ) (ks : List ℕ) (n : ℕ) : 0 < ncoef (k :: ks) n := by
  apply Rat.cast_pos.mpr
  apply polylogCoeff_pos
  simp
  omega

def realNorm (w : List ℕ) (t : ℝ) : ℝ := (stripLi w t).re / radial t ^ w.length

theorem realNorm_pos (w : List ℕ) {t : ℝ} (ht : 0 < t) : 0 < realNorm w t :=
  div_pos ((stripLi_real_pos_mono w).1 t ht) (pow_pos (radial_pos ht) _)

theorem normCore_radial (w : List ℕ) {t : ℝ} (ht : 0 < t) :
    normCore w (radial t : ℂ) = (realNorm w t : ℂ) := by
  have hn : (radial t : ℂ) ≠ 0 := by exact_mod_cast (radial_pos ht).ne'
  have he := coreLi_eq w (radial t : ℂ)
  rw [core_radial] at he
  symm
  rw [realNorm, ofReal_div, ofReal_pow, div_eq_iff (pow_ne_zero _ hn)]
  rw [mul_comm, ← he]
  exact Complex.ext rfl (by simp [stripLi_real])

theorem normCore_disk (w : List ℕ) : DifferentiableOn ℂ (normCore w) (ball 0 1) :=
  fun _ hz ↦ (differentiableAt_normCore w (ball_mem_liDomain hz)).differentiableWithinAt

theorem norm_hassum (k : ℕ) (ks : List ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n ↦ ncoef (k :: ks) n * radial t ^ n) (realNorm (k :: ks) t) := by
  have h : ‖(radial t : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg (radial_pos ht).le] using radial_lt_one t
  have he := (normCore_taylor (k :: ks)).evaluates_of_disk h (normCore_disk _)
  rw [normCore_radial _ ht] at he
  simpa [Complex.reCLM_apply, ncoef, normSeries, normalizedPolylog, trueWeights,
    PowerSeries.coeff_map, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ratCast_re]
    using Complex.reCLM.hasSum he.2

theorem summable_of_radial_bound {a : ℕ → ℝ} {f : ℝ → ℝ} {B : ℝ}
    (ha : ∀ n, 0 ≤ a n)
    (hs : ∀ᶠ t : ℝ in atTop, HasSum (fun n ↦ a n * radial t ^ n) (f t))
    (hb : ∀ᶠ t in atTop, f t ≤ B) : Summable a := by
  refine summable_of_sum_range_le (c := B) ha fun n ↦ ?_
  have hlim : Tendsto (fun t : ℝ ↦ ∑ i ∈ Finset.range n, a i * radial t ^ i) atTop
      (𝓝 (∑ i ∈ Finset.range n, a i)) := by
    simpa using tendsto_finsetSum (Finset.range n)
      (fun i _ ↦ (tendsto_const_nhds (x := a i)).mul (radial_tendsto.pow i))
  apply le_of_tendsto hlim
  filter_upwards [hs, hb, Ioi_mem_atTop (0 : ℝ)] with t hst hbt ht
  rw [← hst.tsum_eq] at hbt
  exact (hst.summable.sum_le_tsum _ (fun i _ ↦ mul_nonneg (ha i) (pow_nonneg (radial_pos ht).le _))).trans hbt

theorem ncoef_summable (k : ℕ) (ks : List ℕ) : Summable (ncoef ((k + 1) :: ks)) := by
  let w := (k + 1) :: ks
  have hg : StripGrowth (stripLi w) 0 := strip_growth w
  obtain ⟨A, B, C, _, hB, _, H⟩ := hg
  have he : ∀ᶠ t in atTop, 1 / 2 < radial t :=
    radial_tendsto.eventually_const_lt (by norm_num)
  apply summable_of_radial_bound (f := realNorm w) (B := B / (1 / 2 : ℝ) ^ w.length)
    (fun n ↦ (ncoef_pos _ _ n).le)
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht using norm_hassum _ _ ht
  · filter_upwards [H, he, Ioi_mem_atTop (0 : ℝ)] with t ⟨ht1, _, h⟩ hr ht
    have hlt : (stripLi w t).re ≤ B := by
      simpa [strip_real_norm w ht] using (h 0 ⟨le_rfl, Real.pi_nonneg⟩).1
    exact (div_le_div_of_nonneg_right hlt (pow_nonneg (radial_pos ht).le _)).trans
      (div_le_div_of_nonneg_left hB.le (by positivity)
        (pow_le_pow_left₀ (by norm_num) hr.le _))

theorem ncoef_tsum {w : List ℕ} (h : Summable (ncoef w)) : (∑' n, ncoef w n) = zeta w := by
  let f (n : ℕ) := (polylogCoeff (trueWeights w) n : ℝ)
  have hs : Summable f := (summable_nat_add_iff w.length).mp h
  have hz : (∑ i ∈ Finset.range w.length, f i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have he := polylogCoeff_eq_zero_of_lt_length (trueWeights w) (n := i)
      (by simpa using Finset.mem_range.mp hi)
    simp [f, he]
  have he := hs.sum_add_tsum_nat_add w.length
  rw [hz, zero_add] at he
  exact he

theorem realNorm_tendsto_zeta (k : ℕ) (ks : List ℕ) :
    Tendsto (realNorm ((k + 1) :: ks)) atTop (𝓝 (zeta ((k + 1) :: ks))) := by
  let w := (k + 1) :: ks
  have hs := ncoef_summable k ks
  have h := (Real.tendsto_tsum_powerSeries_nhdsWithin_lt hs.hasSum.tendsto_sum_nat).comp radial_tendsto_left
  rw [ncoef_tsum hs] at h
  refine h.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
  exact (norm_hassum (k + 1) ks ht).tsum_eq

theorem zeta_pos (k : ℕ) (ks : List ℕ) : 0 < zeta ((k + 1) :: ks) := by
  have hs := ncoef_summable k ks
  rw [← ncoef_tsum hs]
  exact (ncoef_pos _ _ 0).trans_le (hs.le_tsum 0 (fun n _ ↦ (ncoef_pos _ _ n).le))

def realBase (w : List ℕ) (ell : ℕ) (t : ℝ) : ℝ := (realNorm w t)⁻¹ ^ ell

def baseLimit (k : ℕ) (ks : List ℕ) (ell : ℕ) : ℝ :=
  if k = 0 then 0 else (zeta (k :: ks))⁻¹ ^ ell

theorem baseLimit_nonneg (k : ℕ) (ks : List ℕ) (ell : ℕ) : 0 ≤ baseLimit k ks ell := by
  cases k with
  | zero => simp [baseLimit]
  | succ k => simpa [baseLimit] using pow_nonneg (inv_nonneg.mpr (zeta_pos k ks).le) ell

theorem realBase_tendsto (k : ℕ) (ks : List ℕ) {ell : ℕ} (hell : 0 < ell) :
    Tendsto (realBase (k :: ks) ell) atTop (𝓝 (baseLimit k ks ell)) := by
  cases k with
  | zero =>
    obtain ⟨A, B, C, hA, hB, hC, H⟩ := strip_growth (0 :: ks)
    have hL : Tendsto (realNorm (0 :: ks)) atTop atTop := by
      apply tendsto_atTop_mono' atTop (f₁ := fun t : ℝ ↦ A * t) _
        (tendsto_id.const_mul_atTop hA)
      filter_upwards [H] with t ⟨ht, hlo, _⟩
      have ht0 : 0 < t := by linarith
      change A * t ^ (leadingOnes ks + 1) ≤ (stripLi (0 :: ks) t).re at hlo
      have hp : t ≤ t ^ (leadingOnes ks + 1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_left ht0.le (one_le_pow₀ ht)
      exact (mul_le_mul_of_nonneg_left hp hA.le).trans (hlo.trans
        (le_div_self ((stripLi_real_pos_mono _).1 t ht0).le
          (pow_pos (radial_pos ht0) _) (pow_le_one₀ (radial_pos ht0).le (radial_lt_one t).le)))
    change Tendsto (fun t ↦ (realNorm (0 :: ks) t)⁻¹ ^ ell) atTop (𝓝 (baseLimit 0 ks ell))
    simpa [baseLimit, hell.ne', Function.comp_def] using (tendsto_inv_atTop_zero.comp hL).pow ell
  | succ k =>
    change Tendsto (fun t ↦ (realNorm ((k + 1) :: ks) t)⁻¹ ^ ell) atTop (𝓝 (baseLimit (k + 1) ks ell))
    simpa [baseLimit] using ((realNorm_tendsto_zeta k ks).inv₀ (zeta_pos k ks).ne').pow ell

end
end CauchySigns

namespace CauchySigns
noncomputable section

theorem realNorm_gap (k : ℕ) (ks : List ℕ) {t : ℝ} (ht : 0 < t) :
    ncoef ((k + 1) :: ks) 1 * (1 - radial t) ≤
      zeta ((k + 1) :: ks) - realNorm ((k + 1) :: ks) t := by
  let a := ncoef ((k + 1) :: ks)
  have hs : HasSum a (zeta ((k + 1) :: ks)) :=
    (ncoef_tsum (ncoef_summable k ks)) ▸ (ncoef_summable k ks).hasSum
  have hd := hs.sub (norm_hassum (k + 1) ks ht)
  have hnon (n : ℕ) : 0 ≤ a n - a n * radial t ^ n := by
    exact sub_nonneg.mpr (mul_le_of_le_one_right (ncoef_pos _ _ n).le
      (pow_le_one₀ (radial_pos ht).le (radial_lt_one t).le))
  have he := hd.summable.le_tsum 1 (fun n _ ↦ hnon n)
  rw [hd.tsum_eq] at he
  simpa [pow_one, mul_sub, a] using he

theorem realBase_gap_more (k : ℕ) (ks : List ℕ) {ell : ℕ} (hell : 0 < ell) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t →
      δ * (1 - radial t) ≤ realBase ((k + 1) :: ks) ell t - baseLimit (k + 1) ks ell := by
  let Z := zeta ((k + 1) :: ks)
  let a := ncoef ((k + 1) :: ks) 1
  have hZ : 0 < Z := zeta_pos k ks
  have ha : 0 < a := ncoef_pos _ _ _
  refine ⟨Z⁻¹ ^ (ell - 1) * (a / Z ^ 2), by positivity, fun t ht ↦ ?_⟩
  let N := realNorm ((k + 1) :: ks) t
  have hN : 0 < N := realNorm_pos _ ht
  have hgap : a * (1 - radial t) ≤ Z - N := realNorm_gap k ks ht
  have hr : 0 < 1 - radial t := sub_pos.mpr (radial_lt_one t)
  have hNZ : N ≤ Z := by linarith [mul_nonneg ha.le hr.le]
  have hinv : Z⁻¹ ≤ N⁻¹ := inv_anti₀ hN hNZ
  have hi : a / Z ^ 2 * (1 - radial t) ≤ N⁻¹ - Z⁻¹ := calc
    _ = a * (1 - radial t) / Z ^ 2 := by ring
    _ ≤ (Z - N) / Z ^ 2 := div_le_div_of_nonneg_right hgap (sq_nonneg Z)
    _ ≤ (Z - N) / (N * Z) := div_le_div_of_nonneg_left (sub_nonneg.mpr hNZ)
      (mul_pos hN hZ) (by rw [pow_two]; gcongr)
    _ = _ := by field_simp
  have hm : N⁻¹ * (Z⁻¹ ^ (ell - 1)) ≤ N⁻¹ ^ ell := by
    conv_rhs => rw [← Nat.sub_add_cancel hell]
    rw [pow_succ']
    gcongr
  have hv : Z⁻¹ * Z⁻¹ ^ (ell - 1) = Z⁻¹ ^ ell := by rw [← pow_succ', Nat.sub_add_cancel hell]
  dsimp [realBase, baseLimit]
  change Z⁻¹ ^ (ell - 1) * (a / Z ^ 2) * (1 - radial t) ≤ N⁻¹ ^ ell - Z⁻¹ ^ ell
  calc
    _ = (a / Z ^ 2 * (1 - radial t)) * Z⁻¹ ^ (ell - 1) := by ring
    _ ≤ (N⁻¹ - Z⁻¹) * Z⁻¹ ^ (ell - 1) := mul_le_mul_of_nonneg_right hi (by positivity)
    _ ≤ _ := by rw [sub_mul, hv]; linarith

theorem realBase_gap_one (ks : List ℕ) (ell : ℕ) :
    ∀ᶠ t in atTop, 1 - radial t ≤ realBase (0 :: ks) ell t := by
  let w : List ℕ := 0 :: ks
  let m := leadingOnes w
  obtain ⟨A, B, C, hA, hB, hC, H⟩ := (strip_growth w : StripGrowth (stripLi w) m)
  have hlim : Tendsto (fun t : ℝ ↦ B ^ ell * (t ^ (m * ell) * Real.exp (-t))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := B ^ ell)).mul
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m * ell))
  have hr := radial_tendsto.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)
  filter_upwards [H, hr, hlim.eventually_lt_const
    (show 0 < (1 / 2 : ℝ) ^ (w.length * ell) by positivity)] with t ⟨ht, _, hb⟩ hr hsmall
  have ht0 : 0 < t := by linarith
  have hH : 0 < (stripLi w t).re := (stripLi_real_pos_mono w).1 t ht0
  have hu : (stripLi w t).re ≤ B * t ^ m := by
    simpa only [row_zero, strip_real_norm w ht0] using (hb 0 ⟨le_rfl, Real.pi_nonneg⟩).1
  change 1 - radial t ≤ realBase w ell t
  rw [realBase, realNorm, inv_div, div_pow, le_div_iff₀ (pow_pos hH _), ← pow_mul]
  have he : 1 - radial t = Real.exp (-t) := by simp [radial]
  rw [he]
  calc
    _ ≤ Real.exp (-t) * (B * t ^ m) ^ ell := by gcongr
    _ = B ^ ell * (t ^ (m * ell) * Real.exp (-t)) := by rw [mul_pow, pow_mul]; ring
    _ ≤ _ := hsmall.le.trans (pow_le_pow_left₀ (by norm_num) hr.le _)

theorem realBase_gap (k : ℕ) (ks : List ℕ) {ell : ℕ} (hell : 0 < ell) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℝ in atTop,
      δ * (1 - radial t) ≤ realBase (k :: ks) ell t - baseLimit k ks ell := by
  cases k with
  | zero =>
    exact ⟨1, one_pos, by simpa [baseLimit] using realBase_gap_one ks ell⟩
  | succ k =>
    obtain ⟨δ, hδ, h⟩ := realBase_gap_more k ks hell
    exact ⟨δ, hδ, by filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht using h t ht⟩

end
end CauchySigns

namespace CauchySigns
noncomputable section

def qRecip (w : List ℕ) (ell : ℕ) : PowerSeries ℚ :=
  (normalizedPolylog (trueWeights w))⁻¹ ^ ell

def coreRecip (w : List ℕ) (ell : ℕ) (z : ℂ) : ℂ := (normCore w z)⁻¹ ^ ell

theorem coreRecip_taylor (k : ℕ) (ks : List ℕ) (ell : ℕ) :
    Taylor (coreRecip (k :: ks) ell) (PowerSeries.map (Rat.castHom ℂ) (qRecip (k :: ks) ell)) := by
  have h := (((normCore_taylor (k :: ks)).inv
    (nonzero_of_re_pos (normSeries_const_re_pos (k :: ks)))).pow ell)
  change Taylor (fun z ↦ (normCore (k :: ks) z)⁻¹ ^ ell) _
  simpa [qRecip, map_inv_of_const_ne_zero _ (normalized_constant_pos (k + 1) (ks.map Nat.succ)).ne',
    normSeries, trueWeights] using h

def nzDomain (w : List ℕ) : Set ℂ := liDomain ∩ {z | normCore w z ≠ 0}

theorem isOpen_nzDomain (w : List ℕ) : IsOpen (nzDomain w) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  exact inter_mem (isOpen_liDomain.mem_nhds hz.1)
    ((differentiableAt_normCore w hz.1).continuousAt.eventually_ne hz.2)

theorem closedDisk_subset_nzDomain (w : List ℕ) : closedDiskCut ⊆ nzDomain w :=
  fun z hz ↦ ⟨closed_disk_mem_liDomain hz, (normCore_starlike w).1 z hz⟩

theorem coreRecip_diff (w : List ℕ) (ell : ℕ) {z : ℂ} (hz : z ∈ nzDomain w) :
    DifferentiableAt ℂ (coreRecip w ell) z :=
  ((differentiableAt_normCore w hz.1).inv hz.2).pow ell

theorem ball_subset_closedDiskCut : ball (0 : ℂ) 1 ⊆ closedDiskCut := by
  intro z hz
  refine ⟨ball_subset_closedBall hz, ?_⟩
  rintro (rfl : z = 1)
  simp at hz

theorem coreRecip_disk (w : List ℕ) (ell : ℕ) : DifferentiableOn ℂ (coreRecip w ell) (ball 0 1) :=
  fun _ hz ↦ (coreRecip_diff _ _ (closedDisk_subset_nzDomain w (ball_subset_closedDiskCut hz))).differentiableWithinAt

theorem coreRecip_conj (k : ℕ) (ks : List ℕ) (ell : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    coreRecip (k :: ks) ell (conj z) = conj (coreRecip (k :: ks) ell z) := by
  have ht := coreRecip_taylor k ks ell
  have hd := coreRecip_disk (k :: ks) ell
  have h1 := (ht.evaluates_of_disk hz hd).2
  have h₂ := (ht.evaluates_of_disk (by simpa using hz : ‖conj z‖ < 1) hd).2
  apply h₂.unique
  refine (h1.map (starRingEnd ℂ) continuous_conj).congr_fun fun n ↦ ?_
  simp only [PowerSeries.coeff_map, Function.comp_apply, map_mul, map_pow]
  change (↑(PowerSeries.coeff n (qRecip (k :: ks) ell)) : ℂ) * _ =
    (conj ((PowerSeries.coeff n (qRecip (k :: ks) ell) : ℚ) : ℂ)) * _
  rw [map_ratCast]

def upperHalf : Set ℂ := {z | 0 ≤ z.im}

def upperBand (R : ℝ) : Set ℂ := (closedBall (0 : ℂ) R ∩ upperHalf) \ {0}

/-- The logarithm with its boundary value taken from the upper half of the z plane. -/
def upperLog (z : ℂ) : ℂ := -conj (Complex.log (conj (1 - z)))

theorem upperLog_eq {z : ℂ} (hz : z ∈ liDomain) : upperLog z = clogOne z := by
  rw [upperLog, clogOne, Complex.log_conj _ (slitPlane_arg_ne_pi hz), conj_conj]

theorem upperLog_re (z : ℂ) : (upperLog z).re = -Real.log ‖1 - z‖ := by
  simp only [upperLog, neg_re, conj_re, Complex.log_re, norm_conj]

theorem upperLog_im (z : ℂ) : (upperLog z).im = (conj (1 - z)).arg := by
  simp [upperLog, Complex.log_im]

theorem upperLog_im_mem {z : ℂ} (hz : z ∈ upperHalf) : (upperLog z).im ∈ Icc 0 Real.pi := by
  rw [upperLog_im]
  change 0 ≤ z.im at hz
  exact ⟨Complex.arg_nonneg_iff.mpr (by simpa [Complex.sub_im] using hz), Complex.arg_le_pi _⟩

theorem row_eta (z : ℂ) : row z.re z.im = z := by
  apply Complex.ext <;> simp

theorem upperLog_mem {z : ℂ} (hz : z ∈ upperHalf) : upperLog z ∈ logStrip := by
  have h := row_mem_logStrip (upperLog z).re (upperLog_im_mem hz)
  rwa [row_eta] at h

theorem upperLog_real_gt_one {x : ℝ} (hx : 1 < x) :
    upperLog (x : ℂ) = row (-Real.log (x - 1)) Real.pi := by
  apply Complex.ext
  · have he : ‖1 - (x : ℂ)‖ = x - 1 := by
      rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (sub_neg.mpr hx)]
      ring
    rw [upperLog_re, row_re, he]
  · rw [upperLog_im, row_im]
    apply Complex.arg_eq_pi_iff.mpr
    simp [Complex.sub_re, Complex.sub_im, sub_neg, hx]

theorem continuousWithinAt_upperLog {z : ℂ} (hz : z ≠ 1) :
    ContinuousWithinAt upperLog upperHalf z := by
  let g (z : ℂ) := conj (1 - z)
  have hg : Continuous g := by fun_prop
  have hlo : ContinuousWithinAt Complex.log upperHalf (g z) := by
    by_cases hh : g z ∈ slitPlane
    · exact (continuousAt_clog hh).continuousWithinAt
    · rw [Complex.mem_slitPlane_iff] at hh
      push Not at hh
      have hne : g z ≠ 0 := by
        intro he
        have hi := congrArg (starRingEnd ℂ) he
        change conj (conj (1 - z)) = conj 0 at hi
        rw [conj_conj, map_zero] at hi
        exact hz (sub_eq_zero.mp hi).symm
      have hneg : (g z).re < 0 := by
        refine lt_of_le_of_ne hh.1 fun he ↦ hne ?_
        exact Complex.ext (he.trans Complex.zero_re.symm) (hh.2.trans Complex.zero_im.symm)
      exact Complex.continuousWithinAt_log_of_re_neg_of_im_zero hneg hh.2
  have hh : ContinuousWithinAt (fun x ↦ Complex.log (g x)) upperHalf z :=
    hlo.comp hg.continuousWithinAt (t := upperHalf) (by
      intro x hx
      change 0 ≤ x.im at hx
      simpa [upperHalf, g, Complex.sub_im] using hx)
  have hh' : ContinuousAt (fun z : ℂ ↦ -conj z) (Complex.log (g z)) := by fun_prop
  have hcomp := hh'.comp_continuousWithinAt (f := fun x ↦ Complex.log (g x)) hh
  exact hcomp

theorem upperLog_re_at_one (s : Set ℂ) :
    Tendsto (fun z : ℂ ↦ (upperLog z).re) (𝓝[s \ {1}] 1) atTop := by
  have h : Tendsto (fun z : ℂ ↦ 1 - z) (𝓝[s \ {1}] (1 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hh : Continuous (fun z : ℂ ↦ 1 - z) := by fun_prop
      simpa using (hh.continuousWithinAt (s := s \ {1}) (x := (1 : ℂ))).tendsto
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact show 1 - z ≠ 0 from sub_ne_zero.mpr (Ne.symm hz.2)
  have he := tendsto_neg_atTop_iff.mpr
    (Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero.comp h))
  simpa [upperLog_re, Function.comp_def] using he

/-- Compactness extends nonvanishing a little beyond the circle, away from 1. -/
theorem open_thicken_cut {U : Set ℂ} (hU : IsOpen U) (hsub : closedDiskCut ⊆ U)
    {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, 1 < R ∧
      ∀ z : ℂ, ‖z‖ ≤ R → ε ≤ ‖1 - z‖ → z ∈ U := by
  let K := (closedBall (0 : ℂ) 2 ∩ {z | ε ≤ ‖1 - z‖}) \ U
  have hc : IsCompact K := ((isCompact_closedBall 0 2).inter_right
    (isClosed_le continuous_const (by fun_prop))).diff hU
  by_cases h : K.Nonempty
  · obtain ⟨b, hb, hm⟩ := hc.exists_isMinOn h continuous_norm.continuousOn
    have hb' : 1 < ‖b‖ := by
      by_contra! hn
      apply hb.2
      exact hsub ⟨mem_closedBall_zero_iff.mpr hn, by
        rintro (rfl : b = 1)
        have hn := hb.1.2
        simp at hn
        linarith⟩
    refine ⟨min 2 ((1 + ‖b‖) / 2), lt_min (by norm_num) (by linarith), fun z hz hdz ↦ ?_⟩
    by_contra hzu
    have hmin : ‖b‖ ≤ ‖z‖ := hm
      ⟨⟨mem_closedBall_zero_iff.mpr (hz.trans (min_le_left _ _)), hdz⟩, hzu⟩
    linarith [hz.trans (min_le_right (2 : ℝ) ((1 + ‖b‖) / 2))]
  · refine ⟨2, by norm_num, fun z hz hd ↦ ?_⟩
    by_contra hzu
    exact h ⟨z, ⟨mem_closedBall_zero_iff.mpr hz, hd⟩, hzu⟩

theorem upperLog_re_gt {z : ℂ} (hz : z ≠ 1) {T : ℝ}
    (h : ‖1 - z‖ < Real.exp (-T)) : T < (upperLog z).re := by
  have hp : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  have he := Real.log_lt_log hp h
  rw [Real.log_exp] at he
  rw [upperLog_re]
  linarith

theorem strip_eq_core {w : List ℕ} {z : ℂ} (hz : z ∈ liDomain) :
    stripLi w (upperLog z) = z ^ w.length * normCore w z := by
  rw [upperLog_eq hz, ← coreLi, coreLi_eq]

def upperRecip (k : ℕ) (ks : List ℕ) (ell : ℕ) (z : ℂ) : ℂ :=
  if z = 1 then (baseLimit k ks ell : ℂ)
  else (z ^ (k :: ks).length / stripLi (k :: ks) (upperLog z)) ^ ell

theorem upperRecip_eq_core {k : ℕ} {ks : List ℕ} {ell : ℕ} {z : ℂ}
    (h : z ∈ liDomain) (hz : z ≠ 0) :
    upperRecip k ks ell z = coreRecip (k :: ks) ell z := by
  have h1 : z ≠ 1 := by
    intro he
    exact (slitPlane_ne_zero h) (by simp [he])
  rw [upperRecip, if_neg h1, strip_eq_core h, coreRecip]
  congr 1
  simp [div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ hz)]

theorem upperRecip_diff {k : ℕ} {ks : List ℕ} {ell : ℕ} {z : ℂ}
    (h : z ∈ nzDomain (k :: ks)) (hz : z ≠ 0) :
    DifferentiableAt ℂ (upperRecip k ks ell) z := by
  apply (coreRecip_diff _ _ h).congr_of_eventuallyEq
  filter_upwards [isOpen_liDomain.mem_nhds h.1,
    isOpen_compl_singleton.mem_nhds (show z ∈ {0}ᶜ from hz)] with x hx hx0
  exact upperRecip_eq_core hx hx0

theorem upperRecip_region (k : ℕ) (ks : List ℕ) {ell : ℕ} (hell : 0 < ell) :
    ∃ R : ℝ, 1 < R ∧
      (∀ z ∈ upperBand R, z ≠ 1 → stripLi (k :: ks) (upperLog z) ≠ 0) ∧
      (∀ z ∈ upperBand R, 0 < z.im → z ∈ nzDomain (k :: ks)) ∧
      (∀ x ∈ Ioc (1 : ℝ) R, (upperRecip k ks ell x).im < 0) := by
  let w := k :: ks
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((strip_growth w).real_part_positive.and (strip_inv_pow_im_neg k ks hell))
  let ε := Real.exp (-T)
  have hε : 0 < ε := Real.exp_pos _
  obtain ⟨R, hR, hR'⟩ := open_thicken_cut (isOpen_nzDomain w) (closedDisk_subset_nzDomain w) hε
  let R' := min R (1 + ε / 2)
  have hR'₁ : 1 < R' := lt_min hR (by linarith)
  have hB {z : ℂ} (hz : z ∈ upperBand R') : ‖z‖ ≤ R :=
    (mem_closedBall_zero_iff.mp hz.1.1).trans (min_le_left _ _)
  have hN {z : ℂ} (hz : z ∈ upperBand R') (h1 : z ≠ 1) : stripLi w (upperLog z) ≠ 0 := by
    by_cases h : ‖1 - z‖ < ε
    · have ht := (upperLog_re_gt h1 h).le
      exact nonzero_of_re_pos (by simpa only [row_eta] using (hT _ ht).1 _ (upperLog_im_mem hz.1.2))
    · have hd := hR' z (hB hz) (le_of_not_gt h)
      rw [strip_eq_core hd.1]
      exact mul_ne_zero (pow_ne_zero _ hz.2) hd.2
  refine ⟨R', hR'₁, fun z hz h1 ↦ hN hz h1, fun z hz him ↦ ?_, fun x hx ↦ ?_⟩
  · have hD : z ∈ liDomain := Complex.mem_slitPlane_iff.mpr (Or.inr (by
      simpa [Complex.sub_im] using him.ne'))
    have h1 : z ≠ 1 := by rintro rfl; simp at him
    refine ⟨hD, fun he ↦ hN hz h1 ?_⟩
    rw [strip_eq_core hD, he, mul_zero]
  · have hx1 : (x : ℂ) ≠ 1 := by exact_mod_cast hx.1.ne'
    have he : ‖1 - (x : ℂ)‖ < ε := by
      rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (sub_neg.mpr hx.1)]
      have hh := hx.2.trans (min_le_right R (1 + ε / 2))
      linarith
    have ht := (upperLog_re_gt hx1 he).le
    rw [upperRecip, if_neg hx1, div_pow, div_eq_mul_inv, ← ofReal_pow, ← ofReal_pow,
      Complex.mul_im, ofReal_im, ofReal_re, zero_mul, add_zero]
    have hx0 : 0 < x := zero_lt_one.trans hx.1
    apply mul_neg_of_pos_of_neg (by positivity : 0 < (x ^ (k :: ks).length) ^ ell)
    have hh := (hT _ ht).2.2
    simpa [upperLog_real_gt_one hx.1] using hh

end
end CauchySigns

namespace CauchySigns
noncomputable section

theorem upperRecip_limit (k : ℕ) (ks : List ℕ) {ell : ℕ} (hell : 0 < ell) (R : ℝ) :
    Tendsto (upperRecip k ks ell) (𝓝[upperBand R \ {1}] (1 : ℂ)) (𝓝 (baseLimit k ks ell : ℂ)) := by
  let w := k :: ks
  let l := 𝓝[upperBand R \ {1}] (1 : ℂ)
  let x (z : ℂ) := (upperLog z).re
  have hx : Tendsto x l atTop := upperLog_re_at_one _
  have hy : ∀ᶠ z in l, (upperLog z).im ∈ Icc 0 Real.pi := by
    filter_upwards [self_mem_nhdsWithin (s := upperBand R \ {1}) (a := (1 : ℂ))] with z hz
    exact upperLog_im_mem hz.1.1.2
  have hratio : Tendsto (fun z ↦ stripLi w (upperLog z) / stripLi w (x z)) l (𝓝 1) := by
    simpa only [x, row_eta] using strip_ratio_limit hx hy (strip_growth w)
  have hz : Tendsto (fun z : ℂ ↦ z) l (𝓝 1) := nhdsWithin_le_nhds
  have hr : Tendsto (fun z ↦ (radial (x z) : ℂ)) l (𝓝 1) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp (radial_tendsto.comp hx)
  have hz' : Tendsto (fun z ↦ z ^ w.length / (radial (x z) : ℂ) ^ w.length) l (𝓝 1) := by
    have he := (hz.pow w.length).div (hr.pow w.length) (show (1 : ℂ) ^ w.length ≠ 0 by simp)
    change Tendsto (fun z ↦ z ^ w.length / (radial (x z) : ℂ) ^ w.length) l _ at he
    simpa using he
  have hA : Tendsto (fun z ↦ (z ^ w.length / (radial (x z) : ℂ) ^ w.length /
        (stripLi w (upperLog z) / stripLi w (x z))) ^ ell) l (𝓝 1) := by
    simpa [Pi.div_apply] using (hz'.div hratio one_ne_zero).pow ell
  have hB : Tendsto (fun z ↦ (realBase w ell (x z) : ℂ)) l (𝓝 (baseLimit k ks ell : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((realBase_tendsto k ks hell).comp hx)
  have h := hA.mul hB
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := upperBand R \ {1}) (a := (1 : ℂ)),
    hx.eventually (Ioi_mem_atTop (0 : ℝ))] with z hz hpos
  have hreal : stripLi w (x z) = ((stripLi w (x z)).re : ℂ) := Complex.ext rfl (by simp [stripLi_real])
  have hn : (radial (x z) : ℂ) ≠ 0 := by exact_mod_cast (radial_pos hpos).ne'
  have hp : (((stripLi w (x z)).re : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast ((stripLi_real_pos_mono w).1 _ hpos).ne'
  simp only [upperRecip, if_neg (show z ≠ 1 from hz.2), realBase, realNorm,
    ofReal_pow, ofReal_inv, ofReal_div, ← mul_pow]
  change (_ * _ : ℂ) ^ ell = (z ^ w.length / _) ^ ell
  congr 1
  rw [hreal, inv_div]
  simp only [ofReal_re]
  field_simp
  rfl

theorem upperRecip_cont (k : ℕ) (ks : List ℕ) {ell : ℕ} (hell : 0 < ell) {R : ℝ}
    (hN : ∀ z ∈ upperBand R, z ≠ 1 → stripLi (k :: ks) (upperLog z) ≠ 0) :
    ContinuousOn (upperRecip k ks ell) (upperBand R) := by
  intro z hz
  by_cases h1 : z = 1
  · subst z
    rw [← continuousWithinAt_sdiff_self]
    change Tendsto _ _ (𝓝 (upperRecip k ks ell 1))
    have hval : upperRecip k ks ell 1 = (baseLimit k ks ell : ℂ) := by simp [upperRecip]
    rw [hval]
    exact upperRecip_limit k ks hell R
  · have hlog : ContinuousWithinAt upperLog (upperBand R) z :=
      (continuousWithinAt_upperLog h1).mono (fun _ h ↦ h.1.2)
    have hS := (strip_hasDerivAt (k :: ks) (upperLog_mem hz.1.2)).continuousAt
    have hh := hS.comp_continuousWithinAt (f := upperLog) hlog
    have hc := ((((continuous_id (X := ℂ)).pow (k :: ks).length).continuousWithinAt
      |>.div hh (hN z hz h1)).pow ell)
    apply hc.congr_of_eventuallyEq ?_ (by simp [upperRecip, h1])
    filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds (show z ∈ {1}ᶜ from h1))] with u hu
    simp [upperRecip, show u ≠ 1 from hu, Function.comp_def]

theorem upperRecip_real (k : ℕ) (ks : List ℕ) (ell : ℕ) {x : ℝ} (hx : x ≤ 1) :
    (upperRecip k ks ell x).im = 0 := by
  rcases lt_or_eq_of_le hx with hx | rfl
  · have h1 : (x : ℂ) ≠ 1 := by exact_mod_cast hx.ne
    have hD : (x : ℂ) ∈ liDomain := Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [sub_re, sub_pos.mpr hx]))
    have he : upperLog (x : ℂ) = ((-Real.log (1 - x) : ℝ) : ℂ) := by
      rw [upperLog_eq hD, clogOne, ofReal_neg, ofReal_log (sub_nonneg.mpr hx.le), ofReal_sub, ofReal_one]
    rw [upperRecip, if_neg h1, he, ← ofReal_pow]
    have hf : stripLi (k :: ks) (-Real.log (1 - x) : ℝ) =
        ((stripLi (k :: ks) (-Real.log (1 - x) : ℝ)).re : ℂ) :=
      Complex.ext rfl (by simpa only [ofReal_neg, ofReal_im] using
        (stripLi_real (k :: ks) (-Real.log (1 - x))))
    rw [hf, ← ofReal_div, ← ofReal_pow, ofReal_im]
  · simp [upperRecip]

theorem exp_mem_upperBand {R : ℝ} {p : ℂ} (hle : Real.exp p.re ≤ R) (hy : p.im ∈ Icc 0 Real.pi) :
    p.exp ∈ upperBand R :=
  ⟨⟨mem_closedBall_zero_iff.mpr (by simpa only [norm_exp] using hle),
    show 0 ≤ p.exp.im from by
      rw [Complex.exp_im]
      exact mul_nonneg (Real.exp_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2)⟩,
    Complex.exp_ne_zero p⟩

theorem reciprocal_eventually_negative (k : ℕ) (ks : List ℕ) {ell : ℕ} (hell : 0 < ell) :
    ∀ᶠ n in atTop, PowerSeries.coeff n (qRecip (k :: ks) ell) < 0 := by
  obtain ⟨R, hR, hN, hD, hneg⟩ := upperRecip_region k ks hell
  let a : ℝ := -1
  let b := Real.log R
  have ha : a < 0 := by norm_num [a]
  have hb : 0 < b := Real.log_pos hR
  have hex : Real.exp b = R := Real.exp_log (zero_lt_one.trans hR)
  have hra : Real.exp a < 1 := Real.exp_lt_one_iff.mpr ha
  let f := coreRecip (k :: ks) ell
  let c (n : ℕ) : ℝ := ((PowerSeries.coeff n (qRecip (k :: ks) ell) : ℚ) : ℝ)
  let G := upperRecip k ks ell
  let F := G ∘ Complex.exp
  have ht : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (c n : ℂ))) 0 := by
    simpa [Taylor, scalarSeries, c, PowerSeries.coeff_map] using coreRecip_taylor k ks ell
  have hmap : MapsTo Complex.exp (polarRect a b) (upperBand R) := by
    intro z hz
    exact exp_mem_upperBand ((Real.exp_le_exp.mpr hz.1.2).trans_eq hex) hz.2
  have H := eventually_negative_of_polar ha hb ht
    ((coreRecip_disk _ _).mono (closedBall_subset_ball hra))
    (fun z hz ↦ coreRecip_conj k ks ell (hz.trans_lt hra)) F
    ((upperRecip_cont k ks hell hN).comp Complex.continuous_exp.continuousOn hmap)
    (by
      intro z hz
      have hz' : z ∈ polarRect a b := ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
      have hzpos : 0 < z.exp.im := by
        rw [Complex.exp_im]
        exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.2.1 hz.2.2)
      exact ((upperRecip_diff (hD _ (hmap hz') hzpos) (Complex.exp_ne_zero z)).comp z
        Complex.differentiable_exp.differentiableAt).differentiableWithinAt)
    (by
      intro y hy
      change G (row a y).exp = f (row a y).exp
      have h : (row a y).exp ∈ ball (0 : ℂ) 1 := by
        simpa [mem_ball_zero_iff, norm_exp] using hra
      exact upperRecip_eq_core (ball_mem_liDomain h) (Complex.exp_ne_zero _))
    (by
      intro x hx
      change (G (row x Real.pi).exp).im = 0
      rw [exp_row_pi]
      exact upperRecip_real k ks ell (by linarith [Real.exp_pos x]))
    (by
      intro x hx
      change (G (Complex.exp (x : ℂ))).im = 0
      rw [← ofReal_exp]
      exact upperRecip_real k ks ell (Real.exp_le_one_iff.mpr hx.2))
    (by
      intro x hx
      change (G (Complex.exp (x : ℂ))).im < 0
      rw [← ofReal_exp]
      exact hneg _ ⟨Real.one_lt_exp_iff.mpr hx.1, (Real.exp_le_exp.mpr hx.2).trans_eq hex⟩)
  exact H.mono fun n hn ↦ by
    change ((PowerSeries.coeff n (qRecip (k :: ks) ell) : ℚ) : ℝ) < 0 at hn
    exact_mod_cast hn

end
end CauchySigns

namespace CauchySigns
noncomputable section

def partialCoeffSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1), a i

theorem weighted_finite_limit (a : ℕ → ℝ) (n : ℕ) :
    Tendsto (fun t : ℝ ↦ ∑ i ∈ Finset.range n, a i * radial t ^ i) atTop
      (𝓝 (∑ i ∈ Finset.range n, a i)) := by
  simpa using tendsto_finsetSum (Finset.range n)
    (fun i _ ↦ (tendsto_const_nhds (x := a i)).mul (radial_tendsto.pow i))

/-- If the coefficients are eventually negative and the radial limit is zero, each
late partial sum is positive: keep the first omitted negative term in the comparison. -/
theorem prefix_pos_of_negative {a : ℕ → ℝ} {f : ℝ → ℝ}
    (ha : ∀ᶠ n in atTop, a n < 0)
    (hs : ∀ᶠ t : ℝ in atTop, HasSum (fun n ↦ a n * radial t ^ n) (f t))
    (hL : Tendsto f atTop (𝓝 0)) : ∀ᶠ n in atTop, 0 < partialCoeffSum a n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ha
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have h : 0 ≤ ∑ i ∈ Finset.range (n + 2), a i := by
    apply le_of_tendsto_of_tendsto hL (weighted_finite_limit a (n + 2))
    filter_upwards [hs, Ioi_mem_atTop (0 : ℝ)] with t ht hr
    let b (i : ℕ) := a i * radial t ^ i
    have he := ht.summable.sum_add_tsum_nat_add (n + 2)
    rw [ht.tsum_eq] at he
    have htn : (∑' i, b (i + (n + 2))) ≤ 0 := tsum_nonpos fun i ↦
      mul_nonpos_of_nonpos_of_nonneg (hN _ (by omega)).le (pow_nonneg (radial_pos hr).le _)
    change _ + (∑' i, b (i + (n + 2))) = _ at he
    linarith
  rw [show n + 2 = (n + 1) + 1 from rfl, Finset.sum_range_succ] at h
  change 0 ≤ partialCoeffSum a n + a (n + 1) at h
  linarith [hN (n + 1) (by omega)]

/-- Once the coefficients are positive, a positive radial lower bound implies
eventual strict positivity of their prefixes. Otherwise the late prefixes are
bounded above by zero; summability and Abel's theorem contradict that bound. -/
theorem prefix_pos_of_positive {a : ℕ → ℝ} {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (hs : ∀ᶠ t : ℝ in atTop, HasSum (fun n ↦ a n * radial t ^ n) (f t))
    (hg : ∀ᶠ t in atTop, δ ≤ f t) : ∀ᶠ n in atTop, 0 < partialCoeffSum a n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ha
  by_contra hbad
  have hprefix (n : ℕ) (hn : N ≤ n) : partialCoeffSum a n ≤ 0 := by
    apply le_of_not_gt
    intro hp
    apply hbad
    refine eventually_atTop.mpr ⟨n, fun m hm ↦ hp.trans_le ?_⟩
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    intro i _ hi
    exact (hN i (by simp only [Finset.mem_range, not_lt] at hi; omega)).le
  have hbound (m : ℕ) : (∑ i ∈ Finset.range (N + m), a i) ≤ 0 := by
    cases m with
    | zero =>
      have he := hprefix N le_rfl
      rw [partialCoeffSum, Finset.sum_range_succ] at he
      simpa using (show (∑ i ∈ Finset.range N, a i) ≤ 0 by linarith [hN N le_rfl])
    | succ m =>
      have he := hprefix (N + m) (by omega)
      simpa only [partialCoeffSum, Nat.add_succ] using he
  have hsv : Summable (fun n ↦ a (n + N)) := by
    refine summable_of_sum_range_le (c := -(∑ i ∈ Finset.range N, a i))
      (fun n ↦ (hN _ (by omega)).le) fun m ↦ ?_
    have h := hbound m
    rw [Finset.sum_range_add] at h
    simp_rw [add_comm N] at h
    linarith
  have hsa : Summable a := (summable_nat_add_iff N).mp hsv
  have hts : (∑' i, a i) ≤ 0 := by
    apply le_of_tendsto hsa.hasSum.tendsto_sum_nat
    filter_upwards [Ici_mem_atTop N] with m hm
    have he := hbound (m - N)
    rwa [Nat.add_sub_of_le hm] at he
  have hlim := (Real.tendsto_tsum_powerSeries_nhdsWithin_lt hsa.hasSum.tendsto_sum_nat).comp radial_tendsto_left
  have hf : Tendsto f atTop (𝓝 (∑' i, a i)) :=
    hlim.congr' (hs.mono fun _ ht ↦ ht.tsum_eq)
  exact hδ.not_ge ((le_of_tendsto_of_tendsto tendsto_const_nhds hf hg).trans hts)

end
end CauchySigns

namespace CauchySigns
noncomputable section

def geom (K : Type*) [Semiring K] : PowerSeries K := PowerSeries.mk 1

theorem geom_inv_pow (K : Type*) [Field K] (j : ℕ) :
    (((1 - PowerSeries.X : PowerSeries K) ^ j)⁻¹) = geom K ^ j := by
  have h : (1 - PowerSeries.X : PowerSeries K) ^ j * geom K ^ j = 1 := by
    rw [← mul_pow, mul_comm, geom, PowerSeries.mk_one_mul_one_sub_eq_one, one_pow]
  have he : PowerSeries.constantCoeff ((1 - PowerSeries.X : PowerSeries K) ^ j) ≠ 0 := by simp
  calc
    _ = (((1 - PowerSeries.X : PowerSeries K) ^ j)⁻¹) *
        ((1 - PowerSeries.X) ^ j * geom K ^ j) := by rw [h, mul_one]
    _ = _ := by rw [← mul_assoc, PowerSeries.inv_mul_cancel _ he, one_mul]

theorem map_geom {K L : Type*} [Semiring K] [Semiring L] (i : K →+* L) :
    PowerSeries.map i (geom K) = geom L := by
  ext n
  simp [geom, PowerSeries.coeff_map]

theorem geom_pow_coeff (j n : ℕ) (hj : 0 < j) :
    PowerSeries.coeff n (geom ℂ ^ j) = (Nat.choose (n + j - 1) n : ℂ) := by
  cases j with
  | zero => exact (Nat.lt_irrefl _ hj).elim
  | succ j =>
    rw [geom, PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk,
      show n + (j + 1) - 1 = j + n by omega, Nat.choose_symm_add (a := j) (b := n)]

theorem evaluates_geom {z : ℂ} (hz : ‖z‖ < 1) :
    Evaluates (geom ℂ) z (1 - z)⁻¹ := by
  refine ⟨?_, ?_⟩
  · simpa [geom, norm_pow] using summable_geometric_of_lt_one (norm_nonneg z) hz
  · simpa [geom] using hasSum_geometric_of_norm_lt_one hz

theorem Evaluates.pow {S : PowerSeries ℂ} {z u : ℂ} (h : Evaluates S z u) (j : ℕ) :
    Evaluates (S ^ j) z (u ^ j) := by
  induction j with
  | zero => simpa using Evaluates.one z
  | succ j ih => simpa only [pow_succ] using ih.mul h

def adjSeries (k : ℕ) (ks : List ℕ) (ell j : ℕ) : PowerSeries ℂ :=
  geom ℂ ^ j * (PowerSeries.map (Rat.castHom ℂ) (qRecip (k :: ks) ell) -
    PowerSeries.C (baseLimit k ks ell : ℂ))

def adjCoeff (k : ℕ) (ks : List ℕ) (ell j n : ℕ) : ℝ :=
  (PowerSeries.coeff n (adjSeries k ks ell j)).re

def adjValue (k : ℕ) (ks : List ℕ) (ell j : ℕ) (t : ℝ) : ℝ :=
  (realBase (k :: ks) ell t - baseLimit k ks ell) / (1 - radial t) ^ j

theorem adj_hassum (k : ℕ) (ks : List ℕ) (ell j : ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n ↦ adjCoeff k ks ell j n * radial t ^ n) (adjValue k ks ell j t) := by
  have hz : ‖(radial t : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg (radial_pos ht).le] using radial_lt_one t
  have h := (coreRecip_taylor k ks ell).evaluates_of_disk hz (coreRecip_disk _ _)
  have he : coreRecip (k :: ks) ell (radial t : ℂ) = (realBase (k :: ks) ell t : ℂ) := by
    rw [coreRecip, normCore_radial _ ht, realBase, ofReal_pow, ofReal_inv]
  rw [he] at h
  have h' := ((evaluates_geom hz).pow j).mul (h.sub (Evaluates.const (baseLimit k ks ell) (radial t)))
  have hv : ((1 - (radial t : ℂ))⁻¹) ^ j *
      ((realBase (k :: ks) ell t : ℂ) - (baseLimit k ks ell : ℂ)) = (adjValue k ks ell j t : ℂ) := by
    rw [adjValue, ofReal_div, ofReal_pow, ofReal_sub, ofReal_sub, ofReal_one, div_eq_mul_inv, inv_pow, mul_comm]
  rw [hv] at h'
  simpa only [Complex.reCLM_apply, ← ofReal_pow, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
    adjCoeff, adjSeries] using Complex.reCLM.hasSum h'.2

theorem adj_coeff_eq (k : ℕ) (ks : List ℕ) (ell j n : ℕ) :
    adjCoeff k ks ell j n =
      (cauchyCoeff j (trueWeights (k :: ks)) ell n : ℝ) -
        baseLimit k ks ell * (PowerSeries.coeff n (geom ℂ ^ j)).re := by
  have hm : PowerSeries.map (Rat.castHom ℂ)
      ((((1 - PowerSeries.X : PowerSeries ℚ) ^ j)⁻¹) * qRecip (k :: ks) ell) =
      geom ℂ ^ j * PowerSeries.map (Rat.castHom ℂ) (qRecip (k :: ks) ell) := by
    rw [geom_inv_pow, map_mul, map_pow, map_geom]
  rw [adjCoeff, adjSeries, mul_sub, ← hm,
    mul_comm (geom ℂ ^ j) (PowerSeries.C _), map_sub, PowerSeries.coeff_map, PowerSeries.coeff_C_mul,
    Complex.sub_re, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  change (↑(cauchyCoeff j (trueWeights (k :: ks)) ell n) : ℂ).re - _ = _
  rw [Complex.ratCast_re]

theorem cauchy_zero_eq (w : List ℕ) (ell n : ℕ) :
    cauchyCoeff 0 (trueWeights w) ell n = PowerSeries.coeff n (qRecip w ell) := by
  unfold cauchyCoeff qRecip
  rw [geom_inv_pow, pow_zero, one_mul]

theorem adj_prefix (k : ℕ) (ks : List ℕ) (ell j : ℕ) :
    adjCoeff k ks ell (j + 1) = partialCoeffSum (adjCoeff k ks ell j) := by
  funext n
  have he : adjSeries k ks ell (j + 1) = adjSeries k ks ell j * geom ℂ := by
    simp only [adjSeries, pow_succ]
    ring
  rw [adjCoeff, he, PowerSeries.coeff_mul, partialCoeffSum]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y ↦ PowerSeries.coeff x (adjSeries k ks ell j) * PowerSeries.coeff y (geom ℂ))]
  simp only [geom, PowerSeries.coeff_mk, Pi.one_apply, mul_one, adjCoeff]
  exact map_sum Complex.reAddGroupHom _ _

theorem adj_eventually_pos (k : ℕ) (ks : List ℕ) {ell : ℕ} (hell : 0 < ell) (j : ℕ) (hj : 0 < j) :
    ∀ᶠ n in atTop, 0 < adjCoeff k ks ell j n := by
  obtain ⟨δ, hδ, hgap⟩ := realBase_gap k ks hell
  have hs (i : ℕ) : ∀ᶠ t : ℝ in atTop,
      HasSum (fun n ↦ adjCoeff k ks ell i n * radial t ^ n) (adjValue k ks ell i t) := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht using adj_hassum k ks ell i ht
  have hlow (i : ℕ) (hi : 0 < i) : ∀ᶠ t in atTop, δ ≤ adjValue k ks ell i t := by
    filter_upwards [hgap, Ioi_mem_atTop (0 : ℝ)] with t ht htp
    have hp : 0 < 1 - radial t := sub_pos.mpr (radial_lt_one t)
    have hp1 : 1 - radial t ≤ 1 := by linarith [radial_pos htp]
    have he : (1 - radial t) ^ i ≤ 1 - radial t := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      rw [pow_succ]
      exact mul_le_of_le_one_left hp.le (pow_le_one₀ hp.le hp1)
    exact (le_div_iff₀ (pow_pos hp _)).mpr ((mul_le_mul_of_nonneg_left he hδ.le).trans ht)
  have hneg : ∀ᶠ n in atTop, adjCoeff k ks ell 0 n < 0 := by
    filter_upwards [reciprocal_eventually_negative k ks hell, Ioi_mem_atTop (0 : ℕ)] with n hn hnp
    rw [adj_coeff_eq, cauchy_zero_eq, pow_zero, PowerSeries.coeff_one, if_neg hnp.ne',
      Complex.zero_re, mul_zero, sub_zero]
    exact_mod_cast hn
  have hL : Tendsto (adjValue k ks ell 0) atTop (𝓝 0) := by
    change Tendsto (fun t ↦
      (realBase (k :: ks) ell t - baseLimit k ks ell) / (1 - radial t) ^ 0) atTop (𝓝 0)
    simpa using (realBase_tendsto k ks hell).sub_const (baseLimit k ks ell)
  cases j with
  | zero => exact (Nat.lt_irrefl _ hj).elim
  | succ j =>
    induction j with
    | zero => rw [adj_prefix]; exact prefix_pos_of_negative hneg (hs 0) hL
    | succ j ih =>
      rw [adj_prefix]
      exact prefix_pos_of_positive hδ (ih (by omega)) (hs _) (hlow _ (by omega))

theorem cauchy_eventually_greater (k : ℕ) (ks : List ℕ) {ell j : ℕ} (hell : 0 < ell) (hj : 0 < j) :
    ∀ᶠ n in atTop, (Nat.choose (n + j - 1) n : ℝ) * baseLimit k ks ell <
      (cauchyCoeff j (trueWeights (k :: ks)) ell n : ℝ) := by
  filter_upwards [adj_eventually_pos k ks hell j hj] with n hn
  rw [adj_coeff_eq, geom_pow_coeff _ _ hj, Complex.natCast_re, mul_comm] at hn
  exact sub_pos.mp hn

end
end CauchySigns

namespace CauchySigns

theorem trueWeights_lower (ks : List ℕ) (h : ∀ k ∈ ks, 0 < k) :
    trueWeights (ks.map (· - 1)) = ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have hk := h k (by simp)
    have hs := ih (fun x hx ↦ h x (by simp [hx]))
    simp only [trueWeights, List.map_cons, Nat.sub_add_cancel hk]
    exact congrArg (List.cons k) hs

end CauchySigns

open CauchySigns

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_11072.main := by
  intro k ks j ell hk hks hj hell
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let ws := ks.map (· - 1)
  have hw : trueWeights (k :: ws) = (k + 1) :: ks :=
    congrArg (List.cons (k + 1)) (trueWeights_lower ks hks)
  have hneg := reciprocal_eventually_negative k ws hell
  have hbound := cauchy_eventually_greater k ws hell hj
  constructor
  · apply eventually_atTop.mp
    filter_upwards [hneg, hbound] with n hn hb
    have h0 := cauchy_zero_eq (k :: ws) ell n
    rw [hw] at h0 hb
    have hb' := (mul_nonneg (Nat.cast_nonneg _) (baseLimit_nonneg k ws ell)).trans_lt hb
    exact ⟨h0.symm ▸ hn, Rat.cast_pos.mp hb'⟩
  · intro hadm
    have hk' : k ≠ 0 := by omega
    apply eventually_atTop.mp
    filter_upwards [hbound] with n hn
    simpa [baseLimit, hk', zeta, hw, div_eq_mul_inv, inv_pow] using hn
