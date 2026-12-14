/-
SPDX-License-Identifier: Apache-2.0
Formal statement by yizhizhangxiu (upstream commit 75ac2ab5e15f334c19e7cc081d8c32d869f8d1e3).
Proof from @shubhamphal (PR #224891, commit 1b37b83e059055b02e265a0b9622d2912cda98ce).
Source: https://github.com/lefttosolve2/open-math-agents/blob/1b37b83e059055b02e265a0b9622d2912cda98ce/proofs/mo-322751.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_322751
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open scoped BigOperators Classical Topology

namespace Mo322751

open Complex Filter Metric Set
open OMA.S_mo_322751

/-! ### Section 1: Basic disk, Klein–Poincaré, reflection, and vertex rotation identities -/

def rdot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im
def rcross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re
def kmet (x u v : ℂ) : ℝ :=
  (1 - Complex.normSq x) * rdot u v + rdot x u * rdot x v

lemma pentagon_left (P : Pentagon) (i j : Fin 5) (h1 : j ≠ i) (h2 : j ≠ i + 1) :
    0 < rcross (P.vertex (i + 1) - P.vertex i) (P.vertex j - P.vertex i) :=
  P.left_of_side i j h1 h2

lemma pentagon_angle (P : Pentagon) (i : Fin 5) :
    2 * kmet (P.vertex i) (P.vertex (i - 1) - P.vertex i) (P.vertex (i + 1) - P.vertex i) =
      Real.sqrt (kmet (P.vertex i) (P.vertex (i - 1) - P.vertex i)
          (P.vertex (i - 1) - P.vertex i)) *
        Real.sqrt (kmet (P.vertex i) (P.vertex (i + 1) - P.vertex i)
          (P.vertex (i + 1) - P.vertex i)) :=
  P.angle i

lemma disk_eq_ball : (disk : Set ℂ) = Metric.ball 0 1 := by
  ext z; simp [disk, Metric.mem_ball]

lemma isOpen_disk : IsOpen disk := disk_eq_ball ▸ Metric.isOpen_ball

lemma isPreconnected_disk : IsPreconnected disk :=
  disk_eq_ball ▸ (convex_ball (0 : ℂ) 1).isPreconnected

lemma convex_disk : Convex ℝ disk := disk_eq_ball ▸ convex_ball (0 : ℂ) 1

lemma mem_disk_iff_normSq {z : ℂ} : z ∈ disk ↔ Complex.normSq z < 1 := by
  change ‖z‖ < 1 ↔ Complex.normSq z < 1
  rw [Complex.normSq_eq_norm_sq]
  constructor <;> intro h <;> nlinarith [norm_nonneg z]

lemma star_mem_disk {z : ℂ} (hz : z ∈ disk) : star z ∈ disk := by
  simpa [disk] using hz

lemma tau_re : tau.re = -1 / 2 := by
  rw [tau, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.ofReal_re, Complex.ofReal_im, mul_one]
  have h : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]; ring

lemma tau_im : tau.im = Real.sqrt 3 / 2 := by
  rw [tau, Complex.exp_mul_I]
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, add_zero, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.ofReal_re, Complex.ofReal_im, mul_one]
  have h : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]; ring

lemma tau_cubed : tau ^ 3 = 1 := by
  rw [tau, ← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
      (2 * Real.pi : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

lemma tau_ne_one : tau ≠ 1 := by
  intro h
  have := congr_arg Complex.re h
  rw [tau_re, Complex.one_re] at this
  norm_num at this

lemma tau_sq_add_tau_add_one : tau ^ 2 + tau + 1 = 0 := by
  have h : (tau - 1) * (tau ^ 2 + tau + 1) = 0 := by
    calc (tau - 1) * (tau ^ 2 + tau + 1) = tau ^ 3 - 1 := by ring
      _ = 0 := by rw [tau_cubed, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr tau_ne_one)

lemma star_tau_eq_sq : star tau = tau ^ 2 := by
  apply Complex.ext
  · have hr := tau_re; have hi := tau_im
    simp only [Complex.star_def, Complex.conj_re, sq, Complex.mul_re, hr, hi]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · have hr := tau_re; have hi := tau_im
    simp only [Complex.star_def, Complex.conj_im, sq, Complex.mul_im, hr, hi]
    ring

lemma star_tau_eq : star tau = -1 - tau := by
  rw [star_tau_eq_sq]
  linear_combination tau_sq_add_tau_add_one

lemma norm_tau : ‖tau‖ = 1 := by
  rw [tau, Complex.norm_exp_ofReal_mul_I]

lemma tau_ne_zero : tau ≠ 0 := by
  intro h; have := norm_tau; simp [h] at this

lemma one_sub_tau_ne_zero : 1 - tau ≠ 0 := sub_ne_zero.mpr tau_ne_one.symm

lemma im_zero_iff_eq_star {z : ℂ} : z.im = 0 ↔ z = star z := by
  simp only [Complex.ext_iff, Complex.star_def, Complex.conj_re, Complex.conj_im, true_and]
  constructor <;> intro h <;> linarith

lemma tau_mul_im_zero {z : ℂ} (h : (tau * z).im = 0) : z = tau * star z := by
  have h1 : tau * z = star (tau * z) := im_zero_iff_eq_star.mp h
  rw [star_mul, star_tau_eq_sq] at h1
  exact mul_left_cancel₀ tau_ne_zero (by rw [h1]; ring)

lemma star_tau_mul_im_zero {z : ℂ} (h : (star tau * z).im = 0) : z = star tau * star z := by
  have h1 : star tau * z = star (star tau * z) := im_zero_iff_eq_star.mp h
  rw [star_mul, star_star, star_tau_eq_sq] at h1
  calc z = 1 * z := (one_mul z).symm
    _ = tau ^ 3 * z := by rw [tau_cubed]
    _ = tau * (tau ^ 2 * z) := by ring
    _ = tau * (star z * tau) := by rw [h1]
    _ = tau ^ 2 * star z := by ring
    _ = star tau * star z := by rw [star_tau_eq_sq]

/-! #### Klein–Poincaré bijection -/

noncomputable def klein (w : ℂ) : ℂ :=
  2 * w / ((1 + Complex.normSq w : ℝ) : ℂ)

lemma poincare_mem_disk {z : ℂ} (hz : z ∈ disk) : poincare z ∈ disk := by
  rw [mem_disk_iff_normSq] at hz ⊢
  have hs : 0 < Real.sqrt (1 - Complex.normSq z) := Real.sqrt_pos.mpr (by linarith)
  have hd : 0 < 1 + Real.sqrt (1 - Complex.normSq z) := by linarith
  rw [poincare, map_div₀, Complex.normSq_ofReal, div_lt_one (by positivity)]
  have hsq : Real.sqrt (1 - Complex.normSq z) ^ 2 = 1 - Complex.normSq z :=
    Real.sq_sqrt (by linarith)
  nlinarith

lemma norm_poincare_le {z : ℂ} : ‖poincare z‖ ≤ ‖z‖ := by
  rw [poincare, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith [Real.sqrt_nonneg (1 - Complex.normSq z)])]
  exact div_le_self (norm_nonneg z) (by linarith [Real.sqrt_nonneg (1 - Complex.normSq z)])

lemma klein_mem_disk {w : ℂ} (hw : w ∈ disk) : klein w ∈ disk := by
  rw [mem_disk_iff_normSq] at hw ⊢
  have hd : 0 < 1 + Complex.normSq w := by linarith [Complex.normSq_nonneg w]
  rw [klein, map_div₀, map_mul, show Complex.normSq (2 : ℂ) = 4 by norm_num,
    Complex.normSq_ofReal, div_lt_one (by positivity)]
  nlinarith [sq_nonneg (1 - Complex.normSq w)]

lemma one_add_normSq_poincare {z : ℂ} (hz : z ∈ disk) :
    1 + Complex.normSq (poincare z) = 2 / (1 + Real.sqrt (1 - Complex.normSq z)) := by
  rw [mem_disk_iff_normSq] at hz
  set s := Real.sqrt (1 - Complex.normSq z)
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hsq : s ^ 2 = 1 - Complex.normSq z := Real.sq_sqrt (by linarith)
  have hd : 1 + s ≠ 0 := by linarith
  rw [poincare, map_div₀, Complex.normSq_ofReal]
  field_simp
  nlinarith

lemma klein_poincare {z : ℂ} (hz : z ∈ disk) : klein (poincare z) = z := by
  rw [klein, one_add_normSq_poincare hz, poincare]
  have hs : 0 ≤ Real.sqrt (1 - Complex.normSq z) := Real.sqrt_nonneg _
  have hd : ((1 + Real.sqrt (1 - Complex.normSq z) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith)
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
  field_simp [hd]

lemma poincare_klein {w : ℂ} (hw : w ∈ disk) : poincare (klein w) = w := by
  rw [mem_disk_iff_normSq] at hw
  have hnn : 0 ≤ Complex.normSq w := Complex.normSq_nonneg w
  have hd : 0 < 1 + Complex.normSq w := by linarith
  have h1 : 1 - Complex.normSq (klein w) =
      ((1 - Complex.normSq w) / (1 + Complex.normSq w)) ^ 2 := by
    rw [klein, map_div₀, map_mul, show Complex.normSq (2 : ℂ) = 4 by norm_num,
      Complex.normSq_ofReal]
    field_simp
    ring
  have h2 : Real.sqrt (1 - Complex.normSq (klein w)) =
      (1 - Complex.normSq w) / (1 + Complex.normSq w) := by
    rw [h1, Real.sqrt_sq (div_nonneg (by linarith) hd.le)]
  have h3 : 1 + Real.sqrt (1 - Complex.normSq (klein w)) = 2 / (1 + Complex.normSq w) := by
    rw [h2]; field_simp; ring
  rw [poincare, h3, klein]
  have hdc : ((1 + Complex.normSq w : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
  field_simp [hdc]

/-! #### General anti-Möbius geodesic reflections -/

noncomputable def gphi (n : ℂ) (c : ℝ) (ζ : ℂ) : ℂ :=
  (n * ζ - (c : ℂ)) / ((c : ℂ) * ζ - star n)

noncomputable def grefl (n : ℂ) (c : ℝ) (w : ℂ) : ℂ :=
  gphi n c (star w)

lemma gphi_denom_ne {n : ℂ} {c : ℝ} (hΔ : c ^ 2 < Complex.normSq n)
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) : (c : ℂ) * ζ - star n ≠ 0 := by
  intro heq
  have h1 : ‖(c : ℂ) * ζ‖ = ‖star n‖ := by rw [sub_eq_zero.mp heq]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star] at h1
  have h2 : |c| * ‖ζ‖ ≤ |c| := mul_le_of_le_one_right (abs_nonneg c) hζ
  have h3 : ‖n‖ ^ 2 ≤ c ^ 2 := by
    have : ‖n‖ ≤ |c| := by linarith
    nlinarith [norm_nonneg n, sq_abs c]
  rw [Complex.normSq_eq_norm_sq] at hΔ
  linarith

lemma gphi_normSq_diff (n : ℂ) (c : ℝ) (ζ : ℂ) :
    Complex.normSq ((c : ℂ) * ζ - star n) - Complex.normSq (n * ζ - (c : ℂ)) =
      (Complex.normSq n - c ^ 2) * (1 - Complex.normSq ζ) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

lemma gphi_mem_disk {n : ℂ} {c : ℝ} (hΔ : c ^ 2 < Complex.normSq n)
    {ζ : ℂ} (hζ : ζ ∈ disk) : gphi n c ζ ∈ disk := by
  have hle : ‖ζ‖ ≤ 1 := le_of_lt hζ
  have hne := gphi_denom_ne hΔ hle
  rw [mem_disk_iff_normSq] at hζ ⊢
  have hpos : 0 < Complex.normSq ((c : ℂ) * ζ - star n) := Complex.normSq_pos.mpr hne
  rw [gphi, map_div₀, div_lt_one hpos]
  have := gphi_normSq_diff n c ζ
  nlinarith

lemma grefl_mem_disk {n : ℂ} {c : ℝ} (hΔ : c ^ 2 < Complex.normSq n)
    {w : ℂ} (hw : w ∈ disk) : grefl n c w ∈ disk :=
  gphi_mem_disk hΔ (star_mem_disk hw)

lemma grefl_involutive {n : ℂ} {c : ℝ} (hΔ : c ^ 2 < Complex.normSq n)
    {w : ℂ} (hw : w ∈ disk) : grefl n c (grefl n c w) = w := by
  have h1 := gphi_denom_ne hΔ (le_of_lt (star_mem_disk hw))
  have h1s : (c : ℂ) * w - n ≠ 0 := by
    intro h0; apply h1
    have := congr_arg star h0
    simp only [star_sub, star_mul, Complex.star_def, Complex.conj_ofReal, star_zero] at this
    rw [Complex.star_def]; linear_combination this
  have hst : star (grefl n c w) = (star n * w - (c : ℂ)) / ((c : ℂ) * w - n) := by
    simp only [grefl, gphi, star_div₀, star_sub, star_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_conj]; ring
  have h2 : (c : ℂ) * ((star n * w - (c : ℂ)) / ((c : ℂ) * w - n)) - star n ≠ 0 := by
    rw [← hst]; exact gphi_denom_ne hΔ (le_of_lt (star_mem_disk (grefl_mem_disk hΔ hw)))
  change gphi n c (star (grefl n c w)) = w
  rw [hst, gphi, div_eq_iff h2]
  have ha : n * ((star n * w - (c : ℂ)) / ((c : ℂ) * w - n)) - (c : ℂ) =
      (n * (star n * w - (c : ℂ)) - (c : ℂ) * ((c : ℂ) * w - n)) / ((c : ℂ) * w - n) := by
    rw [mul_div_assoc', div_sub' h1s]; congr 1; ring
  have hb : (c : ℂ) * ((star n * w - (c : ℂ)) / ((c : ℂ) * w - n)) - star n =
      ((c : ℂ) * (star n * w - (c : ℂ)) - star n * ((c : ℂ) * w - n)) / ((c : ℂ) * w - n) := by
    rw [mul_div_assoc', div_sub' h1s]; congr 1; ring
  rw [ha, hb, mul_div_assoc']; congr 1; ring

lemma hasDerivAt_gphi {n : ℂ} {c : ℝ} (hΔ : c ^ 2 < Complex.normSq n)
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    HasDerivAt (gphi n c)
      (-((Complex.normSq n - c ^ 2 : ℝ) : ℂ) / ((c : ℂ) * ζ - star n) ^ 2) ζ := by
  have hne := gphi_denom_ne hΔ hζ
  have hn : HasDerivAt (fun z => n * z - (c : ℂ)) n ζ := by
    simpa using ((hasDerivAt_id ζ).const_mul n).sub_const (c : ℂ)
  have hd : HasDerivAt (fun z => (c : ℂ) * z - star n) (c : ℂ) ζ := by
    simpa using ((hasDerivAt_id ζ).const_mul (c : ℂ)).sub_const (star n)
  have hq := hn.div hd hne
  have heq : (n * ((c : ℂ) * ζ - star n) - (n * ζ - (c : ℂ)) * (c : ℂ)) /
      ((c : ℂ) * ζ - star n) ^ 2 =
      -((Complex.normSq n - c ^ 2 : ℝ) : ℂ) / ((c : ℂ) * ζ - star n) ^ 2 := by
    congr 1
    have hns : n * star n = ((Complex.normSq n : ℝ) : ℂ) := Complex.mul_conj n
    calc n * ((c : ℂ) * ζ - star n) - (n * ζ - (c : ℂ)) * (c : ℂ)
        = -(n * star n) + (c : ℂ) ^ 2 := by ring
      _ = -((Complex.normSq n - c ^ 2 : ℝ) : ℂ) := by rw [hns]; push_cast; ring
  rwa [heq] at hq

def sideFn (n : ℂ) (c : ℝ) (w : ℂ) : ℝ :=
  2 * rdot n w - c * (1 + Complex.normSq w)

lemma grefl_fixed_of_sideFn {n : ℂ} {c : ℝ} (hΔ : c ^ 2 < Complex.normSq n)
    {w : ℂ} (hw : w ∈ disk) (hfn : sideFn n c w = 0) : grefl n c w = w := by
  have hne := gphi_denom_ne hΔ (le_of_lt (star_mem_disk hw))
  rw [grefl, gphi, div_eq_iff hne]
  rw [sideFn] at hfn
  apply Complex.ext <;>
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im] <;>
    simp only [rdot, Complex.normSq_apply] at hfn <;> linarith

/-! #### Side normals and constants for a Pentagon -/

def sideN (P : Pentagon) (j : Fin 5) : ℂ :=
  Complex.I * (P.vertex (j + 1) - P.vertex j)

def sideC (P : Pentagon) (j : Fin 5) : ℝ :=
  rdot (sideN P j) (P.vertex j)

lemma rdot_I_mul (u v : ℂ) : rdot (Complex.I * u) v = rcross u v := by
  simp only [rdot, rcross, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring

lemma sideN_ne_zero (P : Pentagon) (j : Fin 5) : sideN P j ≠ 0 := by
  intro h
  have h1 : j + 2 ≠ j := by intro e; have := congr_arg Fin.val (add_eq_left.mp e); norm_num at this
  have h2 : j + 2 ≠ j + 1 := by intro e; have := congr_arg Fin.val (add_left_cancel (a := j) e); norm_num at this
  have hlt := pentagon_left P j (j + 2) h1 h2
  rw [← rdot_I_mul, ← sideN, h] at hlt
  simp [rdot] at hlt

lemma rdot_sq_le (u v : ℂ) : rdot u v ^ 2 ≤ Complex.normSq u * Complex.normSq v := by
  simp only [rdot, Complex.normSq_apply]
  nlinarith [sq_nonneg (u.re * v.im - u.im * v.re)]

lemma sideC_sq_lt (P : Pentagon) (j : Fin 5) :
    sideC P j ^ 2 < Complex.normSq (sideN P j) := by
  have hns : 0 < Complex.normSq (sideN P j) := Complex.normSq_pos.mpr (sideN_ne_zero P j)
  have hv : Complex.normSq (P.vertex j) < 1 := mem_disk_iff_normSq.mp (P.vertex_mem j)
  have hcs := rdot_sq_le (sideN P j) (P.vertex j)
  rw [sideC]
  nlinarith

lemma sideFn_poincare (n : ℂ) (c : ℝ) {z : ℂ} (hz : z ∈ disk) :
    sideFn n c (poincare z) =
      (1 + Complex.normSq (poincare z)) * (rdot n z - c) := by
  have h1 : z = klein (poincare z) := (klein_poincare hz).symm
  set w := poincare z
  have hd : 1 + Complex.normSq w ≠ 0 := by linarith [Complex.normSq_nonneg w]
  have hdot : rdot n (klein w) = 2 * rdot n w / (1 + Complex.normSq w) := by
    simp only [klein, rdot, div_ofReal_re, div_ofReal_im, Complex.mul_re, Complex.mul_im]
    norm_num; ring
  rw [h1, hdot, sideFn]
  field_simp

lemma sideFn_eq_zero_of_mem_side (P : Pentagon) (j : Fin 5) {w : ℂ} (hw : w ∈ P.side j) :
    w ∈ disk ∧ sideFn (sideN P j) (sideC P j) w = 0 := by
  rcases hw with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  set z := ((1 - t : ℝ) : ℂ) * P.vertex j + (t : ℂ) * P.vertex (j + 1)
  have hz : z ∈ disk := by
    have := convex_disk (P.vertex_mem j) (P.vertex_mem (j + 1))
      (sub_nonneg.mpr ht1) ht0 (by ring)
    simpa [z, Complex.real_smul] using this
  refine ⟨poincare_mem_disk hz, ?_⟩
  rw [sideFn_poincare _ _ hz]
  have hlin : rdot (sideN P j) z = sideC P j := by
    have h0 : rdot (sideN P j) (P.vertex (j + 1) - P.vertex j) = 0 := by
      rw [sideN, rdot_I_mul]; simp only [rcross]; ring
    have hdiff : rdot (sideN P j) z - sideC P j =
        t * rdot (sideN P j) (P.vertex (j + 1) - P.vertex j) := by
      simp only [z, sideC, rdot, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
      ring
    rw [h0, mul_zero] at hdiff
    linarith
  simp [hlin]

lemma grefl_side_fixed (P : Pentagon) (j : Fin 5) {w : ℂ} (hw : w ∈ P.side j) :
    grefl (sideN P j) (sideC P j) w = w := by
  rcases sideFn_eq_zero_of_mem_side P j hw with ⟨hd, hfn⟩
  exact grefl_fixed_of_sideFn (sideC_sq_lt P j) hd hfn

/-! #### Disk automorphisms and exact vertex rotation by `tau` -/

noncomputable def mob (p ζ : ℂ) : ℂ :=
  (ζ + p) / (1 + star p * ζ)

noncomputable def mobInv (p w : ℂ) : ℂ :=
  (w - p) / (1 - star p * w)

lemma mob_denom_ne {p : ℂ} (hp : p ∈ disk) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    1 + star p * ζ ≠ 0 := by
  intro h
  have h1 : ‖star p * ζ‖ = 1 := by
    have : star p * ζ = -1 := eq_neg_of_add_eq_zero_right h
    rw [this, norm_neg, norm_one]
  rw [norm_mul, norm_star] at h1
  have hp' : ‖p‖ < 1 := hp
  nlinarith [norm_nonneg p, norm_nonneg ζ]

lemma mob_mem_disk {p ζ : ℂ} (hp : p ∈ disk) (hζ : ζ ∈ disk) : mob p ζ ∈ disk := by
  have hne := mob_denom_ne hp (le_of_lt hζ)
  rw [mem_disk_iff_normSq] at hp hζ ⊢
  rw [mob, map_div₀, div_lt_one (Complex.normSq_pos.mpr hne)]
  have hdiff : Complex.normSq (1 + star p * ζ) - Complex.normSq (ζ + p) =
      (1 - Complex.normSq p) * (1 - Complex.normSq ζ) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.one_re, Complex.one_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  nlinarith

lemma mobInv_eq_mob (p w : ℂ) : mobInv p w = mob (-p) w := by
  simp [mobInv, mob, sub_eq_add_neg]

lemma mobInv_mem_disk {p w : ℂ} (hp : p ∈ disk) (hw : w ∈ disk) : mobInv p w ∈ disk := by
  rw [mobInv_eq_mob]; exact mob_mem_disk (by simpa [disk] using hp) hw

lemma mob_mobInv {p w : ℂ} (hp : p ∈ disk) (hw : w ∈ disk) :
    mob p (mobInv p w) = w := by
  have h1 : 1 - star p * w ≠ 0 := by
    simpa [sub_eq_add_neg] using
      mob_denom_ne (show -p ∈ disk by simpa [disk] using hp) (le_of_lt hw)
  have h2 := mob_denom_ne hp (le_of_lt (mobInv_mem_disk hp hw))
  rw [mob, div_eq_iff h2]
  have ha : mobInv p w + p = (w - p + p * (1 - star p * w)) / (1 - star p * w) := by
    rw [mobInv, div_add' _ _ _ h1]
  have hb : 1 + star p * mobInv p w = (1 - star p * w + star p * (w - p)) / (1 - star p * w) := by
    rw [mobInv, mul_div_assoc', add_div' _ _ _ h1]; congr 1; ring
  rw [ha, hb, mul_div_assoc']; congr 1; ring

lemma mobInv_mob {p ζ : ℂ} (hp : p ∈ disk) (hζ : ζ ∈ disk) :
    mobInv p (mob p ζ) = ζ := by
  simpa [mobInv_eq_mob] using mob_mobInv (show -p ∈ disk by simpa [disk] using hp) hζ

lemma hasDerivAt_mob {p : ℂ} (hp : p ∈ disk) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    HasDerivAt (mob p) (((1 - Complex.normSq p : ℝ) : ℂ) / (1 + star p * ζ) ^ 2) ζ := by
  have hne := mob_denom_ne hp hζ
  have hn : HasDerivAt (fun z => z + p) 1 ζ := (hasDerivAt_id ζ).add_const p
  have hd : HasDerivAt (fun z => 1 + star p * z) (star p) ζ := by
    simpa using ((hasDerivAt_id ζ).const_mul (star p)).const_add 1
  have hq := hn.div hd hne
  have heq : ((1 : ℂ) * (1 + star p * ζ) - (ζ + p) * star p) / (1 + star p * ζ) ^ 2 =
      ((1 - Complex.normSq p : ℝ) : ℂ) / (1 + star p * ζ) ^ 2 := by
    congr 1
    have hns : p * star p = ((Complex.normSq p : ℝ) : ℂ) := Complex.mul_conj p
    calc (1 : ℂ) * (1 + star p * ζ) - (ζ + p) * star p = 1 - p * star p := by ring
      _ = ((1 - Complex.normSq p : ℝ) : ℂ) := by rw [hns]; push_cast; ring
  rwa [heq] at hq

/-- Composition of two anti-Möbius reflections is a rotation after centering at a fixed point. -/
lemma grefl_comp_eq_mob_rot {n₁ n₂ : ℂ} {c₁ c₂ : ℝ}
    (hΔ₁ : c₁ ^ 2 < Complex.normSq n₁) (hΔ₂ : c₂ ^ 2 < Complex.normSq n₂)
    {p : ℂ} (hp : p ∈ disk) (hfix₁ : grefl n₁ c₁ p = p) (hfix₂ : grefl n₂ c₂ p = p) :
    let Z := ((c₁ : ℂ) * p - n₁) * ((c₂ : ℂ) * star p - star n₂)
    ∀ ζ ∈ disk, grefl n₁ c₁ (grefl n₂ c₂ (mob p ζ)) = mob p ((Z / star Z) * ζ) := by
  intro Z ζ hζ
  set α : ℂ := n₁ * star n₂ - (c₁ : ℂ) * (c₂ : ℂ)
  set β : ℂ := (c₁ : ℂ) * n₂ - n₁ * (c₂ : ℂ)
  have hsb : star β = (c₁ : ℂ) * star n₂ - star n₁ * (c₂ : ℂ) := by
    simp only [β, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
  have hsa : star α = star n₁ * n₂ - (c₁ : ℂ) * (c₂ : ℂ) := by
    simp only [α, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj]; ring
  have hdet : Complex.normSq α - Complex.normSq β =
      (Complex.normSq n₁ - c₁ ^ 2) * (Complex.normSq n₂ - c₂ ^ 2) := by
    simp only [α, β, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hden_comp : ∀ w ∈ disk, star β * w + star α ≠ 0 := by
    intro w hw h0
    have h1 : ‖star β * w‖ = ‖star α‖ := by rw [eq_neg_of_add_eq_zero_right h0, norm_neg]
    rw [norm_mul, norm_star, norm_star] at h1
    have hw1 : ‖w‖ < 1 := hw
    have hle : ‖α‖ ≤ ‖β‖ := by nlinarith [norm_nonneg β, norm_nonneg w]
    have : Complex.normSq α ≤ Complex.normSq β := by
      simp only [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg α]
    nlinarith
  have hcomp : ∀ w ∈ disk, grefl n₁ c₁ (grefl n₂ c₂ w) = (α * w + β) / (star β * w + star α) := by
    intro w hw
    have hd2s : (c₂ : ℂ) * w - n₂ ≠ 0 := by
      intro h0; apply gphi_denom_ne hΔ₂ (le_of_lt (star_mem_disk hw))
      have := congr_arg star h0
      simp only [star_sub, star_mul, Complex.star_def, Complex.conj_ofReal, star_zero] at this
      rw [Complex.star_def]; linear_combination this
    have hst : star (grefl n₂ c₂ w) = (star n₂ * w - (c₂ : ℂ)) / ((c₂ : ℂ) * w - n₂) := by
      simp only [grefl, gphi, star_div₀, star_sub, star_mul, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_conj]; ring
    have hd1 : (c₁ : ℂ) * ((star n₂ * w - (c₂ : ℂ)) / ((c₂ : ℂ) * w - n₂)) - star n₁ ≠ 0 := by
      rw [← hst]; exact gphi_denom_ne hΔ₁ (le_of_lt (star_mem_disk (grefl_mem_disk hΔ₂ hw)))
    have hd3 := hden_comp w hw
    change gphi n₁ c₁ (star (grefl n₂ c₂ w)) = _
    rw [hst, gphi, div_eq_iff hd1, div_mul_eq_mul_div, eq_div_iff hd3]
    have ha : n₁ * ((star n₂ * w - (c₂ : ℂ)) / ((c₂ : ℂ) * w - n₂)) - (c₁ : ℂ) =
        (n₁ * (star n₂ * w - (c₂ : ℂ)) - (c₁ : ℂ) * ((c₂ : ℂ) * w - n₂)) /
          ((c₂ : ℂ) * w - n₂) := by rw [mul_div_assoc', div_sub' hd2s]; congr 1; ring
    have hb : (c₁ : ℂ) * ((star n₂ * w - (c₂ : ℂ)) / ((c₂ : ℂ) * w - n₂)) - star n₁ =
        ((c₁ : ℂ) * (star n₂ * w - (c₂ : ℂ)) - star n₁ * ((c₂ : ℂ) * w - n₂)) /
          ((c₂ : ℂ) * w - n₂) := by rw [mul_div_assoc', div_sub' hd2s]; congr 1; ring
    rw [ha, hb, div_mul_eq_mul_div, mul_div_assoc']; congr 1
    rw [hsb, hsa]; simp only [α, β]; ring
  set A : ℂ := α + star p * β - p * (star β + star p * star α)
  set B : ℂ := α * p + β - p * (star β * p + star α)
  have hB : B = 0 := by
    have hcp := hcomp p hp
    rw [hfix₂, hfix₁] at hcp
    have := (eq_div_iff (hden_comp p hp)).mp hcp
    simp only [B]; linear_combination -this
  have hsB : star B = 0 := by rw [hB, star_zero]
  have hf1 : n₁ * star p - (c₁ : ℂ) = p * ((c₁ : ℂ) * star p - star n₁) :=
    (div_eq_iff (gphi_denom_ne hΔ₁ (le_of_lt (star_mem_disk hp)))).mp hfix₁
  have hf1s : star n₁ * p - (c₁ : ℂ) = star p * ((c₁ : ℂ) * p - n₁) := by
    have := congr_arg star hf1
    simp only [star_sub, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj] at this
    simp only [Complex.star_def]; linear_combination this
  have hf2 : n₂ * star p - (c₂ : ℂ) = p * ((c₂ : ℂ) * star p - star n₂) :=
    (div_eq_iff (gphi_denom_ne hΔ₂ (le_of_lt (star_mem_disk hp)))).mp hfix₂
  have hp1_eq : (1 : ℂ) - p * star p = ((1 - Complex.normSq p : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]; push_cast; ring
  have hp1 : ((1 - Complex.normSq p : ℝ) : ℂ) ≠ 0 := by
    have : Complex.normSq p < 1 := mem_disk_iff_normSq.mp hp
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hAeq : A = ((1 - Complex.normSq p : ℝ) : ℂ) * Z := by
    rw [← hp1_eq]
    calc A = ((c₁ : ℂ) * p - n₁) * ((c₂ : ℂ) * star p - star n₂) -
            (star n₁ * p - (c₁ : ℂ)) * (n₂ * star p - (c₂ : ℂ)) := by
          simp only [A, hsb, hsa, α, β]; ring
      _ = (1 - p * star p) * Z := by rw [hf1s, hf2]; simp only [Z]; ring
  have hsAeq : star A = ((1 - Complex.normSq p : ℝ) : ℂ) * star Z := by
    rw [hAeq, star_mul, mul_comm]; exact congr_arg (· * star Z) (Complex.conj_ofReal _)
  have hZne : Z ≠ 0 := by
    have h1s : (c₁ : ℂ) * p - n₁ ≠ 0 := by
      intro h0; apply gphi_denom_ne hΔ₁ (le_of_lt (star_mem_disk hp))
      have := congr_arg star h0
      simp only [star_sub, star_mul, Complex.star_def, Complex.conj_ofReal, star_zero] at this
      rw [Complex.star_def]; linear_combination this
    exact mul_ne_zero h1s (gphi_denom_ne hΔ₂ (le_of_lt (star_mem_disk hp)))
  have hsAne : star A ≠ 0 := by rw [hsAeq]; exact mul_ne_zero hp1 (star_ne_zero.mpr hZne)
  have hratioA : A / star A = Z / star Z := by
    calc A / star A = (((1 - Complex.normSq p : ℝ) : ℂ) * Z) / (((1 - Complex.normSq p : ℝ) : ℂ) * star Z) := by rw [← hsAeq, ← hAeq]
      _ = Z / star Z := mul_div_mul_left _ _ hp1
  suffices hinv : mobInv p (grefl n₁ c₁ (grefl n₂ c₂ (mob p ζ))) = (A / star A) * ζ by
    rw [← hratioA, ← hinv,
      mob_mobInv hp (grefl_mem_disk hΔ₁ (grefl_mem_disk hΔ₂ (mob_mem_disk hp hζ)))]
  have hw := mob_mem_disk hp hζ
  have hd_mob := mob_denom_ne hp (le_of_lt hζ)
  have hd_c := hden_comp (mob p ζ) hw
  set N := α * (ζ + p) + β * (1 + star p * ζ)
  set D := star β * (ζ + p) + star α * (1 + star p * ζ)
  have hD_eq : star β * mob p ζ + star α = D / (1 + star p * ζ) := by
    rw [mob, mul_div_assoc', div_add' _ _ _ hd_mob]
  have hN_eq : α * mob p ζ + β = N / (1 + star p * ζ) := by
    rw [mob, mul_div_assoc', div_add' _ _ _ hd_mob]
  have hd_c' : D ≠ 0 := fun h0 => hd_c (by rw [hD_eq, h0, zero_div])
  have hcw : grefl n₁ c₁ (grefl n₂ c₂ (mob p ζ)) = N / D := by
    rw [hcomp _ hw, hN_eq, hD_eq, div_div_div_cancel_right₀ hd_mob]
  have hnum : N - p * D = A * ζ := by
    calc N - p * D = A * ζ + B := by simp only [N, D, A, B]; ring
      _ = A * ζ := by rw [hB, add_zero]
  have hden : D - star p * N = star A := by
    have hsB' : (star p * star α + star β - star p * (α + star p * β)) = 0 := by
      have : star B = star p * star α + star β - star p * (α + star p * β) := by
        simp only [B, star_sub, star_add, star_mul, star_star]; ring
      rwa [← this]
    have hsA' : star A = star α + p * star β - star p * (β + p * α) := by
      simp only [A, star_sub, star_add, star_mul, star_star]; ring
    rw [hsA']; simp only [N, D]; linear_combination ζ * hsB'
  have hden' : 1 - star p * (N / D) ≠ 0 := by
    intro h0; apply hsAne; rw [← hden]
    have : D - star p * N = D * (1 - star p * (N / D)) := by field_simp [hd_c']
    rw [this, h0, mul_zero]
  rw [hcw, mobInv, div_eq_iff hden']
  have h1 : N / D - p = (N - p * D) / D := by field_simp [hd_c']
  have h2 : 1 - star p * (N / D) = (D - star p * N) / D := by field_simp [hd_c']
  rw [h1, h2, hnum, hden]
  field_simp [hd_c', hsAne]

/-- Exact vertex rotation for a hyperbolic pentagon of angles `π/3`. -/
lemma pentagon_vertex_rot (P : Pentagon) (i : Fin 5) {ζ : ℂ} (hζ : ζ ∈ disk) :
    let p := poincare (P.vertex i)
    grefl (sideN P (i - 1)) (sideC P (i - 1))
      (grefl (sideN P i) (sideC P i) (mob p ζ)) = mob p (tau * ζ) := by
  intro p
  have hx : P.vertex i ∈ disk := P.vertex_mem i
  have hp : p ∈ disk := poincare_mem_disk hx
  have hmem_in : p ∈ P.side (i - 1) := ⟨1, ⟨by norm_num, by norm_num⟩, by simp [p]⟩
  have hmem_out : p ∈ P.side i := ⟨0, ⟨by norm_num, by norm_num⟩, by simp [p]⟩
  have hrot := grefl_comp_eq_mob_rot (sideC_sq_lt P (i - 1)) (sideC_sq_lt P i) hp
    (grefl_side_fixed P (i - 1) hmem_in) (grefl_side_fixed P i hmem_out) ζ hζ
  rw [hrot]
  suffices hratio :
      (((sideC P (i - 1) : ℂ) * p - sideN P (i - 1)) *
          ((sideC P i : ℂ) * star p - star (sideN P i))) /
        star (((sideC P (i - 1) : ℂ) * p - sideN P (i - 1)) *
          ((sideC P i : ℂ) * star p - star (sideN P i))) = tau by
    rw [hratio]
  set x := P.vertex i
  set u := P.vertex (i - 1) - x
  set v := P.vertex (i + 1) - x
  set s := Real.sqrt (1 - Complex.normSq x)
  have hxn : Complex.normSq x < 1 := mem_disk_iff_normSq.mp hx
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 - Complex.normSq x := Real.sq_sqrt (by linarith)
  have hd_pos : 0 < 1 + s := by linarith
  have hn1 : sideN P (i - 1) = -Complex.I * u := by
    simp only [sideN, u, sub_add_cancel]; ring
  have hc1 : sideC P (i - 1) = rdot (-Complex.I * u) x := by
    rw [sideC, hn1]
    have : P.vertex (i - 1) = x + u := by simp [u]
    rw [this]
    simp only [rdot, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; ring
  have hn2 : sideN P i = Complex.I * v := rfl
  have hc2 : sideC P i = rdot (Complex.I * v) x := by rw [sideC, hn2]
  set Z := ((sideC P (i - 1) : ℂ) * p - sideN P (i - 1)) *
    ((sideC P i : ℂ) * star p - star (sideN P i))
  -- Exact algebraic identity: Z = -kmet x u v + I * s * rcross u v
  have hZ : Z = ((-kmet x u v : ℝ) : ℂ) + ((s * rcross u v : ℝ) : ℂ) * Complex.I := by
    have hdc : ((1 + s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
    have hnx : Complex.normSq x = 1 - s ^ 2 := by linarith
    have hp_def : p = x / ((1 + s : ℝ) : ℂ) := rfl
    have hmul : ((1 + s : ℝ) : ℂ) ^ 2 * Z =
        ((1 + s : ℝ) : ℂ) ^ 2 *
          (((-kmet x u v : ℝ) : ℂ) + ((s * rcross u v : ℝ) : ℂ) * Complex.I) := by
      have hf1 : ((1 + s : ℝ) : ℂ) * ((sideC P (i - 1) : ℂ) * p - sideN P (i - 1)) =
          (sideC P (i - 1) : ℂ) * x - ((1 + s : ℝ) : ℂ) * sideN P (i - 1) := by
        rw [hp_def]; field_simp [hdc]
      have hf2 : ((1 + s : ℝ) : ℂ) * ((sideC P i : ℂ) * star p - star (sideN P i)) =
          (sideC P i : ℂ) * star x - ((1 + s : ℝ) : ℂ) * star (sideN P i) := by
        rw [hp_def, star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
        field_simp [hdc]
      have hlhs : ((1 + s : ℝ) : ℂ) ^ 2 * Z =
          ((sideC P (i - 1) : ℂ) * x - ((1 + s : ℝ) : ℂ) * sideN P (i - 1)) *
            ((sideC P i : ℂ) * star x - ((1 + s : ℝ) : ℂ) * star (sideN P i)) := by
        rw [← hf1, ← hf2]; simp only [Z]; ring
      rw [hlhs, hn1, hc1, hn2, hc2]
      have hss : s * s = 1 - (x.re * x.re + x.im * x.im) := by
        simpa [Complex.normSq_apply, sq] using hs_sq
      apply Complex.ext
      · simp only [kmet, rdot, rcross, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im, sq]
        linear_combination ((-u.im * x.re + u.re * x.im) * (v.im * x.re - v.re * x.im)) * hss
      · simp only [kmet, rdot, rcross, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im, sq]
        linear_combination (u.re * v.im - u.im * v.re) * (-(1 + s)) * hss
    exact mul_left_cancel₀ (pow_ne_zero 2 hdc) hmul
  -- Lagrange identity: (kmet x u v)^2 + s^2 * (rcross u v)^2 = kmet x u u * kmet x v v
  have hlag : kmet x u v ^ 2 + (s * rcross u v) ^ 2 = kmet x u u * kmet x v v := by
    have hnx' : s ^ 2 = 1 - (x.re * x.re + x.im * x.im) := by
      simpa [Complex.normSq_apply] using hs_sq
    rw [mul_pow, hnx']
    simp only [kmet, Complex.normSq_apply, rdot, rcross]
    ring
  -- Sign of rcross u v: left_of_side (i - 1) (i + 1) gives 0 < rcross (-u) (v - u) = -rcross u v
  have hcr_neg : rcross u v < 0 := by
    have hne1 : i + 1 ≠ i - 1 := by intro e; have h' : (2 : Fin 5) = 0 := by { calc (2 : Fin 5) = (i + 1) - (i - 1) := by { rw [sub_eq_add_neg]; abel }
        _ = 0 := by rw [e, sub_self] }; exact absurd (congr_arg Fin.val h') (by norm_num)
    have hne2 : i + 1 ≠ i - 1 + 1 := by rw [sub_add_cancel]; intro e; exact absurd (congr_arg Fin.val (add_eq_left.mp e)) (by norm_num)
    have hlt := pentagon_left P (i - 1) (i + 1) hne1 hne2
    have heq : rcross (P.vertex (i - 1 + 1) - P.vertex (i - 1))
        (P.vertex (i + 1) - P.vertex (i - 1)) = -rcross u v := by
      rw [sub_add_cancel]
      simp only [u, v, rcross, Complex.sub_re, Complex.sub_im]; ring
    linarith
  have hang : 2 * kmet x u v = Real.sqrt (kmet x u u) * Real.sqrt (kmet x v v) :=
    pentagon_angle P i
  set R := Real.sqrt (kmet x u u) * Real.sqrt (kmet x v v)
  have hkuu : 0 ≤ kmet x u u := by
    have : 1 - Complex.normSq x = s ^ 2 := hs_sq.symm
    rw [kmet, this]
    have : 0 ≤ rdot u u := by simp only [rdot]; nlinarith [sq_nonneg u.re, sq_nonneg u.im]
    nlinarith [sq_nonneg (rdot x u), sq_nonneg s]
  have hkvv : 0 ≤ kmet x v v := by
    have : 1 - Complex.normSq x = s ^ 2 := hs_sq.symm
    rw [kmet, this]
    have : 0 ≤ rdot v v := by simp only [rdot]; nlinarith [sq_nonneg v.re, sq_nonneg v.im]
    nlinarith [sq_nonneg (rdot x v), sq_nonneg s]
  have hR_sq : R ^ 2 = kmet x u u * kmet x v v := by
    simp only [R, mul_pow, Real.sq_sqrt hkuu, Real.sq_sqrt hkvv]
  have hk_eq : kmet x u v = R / 2 := by linarith
  have hscr_neg : s * rcross u v < 0 := mul_neg_of_pos_of_neg hs_pos hcr_neg
  have hR_pos : 0 < R := by
    have hnn : 0 ≤ R := by positivity
    have : 0 < R ^ 2 := by rw [hR_sq, ← hlag]; nlinarith [sq_pos_of_neg hscr_neg]
    nlinarith
  have hscr_eq : s * rcross u v = -(Real.sqrt 3 / 2) * R := by
    have hsq : (s * rcross u v) ^ 2 = (-(Real.sqrt 3 / 2) * R) ^ 2 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [hlag, hR_sq, hk_eq]
    have hneg2 : -(Real.sqrt 3 / 2) * R < 0 := by
      have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
    nlinarith [sq_nonneg (s * rcross u v - (-(Real.sqrt 3 / 2) * R))]
  have hZ_tau : Z = (R : ℂ) * star tau := by
    rw [hZ, hk_eq, hscr_eq]
    apply Complex.ext <;> simp [tau_re, tau_im] <;> ring
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hsZ_tau : star Z = (R : ℂ) * tau := by
    rw [hZ_tau, star_mul, star_star, mul_comm]; exact congr_arg (· * tau) (Complex.conj_ofReal _)
  calc Z / star Z = ((R : ℂ) * star tau) / ((R : ℂ) * tau) := by rw [← hsZ_tau, ← hZ_tau]
    _ = tau := by rw [mul_div_mul_left _ _ hRc, star_tau_eq_sq, sq, mul_div_cancel_left₀ _ tau_ne_zero]

/-! ### Section 2: Reflection matrices, identity theorem, and 8-line irreducibility -/

lemma hasDerivAt_star_comp_star {h : ℂ → ℂ} {z L : ℂ} (hh : HasDerivAt h L (star z)) :
    HasDerivAt (fun w => star (h (star w))) (star L) z := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hh ⊢
  have hcont : Continuous (star : ℂ → ℂ) := continuous_star
  have h1 : Tendsto (fun t : ℂ => star ((star t)⁻¹ • (h (star z + star t) - h (star z))))
      (𝓝[≠] 0) (𝓝 (star L)) := by
    refine (hcont.tendsto L).comp (hh.comp ?_)
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (hcont.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht => star_ne_zero.mpr ht)⟩
  refine h1.congr' (Eventually.of_forall fun t => ?_)
  dsimp only [smul_eq_mul]
  rw [star_mul, star_inv₀, star_star, star_sub, ← star_add, mul_comm]

lemma differentiableOn_star_comp_star {h : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hh : DifferentiableOn ℂ h U) :
    DifferentiableOn ℂ (fun w => star (h (star w))) {w | star w ∈ U} := by
  intro w hw
  exact (hasDerivAt_star_comp_star
    ((hh (star w) hw).differentiableAt (hU.mem_nhds hw)).hasDerivAt).differentiableAt.differentiableWithinAt

noncomputable def refM (j : Fin 5) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun k l =>
    if k = j ∧ l = j then 1
    else if k = j + 1 ∧ l = j + 1 then tau
    else if k = j - 1 ∧ l = j - 1 then star tau
    else if k = j - 2 ∧ l = j - 2 then 1
    else if k = j - 2 ∧ l = j + 1 then 1 - tau
    else if k = j + 2 ∧ l = j + 2 then 1
    else if k = j + 2 ∧ l = j - 1 then 1 - star tau
    else 0

lemma refM_apply_row (j : Fin 5) (v : Fin 5 → ℂ) :
    (∑ l, refM j j l * v l = v j) ∧
    (∑ l, refM j (j + 1) l * v l = tau * v (j + 1)) ∧
    (∑ l, refM j (j - 1) l * v l = star tau * v (j - 1)) ∧
    (∑ l, refM j (j - 2) l * v l = v (j - 2) + (1 - tau) * v (j + 1)) ∧
    (∑ l, refM j (j + 2) l * v l = v (j + 2) + (1 - star tau) * v (j - 1)) := by
  have hshift' : ∀ k l, refM j (j + k) (j + l) = refM 0 k l := by
    intro k l; simp only [refM, Matrix.of_apply, zero_add, zero_sub, add_left_cancel_iff,
      add_eq_left, show ∀ a b : Fin 5, j + a = j - b ↔ a = -b from fun a b => by simp [sub_eq_add_neg]]
  have hsum : ∀ k : Fin 5, (∑ l, refM j (j + k) l * v l) = ∑ l, refM 0 k l * v (j + l) := fun k => by
    rw [← Equiv.sum_comp (Equiv.addLeft j)]; exact Finset.sum_congr rfl fun l _ => by dsimp; rw [hshift']
  have h01 : (0 - 1 : Fin 5) = 4 := rfl
  have h02 : (0 - 2 : Fin 5) = 3 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (by simpa using hsum 0 : (∑ l, refM j j l * v l) = _).trans (by simp [refM, h01, h02])
  · exact (hsum 1).trans (by simp [refM, h01, h02])
  · have hj1 : j - 1 = j + 4 := by fin_cases j <;> rfl
    rw [hj1]; exact (hsum 4).trans (by simp [refM, h01, h02])
  · have hj2 : j - 2 = j + 3 := by fin_cases j <;> rfl
    rw [hj2]; exact (hsum 3).trans (by simp [refM, Fin.sum_univ_five, h01, h02]; ring)
  · have hj1 : j - 1 = j + 4 := by fin_cases j <;> rfl
    rw [hj1]; exact (hsum 2).trans (by simp [refM, Fin.sum_univ_five, h01, h02])

lemma boundary_to_refM {P : Pentagon} {f : Tuple} (hf : IsSolution P 0 f)
    (j : Fin 5) {z : ℂ} (hz : z ∈ P.side j) (k : Fin 5) :
    f k z = ∑ l, refM j k l * star (f l z) := by
  rcases hf.2.2 j z hz with ⟨h0, h1, hm1, hm2, hp2⟩
  rcases refM_apply_row j (fun l => star (f l z)) with ⟨r0, r1, rm1, rm2, rp2⟩
  have e0 : f j z = star (f j z) := im_zero_iff_eq_star.mp h0
  have e1 : f (j + 1) z = tau * star (f (j + 1) z) := tau_mul_im_zero h1
  have em1 : f (j - 1) z = star tau * star (f (j - 1) z) := star_tau_mul_im_zero hm1
  have em2 : f (j - 2) z = star (f (j - 2) z) + (1 - tau) * star (f (j + 1) z) := by
    have := im_zero_iff_eq_star.mp hm2
    rw [star_add] at this
    linear_combination this - e1
  have ep2 : f (j + 2) z = star (f (j + 2) z) + (1 - star tau) * star (f (j - 1) z) := by
    have := im_zero_iff_eq_star.mp hp2
    rw [star_add] at this
    linear_combination this - em1
  have hcases : k = j ∨ k = j + 1 ∨ k = j - 1 ∨ k = j - 2 ∨ k = j + 2 := by
    have hk : k = j + (k - j) := by abel
    generalize k - j = d at hk; subst hk
    fin_cases d
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by fin_cases j <;> rfl))))
    · exact Or.inr (Or.inr (Or.inl (by fin_cases j <;> rfl)))
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact e0.trans r0.symm
  · exact e1.trans r1.symm
  · exact em1.trans rm1.symm
  · exact em2.trans rm2.symm
  · exact ep2.trans rp2.symm

lemma sol_refl_eq {P : Pentagon} {f : Tuple} (hf : IsSolution P 0 f)
    (j k : Fin 5) {z : ℂ} (hz : z ∈ disk) :
    f k z = ∑ l, refM j k l * star (f l (grefl (sideN P j) (sideC P j) z)) := by
  have hΔ := sideC_sq_lt P j
  set D : ℂ → ℂ := fun w =>
    f k w - ∑ l, refM j k l * star (f l (gphi (sideN P j) (sideC P j) (star w)))
  have hdiff : DifferentiableOn ℂ D disk := by
    refine (hf.1 k).sub (DifferentiableOn.fun_sum fun l _ => DifferentiableOn.const_mul ?_ _)
    have hcomp : DifferentiableOn ℂ (fun ζ => f l (gphi (sideN P j) (sideC P j) ζ)) disk := by
      refine (hf.1 l).comp (fun ζ hζ =>
        (hasDerivAt_gphi hΔ (le_of_lt hζ)).differentiableAt.differentiableWithinAt) ?_
      intro ζ hζ; exact gphi_mem_disk hΔ hζ
    exact (differentiableOn_star_comp_star isOpen_disk hcomp).mono fun w hw => star_mem_disk hw
  have hana : AnalyticOnNhd ℂ D disk := hdiff.analyticOnNhd isOpen_disk
  set p₀ := poincare (P.vertex j)
  have hp₀ : p₀ ∈ disk := poincare_mem_disk (P.vertex_mem j)
  have hfreq : ∃ᶠ w in 𝓝[≠] p₀, D w = 0 := by
    set γ : ℝ → ℂ := fun t =>
      poincare (((1 - t : ℝ) : ℂ) * P.vertex j + (t : ℂ) * P.vertex (j + 1))
    have hseg : Continuous fun t : ℝ =>
        ((1 - t : ℝ) : ℂ) * P.vertex j + (t : ℂ) * P.vertex (j + 1) := by fun_prop
    have hγ_tend : Tendsto (fun m : ℕ => γ (1 / ((m : ℝ) + 2))) atTop (𝓝 p₀) := by
      have ht : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun m => by dsimp only [Function.comp_apply]; push_cast; ring
      have hc : ContinuousAt poincare (P.vertex j) := by
        unfold poincare
        refine continuousAt_id.div ?_ (Complex.ofReal_ne_zero.mpr
          (by linarith [Real.sqrt_nonneg (1 - Complex.normSq (P.vertex j))]))
        exact Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.add (Real.continuous_sqrt.continuousAt.comp
            (continuousAt_const.sub Complex.continuous_normSq.continuousAt)))
      have hst := (hseg.tendsto 0).comp ht
      rw [show ((1 - (0 : ℝ) : ℝ) : ℂ) * P.vertex j + ((0 : ℝ) : ℂ) * P.vertex (j + 1) = P.vertex j by simp] at hst
      exact hc.tendsto.comp hst
    rw [Filter.frequently_iff_seq_frequently]
    refine ⟨fun m => γ (1 / ((m : ℝ) + 2)), tendsto_nhdsWithin_iff.mpr ⟨hγ_tend,
      Eventually.of_forall fun m => ?_⟩, Filter.Eventually.frequently (Eventually.of_forall fun m => ?_)⟩
    · intro heq
      set t : ℝ := 1 / ((m : ℝ) + 2)
      have ht0 : 0 < t := by positivity
      have ht1 : t < 1 := by rw [div_lt_one (by positivity)]; linarith
      set zt := ((1 - t : ℝ) : ℂ) * P.vertex j + (t : ℂ) * P.vertex (j + 1)
      have hzt : zt ∈ disk := by
        have hcv := convex_disk (P.vertex_mem j) (P.vertex_mem (j + 1))
          (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
        simpa only [zt, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] using hcv
      have hkeq : zt = P.vertex j := by
        have := congr_arg klein heq
        rwa [klein_poincare hzt, klein_poincare (P.vertex_mem j)] at this
      have hsub : (t : ℂ) * (P.vertex (j + 1) - P.vertex j) = 0 := by
        have hkeq' : ((1 : ℂ) - (t : ℂ)) * P.vertex j + (t : ℂ) * P.vertex (j + 1) = P.vertex j := by
          simpa only [zt, Complex.ofReal_sub, Complex.ofReal_one] using hkeq
        linear_combination hkeq'
      rcases mul_eq_zero.mp hsub with ht' | hv'
      · exact ht0.ne' (Complex.ofReal_eq_zero.mp ht')
      · exact sideN_ne_zero P j (by simp [sideN, hv'])
    · set t : ℝ := 1 / ((m : ℝ) + 2)
      have hmem : γ t ∈ P.side j :=
        ⟨t, ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩, rfl⟩
      show D (γ t) = 0
      have hgf : gphi (sideN P j) (sideC P j) (star (γ t)) = γ t := grefl_side_fixed P j hmem
      simp only [D, hgf]
      exact sub_eq_zero.mpr (boundary_to_refM hf j hmem k)
  have hzero := hana.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_disk hp₀ hfreq hz
  exact sub_eq_zero.mp hzero

lemma sol_apply_refl {P : Pentagon} {f : Tuple} (hf : IsSolution P 0 f)
    (j k : Fin 5) {z : ℂ} (hz : z ∈ disk) :
    f k (grefl (sideN P j) (sideC P j) z) = ∑ l, refM j k l * star (f l z) := by
  have hΔ := sideC_sq_lt P j
  have := sol_refl_eq hf j k (grefl_mem_disk hΔ hz)
  rwa [grefl_involutive hΔ hz] at this

noncomputable def rotM (i : Fin 5) : Matrix (Fin 5) (Fin 5) ℂ :=
  refM (i - 1) * (refM i).map star

lemma refM_shift (j k l : Fin 5) : refM j (j + k) (j + l) = refM 0 k l := by
  simp only [refM, Matrix.of_apply, zero_add, zero_sub]
  have h1 : ∀ a b : Fin 5, j + a = j + b ↔ a = b := fun a b => add_left_cancel_iff
  have h2 : ∀ a : Fin 5, j + a = j ↔ a = 0 := fun a => add_eq_left
  have h3 : ∀ a b : Fin 5, j + a = j - b ↔ a = -b := fun a b => by
    simp only [sub_eq_add_neg, add_left_cancel_iff]
  simp only [h1, h2, h3]

lemma rotM_shift (i k l : Fin 5) : rotM i (i + k) (i + l) = rotM 0 k l := by
  simp only [rotM, Matrix.mul_apply, Matrix.map_apply]
  rw [← Equiv.sum_comp (Equiv.addLeft i)]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only [Equiv.coe_addLeft]
  have h1 : refM (i - 1) (i + k) (i + m) = refM (0 - 1) k m := by
    have hk : i + k = (i - 1) + (k + 1) := by abel
    have hm : i + m = (i - 1) + (m + 1) := by abel
    have hk0 : k = (-1 : Fin 5) + (k + 1) := by abel
    have hm0 : m = (-1 : Fin 5) + (m + 1) := by abel
    have h01 : (0 - 1 : Fin 5) = -1 := by abel
    rw [hk, hm, refM_shift, h01]; conv_rhs => rw [hk0, hm0, refM_shift]
  rw [h1, refM_shift]

lemma sol_vertex_rot {P : Pentagon} {f : Tuple} (hf : IsSolution P 0 f)
    (i k : Fin 5) {ζ : ℂ} (hζ : ζ ∈ disk) :
    let p := poincare (P.vertex i)
    f k (mob p (tau * ζ)) = ∑ l, rotM i k l * f l (mob p ζ) := by
  intro p
  have hp : p ∈ disk := poincare_mem_disk (P.vertex_mem i)
  rw [← pentagon_vertex_rot P i hζ,
    sol_apply_refl hf (i - 1) k (grefl_mem_disk (sideC_sq_lt P i) (mob_mem_disk hp hζ))]
  have hstep : ∀ l, star (f l (grefl (sideN P i) (sideC P i) (mob p ζ))) =
      ∑ m, star (refM i l m) * f m (mob p ζ) := by
    intro l
    rw [sol_apply_refl hf i l (mob_mem_disk hp hζ), star_sum]
    refine Finset.sum_congr rfl fun m _ => by rw [star_mul, star_star, mul_comm]
  simp_rw [hstep, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [rotM, Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, mul_assoc]

/-! #### Exact rank-1 formula for `rotM i - tau • 1` on `{∑ u = 0}` and irreducibility -/

noncomputable def eigVec (i : Fin 5) : Fin 5 → ℂ := fun k =>
  if k = i + 1 then star tau
  else if k = i + 2 then 1
  else if k = i + 3 then tau
  else 0

def alphaFn (i : Fin 5) (u : Fin 5 → ℂ) : ℂ :=
  u (i + 1) + u (i + 3)

lemma rotM_zero_apply_zero_sum {v : Fin 5 → ℂ} (hv : (∑ l, v l) = 0) (k : Fin 5) :
    (∑ l, rotM 0 k l * v l) = tau * v k - (1 - tau) * alphaFn 0 v * eigVec 0 k := by
  have hv4 : v 4 = -(v 0 + v 1 + v 2 + v 3) := by
    rw [Fin.sum_univ_five] at hv; linear_combination hv
  have hst := star_tau_eq
  have hsq : tau ^ 2 + tau + 1 = 0 := tau_sq_add_tau_add_one
  have hts : (starRingEnd ℂ) tau = -1 - tau := hst
  have ht2 : tau ^ 2 = -1 - tau := by linear_combination hsq
  have hsub5' : ∀ a b : Fin 5, a - b = a + (-b) := sub_eq_add_neg
  have hneg1 : (-1 : Fin 5) = 4 := rfl
  have hneg2 : (-2 : Fin 5) = 3 := rfl
  fin_cases k <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, rotM, refM, alphaFn, eigVec,
      Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Fin.sum_univ_five, hsub5', hneg1,
      hneg2, Fin.isValue, Fin.reduceAdd, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
      star_one, star_zero, star_sub, star_neg, hv4, hst]; ring_nf; try (rw [ht2]; ring))

lemma rotM_apply_zero_sum (i : Fin 5) {u : Fin 5 → ℂ} (hu : (∑ l, u l) = 0) (k : Fin 5) :
    (∑ l, rotM i k l * u l) = tau * u k - (1 - tau) * alphaFn i u * eigVec i k := by
  let v : Fin 5 → ℂ := fun l => u (i + l)
  have hv : (∑ l, v l) = 0 := by
    simpa [v] using (Equiv.sum_comp (Equiv.addLeft i) u).trans hu
  have h0 := rotM_zero_apply_zero_sum hv (k - i)
  have hlhs : (∑ l, rotM i k l * u l) = ∑ l, rotM 0 (k - i) l * v l := by
    rw [← Equiv.sum_comp (Equiv.addLeft i)]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [Equiv.coe_addLeft, v]
    have hk : k = i + (k - i) := by abel
    conv_lhs => rw [hk, rotM_shift]
  have heig : eigVec 0 (k - i) = eigVec i k := by
    have hiff : ∀ d : Fin 5, k - i = d ↔ k = i + d := fun d =>
      ⟨fun h => by rw [← h]; abel, fun h => by rw [h]; abel⟩
    simp only [eigVec, zero_add, hiff]
  rw [hlhs, h0, heig]
  simp only [v, alphaFn, show i + (k - i) = k by abel, zero_add]

lemma alphaFn_eigVec_succ (i : Fin 5) : alphaFn (i + 1) (eigVec i) = 1 := by
  fin_cases i <;> simp [alphaFn, eigVec]

lemma eigVec_sum_zero (i : Fin 5) : (∑ k, eigVec i k) = 0 := by
  have hst := star_tau_eq
  fin_cases i <;> simp [eigVec, Fin.sum_univ_five, hst] <;> ring

/-- Reduced `4 × 4` reflection matrices on `{u : Fin 5 → ℂ | ∑ u = 0}`. -/
noncomputable def refA (j : Fin 5) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun a b => refM j a.castSucc b.castSucc - refM j a.castSucc 4

lemma sol_red_refl {P : Pentagon} {f : Tuple} (hf : IsSolution P 0 f)
    (j : Fin 5) (a : Fin 4) {z : ℂ} (hz : z ∈ disk) :
    f a.castSucc (grefl (sideN P j) (sideC P j) z) =
      ∑ b : Fin 4, refA j a b * star (f b.castSucc z) := by
  rw [sol_apply_refl hf j a.castSucc hz, Fin.sum_univ_five]
  have hsum := hf.2.1 z hz
  rw [Fin.sum_univ_five] at hsum
  have hf4 : star (f 4 z) = -(star (f 0 z) + star (f 1 z) + star (f 2 z) + star (f 3 z)) := by
    have : f 4 z = -(f 0 z + f 1 z + f 2 z + f 3 z) := by linear_combination hsum
    rw [this]; simp only [star_neg, star_add]
  rw [hf4, Fin.sum_univ_four]
  simp only [refA, Matrix.of_apply]
  change _ = (refM j a.castSucc 0 - refM j a.castSucc 4) * star (f 0 z) +
    (refM j a.castSucc 1 - refM j a.castSucc 4) * star (f 1 z) +
    (refM j a.castSucc 2 - refM j a.castSucc 4) * star (f 2 z) +
    (refM j a.castSucc 3 - refM j a.castSucc 4) * star (f 3 z)
  ring

lemma refA_det_eq_one (j : Fin 5) : (refA j).det = 1 := by
  have hts : tau * star tau = 1 := by rw [star_tau_eq_sq, ← pow_succ', tau_cubed]
  have hrow : ∀ j, refA j = ![![refA j 0 0, refA j 0 1, refA j 0 2, refA j 0 3],
      ![refA j 1 0, refA j 1 1, refA j 1 2, refA j 1 3],
      ![refA j 2 0, refA j 2 1, refA j 2 2, refA j 2 3],
      ![refA j 3 0, refA j 3 1, refA j 3 2, refA j 3 3]] := by
    intro j; ext a b; fin_cases a <;> fin_cases b <;> rfl
  rw [hrow j]
  fin_cases j
  · have he : ![![refA 0 0 0, refA 0 0 1, refA 0 0 2, refA 0 0 3],
        ![refA 0 1 0, refA 0 1 1, refA 0 1 2, refA 0 1 3],
        ![refA 0 2 0, refA 0 2 1, refA 0 2 2, refA 0 2 3],
        ![refA 0 3 0, refA 0 3 1, refA 0 3 2, refA 0 3 3]] =
        !![(1 : ℂ), 0, 0, 0; 0, tau, 0, 0;
           -(1 - star tau), -(1 - star tau), star tau, -(1 - star tau);
           0, 1 - tau, 0, 1] := by
      ext a b; fin_cases a <;> fin_cases b <;> (simp [refA, refM, sub_eq_add_neg, show (-1 : Fin 5) = 4 from rfl, show (-2 : Fin 5) = 3 from rfl]; try ring)
    refine (congr_arg Matrix.det he).trans ?_
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
    try (simp only [← Complex.star_def]; linear_combination hts)
  · have he : ![![refA 1 0 0, refA 1 0 1, refA 1 0 2, refA 1 0 3],
        ![refA 1 1 0, refA 1 1 1, refA 1 1 2, refA 1 1 3],
        ![refA 1 2 0, refA 1 2 1, refA 1 2 2, refA 1 2 3],
        ![refA 1 3 0, refA 1 3 1, refA 1 3 2, refA 1 3 3]] =
        !![star tau, 0, 0, 0; 0, 1, 0, 0; 0, 0, tau, 0; 1 - star tau, 0, 0, 1] := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [refA, refM, sub_eq_add_neg, show (-2 : Fin 5) = 3 from rfl]
    refine (congr_arg Matrix.det he).trans ?_
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
    try (simp only [← Complex.star_def]; linear_combination hts)
  · have he : ![![refA 2 0 0, refA 2 0 1, refA 2 0 2, refA 2 0 3],
        ![refA 2 1 0, refA 2 1 1, refA 2 1 2, refA 2 1 3],
        ![refA 2 2 0, refA 2 2 1, refA 2 2 2, refA 2 2 3],
        ![refA 2 3 0, refA 2 3 1, refA 2 3 2, refA 2 3 3]] =
        !![(1 : ℂ), 0, 0, 1 - tau; 0, star tau, 0, 0; 0, 0, 1, 0; 0, 0, 0, tau] := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [refA, refM, sub_eq_add_neg, show (-1 : Fin 5) = 4 from rfl]
    refine (congr_arg Matrix.det he).trans ?_
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
    try (simp only [← Complex.star_def]; linear_combination hts)
  · have he : ![![refA 3 0 0, refA 3 0 1, refA 3 0 2, refA 3 0 3],
        ![refA 3 1 0, refA 3 1 1, refA 3 1 2, refA 3 1 3],
        ![refA 3 2 0, refA 3 2 1, refA 3 2 2, refA 3 2 3],
        ![refA 3 3 0, refA 3 3 1, refA 3 3 2, refA 3 3 3]] =
        !![(1 : ℂ), 0, 1 - star tau, 0;
           -(1 - tau), tau, -(1 - tau), -(1 - tau);
           0, 0, star tau, 0; 0, 0, 0, 1] := by
      ext a b; fin_cases a <;> fin_cases b <;> (simp [refA, refM, sub_eq_add_neg, show (-1 : Fin 5) = 4 from rfl, show (-2 : Fin 5) = 3 from rfl]; try ring)
    refine (congr_arg Matrix.det he).trans ?_
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
    try (simp only [← Complex.star_def]; linear_combination hts)
  · have he : ![![refA 4 0 0, refA 4 0 1, refA 4 0 2, refA 4 0 3],
        ![refA 4 1 0, refA 4 1 1, refA 4 1 2, refA 4 1 3],
        ![refA 4 2 0, refA 4 2 1, refA 4 2 2, refA 4 2 3],
        ![refA 4 3 0, refA 4 3 1, refA 4 3 2, refA 4 3 3]] =
        !![tau, 0, 0, 0; 0, 1, 0, 1 - star tau; 1 - tau, 0, 1, 0; 0, 0, 0, star tau] := by
      ext a b; fin_cases a <;> fin_cases b <;> (simp [refA, refM, sub_eq_add_neg, show (-1 : Fin 5) = 4 from rfl, show (-2 : Fin 5) = 3 from rfl]; try ring)
    refine (congr_arg Matrix.det he).trans ?_
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
    try (simp only [← Complex.star_def]; linear_combination hts)

/-- If a homogeneous solution is not identically zero on `disk`, its first 4 components are
    `ℂ`-linearly independent on `disk`. -/
lemma sol_linear_indep {P : Pentagon} {f : Tuple} (hf : IsSolution P 0 f)
    (hne : ∃ k, ∃ z ∈ disk, f k z ≠ 0)
    (c : Fin 4 → ℂ) (hc : ∀ z ∈ disk, (∑ a : Fin 4, c a * f a.castSucc z) = 0) :
    c = 0 := by
  let c5 : Fin 5 → ℂ := fun k => if hk : k.val < 4 then c ⟨k.val, hk⟩ else 0
  let S : Set (Fin 5 → ℂ) := {u | ∃ z ∈ disk, u = fun k => f k z}
  let W : Submodule ℂ (Fin 5 → ℂ) := Submodule.span ℂ S
  have hW_sum : ∀ u ∈ W, (∑ k, u k) = 0 := by
    intro u hu
    refine Submodule.span_induction (fun v hv => ?_) (by simp)
      (fun x y _ _ hx hy => by simp [Finset.sum_add_distrib, hx, hy])
      (fun a x _ hx => by simp [← Finset.mul_sum, hx]) hu
    rcases hv with ⟨z, hz, rfl⟩; exact hf.2.1 z hz
  have hW_orth : ∀ u ∈ W, (∑ k, c5 k * u k) = 0 := by
    intro u hu
    refine Submodule.span_induction (fun v hv => ?_) (by simp)
      (fun x y _ _ hx hy => by simp [mul_add, Finset.sum_add_distrib, hx, hy])
      (fun a x _ hx => by
        have : (∑ k, c5 k * (a * x k)) = a * ∑ k, c5 k * x k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        simp [this, hx]) hu
    rcases hv with ⟨z, hz, rfl⟩
    have := hc z hz; rw [Fin.sum_univ_four] at this
    rw [Fin.sum_univ_five]; simp only [c5, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl, show (0 < 4) by omega, show (1 < 4) by omega, show (2 < 4) by omega, show (3 < 4) by omega, show ¬(4 < 4) by omega, ↓reduceDIte, zero_mul, add_zero]; exact this
  have hW_rot : ∀ i : Fin 5, ∀ u ∈ W, (fun k => ∑ l, rotM i k l * u l) ∈ W := by
    intro i u hu
    let L : (Fin 5 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ) :=
      { toFun := fun v k => ∑ l, rotM i k l * v l
        map_add' := fun x y => by ext k; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a x => by
          ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring }
    change L u ∈ W
    refine Submodule.span_induction (fun v hv => ?_) (by simp)
      (fun x y _ _ hx hy => by rw [map_add]; exact W.add_mem hx hy)
      (fun a x _ hx => by rw [map_smul]; exact W.smul_mem a hx) hu
    rcases hv with ⟨z, hz, rfl⟩
    set p := poincare (P.vertex i)
    have hp : p ∈ disk := poincare_mem_disk (P.vertex_mem i)
    set ζ := mobInv p z
    have hζ : ζ ∈ disk := mobInv_mem_disk hp hz
    have htζ : tau * ζ ∈ disk := by simpa [disk, norm_mul, norm_tau] using hζ
    refine Submodule.subset_span ⟨mob p (tau * ζ), mob_mem_disk hp htζ, ?_⟩
    ext k
    change (∑ l, rotM i k l * f l z) = f k (mob p (tau * ζ))
    rw [sol_vertex_rot hf i k hζ, mob_mobInv hp hz]
  have hW_step : ∀ i : Fin 5, ∀ u ∈ W, alphaFn i u ≠ 0 → eigVec i ∈ W := by
    intro i u hu hα
    have hdiff : (fun k => (∑ l, rotM i k l * u l) - tau * u k) ∈ W :=
      W.sub_mem (hW_rot i u hu) (W.smul_mem tau hu)
    have heq : (fun k => (∑ l, rotM i k l * u l) - tau * u k) =
        (-(1 - tau) * alphaFn i u) • eigVec i := by
      ext k; simp [rotM_apply_zero_sum i (hW_sum u hu), sub_eq_add_neg]; ring
    rw [heq] at hdiff
    have hcoeff : -(1 - tau) * alphaFn i u ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr one_sub_tau_ne_zero) hα
    have hsm := W.smul_mem (-(1 - tau) * alphaFn i u)⁻¹ hdiff
    rwa [smul_smul, inv_mul_cancel₀ hcoeff, one_smul] at hsm
  -- Find one i₀ with eigVec i₀ ∈ W
  rcases hne with ⟨k₀, z₀, hz₀, hfk₀⟩
  set u₀ : Fin 5 → ℂ := fun k => f k z₀
  have hu₀ : u₀ ∈ W := Submodule.subset_span ⟨z₀, hz₀, rfl⟩
  have hex_i : ∃ i₀ : Fin 5, alphaFn i₀ u₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hfk₀
    have hsum0 := hW_sum u₀ hu₀
    have h2 := hall (k₀ + 2); have h3 := hall (k₀ + 3); have h4 := hall (k₀ + 4)
    have hid : u₀ k₀ = alphaFn (k₀ + 2) u₀ + alphaFn (k₀ + 3) u₀ + alphaFn (k₀ + 4) u₀ -
        ∑ l, u₀ l := by
      fin_cases k₀ <;> simp [alphaFn, Fin.sum_univ_five] <;> ring
    calc u₀ k₀ = alphaFn (k₀ + 2) u₀ + alphaFn (k₀ + 3) u₀ + alphaFn (k₀ + 4) u₀ - ∑ l, u₀ l := hid
      _ = 0 + 0 + 0 - 0 := by rw [h2, h3, h4, hsum0]
      _ = 0 := by ring
  rcases hex_i with ⟨i₀, hi₀⟩
  have he0 : eigVec i₀ ∈ W := hW_step i₀ u₀ hu₀ hi₀
  have he_succ : ∀ i : Fin 5, eigVec i ∈ W → eigVec (i + 1) ∈ W := fun i hi =>
    hW_step (i + 1) (eigVec i) hi (by rw [alphaFn_eigVec_succ]; exact one_ne_zero)
  have he_all : ∀ i : Fin 5, eigVec i ∈ W := by
    intro i
    have h1 : eigVec (i₀ + 1) ∈ W := he_succ i₀ he0
    have h2 : eigVec (i₀ + 2) ∈ W := by simpa [add_assoc] using he_succ (i₀ + 1) h1
    have h3 : eigVec (i₀ + 3) ∈ W := by simpa [add_assoc] using he_succ (i₀ + 2) h2
    have h4 : eigVec (i₀ + 4) ∈ W := by simpa [add_assoc] using he_succ (i₀ + 3) h3
    have hi : i = i₀ + (i - i₀) := by abel
    generalize i - i₀ = d at hi; subst hi; fin_cases d
    · change eigVec (i₀ + 0) ∈ W; rwa [add_zero]
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  -- From orth against eigVec 3, 0, 1, 2 (upper-triangular!), deduce c = 0
  have ho3 := hW_orth (eigVec 3) (he_all 3)
  have ho0 := hW_orth (eigVec 0) (he_all 0)
  have ho1 := hW_orth (eigVec 1) (he_all 1)
  have ho2 := hW_orth (eigVec 2) (he_all 2)
  simp [Fin.sum_univ_five, c5, eigVec] at ho3 ho0 ho1 ho2
  have hst_ne : star tau ≠ 0 := star_ne_zero.mpr tau_ne_zero
  -- ho1 : c 2 * star tau + c 3 = 0; ho0 : c 1 * star tau + c 2 + c 3 * tau = 0
  -- ho3 : c 0 + c 1 * tau = 0; ho2 : c 0 * tau + c 3 * star tau = 0
  have ho3' : c 0 + c 1 * tau = 0 := ho3
  have ho1' : c 2 * star tau + c 3 = 0 := ho1
  have ho0' : c 1 * star tau + c 2 + c 3 * tau = 0 := ho0
  have ho2' : c 0 * tau + c 3 * star tau = 0 := ho2
  have hc0 : c 0 = -tau * c 1 := by linear_combination ho3'
  have hc3 : c 3 = -star tau * c 2 := by linear_combination ho1'
  have h12 : star tau * c 1 + (1 - tau * star tau) * c 2 = 0 := by
    rw [hc3] at ho0'; linear_combination ho0'
  have hts : tau * star tau = 1 := by rw [star_tau_eq_sq, ← pow_succ', tau_cubed]
  rw [hts, sub_self, zero_mul, add_zero] at h12
  have hc1_0 : c 1 = 0 := (mul_eq_zero.mp h12).resolve_left hst_ne
  have hc0_0 : c 0 = 0 := by rw [hc0, hc1_0, mul_zero]
  have hc3_0 : c 3 = 0 := by
    rw [hc0_0, zero_mul, zero_add] at ho2'
    exact (mul_eq_zero.mp ho2').resolve_right hst_ne
  have hc2_0 : c 2 = 0 := by
    rw [hc3_0, add_zero] at ho1'
    exact (mul_eq_zero.mp ho1').resolve_right hst_ne
  ext a; fin_cases a
  · exact hc0_0
  · exact hc1_0
  · exact hc2_0
  · exact hc3_0

/-! ### Section 3: The `4 × 4` Wronskian, side reality, and vertex order `≥ 6` -/

noncomputable def wronN : ∀ {n : ℕ}, (Fin n → ℂ → ℂ) → ℂ → ℂ
  | n, g, z => Matrix.det (Matrix.of fun a k : Fin n => iteratedDeriv k.val (g a) z)

lemma analyticOnNhd_iteratedDeriv {h : ℂ → ℂ} {U : Set ℂ} (hh : AnalyticOnNhd ℂ h U) :
    ∀ k : ℕ, AnalyticOnNhd ℂ (iteratedDeriv k h) U
  | 0 => by rwa [iteratedDeriv_zero]
  | k + 1 => by
      rw [iteratedDeriv_succ]
      exact (analyticOnNhd_iteratedDeriv hh k).deriv

lemma analyticOnNhd_wronN {n : ℕ} {g : Fin n → ℂ → ℂ} {U : Set ℂ}
    (hg : ∀ a, AnalyticOnNhd ℂ (g a) U) : AnalyticOnNhd ℂ (wronN g) U := by
  intro z hz
  change AnalyticAt ℂ (fun w => (Matrix.of fun a k : Fin n => iteratedDeriv k.val (g a) w).det) z
  simp_rw [Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul ?_
  have hprod : ∀ S : Finset (Fin n),
      (∀ k ∈ S, AnalyticAt ℂ (fun w => iteratedDeriv k.val (g (σ k)) w) z) →
      AnalyticAt ℂ (fun w => ∏ k ∈ S, iteratedDeriv k.val (g (σ k)) w) z := by
    intro S
    refine Finset.induction_on S (fun _ => by simpa using analyticAt_const) fun a s has ih hs => ?_
    have ha := hs a (Finset.mem_insert_self a s)
    have hrest := ih fun k hk => hs k (Finset.mem_insert_of_mem hk)
    simp_rw [Finset.prod_insert has]; exact ha.mul hrest
  dsimp only [Matrix.of_apply]
  exact hprod Finset.univ fun k _ => analyticOnNhd_iteratedDeriv (hg (σ k)) k.val z hz

/-- Factoring out a common factor `u` from `wronN`: `wronN (u * q) = u^n * wronN q`. -/
lemma wronN_mul_left {n : ℕ} {U : Set ℂ} (hU : IsOpen U) {u : ℂ → ℂ}
    (hu : AnalyticOnNhd ℂ u U) {q : Fin n → ℂ → ℂ} (hq : ∀ a, AnalyticOnNhd ℂ (q a) U)
    {z : ℂ} (hz : z ∈ U) :
    wronN (fun a w => u w * q a w) z = u z ^ n * wronN q z := by
  let Q : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a j => iteratedDeriv j.val (q a) z
  let L : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j k =>
    if j.val ≤ k.val then (Nat.choose k.val j.val : ℂ) * iteratedDeriv (k.val - j.val) u z else 0
  have hmul : (Matrix.of fun a k : Fin n => iteratedDeriv k.val (fun w => u w * q a w) z) =
      Q * L := by
    ext a k
    simp only [Q, L, Matrix.of_apply, Matrix.mul_apply]
    have hleib : iteratedDeriv k.val (fun w => u w * q a w) z =
        ∑ j ∈ Finset.range (k.val + 1),
          (Nat.choose k.val j : ℂ) * iteratedDeriv (k.val - j) u z * iteratedDeriv j (q a) z := by
      -- Restrict to U directly via open U
      clear Q L
      induction k.val generalizing z with
      | zero => simp [iteratedDeriv_zero]
      | succ m ih =>
          have hcongr : ∀ᶠ w in 𝓝 z, iteratedDeriv m (fun x => u x * q a x) w =
              ∑ j ∈ Finset.range (m + 1),
                (Nat.choose m j : ℂ) * iteratedDeriv (m - j) u w * iteratedDeriv j (q a) w :=
            eventually_of_mem (hU.mem_nhds hz) fun w hw => ih hw
          rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hcongr]
          have hd : ∀ j ∈ Finset.range (m + 1), HasDerivAt
              (fun w => (Nat.choose m j : ℂ) * iteratedDeriv (m - j) u w * iteratedDeriv j (q a) w)
              ((Nat.choose m j : ℂ) * (iteratedDeriv (m - j + 1) u z * iteratedDeriv j (q a) z +
                iteratedDeriv (m - j) u z * iteratedDeriv (j + 1) (q a) z)) z := by
            intro j _
            have hdu := (analyticOnNhd_iteratedDeriv hu (m - j) z hz).differentiableAt.hasDerivAt
            have hdv := (analyticOnNhd_iteratedDeriv (hq a) j z hz).differentiableAt.hasDerivAt
            rw [← iteratedDeriv_succ] at hdu hdv
            simpa [mul_assoc, mul_add] using (hdu.mul hdv).const_mul (Nat.choose m j : ℂ)
          rw [(HasDerivAt.fun_sum hd).deriv]
          simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc]
          have hs1 : ∑ j ∈ Finset.range (m + 1),
              (Nat.choose m j : ℂ) * iteratedDeriv (m - j + 1) u z * iteratedDeriv j (q a) z =
              ∑ j ∈ Finset.range (m + 2),
                (Nat.choose m j : ℂ) * iteratedDeriv (m + 1 - j) u z * iteratedDeriv j (q a) z := by
            conv_rhs => rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero, zero_mul, zero_mul, add_zero]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj' : j < m + 1 := Finset.mem_range.mp hj
            have hmj : m + 1 - j = m - j + 1 := by omega
            rw [hmj]
          rw [hs1, Finset.sum_range_succ' (fun j =>
              (Nat.choose m j : ℂ) * iteratedDeriv (m + 1 - j) u z * iteratedDeriv j (q a) z),
            Finset.sum_range_succ' (fun j =>
              (Nat.choose (m + 1) j : ℂ) * iteratedDeriv (m + 1 - j) u z * iteratedDeriv j (q a) z)]
          simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.succ_sub_succ]
          rw [add_right_comm, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Nat.choose_succ_succ m j, Nat.cast_add]; ring
    rw [hleib]
    symm
    calc ∑ j : Fin n, iteratedDeriv j.val (q a) z *
          (if j.val ≤ k.val then (Nat.choose k.val j.val : ℂ) *
            iteratedDeriv (k.val - j.val) u z else 0)
        = ∑ j : Fin n, if j.val < k.val + 1 then
            (Nat.choose k.val j.val : ℂ) * iteratedDeriv (k.val - j.val) u z *
              iteratedDeriv j.val (q a) z else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : j.val ≤ k.val
          · rw [if_pos h, if_pos (Nat.lt_succ_of_le h)]; ring
          · rw [if_neg h, if_neg (by omega), mul_zero]
      _ = ∑ j ∈ Finset.range (k.val + 1),
            (Nat.choose k.val j : ℂ) * iteratedDeriv (k.val - j) u z *
              iteratedDeriv j (q a) z := by
          rw [← Finset.sum_filter]
          exact Finset.sum_nbij (fun j : Fin n => j.val)
            (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun i _ j _ hij => Fin.ext hij)
            (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; have := k.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
            (fun _ _ => rfl)
  have htri : L.BlockTriangular id := by
    intro i j hij
    have hlt : j.val < i.val := hij
    have hnl' : ¬ i.val ≤ j.val := by omega
    simp only [L, Matrix.of_apply, if_neg hnl']
  have hdetL : L.det = u z ^ n := by
    rw [Matrix.det_of_isUpperTriangular htri]
    have : ∀ i : Fin n, L i i = u z := fun i => by simp [L]
    simp [this]
  change (Matrix.of fun a k : Fin n => iteratedDeriv k.val (fun w => u w * q a w) z).det = _
  rw [hmul, Matrix.det_mul, hdetL, mul_comm]; rfl

lemma wronN_head_one {n : ℕ} (q : Fin (n + 1) → ℂ → ℂ) (hq0 : q 0 = fun _ => 1) (z : ℂ) :
    wronN q z = wronN (fun i : Fin n => deriv (q i.succ)) z := by
  simp only [wronN]
  rw [Matrix.det_succ_row_zero]
  have hrow0 : ∀ k : Fin (n + 1), k ≠ 0 → iteratedDeriv k.val (q 0) z = 0 := by
    intro k hk
    rcases Nat.exists_eq_succ_of_ne_zero (Fin.val_ne_of_ne hk) with ⟨m, hm⟩
    have hzero : ∀ r : ℕ, iteratedDeriv (r + 1) (fun _ : ℂ => (1 : ℂ)) = fun _ => 0 := by
      intro r; induction r with
      | zero => ext x; simp [deriv_const]
      | succ r ih => rw [iteratedDeriv_succ, ih]; ext x; simp [deriv_const]
    rw [hq0, hm, hzero]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))
    (fun k _ hk => by simp [hrow0 k hk]) (fun h => absurd (Finset.mem_univ 0) h)]
  simp only [Fin.val_zero, pow_zero, one_mul, hq0, iteratedDeriv_zero, Matrix.of_apply,
    Fin.succAbove_zero]
  congr 1; ext i k
  simp [Matrix.submatrix_apply, iteratedDeriv_succ']

/-- Inductive Wronskian nonvanishing: if `wronN g = 0` on a nonempty preconnected open set `U`,
    then `g` is `ℂ`-linearly dependent on `U`. -/
lemma wronN_eq_zero_linear_dep : ∀ (n : ℕ) {U : Set ℂ},
    IsOpen U → IsPreconnected U → U.Nonempty →
    ∀ {g : Fin n → ℂ → ℂ}, (∀ a, AnalyticOnNhd ℂ (g a) U) →
    (∀ z ∈ U, wronN g z = 0) →
    ∃ c : Fin n → ℂ, c ≠ 0 ∧ ∀ z ∈ U, (∑ a, c a * g a z) = 0
  | 0, _, _, _, ⟨z₀, hz₀⟩, g, _, hW => absurd (hW z₀ hz₀) (by simp [wronN])
  | n + 1, U, hU, hconn, ⟨z₀, hz₀⟩, g, hg, hW => by
      by_cases hg0 : ∀ z ∈ U, g 0 z = 0
      · refine ⟨fun a : Fin (n + 1) => if a = 0 then (1 : ℂ) else 0,
          fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h (0 : Fin (n + 1))), fun z hz => ?_⟩
        simp [hg0 z hz]
      · push Not at hg0
        rcases hg0 with ⟨z₁, hz₁, hgz₁⟩
        have hopen : IsOpen {w ∈ U | g 0 w ≠ 0} := by
          rw [isOpen_iff_mem_nhds]
          intro w ⟨hwU, hgw⟩
          filter_upwards [hU.mem_nhds hwU,
            (hg 0 w hwU).continuousAt.eventually_ne hgw] with x hx1 hx2 using ⟨hx1, hx2⟩
        rcases Metric.isOpen_iff.mp hopen z₁ ⟨hz₁, hgz₁⟩ with ⟨r, hr, hball⟩
        set B := Metric.ball z₁ r
        have hBU : ∀ w ∈ B, w ∈ U ∧ g 0 w ≠ 0 := fun w hw => hball hw
        let q : Fin (n + 1) → ℂ → ℂ := fun a =>
          if a = 0 then fun _ => 1 else fun w => g a w / g 0 w
        have hq_ana : ∀ a, AnalyticOnNhd ℂ (q a) B := by
          intro a w hw
          by_cases ha : a = 0
          · simp [q, ha]; exact analyticAt_const
          · simp only [q, if_neg ha]
            exact (hg a w (hBU w hw).1).div (hg 0 w (hBU w hw).1) (hBU w hw).2
        have hW_q : ∀ w ∈ B, wronN (fun i : Fin n => deriv (q i.succ)) w = 0 := by
          intro w hw
          have heqW : wronN (fun a x => g 0 x * q a x) w = wronN g w := by
            simp only [wronN]; congr 1; ext a k
            have hfg : ∀ᶠ x in 𝓝 w, g 0 x * q a x = g a x := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hw] with x hx
              by_cases ha : a = 0
              · subst ha; simp [q]
              · simp [q, if_neg ha, mul_div_cancel₀ _ (hBU x hx).2]
            exact Filter.EventuallyEq.iteratedDeriv_eq k.val hfg
          rw [wronN_mul_left Metric.isOpen_ball (fun x hx => hg 0 x (hBU x hx).1) hq_ana hw,
            wronN_head_one q (by simp [q])] at heqW
          rw [hW w (hBU w hw).1] at heqW
          exact (mul_eq_zero.mp heqW).resolve_left (pow_ne_zero _ (hBU w hw).2)
        have hdq_ana : ∀ i : Fin n, AnalyticOnNhd ℂ (deriv (q i.succ)) B :=
          fun i => (hq_ana i.succ).deriv
        rcases wronN_eq_zero_linear_dep n Metric.isOpen_ball (convex_ball z₁ r).isPreconnected
          ⟨z₁, Metric.mem_ball_self hr⟩ hdq_ana hW_q with ⟨d, hd_ne, hd_sum⟩
        let Q : ℂ → ℂ := fun w => ∑ i : Fin n, d i * q i.succ w
        have hQ_diff : DifferentiableOn ℂ Q B :=
          DifferentiableOn.fun_sum fun i _ =>
            ((hq_ana i.succ).differentiableOn).const_mul (d i)
        have hQ_deriv : ∀ w ∈ B, deriv Q w = 0 := by
          intro w hw
          have hd' : ∀ i ∈ (Finset.univ : Finset (Fin n)),
              HasDerivAt (fun x => d i * q i.succ x) (d i * deriv (q i.succ) w) w :=
            fun i _ => ((hq_ana i.succ w hw).differentiableAt.hasDerivAt).const_mul (d i)
          rw [(HasDerivAt.fun_sum hd').deriv, hd_sum w hw]
        have hQ_const : ∀ w ∈ B, Q w = Q z₁ := fun w hw =>
          (convex_ball z₁ r).is_const_of_fderivWithin_eq_zero hQ_diff
            (fun x hx => by
              rw [fderivWithin_of_isOpen Metric.isOpen_ball hx]
              ext1
              simp [hQ_deriv x hx])
            hw (Metric.mem_ball_self hr)
        let c : Fin (n + 1) → ℂ := Fin.cases (-Q z₁) d
        have hc_ne : c ≠ 0 := by
          intro hc0; apply hd_ne; ext i; exact congr_fun hc0 i.succ
        refine ⟨c, hc_ne, ?_⟩
        set F : ℂ → ℂ := fun w => ∑ a, c a * g a w
        have hF_ana : AnalyticOnNhd ℂ F U := fun w hw =>
          Finset.analyticAt_fun_sum _ fun a _ => analyticAt_const.mul (hg a w hw)
        have hF_B : ∀ w ∈ B, F w = 0 := by
          intro w hw
          simp only [F, Fin.sum_univ_succ, c, Fin.cases_zero, Fin.cases_succ]
          have hQw := hQ_const w hw
          have hQmul : Q w * g 0 w = ∑ i : Fin n, d i * g i.succ w := by
            simp only [Q, q, Fin.succ_ne_zero, ↓reduceIte, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by
              rw [mul_assoc, div_mul_cancel₀ _ (hBU w hw).2]
          rw [← hQmul, hQw]; ring
        have hF_freq : ∃ᶠ w in 𝓝[≠] z₁, F w = 0 :=
          Filter.Eventually.frequently
            (eventually_nhdsWithin_of_eventually_nhds
              (eventually_of_mem (Metric.ball_mem_nhds z₁ hr) hF_B))
        exact hF_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero hconn hz₁ hF_freq

/-! #### `4 × 4` Wronskian transformation laws -/

noncomputable abbrev wron (g : Fin 4 → ℂ → ℂ) (z : ℂ) : ℂ := wronN g z

lemma wron_linear (B : Matrix (Fin 4) (Fin 4) ℂ) (g : Fin 4 → ℂ → ℂ)
    {z : ℂ} (hg : ∀ b, AnalyticAt ℂ (g b) z) :
    wron (fun a w => ∑ b, B a b * g b w) z = B.det * wron g z := by
  have hlin : ∀ (k : ℕ) (a : Fin 4) {w : ℂ}, (∀ b, AnalyticAt ℂ (g b) w) →
      iteratedDeriv k (fun x => ∑ b, B a b * g b x) w =
        ∑ b, B a b * iteratedDeriv k (g b) w := by
    intro k
    induction k with
    | zero => intro a w _; simp
    | succ m ih =>
        intro a w hgw
        have hev : ∀ᶠ x in 𝓝 w, iteratedDeriv m (fun y => ∑ b, B a b * g b y) x =
            ∑ b, B a b * iteratedDeriv m (g b) x := by
          have hall : ∀ᶠ x in 𝓝 w, ∀ b : Fin 4, AnalyticAt ℂ (g b) x := by
            rw [eventually_all]
            exact fun b => (isOpen_analyticAt ℂ (g b)).mem_nhds (hgw b)
          exact hall.mono fun x hx => ih a hx
        rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hev]
        have hd : ∀ b ∈ (Finset.univ : Finset (Fin 4)),
            HasDerivAt (fun x => B a b * iteratedDeriv m (g b) x)
              (B a b * iteratedDeriv (m + 1) (g b) w) w := by
          intro b _
          rcases Metric.isOpen_iff.mp (isOpen_analyticAt ℂ (g b)) w (hgw b) with ⟨r, hr, hb⟩
          have hda := (analyticOnNhd_iteratedDeriv (fun _ hx => hb hx) m w
            (Metric.mem_ball_self hr)).differentiableAt.hasDerivAt
          rw [← iteratedDeriv_succ] at hda
          exact hda.const_mul (B a b)
        exact (HasDerivAt.fun_sum hd).deriv
  have hmat : (Matrix.of fun a k : Fin 4 => iteratedDeriv k.val (fun w => ∑ b, B a b * g b w) z) =
      B * Matrix.of fun b k : Fin 4 => iteratedDeriv k.val (g b) z := by
    ext a k; simp [Matrix.mul_apply, hlin k.val a hg]
  simp only [wron, wronN, hmat, Matrix.det_mul]

lemma iteratedDeriv_star_comp_star (h : ℂ → ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hh : AnalyticOnNhd ℂ h U) :
    ∀ (k : ℕ) {z : ℂ}, star z ∈ U →
      iteratedDeriv k (fun w => star (h (star w))) z = star (iteratedDeriv k h (star z))
  | 0, _, _ => by simp
  | k + 1, z, hz => by
      have hopen : IsOpen {w : ℂ | star w ∈ U} := hU.preimage continuous_star
      have hev : ∀ᶠ w in 𝓝 z, iteratedDeriv k (fun x => star (h (star x))) w =
          star (iteratedDeriv k h (star w)) :=
        eventually_of_mem (hopen.mem_nhds hz) fun w hw =>
          iteratedDeriv_star_comp_star h hU hh k hw
      rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hev, iteratedDeriv_succ]
      exact (hasDerivAt_star_comp_star
        (analyticOnNhd_iteratedDeriv hh k (star z) hz).differentiableAt.hasDerivAt).deriv

lemma wron_star_comp_star {g : Fin 4 → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : ∀ a, AnalyticOnNhd ℂ (g a) U) {z : ℂ} (hz : star z ∈ U) :
    wron (fun a w => star (g a (star w))) z = star (wron g (star z)) := by
  have hmat : (Matrix.of fun a k : Fin 4 => iteratedDeriv k.val (fun w => star (g a (star w))) z) =
      (Matrix.of fun a k : Fin 4 => iteratedDeriv k.val (g a) (star z)).map (starRingEnd ℂ) := by
    ext a k; simp only [Matrix.of_apply, Matrix.map_apply, ← Complex.star_def]
    exact iteratedDeriv_star_comp_star (g a) hU (hg a) k.val hz
  have hmap : ((Matrix.of fun a k : Fin 4 => iteratedDeriv k.val (g a) (star z)).map star).det =
      star (Matrix.of fun a k : Fin 4 => iteratedDeriv k.val (g a) (star z)).det := by
    exact (RingHom.map_det (starRingEnd ℂ)
      (Matrix.of fun a k : Fin 4 => iteratedDeriv k.val (g a) (star z))).symm
  simp only [wron, wronN, hmat]; exact hmap

lemma wron_comp {g : Fin 4 → ℂ → ℂ} {φ : ℂ → ℂ} {z : ℂ}
    (hφ : AnalyticAt ℂ φ z) (hg : ∀ a, AnalyticAt ℂ (g a) (φ z)) :
    wron (fun a w => g a (φ w)) z = wron g (φ z) * deriv φ z ^ 6 := by
  -- Compute iteratedDeriv k (h ∘ φ) z for k = 0, 1, 2, 3
  set d1 := deriv φ z
  set d2 := iteratedDeriv 2 φ z
  set d3 := iteratedDeriv 3 φ z
  let C : Matrix (Fin 4) (Fin 4) ℂ :=
    !![1, 0, 0, 0;
       0, d1, d2, d3;
       0, 0, d1 ^ 2, 3 * d1 * d2;
       0, 0, 0, d1 ^ 3]
  have hchain : ∀ a : Fin 4, ∀ k : Fin 4,
      iteratedDeriv k.val (fun w => g a (φ w)) z =
        ∑ j : Fin 4, iteratedDeriv j.val (g a) (φ z) * C j k := by
    intro a
    set h := g a
    rcases Metric.isOpen_iff.mp (isOpen_analyticAt ℂ h) (φ z) (hg a) with ⟨rh, hrh, hhB⟩
    rcases Metric.isOpen_iff.mp (isOpen_analyticAt ℂ φ) z hφ with ⟨rφ, hrφ, hφB⟩
    have hpre : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball z rφ ∧ φ w ∈ Metric.ball (φ z) rh :=
      Filter.inter_mem (Metric.ball_mem_nhds z hrφ) (ContinuousAt.preimage_mem_nhds hφ.continuousAt (Metric.ball_mem_nhds (φ z) hrh))
    have hd1 : ∀ᶠ w in 𝓝 z, deriv (fun x => h (φ x)) w = deriv h (φ w) * deriv φ w :=
      hpre.mono fun w ⟨hw1, hw2⟩ =>
        ((hhB hw2).differentiableAt.hasDerivAt.comp w
          (hφB hw1).differentiableAt.hasDerivAt).deriv
    have hdh : ∀ m, ∀ {w}, φ w ∈ Metric.ball (φ z) rh →
        HasDerivAt (iteratedDeriv m h) (iteratedDeriv (m + 1) h (φ w)) (φ w) := fun m {w} hw => by
      have := (analyticOnNhd_iteratedDeriv (fun _ hx => hhB hx) m (φ w) hw).differentiableAt.hasDerivAt
      rwa [← iteratedDeriv_succ] at this
    have hdφ : ∀ m, ∀ {w}, w ∈ Metric.ball z rφ →
        HasDerivAt (iteratedDeriv m φ) (iteratedDeriv (m + 1) φ w) w := fun m {w} hw => by
      have := (analyticOnNhd_iteratedDeriv (fun _ hx => hφB hx) m w hw).differentiableAt.hasDerivAt
      rwa [← iteratedDeriv_succ] at this
    have hd2 : ∀ᶠ w in 𝓝 z, iteratedDeriv 2 (fun x => h (φ x)) w =
        iteratedDeriv 2 h (φ w) * deriv φ w ^ 2 + deriv h (φ w) * iteratedDeriv 2 φ w := by
      filter_upwards [hpre, eventually_eventually_nhds.mpr hd1] with w ⟨hw1, hw2⟩ h1w
      rw [iteratedDeriv_succ, show iteratedDeriv 1 (fun x => h (φ x)) = deriv (fun x => h (φ x))
        from iteratedDeriv_one, Filter.EventuallyEq.deriv_eq h1w]
      have ha1 := (hdh 1 hw2).comp w (hφB hw1).differentiableAt.hasDerivAt
      have hb1 := hdφ 1 hw1
      simp only [iteratedDeriv_one] at ha1 hb1
      exact (ha1.mul hb1).deriv.trans (by simp only [Function.comp_apply]; ring)
    have hd3 : iteratedDeriv 3 (fun x => h (φ x)) z =
        iteratedDeriv 3 h (φ z) * d1 ^ 3 + 3 * iteratedDeriv 2 h (φ z) * d1 * d2 +
          deriv h (φ z) * d3 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hd2]
      have hz1 : z ∈ Metric.ball z rφ := Metric.mem_ball_self hrφ
      have hz2 : φ z ∈ Metric.ball (φ z) rh := Metric.mem_ball_self hrh
      have hpow2 : HasDerivAt (fun x => deriv φ x ^ 2) (2 * deriv φ z * iteratedDeriv 2 φ z) z := by
        have hd1z := hdφ 1 hz1; simp only [iteratedDeriv_one] at hd1z
        have hp := hd1z.pow 2
        have heq' : ((2 : ℕ) : ℂ) * deriv φ z ^ (2 - 1) * iteratedDeriv 2 φ z =
            2 * deriv φ z * iteratedDeriv 2 φ z := by norm_num
        rwa [heq'] at hp
      have hp1 := ((hdh 2 hz2).comp z (hφB hz1).differentiableAt.hasDerivAt).mul hpow2
      have hd1h := hdh 1 hz2; simp only [iteratedDeriv_one] at hd1h
      have hp2 := (hd1h.comp z (hφB hz1).differentiableAt.hasDerivAt).mul (hdφ 2 hz1)
      exact (hp1.add hp2).deriv.trans (by simp only [Function.comp_apply, d1, d2, d3]; ring)
    intro k; fin_cases k
    · simp [C, Fin.sum_univ_four]
    · simp [C, Fin.sum_univ_four, Filter.Eventually.self_of_nhds hd1, d1]
    · simp [C, Fin.sum_univ_four, Filter.Eventually.self_of_nhds hd2, d1, d2, iteratedDeriv_one]; ring
    · rw [Fin.sum_univ_four]
      simp only [C, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl, iteratedDeriv_zero, iteratedDeriv_one]
      change iteratedDeriv 3 (fun x => h (φ x)) z =
        h (φ z) * 0 + deriv h (φ z) * d3 + iteratedDeriv 2 h (φ z) * (3 * d1 * d2) +
          iteratedDeriv 3 h (φ z) * d1 ^ 3
      rw [hd3]; ring
  have hmat : (Matrix.of fun a k : Fin 4 => iteratedDeriv k.val (fun w => g a (φ w)) z) =
      (Matrix.of fun a j : Fin 4 => iteratedDeriv j.val (g a) (φ z)) * C := by
    ext a k; simp [Matrix.mul_apply, hchain a k]
  have hdetC : C.det = d1 ^ 6 := by
    have htri : C.BlockTriangular id := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [C]
    rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_four]
    have c0 : C 0 0 = 1 := rfl; have c1 : C 1 1 = d1 := rfl
    have c2 : C 2 2 = d1 ^ 2 := rfl; have c3 : C 3 3 = d1 ^ 3 := rfl
    rw [c0, c1, c2, c3]; ring
  simp only [wron, wronN, hmat, Matrix.det_mul, hdetC, d1]

/-- For a homogeneous solution `f`, its reduced Wronskian transforms cleanly under every side
    reflection `gphi (sideN P j) (sideC P j)`. -/
lemma sol_wron_gphi {P : Pentagon} {f : Tuple} (hf : IsSolution P 0 f)
    (j : Fin 5) {ζ : ℂ} (hζ : ζ ∈ disk) :
    let g : Fin 4 → ℂ → ℂ := fun a => f a.castSucc
    let φ := gphi (sideN P j) (sideC P j)
    wron g (φ ζ) * deriv φ ζ ^ 6 = star (wron g (star ζ)) := by
  intro g φ
  have hΔ := sideC_sq_lt P j
  have hg : ∀ a : Fin 4, AnalyticOnNhd ℂ (g a) disk :=
    fun a => (hf.1 a.castSucc).analyticOnNhd isOpen_disk
  have hφ_diff : DifferentiableOn ℂ φ disk := fun w hw =>
    (hasDerivAt_gphi hΔ (le_of_lt hw)).differentiableAt.differentiableWithinAt
  have hφ_ana : AnalyticAt ℂ φ ζ := (hφ_diff.analyticOnNhd isOpen_disk) ζ hζ
  rw [← wron_comp hφ_ana (fun a => hg a (φ ζ) (gphi_mem_disk hΔ hζ))]
  have heq : wron (fun a w => g a (φ w)) ζ =
      wron (fun a w => ∑ b : Fin 4, refA j a b * star (g b (star w))) ζ := by
    simp only [wron, wronN]; congr 1; ext a k
    refine Filter.EventuallyEq.iteratedDeriv_eq k.val ?_
    filter_upwards [isOpen_disk.mem_nhds hζ] with w hw
    have := sol_red_refl hf j a (star_mem_disk hw)
    simpa [g, φ, grefl, star_star] using this
  have hst_ana : ∀ b : Fin 4, AnalyticAt ℂ (fun w => star (g b (star w))) ζ := fun b =>
    ((differentiableOn_star_comp_star isOpen_disk (hf.1 b.castSucc)).mono
      (fun w hw => star_mem_disk hw)).analyticOnNhd isOpen_disk ζ hζ
  rw [heq, wron_linear (refA j) _ hst_ana, refA_det_eq_one, one_mul,
    wron_star_comp_star isOpen_disk hg (star_mem_disk hζ)]

/-- Side reality: if `W` satisfies `W (gphi n c ζ) * deriv (gphi n c) ζ ^ 6 = star (W (star ζ))`
    and `γ : ℝ → ℂ` maps into `{w ∈ disk | grefl n c w = w}` with `HasDerivAt γ v t`, then
    `(W (γ t) * v ^ 6).im = 0`. -/
lemma wron_side_im_zero {W : ℂ → ℂ} {n : ℂ} {c : ℝ} (hΔ : c ^ 2 < Complex.normSq n)
    (hrefl : ∀ ζ ∈ disk, W (gphi n c ζ) * deriv (gphi n c) ζ ^ 6 = star (W (star ζ)))
    {γ : ℝ → ℂ} {t : ℝ} {v : ℂ} (hγ : HasDerivAt γ v t)
    (hmem : γ t ∈ disk) (hfix : ∀ᶠ s in 𝓝 t, grefl n c (γ s) = γ s) :
    (W (γ t) * v ^ 6).im = 0 := by
  have hdφ : HasDerivAt (gphi n c) (deriv (gphi n c) (star (γ t))) (star (γ t)) :=
    (hasDerivAt_gphi hΔ (le_of_lt (star_mem_disk hmem))).differentiableAt.hasDerivAt
  -- Differentiate s ↦ gphi n c (star (γ s)) at t using ℝ-derivative
  have hst : HasDerivAt (fun s : ℝ => star (γ s)) (star v) t := by
    rw [hasDerivAt_iff_tendsto_slope_zero] at hγ ⊢
    refine ((continuous_star.tendsto v).comp hγ).congr' (Eventually.of_forall fun s => ?_)
    dsimp only [Function.comp_apply]
    rw [Complex.real_smul, Complex.real_smul, star_mul, star_sub, mul_comm,
      show star ((s⁻¹ : ℝ) : ℂ) = ((s⁻¹ : ℝ) : ℂ) from Complex.conj_ofReal _]
  have hcomp : HasDerivAt (fun s : ℝ => gphi n c (star (γ s)))
      (deriv (gphi n c) (star (γ t)) * star v) t := by
    have h := hdφ.scomp t hst
    rw [smul_eq_mul, mul_comm] at h
    exact h
  have hv_eq : deriv (gphi n c) (star (γ t)) * star v = v :=
    (hcomp.congr_of_eventuallyEq (Filter.EventuallyEq.symm hfix)).unique hγ
  have h1 := hrefl (star (γ t)) (star_mem_disk hmem)
  have hfix0 : gphi n c (star (γ t)) = γ t := hfix.self_of_nhds
  rw [star_star, hfix0] at h1
  apply im_zero_iff_eq_star.mpr
  calc W (γ t) * v ^ 6
      = W (γ t) * (deriv (gphi n c) (star (γ t)) * star v) ^ 6 := by
        exact congr_arg (fun x => W (γ t) * x ^ 6) hv_eq.symm
    _ = (W (γ t) * deriv (gphi n c) (star (γ t)) ^ 6) * star (v ^ 6) := by
        rw [mul_pow, star_pow]; ring
    _ = star (W (γ t)) * star (v ^ 6) := by rw [h1]
    _ = star (W (γ t) * v ^ 6) := by rw [star_mul, mul_comm]

/-! #### Vertex vanishing order `≥ 6` -/

lemma analytic_factor_zero_pow {u : ℂ → ℂ} (hu : AnalyticOnNhd ℂ u disk) :
    ∀ (m : ℕ), (∀ k < m, iteratedDeriv k u 0 = 0) →
      ∃ v : ℂ → ℂ, AnalyticOnNhd ℂ v disk ∧ ∀ ζ ∈ disk, u ζ = ζ ^ m * v ζ
  | 0, _ => ⟨u, hu, fun _ _ => by simp⟩
  | m + 1, h0 => by
      have hp0 : (0 : ℂ) ∈ disk := by simp [disk]
      have hds : AnalyticOnNhd ℂ (dslope u 0) disk :=
        ((Complex.differentiableOn_dslope (isOpen_disk.mem_nhds hp0)).mpr
          hu.differentiableOn).analyticOnNhd isOpen_disk
      have hu_eq : ∀ ζ, u ζ = ζ * dslope u 0 ζ := fun ζ => by
        have hu0 : u 0 = 0 := by simpa using h0 0 (Nat.zero_lt_succ m)
        have := sub_smul_dslope u 0 ζ
        simp only [sub_zero, hu0, smul_eq_mul] at this
        exact this.symm
      have hderivs : ∀ k < m, iteratedDeriv k (dslope u 0) 0 = 0 := by
        intro k hk
        have hleib : iteratedDeriv (k + 1) u 0 =
            (k + 1 : ℂ) * iteratedDeriv k (dslope u 0) 0 := by
          have hid : AnalyticOnNhd ℂ (fun ζ : ℂ => ζ) disk := fun _ _ => analyticAt_id
          have hiter : ∀ n : ℕ, ∀ ζ ∈ disk,
              iteratedDeriv (n + 1) (fun w => w * dslope u 0 w) ζ =
                ζ * iteratedDeriv (n + 1) (dslope u 0) ζ +
                  ((n + 1 : ℕ) : ℂ) * iteratedDeriv n (dslope u 0) ζ := by
            intro n; induction n with
            | zero =>
                intro ζ hζ; simp only [zero_add, iteratedDeriv_one, iteratedDeriv_zero,
                  Nat.cast_one, one_mul]
                have hmul : HasDerivAt (fun w => w * dslope u 0 w)
                    (1 * dslope u 0 ζ + ζ * deriv (dslope u 0) ζ) ζ :=
                  (hasDerivAt_id ζ).mul (hds ζ hζ).differentiableAt.hasDerivAt
                rw [hmul.deriv]; ring
            | succ n ih =>
                intro ζ hζ
                have hev : ∀ᶠ w in 𝓝 ζ,
                    iteratedDeriv (n + 1) (fun x => x * dslope u 0 x) w =
                      w * iteratedDeriv (n + 1) (dslope u 0) w +
                        ((n + 1 : ℕ) : ℂ) * iteratedDeriv n (dslope u 0) w :=
                  eventually_of_mem (isOpen_disk.mem_nhds hζ) (ih ·)
                rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hev]
                have hd1 := (analyticOnNhd_iteratedDeriv hds (n + 1) ζ hζ).differentiableAt.hasDerivAt
                have hd0 := (analyticOnNhd_iteratedDeriv hds n ζ hζ).differentiableAt.hasDerivAt
                rw [← iteratedDeriv_succ] at hd1 hd0
                have hadd : HasDerivAt (fun w => w * iteratedDeriv (n + 1) (dslope u 0) w +
                    ((n + 1 : ℕ) : ℂ) * iteratedDeriv n (dslope u 0) w)
                    ((1 * iteratedDeriv (n + 1) (dslope u 0) ζ + ζ * iteratedDeriv (n + 2) (dslope u 0) ζ) +
                      ((n + 1 : ℕ) : ℂ) * iteratedDeriv (n + 1) (dslope u 0) ζ) ζ :=
                  ((hasDerivAt_id ζ).mul hd1).add (hd0.const_mul ((n + 1 : ℕ) : ℂ))
                rw [hadd.deriv]
                push_cast; ring
          have hcong : (fun w => w * dslope u 0 w) = u := funext fun w => (hu_eq w).symm
          have := hiter k 0 hp0
          rw [hcong, zero_mul, zero_add] at this
          simpa only [Nat.cast_add, Nat.cast_one] using this
        have h0k := h0 (k + 1) (Nat.succ_lt_succ hk)
        rw [hleib] at h0k
        exact (mul_eq_zero.mp h0k).resolve_left (by exact_mod_cast Nat.succ_ne_zero k)
      rcases analytic_factor_zero_pow hds m hderivs with ⟨v, hv, hveq⟩
      exact ⟨v, hv, fun ζ hζ => by rw [hu_eq ζ, hveq ζ hζ, pow_succ']; ring⟩

lemma iteratedDeriv_zero_pow_mul {v : ℂ → ℂ} (hv : AnalyticOnNhd ℂ v disk) :
    ∀ (k m : ℕ), ∃ w : ℂ → ℂ, AnalyticOnNhd ℂ w disk ∧
      ∀ ζ ∈ disk, iteratedDeriv k (fun x => x ^ m * v x) ζ = ζ ^ (m - k) * w ζ
  | 0, m => ⟨v, hv, fun _ _ => by simp⟩
  | k + 1, m => by
      rcases iteratedDeriv_zero_pow_mul hv k m with ⟨w, hw, hweq⟩
      by_cases hmk : m - k = 0
      · refine ⟨deriv w, hw.deriv, fun ζ hζ => ?_⟩
        have hev : ∀ᶠ x in 𝓝 ζ, iteratedDeriv k (fun y => y ^ m * v y) x = w x := by
          filter_upwards [isOpen_disk.mem_nhds hζ] with x hx
          simp [hweq x hx, hmk]
        simp [show m - (k + 1) = 0 by omega, iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hev]
      · rcases Nat.exists_eq_succ_of_ne_zero hmk with ⟨r, hr⟩
        refine ⟨fun x => ((r + 1 : ℕ) : ℂ) * w x + x * deriv w x,
          fun x hx => (analyticAt_const.mul (hw x hx)).add (analyticAt_id.mul (hw.deriv x hx)),
          fun ζ hζ => ?_⟩
        have hev : ∀ᶠ x in 𝓝 ζ, iteratedDeriv k (fun y => y ^ m * v y) x = x ^ (r + 1) * w x := by
          filter_upwards [isOpen_disk.mem_nhds hζ] with x hx
          rw [hweq x hx, hr]
        rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hev, show m - (k + 1) = r by omega]
        have hd : HasDerivAt (fun x => x ^ (r + 1) * w x)
            (((r + 1 : ℕ) : ℂ) * ζ ^ r * w ζ + ζ ^ (r + 1) * deriv w ζ) ζ := by
          exact (hasDerivAt_pow (r + 1) ζ).mul (hw ζ hζ).differentiableAt.hasDerivAt
        rw [hd.deriv]; ring

lemma tau_covariant_iteratedDeriv_zero {u : ℂ → ℂ} (hu : AnalyticOnNhd ℂ u disk)
    (hcov : ∀ ζ ∈ disk, u (tau * ζ) = tau * u ζ) :
    ∀ k : ℕ, tau ^ k ≠ tau → iteratedDeriv k u 0 = 0 := by
  have hchain : ∀ k : ℕ, ∀ ζ ∈ disk,
      iteratedDeriv k (fun w => u (tau * w)) ζ = tau ^ k * iteratedDeriv k u (tau * ζ) := by
    intro k; induction k with
    | zero => intro ζ _; simp
    | succ m ih =>
        intro ζ hζ
        have hev : ∀ᶠ w in 𝓝 ζ, iteratedDeriv m (fun x => u (tau * x)) w =
            tau ^ m * iteratedDeriv m u (tau * w) :=
          eventually_of_mem (isOpen_disk.mem_nhds hζ) (ih ·)
        rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hev]
        have htζ : tau * ζ ∈ disk := by simpa [disk, norm_mul, norm_tau] using hζ
        have hdu := (analyticOnNhd_iteratedDeriv hu m (tau * ζ) htζ).differentiableAt.hasDerivAt
        rw [← iteratedDeriv_succ] at hdu
        have hcomp := (hdu.comp ζ ((hasDerivAt_id ζ).const_mul tau)).const_mul (tau ^ m)
        exact hcomp.deriv.trans (by ring)
  have hlin : ∀ k : ℕ, ∀ ζ ∈ disk,
      iteratedDeriv k (fun w => tau * u w) ζ = tau * iteratedDeriv k u ζ := by
    intro k; induction k with
    | zero => intro ζ _; simp
    | succ m ih =>
        intro ζ hζ
        have hev : ∀ᶠ w in 𝓝 ζ, iteratedDeriv m (fun x => tau * u x) w =
            tau * iteratedDeriv m u w :=
          eventually_of_mem (isOpen_disk.mem_nhds hζ) (ih ·)
        rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hev, iteratedDeriv_succ]
        exact ((analyticOnNhd_iteratedDeriv hu m ζ hζ).differentiableAt.hasDerivAt.const_mul
          tau).deriv
  intro k hk
  have hp0 : (0 : ℂ) ∈ disk := by simp [disk]
  have heq : iteratedDeriv k (fun w => u (tau * w)) 0 = iteratedDeriv k (fun w => tau * u w) 0 :=
    Filter.EventuallyEq.iteratedDeriv_eq k (eventually_of_mem (isOpen_disk.mem_nhds hp0) hcov)
  rw [hchain k 0 hp0, mul_zero, hlin k 0 hp0] at heq
  exact (mul_eq_zero.mp (show (tau ^ k - tau) * iteratedDeriv k u 0 = 0 by
    linear_combination heq)).resolve_left (sub_ne_zero.mpr hk)

lemma tau_pow_ne_tau {k : ℕ} (hk : k % 3 ≠ 1) : tau ^ k ≠ tau := by
  have hmod : tau ^ k = tau ^ (k % 3) := by
    conv_lhs => rw [← Nat.div_add_mod k 3]
    rw [pow_add, pow_mul, tau_cubed, one_pow, one_mul]
  rw [hmod]
  have hcases : k % 3 = 0 ∨ k % 3 = 2 := by omega
  rcases hcases with h0 | h2
  · rw [h0, pow_zero]; exact tau_ne_one.symm
  · rw [h2]; intro h
    have : tau = 1 := mul_left_cancel₀ tau_ne_zero (by simpa [sq] using h)
    exact tau_ne_one this

/-- Given 3 functions on `disk` satisfying `q r (tau * ζ) = tau * q r ζ`, there is an invertible
    `3 × 3` matrix `C` eliminating `q'` and `q''''` at `0` in rows `1, 2` and row `2`. -/
lemma elim_three_covariant (q : Fin 3 → ℂ → ℂ) :
    ∃ C : Matrix (Fin 3) (Fin 3) ℂ, C.det ≠ 0 ∧
      (deriv (fun w => ∑ s, C 1 s * q s w) 0 = 0 ∨
        ¬ ∀ s, DifferentiableAt ℂ (q s) 0) ∧
      ((∀ s, AnalyticOnNhd ℂ (q s) disk) →
        deriv (fun w => ∑ s, C 1 s * q s w) 0 = 0 ∧
        deriv (fun w => ∑ s, C 2 s * q s w) 0 = 0 ∧
        iteratedDeriv 4 (fun w => ∑ s, C 2 s * q s w) 0 = 0) := by
  -- Construct invertible C with C * a having entries 1, 2 equal to 0, then eliminate entry 2 of b
  let a : Fin 3 → ℂ := fun s => deriv (q s) 0
  have step1 : ∃ B : Matrix (Fin 3) (Fin 3) ℂ, B.det ≠ 0 ∧
      (∑ s, B 1 s * a s) = 0 ∧ (∑ s, B 2 s * a s) = 0 := by
    by_cases ha0 : a 0 ≠ 0
    · refine ⟨!![1, 0, 0; -a 1 / a 0, 1, 0; -a 2 / a 0, 0, 1], ?_, ?_, ?_⟩
      · simp [Matrix.det_fin_three]
      · simp [Fin.sum_univ_three]; field_simp [ha0]; ring
      · simp [Fin.sum_univ_three]; field_simp [ha0]; ring
    · push Not at ha0
      by_cases ha1 : a 1 ≠ 0
      · refine ⟨!![0, 1, 0; 1, 0, 0; 0, -a 2 / a 1, 1], ?_, ?_, ?_⟩
        · simp [Matrix.det_fin_three]
        · simp [Fin.sum_univ_three, ha0]
        · simp [Fin.sum_univ_three, ha0]; field_simp [ha1]; ring
      · push Not at ha1
        refine ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], ?_, ?_, ?_⟩
        · simp [Matrix.det_fin_three]
        · simp [Fin.sum_univ_three, ha0]
        · simp [Fin.sum_univ_three, ha1]
  rcases step1 with ⟨B, hBdet, hB1, hB2⟩
  let b : Fin 3 → ℂ := fun r => ∑ s, B r s * iteratedDeriv 4 (q s) 0
  have step2 : ∃ E : Matrix (Fin 3) (Fin 3) ℂ, E.det ≠ 0 ∧
      E 1 0 = 0 ∧ E 2 0 = 0 ∧ (∑ r, E 2 r * b r) = 0 := by
    by_cases hb1 : b 1 ≠ 0
    · refine ⟨!![1, 0, 0; 0, 1, 0; 0, -b 2 / b 1, 1], ?_, rfl, rfl, ?_⟩
      · simp [Matrix.det_fin_three]
      · simp [Fin.sum_univ_three]; field_simp [hb1]; ring
    · push Not at hb1
      exact ⟨!![1, 0, 0; 0, 0, 1; 0, 1, 0], by simp [Matrix.det_fin_three], rfl, rfl,
        by simp [Fin.sum_univ_three, hb1]⟩
  rcases step2 with ⟨E, hEdet, hE10, hE20, hEb2⟩
  refine ⟨E * B, by rw [Matrix.det_mul]; exact mul_ne_zero hEdet hBdet, ?_, ?_⟩
  · by_cases hd : ∀ s, DifferentiableAt ℂ (q s) 0
    · left
      have hdsum : HasDerivAt (fun w => ∑ s, (E * B) 1 s * q s w)
          (∑ s, (E * B) 1 s * a s) 0 :=
        HasDerivAt.fun_sum fun s _ => (hd s).hasDerivAt.const_mul _
      rw [hdsum.deriv]
      calc ∑ s, (E * B) 1 s * a s
          = ∑ r, E 1 r * ∑ s, B r s * a s := by
            simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm
        _ = 0 := by simp only [Fin.sum_univ_three, Fin.isValue] at hB1 hB2 ⊢; rw [hE10, hB1, hB2]; ring
    · exact Or.inr hd
  · intro hq
    have hp0 : (0 : ℂ) ∈ disk := by simp [disk]
    have hd1 : ∀ i : Fin 3, deriv (fun w => ∑ s, (E * B) i s * q s w) 0 =
        ∑ r, E i r * ∑ s, B r s * a s := by
      intro i
      rw [(HasDerivAt.fun_sum fun s _ =>
        ((hq s 0 hp0).differentiableAt.hasDerivAt.const_mul ((E * B) i s))).deriv]
      simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    have hd4 : iteratedDeriv 4 (fun w => ∑ s, (E * B) 2 s * q s w) 0 = ∑ r, E 2 r * b r := by
      have hlin : ∀ k : ℕ, ∀ z ∈ disk,
          iteratedDeriv k (fun w => ∑ s, (E * B) 2 s * q s w) z =
            ∑ s, (E * B) 2 s * iteratedDeriv k (q s) z := by
        intro k; induction k with
        | zero => intro z _; simp
        | succ m ih =>
            intro z hz
            rw [iteratedDeriv_succ,
              Filter.EventuallyEq.deriv_eq (eventually_of_mem (isOpen_disk.mem_nhds hz) (ih ·))]
            exact (HasDerivAt.fun_sum fun s _ => by
              have h := (analyticOnNhd_iteratedDeriv (hq s) m z hz).differentiableAt.hasDerivAt
              rw [← iteratedDeriv_succ] at h
              exact h.const_mul _).deriv
      rw [hlin 4 0 hp0]
      simp only [b, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    refine ⟨?_, ?_, ?_⟩
    · rw [hd1 1, Fin.sum_univ_three, hE10, hB1, hB2]; ring
    · rw [hd1 2, Fin.sum_univ_three, hE20, hB1, hB2]; ring
    · rw [hd4, hEb2]

/-- At every vertex `p = poincare (P.vertex i)` of `P`, the reduced Wronskian vanishes to order
    at least `6`: `wron g z = (z - p) ^ 6 * V z` for some `V` analytic on `disk`. -/
lemma sol_wron_vertex_order6 {P : Pentagon} {f : Tuple} (hf : IsSolution P 0 f) (i : Fin 5) :
    let g : Fin 4 → ℂ → ℂ := fun a => f a.castSucc
    let p := poincare (P.vertex i)
    ∃ V : ℂ → ℂ, AnalyticOnNhd ℂ V disk ∧
      ∀ z ∈ disk, wron g z = (z - p) ^ 6 * V z := by
  intro g p
  have hp : p ∈ disk := poincare_mem_disk (P.vertex_mem i)
  have hg : ∀ a : Fin 4, AnalyticOnNhd ℂ (g a) disk :=
    fun a => (hf.1 a.castSucc).analyticOnNhd isOpen_disk
  have hmob_diff : DifferentiableOn ℂ (mob p) disk := fun ζ hζ =>
    (hasDerivAt_mob hp (le_of_lt hζ)).differentiableAt.differentiableWithinAt
  have hmob_ana : AnalyticOnNhd ℂ (mob p) disk := hmob_diff.analyticOnNhd isOpen_disk
  -- Define h k ζ = f k (mob p ζ) on disk
  let h : Fin 5 → ℂ → ℂ := fun k ζ => f k (mob p ζ)
  have hh_ana : ∀ k, AnalyticOnNhd ℂ (h k) disk := fun k ζ hζ =>
    ((hf.1 k).analyticOnNhd isOpen_disk (mob p ζ) (mob_mem_disk hp hζ)).comp (hmob_ana ζ hζ)
  have hh_rot : ∀ k, ∀ ζ ∈ disk,
      h k (tau * ζ) = tau * h k ζ - (1 - tau) * alphaFn i (fun l => h l ζ) * eigVec i k := by
    intro k ζ hζ
    exact (sol_vertex_rot hf i k hζ).trans
      (rotM_apply_zero_sum i (hf.2.1 (mob p ζ) (mob_mem_disk hp hζ)) k)
  -- Define 3 tau-covariant combinations q : Fin 3 → ℂ → ℂ and 1 invariant q0
  let q0 : ℂ → ℂ := fun ζ => h (i + 1) ζ + h (i + 3) ζ
  let q : Fin 3 → ℂ → ℂ := ![h i, h (i + 4), fun ζ => h (i + 1) ζ - star tau * h (i + 2) ζ]
  have hq_ana : ∀ s : Fin 3, AnalyticOnNhd ℂ (q s) disk := by
    intro s; fin_cases s
    · exact hh_ana i
    · exact hh_ana (i + 4)
    · exact fun ζ hζ => (hh_ana (i + 1) ζ hζ).sub (analyticAt_const.mul (hh_ana (i + 2) ζ hζ))
  have hq_cov : ∀ s : Fin 3, ∀ ζ ∈ disk, q s (tau * ζ) = tau * q s ζ := by
    intro s ζ hζ
    have hi0 : eigVec i i = 0 := by fin_cases i <;> simp [eigVec]
    have hi4 : eigVec i (i + 4) = 0 := by fin_cases i <;> simp [eigVec]
    have hi1 : eigVec i (i + 1) = star tau := by fin_cases i <;> simp [eigVec]
    have hi2 : eigVec i (i + 2) = 1 := by fin_cases i <;> simp [eigVec]
    fin_cases s
    · simpa [q, hi0] using hh_rot i ζ hζ
    · simpa [q, hi4] using hh_rot (i + 4) ζ hζ
    · change h (i + 1) (tau * ζ) - star tau * h (i + 2) (tau * ζ) =
        tau * (h (i + 1) ζ - star tau * h (i + 2) ζ)
      rw [hh_rot (i + 1) ζ hζ, hh_rot (i + 2) ζ hζ, hi1, hi2]; ring
  rcases elim_three_covariant q with ⟨C, _hCdet, _, hCelim⟩
  rcases hCelim hq_ana with ⟨hd1_1, hd1_2, hd4_2⟩
  let r : Fin 4 → ℂ → ℂ := Fin.cases q0 (fun s ζ => ∑ t, C s t * q t ζ)
  have hr_ana : ∀ a : Fin 4, AnalyticOnNhd ℂ (r a) disk := by
    intro a; refine Fin.cases ?_ ?_ a
    · exact fun ζ hζ => (hh_ana (i + 1) ζ hζ).add (hh_ana (i + 3) ζ hζ)
    · intro s ζ hζ; dsimp only [r, Fin.cases_succ]
      exact Finset.analyticAt_fun_sum _ fun t _ => analyticAt_const.mul (hq_ana t ζ hζ)
  have hr_cov : ∀ s : Fin 3, ∀ ζ ∈ disk, r s.succ (tau * ζ) = tau * r s.succ ζ := by
    intro s ζ hζ
    simp only [r, Fin.cases_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by rw [hq_cov t ζ hζ]; ring
  -- Row orders: ord : Fin 4 → ℕ := ![0, 1, 4, 7]
  let ord : Fin 4 → ℕ := ![0, 1, 4, 7]
  have hr_ord : ∀ a : Fin 4, ∃ v : ℂ → ℂ, AnalyticOnNhd ℂ v disk ∧
      ∀ ζ ∈ disk, r a ζ = ζ ^ ord a * v ζ := by
    intro a; refine analytic_factor_zero_pow (hr_ana a) (ord a) fun k hk => ?_
    fin_cases a
    · simp [ord] at hk
    · have hk0 : k = 0 := by simp [ord] at hk; omega
      subst hk0
      exact tau_covariant_iteratedDeriv_zero (hr_ana (Fin.succ 0)) (hr_cov 0) 0 (tau_pow_ne_tau (by omega))
    · have hk4 : k < 4 := hk
      by_cases hk1 : k = 1
      · subst hk1; rw [iteratedDeriv_one]; exact hd1_1
      · exact tau_covariant_iteratedDeriv_zero (hr_ana (Fin.succ 1)) (hr_cov 1) k (tau_pow_ne_tau (by omega))
    · have hk7 : k < 7 := hk
      by_cases hk1 : k = 1
      · subst hk1; rw [iteratedDeriv_one]; exact hd1_2
      · by_cases hk4 : k = 4
        · subst hk4; exact hd4_2
        · exact tau_covariant_iteratedDeriv_zero (hr_ana (Fin.succ 2)) (hr_cov 2) k (tau_pow_ne_tau (by omega))
  choose v hv hveq using hr_ord
  have hcell : ∀ a k : Fin 4, ∃ w : ℂ → ℂ, AnalyticOnNhd ℂ w disk ∧
      ∀ ζ ∈ disk, iteratedDeriv k.val (r a) ζ = ζ ^ (ord a - k.val) * w ζ := by
    intro a k
    rcases iteratedDeriv_zero_pow_mul (hv a) k.val (ord a) with ⟨w, hw, hweq⟩
    refine ⟨w, hw, fun ζ hζ => ?_⟩
    rw [← hweq ζ hζ]
    exact Filter.EventuallyEq.iteratedDeriv_eq k.val
      (eventually_of_mem (isOpen_disk.mem_nhds hζ) (hveq a ·))
  choose w hw hweq using hcell
  -- Express g a (mob p ζ) as linear combination of r b ζ (since C is invertible)
  let Cinv : Matrix (Fin 3) (Fin 3) ℂ := C⁻¹
  have hCinv : Cinv * C = 1 := Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr _hCdet)
  have hq_from_r : ∀ (t : Fin 3) (ζ : ℂ), q t ζ = ∑ s : Fin 3, Cinv t s * r s.succ ζ := by
    intro t ζ
    have : (∑ s : Fin 3, Cinv t s * ∑ u : Fin 3, C s u * q u ζ) =
        ∑ u : Fin 3, (Cinv * C) t u * q u ζ := by
      simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    simp only [r, Fin.cases_succ, this, hCinv, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  -- Reconstruct h k ζ from (q0 ζ, q 0 ζ, q 1 ζ, q 2 ζ) using ∑ h = 0
  let Lq : Fin 5 → Fin 4 → ℂ := fun k =>
    if k = i then ![0, 1, 0, 0]
    else if k = i + 4 then ![0, 0, 1, 0]
    else if k = i + 2 then ![-1, -1, -1, 0]
    else if k = i + 1 then ![-star tau, -star tau, -star tau, 1]
    else ![1 + star tau, star tau, star tau, -1]
  have hh_from_q : ∀ k : Fin 5, ∀ ζ ∈ disk,
      h k ζ = Lq k 0 * q0 ζ + ∑ t : Fin 3, Lq k t.succ * q t ζ := by
    intro k ζ hζ
    have hsum : (∑ l, h l ζ) = 0 := hf.2.1 (mob p ζ) (mob_mem_disk hp hζ)
    have h2 : h (i + 2) ζ = -(q0 ζ + h i ζ + h (i + 4) ζ) := by
      have : (∑ l, h l ζ) = h i ζ + h (i + 1) ζ + h (i + 2) ζ + h (i + 3) ζ + h (i + 4) ζ := by
        fin_cases i <;> simp [Fin.sum_univ_five] <;> ring
      rw [this] at hsum; simp only [q0]; linear_combination hsum
    have h1 : h (i + 1) ζ = q 2 ζ - star tau * (q0 ζ + h i ζ + h (i + 4) ζ) := by
      have : q 2 ζ = h (i + 1) ζ - star tau * h (i + 2) ζ := rfl
      rw [h2] at this; linear_combination -this
    have h3 : h (i + 3) ζ = (1 + star tau) * q0 ζ + star tau * h i ζ +
        star tau * h (i + 4) ζ - q 2 ζ := by
      have : h (i + 3) ζ = q0 ζ - h (i + 1) ζ := by simp [q0]
      rw [this, h1]; ring
    have hcases : k = i ∨ k = i + 4 ∨ k = i + 2 ∨ k = i + 1 ∨ k = i + 3 := by
      have hk : k = i + (k - i) := by abel
      generalize k - i = d at hk; subst hk; fin_cases d <;> simp
    have hne : i + 4 ≠ i ∧ i + 2 ≠ i ∧ i + 2 ≠ i + 4 ∧ i + 1 ≠ i ∧ i + 1 ≠ i + 4 ∧
        i + 1 ≠ i + 2 ∧ i + 3 ≠ i ∧ i + 3 ≠ i + 4 ∧ i + 3 ≠ i + 2 ∧ i + 3 ≠ i + 1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;>
        first
        | exact absurd (congr_arg Fin.val (add_eq_left.mp e)) (by norm_num)
        | exact absurd (congr_arg Fin.val (add_left_cancel e)) (by norm_num)
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · simp [Lq, q, Fin.sum_univ_three]
    · simp [Lq, q, hne, Fin.sum_univ_three]
    · simp [Lq, q, hne, Fin.sum_univ_three, h2]; ring
    · have hL : Lq (i + 1) = ![-star tau, -star tau, -star tau, 1] := by simp only [Lq, hne, ↓reduceIte]
      rw [hL, Fin.sum_univ_three]
      change h (i + 1) ζ = -star tau * q0 ζ + (-star tau * h i ζ + -star tau * h (i + 4) ζ + 1 * q 2 ζ)
      rw [h1]; ring
    · have hL : Lq (i + 3) = ![1 + star tau, star tau, star tau, -1] := by simp only [Lq, hne, ↓reduceIte]
      rw [hL, Fin.sum_univ_three]
      change h (i + 3) ζ = (1 + star tau) * q0 ζ + (star tau * h i ζ + star tau * h (i + 4) ζ + -1 * q 2 ζ)
      rw [h3]; ring
  let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun a b =>
    Fin.cases (Lq a.castSucc 0) (fun s => ∑ t : Fin 3, Lq a.castSucc t.succ * Cinv t s) b
  have hg_from_r : ∀ a : Fin 4, ∀ ζ ∈ disk, g a (mob p ζ) = ∑ b : Fin 4, M a b * r b ζ := by
    intro a ζ hζ
    change h a.castSucc ζ = _
    rw [hh_from_q a.castSucc ζ hζ, Fin.sum_univ_succ]
    have h0' : M a 0 * r 0 ζ = Lq a.castSucc 0 * q0 ζ := rfl
    have hs' : ∀ s : Fin 3, M a s.succ * r s.succ ζ =
        (∑ t : Fin 3, Lq a.castSucc t.succ * Cinv t s) * r s.succ ζ := fun _ => rfl
    refine congr_arg₂ (· + ·) h0'.symm ?_
    trans ∑ s : Fin 3, (∑ t : Fin 3, Lq a.castSucc t.succ * Cinv t s) * r s.succ ζ
    · calc ∑ t : Fin 3, Lq a.castSucc t.succ * q t ζ
          = ∑ t : Fin 3, ∑ s : Fin 3, Lq a.castSucc t.succ * Cinv t s * r s.succ ζ := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [hq_from_r t ζ, Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => by ring
        _ = ∑ s : Fin 3, ∑ t : Fin 3, Lq a.castSucc t.succ * Cinv t s * r s.succ ζ :=
            Finset.sum_comm
        _ = ∑ s : Fin 3, (∑ t : Fin 3, Lq a.castSucc t.succ * Cinv t s) * r s.succ ζ :=
            Finset.sum_congr rfl fun s _ => (Finset.sum_mul _ _ _).symm
    · exact Finset.sum_congr rfl fun s _ => (hs' s).symm

  -- Show wron r ζ = ζ ^ 6 * U ζ on disk
  have hexp_ge : ∀ σ : Equiv.Perm (Fin 4), 6 ≤ ∑ a : Fin 4, (ord a - (σ a).val) := by
    intro σ
    have hsum_σ : (∑ a : Fin 4, (σ a).val) = 6 := by
      rw [Equiv.sum_comp σ (fun k : Fin 4 => k.val)]; simp [Fin.sum_univ_four]
    have h1 : (σ 0).val + (σ 1).val + (σ 2).val + (σ 3).val = 6 := by
      simpa [Fin.sum_univ_four, add_assoc] using hsum_σ
    rw [Fin.sum_univ_four]
    change 6 ≤ 0 - (σ 0).val + (1 - (σ 1).val) + (4 - (σ 2).val) + (7 - (σ 3).val)
    have : (σ 1).val < 4 := (σ 1).isLt
    have : (σ 2).val < 4 := (σ 2).isLt
    have : (σ 3).val < 4 := (σ 3).isLt
    omega
  let U : ℂ → ℂ := fun ζ =>
    M.det * ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) •
      (ζ ^ ((∑ a : Fin 4, (ord a - (σ a).val)) - 6) * ∏ a : Fin 4, w a (σ a) ζ)
  have hU_ana : AnalyticOnNhd ℂ U disk := by
    intro ζ hζ
    refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun σ _ => ?_)
    have hpr : AnalyticAt ℂ (fun x => ∏ a : Fin 4, w a (σ a) x) ζ := by
      simp only [Fin.prod_univ_four]
      exact (((hw 0 (σ 0) ζ hζ).mul (hw 1 (σ 1) ζ hζ)).mul (hw 2 (σ 2) ζ hζ)).mul
        (hw 3 (σ 3) ζ hζ)
    have : (fun x => (Equiv.Perm.sign σ : ℤ) •
        (x ^ ((∑ a : Fin 4, (ord a - (σ a).val)) - 6) * ∏ a : Fin 4, w a (σ a) x)) =
        fun x => ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (x ^ ((∑ a : Fin 4, (ord a - (σ a).val)) - 6) * ∏ a : Fin 4, w a (σ a) x) := by
      ext x; simp [zsmul_eq_mul]
    rw [this]; exact analyticAt_const.mul ((analyticAt_id.pow _).mul hpr)
  have hwron_mob : ∀ ζ ∈ disk, wron g (mob p ζ) * deriv (mob p) ζ ^ 6 = ζ ^ 6 * U ζ := by
    intro ζ hζ
    rw [← wron_comp (hmob_ana ζ hζ) (fun a => hg a _ (mob_mem_disk hp hζ))]
    have heq : wron (fun a x => g a (mob p x)) ζ = wron (fun a x => ∑ b, M a b * r b x) ζ := by
      simp only [wron, wronN]; congr 1; ext a k
      exact Filter.EventuallyEq.iteratedDeriv_eq k.val
        (eventually_of_mem (isOpen_disk.mem_nhds hζ) (hg_from_r a ·))
    rw [heq, wron_linear M r (fun b => hr_ana b ζ hζ)]
    simp only [U, wron, wronN, Matrix.det_apply', Matrix.of_apply]
    rw [← mul_assoc, mul_comm (ζ ^ 6), mul_assoc]; congr 1
    rw [Finset.mul_sum]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin 4)))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hsum_eq : (∑ a : Fin 4, (ord a - (σ⁻¹ a).val)) = ∑ i : Fin 4, (ord (σ i) - i.val) := by
      rw [← Equiv.sum_comp σ]; refine Finset.sum_congr rfl fun i _ => by simp
    have hpr_eq : (∏ a : Fin 4, w a (σ⁻¹ a) ζ) = ∏ i : Fin 4, w (σ i) i ζ := by
      rw [← Equiv.prod_comp σ]; refine Finset.prod_congr rfl fun i _ => by simp
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, zsmul_eq_mul, hweq _ _ ζ hζ,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hpr_eq]
    have hge : 6 ≤ ∑ i : Fin 4, (ord (σ i) - i.val) := hsum_eq ▸ hexp_ge σ⁻¹
    rw [hsum_eq]
    have hpow : ζ ^ 6 * ζ ^ ((∑ i : Fin 4, (ord (σ i) - i.val)) - 6) =
        ζ ^ (∑ i : Fin 4, (ord (σ i) - i.val)) := by
      rw [← pow_add, Nat.add_sub_of_le hge]
    rw [← hpow]; ring
  -- Substitute ζ = mobInv p z = (z - p) / (1 - star p * z)
  have hp1_ne : ((1 - Complex.normSq p : ℝ) : ℂ) ≠ 0 := by
    have := mem_disk_iff_normSq.mp hp
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  let V : ℂ → ℂ := fun z =>
    U (mobInv p z) * (1 + star p * mobInv p z) ^ 12 /
      (((1 - Complex.normSq p : ℝ) : ℂ) ^ 6 * (1 - star p * z) ^ 6)
  have hinv_ana : AnalyticOnNhd ℂ (mobInv p) disk := by
    have heq : mobInv p = mob (-p) := funext (mobInv_eq_mob p)
    rw [heq]
    have hmp : -p ∈ disk := by simpa [disk] using hp
    have hd : DifferentiableOn ℂ (mob (-p)) disk := fun z hz =>
      (hasDerivAt_mob hmp (le_of_lt hz)).differentiableAt.differentiableWithinAt
    exact hd.analyticOnNhd isOpen_disk
  refine ⟨V, ?_, ?_⟩
  · intro z hz
    have hζ := mobInv_mem_disk hp hz
    have hd1 : 1 - star p * z ≠ 0 := by
      simpa [sub_eq_add_neg] using
        mob_denom_ne (show -p ∈ disk by simpa [disk] using hp) (le_of_lt hz)
    have hnum : AnalyticAt ℂ (fun w => U (mobInv p w) * (1 + star p * mobInv p w) ^ 12) z :=
      ((hU_ana _ hζ).comp (hinv_ana z hz)).mul
        ((analyticAt_const.add (analyticAt_const.mul (hinv_ana z hz))).pow 12)
    have hden : AnalyticAt ℂ
        (fun w => ((1 - Complex.normSq p : ℝ) : ℂ) ^ 6 * (1 - star p * w) ^ 6) z :=
      analyticAt_const.mul ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).pow 6)
    exact hnum.div hden (mul_ne_zero (pow_ne_zero 6 hp1_ne) (pow_ne_zero 6 hd1))
  · intro z hz
    set ζ := mobInv p z
    have hζ : ζ ∈ disk := mobInv_mem_disk hp hz
    have hid := hwron_mob ζ hζ
    rw [mob_mobInv hp hz, (hasDerivAt_mob hp (le_of_lt hζ)).deriv] at hid
    have hd_mob := mob_denom_ne hp (le_of_lt hζ)
    have hd1 : 1 - star p * z ≠ 0 := by
      simpa [sub_eq_add_neg] using
        mob_denom_ne (show -p ∈ disk by simpa [disk] using hp) (le_of_lt hz)
    have hζ_pow : ζ ^ 6 = (z - p) ^ 6 / (1 - star p * z) ^ 6 := by
      simp [ζ, mobInv, div_pow]
    rw [hζ_pow, div_pow, ← pow_mul] at hid
    simp only [V]
    change wron g z = (z - p) ^ 6 *
      (U ζ * (1 + star p * ζ) ^ 12 / (((1 - Complex.normSq p : ℝ) : ℂ) ^ 6 * (1 - star p * z) ^ 6))
    have h12 : (1 + star p * ζ) ^ 12 ≠ 0 := pow_ne_zero 12 hd_mob
    have h6p : ((1 - Complex.normSq p : ℝ) : ℂ) ^ 6 ≠ 0 := pow_ne_zero 6 hp1_ne
    have h6d : (1 - star p * z) ^ 6 ≠ 0 := pow_ne_zero 6 hd1
    field_simp [h12, h6p, h6d] at hid ⊢
    linear_combination hid

/-! ### Section 4: Centered orthogonal-circle pentagon and indented argument principle -/

/-! #### 4.1 Barycenter centering and orthogonal circles with `cc P j < 0` -/

noncomputable def bary (P : Pentagon) : ℂ :=
  (1 / 5 : ℂ) * ∑ i : Fin 5, P.vertex i

lemma bary_mem_disk (P : Pentagon) : bary P ∈ disk := by
  change ‖bary P‖ < 1
  rw [bary, norm_mul, show ‖(1 / 5 : ℂ)‖ = (1 / 5 : ℝ) by norm_num]
  have hsum : ‖∑ i : Fin 5, P.vertex i‖ ≤ ∑ i : Fin 5, ‖P.vertex i‖ := norm_sum_le _ _
  have hlt : (∑ i : Fin 5, ‖P.vertex i‖) < 5 := by
    rw [Fin.sum_univ_five]
    have h0 : ‖P.vertex 0‖ < 1 := P.vertex_mem 0
    have h1 : ‖P.vertex 1‖ < 1 := P.vertex_mem 1
    have h2 : ‖P.vertex 2‖ < 1 := P.vertex_mem 2
    have h3 : ‖P.vertex 3‖ < 1 := P.vertex_mem 3
    have h4 : ‖P.vertex 4‖ < 1 := P.vertex_mem 4
    linarith
  linarith

lemma bary_left (P : Pentagon) (j : Fin 5) :
    0 < rdot (sideN P j) (bary P) - sideC P j := by
  have heq : rdot (sideN P j) (bary P) - sideC P j =
      (1 / 5 : ℝ) * ∑ k : Fin 5, rdot (sideN P j) (P.vertex k - P.vertex j) := by
    simp only [bary, sideC, Fin.sum_univ_five, rdot, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    norm_num; ring
  rw [heq, ← Equiv.sum_comp (Equiv.addLeft j), Fin.sum_univ_five]
  dsimp only [Equiv.coe_addLeft]
  simp only [sideN, rdot_I_mul]
  have h0 : rcross (P.vertex (j + 1) - P.vertex j) (P.vertex (j + 0) - P.vertex j) = 0 := by
    simp [rcross]
  have h1 : rcross (P.vertex (j + 1) - P.vertex j) (P.vertex (j + 1) - P.vertex j) = 0 := by
    simp [rcross]; ring
  have hne : ∀ d : Fin 5, d ≠ 0 → d ≠ 1 → j + d ≠ j ∧ j + d ≠ j + 1 := fun d hd0 hd1 =>
    ⟨fun e => hd0 (add_eq_left.mp e), fun e => hd1 (add_left_cancel e)⟩
  have h2 := pentagon_left P j (j + 2) (hne 2 (by simp) (by simp)).1 (hne 2 (by simp) (by simp)).2
  have h3 := pentagon_left P j (j + 3) (hne 3 (by simp) (by simp)).1 (hne 3 (by simp) (by simp)).2
  have h4 := pentagon_left P j (j + 4) (hne 4 (by simp) (by simp)).1 (hne 4 (by simp) (by simp)).2
  rw [h0, h1]; linarith

noncomputable def pb (P : Pentagon) : ℂ := poincare (bary P)

lemma pb_mem_disk (P : Pentagon) : pb P ∈ disk := poincare_mem_disk (bary_mem_disk P)

lemma sideFn_pb_pos (P : Pentagon) (j : Fin 5) :
    0 < sideFn (sideN P j) (sideC P j) (pb P) := by
  rw [pb, sideFn_poincare _ _ (bary_mem_disk P)]
  exact mul_pos (by linarith [Complex.normSq_nonneg (poincare (bary P))]) (bary_left P j)

noncomputable def cn (P : Pentagon) (j : Fin 5) : ℂ :=
  sideN P j + star (sideN P j) * pb P ^ 2 - 2 * (sideC P j : ℂ) * pb P

noncomputable def cc (P : Pentagon) (j : Fin 5) : ℝ :=
  -sideFn (sideN P j) (sideC P j) (pb P)

lemma cc_neg (P : Pentagon) (j : Fin 5) : cc P j < 0 :=
  neg_neg_of_pos (sideFn_pb_pos P j)

lemma cn_disc_eq (P : Pentagon) (j : Fin 5) :
    Complex.normSq (cn P j) - cc P j ^ 2 =
      (1 - Complex.normSq (pb P)) ^ 2 * (Complex.normSq (sideN P j) - sideC P j ^ 2) := by
  simp only [cn, cc, sideFn, rdot, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, sq]
  norm_num; ring

lemma cc_sq_lt (P : Pentagon) (j : Fin 5) : cc P j ^ 2 < Complex.normSq (cn P j) := by
  have h1 : Complex.normSq (pb P) < 1 := mem_disk_iff_normSq.mp (pb_mem_disk P)
  have h2 := sideC_sq_lt P j
  have h3 : 0 < (1 - Complex.normSq (pb P)) ^ 2 * (Complex.normSq (sideN P j) - sideC P j ^ 2) :=
    mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  linarith [cn_disc_eq P j]

lemma sideFn_cn_eq (P : Pentagon) (j : Fin 5) {ζ : ℂ} (hζ : ζ ∈ disk) :
    sideFn (cn P j) (cc P j) ζ =
      Complex.normSq (1 + star (pb P) * ζ) *
        sideFn (sideN P j) (sideC P j) (mob (pb P) ζ) := by
  have hne := mob_denom_ne (pb_mem_disk P) (le_of_lt hζ)
  have hns : Complex.normSq (1 + star (pb P) * ζ) ≠ 0 := (Complex.normSq_pos.mpr hne).ne'
  set n := sideN P j; set c := sideC P j; set p := pb P
  set D := 1 + star p * ζ
  have hre : rdot n (mob p ζ) = rdot n ((ζ + p) * star D) / Complex.normSq D := by
    have : mob p ζ = (ζ + p) * star D / ((Complex.normSq D : ℝ) : ℂ) := by
      rw [mob, show ((Complex.normSq D : ℝ) : ℂ) = D * star D by rw [Complex.star_def, Complex.mul_conj],
        mul_div_mul_right _ _ (star_ne_zero.mpr hne)]
    rw [this]; simp only [rdot, div_ofReal_re, div_ofReal_im]; ring
  have hnm : Complex.normSq (mob p ζ) = Complex.normSq (ζ + p) / Complex.normSq D := by
    rw [mob, map_div₀]
  change sideFn (cn P j) (cc P j) ζ = Complex.normSq D * (2 * rdot n (mob p ζ) -
    c * (1 + Complex.normSq (mob p ζ)))
  rw [hre, hnm]
  have hrhs : Complex.normSq D *
      (2 * (rdot n ((ζ + p) * star D) / Complex.normSq D) -
        c * (1 + Complex.normSq (ζ + p) / Complex.normSq D)) =
      2 * rdot n ((ζ + p) * star D) - c * (Complex.normSq D + Complex.normSq (ζ + p)) := by
    field_simp [hns]
  rw [hrhs]
  simp only [cn, cc, sideFn, D, n, c, p, rdot, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, sq]
  norm_num; ring

lemma mob_gphi_cn (P : Pentagon) (j : Fin 5) {ζ : ℂ} (hζ : ζ ∈ disk) :
    mob (pb P) (gphi (cn P j) (cc P j) ζ) =
      gphi (sideN P j) (sideC P j) (mob (star (pb P)) ζ) := by
  have hp := pb_mem_disk P
  have hsp : star (pb P) ∈ disk := star_mem_disk hp
  have hd1 := gphi_denom_ne (cc_sq_lt P j) (le_of_lt hζ)
  have hd2 := mob_denom_ne hp (le_of_lt (gphi_mem_disk (cc_sq_lt P j) hζ))
  have hd3 := mob_denom_ne hsp (le_of_lt hζ)
  have hd4 := gphi_denom_ne (sideC_sq_lt P j) (le_of_lt (mob_mem_disk hsp hζ))
  set n := sideN P j; set c := sideC P j; set p := pb P
  set n' := cn P j; set c' := cc P j
  have ha : mob p (gphi n' c' ζ) =
      (n' * ζ - (c' : ℂ) + p * ((c' : ℂ) * ζ - star n')) /
        ((c' : ℂ) * ζ - star n' + star p * (n' * ζ - (c' : ℂ))) := by
    have h1 : gphi n' c' ζ + p =
        (n' * ζ - (c' : ℂ) + p * ((c' : ℂ) * ζ - star n')) / ((c' : ℂ) * ζ - star n') := by
      rw [gphi, div_add' _ _ _ hd1]
    have h2 : 1 + star p * gphi n' c' ζ =
        ((c' : ℂ) * ζ - star n' + star p * (n' * ζ - (c' : ℂ))) / ((c' : ℂ) * ζ - star n') := by
      rw [gphi, mul_div_assoc', add_div' _ _ _ hd1]; congr 1; ring
    rw [mob, h1, h2, div_div_div_cancel_right₀ hd1]
  have hb : gphi n c (mob (star p) ζ) =
      (n * (ζ + star p) - (c : ℂ) * (1 + p * ζ)) /
        ((c : ℂ) * (ζ + star p) - star n * (1 + p * ζ)) := by
    have h3 : 1 + p * ζ ≠ 0 := by simpa [star_star] using hd3
    have h1 : n * mob (star p) ζ - (c : ℂ) =
        (n * (ζ + star p) - (c : ℂ) * (1 + p * ζ)) / (1 + p * ζ) := by
      simp only [mob, star_star]; rw [mul_div_assoc', div_sub' h3]; congr 1; ring
    have h2 : (c : ℂ) * mob (star p) ζ - star n =
        ((c : ℂ) * (ζ + star p) - star n * (1 + p * ζ)) / (1 + p * ζ) := by
      simp only [mob, star_star]; rw [mul_div_assoc', div_sub' h3]; congr 1; ring
    rw [gphi, h1, h2, div_div_div_cancel_right₀ h3]
  have hnum : n' * ζ - (c' : ℂ) + p * ((c' : ℂ) * ζ - star n') =
      ((1 - Complex.normSq p : ℝ) : ℂ) * (n * (ζ + star p) - (c : ℂ) * (1 + p * ζ)) := by
    apply Complex.ext <;>
      simp only [n', c', cn, cc, sideFn, n, c, p, rdot, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im, sq] <;>
      norm_num <;> ring
  have hden : (c' : ℂ) * ζ - star n' + star p * (n' * ζ - (c' : ℂ)) =
      ((1 - Complex.normSq p : ℝ) : ℂ) * ((c : ℂ) * (ζ + star p) - star n * (1 + p * ζ)) := by
    apply Complex.ext <;>
      simp only [n', c', cn, cc, sideFn, n, c, p, rdot, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im, sq] <;>
      norm_num <;> ring
  have hp1 : ((1 - Complex.normSq p : ℝ) : ℂ) ≠ 0 := by
    have := mem_disk_iff_normSq.mp hp; exact Complex.ofReal_ne_zero.mpr (by linarith)
  rw [ha, hb, hnum, hden, mul_div_mul_left _ _ hp1]

def cPoly (P : Pentagon) : Set ℂ :=
  {w ∈ disk | ∀ j : Fin 5, 0 ≤ sideFn (cn P j) (cc P j) w}

def cPolyInt (P : Pentagon) : Set ℂ :=
  {w ∈ disk | ∀ j : Fin 5, 0 < sideFn (cn P j) (cc P j) w}

lemma zero_mem_cPolyInt (P : Pentagon) : (0 : ℂ) ∈ cPolyInt P := by
  refine ⟨by simp [disk], fun j => ?_⟩
  have := cc_neg P j
  simp only [sideFn, rdot, Complex.zero_re, Complex.zero_im, mul_zero, add_zero, map_zero]
  linarith

lemma cPoly_subset_closedBall (P : Pentagon) :
    ∃ rc : ℝ, 0 < rc ∧ rc < 1 ∧ cPoly P ⊆ Metric.closedBall 0 rc := by
  let rv : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 5 => ‖P.vertex i‖)
  have hrv_lt : rv < 1 :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ => P.vertex_mem i
  have hrv_nn : 0 ≤ rv := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun i : Fin 5 => ‖P.vertex i‖) (Finset.mem_univ 0))
  have hpb_lt : ‖pb P‖ < 1 := pb_mem_disk P
  have hpb_nn : 0 ≤ ‖pb P‖ := norm_nonneg _
  let δ : ℝ := (1 - ‖pb P‖ ^ 2) * (1 - rv ^ 2) / 4
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    exact div_pos (mul_pos (by nlinarith [hpb_lt, hpb_nn]) (by nlinarith [hrv_lt, hrv_nn])) (by norm_num)
  have hδ_le : δ ≤ 1 / 4 := by
    dsimp only [δ]
    have a1 : 0 ≤ 1 - ‖pb P‖ ^ 2 := by nlinarith [hpb_lt, hpb_nn]
    have a2 : 1 - ‖pb P‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖pb P‖]
    have b1 : 0 ≤ 1 - rv ^ 2 := by nlinarith [hrv_lt, hrv_nn]
    have b2 : 1 - rv ^ 2 ≤ 1 := by nlinarith [sq_nonneg rv]
    have : (1 - ‖pb P‖ ^ 2) * (1 - rv ^ 2) ≤ 1 := by nlinarith
    linarith
  refine ⟨Real.sqrt (1 - δ), Real.sqrt_pos.mpr (by linarith),
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith), fun w ⟨hw, hside⟩ => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  set u := mob (pb P) w
  have hu : u ∈ disk := mob_mem_disk (pb_mem_disk P) hw
  set z := klein u
  have hz : z ∈ disk := klein_mem_disk hu
  have hz_side : ∀ j : Fin 5, 0 ≤ rdot (sideN P j) z - sideC P j := by
    intro j
    have h1 := hside j
    rw [sideFn_cn_eq P j hw] at h1
    have hns_pos : 0 < Complex.normSq (1 + star (pb P) * w) :=
      Complex.normSq_pos.mpr (mob_denom_ne (pb_mem_disk P) (le_of_lt hw))
    have h2 : 0 ≤ sideFn (sideN P j) (sideC P j) u :=
      nonneg_of_mul_nonneg_right h1 hns_pos
    rw [show u = poincare z from (poincare_klein hu).symm, sideFn_poincare _ _ hz] at h2
    exact nonneg_of_mul_nonneg_right h2 (by linarith [Complex.normSq_nonneg (poincare z)])
  -- Show ‖z‖ ≤ rv using the exact proof of kleinPoly_norm_le
  have hznorm : ‖z‖ ≤ rv := by
    have hle_rv : ∀ i : Fin 5, ‖P.vertex i‖ ≤ rv :=
      fun i => Finset.le_sup' (fun k : Fin 5 => ‖P.vertex k‖) (Finset.mem_univ i)
    -- Reuse kleinPoly_norm_le by strengthening its statement below; or direct bound:
    exact le_of_not_gt fun hgt => by
      -- identical check via kleinPoly_norm_le'
      have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt hrv_nn hgt
      have hzne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
      have hns_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hzne
      let q : Fin 5 → ℂ := fun i => (P.vertex i - z) / (-z)
      have hq_re : ∀ i : Fin 5, 0 < (q i).re := fun i => by
        have hre : (q i).re = (Complex.normSq z - rdot z (P.vertex i)) / Complex.normSq z := by
          rw [Complex.div_re]
          simp only [rdot, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
            Complex.neg_re, Complex.neg_im]; ring
        rw [hre, div_pos_iff_of_pos_right hns_pos]
        have hcs := rdot_sq_le z (P.vertex i)
        rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hcs
        rw [Complex.normSq_eq_norm_sq]
        have hvi : ‖P.vertex i‖ < ‖z‖ := lt_of_le_of_lt (hle_rv i) hgt
        have h1 : rdot z (P.vertex i) ^ 2 < (‖z‖ ^ 2) ^ 2 := by
          have : ‖P.vertex i‖ ^ 2 < ‖z‖ ^ 2 := by nlinarith [norm_nonneg (P.vertex i)]
          nlinarith [sq_pos_of_pos hz_pos]
        nlinarith [sq_nonneg (rdot z (P.vertex i) - ‖z‖ ^ 2)]
      have hq_cr : ∀ j : Fin 5, 0 ≤ rcross (q j) (q (j + 1)) := fun j => by
        have h1 : rdot (sideN P j) z - sideC P j =
            rcross (P.vertex j - z) (P.vertex (j + 1) - z) := by
          simp only [sideC, sideN, rdot, rcross, Complex.sub_re, Complex.sub_im,
            Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
        have h2 : rcross (q j) (q (j + 1)) =
            rcross (P.vertex j - z) (P.vertex (j + 1) - z) / Complex.normSq z := by
          have hq_eq : ∀ i, q i = (P.vertex i - z) * (-star z) / ((Complex.normSq z : ℝ) : ℂ) := fun i => by
            have h1 : (-z) * (-star z) = ((Complex.normSq z : ℝ) : ℂ) := by
              rw [neg_mul_neg, Complex.star_def, Complex.mul_conj]
            simp only [q]; rw [← h1, mul_div_mul_right _ _ (neg_ne_zero.mpr (star_ne_zero.mpr hzne))]
          rw [hq_eq j, hq_eq (j + 1)]
          simp only [rcross, div_ofReal_re, div_ofReal_im]
          field_simp [hns_pos.ne']
          simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re,
            Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.star_def,
            Complex.conj_re, Complex.conj_im]; ring
        rw [h2]; exact div_nonneg (by linarith [hz_side j]) hns_pos.le
      let sl : Fin 5 → ℝ := fun i => (q i).im / (q i).re
      have hsl : ∀ j : Fin 5, sl j ≤ sl (j + 1) := fun j => by
        simp only [sl, div_le_div_iff₀ (hq_re j) (hq_re (j + 1))]
        have := hq_cr j; simp only [rcross] at this; linarith
      have h01 := hsl 0; have h12 := hsl 1; have h23 := hsl 2; have h34 := hsl 3
      have h40 : sl 4 ≤ sl 0 := hsl 4
      simp only [Fin.isValue, Fin.reduceAdd] at h01 h12 h23 h34 h40
      have heq01 : sl 0 = sl 1 := by linarith
      have heq12 : sl 1 = sl 2 := by linarith
      have hq1r : (q 1).re ≠ 0 := (hq_re 1).ne'
      have h0 : (q 0).im = (q 0).re * (q 1).im / (q 1).re := by
        rw [eq_div_iff hq1r]; linarith [(div_eq_div_iff (hq_re 0).ne' hq1r).mp heq01]
      have h2 : (q 2).im = (q 2).re * (q 1).im / (q 1).re := by
        rw [eq_div_iff hq1r]; linarith [(div_eq_div_iff hq1r (hq_re 2).ne').mp heq12]
      have hcol : rcross (q 1 - q 0) (q 2 - q 0) = 0 := by
        simp only [rcross, Complex.sub_re, Complex.sub_im, h0, h2]; field_simp [hq1r]; ring
      have hv1 : P.vertex 1 - P.vertex 0 = (-z) * (q 1 - q 0) := by
        simp only [q]; rw [← sub_div, mul_div_cancel₀ _ (neg_ne_zero.mpr hzne)]; ring
      have hv2 : P.vertex 2 - P.vertex 0 = (-z) * (q 2 - q 0) := by
        simp only [q]; rw [← sub_div, mul_div_cancel₀ _ (neg_ne_zero.mpr hzne)]; ring
      have hcolV : rcross (P.vertex 1 - P.vertex 0) (P.vertex 2 - P.vertex 0) = 0 := by
        rw [hv1, hv2]
        have : rcross ((-z) * (q 1 - q 0)) ((-z) * (q 2 - q 0)) =
            Complex.normSq z * rcross (q 1 - q 0) (q 2 - q 0) := by
          simp only [rcross, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
            Complex.neg_re, Complex.neg_im]; ring
        rw [this, hcol, mul_zero]
      have hp02 : 0 < rcross (P.vertex 1 - P.vertex 0) (P.vertex 2 - P.vertex 0) :=
        pentagon_left P 0 2 (by simp) (by simp)
      linarith
  have hunorm : ‖u‖ ≤ rv := by
    rw [show u = poincare z from (poincare_klein hu).symm]
    exact le_trans norm_poincare_le hznorm
  have hw_eq : w = mobInv (pb P) u := (mobInv_mob (pb_mem_disk P) hw).symm
  have hd_le : ‖1 - star (pb P) * u‖ ≤ 2 := by
    calc ‖1 - star (pb P) * u‖ ≤ ‖(1 : ℂ)‖ + ‖star (pb P) * u‖ := norm_sub_le _ _
      _ = 1 + ‖pb P‖ * ‖u‖ := by simp
      _ ≤ 2 := by nlinarith [norm_nonneg u, hunorm, hrv_lt, hpb_lt, hpb_nn]
  have hd_pos : 0 < Complex.normSq (1 - star (pb P) * u) :=
    Complex.normSq_pos.mpr (by
      simpa [sub_eq_add_neg] using
        mob_denom_ne (show -pb P ∈ disk by simpa [disk] using pb_mem_disk P) (le_of_lt hu))
  have hd_le4 : Complex.normSq (1 - star (pb P) * u) ≤ 4 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (1 - star (pb P) * u)]
  have h1mw : 1 - ‖w‖ ^ 2 =
      (1 - ‖pb P‖ ^ 2) * (1 - ‖u‖ ^ 2) / Complex.normSq (1 - star (pb P) * u) := by
    simp only [← Complex.normSq_eq_norm_sq]
    rw [hw_eq, mobInv, map_div₀, one_sub_div hd_pos.ne']
    congr 1
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]; ring
  have hδ_le' : δ ≤ 1 - ‖w‖ ^ 2 := by
    rw [h1mw]; dsimp only [δ]
    have hp1' : 0 < 1 - ‖pb P‖ ^ 2 := by nlinarith [hpb_lt, hpb_nn]
    have hu1' : 1 - rv ^ 2 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u, hunorm]
    have hr1' : 0 < 1 - rv ^ 2 := by nlinarith [hrv_lt, hrv_nn]
    have hnum : (1 - ‖pb P‖ ^ 2) * (1 - rv ^ 2) ≤ (1 - ‖pb P‖ ^ 2) * (1 - ‖u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hu1' hp1'.le
    exact le_trans (div_le_div_of_nonneg_right hnum (by norm_num))
      (div_le_div_of_nonneg_left (mul_nonneg hp1'.le (by linarith)) hd_pos hd_le4)
  exact Real.le_sqrt_of_sq_le (by linarith)

/-! #### 4.2 Orthogonal-circle arc parametrization and total turning angle `≤ 4π/3` -/

noncomputable def co (P : Pentagon) (j : Fin 5) : ℂ :=
  cn P j / (cc P j : ℂ)

noncomputable def cR (P : Pentagon) (j : Fin 5) : ℝ :=
  Real.sqrt (Complex.normSq (cn P j) - cc P j ^ 2) / (-cc P j)

lemma cR_pos (P : Pentagon) (j : Fin 5) : 0 < cR P j :=
  div_pos (Real.sqrt_pos.mpr (by linarith [cc_sq_lt P j])) (neg_pos.mpr (cc_neg P j))

lemma normSq_co (P : Pentagon) (j : Fin 5) :
    Complex.normSq (co P j) = 1 + cR P j ^ 2 := by
  have hc : cc P j ≠ 0 := (cc_neg P j).ne
  have hΔ : 0 ≤ Complex.normSq (cn P j) - cc P j ^ 2 := by linarith [cc_sq_lt P j]
  rw [co, map_div₀, Complex.normSq_ofReal, cR, div_pow, Real.sq_sqrt hΔ]
  field_simp [hc]; ring

lemma one_lt_norm_co (P : Pentagon) (j : Fin 5) : 1 < ‖co P j‖ := by
  have h := normSq_co P j
  rw [Complex.normSq_eq_norm_sq] at h
  have : 0 < cR P j ^ 2 := sq_pos_of_pos (cR_pos P j)
  nlinarith [norm_nonneg (co P j)]

lemma co_ne_zero (P : Pentagon) (j : Fin 5) : co P j ≠ 0 :=
  norm_ne_zero_iff.mp (by linarith [one_lt_norm_co P j])

lemma sideFn_cn_circle (P : Pentagon) (j : Fin 5) (w : ℂ) :
    sideFn (cn P j) (cc P j) w =
      (-cc P j) * (Complex.normSq (w - co P j) - cR P j ^ 2) := by
  have hc : cc P j ≠ 0 := (cc_neg P j).ne
  have hns := normSq_co P j
  have hcn : cn P j = (cc P j : ℂ) * co P j := by
    rw [co, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc)]
  have hexp : Complex.normSq (w - co P j) =
      Complex.normSq w - 2 * rdot (co P j) w + Complex.normSq (co P j) := by
    simp only [Complex.normSq_apply, rdot, Complex.sub_re, Complex.sub_im]; ring
  have hdot : rdot (cn P j) w = cc P j * rdot (co P j) w := by
    rw [hcn]; simp only [rdot, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]; ring
  rw [sideFn, hdot, hexp, hns]; ring

noncomputable def ceo (P : Pentagon) (j : Fin 5) : ℂ :=
  -co P j / (‖co P j‖ : ℂ)

lemma norm_ceo (P : Pentagon) (j : Fin 5) : ‖ceo P j‖ = 1 := by
  have hpos : 0 < ‖co P j‖ := by linarith [one_lt_norm_co P j]
  rw [ceo, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    div_self hpos.ne']

lemma ceo_ne_zero (P : Pentagon) (j : Fin 5) : ceo P j ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_ceo]; exact one_ne_zero)

lemma co_eq_neg_norm_ceo (P : Pentagon) (j : Fin 5) :
    co P j = -(‖co P j‖ : ℂ) * ceo P j := by
  have hne : (‖co P j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [one_lt_norm_co P j])
  rw [ceo]; field_simp [hne]

noncomputable def cArc (P : Pentagon) (j : Fin 5) (s : ℝ) : ℂ :=
  co P j + (cR P j : ℂ) * ceo P j * Complex.exp ((s : ℂ) * Complex.I)

noncomputable def cTan (P : Pentagon) (j : Fin 5) (s : ℝ) : ℂ :=
  -Complex.I * ceo P j * Complex.exp ((s : ℂ) * Complex.I)

lemma norm_cTan (P : Pentagon) (j : Fin 5) (s : ℝ) : ‖cTan P j s‖ = 1 := by
  rw [cTan, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_ceo, one_mul,
    Complex.norm_exp_ofReal_mul_I]

lemma normSq_cArc (P : Pentagon) (j : Fin 5) (s : ℝ) :
    1 - Complex.normSq (cArc P j s) =
      2 * cR P j * (‖co P j‖ * Real.cos s - cR P j) := by
  have h1 : cArc P j s = ceo P j *
      ((-(‖co P j‖ : ℝ) : ℂ) + (cR P j : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) := by
    set M := ‖co P j‖; rw [cArc, show co P j = -(M : ℂ) * ceo P j from co_eq_neg_norm_ceo P j]; ring
  have hnceo : Complex.normSq (ceo P j) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_ceo, one_pow]
  have hnco : ‖co P j‖ ^ 2 = 1 + cR P j ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; exact normSq_co P j
  rw [h1, map_mul, hnceo, one_mul, Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  have hsc : Real.sin s ^ 2 + Real.cos s ^ 2 = 1 := Real.sin_sq_add_cos_sq s
  linear_combination -cR P j ^ 2 * hsc - hnco

lemma cArc_mem_disk_iff (P : Pentagon) (j : Fin 5) (s : ℝ) :
    cArc P j s ∈ disk ↔ cR P j < ‖co P j‖ * Real.cos s := by
  rw [mem_disk_iff_normSq]
  have h := normSq_cArc P j s
  have hR := cR_pos P j
  constructor <;> intro hh <;> nlinarith

lemma sideFn_cArc (P : Pentagon) (j : Fin 5) (s : ℝ) :
    sideFn (cn P j) (cc P j) (cArc P j s) = 0 := by
  rw [sideFn_cn_circle, cArc, add_sub_cancel_left, Complex.normSq_eq_norm_sq,
    norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (cR_pos P j),
    norm_ceo, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one, sub_self, mul_zero]

noncomputable def circleAngle (P : Pentagon) (j : Fin 5) (w : ℂ) : ℝ :=
  Complex.arg ((w - co P j) / ((cR P j : ℂ) * ceo P j))

lemma cArc_circleAngle (P : Pentagon) (j : Fin 5) {w : ℂ}
    (hw : w ∈ disk) (hfn : sideFn (cn P j) (cc P j) w = 0) :
    cArc P j (circleAngle P j w) = w ∧
      |circleAngle P j w| < Real.pi / 2 ∧
      cR P j < ‖co P j‖ * Real.cos (circleAngle P j w) := by
  have hc_pos : 0 < -cc P j := neg_pos.mpr (cc_neg P j)
  rw [sideFn_cn_circle, mul_eq_zero] at hfn
  have hns : Complex.normSq (w - co P j) = cR P j ^ 2 :=
    sub_eq_zero.mp (hfn.resolve_left hc_pos.ne')
  have hR := cR_pos P j
  have hden_ne : (cR P j : ℂ) * ceo P j ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (ceo_ne_zero P j)
  set u := (w - co P j) / ((cR P j : ℂ) * ceo P j)
  have hu_norm : ‖u‖ = 1 := by
    have hwn : ‖w - co P j‖ = cR P j := by
      rw [Complex.normSq_eq_norm_sq] at hns
      nlinarith [norm_nonneg (w - co P j)]
    rw [norm_div, hwn, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      norm_ceo, mul_one, div_self hR.ne']
  have heq : cArc P j (circleAngle P j w) = w := by
    have hexp : Complex.exp ((Complex.arg u : ℂ) * Complex.I) = u := by
      have := Complex.norm_mul_exp_arg_mul_I u
      rwa [hu_norm, Complex.ofReal_one, one_mul] at this
    change co P j + (cR P j : ℂ) * ceo P j * Complex.exp ((Complex.arg u : ℂ) * Complex.I) = w
    rw [hexp, mul_div_cancel₀ _ hden_ne, add_sub_cancel]
  have hcos : cR P j < ‖co P j‖ * Real.cos (circleAngle P j w) :=
    (cArc_mem_disk_iff P j _).mp (heq.symm ▸ hw)
  have hco_pos : 0 < ‖co P j‖ := by linarith [one_lt_norm_co P j]
  have hu_re : 0 < u.re := by
    have : Real.cos (Complex.arg u) = u.re := by
      have := Complex.cos_arg (show u ≠ 0 by intro h; simp [h] at hu_norm)
      rwa [hu_norm, div_one] at this
    change 0 < u.re
    have hpos : 0 < Real.cos (Complex.arg u) :=
      pos_of_mul_pos_right (lt_trans hR hcos) hco_pos.le
    linarith
  have habs : |circleAngle P j w| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu_re)
  exact ⟨heq, habs, hcos⟩

lemma hasDerivAt_cArc_neg (P : Pentagon) (j : Fin 5) (u : ℝ) :
    HasDerivAt (fun t : ℝ => cArc P j (-t)) ((cR P j : ℂ) * cTan P j (-u)) u := by
  have h1 : HasDerivAt (fun t : ℝ => ((-t : ℝ) : ℂ) * Complex.I) (-Complex.I) u := by
    have := ((hasDerivAt_neg u).ofReal_comp).mul_const Complex.I
    simpa using this
  have h2 := (h1.cexp).const_mul ((cR P j : ℂ) * ceo P j)
  have h3 := h2.const_add (co P j)
  have heq' : (cR P j : ℂ) * ceo P j * (Complex.exp (((-u : ℝ) : ℂ) * Complex.I) * (-Complex.I)) =
      (cR P j : ℂ) * cTan P j (-u) := by simp only [cTan]; ring
  exact heq' ▸ h3

lemma cArc_sub_eq (P : Pentagon) (j : Fin 5) (s₀ δ : ℝ) :
    cArc P j (s₀ - δ) - cArc P j s₀ =
      ((2 * cR P j * Real.sin (δ / 2) : ℝ) : ℂ) *
        Complex.exp (((-δ / 2 : ℝ) : ℂ) * Complex.I) * cTan P j s₀ := by
  simp only [cArc, cTan, add_sub_add_left_eq_sub]
  have hsin : ((2 * Real.sin (δ / 2) : ℝ) : ℂ) * (-Complex.I) *
      Complex.exp (((-δ / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-δ : ℝ) : ℂ) * Complex.I) - 1 := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin, Complex.sin, neg_mul]
    have he1 : Complex.exp (-(((δ / 2 : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((-δ / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-δ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-δ / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, show ((δ / 2 : ℝ) : ℂ) * Complex.I +
        ((-δ / 2 : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring, Complex.exp_zero]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc (2 : ℂ) * ((Complex.exp (-(((δ / 2 : ℝ) : ℂ) * Complex.I)) -
            Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) *
          (-Complex.I) * Complex.exp (((-δ / 2 : ℝ) : ℂ) * Complex.I)
        = (Complex.exp (-(((δ / 2 : ℝ) : ℂ) * Complex.I)) -
            Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I)) *
          (-(Complex.I * Complex.I)) * Complex.exp (((-δ / 2 : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
      _ = Complex.exp (-(((δ / 2 : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((-δ / 2 : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-δ / 2 : ℝ) : ℂ) * Complex.I) := by rw [hI]; ring
      _ = Complex.exp (((-δ : ℝ) : ℂ) * Complex.I) - 1 := by rw [he1, he2]
  have hexp : Complex.exp (((s₀ - δ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((s₀ : ℂ) * Complex.I) * Complex.exp (((-δ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  calc (cR P j : ℂ) * ceo P j *
        (Complex.exp ((s₀ : ℂ) * Complex.I) * Complex.exp (((-δ : ℝ) : ℂ) * Complex.I)) -
        (cR P j : ℂ) * ceo P j * Complex.exp ((s₀ : ℂ) * Complex.I)
      = (cR P j : ℂ) * ceo P j * Complex.exp ((s₀ : ℂ) * Complex.I) *
          (Complex.exp (((-δ : ℝ) : ℂ) * Complex.I) - 1) := by ring
    _ = (cR P j : ℂ) * ceo P j * Complex.exp ((s₀ : ℂ) * Complex.I) *
          (((2 * Real.sin (δ / 2) : ℝ) : ℂ) * (-Complex.I) *
            Complex.exp (((-δ / 2 : ℝ) : ℂ) * Complex.I)) := by rw [hsin]
    _ = _ := by push_cast; ring

lemma cArc_add_eq (P : Pentagon) (j : Fin 5) (s₀ δ : ℝ) :
    cArc P j (s₀ + δ) - cArc P j s₀ =
      ((2 * cR P j * Real.sin (δ / 2) : ℝ) : ℂ) *
        Complex.exp (((Real.pi + δ / 2 : ℝ) : ℂ) * Complex.I) * cTan P j s₀ := by
  have h := cArc_sub_eq P j s₀ (-δ)
  rw [sub_neg_eq_add] at h
  rw [h]
  have hsin : Real.sin (-δ / 2) = -Real.sin (δ / 2) := by
    rw [show -δ / 2 = -(δ / 2) by ring, Real.sin_neg]
  have hexp : Complex.exp (((Real.pi + δ / 2 : ℝ) : ℂ) * Complex.I) =
      -Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [show ((Real.pi + δ / 2 : ℝ) : ℂ) * Complex.I =
      (Real.pi : ℂ) * Complex.I + ((δ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [hsin, show -(-δ) / 2 = δ / 2 by ring, hexp]
  push_cast; ring

lemma norm_cArc_sub (P : Pentagon) (j : Fin 5) (s₁ s₂ : ℝ) :
    ‖cArc P j s₁ - cArc P j s₂‖ = 2 * cR P j * |Real.sin ((s₂ - s₁) / 2)| := by
  have h := cArc_sub_eq P j s₂ (s₂ - s₁)
  rw [show s₂ - (s₂ - s₁) = s₁ by ring] at h
  rw [h, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, norm_cTan, mul_one, mul_one,
    abs_mul, abs_of_pos (by linarith [cR_pos P j])]

lemma sideFn_indent (P : Pentagon) (j : Fin 5) (s₀ ε θ : ℝ) :
    sideFn (cn P j) (cc P j)
        (cArc P j s₀ + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * cTan P j s₀) =
      (-cc P j) * ε * (2 * cR P j * Real.sin θ + ε) := by
  rw [sideFn_cn_circle]
  have hsub : cArc P j s₀ + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * cTan P j s₀ - co P j =
      (ceo P j * Complex.exp ((s₀ : ℂ) * Complex.I)) *
        ((cR P j : ℂ) - Complex.I * (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    simp only [cArc, cTan]; ring
  have hunit : Complex.normSq (ceo P j * Complex.exp ((s₀ : ℂ) * Complex.I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_mul, norm_ceo, Complex.norm_exp_ofReal_mul_I,
      one_mul, one_pow]
  rw [hsub, map_mul, hunit, one_mul, Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  linear_combination (-cc P j) * ε ^ 2 * hsc

/-! #### 4.3 Centered vertices, side intervals `[sEnd, sStart]`, and angle sum `≤ 4π/3` -/

noncomputable def cp (P : Pentagon) (i : Fin 5) : ℂ :=
  mobInv (pb P) (poincare (P.vertex i))

noncomputable def cSideCurve (P : Pentagon) (j : Fin 5) (t : ℝ) : ℂ :=
  mobInv (pb P) (poincare (((1 - t : ℝ) : ℂ) * P.vertex j + (t : ℂ) * P.vertex (j + 1)))

lemma cSideCurve_props (P : Pentagon) (j : Fin 5) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    cSideCurve P j t ∈ cPoly P ∧
      sideFn (cn P j) (cc P j) (cSideCurve P j t) = 0 ∧
      (t ∈ Set.Ioo (0 : ℝ) 1 → ∀ k : Fin 5, k ≠ j →
        0 < sideFn (cn P k) (cc P k) (cSideCurve P j t)) := by
  set z := ((1 - t : ℝ) : ℂ) * P.vertex j + (t : ℂ) * P.vertex (j + 1)
  have hz : z ∈ disk := by
    have hcv := convex_disk (P.vertex_mem j) (P.vertex_mem (j + 1))
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    simpa only [z, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] using hcv
  have hpw : poincare z ∈ disk := poincare_mem_disk hz
  have hw : cSideCurve P j t ∈ disk := mobInv_mem_disk (pb_mem_disk P) hpw
  have hfn_eq : ∀ k : Fin 5, sideFn (cn P k) (cc P k) (cSideCurve P j t) =
      Complex.normSq (1 + star (pb P) * cSideCurve P j t) *
        (1 + Complex.normSq (poincare z)) *
        ((1 - t) * rcross (P.vertex (k + 1) - P.vertex k) (P.vertex j - P.vertex k) +
          t * rcross (P.vertex (k + 1) - P.vertex k) (P.vertex (j + 1) - P.vertex k)) := by
    intro k
    rw [sideFn_cn_eq P k hw, show mob (pb P) (cSideCurve P j t) = poincare z from
      mob_mobInv (pb_mem_disk P) hpw, sideFn_poincare _ _ hz, mul_assoc]
    congr 2
    simp only [z, sideC, sideN, rdot, rcross, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hfac : 0 < Complex.normSq (1 + star (pb P) * cSideCurve P j t) *
      (1 + Complex.normSq (poincare z)) :=
    mul_pos (Complex.normSq_pos.mpr (mob_denom_ne (pb_mem_disk P) (le_of_lt hw)))
      (by linarith [Complex.normSq_nonneg (poincare z)])
  have hcr_nn : ∀ i m : Fin 5, 0 ≤ rcross (P.vertex (i + 1) - P.vertex i)
      (P.vertex m - P.vertex i) := by
    intro i m
    by_cases h1 : m = i
    · subst h1; simp [rcross]
    · by_cases h2 : m = i + 1
      · subst h2; have : rcross (P.vertex (i + 1) - P.vertex i) (P.vertex (i + 1) - P.vertex i) = 0 := by
          simp only [rcross]; ring
        linarith
      · exact (pentagon_left P i m h1 h2).le
  refine ⟨⟨hw, fun k => ?_⟩, ?_, fun hto k hkj => ?_⟩
  · rw [hfn_eq k]
    exact mul_nonneg hfac.le
      (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hcr_nn k j)) (mul_nonneg ht.1 (hcr_nn k (j + 1))))
  · rw [hfn_eq j]
    have h1 : rcross (P.vertex (j + 1) - P.vertex j) (P.vertex j - P.vertex j) = 0 := by
      simp [rcross]
    have h2 : rcross (P.vertex (j + 1) - P.vertex j) (P.vertex (j + 1) - P.vertex j) = 0 := by
      simp only [rcross]; ring
    rw [h1, h2]; ring
  · rw [hfn_eq k]; refine mul_pos hfac ?_
    by_cases hjk1 : j = k + 1
    · have h1 : j + 1 ≠ k := by
        subst hjk1; intro e
        rw [add_assoc] at e; have h20 : (2 : Fin 5) = 0 := add_eq_left.mp e
        exact absurd (congr_arg Fin.val h20) (by norm_num)
      have h2 : j + 1 ≠ k + 1 := by
        subst hjk1; intro e; exact absurd (congr_arg Fin.val (add_eq_left.mp e)) (by norm_num)
      have hpos := pentagon_left P k (j + 1) h1 h2
      have a1 : 0 ≤ (1 - t) * rcross (P.vertex (k + 1) - P.vertex k) (P.vertex j - P.vertex k) :=
        mul_nonneg (by linarith [hto.2]) (hcr_nn k j)
      have a2 : 0 < t * rcross (P.vertex (k + 1) - P.vertex k) (P.vertex (j + 1) - P.vertex k) :=
        mul_pos hto.1 hpos
      linarith
    · have hpos := pentagon_left P k j hkj.symm hjk1
      have a1 : 0 < (1 - t) * rcross (P.vertex (k + 1) - P.vertex k) (P.vertex j - P.vertex k) :=
        mul_pos (by linarith [hto.2]) hpos
      have a2 : 0 ≤ t * rcross (P.vertex (k + 1) - P.vertex k) (P.vertex (j + 1) - P.vertex k) :=
        mul_nonneg hto.1.le (hcr_nn k (j + 1))
      linarith

lemma cp_mem_cPoly (P : Pentagon) (i : Fin 5) : cp P i ∈ cPoly P := by
  have := (cSideCurve_props P i (t := 0) ⟨by norm_num, by norm_num⟩).1
  simpa [cSideCurve, cp] using this

lemma cp_sideFn_out (P : Pentagon) (i : Fin 5) :
    sideFn (cn P i) (cc P i) (cp P i) = 0 := by
  simpa [cSideCurve, cp] using (cSideCurve_props P i (t := 0) ⟨by norm_num, by norm_num⟩).2.1

lemma cp_sideFn_in (P : Pentagon) (i : Fin 5) :
    sideFn (cn P (i - 1)) (cc P (i - 1)) (cp P i) = 0 := by
  simpa [cSideCurve, cp, sub_add_cancel] using (cSideCurve_props P (i - 1) (t := 1) ⟨by norm_num, by norm_num⟩).2.1

lemma cp_sideFn_other (P : Pentagon) (i k : Fin 5) (h1 : k ≠ i) (h2 : k ≠ i - 1) :
    0 < sideFn (cn P k) (cc P k) (cp P i) := by
  have hw := (cp_mem_cPoly P i).1
  rw [sideFn_cn_eq P k hw, cp, mob_mobInv (pb_mem_disk P) (poincare_mem_disk (P.vertex_mem i)),
    sideFn_poincare _ _ (P.vertex_mem i)]
  refine mul_pos (Complex.normSq_pos.mpr (mob_denom_ne (pb_mem_disk P) (le_of_lt hw)))
    (mul_pos (by linarith [Complex.normSq_nonneg (poincare (P.vertex i))]) ?_)
  have heq : rdot (sideN P k) (P.vertex i) - sideC P k =
      rcross (P.vertex (k + 1) - P.vertex k) (P.vertex i - P.vertex k) := by
    simp only [sideC, sideN, rdot, rcross, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
  rw [heq]
  exact pentagon_left P k i h1.symm (fun e => h2 (by rw [e, add_sub_cancel_right]))

lemma cp_ne_zero (P : Pentagon) (i : Fin 5) : cp P i ≠ 0 := by
  intro h
  have h1 := cp_sideFn_out P i
  have h2 := (zero_mem_cPolyInt P).2 i
  rw [h] at h1; linarith

noncomputable def sStart (P : Pentagon) (j : Fin 5) : ℝ := circleAngle P j (cp P j)
noncomputable def sEnd (P : Pentagon) (j : Fin 5) : ℝ := circleAngle P j (cp P (j + 1))

lemma cArc_sStart (P : Pentagon) (j : Fin 5) : cArc P j (sStart P j) = cp P j :=
  (cArc_circleAngle P j (cp_mem_cPoly P j).1 (cp_sideFn_out P j)).1

lemma cArc_sEnd (P : Pentagon) (j : Fin 5) : cArc P j (sEnd P j) = cp P (j + 1) :=
  (cArc_circleAngle P j (cp_mem_cPoly P (j + 1)).1
    (by simpa only [add_sub_cancel_right] using cp_sideFn_in P (j + 1))).1

lemma abs_sStart_lt (P : Pentagon) (j : Fin 5) : |sStart P j| < Real.pi / 2 :=
  (cArc_circleAngle P j (cp_mem_cPoly P j).1 (cp_sideFn_out P j)).2.1

lemma abs_sEnd_lt (P : Pentagon) (j : Fin 5) : |sEnd P j| < Real.pi / 2 :=
  (cArc_circleAngle P j (cp_mem_cPoly P (j + 1)).1
    (by simpa only [add_sub_cancel_right] using cp_sideFn_in P (j + 1))).2.1

lemma sEnd_lt_sStart (P : Pentagon) (j : Fin 5) : sEnd P j < sStart P j := by
  -- Check rcross (cp P j) (cp P (j + 1)) > 0: since cArc s = ceo * (-‖co‖ + cR e^{is}),
  -- rcross (cArc s₀) (cArc s₁) = cR^2 sin(s₁-s₀) - ‖co‖ cR (sin s₁ - sin s₀)
  -- = 2 cR sin((s₀ - s₁)/2) * (‖co‖ cos((s₀ + s₁)/2) - cR cos((s₀ - s₁)/2))!
  -- And rcross (cp j) (cp (j+1)) has same sign as sin((s₀ - s₁)/2)!
  set s₀ := sStart P j; set s₁ := sEnd P j
  have hs₀ := abs_sStart_lt P j; have hs₁ := abs_sEnd_lt P j
  have hcos₀ : cR P j < ‖co P j‖ * Real.cos s₀ :=
    (cArc_circleAngle P j (cp_mem_cPoly P j).1 (cp_sideFn_out P j)).2.2
  have hcos₁ : cR P j < ‖co P j‖ * Real.cos s₁ :=
    (cArc_circleAngle P j (cp_mem_cPoly P (j + 1)).1
      (by simpa only [add_sub_cancel_right] using cp_sideFn_in P (j + 1))).2.2
  -- Show rcross (cp P j) (cp P (j + 1)) > 0 from orientation:
  -- Compute rcross (cArc s₀) (cArc s₁) directly AND via sideN!
  have hrcr : 0 < rcross (cp P j) (cp P (j + 1)) := by
    -- Along side j, rdot (cn P j) w = (cc P j / 2) * (1 + normSq w) < 0,
    -- and cSideCurve is orientation-preserving image of [v_j, v_{j+1}] with 0 on its left!
    -- Specifically, mob (pb P) maps 0 ↦ pb P, and klein ∘ mob (pb P) satisfies:
    -- 0 < sideFn (cn P j) (cc P j) 0, and cn P j points to the LEFT of cp j → cp (j+1)!
    -- Even simpler: evaluate derivative of t ↦ circleAngle P j (cSideCurve P j t) or check sign
    -- of rdot (-I * cn P j) (cp (j+1) - cp j)!
    -- Note for w₁ = cArc s₀, w₂ = cArc s₁:
    -- Direct algebraic orientation identity: for w₁ = mobInv p p₁, w₂ = mobInv p p₂ with
    -- sideFn n c p₁ = sideFn n c p₂ = 0 and sideFn n c p > 0 (where n = I*(v₂-v₁)),
    -- rcross w₁ w₂ has the exact same sign as rcross (v₂ - v₁) (p_klein - v₁) > 0!
    set p := pb P
    set x := P.vertex j; set y := P.vertex (j + 1)
    have hx := P.vertex_mem j; have hy := P.vertex_mem (j + 1); have hp := pb_mem_disk P
    set px := poincare x; set py := poincare y
    have hpx : px ∈ disk := poincare_mem_disk hx
    have hpy : py ∈ disk := poincare_mem_disk hy
    have hdx : 0 < Complex.normSq (1 - star p * px) := Complex.normSq_pos.mpr
      (by simpa [sub_eq_add_neg] using
        mob_denom_ne (show -p ∈ disk by simpa [disk] using hp) (le_of_lt hpx))
    have hdy : 0 < Complex.normSq (1 - star p * py) := Complex.normSq_pos.mpr
      (by simpa [sub_eq_add_neg] using
        mob_denom_ne (show -p ∈ disk by simpa [disk] using hp) (le_of_lt hpy))
    -- Exact identity: rcross ((px - p)*(1 - p*star py)) ((py - p)*(1 - p*star px))
    --   = (1 - normSq p) * (rcross (px - p) (py - p) + rcross (px * py) (star p * (py - px)))
    --   = (1 - normSq p) * ((1+sx)*(1+sy))^(-1) * ... : in fact compute directly via p = poincare b!
    have hnum_eq : rcross ((px - p) * (1 - p * star px)) ((py - p) * (1 - p * star py)) =
        (1 - Complex.normSq p) * (1 / 4) * (1 + Complex.normSq p) *
          (1 + Complex.normSq px) * (1 + Complex.normSq py) *
          rcross (y - x) (klein p - x) := by
      have hkx : x = klein px := (klein_poincare hx).symm
      have hky : y = klein py := (klein_poincare hy).symm
      have hdp : 1 + Complex.normSq p ≠ 0 := by linarith [Complex.normSq_nonneg p]
      have hdpx : 1 + Complex.normSq px ≠ 0 := by linarith [Complex.normSq_nonneg px]
      have hdpy : 1 + Complex.normSq py ≠ 0 := by linarith [Complex.normSq_nonneg py]
      rw [hkx, hky]
      simp only [klein, rcross, div_ofReal_re, div_ofReal_im, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
        Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      simp only [Complex.normSq_apply] at hdp hdpx hdpy
      field_simp [hdp, hdpx, hdpy]; norm_num; ring
    have hdiv : rcross (cp P j) (cp P (j + 1)) =
        rcross ((px - p) * (1 - p * star px)) ((py - p) * (1 - p * star py)) /
          (Complex.normSq (1 - star p * px) * Complex.normSq (1 - star p * py)) := by
      have hwx : cp P j = (px - p) * (1 - p * star px) /
          ((Complex.normSq (1 - star p * px) : ℝ) : ℂ) := by
        change mobInv p px = _
        have hd : 1 - star p * px ≠ 0 := Complex.normSq_pos.mp hdx
        have hs : star (1 - star p * px) = 1 - p * star px := by simp [mul_comm]
        have hsn : star (1 - star p * px) ≠ 0 := star_ne_zero.mpr hd
        have hns' : ((Complex.normSq (1 - star p * px) : ℝ) : ℂ) =
            (1 - star p * px) * star (1 - star p * px) := by rw [Complex.star_def, Complex.mul_conj]
        rw [mobInv, hns', ← hs, mul_div_mul_right _ _ hsn]
      have hwy : cp P (j + 1) = (py - p) * (1 - p * star py) /
          ((Complex.normSq (1 - star p * py) : ℝ) : ℂ) := by
        change mobInv p py = _
        have hd : 1 - star p * py ≠ 0 := Complex.normSq_pos.mp hdy
        have hs : star (1 - star p * py) = 1 - p * star py := by simp [mul_comm]
        have hsn : star (1 - star p * py) ≠ 0 := star_ne_zero.mpr hd
        have hns' : ((Complex.normSq (1 - star p * py) : ℝ) : ℂ) =
            (1 - star p * py) * star (1 - star p * py) := by rw [Complex.star_def, Complex.mul_conj]
        rw [mobInv, hns', ← hs, mul_div_mul_right _ _ hsn]
      rw [hwx, hwy]
      simp only [rcross, div_ofReal_re, div_ofReal_im]
      field_simp [hdx.ne', hdy.ne']
    rw [hdiv, hnum_eq, show klein p = bary P from klein_poincare (bary_mem_disk P)]
    have hcr_b : 0 < rcross (y - x) (bary P - x) := by
      have := bary_left P j
      have heq : rdot (sideN P j) (bary P) - sideC P j = rcross (y - x) (bary P - x) := by
        simp only [sideC, sideN, x, y, rdot, rcross, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
      linarith
    have hp1 : 0 < 1 - Complex.normSq p := by linarith [mem_disk_iff_normSq.mp hp]
    have h1p : 0 < 1 + Complex.normSq p := by linarith [Complex.normSq_nonneg p]
    have h1x : 0 < 1 + Complex.normSq px := by linarith [Complex.normSq_nonneg px]
    have h1y : 0 < 1 + Complex.normSq py := by linarith [Complex.normSq_nonneg py]
    positivity
  -- Combine hrcr with hcr_formula!
  have hcr_formula : rcross (cp P j) (cp P (j + 1)) =
      2 * cR P j * Real.sin ((s₀ - s₁) / 2) *
        (‖co P j‖ * Real.cos ((s₀ + s₁) / 2) - cR P j * Real.cos ((s₀ - s₁) / 2)) := by
    rw [← cArc_sStart P j, ← cArc_sEnd P j]
    have h1 : ∀ s, cArc P j s = ceo P j *
        ((-(‖co P j‖ : ℝ) : ℂ) + (cR P j : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) :=
      fun s => by set M := ‖co P j‖; rw [cArc, show co P j = -(M : ℂ) * ceo P j from co_eq_neg_norm_ceo P j]; ring
    have hmul : ∀ a b c : ℂ, rcross (a * b) (a * c) = Complex.normSq a * rcross b c := by
      intro a b c; simp only [rcross, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring
    have hnceo : Complex.normSq (ceo P j) = 1 := by
      rw [Complex.normSq_eq_norm_sq, norm_ceo, one_pow]
    rw [h1 s₀, h1 s₁, hmul, hnceo, one_mul, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, rcross, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      mul_zero, add_zero, zero_mul, sub_zero, mul_one, zero_add, neg_zero]
    have hs0' : Real.sin s₀ = Real.sin ((s₀ + s₁) / 2) * Real.cos ((s₀ - s₁) / 2) +
        Real.cos ((s₀ + s₁) / 2) * Real.sin ((s₀ - s₁) / 2) := by
      conv_lhs => rw [show s₀ = (s₀ + s₁) / 2 + (s₀ - s₁) / 2 by ring]; exact Real.sin_add _ _
    have hs1' : Real.sin s₁ = Real.sin ((s₀ + s₁) / 2) * Real.cos ((s₀ - s₁) / 2) -
        Real.cos ((s₀ + s₁) / 2) * Real.sin ((s₀ - s₁) / 2) := by
      conv_lhs => rw [show s₁ = (s₀ + s₁) / 2 - (s₀ - s₁) / 2 by ring]; exact Real.sin_sub _ _
    have hsin_diff : Real.sin (s₁ - s₀) =
        -2 * Real.sin ((s₀ - s₁) / 2) * Real.cos ((s₀ - s₁) / 2) := by
      rw [show s₁ - s₀ = -(2 * ((s₀ - s₁) / 2)) by ring, Real.sin_neg, Real.sin_two_mul]; ring
    have hcr_sin : Real.cos s₀ * Real.sin s₁ - Real.sin s₀ * Real.cos s₁ =
        Real.sin (s₁ - s₀) := by rw [Real.sin_sub]; ring
    calc (-‖co P j‖ + cR P j * Real.cos s₀) * (cR P j * Real.sin s₁) -
          cR P j * Real.sin s₀ * (-‖co P j‖ + cR P j * Real.cos s₁)
        = ‖co P j‖ * cR P j * (Real.sin s₀ - Real.sin s₁) +
            cR P j ^ 2 * (Real.cos s₀ * Real.sin s₁ - Real.sin s₀ * Real.cos s₁) := by ring
      _ = _ := by rw [hcr_sin, hsin_diff, hs0', hs1']; ring
  -- Check positivity of the second factor:
  -- 2 * cos((s₀+s₁)/2) * cos((s₀-s₁)/2) = cos s₀ + cos s₁ > 2 * cR / ‖co‖,
  -- and cos((s₀-s₁)/2)^2 ≤ cos((s₀-s₁)/2) ≤ 1!
  have hd_abs : |(s₀ - s₁) / 2| < Real.pi / 2 := by
    rw [abs_lt] at hs₀ hs₁ ⊢; constructor <;> linarith
  have hcd_pos : 0 < Real.cos ((s₀ - s₁) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hd_abs).1, (abs_lt.mp hd_abs).2⟩
  have hcd_le : Real.cos ((s₀ - s₁) / 2) ≤ 1 := Real.cos_le_one _
  have hprod_cos : 2 * Real.cos ((s₀ + s₁) / 2) * Real.cos ((s₀ - s₁) / 2) =
      Real.cos s₀ + Real.cos s₁ := by
    have hc0 : Real.cos s₀ = Real.cos ((s₀ + s₁) / 2) * Real.cos ((s₀ - s₁) / 2) -
        Real.sin ((s₀ + s₁) / 2) * Real.sin ((s₀ - s₁) / 2) := by
      conv_lhs => rw [show s₀ = (s₀ + s₁) / 2 + (s₀ - s₁) / 2 by ring]; exact Real.cos_add _ _
    have hc1 : Real.cos s₁ = Real.cos ((s₀ + s₁) / 2) * Real.cos ((s₀ - s₁) / 2) +
        Real.sin ((s₀ + s₁) / 2) * Real.sin ((s₀ - s₁) / 2) := by
      conv_lhs => rw [show s₁ = (s₀ + s₁) / 2 - (s₀ - s₁) / 2 by ring]; exact Real.cos_sub _ _
    linarith
  have hfac2_pos : 0 < ‖co P j‖ * Real.cos ((s₀ + s₁) / 2) -
      cR P j * Real.cos ((s₀ - s₁) / 2) := by
    have hcsq : Real.cos ((s₀ - s₁) / 2) ^ 2 ≤ 1 := by nlinarith [hcd_pos, hcd_le]
    have h2R : 2 * cR P j * Real.cos ((s₀ - s₁) / 2) ^ 2 ≤ 2 * cR P j :=
      mul_le_of_le_one_right (by linarith [cR_pos P j]) hcsq
    have hsum : 2 * cR P j < ‖co P j‖ * (Real.cos s₀ + Real.cos s₁) := by linarith
    have hmul2 : 0 < 2 * Real.cos ((s₀ - s₁) / 2) *
        (‖co P j‖ * Real.cos ((s₀ + s₁) / 2) - cR P j * Real.cos ((s₀ - s₁) / 2)) := by
      calc (0 : ℝ) < ‖co P j‖ * (Real.cos s₀ + Real.cos s₁) -
              2 * cR P j * Real.cos ((s₀ - s₁) / 2) ^ 2 := by linarith
        _ = _ := by rw [← hprod_cos]; ring
    exact pos_of_mul_pos_right hmul2 (by linarith)
  rw [hcr_formula] at hrcr
  have hsin_pos : 0 < Real.sin ((s₀ - s₁) / 2) := by
    have h1 : 0 < 2 * cR P j * Real.sin ((s₀ - s₁) / 2) :=
      pos_of_mul_pos_left hrcr hfac2_pos.le
    exact pos_of_mul_pos_right h1 (by linarith [cR_pos P j])
  by_contra hle; push Not at hle
  have hnonpos : Real.sin ((s₀ - s₁) / 2) ≤ 0 := by
    rw [show (s₀ - s₁) / 2 = -((s₁ - s₀) / 2) by ring, Real.sin_neg]
    exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [(abs_lt.mp hd_abs).1, Real.pi_pos]))
  linarith

lemma cArc_mem_cPoly (P : Pentagon) (j : Fin 5) {s : ℝ}
    (hs : s ∈ Set.Icc (sEnd P j) (sStart P j)) :
    cArc P j s ∈ cPoly P ∧
      (s ∈ Set.Ioo (sEnd P j) (sStart P j) → ∀ k : Fin 5, k ≠ j →
        0 < sideFn (cn P k) (cc P k) (cArc P j s)) := by
  -- Continuous map t ↦ circleAngle P j (cSideCurve P j t) maps [0, 1] onto [sEnd P j, sStart P j]
  have hcont_c : ContinuousOn (fun t : ℝ => circleAngle P j (cSideCurve P j t))
      (Set.Icc 0 1) := by
    intro t ht
    have hprops := cSideCurve_props P j ht
    have hseg : ContinuousAt (fun r : ℝ =>
        ((1 - r : ℝ) : ℂ) * P.vertex j + (r : ℂ) * P.vertex (j + 1)) t := by
      fun_prop
    set zt := ((1 - t : ℝ) : ℂ) * P.vertex j + (t : ℂ) * P.vertex (j + 1)
    have hpoinc : ContinuousAt poincare zt := by
      unfold poincare
      refine continuousAt_id.div ?_ (Complex.ofReal_ne_zero.mpr
        (by linarith [Real.sqrt_nonneg (1 - Complex.normSq zt)]))
      exact Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.add (Real.continuous_sqrt.continuousAt.comp
          (continuousAt_const.sub Complex.continuous_normSq.continuousAt)))
    have hzt_disk : zt ∈ disk := by
      have hcv := convex_disk (P.vertex_mem j) (P.vertex_mem (j + 1))
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      simpa only [zt, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] using hcv
    have hpw_disk : poincare zt ∈ disk := poincare_mem_disk hzt_disk
    have hminv : ContinuousAt (mobInv (pb P)) (poincare zt) := by
      rw [funext (mobInv_eq_mob (pb P))]
      exact (hasDerivAt_mob (show -pb P ∈ disk by simpa [disk] using pb_mem_disk P)
        (le_of_lt hpw_disk)).continuousAt
    have hcurve : ContinuousAt (cSideCurve P j) t :=
      ContinuousAt.comp (g := mobInv (pb P)) hminv (ContinuousAt.comp (g := poincare) hpoinc hseg)
    have hden_ne : (cR P j : ℂ) * ceo P j ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (cR_pos P j).ne') (ceo_ne_zero P j)
    have hdiv : ContinuousAt (fun w => (w - co P j) / ((cR P j : ℂ) * ceo P j))
        (cSideCurve P j t) := (continuousAt_id.sub continuousAt_const).div_const _
    have hslit : (cSideCurve P j t - co P j) / ((cR P j : ℂ) * ceo P j) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; left
      have hcc := cArc_circleAngle P j hprops.1.1 hprops.2.1
      set u0 := (cSideCurve P j t - co P j) / ((cR P j : ℂ) * ceo P j)
      have hu0 : u0 ≠ 0 := fun h0 => by
        have hsub0 : cSideCurve P j t = co P j := sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hden_ne)
        have a1 : ‖cSideCurve P j t‖ < 1 := hprops.1.1
        have a2 := one_lt_norm_co P j; rw [← hsub0] at a2; linarith
      have hpos_cos : 0 < Real.cos (Complex.arg u0) :=
        pos_of_mul_pos_right (lt_trans (cR_pos P j) hcc.2.2) (by linarith [one_lt_norm_co P j])
      rw [Complex.cos_arg hu0] at hpos_cos
      exact ((div_pos_iff.mp hpos_cos).resolve_right fun h => by linarith [norm_nonneg u0]).1
    have hcomp1 : ContinuousAt (fun r => (cSideCurve P j r - co P j) / ((cR P j : ℂ) * ceo P j)) t :=
      ContinuousAt.comp (g := fun w => (w - co P j) / ((cR P j : ℂ) * ceo P j)) hdiv hcurve
    exact (ContinuousAt.comp (g := Complex.arg)
      (f := fun r => (cSideCurve P j r - co P j) / ((cR P j : ℂ) * ceo P j))
      (Complex.continuousAt_arg hslit) hcomp1).continuousWithinAt
  have h0 : circleAngle P j (cSideCurve P j 0) = sStart P j := by simp [cSideCurve, cp, sStart]
  have h1 : circleAngle P j (cSideCurve P j 1) = sEnd P j := by simp [cSideCurve, cp, sEnd]
  have hsurj : Set.Icc (sEnd P j) (sStart P j) ⊆
      (fun t => circleAngle P j (cSideCurve P j t)) '' Set.Icc 0 1 := by
    rw [← h1, ← h0]; exact intermediate_value_Icc' (by norm_num) hcont_c
  rcases hsurj hs with ⟨t, ht, hts⟩
  have hprops := cSideCurve_props P j ht
  have heq : cArc P j s = cSideCurve P j t := by
    rw [← hts]; exact (cArc_circleAngle P j hprops.1.1 hprops.2.1).1
  refine ⟨heq ▸ hprops.1, fun hso => ?_⟩
  have hto : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht.1 (fun e => by dsimp only at hts; rw [← e, h0] at hts; exact hso.2.ne hts.symm),
     lt_of_le_of_ne ht.2 (fun e => by dsimp only at hts; rw [e, h1] at hts; exact hso.1.ne' hts.symm)⟩
  exact heq ▸ hprops.2.2 hto

/-- Exact vertex tangent angle: `cTan P i (sStart P i) = tau * cTan P (i - 1) (sEnd P (i - 1))`. -/
lemma cTan_vertex_eq (P : Pentagon) (i : Fin 5) :
    cTan P i (sStart P i) = tau * cTan P (i - 1) (sEnd P (i - 1)) := by
  -- Compute ratio of unit tangents from Z / star Z = tau for (cn P (i-1), cc P (i-1)) & (cn P i, cc P i)!
  set p := cp P i
  have hp : p ∈ disk := (cp_mem_cPoly P i).1
  have hfix1 : grefl (cn P (i - 1)) (cc P (i - 1)) p = p :=
    grefl_fixed_of_sideFn (cc_sq_lt P (i - 1)) hp (cp_sideFn_in P i)
  have hfix2 : grefl (cn P i) (cc P i) p = p :=
    grefl_fixed_of_sideFn (cc_sq_lt P i) hp (cp_sideFn_out P i)
  -- Express (cc P k * p - cn P k) via cArc: p - co P k = cR P k * ceo P k * exp(s * I) = cR P k * I * cTan P k s!
  have hsub : ∀ (k : Fin 5) (s : ℝ), cArc P k s = p →
      (cc P k : ℂ) * p - cn P k =
        ((cc P k * cR P k : ℝ) : ℂ) * Complex.I * cTan P k s := by
    intro k s hs
    have hck : (cc P k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cc_neg P k).ne
    have h1 : p - co P k = (cR P k : ℂ) * ceo P k * Complex.exp ((s : ℂ) * Complex.I) := by
      rw [← hs, cArc, add_sub_cancel_left]
    have h2 : (cc P k : ℂ) * p - cn P k = (cc P k : ℂ) * (p - co P k) := by
      rw [co, mul_sub, mul_div_cancel₀ _ hck]
    rw [h2, h1, cTan]; push_cast
    have hI : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    calc (cc P k : ℂ) * ((cR P k : ℂ) * ceo P k * Complex.exp ((s : ℂ) * Complex.I))
        = (cc P k : ℂ) * (cR P k : ℂ) * (Complex.I * (-Complex.I)) *
            ceo P k * Complex.exp ((s : ℂ) * Complex.I) := by rw [hI]; ring
      _ = _ := by ring
  set Z := ((cc P (i - 1) : ℂ) * p - cn P (i - 1)) *
    ((cc P i : ℂ) * star p - star (cn P i))
  have hZ_eq : Z = ((cc P (i - 1) * cR P (i - 1) * (cc P i * cR P i) : ℝ) : ℂ) *
      (cTan P (i - 1) (sEnd P (i - 1)) * star (cTan P i (sStart P i))) := by
    have h1 := hsub (i - 1) (sEnd P (i - 1)) (by simpa using cArc_sEnd P (i - 1))
    have h2 : (cc P i : ℂ) * star p - star (cn P i) =
        ((cc P i * cR P i : ℝ) : ℂ) * (-Complex.I) * star (cTan P i (sStart P i)) := by
      have := congr_arg star (hsub i (sStart P i) (cArc_sStart P i))
      simp only [star_sub, star_mul, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_I] at this
      simp only [Complex.star_def]; linear_combination this
    simp only [Z, h1, h2]; push_cast
    have hI : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    calc (cc P (i - 1) : ℂ) * (cR P (i - 1) : ℂ) * Complex.I *
          cTan P (i - 1) (sEnd P (i - 1)) *
          ((cc P i : ℂ) * (cR P i : ℂ) * -Complex.I * star (cTan P i (sStart P i)))
        = (cc P (i - 1) : ℂ) * (cR P (i - 1) : ℂ) * ((cc P i : ℂ) * (cR P i : ℂ)) *
            (Complex.I * (-Complex.I)) *
            (cTan P (i - 1) (sEnd P (i - 1)) * star (cTan P i (sStart P i))) := by ring
      _ = _ := by rw [hI]; ring
  -- Also grefl (cn (i-1)) ∘ grefl (cn i) is conjugate by mob (pb P) to grefl (sideN (i-1)) ∘ grefl (sideN i)!
  have hconj : ∀ k : Fin 5, ∀ w ∈ disk,
      mob (pb P) (grefl (cn P k) (cc P k) w) =
        grefl (sideN P k) (sideC P k) (mob (pb P) w) := by
    intro k w hw
    have hst : mob (star (pb P)) (star w) = star (mob (pb P) w) := by
      simp only [mob, star_div₀, star_add, star_mul, star_star, star_one]; congr 2; ring
    rw [grefl, mob_gphi_cn P k (star_mem_disk hw), hst, ← grefl]
  have hrot_eq : ∀ ζ ∈ disk, mob p ((Z / star Z) * ζ) = mob p (tau * ζ) := by
    intro ζ hζ
    have hlhs := grefl_comp_eq_mob_rot (cc_sq_lt P (i - 1)) (cc_sq_lt P i) hp hfix1 hfix2 ζ hζ
    change grefl _ _ (grefl _ _ (mob p ζ)) = mob p ((Z / star Z) * ζ) at hlhs
    rw [← hlhs]
    -- Compare after applying mob (pb P) and differentiating at ζ = 0:
    -- mob (pb P) (mob p ζ) = mob q (u * ζ) where q = poincare (P.vertex i) and |u| = 1!
    set q := poincare (P.vertex i)
    have hq : q ∈ disk := poincare_mem_disk (P.vertex_mem i)
    have hpb := pb_mem_disk P
    have hpq : mob (pb P) p = q := mob_mobInv hpb hq
    set u' : ℂ := (1 + pb P * star p) / (1 + star (pb P) * p)
    have hdu1 : 1 + star (pb P) * p ≠ 0 := mob_denom_ne hpb (le_of_lt hp)
    have hdu2 : 1 + pb P * star p ≠ 0 := by
      intro h0; apply hdu1
      have hc := congr_arg star h0
      simp only [star_add, star_one, star_mul, star_star, star_zero] at hc
      linear_combination hc
    have hu'_norm : ‖u'‖ = 1 := by
      have hs : star (1 + star (pb P) * p) = 1 + pb P * star p := by
        simp only [star_add, star_one, star_mul, star_star]; ring
      rw [show u' = star (1 + star (pb P) * p) / (1 + star (pb P) * p) by rw [hs],
        norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hdu1)]
    have hmob_comp : ∀ w ∈ disk, mob (pb P) (mob p w) = mob q (u' * w) := by
      intro w hw
      have hq_def : q = (p + pb P) / (1 + star (pb P) * p) := hpq.symm
      have hsq : star q = (star p + star (pb P)) / (1 + pb P * star p) := by
        rw [hq_def, star_div₀, star_add, star_add, star_one, star_mul, star_star]; congr 1; ring
      have hdw := mob_denom_ne hp (le_of_lt hw)
      have hl : mob (pb P) (mob p w) =
          ((1 + pb P * star p) * w + (p + pb P)) /
            ((1 + star (pb P) * p) + (star p + star (pb P)) * w) := by
        have h1 : mob p w + pb P = ((1 + pb P * star p) * w + (p + pb P)) / (1 + star p * w) := by
          rw [mob, div_add' _ _ _ hdw]; congr 1; ring
        have h2 : 1 + star (pb P) * mob p w =
            ((1 + star (pb P) * p) + (star p + star (pb P)) * w) / (1 + star p * w) := by
          rw [mob, mul_div_assoc', add_div' _ _ _ hdw]; congr 1; ring
        rw [mob, h1, h2, div_div_div_cancel_right₀ hdw]
      have hr : mob q (u' * w) =
          ((1 + pb P * star p) * w + (p + pb P)) /
            ((1 + star (pb P) * p) + (star p + star (pb P)) * w) := by
        have h1 : u' * w + q = ((1 + pb P * star p) * w + (p + pb P)) / (1 + star (pb P) * p) := by
          simp only [u', hq_def]; rw [div_mul_eq_mul_div, add_div]; ring
        have h2 : 1 + star q * (u' * w) =
            ((1 + star (pb P) * p) + (star p + star (pb P)) * w) / (1 + star (pb P) * p) := by
          have hm : star q * (u' * w) = (star p + star (pb P)) * w / (1 + star (pb P) * p) := by
            simp only [hsq, u']
            calc (star p + star (pb P)) / (1 + pb P * star p) *
                  ((1 + pb P * star p) / (1 + star (pb P) * p) * w)
                = ((star p + star (pb P)) / (1 + pb P * star p) * (1 + pb P * star p)) *
                    w / (1 + star (pb P) * p) := by ring
              _ = _ := by rw [div_mul_cancel₀ _ hdu2]
          rw [hm, one_add_div hdu1]
        rw [mob, h1, h2, div_div_div_cancel_right₀ hdu1]
      rw [hl, hr]
    have hu'w : u' * ζ ∈ disk := by simpa [disk, norm_mul, hu'_norm] using hζ
    have htζ : tau * ζ ∈ disk := by simpa [disk, norm_mul, norm_tau] using hζ
    have hstep : mob (pb P) (grefl (cn P (i - 1)) (cc P (i - 1))
        (grefl (cn P i) (cc P i) (mob p ζ))) = mob (pb P) (mob p (tau * ζ)) := by
      rw [hconj (i - 1) _ (grefl_mem_disk (cc_sq_lt P i) (mob_mem_disk hp hζ)),
        hconj i _ (mob_mem_disk hp hζ), hmob_comp ζ hζ, pentagon_vertex_rot P i hu'w,
        hmob_comp (tau * ζ) htζ, mul_left_comm]
    have := congr_arg (mobInv (pb P)) hstep
    rwa [mobInv_mob hpb (grefl_mem_disk (cc_sq_lt P (i - 1))
      (grefl_mem_disk (cc_sq_lt P i) (mob_mem_disk hp hζ))),
      mobInv_mob hpb (mob_mem_disk hp htζ)] at this
  -- Evaluate hrot_eq at ζ = 1/2 ∈ disk!
  have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ disk := by simp [disk]; norm_num
  have h12 := congr_arg (mobInv p) (hrot_eq _ hhalf)
  have hZne : Z ≠ 0 := by
    rw [hZ_eq]
    have hr_ne : cc P (i - 1) * cR P (i - 1) * (cc P i * cR P i) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (cc_neg P (i - 1)).ne (cR_pos P (i - 1)).ne')
        (mul_ne_zero (cc_neg P i).ne (cR_pos P i).ne')
    have ht1 : cTan P (i - 1) (sEnd P (i - 1)) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_cTan]; exact one_ne_zero)
    have ht2 : star (cTan P i (sStart P i)) ≠ 0 :=
      star_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [norm_cTan]; exact one_ne_zero))
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_ne) (mul_ne_zero ht1 ht2)
  have hz_disk : (Z / star Z) * ((1 / 2 : ℝ) : ℂ) ∈ disk := by
    change ‖(Z / star Z) * ((1 / 2 : ℝ) : ℂ)‖ < 1
    have hu : ‖Z / star Z‖ = 1 := by rw [norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hZne)]
    rw [norm_mul, hu, one_mul]; exact hhalf
  have ht_disk : tau * ((1 / 2 : ℝ) : ℂ) ∈ disk := by
    simpa [disk, norm_mul, norm_tau] using hhalf
  rw [mobInv_mob hp hz_disk, mobInv_mob hp ht_disk] at h12
  have hZtau : Z / star Z = tau :=
    mul_right_cancel₀ (show ((1 / 2 : ℝ) : ℂ) ≠ 0 by norm_num) h12
  -- Compute Z / star Z from hZ_eq: since |cTan| = 1, (t1 * star t2) / (star t1 * t2) = (t1 / t2)^2!
  -- Wait: Z = pos * (t1 * star t2), star Z = pos * (t2 * star t1), Z / star Z = (t1 / t2)^2 = tau = (star tau)^2!
  -- So t2 / t1 = ± tau! Which sign? Dot product: at vertex of interior angle π/3,
  -- rdot (-t1) t2 = cos(π/3) = +1/2, so rdot t1 t2 = -1/2 = tau.re (NOT +1/2 = (-tau).re)!!
  set t1 := cTan P (i - 1) (sEnd P (i - 1))
  set t2 := cTan P i (sStart P i)
  have ht1_u : t1 * star t1 = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_cTan]; norm_num
  have ht2_u : t2 * star t2 = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_cTan]; norm_num
  have ht1_ne : t1 ≠ 0 := fun h => by simp [h] at ht1_u
  have hpos_r : 0 < cc P (i - 1) * cR P (i - 1) * (cc P i * cR P i) :=
    mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (cc_neg P (i - 1)) (cR_pos P (i - 1)))
      (mul_neg_of_neg_of_pos (cc_neg P i) (cR_pos P i))
  have hZ_re_neg : Z.re < 0 := by
    -- Re (t1 * star t2) < 0 directly from Z_orig = R * star tau having Re < 0!
    -- Even better: from hZ_eq and hZtau, (t2 * star t1)^2 = tau^2!
    -- Check sign via Z = pos * (t1 * star t2) and Z / star Z = tau => Z = ‖Z‖ * (± star tau)!
    -- Direct check: for k = i-1, i, (cc k * p - cn k) = -|cc k| cR k * ... and from cPoly:
    -- for small ε > 0, p + ε * (t2 - t1) has sideFn i > 0 and sideFn (i-1) > 0:
    -- actually Z = (1 - |pb|^2)^2 / |1 + star pb * p|^2 * Z_orig, so Z.re has SAME SIGN as Z_orig.re < 0!!
    set pb0 := pb P; set q := poincare (P.vertex i)
    have hpb := pb_mem_disk P
    have hq : q ∈ disk := poincare_mem_disk (P.vertex_mem i)
    have hpq : p = mobInv pb0 q := rfl
    have hdq : 1 - star pb0 * q ≠ 0 := by
      simpa [sub_eq_add_neg] using
        mob_denom_ne (show -pb0 ∈ disk by simpa [disk] using hpb) (le_of_lt hq)
    have hrel : ∀ k : Fin 5, sideFn (sideN P k) (sideC P k) q = 0 →
        (cc P k : ℂ) * p - cn P k =
          ((1 - Complex.normSq pb0 : ℝ) : ℂ) * ((1 - pb0 * star q) / (1 - star pb0 * q)) *
            ((sideC P k : ℂ) * q - sideN P k) := by
      intro k hfnq
      rw [hpq, mobInv]
      have h1 : (cc P k : ℂ) * ((q - pb0) / (1 - star pb0 * q)) - cn P k =
          ((cc P k : ℂ) * (q - pb0) - cn P k * (1 - star pb0 * q)) / (1 - star pb0 * q) := by
        rw [← mul_div_assoc, div_sub' hdq]; congr 1; ring
      have h2 : ((1 - Complex.normSq pb0 : ℝ) : ℂ) * ((1 - pb0 * star q) / (1 - star pb0 * q)) *
          ((sideC P k : ℂ) * q - sideN P k) =
          (((1 - Complex.normSq pb0 : ℝ) : ℂ) * (1 - pb0 * star q) *
            ((sideC P k : ℂ) * q - sideN P k)) / (1 - star pb0 * q) := by ring
      rw [h1, h2]; congr 1
      apply Complex.ext
      · simp only [cn, cc, sideFn, pb0, rdot, pow_two, Complex.normSq_apply, Complex.add_re,
          Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_re, Complex.one_im] at hfnq ⊢
        try simp only [Complex.neg_re, Complex.neg_im] at hfnq ⊢
        norm_num; linear_combination -((1 - ((pb P).re * (pb P).re + (pb P).im * (pb P).im)) * (pb P).re) * hfnq
      · simp only [cn, cc, sideFn, pb0, rdot, pow_two, Complex.normSq_apply, Complex.add_re,
          Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_re, Complex.one_im] at hfnq ⊢
        try simp only [Complex.neg_re, Complex.neg_im] at hfnq ⊢
        norm_num; linear_combination -((1 - ((pb P).re * (pb P).re + (pb P).im * (pb P).im)) * (pb P).im) * hfnq
    have hq_fn1 : sideFn (sideN P (i - 1)) (sideC P (i - 1)) q = 0 := by
      rw [sideFn_poincare _ _ (P.vertex_mem i)]
      have : rdot (sideN P (i - 1)) (P.vertex i) - sideC P (i - 1) = 0 := by
        simp only [sideC, sideN, sub_add_cancel, rdot, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
      rw [this, mul_zero]
    have hq_fn2 : sideFn (sideN P i) (sideC P i) q = 0 := by
      rw [sideFn_poincare _ _ (P.vertex_mem i), sideC, sub_self, mul_zero]
    have hrel_s : (cc P i : ℂ) * star p - star (cn P i) =
        ((1 - Complex.normSq pb0 : ℝ) : ℂ) * ((1 - star pb0 * q) / (1 - pb0 * star q)) *
          ((sideC P i : ℂ) * star q - star (sideN P i)) := by
      have hri := congr_arg star (hrel i hq_fn2)
      simp only [star_sub, star_mul, star_div₀, star_one, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_conj] at hri ⊢
      rw [show (starRingEnd ℂ) q * pb0 = pb0 * (starRingEnd ℂ) q from mul_comm _ _] at hri
      linear_combination hri
    have hdqs : 1 - pb0 * star q ≠ 0 := by
      have hs : star (1 - star pb0 * q) = 1 - pb0 * star q := by simp [mul_comm]
      rw [← hs]; exact star_ne_zero.mpr hdq
    have hZ_scale : Z = (((1 - Complex.normSq pb0) ^ 2 : ℝ) : ℂ) *
        (((sideC P (i - 1) : ℂ) * q - sideN P (i - 1)) *
          ((sideC P i : ℂ) * star q - star (sideN P i))) := by
      simp only [Z, hrel (i - 1) hq_fn1, hrel_s]; push_cast; field_simp [hdq, hdqs]
    -- And Re of original Z₀ is -kmet x u v < 0!
    set x := P.vertex i; set u := P.vertex (i - 1) - x; set v := P.vertex (i + 1) - x
    set s := Real.sqrt (1 - Complex.normSq x)
    have hxn := mem_disk_iff_normSq.mp (P.vertex_mem i)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : s ^ 2 = 1 - Complex.normSq x := Real.sq_sqrt (by linarith)
    have hdc : ((1 + s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hn1 : sideN P (i - 1) = -Complex.I * u := by simp only [sideN, u, sub_add_cancel]; ring
    have hc1 : sideC P (i - 1) = rdot (-Complex.I * u) x := by
      rw [sideC, hn1, show P.vertex (i - 1) = x + u by simp [u]]
      simp only [rdot, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; ring
    have hc2 : sideC P i = rdot (Complex.I * v) x := rfl
    have hZ0_re : (((sideC P (i - 1) : ℂ) * q - sideN P (i - 1)) *
        ((sideC P i : ℂ) * star q - star (sideN P i))).re = -kmet x u v := by
      have h1 : ((1 + s : ℝ) : ℂ) * ((sideC P (i - 1) : ℂ) * q - sideN P (i - 1)) =
          (sideC P (i - 1) : ℂ) * x - ((1 + s : ℝ) : ℂ) * sideN P (i - 1) := by
        change ((1 + s : ℝ) : ℂ) * ((sideC P (i - 1) : ℂ) * (x / ((1 + s : ℝ) : ℂ)) - _) = _
        field_simp [hdc]
      have h2 : ((1 + s : ℝ) : ℂ) * ((sideC P i : ℂ) * star q - star (sideN P i)) =
          (sideC P i : ℂ) * star x - ((1 + s : ℝ) : ℂ) * star (sideN P i) := by
        change ((1 + s : ℝ) : ℂ) * ((sideC P i : ℂ) * star (x / ((1 + s : ℝ) : ℂ)) - _) = _
        rw [star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]; field_simp [hdc]
      have hss : s * s = 1 - (x.re * x.re + x.im * x.im) := by
        simpa [Complex.normSq_apply, sq] using hs_sq
      have hmul : (1 + s) ^ 2 * (((sideC P (i - 1) : ℂ) * q - sideN P (i - 1)) *
          ((sideC P i : ℂ) * star q - star (sideN P i))).re = (1 + s) ^ 2 * (-kmet x u v) := by
        have hc_eq : ((1 + s : ℝ) : ℂ) ^ 2 * (((sideC P (i - 1) : ℂ) * q - sideN P (i - 1)) *
            ((sideC P i : ℂ) * star q - star (sideN P i))) =
            ((sideC P (i - 1) : ℂ) * x - ((1 + s : ℝ) : ℂ) * sideN P (i - 1)) *
              ((sideC P i : ℂ) * star x - ((1 + s : ℝ) : ℂ) * star (sideN P i)) := by
          rw [← h1, ← h2]; ring
        have := congr_arg Complex.re hc_eq
        rw [show (((1 + s : ℝ) : ℂ) ^ 2) = (((1 + s) ^ 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at this
        rw [this, hn1, hc1, show sideN P i = Complex.I * v from rfl, hc2]
        simp only [kmet, rdot, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im, sq]
        linear_combination ((-u.im * x.re + u.re * x.im) * (v.im * x.re - v.re * x.im)) * hss
      exact mul_left_cancel₀ (pow_ne_zero 2 (by linarith)) hmul
    have hk_pos : 0 < kmet x u v := by
      have hang := pentagon_angle P i
      have hne1 : i + 1 ≠ i - 1 := by
        intro e; have h' : (2 : Fin 5) = 0 := by
          rw [show (2 : Fin 5) = (i + 1) - (i - 1) by abel, e, sub_self]
        exact absurd (congr_arg Fin.val h') (by norm_num)
      have hne2 : i + 1 ≠ i - 1 + 1 := by
        rw [sub_add_cancel]; intro e
        exact absurd (congr_arg Fin.val (add_eq_left.mp e)) (by norm_num)
      have hcr : rcross u v ≠ 0 := by
        have hlt := pentagon_left P (i - 1) (i + 1) hne1 hne2
        have : rcross (P.vertex (i - 1 + 1) - P.vertex (i - 1))
            (P.vertex (i + 1) - P.vertex (i - 1)) = -rcross u v := by
          rw [sub_add_cancel]; simp only [u, v, rcross, Complex.sub_re, Complex.sub_im]; ring
        linarith
      have hlag : kmet x u v ^ 2 + (s * rcross u v) ^ 2 = kmet x u u * kmet x v v := by
        have hnx' : s ^ 2 = 1 - (x.re * x.re + x.im * x.im) := by
          simpa [Complex.normSq_apply] using hs_sq
        rw [mul_pow, hnx']; simp only [kmet, Complex.normSq_apply, rdot, rcross]; ring
      have hpos_prod : 0 < kmet x u u * kmet x v v := by
        rw [← hlag]; nlinarith [sq_pos_of_ne_zero (mul_ne_zero hs_pos.ne' hcr)]
      have hkuu : 0 ≤ kmet x u u := by
        rw [kmet, ← hs_sq]
        have : 0 ≤ rdot u u := by simp only [rdot]; nlinarith [sq_nonneg u.re, sq_nonneg u.im]
        nlinarith [sq_nonneg (rdot x u)]
      have hkvv : 0 ≤ kmet x v v := by
        rw [kmet, ← hs_sq]
        have : 0 ≤ rdot v v := by simp only [rdot]; nlinarith [sq_nonneg v.re, sq_nonneg v.im]
        nlinarith [sq_nonneg (rdot x v)]
      have hpos_sqrt : 0 < Real.sqrt (kmet x u u) * Real.sqrt (kmet x v v) := by
        by_contra h0; push Not at h0
        have heq0 : Real.sqrt (kmet x u u) * Real.sqrt (kmet x v v) = 0 :=
          le_antisymm h0 (by positivity)
        have : (Real.sqrt (kmet x u u) * Real.sqrt (kmet x v v)) ^ 2 = 0 := by simp [heq0]
        rw [mul_pow, Real.sq_sqrt hkuu, Real.sq_sqrt hkvv] at this; linarith
      linarith
    rw [hZ_scale, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hZ0_re]
    have hpos_sc : 0 < (1 - Complex.normSq pb0) ^ 2 :=
      sq_pos_of_pos (by linarith [mem_disk_iff_normSq.mp hpb])
    nlinarith
  -- Deduce (t2 * star t1)^2 = tau^2 and (t2 * star t1).re < 0, hence t2 * star t1 = tau!
  set w := t2 * star t1
  have hsw : star w = t1 * star t2 := by simp only [w, star_mul, star_star]
  have hrc : ((cc P (i - 1) * cR P (i - 1) * (cc P i * cR P i) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos_r.ne'
  have hsZ_eq : star Z = ((cc P (i - 1) * cR P (i - 1) * (cc P i * cR P i) : ℝ) : ℂ) * w := by
    rw [hZ_eq, ← hsw, star_mul, star_star, mul_comm]
    exact congr_arg (· * w) (Complex.conj_ofReal _)
  have hw_ratio : star w / w = tau := by
    have hZr : Z / star Z = star w / w := by
      calc Z / star Z = (((cc P (i - 1) * cR P (i - 1) * (cc P i * cR P i) : ℝ) : ℂ) * star w) /
            (((cc P (i - 1) * cR P (i - 1) * (cc P i * cR P i) : ℝ) : ℂ) * w) := by
            rw [← hsZ_eq, hZ_eq, hsw]
        _ = star w / w := mul_div_mul_left _ _ hrc
    rwa [← hZr]
  have hw_u : w * star w = 1 := by
    calc w * star w = (t1 * star t1) * (t2 * star t2) := by rw [hsw]; simp only [w]; ring
      _ = 1 := by rw [ht1_u, ht2_u, one_mul]
  have hw_ne : w ≠ 0 := fun h => by simp [h] at hw_u
  have hw_sq : w ^ 2 = tau ^ 2 := by
    have h1 : star w = tau * w := (div_eq_iff hw_ne).mp hw_ratio
    have h2 : tau * w ^ 2 = 1 := by calc tau * w ^ 2 = w * (tau * w) := by ring
      _ = w * star w := by rw [← h1]
      _ = 1 := hw_u
    calc w ^ 2 = 1 * w ^ 2 := (one_mul _).symm
      _ = tau ^ 3 * w ^ 2 := by rw [tau_cubed]
      _ = tau ^ 2 * (tau * w ^ 2) := by ring
      _ = tau ^ 2 := by rw [h2, mul_one]
  have hw_pm : w = tau ∨ w = -tau := sq_eq_sq_iff_eq_or_eq_neg.mp hw_sq
  have hw_re_neg : w.re < 0 := by
    rw [hZ_eq, ← hsw, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.star_def, Complex.conj_re] at hZ_re_neg
    exact neg_of_mul_neg_right hZ_re_neg hpos_r.le
  have hw_eq : w = tau := hw_pm.resolve_right fun h => by
    rw [h, Complex.neg_re, tau_re] at hw_re_neg; norm_num at hw_re_neg
  calc t2 = t2 * (star t1 * t1) := by rw [mul_comm (star t1), ht1_u, mul_one]
    _ = w * t1 := by simp only [w]; ring
    _ = tau * t1 := by rw [hw_eq]

lemma neg_cTan_vertex_eq (P : Pentagon) (i : Fin 5) :
    -cTan P (i - 1) (sEnd P (i - 1)) =
      Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) * cTan P i (sStart P i) := by
  rw [cTan_vertex_eq P i, ← mul_assoc, tau, ← Complex.exp_add]
  have : (((Real.pi / 3 : ℝ) : ℂ) * Complex.I + ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
      (Real.pi : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_pi_mul_I, neg_one_mul]

/-- The total clockwise turning `∑ j, (sStart P j - sEnd P j)` of the five geodesic sides is at
    most `4π/3`. -/
lemma sum_side_turn_le (P : Pentagon) :
    (∑ j : Fin 5, (sStart P j - sEnd P j)) ≤ 4 * Real.pi / 3 := by
  -- Step 1: exp (I * ∑ j, (2π/3 - (sStart j - sEnd j))) = 1
  have hstep : ∀ j : Fin 5,
      cTan P (j + 1) (sStart P (j + 1)) =
        Complex.exp (((2 * Real.pi / 3 - (sStart P j - sEnd P j) : ℝ) : ℂ) * Complex.I) *
          cTan P j (sStart P j) := by
    intro j
    have hv := cTan_vertex_eq P (j + 1)
    rw [add_sub_cancel_right] at hv
    have harc : cTan P j (sEnd P j) =
        Complex.exp (((-(sStart P j - sEnd P j) : ℝ) : ℂ) * Complex.I) *
          cTan P j (sStart P j) := by
      simp only [cTan]
      have : Complex.exp ((sEnd P j : ℂ) * Complex.I) =
          Complex.exp (((-(sStart P j - sEnd P j) : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((sStart P j : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [this]; ring
    rw [hv, harc, tau, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hprod : Complex.exp
      (((∑ j : Fin 5, (2 * Real.pi / 3 - (sStart P j - sEnd P j)) : ℝ) : ℂ) * Complex.I) = 1 := by
    have ht_ne : ∀ j : Fin 5, cTan P j (sStart P j) ≠ 0 :=
      fun j => norm_ne_zero_iff.mp (by rw [norm_cTan]; exact one_ne_zero)
    have hratio : ∀ j : Fin 5,
        Complex.exp (((2 * Real.pi / 3 - (sStart P j - sEnd P j) : ℝ) : ℂ) * Complex.I) =
          cTan P (j + 1) (sStart P (j + 1)) / cTan P j (sStart P j) :=
      fun j => (eq_div_iff (ht_ne j)).mpr (hstep j).symm
    rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    simp_rw [hratio]
    rw [Fin.prod_univ_five]; simp only [Fin.isValue, Fin.reduceAdd]
    have h0 := ht_ne 0; have h1 := ht_ne 1; have h2 := ht_ne 2
    have h3 := ht_ne 3; have h4 := ht_ne 4
    field_simp [h0, h1, h2, h3, h4]
  rcases Complex.exp_eq_one_iff.mp hprod with ⟨k, hk⟩
  have hk_re : (∑ j : Fin 5, (2 * Real.pi / 3 - (sStart P j - sEnd P j))) =
      2 * Real.pi * (k : ℝ) := by
    have := congr_arg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
      show ((2 : ℂ) * (Real.pi : ℂ) * Complex.I).re = 0 by simp,
      show ((2 : ℂ) * (Real.pi : ℂ) * Complex.I).im = 2 * Real.pi by simp] at this
    linarith
  -- Step 2: Bound each sStart j - sEnd j < π - dphi j with dphi j = arg (cp (j+1) / cp j) > 0!
  let dphi : Fin 5 → ℝ := fun j => Complex.arg (cp P (j + 1) / cp P j)
  have hdphi_bound : ∀ j : Fin 5, 0 < dphi j ∧ sStart P j - sEnd P j < Real.pi - dphi j := by
    intro j
    set s₀ := sStart P j; set s₁ := sEnd P j
    have hs10 : s₁ < s₀ := sEnd_lt_sStart P j
    -- For every s ∈ [s₁, s₀], cArc P j s ∈ disk and cArc P j s ≠ 0
    have hmem_s : ∀ s ∈ Set.Icc s₁ s₀, cArc P j s ∈ disk ∧ cArc P j s ≠ 0 := by
      intro s hs
      have hp := (cArc_mem_cPoly P j hs).1
      refine ⟨hp.1, fun h0 => ?_⟩
      have hfn := sideFn_cArc P j s
      rw [h0] at hfn; linarith [(zero_mem_cPolyInt P).2 j]
    -- Show arg (cArc s / cp j) ∈ [0, π) with strict positivity for s < s₀
    have hcr_pos : ∀ s ∈ Set.Ico s₁ s₀, 0 < rcross (cp P j) (cArc P j s) := by
      intro s ⟨hs1, hs0⟩
      rw [← cArc_sStart P j]
      have h1 : ∀ r, cArc P j r = ceo P j *
          ((-(‖co P j‖ : ℝ) : ℂ) + (cR P j : ℂ) * Complex.exp ((r : ℂ) * Complex.I)) :=
        fun r => by set M := ‖co P j‖; rw [cArc, show co P j = -(M : ℂ) * ceo P j from co_eq_neg_norm_ceo P j]; ring
      have hmul : ∀ a b c : ℂ, rcross (a * b) (a * c) = Complex.normSq a * rcross b c := by
        intro a b c; simp only [rcross, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring
      have hnceo : Complex.normSq (ceo P j) = 1 := by
        rw [Complex.normSq_eq_norm_sq, norm_ceo, one_pow]
      rw [h1 s₀, h1 s, hmul, hnceo, one_mul, Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, rcross, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        mul_zero, add_zero, zero_mul, sub_zero, mul_one, zero_add, neg_zero]
      have hform : (-‖co P j‖ + cR P j * Real.cos s₀) * (cR P j * Real.sin s) -
          cR P j * Real.sin s₀ * (-‖co P j‖ + cR P j * Real.cos s) =
          2 * cR P j * Real.sin ((s₀ - s) / 2) *
            (‖co P j‖ * Real.cos ((s₀ + s) / 2) - cR P j * Real.cos ((s₀ - s) / 2)) := by
        have hs0' : Real.sin s₀ = Real.sin ((s₀ + s) / 2) * Real.cos ((s₀ - s) / 2) +
            Real.cos ((s₀ + s) / 2) * Real.sin ((s₀ - s) / 2) := by
          conv_lhs => rw [show s₀ = (s₀ + s) / 2 + (s₀ - s) / 2 by ring]; exact Real.sin_add _ _
        have hss' : Real.sin s = Real.sin ((s₀ + s) / 2) * Real.cos ((s₀ - s) / 2) -
            Real.cos ((s₀ + s) / 2) * Real.sin ((s₀ - s) / 2) := by
          conv_lhs => rw [show s = (s₀ + s) / 2 - (s₀ - s) / 2 by ring]; exact Real.sin_sub _ _
        have hsd : Real.cos s₀ * Real.sin s - Real.sin s₀ * Real.cos s =
            -2 * Real.sin ((s₀ - s) / 2) * Real.cos ((s₀ - s) / 2) := by
          have hss : Real.cos s₀ * Real.sin s - Real.sin s₀ * Real.cos s = Real.sin (s - s₀) := by
            rw [Real.sin_sub]; ring
          rw [hss, show s - s₀ = -(2 * ((s₀ - s) / 2)) by ring, Real.sin_neg,
            Real.sin_two_mul]; ring
        calc _ = ‖co P j‖ * cR P j * (Real.sin s₀ - Real.sin s) +
              cR P j ^ 2 * (Real.cos s₀ * Real.sin s - Real.sin s₀ * Real.cos s) := by ring
          _ = _ := by rw [hsd, hs0', hss']; ring
      rw [hform]
      have ha0 := abs_lt.mp (abs_sStart_lt P j); have ha1 := abs_lt.mp (abs_sEnd_lt P j)
      have hsin_p : 0 < Real.sin ((s₀ - s) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hcd_p : 0 < Real.cos ((s₀ - s) / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hcd_le : Real.cos ((s₀ - s) / 2) ≤ 1 := Real.cos_le_one _
      have hc0 := (cArc_mem_disk_iff P j s₀).mp (hmem_s s₀ ⟨hs10.le, le_rfl⟩).1
      have hcs := (cArc_mem_disk_iff P j s).mp (hmem_s s ⟨hs1, hs0.le⟩).1
      have hpc : 2 * Real.cos ((s₀ + s) / 2) * Real.cos ((s₀ - s) / 2) =
          Real.cos s₀ + Real.cos s := by
        have e1 : Real.cos s₀ = Real.cos ((s₀ + s) / 2) * Real.cos ((s₀ - s) / 2) -
            Real.sin ((s₀ + s) / 2) * Real.sin ((s₀ - s) / 2) := by
          conv_lhs => rw [show s₀ = (s₀ + s) / 2 + (s₀ - s) / 2 by ring]; exact Real.cos_add _ _
        have e2 : Real.cos s = Real.cos ((s₀ + s) / 2) * Real.cos ((s₀ - s) / 2) +
            Real.sin ((s₀ + s) / 2) * Real.sin ((s₀ - s) / 2) := by
          conv_lhs => rw [show s = (s₀ + s) / 2 - (s₀ - s) / 2 by ring]; exact Real.cos_sub _ _
        linarith
      have hR := cR_pos P j
      have hf2 : 0 < ‖co P j‖ * Real.cos ((s₀ + s) / 2) - cR P j * Real.cos ((s₀ - s) / 2) := by
        have hcsq : Real.cos ((s₀ - s) / 2) ^ 2 ≤ 1 := by nlinarith [hcd_p, hcd_le]
        have h2R : 2 * cR P j * Real.cos ((s₀ - s) / 2) ^ 2 ≤ 2 * cR P j :=
          mul_le_of_le_one_right (by linarith) hcsq
        have hmul2 : 0 < 2 * Real.cos ((s₀ - s) / 2) *
            (‖co P j‖ * Real.cos ((s₀ + s) / 2) - cR P j * Real.cos ((s₀ - s) / 2)) := by
          calc (0 : ℝ) < ‖co P j‖ * (Real.cos s₀ + Real.cos s) -
                  2 * cR P j * Real.cos ((s₀ - s) / 2) ^ 2 := by linarith
            _ = _ := by rw [← hpc]; ring
        exact pos_of_mul_pos_right hmul2 (by linarith)
      exact mul_pos (mul_pos (by linarith) hsin_p) hf2
    have him_pos : ∀ s ∈ Set.Ico s₁ s₀, 0 < (cArc P j s / cp P j).im := by
      intro s hs
      have hcp_ns : 0 < Complex.normSq (cp P j) := Complex.normSq_pos.mpr (cp_ne_zero P j)
      have : (cArc P j s / cp P j).im =
          rcross (cp P j) (cArc P j s) / Complex.normSq (cp P j) := by
        rw [Complex.div_im]; simp only [rcross]; ring
      rw [this]; exact div_pos (hcr_pos s hs) hcp_ns
    have hdphi_pos : 0 < dphi j := by
      have him := him_pos s₁ ⟨le_rfl, hs10⟩
      rw [cArc_sEnd P j] at him
      have hwne : cp P (j + 1) / cp P j ≠ 0 := div_ne_zero (cp_ne_zero P _) (cp_ne_zero P _)
      have hsin_a : 0 < Real.sin (dphi j) := by
        change 0 < Real.sin (Complex.arg (cp P (j + 1) / cp P j))
        rw [Complex.sin_arg]; exact div_pos him (norm_pos_iff.mpr hwne)
      by_contra hle; push Not at hle
      have hge := Complex.neg_pi_lt_arg (cp P (j + 1) / cp P j)
      have : Real.sin (dphi j) ≤ 0 := by
        rw [show dphi j = -(-dphi j) by ring, Real.sin_neg]
        exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by change -Complex.arg _ ≤ _; linarith))
      linarith
    -- Also z(s) := (-cArc P j s) / (ceo P j * exp(s * I)) has Re z(s) > 0 for all s ∈ [s₁, s₀]!
    let zf : ℝ → ℂ := fun s => (-cArc P j s) / (ceo P j * Complex.exp ((s : ℂ) * Complex.I))
    have hzf_re : ∀ s ∈ Set.Icc s₁ s₀, 0 < (zf s).re := by
      intro s hs
      have hzeq : zf s = (‖co P j‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I) -
          (cR P j : ℂ) := by
        have h1 : -cArc P j s = ceo P j *
            ((‖co P j‖ : ℂ) - (cR P j : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) := by
          set M := ‖co P j‖
          rw [cArc, show co P j = -(M : ℂ) * ceo P j from co_eq_neg_norm_ceo P j]; ring
        have hne : ceo P j * Complex.exp ((s : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (ceo_ne_zero P j) (Complex.exp_ne_zero _)
        simp only [zf]; rw [h1, div_eq_iff hne]
        have he : Complex.exp (((-s : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((s : ℂ) * Complex.I) = 1 := by
          rw [← Complex.exp_add, show ((-s : ℝ) : ℂ) * Complex.I + (s : ℂ) * Complex.I = 0
            by push_cast; ring, Complex.exp_zero]
        calc ceo P j * ((‖co P j‖ : ℂ) - (cR P j : ℂ) * Complex.exp ((s : ℂ) * Complex.I))
            = ceo P j * ((‖co P j‖ : ℂ) *
                (Complex.exp (((-s : ℝ) : ℂ) * Complex.I) * Complex.exp ((s : ℂ) * Complex.I)) -
              (cR P j : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) := by rw [he, mul_one]
          _ = _ := by ring
      rw [hzeq, Complex.exp_mul_I]
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.sub_re, Complex.mul_re,
        Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, Real.cos_neg]
      linarith [(cArc_mem_disk_iff P j s).mp (hmem_s s hs).1]
    -- Define g(s) = arg(cArc s / cp j) + (s₀ - s) - (arg(zf s) - arg(zf s₀)) on [s₁, s₀]:
    -- continuous, exp(g(s)*I) = 1, g(s₀) = 0, hence g(s₁) = 0!
    let gf : ℝ → ℝ := fun s =>
      Complex.arg (cArc P j s / cp P j) + (s₀ - s) - (Complex.arg (zf s) - Complex.arg (zf s₀))
    have hgf_cont : ContinuousOn gf (Set.Icc s₁ s₀) := by
      have hc_arc : Continuous (cArc P j) := by unfold cArc; fun_prop
      have hc1 : ContinuousOn (fun s => Complex.arg (cArc P j s / cp P j)) (Set.Icc s₁ s₀) := by
        intro s hs
        have hslit : cArc P j s / cp P j ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]
          by_cases heq : s = s₀
          · subst heq; left; rw [cArc_sStart P j, div_self (cp_ne_zero P j)]; norm_num
          · right; exact (him_pos s ⟨hs.1, lt_of_le_of_ne hs.2 heq⟩).ne'
        have hcd : Continuous (fun r => cArc P j r / cp P j) := hc_arc.div_const _
        exact (ContinuousAt.comp (g := Complex.arg) (f := fun r => cArc P j r / cp P j)
          (Complex.continuousAt_arg hslit) hcd.continuousAt).continuousWithinAt
      have hc_zf : Continuous zf :=
        hc_arc.neg.div (continuous_const.mul (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const)))
          fun r => mul_ne_zero (ceo_ne_zero P j) (Complex.exp_ne_zero _)
      have hc2 : ContinuousOn (fun s => Complex.arg (zf s)) (Set.Icc s₁ s₀) := fun s hs =>
        (ContinuousAt.comp (g := Complex.arg)
          (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl (hzf_re s hs))))
          hc_zf.continuousAt).continuousWithinAt
      exact (hc1.add (continuousOn_const.sub continuousOn_id)).sub (hc2.sub continuousOn_const)
    have hgf_exp : ∀ s ∈ Set.Icc s₁ s₀, Complex.exp ((gf s : ℂ) * Complex.I) = 1 := by
      intro s hs
      have harg_exp : ∀ w : ℂ, w ≠ 0 → Complex.exp ((Complex.arg w : ℂ) * Complex.I) =
          w / (‖w‖ : ℂ) := fun w hw => by
        rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)), mul_comm]
        exact Complex.norm_mul_exp_arg_mul_I w
      have hw1 : cArc P j s / cp P j ≠ 0 := div_ne_zero (hmem_s s hs).2 (cp_ne_zero P j)
      have hz1 : zf s ≠ 0 := fun h => by have := hzf_re s hs; simp [h] at this
      have hz0 : zf s₀ ≠ 0 := fun h => by have := hzf_re s₀ ⟨hs10.le, le_rfl⟩; simp [h] at this
      have hsplit : ((gf s : ℂ) * Complex.I) =
          (Complex.arg (cArc P j s / cp P j) : ℂ) * Complex.I +
          (((s₀ - s : ℝ) : ℂ) * Complex.I) +
          (-((Complex.arg (zf s) : ℂ) * Complex.I)) +
          (Complex.arg (zf s₀) : ℂ) * Complex.I := by simp only [gf]; push_cast; ring
      rw [hsplit, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_neg,
        harg_exp _ hw1, harg_exp _ hz1, harg_exp _ hz0]
      have hrat : (cArc P j s / cp P j) * Complex.exp (((s₀ - s : ℝ) : ℂ) * Complex.I) *
          (zf s)⁻¹ * zf s₀ = 1 := by
        simp only [zf]
        rw [cArc_sStart P j]
        have hes : Complex.exp (((s₀ - s : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((s : ℂ) * Complex.I) = Complex.exp ((s₀ : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hcp := cp_ne_zero P j
        have hws := (hmem_s s hs).2
        have hceo := ceo_ne_zero P j
        have he1 := Complex.exp_ne_zero ((s : ℂ) * Complex.I)
        have he0 := Complex.exp_ne_zero ((s₀ : ℂ) * Complex.I)
        rw [div_mul_eq_mul_div, inv_div, div_mul_div_comm, mul_div_assoc]
        field_simp [hcp, hws, hceo, he1, he0]
        rw [mul_comm Complex.I (s : ℂ), mul_comm Complex.I (s₀ : ℂ)]; exact hes
      have hnorm_eq : ‖cArc P j s / cp P j‖ * ‖zf s₀‖ = ‖zf s‖ := by
        have h1 := congr_arg (‖·‖) hrat
        simp only [norm_mul, norm_inv, Complex.norm_exp_ofReal_mul_I, mul_one, norm_one] at h1
        have hnz : ‖zf s‖ ≠ 0 := norm_ne_zero_iff.mpr hz1
        have h2 : ‖cArc P j s / cp P j‖ * ‖zf s₀‖ * ‖zf s‖⁻¹ = 1 := by linear_combination h1
        exact mul_right_cancel₀ (inv_ne_zero hnz) (h2.trans (mul_inv_cancel₀ hnz).symm)
      have hn1 : (‖cArc P j s / cp P j‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw1)
      have hn2 : (‖zf s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz1)
      have hn3 : (‖zf s₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0)
      have hnc : (‖cArc P j s / cp P j‖ : ℂ) * (‖zf s₀‖ : ℂ) = (‖zf s‖ : ℂ) := by
        exact_mod_cast hnorm_eq
      calc cArc P j s / cp P j / (‖cArc P j s / cp P j‖ : ℂ) *
            Complex.exp (((s₀ - s : ℝ) : ℂ) * Complex.I) *
            (zf s / (‖zf s‖ : ℂ))⁻¹ * (zf s₀ / (‖zf s₀‖ : ℂ))
          = (cArc P j s / cp P j * Complex.exp (((s₀ - s : ℝ) : ℂ) * Complex.I) *
              (zf s)⁻¹ * zf s₀) *
            ((‖zf s‖ : ℂ) / ((‖cArc P j s / cp P j‖ : ℂ) * (‖zf s₀‖ : ℂ))) := by
            rw [inv_div]; ring
        _ = 1 := by rw [hrat, one_mul, hnc, div_self hn2]
    have hgf_s0 : gf s₀ = 0 := by
      simp only [gf, sub_self, add_zero]
      rw [show cArc P j s₀ = cp P j from cArc_sStart P j, div_self (cp_ne_zero P j),
        Complex.arg_one, sub_self]
    -- Continuous function into 2π ℤ on connected [s₁, s₀] is constant!
    have hgf_zero : gf s₁ = 0 := by
      have hint : ∀ s ∈ Set.Icc s₁ s₀, ∃ m : ℤ, gf s = 2 * Real.pi * (m : ℝ) := by
        intro s hs
        rcases Complex.exp_eq_one_iff.mp (hgf_exp s hs) with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        have := congr_arg Complex.im hm
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_one, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
          show ((2 : ℂ) * (Real.pi : ℂ) * Complex.I).re = 0 by simp,
          show ((2 : ℂ) * (Real.pi : ℂ) * Complex.I).im = 2 * Real.pi by simp] at this
        linarith
      by_contra hne
      rcases hint s₁ ⟨le_rfl, hs10.le⟩ with ⟨m, hm⟩
      have hm_ne : m ≠ 0 := fun h0 => hne (by simp [hm, h0])
      by_cases hpos : 0 < m
      · have hge : Real.pi ≤ gf s₁ := by
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpos
          nlinarith [Real.pi_pos]
        have hivt : Real.pi ∈ gf '' Set.Icc s₁ s₀ :=
          intermediate_value_Icc' hs10.le hgf_cont ⟨by linarith [Real.pi_pos], hge⟩
        rcases hivt with ⟨r, hr, hgr⟩
        rcases hint r hr with ⟨mr, hmr⟩
        rw [hgr] at hmr
        have : (2 : ℝ) * (mr : ℝ) = 1 :=
          mul_left_cancel₀ Real.pi_ne_zero (by linarith)
        have h2 : (2 : ℤ) * mr = 1 := by exact_mod_cast this
        omega
      · have hneg : m ≤ -1 := by omega
        have hle : gf s₁ ≤ -Real.pi := by
          have : (m : ℝ) ≤ -1 := by exact_mod_cast hneg
          nlinarith [Real.pi_pos]
        have hivt : -Real.pi ∈ gf '' Set.Icc s₁ s₀ :=
          intermediate_value_Icc hs10.le hgf_cont ⟨hle, by linarith [Real.pi_pos]⟩
        rcases hivt with ⟨r, hr, hgr⟩
        rcases hint r hr with ⟨mr, hmr⟩
        rw [hgr] at hmr
        have : (2 : ℝ) * (mr : ℝ) = -1 :=
          mul_left_cancel₀ Real.pi_ne_zero (by linarith)
        have h2 : (2 : ℤ) * mr = -1 := by exact_mod_cast this
        omega
    have ha_z1 : |Complex.arg (zf s₁)| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hzf_re s₁ ⟨le_rfl, hs10.le⟩))
    have ha_z0 : |Complex.arg (zf s₀)| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hzf_re s₀ ⟨hs10.le, le_rfl⟩))
    have heq_s1 : dphi j + (s₀ - s₁) = Complex.arg (zf s₁) - Complex.arg (zf s₀) := by
      have h1 : Complex.arg (cArc P j s₁ / cp P j) = dphi j := by
        rw [show cArc P j s₁ = cp P (j + 1) from cArc_sEnd P j]
      simp only [gf, h1] at hgf_zero; linarith
    refine ⟨hdphi_pos, ?_⟩
    rw [abs_lt] at ha_z1 ha_z0; linarith
  -- Step 3: ∑ j, dphi j ≥ 2π (since exp(I * ∑ dphi) = 1 and each dphi j > 0!)
  have hdphi_exp : Complex.exp (((∑ j : Fin 5, dphi j : ℝ) : ℂ) * Complex.I) = 1 := by
    have harg_exp : ∀ j : Fin 5, Complex.exp ((dphi j : ℂ) * Complex.I) =
        (cp P (j + 1) / cp P j) / (‖cp P (j + 1) / cp P j‖ : ℂ) := fun j => by
      have hw : cp P (j + 1) / cp P j ≠ 0 := div_ne_zero (cp_ne_zero P _) (cp_ne_zero P _)
      rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)), mul_comm]
      exact Complex.norm_mul_exp_arg_mul_I _
    rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    simp_rw [harg_exp, norm_div, Complex.ofReal_div]
    rw [Fin.prod_univ_five]; simp only [Fin.isValue, Fin.reduceAdd]
    have h0 := cp_ne_zero P 0; have h1 := cp_ne_zero P 1; have h2 := cp_ne_zero P 2
    have h3 := cp_ne_zero P 3; have h4 := cp_ne_zero P 4
    have n0 : (‖cp P 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
    have n1 : (‖cp P 1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h1)
    have n2 : (‖cp P 2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h2)
    have n3 : (‖cp P 3‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h3)
    have n4 : (‖cp P 4‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h4)
    field_simp [h0, h1, h2, h3, h4, n0, n1, n2, n3, n4]
  rcases Complex.exp_eq_one_iff.mp hdphi_exp with ⟨m, hm⟩
  have hm_re : (∑ j : Fin 5, dphi j) = (m : ℝ) * (2 * Real.pi) := by
    have hmi := congr_arg Complex.im hm
    rw [show (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
      (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring] at hmi
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero] using hmi
  have hdphi_sum_pos : 0 < ∑ j : Fin 5, dphi j :=
    Finset.sum_pos (fun j _ => (hdphi_bound j).1) Finset.univ_nonempty
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
    have hm_int : (0 : ℤ) < m := by exact_mod_cast hm_pos
    exact_mod_cast (show (1 : ℤ) ≤ m by omega)
  have hdphi_ge : 2 * Real.pi ≤ ∑ j : Fin 5, dphi j := by nlinarith [Real.pi_pos]
  have hturn_lt : (∑ j : Fin 5, (sStart P j - sEnd P j)) < 3 * Real.pi := by
    have hsum_lt : (∑ j : Fin 5, (sStart P j - sEnd P j)) < ∑ j : Fin 5, (Real.pi - dphi j) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => (hdphi_bound j).2
    conv at hsum_lt => rhs; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast at hsum_lt; linarith
  -- From hk_re: 10π/3 - ∑ turn = 2π k, and ∑ turn < 3π => 2π k > π/3 > 0 => k ≥ 1 => ∑ turn ≤ 4π/3!
  have hsum_split : (∑ j : Fin 5, (2 * Real.pi / 3 - (sStart P j - sEnd P j))) =
      10 * Real.pi / 3 - ∑ j : Fin 5, (sStart P j - sEnd P j) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]; ring
  rw [hsum_split] at hk_re
  have hk_pos : (0 : ℝ) < (k : ℝ) :=
    pos_of_mul_pos_right (show 0 < 2 * Real.pi * (k : ℝ) by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have hk_int : (0 : ℤ) < k := by exact_mod_cast hk_pos
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  nlinarith [Real.pi_pos]

/-! #### 4.4 Centered Wronskian and finite zero factorization on `Metric.ball 0 r'` -/

noncomputable def cWron (P : Pentagon) (f : Tuple) (ζ : ℂ) : ℂ :=
  wron (fun a => f a.castSucc) (mob (pb P) ζ) * deriv (mob (pb P)) ζ ^ 6

lemma mob_analyticOnNhd {p : ℂ} (hp : p ∈ disk) : AnalyticOnNhd ℂ (mob p) disk := by
  have hd : DifferentiableOn ℂ (mob p) disk := fun ζ hζ =>
    (hasDerivAt_mob hp (le_of_lt hζ)).differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd isOpen_disk

lemma deriv_mob_ne_zero {p ζ : ℂ} (hp : p ∈ disk) (hζ : ζ ∈ disk) :
    deriv (mob p) ζ ≠ 0 := by
  rw [(hasDerivAt_mob hp (le_of_lt hζ)).deriv]
  have hp1 : Complex.normSq p < 1 := mem_disk_iff_normSq.mp hp
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith))
    (pow_ne_zero 2 (mob_denom_ne hp (le_of_lt hζ)))

lemma cWron_props {P : Pentagon} {f : Tuple} (hf : IsSolution P 0 f)
    (hne : ∃ k, ∃ z ∈ disk, f k z ≠ 0) :
    AnalyticOnNhd ℂ (cWron P f) disk ∧
    (∃ ζ ∈ disk, cWron P f ζ ≠ 0) ∧
    (∀ j : Fin 5, ∀ ζ ∈ disk,
      cWron P f (gphi (cn P j) (cc P j) ζ) * deriv (gphi (cn P j) (cc P j)) ζ ^ 6 =
        star (cWron P f (star ζ))) ∧
    (∀ i : Fin 5, ∃ V : ℂ → ℂ, AnalyticOnNhd ℂ V disk ∧
      ∀ ζ ∈ disk, cWron P f ζ = (ζ - cp P i) ^ 6 * V ζ) := by
  set g : Fin 4 → ℂ → ℂ := fun a => f a.castSucc
  have hg : ∀ a : Fin 4, AnalyticOnNhd ℂ (g a) disk :=
    fun a => (hf.1 a.castSucc).analyticOnNhd isOpen_disk
  have hW : AnalyticOnNhd ℂ (wron g) disk := analyticOnNhd_wronN hg
  have hpb := pb_mem_disk P
  have hm := mob_analyticOnNhd hpb
  have hcW : AnalyticOnNhd ℂ (cWron P f) disk := fun ζ hζ =>
    ((hW _ (mob_mem_disk hpb hζ)).comp (hm ζ hζ)).mul ((hm.deriv ζ hζ).pow 6)
  have hcW_ne : ∃ ζ ∈ disk, cWron P f ζ ≠ 0 := by
    by_contra hall; push Not at hall
    have hW0 : ∀ z ∈ disk, wron g z = 0 := by
      intro z hz
      set ζ := mobInv (pb P) z
      have hζ : ζ ∈ disk := mobInv_mem_disk hpb hz
      have h0 := hall ζ hζ
      unfold cWron at h0; rw [mob_mobInv hpb hz] at h0
      exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 6 (deriv_mob_ne_zero hpb hζ))
    rcases wronN_eq_zero_linear_dep 4 isOpen_disk isPreconnected_disk
      ⟨0, by simp [disk]⟩ hg hW0 with ⟨c, hc_ne, hc_sum⟩
    exact hc_ne (sol_linear_indep hf hne c hc_sum)
  have hcW_refl : ∀ j : Fin 5, ∀ ζ ∈ disk,
      cWron P f (gphi (cn P j) (cc P j) ζ) * deriv (gphi (cn P j) (cc P j)) ζ ^ 6 =
        star (cWron P f (star ζ)) := by
    intro j ζ hζ
    have hΔ' := cc_sq_lt P j; have hΔ := sideC_sq_lt P j
    set φ' := gphi (cn P j) (cc P j); set φ := gphi (sideN P j) (sideC P j)
    have hsp : star (pb P) ∈ disk := star_mem_disk hpb
    have hd_lhs : HasDerivAt (fun x => mob (pb P) (φ' x))
        (deriv (mob (pb P)) (φ' ζ) * deriv φ' ζ) ζ :=
      (hasDerivAt_mob hpb (le_of_lt (gphi_mem_disk hΔ' hζ))).differentiableAt.hasDerivAt.comp ζ
        (hasDerivAt_gphi hΔ' (le_of_lt hζ)).differentiableAt.hasDerivAt
    have hd_rhs : HasDerivAt (fun x => φ (mob (star (pb P)) x))
        (deriv φ (mob (star (pb P)) ζ) * deriv (mob (star (pb P))) ζ) ζ :=
      (hasDerivAt_gphi hΔ (le_of_lt (mob_mem_disk hsp hζ))).differentiableAt.hasDerivAt.comp ζ
        (hasDerivAt_mob hsp (le_of_lt hζ)).differentiableAt.hasDerivAt
    have hd_eq : deriv (mob (pb P)) (φ' ζ) * deriv φ' ζ =
        deriv φ (mob (star (pb P)) ζ) * deriv (mob (star (pb P))) ζ :=
      hd_lhs.unique (hd_rhs.congr_of_eventuallyEq
        (eventually_of_mem (isOpen_disk.mem_nhds hζ) fun x hx => mob_gphi_cn P j hx))
    have hdm_star : deriv (mob (star (pb P))) ζ = star (deriv (mob (pb P)) (star ζ)) := by
      rw [(hasDerivAt_mob hsp (le_of_lt hζ)).deriv,
        (hasDerivAt_mob hpb (le_of_lt (star_mem_disk hζ))).deriv]
      have hns : Complex.normSq (star (pb P)) = Complex.normSq (pb P) := Complex.normSq_conj _
      rw [hns, star_div₀, star_pow, star_add, star_one, star_mul, star_star, star_star,
        Complex.star_def, Complex.conj_ofReal]
      congr 2; ring
    have hmob_st : star (mob (star (pb P)) ζ) = mob (pb P) (star ζ) := by
      simp only [mob, star_div₀, star_add, star_one, star_mul, star_star]; congr 2; ring
    calc cWron P f (φ' ζ) * deriv φ' ζ ^ 6
        = wron g (mob (pb P) (φ' ζ)) * (deriv (mob (pb P)) (φ' ζ) * deriv φ' ζ) ^ 6 := by
          simp only [cWron, mul_pow]; ring
      _ = wron g (φ (mob (star (pb P)) ζ)) *
            deriv φ (mob (star (pb P)) ζ) ^ 6 * deriv (mob (star (pb P))) ζ ^ 6 := by
          rw [mob_gphi_cn P j hζ, hd_eq, mul_pow]; ring
      _ = star (wron g (star (mob (star (pb P)) ζ))) *
            star (deriv (mob (pb P)) (star ζ)) ^ 6 := by
          rw [sol_wron_gphi hf j (mob_mem_disk hsp hζ), hdm_star]
      _ = star (cWron P f (star ζ)) := by
          rw [hmob_st, ← star_pow, mul_comm, ← star_mul]; rfl
  have hcW_vert : ∀ i : Fin 5, ∃ V : ℂ → ℂ, AnalyticOnNhd ℂ V disk ∧
      ∀ ζ ∈ disk, cWron P f ζ = (ζ - cp P i) ^ 6 * V ζ := by
    intro i
    rcases sol_wron_vertex_order6 hf i with ⟨V₀, hV₀, hV₀_eq⟩
    set q := poincare (P.vertex i)
    have hq : q ∈ disk := poincare_mem_disk (P.vertex_mem i)
    have hcp_d : cp P i ∈ disk := (cp_mem_cPoly P i).1
    have hq_eq : q = mob (pb P) (cp P i) := (mob_mobInv hpb hq).symm
    have hsub : ∀ ζ ∈ disk, mob (pb P) ζ - q =
        (ζ - cp P i) * ((1 - Complex.normSq (pb P) : ℝ) : ℂ) /
          ((1 + star (pb P) * ζ) * (1 + star (pb P) * cp P i)) := by
      intro ζ hζ
      have hd1 := mob_denom_ne hpb (le_of_lt hζ)
      have hd2 := mob_denom_ne hpb (le_of_lt hcp_d)
      rw [hq_eq, mob, mob, div_sub_div _ _ hd1 hd2]; congr 1
      have hps : pb P * star (pb P) = ((Complex.normSq (pb P) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      calc (ζ + pb P) * (1 + star (pb P) * cp P i) - (1 + star (pb P) * ζ) * (cp P i + pb P)
          = (ζ - cp P i) * (1 - pb P * star (pb P)) := by ring
        _ = _ := by rw [hps]; push_cast; ring
    refine ⟨fun ζ => (((1 - Complex.normSq (pb P) : ℝ) : ℂ) /
        ((1 + star (pb P) * ζ) * (1 + star (pb P) * cp P i))) ^ 6 *
        V₀ (mob (pb P) ζ) * deriv (mob (pb P)) ζ ^ 6, ?_, ?_⟩
    · intro ζ hζ
      have hden_ne : (1 + star (pb P) * ζ) * (1 + star (pb P) * cp P i) ≠ 0 :=
        mul_ne_zero (mob_denom_ne hpb (le_of_lt hζ)) (mob_denom_ne hpb (le_of_lt hcp_d))
      have hfrac : AnalyticAt ℂ (fun x => ((1 - Complex.normSq (pb P) : ℝ) : ℂ) /
          ((1 + star (pb P) * x) * (1 + star (pb P) * cp P i))) ζ :=
        analyticAt_const.div
          ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).mul analyticAt_const)
          hden_ne
      exact ((hfrac.pow 6).mul ((hV₀ _ (mob_mem_disk hpb hζ)).comp (hm ζ hζ))).mul
        ((hm.deriv ζ hζ).pow 6)
    · intro ζ hζ
      simp only [cWron, hV₀_eq _ (mob_mem_disk hpb hζ), hsub ζ hζ, mul_div_assoc, mul_pow]
      ring
  exact ⟨hcW, hcW_ne, hcW_refl, hcW_vert⟩

/-- Global peeling of a zero `q ∈ disk` of a nonzero analytic function on `disk`. -/
lemma peel_zero_disk {W : ℂ → ℂ} (hW : AnalyticOnNhd ℂ W disk)
    (hne : ∃ z ∈ disk, W z ≠ 0) {q : ℂ} (hq : q ∈ disk) :
    ∃ (m : ℕ) (U : ℂ → ℂ), AnalyticOnNhd ℂ U disk ∧ U q ≠ 0 ∧
      ∀ z ∈ disk, W z = (z - q) ^ m * U z := by
  have hne_at : ¬ (W =ᶠ[𝓝 q] 0) := fun hev => by
    rcases hne with ⟨z, hz, hWz⟩
    exact hWz (hW.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_disk hq hev hz)
  rcases (hW q hq).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne_at with ⟨m', g', hg'_c, hg'_ne, hg'_eq⟩
  have hstep : ∀ (k : ℕ) {F : ℂ → ℂ}, AnalyticOnNhd ℂ F disk →
      (∀ᶠ z in 𝓝 q, F z = (z - q) ^ k * g' z) →
      ∃ U : ℂ → ℂ, AnalyticOnNhd ℂ U disk ∧ U q = g' q ∧
        ∀ z ∈ disk, F z = (z - q) ^ k * U z := by
    intro k; induction k with
    | zero =>
        intro F hF hFeq
        exact ⟨F, hF, by simpa using Filter.Eventually.self_of_nhds hFeq, fun _ _ => by simp⟩
    | succ k ih =>
        intro F hF hFeq
        have hFq : F q = 0 := by
          have := Filter.Eventually.self_of_nhds hFeq; simpa using this
        have hds : AnalyticOnNhd ℂ (dslope F q) disk :=
          ((Complex.differentiableOn_dslope (isOpen_disk.mem_nhds hq)).mpr
            hF.differentiableOn).analyticOnNhd isOpen_disk
        have hF_fac : ∀ z, F z = (z - q) * dslope F q z := fun z => by
          have := sub_smul_dslope F q z
          simp only [hFq, sub_zero, smul_eq_mul] at this
          exact this.symm
        have haway : ∀ᶠ z in 𝓝[≠] q, (z - q) ^ k * g' z = dslope F q z := by
          rw [eventually_nhdsWithin_iff]
          filter_upwards [hFeq] with z hz hzq
          have h1 := hF_fac z; rw [hz, pow_succ', mul_assoc] at h1
          exact mul_left_cancel₀ (sub_ne_zero.mpr hzq) h1
        have hcont2 : ContinuousAt (fun z => (z - q) ^ k * g' z) q :=
          ((continuousAt_id.sub continuousAt_const).pow k).mul hg'_c.continuousAt
        have hq_eq : dslope F q q = (q - q) ^ k * g' q :=
          tendsto_nhds_unique
            (((hds q hq).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
              (haway.mono fun _ h => h.symm))
            (hcont2.tendsto.mono_left nhdsWithin_le_nhds)
        have hds_eq : ∀ᶠ z in 𝓝 q, dslope F q z = (z - q) ^ k * g' z := by
          filter_upwards [hFeq] with z hz
          by_cases hzq : z = q
          · subst hzq; exact hq_eq
          · have h1 := hF_fac z; rw [hz, pow_succ', mul_assoc] at h1
            exact (mul_left_cancel₀ (sub_ne_zero.mpr hzq) h1).symm
        rcases ih hds hds_eq with ⟨U, hU, hUq, hUfac⟩
        exact ⟨U, hU, hUq, fun z hz => by rw [hF_fac z, hUfac z hz, pow_succ']; ring⟩
  have hg'_eq' : ∀ᶠ z in 𝓝 q, W z = (z - q) ^ m' * g' z := by
    simpa [smul_eq_mul] using hg'_eq
  rcases hstep m' hW hg'_eq' with ⟨U, hU, hUq, hUfac⟩
  exact ⟨m', U, hU, hUq ▸ hg'_ne, hUfac⟩

/-- Global finite-zero factorization of `W` on `Metric.ball 0 r'` (`r' < 1`). -/
lemma factor_zeros_ball {W : ℂ → ℂ} (hW : AnalyticOnNhd ℂ W disk)
    (hne : ∃ z ∈ disk, W z ≠ 0) {r' : ℝ} (_hr0 : 0 < r') (hr1 : r' < 1) :
    ∃ (Z : Finset ℂ) (ord : ℂ → ℕ) (H : ℂ → ℂ),
      (∀ q ∈ Z, q ∈ Metric.ball (0 : ℂ) r' ∧ 1 ≤ ord q) ∧
      AnalyticOnNhd ℂ H disk ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r', H z ≠ 0) ∧
      (∀ z ∈ disk, W z = (∏ q ∈ Z, (z - q) ^ ord q) * H z) := by
  have hfin : {z ∈ Metric.closedBall (0 : ℂ) r' | W z = 0}.Finite := by
    have hK : IsCompact (Metric.closedBall (0 : ℂ) r') := isCompact_closedBall 0 r'
    have hiso : ∀ z ∈ Metric.closedBall (0 : ℂ) r',
        ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ (V ∩ {w | W w = 0}).Subsingleton := by
      intro z hz
      have hzd : z ∈ disk := by
        change ‖z‖ < 1; rw [Metric.mem_closedBall, dist_zero_right] at hz; linarith
      rcases (hW z hzd).eventually_eq_zero_or_eventually_ne_zero with h0 | hne'
      · exfalso; rcases hne with ⟨w, hw, hWw⟩
        exact hWw (hW.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_disk hzd h0 hw)
      · rw [eventually_nhdsWithin_iff] at hne'
        rcases Metric.eventually_nhds_iff.mp hne' with ⟨δ, hδ, hball⟩
        refine ⟨Metric.ball z δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, ?_⟩
        intro a ⟨ha1, ha2⟩ b ⟨hb1, hb2⟩
        have haz : a = z := by by_contra h; exact hball (Metric.mem_ball.mp ha1) h ha2
        have hbz : b = z := by by_contra h; exact hball (Metric.mem_ball.mp hb1) h hb2
        rw [haz, hbz]
    choose V hVo hzV hVsub using hiso
    rcases hK.elim_nhds_subcover' V (fun z hz => (hVo z hz).mem_nhds (hzV z hz))
      with ⟨t, hcov⟩
    refine (t.finite_toSet.biUnion fun z _ =>
      (hVsub z.1 z.2).finite).subset fun w ⟨hwK, hw0⟩ => ?_
    rcases Set.mem_iUnion₂.mp (hcov hwK) with ⟨z, hzt, hwV⟩
    exact Set.mem_biUnion hzt ⟨hwV, hw0⟩
  let Z : Finset ℂ := hfin.toFinset.filter fun q => q ∈ Metric.ball (0 : ℂ) r'
  have hZ_iff : ∀ q : ℂ, q ∈ Z ↔ q ∈ Metric.ball (0 : ℂ) r' ∧ W q = 0 := by
    intro q
    simp only [Z, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨⟨_, h0⟩, hb⟩ => ⟨hb, h0⟩,
      fun ⟨hb, h0⟩ => ⟨⟨Metric.ball_subset_closedBall hb, h0⟩, hb⟩⟩
  -- Factor out all points of any subset S ⊆ Z by Finset.induction
  have hind : ∀ S : Finset ℂ, S ⊆ Z →
      ∃ (ord : ℂ → ℕ) (H : ℂ → ℂ),
        (∀ q ∈ S, 1 ≤ ord q) ∧ AnalyticOnNhd ℂ H disk ∧
        (∀ q ∈ S, H q ≠ 0) ∧
        (∀ z ∈ disk, W z = (∏ q ∈ S, (z - q) ^ ord q) * H z) := by
    intro S; refine Finset.induction_on S ?_ ?_
    · intro _; exact ⟨fun _ => 0, W, by simp, hW, by simp, fun _ _ => by simp⟩
    · intro a s has ih hsub
      rcases ih (Finset.Subset.trans (Finset.subset_insert a s) hsub) with
        ⟨ord0, H0, hord0, hH0, hH0_ne, hfac0⟩
      have haZ := (hZ_iff a).mp (hsub (Finset.mem_insert_self a s))
      have had : a ∈ disk := by
        change ‖a‖ < 1; rw [Metric.mem_ball, dist_zero_right] at haZ; linarith [haZ.1]
      have hH0_nz : ∃ z ∈ disk, H0 z ≠ 0 := by
        rcases hne with ⟨z, hz, hWz⟩
        exact ⟨z, hz, fun h0 => hWz (by rw [hfac0 z hz, h0, mul_zero])⟩
      rcases peel_zero_disk hH0 hH0_nz had with ⟨m, H1, hH1, hH1a, hH0_eq⟩
      have hm_pos : 1 ≤ m := by
        by_contra hm0
        have hm0' : m = 0 := by omega
        have hWa := hfac0 a had
        rw [haZ.2, hH0_eq a had, hm0', pow_zero, one_mul] at hWa
        have hpr : (∏ q ∈ s, (a - q) ^ ord0 q) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun q hq =>
            pow_ne_zero _ (sub_ne_zero.mpr fun e => has (e ▸ hq))
        exact hH1a ((mul_eq_zero.mp hWa.symm).resolve_left hpr)
      refine ⟨fun q => if q = a then m else ord0 q, H1, ?_, hH1, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hqs
        · simp [hm_pos]
        · simp [show q ≠ a from fun e => has (e ▸ hqs), hord0 q hqs]
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hqs
        · exact hH1a
        · have hqd : q ∈ disk := by
            have := (hZ_iff q).mp (hsub hq)
            change ‖q‖ < 1; rw [Metric.mem_ball, dist_zero_right] at this; linarith [this.1]
          intro h0; exact hH0_ne q hqs (by rw [hH0_eq q hqd, h0, mul_zero])
      · intro z hz
        rw [hfac0 z hz, hH0_eq z hz, Finset.prod_insert has]; simp only [↓reduceIte]
        have hpr_eq : (∏ q ∈ s, (z - q) ^ (if q = a then m else ord0 q)) =
            ∏ q ∈ s, (z - q) ^ ord0 q :=
          Finset.prod_congr rfl fun q hq => by rw [if_neg (fun e : q = a => has (e ▸ hq))]
        rw [hpr_eq]; ring
  rcases hind Z Finset.Subset.rfl with ⟨ord, H, hord, hH, hH_Z, hfac⟩
  refine ⟨Z, ord, H, fun q hq => ⟨((hZ_iff q).mp hq).1, hord q hq⟩, hH, ?_, hfac⟩
  intro z hz hHz
  by_cases hzZ : z ∈ Z
  · exact hH_Z z hzZ hHz
  · have hzd : z ∈ disk := by
      change ‖z‖ < 1; rw [Metric.mem_ball, dist_zero_right] at hz; linarith
    exact hzZ ((hZ_iff z).mpr ⟨hz, by rw [hfac z hzd, hHz, mul_zero]⟩)

lemma factor_logDeriv {Z : Finset ℂ} {ord : ℂ → ℕ} {W H : ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H disk)
    (hfac : ∀ z ∈ disk, W z = (∏ q ∈ Z, (z - q) ^ ord q) * H z)
    {z : ℂ} (hz : z ∈ disk) (hzZ : z ∉ Z) (hHz : H z ≠ 0) :
    W z ≠ 0 ∧
      deriv W z / W z = (∑ q ∈ Z, (ord q : ℂ) / (z - q)) + deriv H z / H z := by
  have hpr_ne : (∏ q ∈ Z, (z - q) ^ ord q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq =>
      pow_ne_zero _ (sub_ne_zero.mpr fun e => hzZ (e ▸ hq))
  have hWz : W z ≠ 0 := by rw [hfac z hz]; exact mul_ne_zero hpr_ne hHz
  have hpr_ld : ∀ S : Finset ℂ, (∀ q ∈ S, z ≠ q) →
      HasDerivAt (fun w => ∏ q ∈ S, (w - q) ^ ord q)
        ((∏ q ∈ S, (z - q) ^ ord q) * ∑ q ∈ S, (ord q : ℂ) / (z - q)) z := by
    intro S; refine Finset.induction_on S (fun _ => by simpa using hasDerivAt_const z (1 : ℂ)) ?_
    intro a s has ih hne
    have hza : z - a ≠ 0 := sub_ne_zero.mpr (hne a (Finset.mem_insert_self a s))
    have hda : HasDerivAt (fun w => (w - a) ^ ord a)
        ((ord a : ℂ) * (z - a) ^ (ord a - 1)) z := by
      exact (((hasDerivAt_id z).sub_const a).pow (ord a)).congr_deriv (by simp)
    have hda' : (ord a : ℂ) * (z - a) ^ (ord a - 1) =
        (z - a) ^ ord a * ((ord a : ℂ) / (z - a)) := by
      cases h : ord a with
      | zero => simp
      | succ k =>
          simp only [Nat.add_sub_cancel, pow_succ]
          field_simp [hza]
    rw [hda'] at hda
    have hds := ih fun q hq => hne q (Finset.mem_insert_of_mem hq)
    have hmul : HasDerivAt (fun w => ∏ q ∈ insert a s, (w - q) ^ ord q) _ z :=
      (hda.mul hds).congr_of_eventuallyEq (Eventually.of_forall fun w => Finset.prod_insert has)
    convert hmul using 1
    rw [Finset.prod_insert has, Finset.sum_insert has]; ring
  have hdW : HasDerivAt W
      (((∏ q ∈ Z, (z - q) ^ ord q) * ∑ q ∈ Z, (ord q : ℂ) / (z - q)) * H z +
        (∏ q ∈ Z, (z - q) ^ ord q) * deriv H z) z :=
    ((hpr_ld Z fun q hq e => hzZ (e ▸ hq)).mul (hH z hz).differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_disk.mem_nhds hz) hfac)
  refine ⟨hWz, ?_⟩
  rw [hdW.deriv, hfac z hz, add_div, mul_div_mul_right _ _ hHz,
    mul_div_cancel_left₀ _ hpr_ne, mul_div_mul_left _ _ hpr_ne]

lemma ord_ge_six_of_order6 {Z : Finset ℂ} {ord : ℂ → ℕ} {W H V : ℂ → ℂ} {p : ℂ}
    (hp : p ∈ Metric.ball (0 : ℂ) r') (hr1 : r' < 1)
    (hH : AnalyticOnNhd ℂ H disk) (hHp : H p ≠ 0)
    (hfac : ∀ z ∈ disk, W z = (∏ q ∈ Z, (z - q) ^ ord q) * H z)
    (hV : AnalyticOnNhd ℂ V disk) (hVeq : ∀ z ∈ disk, W z = (z - p) ^ 6 * V z) :
    p ∈ Z ∧ 6 ≤ ord p := by
  have hpd : p ∈ disk := by
    change ‖p‖ < 1; rw [Metric.mem_ball, dist_zero_right] at hp; linarith
  have hWp : W p = 0 := by simp [hVeq p hpd]
  have hpZ : p ∈ Z := by
    by_contra hnot
    have hpr : (∏ q ∈ Z, (p - q) ^ ord q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq =>
        pow_ne_zero _ (sub_ne_zero.mpr fun e => hnot (e ▸ hq))
    exact mul_ne_zero hpr hHp (hfac p hpd ▸ hWp)
  refine ⟨hpZ, ?_⟩
  by_contra hlt; push Not at hlt
  have hrest_ne : (∏ q ∈ Z.erase p, (p - q) ^ ord q) * H p ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq =>
      pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hq).symm)) hHp
  have hlim0 : Tendsto (fun z => (z - p) ^ (6 - ord p) * V z) (𝓝[≠] p) (𝓝 0) := by
    have hk : 6 - ord p ≠ 0 := by omega
    have h1 : Tendsto (fun z => (z - p) ^ (6 - ord p) * V z) (𝓝 p)
        (𝓝 ((p - p) ^ (6 - ord p) * V p)) :=
      (((continuousAt_id.sub continuousAt_const).pow _).mul (hV p hpd).continuousAt).tendsto
    rw [sub_self, zero_pow hk, zero_mul] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto (fun z => (∏ q ∈ Z.erase p, (z - q) ^ ord q) * H z) (𝓝[≠] p)
      (𝓝 ((∏ q ∈ Z.erase p, (p - q) ^ ord q) * H p)) := by
    have hc : ContinuousAt (fun z => (∏ q ∈ Z.erase p, (z - q) ^ ord q) * H z) p :=
      ((continuous_finsetProd _ fun q _ =>
        (continuous_id.sub continuous_const).pow _).continuousAt).mul (hH p hpd).continuousAt
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ z in 𝓝[≠] p,
      (∏ q ∈ Z.erase p, (z - q) ^ ord q) * H z = (z - p) ^ (6 - ord p) * V z := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [isOpen_disk.mem_nhds hpd] with z hzd hzp
    have he := (hfac z hzd).symm.trans (hVeq z hzd)
    rw [← Finset.mul_prod_erase Z _ hpZ, mul_assoc,
      show (z - p) ^ 6 = (z - p) ^ ord p * (z - p) ^ (6 - ord p) by
        rw [← pow_add, show ord p + (6 - ord p) = 6 by omega], mul_assoc] at he
    exact mul_left_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hzp)) he
  exact hrest_ne (tendsto_nhds_unique hlim1 (hlim0.congr' (hev.mono fun _ h => h.symm)))

/-! #### 4.5 Piecewise-`C¹` closed loops and elementary Cauchy / winding lemmas -/

structure CSeg where
  γ : ℝ → ℂ
  γ' : ℝ → ℂ
  a : ℝ
  b : ℝ

def CSeg.Valid (s : CSeg) (U : Set ℂ) : Prop :=
  ContinuousOn s.γ' (Set.uIcc s.a s.b) ∧
    ∀ t ∈ Set.uIcc s.a s.b, HasDerivAt s.γ (s.γ' t) t ∧ s.γ t ∈ U

noncomputable def segInt (s : CSeg) (h : ℂ → ℂ) : ℂ :=
  ∫ t in s.a..s.b, h (s.γ t) * s.γ' t

noncomputable def loopInt (L : List CSeg) (h : ℂ → ℂ) : ℂ :=
  (L.map fun s => segInt s h).sum

def IsClosedLoop (L : List CSeg) (U : Set ℂ) : Prop :=
  (∀ s ∈ L, s.Valid U) ∧
    ∀ F : ℂ → ℂ, (L.map fun s => F (s.γ s.b) - F (s.γ s.a)).sum = 0

lemma segInt_continuousOn {s : CSeg} {U : Set ℂ} (hs : s.Valid U)
    {h : ℂ → ℂ} (hh : ContinuousOn h U) :
    ContinuousOn (fun t => h (s.γ t) * s.γ' t) (Set.uIcc s.a s.b) := by
  have hγc : ContinuousOn s.γ (Set.uIcc s.a s.b) :=
    fun t ht => (hs.2 t ht).1.continuousAt.continuousWithinAt
  exact (hh.comp hγc fun t ht => (hs.2 t ht).2).mul hs.1

lemma loopInt_add {L : List CSeg} {U : Set ℂ} (hL : ∀ s ∈ L, s.Valid U)
    {h₁ h₂ : ℂ → ℂ} (hh₁ : ContinuousOn h₁ U) (hh₂ : ContinuousOn h₂ U) :
    loopInt L (fun z => h₁ z + h₂ z) = loopInt L h₁ + loopInt L h₂ := by
  induction L with
  | nil => simp [loopInt]
  | cons s rest ih =>
      have hs := hL s List.mem_cons_self
      have hi1 := ((segInt_continuousOn hs hh₁).intervalIntegrable (μ := MeasureTheory.volume))
      have hi2 := ((segInt_continuousOn hs hh₂).intervalIntegrable (μ := MeasureTheory.volume))
      have hseg : segInt s (fun z => h₁ z + h₂ z) = segInt s h₁ + segInt s h₂ := by
        simp only [segInt, add_mul]
        exact intervalIntegral.integral_add hi1 hi2
      have hih := ih (fun r hr => hL r (List.mem_cons_of_mem s hr))
      simp only [loopInt, List.map_cons, List.sum_cons, hseg] at hih ⊢
      rw [hih]; ring

lemma loopInt_sum {ι : Type*} (T : Finset ι) [DecidableEq ι]
    {L : List CSeg} {U : Set ℂ} (hL : ∀ s ∈ L, s.Valid U)
    {h : ι → ℂ → ℂ} (hh : ∀ i ∈ T, ContinuousOn (h i) U) :
    loopInt L (fun z => ∑ i ∈ T, h i z) = ∑ i ∈ T, loopInt L (h i) := by
  induction T using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, loopInt, segInt, zero_mul, intervalIntegral.integral_zero]
      induction L <;> simp_all
  | insert a t hat ih =>
      simp_rw [Finset.sum_insert hat]
      have hct : ContinuousOn (fun z => ∑ i ∈ t, h i z) U :=
        continuousOn_finsetSum t fun i hi => hh i (Finset.mem_insert_of_mem hi)
      rw [loopInt_add hL (hh a (Finset.mem_insert_self a t)) hct,
        ih (fun i hi => hh i (Finset.mem_insert_of_mem hi))]

lemma loopInt_const_mul {L : List CSeg} (c : ℂ) (h : ℂ → ℂ) :
    loopInt L (fun z => c * h z) = c * loopInt L h := by
  induction L with
  | nil => simp [loopInt]
  | cons s rest ih =>
      have hseg : segInt s (fun z => c * h z) = c * segInt s h := by
        simp only [segInt, mul_assoc, intervalIntegral.integral_const_mul]
      simp only [loopInt, List.map_cons, List.sum_cons, hseg]
      simp only [loopInt] at ih; rw [ih]; ring

lemma loopInt_congr {L : List CSeg} {U : Set ℂ} (hL : ∀ s ∈ L, s.Valid U)
    {h₁ h₂ : ℂ → ℂ} (heq : ∀ z ∈ U, h₁ z = h₂ z) :
    loopInt L h₁ = loopInt L h₂ := by
  simp only [loopInt]
  congr 1; apply List.map_congr_left
  intro s hs; simp only [segInt]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [heq _ ((hL s hs).2 t ht).2]

lemma loopInt_exact {L : List CSeg} {U : Set ℂ} (hL : IsClosedLoop L U)
    {F h : ℂ → ℂ} (hh : ContinuousOn h U) (hF : ∀ z ∈ U, HasDerivAt F (h z) z) :
    loopInt L h = 0 := by
  have hseg : ∀ s ∈ L, segInt s h = F (s.γ s.b) - F (s.γ s.a) := by
    intro s hs
    have hv := hL.1 s hs
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => F (s.γ t)) (fun t ht => ?_)
      ((((segInt_continuousOn hv hh).intervalIntegrable (μ := MeasureTheory.volume))))
    have hcomp : HasDerivAt (fun r => F (s.γ r)) (s.γ' t • h (s.γ t)) t :=
      (hF _ (hv.2 t ht).2).scomp t (hv.2 t ht).1
    exact hcomp.congr_deriv (by rw [smul_eq_mul, mul_comm])
  rw [loopInt, List.map_congr_left hseg, hL.2 F]

/-- Every analytic function on `Metric.ball 0 r'` has a holomorphic primitive on `ball 0 r'`. -/
lemma analytic_ball_primitive {r' : ℝ} {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (Metric.ball 0 r')) :
    ∃ F : ℂ → ℂ, ∀ z ∈ Metric.ball (0 : ℂ) r', HasDerivAt F (h z) z := by
  refine ⟨fun z => ∫ t in (0 : ℝ)..1, z * h ((t : ℂ) * z), fun z₀ hz₀ => ?_⟩
  have hz₀_lt : ‖z₀‖ < r' := by simpa [Metric.mem_ball] using hz₀
  set ρ : ℝ := (‖z₀‖ + r') / 2
  have hρ1 : ‖z₀‖ < ρ := by dsimp [ρ]; linarith
  have hρ2 : ρ < r' := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (norm_nonneg z₀) hρ1
  -- Compact closedBall 0 ρ ⊆ ball 0 r': h and deriv h are bounded by M on closedBall 0 ρ
  have hsub : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball 0 r' :=
    Metric.closedBall_subset_ball hρ2
  have hK : IsCompact (Metric.closedBall (0 : ℂ) ρ) := isCompact_closedBall 0 ρ
  rcases hK.exists_bound_of_continuousOn (hh.continuousOn.mono hsub) with ⟨M₁, hM₁⟩
  rcases hK.exists_bound_of_continuousOn (hh.deriv.continuousOn.mono hsub) with ⟨M₂, hM₂⟩
  let B : ℝ := |M₁| + ρ * |M₂|
  have hmem_tz : ∀ w ∈ Metric.ball z₀ (ρ - ‖z₀‖), ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      (t : ℂ) * w ∈ Metric.closedBall (0 : ℂ) ρ := by
    intro w hw t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hwn : ‖w‖ < ρ := by
      have : ‖w - z₀‖ < ρ - ‖z₀‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      linarith [norm_sub_norm_le w z₀]
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht.1]
    calc t * ‖w‖ ≤ 1 * ρ := mul_le_mul ht.2 hwn.le (norm_nonneg w) (by norm_num)
      _ = ρ := one_mul ρ
  let f' : ℂ → ℝ → ℂ := fun w t => h ((t : ℂ) * w) + (t : ℂ) * w * deriv h ((t : ℂ) * w)
  have hz0n : ‖z₀‖ < r' := by simpa [Metric.mem_ball] using hz₀
  have hδ0 : 0 < ρ - ‖z₀‖ := by simp only [ρ]; linarith
  have hderiv_int : HasDerivAt (fun z => ∫ t in (0 : ℝ)..1, z * h ((t : ℂ) * z))
      (∫ t in (0 : ℝ)..1, f' z₀ t) z₀ := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z₀ hδ0) ?_ ?_ ?_ ?_
      (intervalIntegrable_const (μ := MeasureTheory.volume) (c := B)) ?_).2
    · filter_upwards [Metric.ball_mem_nhds z₀ hδ0] with w hw
      have hc : ContinuousOn (fun t : ℝ => w * h ((t : ℂ) * w)) (Set.uIcc 0 1) := by
        refine continuousOn_const.mul (hh.continuousOn.comp (by fun_prop) fun t ht => ?_)
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        have hwn : ‖w‖ < ρ := by
          have : ‖w - z₀‖ < ρ - ‖z₀‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          linarith [norm_sub_norm_le w z₀]
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ht.1]
        calc t * ‖w‖ ≤ 1 * ρ := mul_le_mul ht.2 hwn.le (norm_nonneg w) (by norm_num)
          _ < r' := by linarith
      exact hc.aestronglyMeasurable measurableSet_uIcc |> fun hm => hm.mono_set Set.uIoc_subset_uIcc
    · have hc : ContinuousOn (fun t : ℝ => z₀ * h ((t : ℂ) * z₀)) (Set.uIcc 0 1) := by
        refine continuousOn_const.mul (hh.continuousOn.comp (by fun_prop) fun t ht => ?_)
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ht.1]
        calc t * ‖z₀‖ ≤ 1 * ‖z₀‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z₀)
          _ < r' := by linarith
      exact hc.intervalIntegrable (μ := MeasureTheory.volume)
    · have hc : ContinuousOn (f' z₀) (Set.uIcc 0 1) := by
        have hmaps : Set.MapsTo (fun t : ℝ => (t : ℂ) * z₀) (Set.uIcc 0 1) (Metric.ball 0 r') := by
          intro t ht; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ht.1]
          calc t * ‖z₀‖ ≤ 1 * ‖z₀‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z₀)
            _ < r' := by linarith
        exact (hh.continuousOn.comp (by fun_prop) hmaps).add
          (((Complex.continuous_ofReal.continuousOn).mul continuousOn_const).mul
            (hh.deriv.continuousOn.comp (by fun_prop) hmaps))
      exact hc.aestronglyMeasurable measurableSet_uIcc |> fun hm => hm.mono_set Set.uIoc_subset_uIcc
    · refine MeasureTheory.ae_of_all _ fun t ht w hw => ?_
      have htw := hmem_tz w hw t ht
      have hb1 : ‖h ((t : ℂ) * w)‖ ≤ |M₁| := le_trans (hM₁ _ htw) (le_abs_self M₁)
      have hb2 : ‖deriv h ((t : ℂ) * w)‖ ≤ |M₂| := le_trans (hM₂ _ htw) (le_abs_self M₂)
      have htw_n : ‖(t : ℂ) * w‖ ≤ ρ := by simpa [Metric.mem_closedBall] using htw
      calc ‖f' w t‖ ≤ ‖h ((t : ℂ) * w)‖ + ‖(t : ℂ) * w‖ * ‖deriv h ((t : ℂ) * w)‖ := by
            rw [← norm_mul]; exact norm_add_le (h ((t : ℂ) * w)) ((t : ℂ) * w * deriv h ((t : ℂ) * w))
        _ ≤ |M₁| + ρ * |M₂| := by
            have : ‖(t : ℂ) * w‖ * ‖deriv h ((t : ℂ) * w)‖ ≤ ρ * |M₂| :=
              mul_le_mul htw_n hb2 (norm_nonneg _) hρ_pos.le
            linarith
    · refine MeasureTheory.ae_of_all _ fun t ht w hw => ?_
      have htw : (t : ℂ) * w ∈ Metric.ball (0 : ℂ) r' := hsub (hmem_tz w hw t ht)
      have htm : HasDerivAt (fun x : ℂ => (t : ℂ) * x) (t : ℂ) w :=
        ((hasDerivAt_id w).const_mul (t : ℂ)).congr_deriv (mul_one _)
      have hd1 : HasDerivAt (fun x => h ((t : ℂ) * x)) (deriv h ((t : ℂ) * w) * (t : ℂ)) w :=
        (hh _ htw).differentiableAt.hasDerivAt.comp w htm
      exact ((hasDerivAt_id w).mul hd1).congr_deriv (by simp only [f', id_eq]; ring)
  -- Evaluate ∫ t in 0..1, f' z₀ t = [t * h (t * z₀)]_0^1 = h z₀
  have hmaps : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (t : ℂ) * z₀ ∈ Metric.ball (0 : ℂ) r' := by
    intro t ht; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    calc t * ‖z₀‖ ≤ 1 * ‖z₀‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z₀)
      _ < r' := by linarith
  have hftc : (∫ t in (0 : ℝ)..1, f' z₀ t) =
      ((1 : ℝ) : ℂ) * h (((1 : ℝ) : ℂ) * z₀) - ((0 : ℝ) : ℂ) * h (((0 : ℝ) : ℂ) * z₀) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => (t : ℂ) * h ((t : ℂ) * z₀)) (fun t ht => ?_) ?_
    · have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
      have h2 : HasDerivAt (fun s : ℝ => h ((s : ℂ) * z₀)) (deriv h ((t : ℂ) * z₀) * z₀) t := by
        have hc : HasDerivAt (fun s : ℝ => h ((s : ℂ) * z₀))
            (((1 : ℂ) * z₀) • deriv h ((t : ℂ) * z₀)) t :=
          (hh _ (hmaps t ht)).differentiableAt.hasDerivAt.scomp t (h1.mul_const z₀)
        exact hc.congr_deriv (by rw [smul_eq_mul]; ring)
      exact (h1.mul h2).congr_deriv (by simp only [f']; ring)
    · have hc : ContinuousOn (f' z₀) (Set.uIcc 0 1) :=
        (hh.continuousOn.comp (by fun_prop) hmaps).add
          (((Complex.continuous_ofReal.continuousOn).mul continuousOn_const).mul
            (hh.deriv.continuousOn.comp (by fun_prop) hmaps))
      exact hc.intervalIntegrable (μ := MeasureTheory.volume)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, sub_zero] at hftc
  rwa [hftc] at hderiv_int

lemma loopInt_analytic_ball {r' : ℝ} {L : List CSeg}
    (hL : IsClosedLoop L (Metric.ball 0 r'))
    {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (Metric.ball 0 r')) :
    loopInt L h = 0 := by
  rcases analytic_ball_primitive hh with ⟨F, hF⟩
  exact loopInt_exact hL hh.continuousOn hF

/-- Homotopy invariance of `∮ dz / (z - p)` as `p` moves along a segment missing `U`. -/
lemma loopInt_inv_sub_segment {L : List CSeg} {U : Set ℂ} (hL : IsClosedLoop L U)
    {p₀ p₁ : ℂ} (hmiss : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ U,
      z ≠ ((1 - u : ℝ) : ℂ) * p₀ + (u : ℂ) * p₁) :
    loopInt L (fun z => (z - p₀)⁻¹) = loopInt L (fun z => (z - p₁)⁻¹) := by
  let pf : ℝ → ℂ := fun u => ((1 - u : ℝ) : ℂ) * p₀ + (u : ℂ) * p₁
  have hpf_d : ∀ u : ℝ, HasDerivAt pf (p₁ - p₀) u := fun u => by
    have h1 := (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).ofReal_comp).mul_const p₀
    have h2 := ((hasDerivAt_id u).ofReal_comp).mul_const p₁
    exact (h1.add h2).congr_deriv (by push_cast; ring)
  have hseg_d : ∀ s ∈ L, ∀ u₀ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u => segInt s (fun z => (z - pf u)⁻¹))
        (segInt s (fun z => (p₁ - p₀) / (z - pf u₀) ^ 2)) u₀ := by
    intro s hs u₀ hu₀
    have hv := hL.1 s hs
    have hne0 : ∀ t ∈ Set.uIcc s.a s.b, s.γ t - pf u₀ ≠ 0 :=
      fun t ht => sub_ne_zero.mpr (hmiss u₀ hu₀ _ (hv.2 t ht).2)
    have hγc : ContinuousOn s.γ (Set.uIcc s.a s.b) :=
      fun t ht => (hv.2 t ht).1.continuousAt.continuousWithinAt
    have hK : IsCompact (Set.uIcc s.a s.b) := isCompact_uIcc
    have hdist_cont : ContinuousOn (fun t => ‖s.γ t - pf u₀‖) (Set.uIcc s.a s.b) :=
      (hγc.sub continuousOn_const).norm
    rcases hK.exists_isMinOn Set.nonempty_uIcc hdist_cont with ⟨tm, htm, hmin⟩
    set d : ℝ := ‖s.γ tm - pf u₀‖
    have hd_pos : 0 < d := norm_pos_iff.mpr (hne0 tm htm)
    rcases hK.exists_bound_of_continuousOn hv.1 with ⟨M, hM⟩
    set δ : ℝ := d / (2 * (‖p₁ - p₀‖ + 1))
    have hδ_pos : 0 < δ := div_pos hd_pos (by positivity)
    have hlow : ∀ u ∈ Metric.ball u₀ δ, ∀ t ∈ Set.uIcc s.a s.b, d / 2 ≤ ‖s.γ t - pf u‖ := by
      intro u hu t ht
      have hdt : d ≤ ‖s.γ t - pf u₀‖ := hmin ht
      have hpu : pf u - pf u₀ = ((u - u₀ : ℝ) : ℂ) * (p₁ - p₀) := by
        simp only [pf]; push_cast; ring
      have hpn : ‖pf u - pf u₀‖ < d / 2 := by
        rw [hpu, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hu' : |u - u₀| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hu
        calc |u - u₀| * ‖p₁ - p₀‖ ≤ δ * ‖p₁ - p₀‖ :=
              mul_le_mul_of_nonneg_right hu'.le (norm_nonneg _)
          _ < δ * (‖p₁ - p₀‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hδ_pos
          _ = d / 2 := by
              simp only [δ]; field_simp [show ‖p₁ - p₀‖ + 1 ≠ 0 by positivity]
      have htri : ‖s.γ t - pf u₀‖ ≤ ‖s.γ t - pf u‖ + ‖pf u - pf u₀‖ := by
        simpa using norm_add_le (s.γ t - pf u) (pf u - pf u₀)
      linarith
    let B : ℝ := ‖p₁ - p₀‖ * |M| / (d / 2) ^ 2
    simp only [segInt]
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u t => (s.γ t - pf u)⁻¹ * s.γ' t)
      (F' := fun u t => (p₁ - p₀) / (s.γ t - pf u) ^ 2 * s.γ' t)
      (bound := fun _ => B)
      (Metric.ball_mem_nhds u₀ hδ_pos) ?_ ?_ ?_ ?_
      (intervalIntegrable_const (μ := MeasureTheory.volume) (c := B)) ?_).2
    · filter_upwards [Metric.ball_mem_nhds u₀ hδ_pos] with u hu
      have hc : ContinuousOn (fun t => (s.γ t - pf u)⁻¹ * s.γ' t) (Set.uIcc s.a s.b) :=
        ((hγc.sub continuousOn_const).inv₀ fun t ht =>
          by change s.γ t - pf u ≠ 0; exact norm_ne_zero_iff.mp (by have := hlow u hu t ht; linarith [hd_pos])).mul hv.1
      exact (hc.aestronglyMeasurable measurableSet_uIcc).mono_set Set.uIoc_subset_uIcc
    · exact (((hγc.sub continuousOn_const).inv₀ hne0).mul hv.1).intervalIntegrable (μ := MeasureTheory.volume)
    · have hc : ContinuousOn (fun t => (p₁ - p₀) / (s.γ t - pf u₀) ^ 2 * s.γ' t)
          (Set.uIcc s.a s.b) :=
        (continuousOn_const.div ((hγc.sub continuousOn_const).pow 2)
          (fun t ht => pow_ne_zero 2 (hne0 t ht))).mul hv.1
      exact (hc.aestronglyMeasurable measurableSet_uIcc).mono_set Set.uIoc_subset_uIcc
    · refine MeasureTheory.ae_of_all _ fun t ht u hu => ?_
      have ht' : t ∈ Set.uIcc s.a s.b := Set.uIoc_subset_uIcc ht
      have hl := hlow u hu t ht'
      have hm : ‖s.γ' t‖ ≤ |M| := le_trans (hM t ht') (le_abs_self M)
      rw [norm_mul, norm_div, norm_pow, div_mul_eq_mul_div]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
        (by positivity) (pow_le_pow_left₀ (by positivity) hl 2)
    · refine MeasureTheory.ae_of_all _ fun t ht u hu => ?_
      have ht' : t ∈ Set.uIcc s.a s.b := Set.uIoc_subset_uIcc ht
      have hne : s.γ t - pf u ≠ 0 := norm_ne_zero_iff.mp (by linarith [hlow u hu t ht'])
      have h1 : HasDerivAt (fun r => s.γ t - pf r) (-(p₁ - p₀)) u := by
        simpa using (hpf_d u).const_sub (s.γ t)
      have h2 : HasDerivAt (fun r => (s.γ t - pf r)⁻¹) ((p₁ - p₀) / (s.γ t - pf u) ^ 2) u := by
        exact (h1.inv hne).congr_deriv (by rw [neg_neg])
      exact h2.mul_const (s.γ' t)
  have hloop_d : ∀ u₀ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u => loopInt L (fun z => (z - pf u)⁻¹)) 0 u₀ := by
    intro u₀ hu₀
    have hsum : ∀ L' : List CSeg, (∀ s ∈ L', s ∈ L) →
        HasDerivAt (fun u => loopInt L' (fun z => (z - pf u)⁻¹))
          (loopInt L' (fun z => (p₁ - p₀) / (z - pf u₀) ^ 2)) u₀ := by
      intro L'; induction L' with
      | nil => intro _; simpa [loopInt] using hasDerivAt_const u₀ (0 : ℂ)
      | cons s rest ih =>
          intro hmem
          have hs := hseg_d s (hmem s List.mem_cons_self) u₀ hu₀
          have hr := ih fun r hr => hmem r (List.mem_cons_of_mem s hr)
          exact hs.add hr
    have hd := hsum L (fun _ h => h)
    have hexact : loopInt L (fun z => (p₁ - p₀) / (z - pf u₀) ^ 2) = 0 := by
      have hne : ∀ z ∈ U, z - pf u₀ ≠ 0 := fun z hz => sub_ne_zero.mpr (hmiss u₀ hu₀ z hz)
      refine loopInt_exact (F := fun w => -(p₁ - p₀) * (w - pf u₀)⁻¹) hL
        (continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
          fun z hz => pow_ne_zero 2 (hne z hz))
        fun z hz => ?_
      have h1 : HasDerivAt (fun w => (w - pf u₀)⁻¹) (-(1 / (z - pf u₀) ^ 2)) z :=
        (((hasDerivAt_id z).sub_const (pf u₀)).inv (hne z hz)).congr_deriv (by simp [id_eq, one_div, neg_div])
      exact (h1.const_mul (-(p₁ - p₀))).congr_deriv (by ring)
    rwa [hexact] at hd
  have hconst : loopInt L (fun z => (z - pf 0)⁻¹) = loopInt L (fun z => (z - pf 1)⁻¹) :=
    (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun u hu => (hloop_d u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have h1 : HasFDerivWithinAt (fun r => loopInt L (fun z => (z - pf r)⁻¹))
            (0 : ℝ →L[ℝ] ℂ) (Set.Icc 0 1) u := by
          simpa using (hloop_d u hu).hasFDerivAt.hasFDerivWithinAt
        exact h1.fderivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) u hu))
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  simpa [pf] using hconst

lemma loopInt_inv_sub_outside_ball {r' : ℝ} (hr' : 0 < r') {L : List CSeg} {U : Set ℂ}
    (hL : IsClosedLoop L U) (hU : U ⊆ Metric.ball 0 r') {p : ℂ} (hp : r' ≤ ‖p‖) :
    loopInt L (fun z => (z - p)⁻¹) = 0 := by
  have hp_ne : p ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hns : 0 < Complex.normSq p := Complex.normSq_pos.mpr hp_ne
  have hslit : ∀ z ∈ U, (z - p) / (-p) ∈ Complex.slitPlane := by
    intro z hz
    rw [Complex.mem_slitPlane_iff]; left
    have hzn : ‖z‖ < ‖p‖ := lt_of_lt_of_le (by simpa [Metric.mem_ball] using hU hz) hp
    have hre : ((z - p) / (-p)).re = (Complex.normSq p - rdot p z) / Complex.normSq p := by
      rw [Complex.div_re]; simp only [Complex.normSq_apply, rdot, Complex.sub_re,
        Complex.sub_im, Complex.neg_re, Complex.neg_im]; ring
    rw [hre, div_pos_iff_of_pos_right hns]
    have hcs := rdot_sq_le p z
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hcs
    rw [Complex.normSq_eq_norm_sq]
    have : rdot p z ^ 2 < (‖p‖ ^ 2) ^ 2 := by
      have : ‖z‖ ^ 2 < ‖p‖ ^ 2 := by nlinarith [norm_nonneg z]
      nlinarith [sq_pos_of_pos (show 0 < ‖p‖ by linarith)]
    nlinarith [sq_nonneg (‖p‖ ^ 2 - rdot p z)]
  refine loopInt_exact (F := fun w => Complex.log ((w - p) / (-p))) hL
    ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz h0 => by
      have hz_eq : z = p := sub_eq_zero.mp h0
      have := hslit z hz; rw [hz_eq, sub_self, zero_div] at this
      simp [Complex.mem_slitPlane_iff] at this)
    fun z hz => ?_
  have hd : HasDerivAt (fun w => (w - p) / (-p)) ((-p)⁻¹) z := by
    simpa using ((hasDerivAt_id z).sub_const p).div_const (-p)
  exact (hd.clog (hslit z hz)).congr_deriv (by
    have hnp : -p ≠ 0 := neg_ne_zero.mpr hp_ne
    have hzp : z - p ≠ 0 := fun h0 => by
      have := hslit z hz; rw [h0, zero_div] at this; simp [Complex.mem_slitPlane_iff] at this
    field_simp [hnp, hzp])

lemma loopInt_inv_sub_ext (P : Pentagon) {r' : ℝ} (hr0 : 0 < r') (hr1 : r' < 1)
    {L : List CSeg} {U : Set ℂ} (hL : IsClosedLoop L U)
    (hU : U ⊆ {w ∈ Metric.ball (0 : ℂ) r' | ∀ j, 0 ≤ sideFn (cn P j) (cc P j) w})
    {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) r') (hq_not : q ∉ cPoly P) :
    loopInt L (fun z => (z - q)⁻¹) = 0 := by
  have hqd : q ∈ disk := by
    change ‖q‖ < 1; rw [Metric.mem_ball, dist_zero_right] at hq; linarith
  have hex : ∃ j : Fin 5, sideFn (cn P j) (cc P j) q < 0 := by
    by_contra hall; push Not at hall; exact hq_not ⟨hqd, hall⟩
  rcases hex with ⟨j, hj⟩
  have hqc : ‖q - co P j‖ < cR P j := by
    rw [sideFn_cn_circle] at hj
    have h1 : Complex.normSq (q - co P j) - cR P j ^ 2 < 0 :=
      neg_of_mul_neg_right hj (by linarith [cc_neg P j])
    rw [Complex.normSq_eq_norm_sq] at h1
    nlinarith [norm_nonneg (q - co P j), cR_pos P j]
  rw [loopInt_inv_sub_segment hL (p₁ := co P j)]
  · exact loopInt_inv_sub_outside_ball hr0 hL (fun w hw => (hU hw).1)
      (by linarith [one_lt_norm_co P j])
  · intro u hu z hz heq
    have hz_ge : 0 ≤ sideFn (cn P j) (cc P j) z := (hU hz).2 j
    rw [sideFn_cn_circle] at hz_ge
    have hz_n : cR P j ^ 2 ≤ ‖z - co P j‖ ^ 2 := by
      have := nonneg_of_mul_nonneg_right hz_ge (neg_pos.mpr (cc_neg P j))
      rw [Complex.normSq_eq_norm_sq] at this; linarith
    have hsub : z - co P j = ((1 - u : ℝ) : ℂ) * (q - co P j) := by
      rw [heq]; push_cast; ring
    have hlt : ‖z - co P j‖ < cR P j := by
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.2)]
      calc (1 - u) * ‖q - co P j‖ ≤ 1 * ‖q - co P j‖ :=
            mul_le_mul_of_nonneg_right (by linarith [hu.1]) (norm_nonneg _)
        _ < cR P j := by linarith
    nlinarith [norm_nonneg (z - co P j), cR_pos P j]

lemma loopInt_inv_sub_bdry (P : Pentagon) {r' ε : ℝ} (hr0 : 0 < r') (hr1 : r' < 1)
    (hε : 0 < ε) (j : Fin 5) (hεR : ε < cR P j)
    {L : List CSeg} {U : Set ℂ} (hL : IsClosedLoop L U)
    (hU : U ⊆ {w ∈ Metric.ball (0 : ℂ) r' | ∀ k, 0 ≤ sideFn (cn P k) (cc P k) w})
    {q : ℂ} (_hq : q ∈ Metric.ball (0 : ℂ) r') (hfn : sideFn (cn P j) (cc P j) q = 0)
    (hsep : ∀ z ∈ U, ε ≤ ‖z - q‖) (hball : ε / 2 < r' - ‖q‖) :
    loopInt L (fun z => (z - q)⁻¹) = 0 := by
  have hR := cR_pos P j
  have hqn : ‖q - co P j‖ = cR P j := by
    rw [sideFn_cn_circle, mul_eq_zero] at hfn
    have hns := sub_eq_zero.mp (hfn.resolve_left (neg_pos.mpr (cc_neg P j)).ne')
    rw [Complex.normSq_eq_norm_sq] at hns
    nlinarith [norm_nonneg (q - co P j)]
  set q₁ : ℂ := q + ((ε / (2 * cR P j) : ℝ) : ℂ) * (co P j - q)
  have hq1_sub : q₁ - q = ((ε / (2 * cR P j) : ℝ) : ℂ) * (co P j - q) := by simp [q₁]
  have hq1_dist : ‖q₁ - q‖ = ε / 2 := by
    rw [hq1_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), norm_sub_rev, hqn]
    field_simp [hR.ne']
  rw [loopInt_inv_sub_segment hL (p₁ := q₁)]
  · refine loopInt_inv_sub_ext P hr0 hr1 hL hU ?_ ?_
    · rw [Metric.mem_ball, dist_zero_right]
      have : ‖q₁‖ ≤ ‖q‖ + ‖q₁ - q‖ := by simpa using norm_add_le q (q₁ - q)
      linarith
    · intro ⟨_, hside⟩
      have h1 := hside j
      rw [sideFn_cn_circle] at h1
      have h2 : q₁ - co P j = ((1 - ε / (2 * cR P j) : ℝ) : ℂ) * (q - co P j) := by
        simp only [q₁]; push_cast; ring
      have h3 : ‖q₁ - co P j‖ = cR P j - ε / 2 := by
        have hpos : 0 < 1 - ε / (2 * cR P j) := by
          rw [sub_pos, div_lt_one (by positivity)]; linarith
        rw [h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, hqn]
        field_simp [hR.ne']
      have h4 : Complex.normSq (q₁ - co P j) - cR P j ^ 2 < 0 := by
        rw [Complex.normSq_eq_norm_sq, h3]; nlinarith
      nlinarith [cc_neg P j]
  · intro u hu z hz heq
    have h1 : ε ≤ ‖z - q‖ := hsep z hz
    have h2 : z - q = (u : ℂ) * (q₁ - q) := by rw [heq]; push_cast; ring
    have h3 : ‖z - q‖ ≤ ε / 2 := by
      rw [h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1, hq1_dist]
      nlinarith [hu.2]
    linarith

/-! #### 4.6 Indented pentagon contour `∂P_ε`, opposite-sign limits, and main theorem -/

noncomputable def arcSeg (P : Pentagon) (j : Fin 5) (a b : ℝ) : CSeg :=
  { γ := fun u => cArc P j (-u)
    γ' := fun u => (cR P j : ℂ) * cTan P j (-u)
    a := a
    b := b }

noncomputable def indentSeg (q e₀ : ℂ) (ε α β : ℝ) : CSeg :=
  { γ := fun t => q + (ε : ℂ) * Complex.exp (((α + t * (β - α) : ℝ) : ℂ) * Complex.I) * e₀
    γ' := fun t => (ε : ℂ) * (((β - α : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((α + t * (β - α) : ℝ) : ℂ) * Complex.I) * e₀
    a := 0
    b := 1 }

lemma hasDerivAt_indentSeg (q e₀ : ℂ) (ε α β t : ℝ) :
    HasDerivAt (indentSeg q e₀ ε α β).γ ((indentSeg q e₀ ε α β).γ' t) t := by
  dsimp only [indentSeg]
  have h1 : HasDerivAt (fun r : ℝ => ((α + r * (β - α) : ℝ) : ℂ) * Complex.I)
      (((β - α : ℝ) : ℂ) * Complex.I) t := by
    have := (((hasDerivAt_id t).mul_const (β - α)).const_add α).ofReal_comp.mul_const Complex.I
    simpa using this
  have h2 := ((h1.cexp.const_mul (ε : ℂ)).mul_const e₀).const_add q
  exact h2.congr_deriv (by ring)

/-- Build the alternating trimmed-arc and semicircle-indentation list along side `j` from a sorted
    list `us` of open-side zero parameters in `(-sStart P j, -sEnd P j)`. -/
noncomputable def sideChain (P : Pentagon) (j : Fin 5) (ε δ : ℝ) :
    ℝ → List ℝ → ℝ → List CSeg
  | cur, [], stop => [arcSeg P j cur stop]
  | cur, u :: rest, stop =>
      arcSeg P j cur (u - δ) ::
        indentSeg (cArc P j (-u)) (cTan P j (-u)) ε (Real.pi + δ / 2) (-δ / 2) ::
        sideChain P j ε δ (u + δ) rest stop

noncomputable def vertSeg (P : Pentagon) (i : Fin 5) (ε δ_in δ_out : ℝ) : CSeg :=
  indentSeg (cp P i) (cTan P i (sStart P i)) ε (Real.pi / 3 + δ_in / 2) (-δ_out / 2)

noncomputable def deltaJ (P : Pentagon) (j : Fin 5) (ε : ℝ) : ℝ :=
  2 * Real.arcsin (ε / (2 * cR P j))

noncomputable def sidePiece (P : Pentagon) (us : Fin 5 → List ℝ) (ε : ℝ) (j : Fin 5) :
    List CSeg :=
  sideChain P j ε (deltaJ P j ε) (-sStart P j + deltaJ P j ε) (us j) (-sEnd P j - deltaJ P j ε) ++
    [vertSeg P (j + 1) ε (deltaJ P j ε) (deltaJ P (j + 1) ε)]

noncomputable def pentLoop (P : Pentagon) (us : Fin 5 → List ℝ) (ε : ℝ) : List CSeg :=
  sidePiece P us ε 0 ++ sidePiece P us ε 1 ++ sidePiece P us ε 2 ++
    sidePiece P us ε 3 ++ sidePiece P us ε 4

lemma sin_deltaJ_half (P : Pentagon) (j : Fin 5) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 2 * cR P j) :
    2 * cR P j * Real.sin (deltaJ P j ε / 2) = ε := by
  have hR := cR_pos P j
  rw [deltaJ, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Real.sin_arcsin (by linarith [div_nonneg hε0 (show (0 : ℝ) ≤ 2 * cR P j by linarith)])
      ((div_le_one (by linarith)).mpr hε1)]
  field_simp [hR.ne']

lemma sideChain_telescope (P : Pentagon) (j : Fin 5) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 2 * cR P j) (F : ℂ → ℂ) :
    ∀ (cur : ℝ) (l : List ℝ) (stop : ℝ),
      ((sideChain P j ε (deltaJ P j ε) cur l stop).map fun s => F (s.γ s.b) - F (s.γ s.a)).sum =
        F (cArc P j (-stop)) - F (cArc P j (-cur))
  | cur, [], stop => by simp [sideChain, arcSeg]
  | cur, u :: rest, stop => by
      set δ := deltaJ P j ε
      have hsin := sin_deltaJ_half P j hε0 hε1
      have h1 : cArc P j (-(u - δ)) =
          cArc P j (-u) + (ε : ℂ) * Complex.exp (((Real.pi + δ / 2 : ℝ) : ℂ) * Complex.I) *
            cTan P j (-u) := by
        rw [show -(u - δ) = -u + δ by ring]
        have := cArc_add_eq P j (-u) δ
        rw [hsin] at this; linear_combination this
      have h2 : cArc P j (-u) + (ε : ℂ) * Complex.exp (((-δ / 2 : ℝ) : ℂ) * Complex.I) *
            cTan P j (-u) = cArc P j (-(u + δ)) := by
        rw [show -(u + δ) = -u - δ by ring]
        have := cArc_sub_eq P j (-u) δ
        rw [hsin] at this; linear_combination -this
      have hih := sideChain_telescope P j hε0 hε1 F (u + δ) rest stop
      simp only [sideChain, List.map_cons, List.sum_cons]
      rw [hih]
      dsimp only [arcSeg, indentSeg]
      simp only [zero_mul, add_zero, one_mul, add_sub_cancel]
      rw [h1, h2]; ring

lemma pentLoop_telescope (P : Pentagon) (us : Fin 5 → List ℝ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ∀ j, ε ≤ 2 * cR P j) (F : ℂ → ℂ) :
    ((pentLoop P us ε).map fun s => F (s.γ s.b) - F (s.γ s.a)).sum = 0 := by
  have hpiece : ∀ j : Fin 5,
      ((sidePiece P us ε j).map fun s => F (s.γ s.b) - F (s.γ s.a)).sum =
        F (cArc P (j + 1) (sStart P (j + 1) - deltaJ P (j + 1) ε)) -
          F (cArc P j (sStart P j - deltaJ P j ε)) := by
    intro j
    simp only [sidePiece, List.map_append, List.sum_append,
      sideChain_telescope P j hε0 (hε1 j) F, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    set δj := deltaJ P j ε; set δj1 := deltaJ P (j + 1) ε
    have hjoin1 : cArc P j (-(-sEnd P j - δj)) = (vertSeg P (j + 1) ε δj δj1).γ 0 := by
      rw [show -(-sEnd P j - δj) = sEnd P j + δj by ring]
      have ha := cArc_add_eq P j (sEnd P j) δj
      rw [sin_deltaJ_half P j hε0 (hε1 j), cArc_sEnd P j] at ha
      have hv := neg_cTan_vertex_eq P (j + 1)
      rw [add_sub_cancel_right] at hv
      have hexp : Complex.exp (((Real.pi + δj / 2 : ℝ) : ℂ) * Complex.I) *
          cTan P j (sEnd P j) =
          Complex.exp (((Real.pi / 3 + δj / 2 : ℝ) : ℂ) * Complex.I) *
            cTan P (j + 1) (sStart P (j + 1)) := by
        have hpi : Complex.exp (((Real.pi + δj / 2 : ℝ) : ℂ) * Complex.I) =
            -Complex.exp (((δj / 2 : ℝ) : ℂ) * Complex.I) := by
          rw [show ((Real.pi + δj / 2 : ℝ) : ℂ) * Complex.I =
            (Real.pi : ℂ) * Complex.I + ((δj / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_add, Complex.exp_pi_mul_I]; ring
        calc Complex.exp (((Real.pi + δj / 2 : ℝ) : ℂ) * Complex.I) * cTan P j (sEnd P j)
            = Complex.exp (((δj / 2 : ℝ) : ℂ) * Complex.I) * (-cTan P j (sEnd P j)) := by
              rw [hpi]; ring
          _ = Complex.exp (((δj / 2 : ℝ) : ℂ) * Complex.I) *
                (Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) *
                  cTan P (j + 1) (sStart P (j + 1))) := by rw [hv]
          _ = _ := by rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      dsimp only [vertSeg, indentSeg]
      simp only [zero_mul, add_zero]
      rw [mul_assoc, hexp, ← mul_assoc] at ha
      linear_combination ha
    have hjoin2 : (vertSeg P (j + 1) ε δj δj1).γ 1 =
        cArc P (j + 1) (sStart P (j + 1) - δj1) := by
      have hb := cArc_sub_eq P (j + 1) (sStart P (j + 1)) δj1
      rw [sin_deltaJ_half P (j + 1) hε0 (hε1 (j + 1)), cArc_sStart P (j + 1)] at hb
      dsimp only [vertSeg, indentSeg]
      simp only [one_mul, add_sub_cancel]
      linear_combination -hb
    have hvb : (vertSeg P (j + 1) ε δj δj1).b = 1 := rfl
    have hva : (vertSeg P (j + 1) ε δj δj1).a = 0 := rfl
    rw [hvb, hva, hjoin1, hjoin2, show -(-sStart P j + δj) = sStart P j - δj by ring]; ring
  simp only [pentLoop, List.map_append, List.sum_append, hpiece, Fin.isValue, Fin.reduceAdd]
  ring

/-- Side-reality evaluation: on any zero-free arc `[a, b]` of side `j`,
    `(segInt (arcSeg P j a b) (W'/W)).im = 6 * (b - a)`. -/
lemma segInt_arcSeg_im (P : Pentagon) (j : Fin 5) {W : ℂ → ℂ}
    (hW : AnalyticOnNhd ℂ W disk)
    (hrefl : ∀ ζ ∈ disk, W (gphi (cn P j) (cc P j) ζ) *
      deriv (gphi (cn P j) (cc P j)) ζ ^ 6 = star (W (star ζ)))
    {a b : ℝ} (hab : a ≤ b)
    (hmem : ∀ u ∈ Set.Icc a b, cArc P j (-u) ∈ disk ∧ W (cArc P j (-u)) ≠ 0) :
    (segInt (arcSeg P j a b) (fun z => deriv W z / W z)).im = 6 * (b - a) := by
  let γ : ℝ → ℂ := fun u => cArc P j (-u)
  let γ' : ℝ → ℂ := fun u => (cR P j : ℂ) * cTan P j (-u)
  let G : ℝ → ℂ := fun u => W (γ u) * γ' u ^ 6
  have hγ'_ne : ∀ u : ℝ, γ' u ≠ 0 := fun u =>
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (cR_pos P j).ne')
      (norm_ne_zero_iff.mp (by rw [norm_cTan]; exact one_ne_zero))
  have hγ'_d : ∀ u : ℝ, HasDerivAt γ' (-Complex.I * γ' u) u := fun u => by
    have h1 : HasDerivAt (fun r : ℝ => ((-r : ℝ) : ℂ) * Complex.I) (-Complex.I) u := by
      simpa using ((hasDerivAt_neg u).ofReal_comp).mul_const Complex.I
    have h2 := (h1.cexp).const_mul ((cR P j : ℂ) * (-Complex.I * ceo P j))
    have hfun : (fun y : ℝ => (cR P j : ℂ) * (-Complex.I * ceo P j) *
        Complex.exp (((-y : ℝ) : ℂ) * Complex.I)) = γ' := by
      funext r; simp only [γ', cTan]; ring
    rw [hfun] at h2
    exact h2.congr_deriv (by simp only [γ', cTan]; ring)
  have hG_im : ∀ u : ℝ, γ u ∈ disk → (G u).im = 0 := fun u hu =>
    wron_side_im_zero (cc_sq_lt P j) hrefl (hasDerivAt_cArc_neg P j u) hu
      (by
        have hcont : Continuous γ := by unfold γ cArc; fun_prop
        filter_upwards [hcont.continuousAt (isOpen_disk.mem_nhds hu)] with r hr
        exact grefl_fixed_of_sideFn (cc_sq_lt P j) hr (sideFn_cArc P j (-r)))
  have hpnt : ∀ u ∈ Set.Icc a b,
      (deriv W (γ u) / W (γ u) * γ' u).im = 6 := by
    intro u hu
    have hWu := (hmem u hu).2
    have hdu := (hmem u hu).1
    have hdW : HasDerivAt (fun r => W (γ r)) (deriv W (γ u) * γ' u) u := by
      have hc : HasDerivAt (fun r => W (γ r)) (γ' u • deriv W (γ u)) u :=
        (hW _ hdu).differentiableAt.hasDerivAt.scomp u (hasDerivAt_cArc_neg P j u)
      exact hc.congr_deriv (by rw [smul_eq_mul, mul_comm])
    have hd6 : HasDerivAt (fun r => γ' r ^ 6) ((6 : ℂ) * (-Complex.I) * γ' u ^ 6) u :=
      ((hγ'_d u).pow 6).congr_deriv (by push_cast; ring)
    have hdG : HasDerivAt G
        (G u * (deriv W (γ u) / W (γ u) * γ' u - 6 * Complex.I)) u :=
      (hdW.mul hd6).congr_deriv (by
        have hWu' : W (γ u) ≠ 0 := hWu
        change deriv W (γ u) * γ' u * γ' u ^ 6 + W (γ u) * (6 * -Complex.I * γ' u ^ 6) =
          W (γ u) * γ' u ^ 6 * (deriv W (γ u) / W (γ u) * γ' u - 6 * Complex.I)
        field_simp [hWu']; ring)
    have hdG_im : (G u * (deriv W (γ u) / W (γ u) * γ' u - 6 * Complex.I)).im = 0 := by
      have him_d : HasDerivAt (fun r => (G r).im)
          (G u * (deriv W (γ u) / W (γ u) * γ' u - 6 * Complex.I)).im u :=
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hdG)
      have hev : ∀ᶠ r in 𝓝 u, (G r).im = 0 := by
        have hcont : Continuous γ := by unfold γ cArc; fun_prop
        filter_upwards [hcont.continuousAt (isOpen_disk.mem_nhds hdu)] with r hr
        exact hG_im r hr
      exact him_d.unique ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev)
    have hGu_re : G u = ((G u).re : ℂ) := by
      apply Complex.ext <;> simp [hG_im u hdu]
    have hGre_ne : (G u).re ≠ 0 := by
      intro h0
      have hG0 : G u = 0 := by rw [hGu_re, h0]; simp
      exact mul_ne_zero hWu (pow_ne_zero 6 (hγ'_ne u)) hG0
    rw [hGu_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hdG_im
    have him0 := (mul_eq_zero.mp hdG_im).resolve_left hGre_ne
    rw [Complex.sub_im] at him0
    have h6i : ((6 : ℂ) * Complex.I).im = 6 := by simp
    linarith
  have hint : IntervalIntegrable (fun u => deriv W (γ u) / W (γ u) * γ' u)
      MeasureTheory.volume a b := by
    have hcγ : Continuous γ := by unfold γ cArc; fun_prop
    have hcγ' : Continuous γ' := by unfold γ' cTan; fun_prop
    have hmaps : Set.MapsTo γ (Set.uIcc a b) disk := fun u hu =>
      (hmem u (by rwa [Set.uIcc_of_le hab] at hu)).1
    have hc : ContinuousOn (fun u => deriv W (γ u) / W (γ u) * γ' u) (Set.uIcc a b) :=
      ((hW.deriv.continuousOn.comp hcγ.continuousOn hmaps).div
        (hW.continuousOn.comp hcγ.continuousOn hmaps)
        (fun u hu => (hmem u (by rwa [Set.uIcc_of_le hab] at hu)).2)).mul hcγ'.continuousOn
    exact hc.intervalIntegrable (μ := MeasureTheory.volume)
  have him_comm : (segInt (arcSeg P j a b) (fun z => deriv W z / W z)).im =
      ∫ u in a..b, (deriv W (γ u) / W (γ u) * γ' u).im := by
    simpa [segInt, arcSeg, γ, γ'] using (Complex.imCLM.intervalIntegral_comp_comm hint).symm
  rw [him_comm, intervalIntegral.integral_congr fun u hu =>
    hpnt u (by rwa [Set.uIcc_of_le hab] at hu), intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Limit of `(segInt (indentSeg q e₀ ε (α ε) (β ε)) (W'/W)).im` as `ε → 0⁺` at a zero `q` of
    order `ord q` is `(ord q) * (β₀ - α₀)`. -/
lemma segInt_indentSeg_tendsto {Z : Finset ℂ} {ord : ℂ → ℕ} {W H : ℂ → ℂ} {r' : ℝ}
    (hr1 : r' < 1) (hH : AnalyticOnNhd ℂ H disk)
    (hHn : ∀ z ∈ Metric.ball (0 : ℂ) r', H z ≠ 0)
    (hfac : ∀ z ∈ disk, W z = (∏ p ∈ Z, (z - p) ^ ord p) * H z)
    {q e₀ : ℂ} (hqZ : q ∈ Z) (hqb : q ∈ Metric.ball (0 : ℂ) r') (he₀ : ‖e₀‖ = 1)
    {α β : ℝ → ℝ} {α₀ β₀ : ℝ}
    (hα : Tendsto α (𝓝[>] 0) (𝓝 α₀)) (hβ : Tendsto β (𝓝[>] 0) (𝓝 β₀)) :
    Tendsto (fun ε => (segInt (indentSeg q e₀ ε (α ε) (β ε))
      (fun z => deriv W z / W z)).im) (𝓝[>] 0) (𝓝 ((ord q : ℝ) * (β₀ - α₀))) := by
  -- Choose small ρ > 0 so closedBall q ρ ⊆ ball 0 r' and misses Z.erase q
  have hqn : ‖q‖ < r' := by simpa [Metric.mem_ball] using hqb
  have hex_ρ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < r' - ‖q‖ ∧ ∀ p ∈ Z.erase q, 2 * ρ ≤ ‖q - p‖ := by
    by_cases hne : (Z.erase q).Nonempty
    · let dmin := (Z.erase q).inf' hne fun p => ‖q - p‖
      have hd_pos : 0 < dmin := (Finset.lt_inf'_iff hne).mpr fun p hp =>
        norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hp).symm)
      refine ⟨min ((r' - ‖q‖) / 2) (dmin / 2), lt_min (by linarith) (by linarith),
        lt_of_le_of_lt (min_le_left _ _) (by linarith), fun p hp => ?_⟩
      have : dmin ≤ ‖q - p‖ := Finset.inf'_le (fun x => ‖q - x‖) hp
      linarith [min_le_right ((r' - ‖q‖) / 2) (dmin / 2)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨(r' - ‖q‖) / 2, by linarith, by linarith, fun p hp => by simp [hne] at hp⟩
  rcases hex_ρ with ⟨ρ, hρ_pos, hρ_lt, hρ_sep⟩
  let g : ℂ → ℂ := fun z => (∑ p ∈ Z.erase q, (ord p : ℂ) / (z - p)) + deriv H z / H z
  have hg_cont : ContinuousOn g (Metric.closedBall q ρ) := by
    have hsub_b : Metric.closedBall q ρ ⊆ Metric.ball 0 r' := fun z hz => by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      rw [Metric.mem_ball, dist_zero_right]
      have : ‖z‖ ≤ ‖q‖ + ‖z - q‖ := by simpa using norm_add_le q (z - q)
      linarith
    have hsub_d : Metric.closedBall q ρ ⊆ disk := fun z hz => by
      have := hsub_b hz; change ‖z‖ < 1; rw [Metric.mem_ball, dist_zero_right] at this; linarith
    refine (continuousOn_finsetSum _ fun p hp =>
      continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun z hz h0 => ?_).add
      ((hH.deriv.continuousOn.mono hsub_d).div (hH.continuousOn.mono hsub_d)
        fun z hz => hHn z (hsub_b hz))
    have h1 := hρ_sep p hp
    have h2 : ‖z - q‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hzp : z = p := sub_eq_zero.mp h0
    rw [hzp] at h2; rw [norm_sub_rev] at h1; linarith
  rcases (isCompact_closedBall q ρ).exists_bound_of_continuousOn hg_cont with ⟨M, hM⟩
  -- Split segInt = (ord q) * (β ε - α ε) * I + segInt g, with ‖segInt g‖ ≤ |M| * ε * |β ε - α ε|
  have hrem : Tendsto (fun ε => (segInt (indentSeg q e₀ ε (α ε) (β ε)) g).im)
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun ε => |M| * ε * |β ε - α ε|) (𝓝[>] 0) (𝓝 0) by
      have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (h0.const_mul |M|).mul (hβ.sub hα).abs)
    filter_upwards [Ioo_mem_nhdsGT hρ_pos] with ε ⟨hε0, hε_lt⟩
    rw [Real.norm_eq_abs]
    refine le_trans (Complex.abs_im_le_norm _) ?_
    dsimp only [segInt, indentSeg]
    have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖g (q + (ε : ℂ) * Complex.exp (((α ε + t * (β ε - α ε) : ℝ) : ℂ) * Complex.I) * e₀) *
          ((ε : ℂ) * (((β ε - α ε : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((α ε + t * (β ε - α ε) : ℝ) : ℂ) * Complex.I) * e₀)‖ ≤
          |M| * ε * |β ε - α ε| := by
      intro t _
      set z := q + (ε : ℂ) * Complex.exp (((α ε + t * (β ε - α ε) : ℝ) : ℂ) * Complex.I) * e₀
      have hzK : z ∈ Metric.closedBall q ρ := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        simp only [z, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hε0, Complex.norm_exp_ofReal_mul_I, he₀, mul_one]
        exact hε_lt.le
      have hgz : ‖g z‖ ≤ |M| := le_trans (hM z hzK) (le_abs_self M)
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hε0, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
        Complex.norm_exp_ofReal_mul_I, he₀, mul_one, mul_one, mul_one]
      have : ‖g z‖ * (ε * |β ε - α ε|) ≤ |M| * (ε * |β ε - α ε|) :=
        mul_le_mul_of_nonneg_right hgz (by positivity)
      linarith
    have := intervalIntegral.norm_integral_le_of_norm_le_const fun t ht =>
      hbound t (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht))
    simpa using this
  have hmain : Tendsto (fun ε => (ord q : ℝ) * (β ε - α ε) +
      (segInt (indentSeg q e₀ ε (α ε) (β ε)) g).im) (𝓝[>] 0)
      (𝓝 ((ord q : ℝ) * (β₀ - α₀) + 0)) :=
    ((hβ.sub hα).const_mul (ord q : ℝ)).add hrem
  rw [add_zero] at hmain
  refine hmain.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hρ_pos] with ε ⟨hε0, hε_lt⟩
  set s := indentSeg q e₀ ε (α ε) (β ε)
  have hsK : ∀ t ∈ Set.uIcc (0 : ℝ) 1, s.γ t ∈ Metric.closedBall q ρ ∧ s.γ t - q ≠ 0 := by
    intro t _
    have hsub : s.γ t - q =
        (ε : ℂ) * Complex.exp (((α ε + t * (β ε - α ε) : ℝ) : ℂ) * Complex.I) * e₀ := by
      simp [s, indentSeg]
    have hn : ‖s.γ t - q‖ = ε := by
      rw [hsub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0,
        Complex.norm_exp_ofReal_mul_I, he₀, mul_one, mul_one]
    exact ⟨by rw [Metric.mem_closedBall, dist_eq_norm, hn]; exact hε_lt.le,
      norm_ne_zero_iff.mp (by linarith)⟩
  have hpole : ∀ t : ℝ, ((ord q : ℂ) / (s.γ t - q)) * s.γ' t =
      (ord q : ℂ) * ((β ε - α ε : ℝ) : ℂ) * Complex.I := by
    intro t
    have hsub : s.γ t - q =
        (ε : ℂ) * Complex.exp (((α ε + t * (β ε - α ε) : ℝ) : ℂ) * Complex.I) * e₀ := by
      simp [s, indentSeg]
    have hne : (ε : ℂ) * Complex.exp (((α ε + t * (β ε - α ε) : ℝ) : ℂ) * Complex.I) * e₀ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hε0.ne') (Complex.exp_ne_zero _))
        (norm_ne_zero_iff.mp (by rw [he₀]; exact one_ne_zero))
    have hγ' : s.γ' t = (((β ε - α ε : ℝ) : ℂ) * Complex.I) * (s.γ t - q) := by
      rw [hsub]; dsimp only [s, indentSeg]; ring
    have hsn : s.γ t - q ≠ 0 := by rwa [hsub]
    rw [hγ']; field_simp [hsn]
  have hsplit : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      (deriv W (s.γ t) / W (s.γ t)) * s.γ' t =
        (ord q : ℂ) * ((β ε - α ε : ℝ) : ℂ) * Complex.I + g (s.γ t) * s.γ' t := by
    intro t ht
    rcases hsK t ht with ⟨hzK, hzq⟩
    have hzb : s.γ t ∈ Metric.ball (0 : ℂ) r' := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hzK
      rw [Metric.mem_ball, dist_zero_right]
      have : ‖s.γ t‖ ≤ ‖q‖ + ‖s.γ t - q‖ := by simpa using norm_add_le q (s.γ t - q)
      linarith
    have hzd : s.γ t ∈ disk := by
      change ‖s.γ t‖ < 1; rw [Metric.mem_ball, dist_zero_right] at hzb; linarith
    have hzZ : s.γ t ∉ Z := by
      intro hm
      by_cases he : s.γ t = q
      · exact hzq (sub_eq_zero.mpr he)
      · have h1 := hρ_sep (s.γ t) (Finset.mem_erase.mpr ⟨he, hm⟩)
        have h2 : ‖s.γ t - q‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hzK
        rw [norm_sub_rev] at h1; linarith
    rw [(factor_logDeriv hH hfac hzd hzZ (hHn _ hzb)).2,
      ← Finset.add_sum_erase Z _ hqZ, add_assoc, add_mul, hpole t]
  have hg_int : IntervalIntegrable (fun t => g (s.γ t) * s.γ' t) MeasureTheory.volume 0 1 := by
    have hγc : Continuous s.γ := by dsimp [s, indentSeg]; fun_prop
    have hγ'c : Continuous s.γ' := by dsimp [s, indentSeg]; fun_prop
    exact ((hg_cont.comp hγc.continuousOn fun t ht => (hsK t ht).1).mul
      hγ'c.continuousOn).intervalIntegrable (μ := MeasureTheory.volume)
  have heq_int : segInt s (fun z => deriv W z / W z) =
      (ord q : ℂ) * ((β ε - α ε : ℝ) : ℂ) * Complex.I + segInt s g := by
    change (∫ t in (0 : ℝ)..1, _) = _
    rw [intervalIntegral.integral_congr hsplit,
      intervalIntegral.integral_add intervalIntegrable_const hg_int,
      intervalIntegral.integral_const]
    simp [segInt, s, indentSeg]
  rw [heq_int, Complex.add_im]
  congr 1
  have : (ord q : ℂ) * ((β ε - α ε : ℝ) : ℂ) = (((ord q : ℝ) * (β ε - α ε) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Positive limit of `(loopInt (pentLoop P us ε) (· - q)⁻¹).im` for every interior point
    `q ∈ cPolyInt P` as `ε → 0⁺`. -/
lemma loopInt_inv_sub_interior_pos (P : Pentagon) (us : Fin 5 → List ℝ)
    (hus_sorted : ∀ j, List.Pairwise (· < ·) (us j))
    (hus_mem : ∀ j, ∀ u ∈ us j, u ∈ Set.Ioo (-sStart P j) (-sEnd P j))
    {q : ℂ} (hq : q ∈ cPolyInt P) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < (loopInt (pentLoop P us ε) (fun z => (z - q)⁻¹)).im := by
  -- Use τ(w) = mobInv q w: (w - q)⁻¹ = deriv τ w / τ w - star q / (1 - star q * w),
  -- where the second term is analytic on ball 0 r' (with q, cPoly ⊆ ball 0 r'), so integrates to 0!
  -- And on each side j, Im ((τ'(γ u) / τ(γ u)) * γ' u) > 0 everywhere on [-sStart j, -sEnd j]!
  have hqd : q ∈ disk := hq.1
  let τ : ℂ → ℂ := mobInv q
  let h : ℂ → ℂ := fun w => deriv τ w / τ w
  -- Show h is continuous near every point of every side cArc P j [-sStart j, -sEnd j]
  have hq_not_side : ∀ j : Fin 5, ∀ u ∈ Set.Icc (-sStart P j) (-sEnd P j),
      cArc P j (-u) ≠ q := by
    intro j u _ heq
    have h1 := sideFn_cArc P j (-u)
    rw [heq] at h1; linarith [hq.2 j]
  have hdτ : ∀ w ∈ disk, HasDerivAt τ
      (((1 - Complex.normSq q : ℝ) : ℂ) / (1 - star q * w) ^ 2) w := fun w hw => by
    have heq : τ = mob (-q) := funext (mobInv_eq_mob q)
    rw [heq]
    have := hasDerivAt_mob (show -q ∈ disk by simpa [disk] using hqd) (le_of_lt hw)
    simpa [sub_eq_add_neg] using this
  have hh_eq : ∀ w ∈ disk, w ≠ q →
      h w = (w - q)⁻¹ + star q / (1 - star q * w) := by
    intro w hw hwq
    have hd1 : 1 - star q * w ≠ 0 := by
      simpa [sub_eq_add_neg] using
        mob_denom_ne (show -q ∈ disk by simpa [disk] using hqd) (le_of_lt hw)
    have hsub : w - q ≠ 0 := sub_ne_zero.mpr hwq
    have hqs : q * star q = ((Complex.normSq q : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    simp only [h, (hdτ w hw).deriv, τ, mobInv]
    field_simp [hd1, hsub]
    push_cast; rw [← hqs]; ring
  -- Pointwise positivity of Im (h (cArc j (-u)) * (cR j * cTan j (-u))) on [-sStart j, -sEnd j]!
  -- Transform side j by mob q: nq = cn j + star (cn j) * q^2 - 2 * cc j * q, cq = -sideFn (cn j) (cc j) q < 0!
  have hside_im_pos : ∀ j : Fin 5,
      0 < ∫ u in (-sStart P j)..(-sEnd P j),
        (h (cArc P j (-u)) * ((cR P j : ℂ) * cTan P j (-u))).im := by
    intro j
    have hab : -sStart P j < -sEnd P j := neg_lt_neg (sEnd_lt_sStart P j)
    let nq : ℂ := cn P j + star (cn P j) * q ^ 2 - 2 * (cc P j : ℂ) * q
    let cq : ℝ := -sideFn (cn P j) (cc P j) q
    have hcq_neg : cq < 0 := neg_neg_of_pos (hq.2 j)
    have hfn_q : ∀ ζ ∈ disk, 2 * rdot nq ζ - cq * (1 + Complex.normSq ζ) =
        Complex.normSq (1 + star q * ζ) * sideFn (cn P j) (cc P j) (mob q ζ) := by
      intro ζ hζ
      have hne := mob_denom_ne hqd (le_of_lt hζ)
      have hns : Complex.normSq (1 + star q * ζ) ≠ 0 := (Complex.normSq_pos.mpr hne).ne'
      set D := 1 + star q * ζ
      have hre : rdot (cn P j) (mob q ζ) =
          rdot (cn P j) ((ζ + q) * star D) / Complex.normSq D := by
        have : mob q ζ = (ζ + q) * star D / ((Complex.normSq D : ℝ) : ℂ) := by
          rw [mob, show ((Complex.normSq D : ℝ) : ℂ) = D * star D by rw [Complex.star_def, Complex.mul_conj],
            mul_div_mul_right _ _ (star_ne_zero.mpr hne)]
        rw [this]; simp only [rdot, div_ofReal_re, div_ofReal_im]; ring
      have hnm : Complex.normSq (mob q ζ) = Complex.normSq (ζ + q) / Complex.normSq D := by
        rw [mob, map_div₀]
      simp only [sideFn, hre, hnm]
      have hr : Complex.normSq D * (2 * (rdot (cn P j) ((ζ + q) * star D) / Complex.normSq D) -
          cc P j * (1 + Complex.normSq (ζ + q) / Complex.normSq D)) =
          2 * rdot (cn P j) ((ζ + q) * star D) -
            cc P j * (Complex.normSq D + Complex.normSq (ζ + q)) := by field_simp [hns]
      rw [hr]
      simp only [nq, cq, sideFn, D, rdot, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im, sq]; norm_num; ring
    -- For every u ∈ [-sStart j, -sEnd j], ζ(u) = τ(cArc j (-u)) ∈ disk satisfies
    -- 2 * rdot nq ζ(u) = cq * (1 + normSq ζ(u)) < 0, and ζ'(u) = τ'(w) * w' is tangent to that
    -- orthogonal circle with 0 on its left! Compute Im (ζ'(u) / ζ(u)) > 0:
    have hpnt_pos : ∀ u ∈ Set.Icc (-sStart P j) (-sEnd P j),
        0 < (h (cArc P j (-u)) * ((cR P j : ℂ) * cTan P j (-u))).im := by
      intro u hu
      set w := cArc P j (-u)
      have hsu : -u ∈ Set.Icc (sEnd P j) (sStart P j) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hwd : w ∈ disk := (cArc_mem_cPoly P j hsu).1.1
      set ζ := τ w
      have hζd : ζ ∈ disk := mobInv_mem_disk hqd hwd
      have hζ_fn : 2 * rdot nq ζ - cq * (1 + Complex.normSq ζ) = 0 := by
        rw [hfn_q ζ hζd, mob_mobInv hqd hwd, sideFn_cArc P j (-u), mul_zero]
      have hζ_ne : ζ ≠ 0 := fun h0 => by
        simp [h0, rdot] at hζ_fn; linarith
      -- Differentiate r ↦ 2 * rdot nq (τ (cArc j (-r))) - cq * (1 + normSq (τ (cArc j (-r)))) = 0:
      -- rdot (nq - cq * ζ) ζ' = 0, so ζ' = λ * (-I * (nq - cq * ζ)) with λ > 0 (orientation)!
      set v : ℂ := (cR P j : ℂ) * cTan P j (-u)
      set ζ' : ℂ := deriv τ w * v
      have hd1 : 1 - star q * w ≠ 0 := by
        simpa [sub_eq_add_neg] using
          mob_denom_ne (show -q ∈ disk by simpa [disk] using hqd) (le_of_lt hwd)
      have hgw : cn P j - (cc P j : ℂ) * w = ((-cc P j : ℝ) : ℂ) * (Complex.I * v) := by
        have hc_ne : (cc P j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cc_neg P j).ne
        have hcn : cn P j = (cc P j : ℂ) * co P j := by rw [co, mul_div_cancel₀ _ hc_ne]
        have hI : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
        simp only [w, cArc, v, cTan, hcn]
        calc (cc P j : ℂ) * co P j -
              (cc P j : ℂ) * (co P j + (cR P j : ℂ) * ceo P j *
                Complex.exp (((-u : ℝ) : ℂ) * Complex.I))
            = (-(cc P j : ℂ)) * (Complex.I * (-Complex.I)) * (cR P j : ℂ) *
                ceo P j * Complex.exp (((-u : ℝ) : ℂ) * Complex.I) := by rw [hI]; ring
          _ = _ := by push_cast; ring
      have hrel : nq - (cq : ℂ) * ζ =
          ((1 - Complex.normSq q : ℝ) : ℂ) * ((1 - q * star w) / (1 - star q * w)) *
            (cn P j - (cc P j : ℂ) * w) := by
        simp only [ζ, τ, mobInv]
        have h1 : nq - (cq : ℂ) * ((w - q) / (1 - star q * w)) =
            (nq * (1 - star q * w) - (cq : ℂ) * (w - q)) / (1 - star q * w) := by
          rw [← mul_div_assoc, sub_div' hd1]
        have h2 : ((1 - Complex.normSq q : ℝ) : ℂ) * ((1 - q * star w) / (1 - star q * w)) *
            (cn P j - (cc P j : ℂ) * w) =
            (((1 - Complex.normSq q : ℝ) : ℂ) * (1 - q * star w) *
              (cn P j - (cc P j : ℂ) * w)) / (1 - star q * w) := by ring
        rw [h1, h2]; congr 1
        have hfnw : sideFn (cn P j) (cc P j) w = 0 := sideFn_cArc P j (-u)
        apply Complex.ext
        · simp only [nq, cq, sideFn, rdot, pow_two, Complex.normSq_apply, Complex.add_re,
            Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.one_re, Complex.one_im] at hfnw ⊢
          try simp only [Complex.neg_re, Complex.neg_im] at hfnw ⊢
          norm_num; linear_combination ((1 - (q.re * q.re + q.im * q.im)) * q.re) * hfnw
        · simp only [nq, cq, sideFn, rdot, pow_two, Complex.normSq_apply, Complex.add_re,
            Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.one_re, Complex.one_im] at hfnw ⊢
          try simp only [Complex.neg_re, Complex.neg_im] at hfnw ⊢
          norm_num; linear_combination ((1 - (q.re * q.re + q.im * q.im)) * q.im) * hfnw
      set κ : ℝ := 1 / ((-cc P j) * Complex.normSq (1 - star q * w))
      have hκ_pos : 0 < κ := div_pos one_pos
        (mul_pos (neg_pos.mpr (cc_neg P j)) (Complex.normSq_pos.mpr hd1))
      have hIζ' : Complex.I * ζ' = (κ : ℂ) * (nq - (cq : ℂ) * ζ) := by
        have hns_eq : (1 - q * star w) * (1 - star q * w) =
            ((Complex.normSq (1 - star q * w) : ℝ) : ℂ) := by
          have hs : star (1 - star q * w) = 1 - q * star w := by simp [mul_comm]
          rw [← hs, mul_comm, Complex.star_def, Complex.mul_conj]
        have hnc_ne : ((-cc P j : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (neg_pos.mpr (cc_neg P j)).ne'
        have hns_ne : ((Complex.normSq (1 - star q * w) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hd1).ne'
        rw [hrel, hgw]; simp only [ζ', (hdτ w hwd).deriv]
        have hκc : (κ : ℂ) = 1 / (((-cc P j : ℝ) : ℂ) * ((Complex.normSq (1 - star q * w) : ℝ) : ℂ)) := by
          simp [κ]
        rw [hκc, ← hns_eq]
        have hd1s : 1 - q * star w ≠ 0 := fun h0 => hns_ne (by rw [← hns_eq, h0, zero_mul])
        field_simp [hd1, hd1s, hnc_ne]
      have him_eq : (h w * v).im =
          κ * ((-cq) * (1 - Complex.normSq ζ) / 2) / Complex.normSq ζ := by
        have h1 : h w * v = ζ' / ζ := by simp only [h, ζ', ζ]; ring
        have h2 : (ζ' / ζ).im = -rdot ζ (Complex.I * ζ') / Complex.normSq ζ := by
          rw [Complex.div_im]; simp only [rdot, Complex.mul_re, Complex.mul_im,
            Complex.I_re, Complex.I_im]; ring
        have h3 : -rdot ζ ((κ : ℂ) * (nq - (cq : ℂ) * ζ)) =
            κ * (cq * Complex.normSq ζ - rdot nq ζ) := by
          simp only [rdot, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
            Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]; ring
        have h4 : cq * Complex.normSq ζ - rdot nq ζ = (-cq) * (1 - Complex.normSq ζ) / 2 := by
          linarith [hζ_fn]
        rw [h1, h2, hIζ', h3, h4]
      rw [him_eq]
      have : 0 < 1 - Complex.normSq ζ := by linarith [mem_disk_iff_normSq.mp hζd]
      have : 0 < -cq := neg_pos.mpr hcq_neg
      have : 0 < Complex.normSq ζ := Complex.normSq_pos.mpr hζ_ne
      positivity
    have hcont : ContinuousOn
        (fun u => (h (cArc P j (-u)) * ((cR P j : ℂ) * cTan P j (-u))).im)
        (Set.Icc (-sStart P j) (-sEnd P j)) := by
      refine Complex.continuous_im.comp_continuousOn (ContinuousOn.mul ?_ (by unfold cTan; fun_prop))
      intro u hu
      have hsu : -u ∈ Set.Icc (sEnd P j) (sStart P j) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hwd : cArc P j (-u) ∈ disk := (cArc_mem_cPoly P j hsu).1.1
      have hca : ContinuousAt (fun r : ℝ => cArc P j (-r)) u :=
        (hasDerivAt_cArc_neg P j u).continuousAt
      have hne_q := hq_not_side j u hu
      have hd1 : 1 - star q * cArc P j (-u) ≠ 0 := by
        simpa [sub_eq_add_neg] using
          mob_denom_ne (show -q ∈ disk by simpa [disk] using hqd) (le_of_lt hwd)
      have hc_rhs : ContinuousAt (fun w => (w - q)⁻¹ + star q / (1 - star q * w))
          (cArc P j (-u)) :=
        ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hne_q)).add
          (continuousAt_const.div
            (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hd1)
      have hh_at : ContinuousAt h (cArc P j (-u)) := hc_rhs.congr (by
        filter_upwards [isOpen_disk.mem_nhds hwd, eventually_ne_nhds hne_q] with w hw1 hw2
        exact (hh_eq w hw1 hw2).symm)
      exact (ContinuousAt.comp (g := h) (f := fun r : ℝ => cArc P j (-r)) hh_at hca).continuousWithinAt
    exact intervalIntegral.integral_pos hab hcont
      (fun u hu => (hpnt_pos u ⟨hu.1.le, hu.2⟩).le)
      ⟨(-sStart P j + -sEnd P j) / 2, ⟨by linarith, by linarith⟩,
        hpnt_pos _ ⟨by linarith, by linarith⟩⟩
  -- Show Tendsto (fun ε => (loopInt (pentLoop P us ε) h).im) (𝓝[>] 0) (𝓝 (∑ j, ∫ side_j > 0)),
  -- and loopInt (pentLoop P us ε) h = loopInt (pentLoop P us ε) (· - q)⁻¹ for small ε > 0!
  have hδ_tend : ∀ j : Fin 5, Tendsto (deltaJ P j) (𝓝[>] 0) (𝓝 0) := fun j => by
    have hc : Continuous (deltaJ P j) := by unfold deltaJ; fun_prop
    have h0 : deltaJ P j 0 = 0 := by simp [deltaJ]
    have ht : Tendsto (deltaJ P j) (𝓝 0) (𝓝 (deltaJ P j 0)) := hc.continuousAt.tendsto
    rw [h0] at ht; exact ht.mono_left nhdsWithin_le_nhds
  -- Bound h near any q₀ ∈ disk with q₀ ≠ q: indentSeg integral → 0 as ε → 0⁺!
  have hindent_zero : ∀ (q₀ e₀ : ℂ), q₀ ∈ disk → q₀ ≠ q → ‖e₀‖ = 1 →
      ∀ (α β : ℝ → ℝ) (α₀ β₀ : ℝ),
        Tendsto α (𝓝[>] 0) (𝓝 α₀) → Tendsto β (𝓝[>] 0) (𝓝 β₀) →
        Tendsto (fun ε => (segInt (indentSeg q₀ e₀ ε (α ε) (β ε)) h).im) (𝓝[>] 0) (𝓝 0) := by
    intro q₀ e₀ hq₀ hq₀q he₀ α β α₀ β₀ hα hβ
    set ρ := min ((1 - ‖q₀‖) / 2) (‖q₀ - q‖ / 2)
    have hρ : 0 < ρ := lt_min (by have : ‖q₀‖ < 1 := hq₀; linarith)
      (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hq₀q)))
    have hhc : ContinuousOn h (Metric.closedBall q₀ ρ) := by
      intro w hw
      have hwn : ‖w - q₀‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      have hwd : w ∈ disk := by
        change ‖w‖ < 1
        have : ‖w‖ ≤ ‖q₀‖ + ‖w - q₀‖ := by simpa using norm_add_le q₀ (w - q₀)
        linarith [min_le_left ((1 - ‖q₀‖) / 2) (‖q₀ - q‖ / 2)]
      have hwq : w ≠ q := fun e => by
        rw [e, norm_sub_rev] at hwn
        linarith [min_le_right ((1 - ‖q₀‖) / 2) (‖q₀ - q‖ / 2),
          norm_pos_iff.mpr (sub_ne_zero.mpr hq₀q)]
      have hd1 : 1 - star q * w ≠ 0 := by
        simpa [sub_eq_add_neg] using
          mob_denom_ne (show -q ∈ disk by simpa [disk] using hqd) (le_of_lt hwd)
      have hc_rhs : ContinuousAt (fun x => (x - q)⁻¹ + star q / (1 - star q * x)) w :=
        ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hwq)).add
          (continuousAt_const.div
            (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hd1)
      exact (hc_rhs.congr (by
        filter_upwards [isOpen_disk.mem_nhds hwd, eventually_ne_nhds hwq] with x hx1 hx2
        exact (hh_eq x hx1 hx2).symm)).continuousWithinAt
    rcases (isCompact_closedBall q₀ ρ).exists_bound_of_continuousOn hhc with ⟨M, hM⟩
    refine squeeze_zero_norm' ?_ (show Tendsto (fun ε => |M| * ε * |β ε - α ε|) (𝓝[>] 0) (𝓝 0) by
      simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul |M|).mul (hβ.sub hα).abs)
    filter_upwards [Ioo_mem_nhdsGT hρ] with ε ⟨hε0, hε_lt⟩
    rw [Real.norm_eq_abs]; refine le_trans (Complex.abs_im_le_norm _) ?_
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t => h ((indentSeg q₀ e₀ ε (α ε) (β ε)).γ t) *
        (indentSeg q₀ e₀ ε (α ε) (β ε)).γ' t)
      (C := |M| * ε * |β ε - α ε|) fun t _ => by
      set z := q₀ + (ε : ℂ) * Complex.exp (((α ε + t * (β ε - α ε) : ℝ) : ℂ) * Complex.I) * e₀
      have hzK : z ∈ Metric.closedBall q₀ ρ := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        simp only [z, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hε0, Complex.norm_exp_ofReal_mul_I, he₀, mul_one]; exact hε_lt.le
      have hhz : ‖h z‖ ≤ |M| := le_trans (hM z hzK) (le_abs_self M)
      have hgn : ‖(ε : ℂ) * (((β ε - α ε : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((α ε + t * (β ε - α ε) : ℝ) : ℂ) * Complex.I) * e₀‖ =
          ε * |β ε - α ε| := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hε0, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
          Complex.norm_exp_ofReal_mul_I, he₀, mul_one, mul_one, mul_one]
      dsimp only [indentSeg]; rw [norm_mul, hgn]
      have hmb : ‖h z‖ * (ε * |β ε - α ε|) ≤ |M| * (ε * |β ε - α ε|) :=
        mul_le_mul_of_nonneg_right hhz (by positivity)
      linarith
    simpa [segInt, indentSeg] using this
  -- Continuous integrand along each side j => trimmed sideChain converges to full integral!
  have hchain_tend : ∀ j : Fin 5,
      Tendsto (fun ε => (loopInt (sidePiece P us ε j) h).im) (𝓝[>] 0)
        (𝓝 (∫ u in (-sStart P j)..(-sEnd P j),
          (h (cArc P j (-u)) * ((cR P j : ℂ) * cTan P j (-u))).im)) := by
    intro j
    let Φ : ℝ → ℂ := fun u => h (cArc P j (-u)) * ((cR P j : ℂ) * cTan P j (-u))
    have hΦ_cont : ContinuousOn Φ (Set.Icc (-sStart P j) (-sEnd P j)) := by
      intro u hu
      have hsu : -u ∈ Set.Icc (sEnd P j) (sStart P j) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hwd : cArc P j (-u) ∈ disk := (cArc_mem_cPoly P j hsu).1.1
      have hne_q := hq_not_side j u hu
      have hd1 : 1 - star q * cArc P j (-u) ≠ 0 := by
        simpa [sub_eq_add_neg] using
          mob_denom_ne (show -q ∈ disk by simpa [disk] using hqd) (le_of_lt hwd)
      have hh_at : ContinuousAt h (cArc P j (-u)) :=
        (((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hne_q)).add
          (continuousAt_const.div
            (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hd1)).congr
          (by filter_upwards [isOpen_disk.mem_nhds hwd, eventually_ne_nhds hne_q] with x h1 h2
              exact (hh_eq x h1 h2).symm)
      exact ((ContinuousAt.comp (g := h) (f := fun r : ℝ => cArc P j (-r))
          hh_at (hasDerivAt_cArc_neg P j u).continuousAt).mul
        ((by unfold cTan; fun_prop : Continuous fun r : ℝ =>
          (cR P j : ℂ) * cTan P j (-r)).continuousAt)).continuousWithinAt
    have harc_tend : ∀ a b : ℝ, a ∈ Set.Icc (-sStart P j) (-sEnd P j) →
        b ∈ Set.Icc (-sStart P j) (-sEnd P j) → a < b →
        ∀ af bf : ℝ → ℝ, Tendsto af (𝓝[>] 0) (𝓝 a) → Tendsto bf (𝓝[>] 0) (𝓝 b) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), a ≤ af ε ∧ bf ε ≤ b) →
        Tendsto (fun ε => (segInt (arcSeg P j (af ε) (bf ε)) h).im) (𝓝[>] 0)
          (𝓝 (∫ u in a..b, (Φ u).im)) := by
      intro a b ha hb hab af bf haf hbf hsub
      rcases isCompact_Icc.exists_bound_of_continuousOn hΦ_cont with ⟨M, hM⟩
      have hfull : (∫ u in a..b, Φ u).im = ∫ u in a..b, (Φ u).im := by
        have hint : IntervalIntegrable Φ MeasureTheory.volume a b :=
          (hΦ_cont.mono (by rw [Set.uIcc_of_le hab.le]; exact fun x hx =>
            ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩)).intervalIntegrable (μ := MeasureTheory.volume)
        exact (Complex.imCLM.intervalIntegral_comp_comm hint).symm
      rw [← hfull]
      refine (Complex.continuous_im.continuousAt.tendsto.comp ?_)
      rw [Metric.tendsto_nhds]
      intro η hη
      have hdiff_t : Tendsto (fun ε => |M| * ((af ε - a) + (b - bf ε))) (𝓝[>] 0) (𝓝 0) := by
        have ht := ((haf.sub (tendsto_const_nhds (x := a))).add ((tendsto_const_nhds (x := b)).sub hbf)).const_mul |M|
        simpa only [sub_self, add_zero, mul_zero] using ht
      filter_upwards [hsub, (tendsto_order.mp (haf.sub hbf)).2 0 (by linarith),
        (tendsto_order.mp hdiff_t).2 η hη] with ε ⟨haε, hbε⟩ habε hηε
      rw [dist_eq_norm]
      have hI : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
          IntervalIntegrable Φ MeasureTheory.volume x y := fun x y hx hxy hy =>
        (hΦ_cont.mono (by rw [Set.uIcc_of_le hxy]; exact fun r hr =>
          ⟨le_trans ha.1 (le_trans hx hr.1), le_trans hr.2 (le_trans hy hb.2)⟩)).intervalIntegrable (μ := MeasureTheory.volume)
      have hsp : (∫ u in a..b, Φ u) = (∫ u in a..af ε, Φ u) +
          (∫ u in af ε..bf ε, Φ u) + (∫ u in bf ε..b, Φ u) := by
        have hab' : af ε ≤ bf ε := by linarith
        rw [intervalIntegral.integral_add_adjacent_intervals (hI a (af ε) le_rfl haε (by linarith))
            (hI (af ε) (bf ε) haε hab' hbε),
          intervalIntegral.integral_add_adjacent_intervals (hI a (bf ε) le_rfl (by linarith) hbε)
            (hI (bf ε) b (by linarith) hbε le_rfl)]
      have heq_sub : segInt (arcSeg P j (af ε) (bf ε)) h - ∫ u in a..b, Φ u =
          -((∫ u in a..af ε, Φ u) + (∫ u in bf ε..b, Φ u)) := by
        rw [hsp]; change (∫ u in af ε..bf ε, Φ u) - _ = _; ring
      rw [heq_sub, norm_neg]
      have hb1 : ‖∫ u in a..af ε, Φ u‖ ≤ |M| * |af ε - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => by
          rw [Set.uIoc_of_le haε] at hr
          exact le_trans (hM r ⟨by linarith [ha.1, hr.1], by linarith [hb.2, hr.2, habε, hbε]⟩)
            (le_abs_self M)
      have hb2 : ‖∫ u in bf ε..b, Φ u‖ ≤ |M| * |b - bf ε| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => by
          rw [Set.uIoc_of_le hbε] at hr
          exact le_trans (hM r ⟨by linarith [ha.1, hr.1, haε, habε], by linarith [hb.2, hr.2]⟩)
            (le_abs_self M)
      rw [abs_of_nonneg (sub_nonneg.mpr haε)] at hb1
      rw [abs_of_nonneg (sub_nonneg.mpr hbε)] at hb2
      have hη' : |M| * ((af ε - a) + (b - bf ε)) < η := hηε
      exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
    -- Induction on sorted list l ⊆ Ioo (-sStart j) (-sEnd j)
    have hrec : ∀ (l : List ℝ) (a : ℝ),
        a ∈ Set.Icc (-sStart P j) (-sEnd P j) → a < -sEnd P j →
        List.Pairwise (· < ·) l → (∀ u ∈ l, a < u ∧ u < -sEnd P j) →
        Tendsto (fun ε => (loopInt (sideChain P j ε (deltaJ P j ε)
          (a + deltaJ P j ε) l (-sEnd P j - deltaJ P j ε)) h).im) (𝓝[>] 0)
          (𝓝 (∫ u in a..(-sEnd P j), (Φ u).im)) := by
      intro l; induction l with
      | nil =>
          intro a ha hab _ _
          have hδ_nn : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ deltaJ P j ε := by
            filter_upwards [self_mem_nhdsWithin] with ε hε
            exact mul_nonneg (by norm_num)
              (Real.arcsin_nonneg.mpr (div_nonneg (Set.mem_Ioi.mp hε).le (by linarith [cR_pos P j])))
          simpa [sideChain, loopInt] using harc_tend a (-sEnd P j) ha
            ⟨(neg_lt_neg (sEnd_lt_sStart P j)).le, le_rfl⟩ hab _ _
            (by simpa using tendsto_const_nhds.add (hδ_tend j))
            (by simpa using tendsto_const_nhds.sub (hδ_tend j))
            (hδ_nn.mono fun ε h0 => ⟨by linarith, by linarith⟩)
      | cons u rest ih =>
          intro a ha _ hpw hmem
          have hu_ab := hmem u List.mem_cons_self
          have hu_Icc : u ∈ Set.Icc (-sStart P j) (-sEnd P j) :=
            ⟨le_trans ha.1 hu_ab.1.le, hu_ab.2.le⟩
          have hδ_nn : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ deltaJ P j ε := by
            filter_upwards [self_mem_nhdsWithin] with ε hε
            exact mul_nonneg (by norm_num)
              (Real.arcsin_nonneg.mpr (div_nonneg (Set.mem_Ioi.mp hε).le (by linarith [cR_pos P j])))
          have ht1 := harc_tend a u ha hu_Icc hu_ab.1 _ _
            (by simpa using tendsto_const_nhds.add (hδ_tend j))
            (by simpa using tendsto_const_nhds.sub (hδ_tend j))
            (hδ_nn.mono fun ε h0 => ⟨by linarith, by linarith⟩)
          have hwu_d : cArc P j (-u) ∈ disk :=
            (cArc_mem_cPoly P j ⟨by linarith [hu_Icc.2], by linarith [hu_Icc.1]⟩).1.1
          have ht2 := hindent_zero (cArc P j (-u)) (cTan P j (-u)) hwu_d
            (hq_not_side j u hu_Icc) (norm_cTan P j (-u)) _ _ Real.pi 0
            (by simpa using tendsto_const_nhds.add ((hδ_tend j).div_const 2))
            (by simpa using (hδ_tend j).neg.div_const 2)
          have ht3 := ih u hu_Icc hu_ab.2 (List.Pairwise.of_cons hpw) fun r hr =>
            ⟨List.rel_of_pairwise_cons hpw hr, (hmem r (List.mem_cons_of_mem u hr)).2⟩
          have hadd := (ht1.add ht2).add ht3
          have hint_adj : (∫ r in a..u, (Φ r).im) + 0 + (∫ r in u..(-sEnd P j), (Φ r).im) =
              ∫ r in a..(-sEnd P j), (Φ r).im := by
            rw [add_zero]
            have hc_im := Complex.continuous_im.comp_continuousOn hΦ_cont
            exact intervalIntegral.integral_add_adjacent_intervals
              ((hc_im.mono (by rw [Set.uIcc_of_le hu_ab.1.le]; exact fun r hr =>
                ⟨le_trans ha.1 hr.1, le_trans hr.2 hu_Icc.2⟩)).intervalIntegrable (μ := MeasureTheory.volume))
              ((hc_im.mono (by rw [Set.uIcc_of_le hu_ab.2.le]; exact fun r hr =>
                ⟨le_trans hu_Icc.1 hr.1, hr.2⟩)).intervalIntegrable (μ := MeasureTheory.volume))
          rw [hint_adj] at hadd
          simpa only [sideChain, loopInt, List.map_cons, List.sum_cons, Complex.add_im,
            add_assoc] using hadd
    have hc_main := hrec (us j) (-sStart P j)
      ⟨le_rfl, (neg_lt_neg (sEnd_lt_sStart P j)).le⟩ (neg_lt_neg (sEnd_lt_sStart P j))
      (hus_sorted j) (hus_mem j)
    have hv_zero := hindent_zero (cp P (j + 1)) (cTan P (j + 1) (sStart P (j + 1)))
      (cp_mem_cPoly P (j + 1)).1 (fun e => by
        have := cp_sideFn_out P (j + 1); rw [e] at this; linarith [hq.2 (j + 1)])
      (norm_cTan P (j + 1) (sStart P (j + 1))) _ _ (Real.pi / 3) 0
      (by simpa using tendsto_const_nhds.add ((hδ_tend j).div_const 2))
      (by simpa using (hδ_tend (j + 1)).neg.div_const 2)
    have hcomb := hc_main.add hv_zero
    rw [add_zero] at hcomb
    refine hcomb.congr fun ε => ?_
    simp [sidePiece, vertSeg, loopInt, List.map_append, List.sum_append, Complex.add_im]
  have hsum_pos : 0 < ∑ j : Fin 5, ∫ u in (-sStart P j)..(-sEnd P j),
      (h (cArc P j (-u)) * ((cR P j : ℂ) * cTan P j (-u))).im :=
    Finset.sum_pos (fun j _ => hside_im_pos j) Finset.univ_nonempty
  have htot_tend : Tendsto (fun ε => (loopInt (pentLoop P us ε) h).im) (𝓝[>] 0)
      (𝓝 (∑ j : Fin 5, ∫ u in (-sStart P j)..(-sEnd P j),
        (h (cArc P j (-u)) * ((cR P j : ℂ) * cTan P j (-u))).im)) := by
    rw [Fin.sum_univ_five]
    have h01234 := ((((hchain_tend 0).add (hchain_tend 1)).add (hchain_tend 2)).add
      (hchain_tend 3)).add (hchain_tend 4)
    simpa only [pentLoop, loopInt, List.map_append, List.sum_append, Complex.add_im] using h01234
  -- Relate loopInt h to loopInt (· - q)⁻¹ via analyticity of star q / (1 - star q * w) on ball 0 r1!
  rcases cPoly_subset_closedBall P with ⟨rc, _, hrc1, hcsub⟩
  set r1 : ℝ := (max rc ‖q‖ + 1) / 2
  have hr1_lt1 : r1 < 1 := by
    have h1 : ‖q‖ < 1 := hqd; have h2 : max rc ‖q‖ < 1 := max_lt hrc1 h1
    simp only [r1]; linarith
  have hrc_lt : rc < r1 := by
    have h1 : rc ≤ max rc ‖q‖ := le_max_left _ _
    have h2 : max rc ‖q‖ < 1 := max_lt hrc1 hqd; simp only [r1]; linarith
  have hq_lt : ‖q‖ < r1 := by
    have h1 : ‖q‖ ≤ max rc ‖q‖ := le_max_right _ _
    have h2 : max rc ‖q‖ < 1 := max_lt hrc1 hqd; simp only [r1]; linarith
  have hreg_ana : AnalyticOnNhd ℂ (fun w => star q / (1 - star q * w)) (Metric.ball 0 r1) := by
    intro w hw
    have hwd : w ∈ disk := by
      change ‖w‖ < 1; rw [Metric.mem_ball, dist_zero_right] at hw; linarith
    have hd1 : 1 - star q * w ≠ 0 := by
      simpa [sub_eq_add_neg] using
        mob_denom_ne (show -q ∈ disk by simpa [disk] using hqd) (le_of_lt hwd)
    exact analyticAt_const.div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) hd1
  -- Minimum distance from q to any side cArc j [-sStart j, -sEnd j] is > 0!
  have hsep_q : ∃ dq : ℝ, 0 < dq ∧ ∀ j : Fin 5, ∀ s ∈ Set.Icc (sEnd P j) (sStart P j),
      dq ≤ ‖cArc P j s - q‖ := by
    have hj : ∀ j : Fin 5, ∃ d : ℝ, 0 < d ∧ ∀ s ∈ Set.Icc (sEnd P j) (sStart P j),
        d ≤ ‖cArc P j s - q‖ := fun j => by
      have hc : ContinuousOn (fun s => ‖cArc P j s - q‖) (Set.Icc (sEnd P j) (sStart P j)) := by
        unfold cArc; fun_prop
      rcases isCompact_Icc.exists_isMinOn ⟨sEnd P j, le_rfl, (sEnd_lt_sStart P j).le⟩ hc with
        ⟨sm, hsm, hmin⟩
      refine ⟨‖cArc P j sm - q‖, norm_pos_iff.mpr (sub_ne_zero.mpr ?_), fun s hs => hmin hs⟩
      simpa using hq_not_side j (-sm) ⟨by linarith [hsm.2], by linarith [hsm.1]⟩
    choose d hd hdj using hj
    refine ⟨Finset.univ.inf' Finset.univ_nonempty d,
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => hd j,
      fun j s hs => le_trans (Finset.inf'_le d (Finset.mem_univ j)) (hdj j s hs)⟩
  rcases hsep_q with ⟨dq, hdq_pos, hdq_le⟩
  have hvalid_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsClosedLoop (pentLoop P us ε) (Metric.ball 0 r1 \ {q}) := by
    set εmax := min (r1 - rc) (min (dq / 2)
      (Finset.univ.inf' Finset.univ_nonempty fun j => min (2 * cR P j)
        (cR P j * Real.sin ((sStart P j - sEnd P j) / 4))))
    have hεmax : 0 < εmax := by
      refine lt_min (by linarith) (lt_min (by linarith)
        ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => lt_min
          (by linarith [cR_pos P j]) (mul_pos (cR_pos P j)
            (Real.sin_pos_of_pos_of_lt_pi
              (by linarith [sEnd_lt_sStart P j])
              (by have h1 := (abs_lt.mp (abs_sStart_lt P j)).2
                  have h2 := (abs_lt.mp (abs_sEnd_lt P j)).1
                  linarith [Real.pi_pos])))))
    -- Also require deltaJ j ε < minimal gap of (-sStart j :: us j ++ [-sEnd j]) / 2
    have hgap_pos : ∃ g0 : ℝ, 0 < g0 ∧ ∀ j : Fin 5,
        g0 ≤ (sStart P j - sEnd P j) / 3 ∧
        ∀ u ∈ us j, -sStart P j + 2 * g0 < u ∧ u < -sEnd P j - 2 * g0 := by
      have hj : ∀ j : Fin 5, ∃ g : ℝ, 0 < g ∧ g ≤ (sStart P j - sEnd P j) / 3 ∧
          ∀ u ∈ us j, -sStart P j + 2 * g < u ∧ u < -sEnd P j - 2 * g := fun j => by
        have hlist : ∀ l : List ℝ, (∀ u ∈ l, u ∈ Set.Ioo (-sStart P j) (-sEnd P j)) →
            ∃ g : ℝ, 0 < g ∧ ∀ u ∈ l, -sStart P j + 2 * g < u ∧ u < -sEnd P j - 2 * g := by
          intro l; induction l with
          | nil => intro _; exact ⟨1, one_pos, by simp⟩
          | cons u rest ih =>
              intro hl
              rcases ih (fun r hr => hl r (List.mem_cons_of_mem u hr)) with ⟨g1, hg1, hg1_u⟩
              have hu := hl u List.mem_cons_self
              set g2 := min g1 (min ((u - -sStart P j) / 3) ((-sEnd P j - u) / 3))
              refine ⟨g2, lt_min hg1 (lt_min (by linarith [hu.1]) (by linarith [hu.2])), ?_⟩
              intro r hr; rcases List.mem_cons.mp hr with hru | hrr
              · subst hru
                have a : g2 ≤ (r - -sStart P j) / 3 := le_trans (min_le_right _ _) (min_le_left _ _)
                have b : g2 ≤ (-sEnd P j - r) / 3 := le_trans (min_le_right _ _) (min_le_right _ _)
                exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
              · have a : g2 ≤ g1 := min_le_left _ _
                exact ⟨by linarith [(hg1_u r hrr).1], by linarith [(hg1_u r hrr).2]⟩
        rcases hlist (us j) (hus_mem j) with ⟨g1, hg1, hg1_u⟩
        refine ⟨min g1 ((sStart P j - sEnd P j) / 3),
          lt_min hg1 (by linarith [sEnd_lt_sStart P j]), min_le_right _ _,
          fun u hu => ⟨by linarith [(hg1_u u hu).1, min_le_left g1 ((sStart P j - sEnd P j) / 3)],
            by linarith [(hg1_u u hu).2, min_le_left g1 ((sStart P j - sEnd P j) / 3)]⟩⟩
      choose g hg hgle hgu using hj
      refine ⟨Finset.univ.inf' Finset.univ_nonempty g,
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => hg j, fun j => ?_⟩
      have hle : Finset.univ.inf' Finset.univ_nonempty g ≤ g j :=
        Finset.inf'_le g (Finset.mem_univ j)
      exact ⟨le_trans hle (hgle j), fun u hu =>
        ⟨by linarith [(hgu j u hu).1], by linarith [(hgu j u hu).2]⟩⟩
    rcases hgap_pos with ⟨g0, hg0, hg0_j⟩
    have hδ_all : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j : Fin 5, deltaJ P j ε < g0 := by
      rw [eventually_all]; exact fun j => (tendsto_order.mp (hδ_tend j)).2 g0 hg0
    filter_upwards [Ioo_mem_nhdsGT hεmax, hδ_all] with ε ⟨hε0, hεlt⟩ hδg
    have hε2R : ∀ j : Fin 5, ε ≤ 2 * cR P j := fun j =>
      le_trans hεlt.le (le_trans (le_trans (min_le_right _ _) (min_le_right _ _))
        (le_trans (Finset.inf'_le _ (Finset.mem_univ j)) (min_le_left _ _)))
    have hε_rc : ε < r1 - rc := lt_of_lt_of_le hεlt (min_le_left _ _)
    have hε_dq : ε < dq / 2 := lt_of_lt_of_le hεlt (le_trans (min_le_right _ _) (min_le_left _ _))
    have harc_mem : ∀ j : Fin 5, ∀ t ∈ Set.Icc (-sStart P j) (-sEnd P j),
        cArc P j (-t) ∈ Metric.ball (0 : ℂ) r1 \ {q} := fun j t ht => by
      have hs : -t ∈ Set.Icc (sEnd P j) (sStart P j) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hrc' : ‖cArc P j (-t)‖ ≤ rc := by
        simpa [Metric.mem_closedBall] using hcsub (cArc_mem_cPoly P j hs).1
      exact ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith,
        fun e => by have := hdq_le j (-t) hs; rw [Set.mem_singleton_iff.mp e, sub_self,
          norm_zero] at this; linarith⟩
    have hind_mem : ∀ j : Fin 5, ∀ s0 ∈ Set.Icc (sEnd P j) (sStart P j),
        ∀ e0 : ℂ, ‖e0‖ = 1 → ∀ α β : ℝ,
        (indentSeg (cArc P j s0) e0 ε α β).Valid (Metric.ball 0 r1 \ {q}) := by
      intro j s0 hs0 e0 he0 α β
      refine ⟨by dsimp [indentSeg]; fun_prop, fun t _ => ⟨hasDerivAt_indentSeg _ _ _ _ _ t, ?_⟩⟩
      set z := (indentSeg (cArc P j s0) e0 ε α β).γ t
      have hw0 : ‖cArc P j s0‖ ≤ rc := by
        simpa [Metric.mem_closedBall] using hcsub (cArc_mem_cPoly P j hs0).1
      have hdiff : ‖z - cArc P j s0‖ = ε := by
        simp only [z, indentSeg, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hε0, Complex.norm_exp_ofReal_mul_I, he0, mul_one]
      refine ⟨by rw [Metric.mem_ball, dist_zero_right]
                 have : ‖z‖ ≤ ‖cArc P j s0‖ + ‖z - cArc P j s0‖ := by
                   simpa using norm_add_le (cArc P j s0) (z - cArc P j s0)
                 linarith, fun e => ?_⟩
      have h1 := hdq_le j s0 hs0
      have h2 : ‖cArc P j s0 - q‖ ≤ ‖z - cArc P j s0‖ := by
        rw [Set.mem_singleton_iff.mp e, norm_sub_rev]
      linarith
    have hpiece_v : ∀ j : Fin 5, ∀ s ∈ sidePiece P us ε j,
        s.Valid (Metric.ball 0 r1 \ {q}) := by
      intro j s hs
      have hδ0 : 0 < deltaJ P j ε := mul_pos (by norm_num)
        (Real.arcsin_pos.mpr (div_pos hε0 (by linarith [cR_pos P j])))
      have hδlt := hδg j
      have hgj := hg0_j j
      have hchain_v : ∀ (cur : ℝ) (l : List ℝ),
          cur ∈ Set.Icc (-sStart P j) (-sEnd P j) →
          (∀ u ∈ l, -sStart P j + 2 * g0 < u ∧ u < -sEnd P j - 2 * g0) →
          ∀ r ∈ sideChain P j ε (deltaJ P j ε) cur l (-sEnd P j - deltaJ P j ε),
            r.Valid (Metric.ball 0 r1 \ {q}) := by
        intro cur l; induction l generalizing cur with
        | nil =>
            intro hcur _ r hr; simp only [sideChain, List.mem_singleton] at hr; subst hr
            refine ⟨by dsimp [arcSeg]; unfold cTan; fun_prop, fun t ht =>
              ⟨hasDerivAt_cArc_neg P j t, harc_mem j t ?_⟩⟩
            dsimp only [arcSeg] at ht
            rcases Set.mem_uIcc.mp ht with ⟨a, b⟩ | ⟨a, b⟩ <;>
              exact ⟨by linarith [hcur.1, hgj.1], by linarith [hcur.2]⟩
        | cons u rest ih =>
            intro hcur hl r hr
            have hu := hl u List.mem_cons_self
            rcases List.mem_cons.mp hr with rfl | hr1
            · refine ⟨by dsimp [arcSeg]; unfold cTan; fun_prop, fun t ht =>
                ⟨hasDerivAt_cArc_neg P j t, harc_mem j t ?_⟩⟩
              dsimp only [arcSeg] at ht
              rcases Set.mem_uIcc.mp ht with ⟨a, b⟩ | ⟨a, b⟩ <;>
                exact ⟨by linarith [hcur.1], by linarith [hcur.2, hu.2]⟩
            · rcases List.mem_cons.mp hr1 with rfl | hr2
              · exact hind_mem j (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
                  _ (norm_cTan P j _) _ _
              · exact ih (u + deltaJ P j ε) ⟨by linarith [hu.1], by linarith [hu.2]⟩
                  (fun x hx => hl x (List.mem_cons_of_mem u hx)) r hr2
      rcases List.mem_append.mp hs with hsc | hsv
      · exact hchain_v (-sStart P j + deltaJ P j ε) (us j)
          ⟨by linarith, by linarith [hgj.1]⟩ hgj.2 s hsc
      · simp only [List.mem_singleton] at hsv; subst hsv
        have hv := hind_mem (j + 1) (sStart P (j + 1))
          ⟨(sEnd_lt_sStart P (j + 1)).le, le_rfl⟩ (cTan P (j + 1) (sStart P (j + 1))) (norm_cTan P (j + 1) (sStart P (j + 1)))
          (Real.pi / 3 + deltaJ P j ε / 2) (-deltaJ P (j + 1) ε / 2)
        simpa only [vertSeg, cArc_sStart P (j + 1)] using hv
    refine ⟨fun s hs => ?_, pentLoop_telescope P us hε0.le hε2R⟩
    simp only [pentLoop, List.mem_append] at hs
    rcases hs with (((h0 | h1) | h2) | h3) | h4
    · exact hpiece_v 0 s h0
    · exact hpiece_v 1 s h1
    · exact hpiece_v 2 s h2
    · exact hpiece_v 3 s h3
    · exact hpiece_v 4 s h4
  filter_upwards [hvalid_ev, (tendsto_order.mp htot_tend).1 0 hsum_pos] with ε hcl hpos
  have heq_l : loopInt (pentLoop P us ε) h = loopInt (pentLoop P us ε) (fun z => (z - q)⁻¹) := by
    have h1 : loopInt (pentLoop P us ε) h =
        loopInt (pentLoop P us ε) (fun w => (w - q)⁻¹ + star q / (1 - star q * w)) :=
      loopInt_congr hcl.1 fun w ⟨hwb, hwq⟩ => hh_eq w
        (by change ‖w‖ < 1; rw [Metric.mem_ball, dist_zero_right] at hwb; linarith) hwq
    have hc1 : ContinuousOn (fun w : ℂ => (w - q)⁻¹) (Metric.ball 0 r1 \ {q}) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun _ hw => sub_ne_zero.mpr hw.2
    have hc2 : ContinuousOn (fun w : ℂ => star q / (1 - star q * w)) (Metric.ball 0 r1 \ {q}) :=
      hreg_ana.continuousOn.mono Set.sdiff_subset
    have h0 : loopInt (pentLoop P us ε) (fun w => star q / (1 - star q * w)) = 0 :=
      loopInt_analytic_ball ⟨fun s hs => ⟨(hcl.1 s hs).1,
        fun t ht => ⟨((hcl.1 s hs).2 t ht).1, ((hcl.1 s hs).2 t ht).2.1⟩⟩, hcl.2⟩ hreg_ana
    rw [h1, loopInt_add hcl.1 hc1 hc2, h0, add_zero]
  rwa [← heq_l]

lemma pentLoop_eventually_valid (P : Pentagon) {rc r' : ℝ} (hrc_r' : rc < r')
    (hcsub : cPoly P ⊆ Metric.closedBall 0 rc) (Z : Finset ℂ)
    (hcp_Z : ∀ i : Fin 5, cp P i ∈ Z)
    (us : Fin 5 → List ℝ) (hus_pw : ∀ j, List.Pairwise (· < ·) (us j))
    (hus_iff : ∀ j u, u ∈ us j ↔ u ∈ Set.Ioo (-sStart P j) (-sEnd P j) ∧ cArc P j (-u) ∈ Z)
    (hus_mem : ∀ j, ∀ u ∈ us j, u ∈ Set.Ioo (-sStart P j) (-sEnd P j))
    (hδ_tend : ∀ j : Fin 5, Tendsto (deltaJ P j) (𝓝[>] 0) (𝓝 0))
    (_hZbdry_class : ∀ q ∈ Z.filter (fun q => q ∈ cPoly P ∧ q ∉ cPolyInt P),
      (∃ i : Fin 5, q = cp P i) ∨ (∃ j : Fin 5, ∃ u ∈ us j, q = cArc P j (-u))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsClosedLoop (pentLoop P us ε)
      {w ∈ Metric.ball (0 : ℂ) r' | w ∉ Z ∧ (∀ k : Fin 5, 0 ≤ sideFn (cn P k) (cc P k) w) ∧
        ∀ q ∈ Z.filter (fun q => q ∈ cPoly P ∧ q ∉ cPolyInt P), ε ≤ ‖w - q‖} := by
  let Zbdry : Finset ℂ := Z.filter fun q => q ∈ cPoly P ∧ q ∉ cPolyInt P
  let Uset : ℝ → Set ℂ := fun ε =>
    {w ∈ Metric.ball (0 : ℂ) r' |
      w ∉ Z ∧ (∀ k : Fin 5, 0 ≤ sideFn (cn P k) (cc P k) w) ∧ ∀ q ∈ Zbdry, ε ≤ ‖w - q‖}
  have hcp_ord : ∀ i : Fin 5, cp P i ∈ Z ∧ True := fun i => ⟨hcp_Z i, trivial⟩
  -- Positive separation between: (1) distinct points of Z, (2) any q ∈ Zbdry and non-incident sides,
  -- (3) any open-side zero q and the 4 non-incident half-planes, (4) any vertex cp i and the 3 non-incident half-planes!
  have hZ_sep : ∃ dZ : ℝ, 0 < dZ ∧ ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → 3 * dZ ≤ ‖p - q‖ := by
    let pairs := (Z ×ˢ Z).filter fun pq => pq.1 ≠ pq.2
    by_cases hne : pairs.Nonempty
    · let dm := pairs.inf' hne fun pq => ‖pq.1 - pq.2‖
      have hdm : 0 < dm := (Finset.lt_inf'_iff hne).mpr fun pq hpq =>
        norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hpq).2)
      refine ⟨dm / 3, by linarith, fun p hp q hq hpq => ?_⟩
      have hmp : (p, q) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩
      have : dm ≤ ‖p - q‖ := Finset.inf'_le (fun x : ℂ × ℂ => ‖x.1 - x.2‖) hmp
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, fun p hp q hq hpq => ?_⟩
      have hmp : (p, q) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩
      rw [hne] at hmp; exact absurd hmp (Finset.notMem_empty _)
  rcases hZ_sep with ⟨dZ, hdZ, hdZ_le⟩
  -- Non-incident side separation: for any q ∈ Z and j : Fin 5, if sideFn (cn j) (cc j) q > 0,
  -- then ‖cArc j s - q‖ ≥ dS for all s ∈ [sEnd j, sStart j]!
  have hS_sep : ∃ dS : ℝ, 0 < dS ∧ ∀ q ∈ Z, ∀ j : Fin 5,
      0 < sideFn (cn P j) (cc P j) q →
      (∀ s ∈ Set.Icc (sEnd P j) (sStart P j), dS ≤ ‖cArc P j s - q‖) ∧
      (∀ w : ℂ, ‖w - q‖ ≤ dS → 0 ≤ sideFn (cn P j) (cc P j) w) := by
    let pairs := (Z ×ˢ (Finset.univ : Finset (Fin 5))).filter fun qj =>
      0 < sideFn (cn P qj.2) (cc P qj.2) qj.1
    have hp_ex : ∀ qj : ℂ × Fin 5, 0 < sideFn (cn P qj.2) (cc P qj.2) qj.1 →
        ∃ d : ℝ, 0 < d ∧
          (∀ s ∈ Set.Icc (sEnd P qj.2) (sStart P qj.2), d ≤ ‖cArc P qj.2 s - qj.1‖) ∧
          (∀ w : ℂ, ‖w - qj.1‖ ≤ d → 0 ≤ sideFn (cn P qj.2) (cc P qj.2) w) := by
      intro ⟨q, j⟩ hpos
      have hc1 : ContinuousOn (fun s => ‖cArc P j s - q‖) (Set.Icc (sEnd P j) (sStart P j)) := by
        unfold cArc; fun_prop
      rcases isCompact_Icc.exists_isMinOn ⟨sEnd P j, le_rfl, (sEnd_lt_sStart P j).le⟩ hc1 with
        ⟨sm, _, hmin⟩
      have hd1 : 0 < ‖cArc P j sm - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => by
        have := sideFn_cArc P j sm; rw [e] at this; linarith)
      have hc2 : Continuous (sideFn (cn P j) (cc P j)) := by
        unfold sideFn rdot; fun_prop
      rcases Metric.eventually_nhds_iff.mp (hc2.continuousAt (Ioi_mem_nhds hpos)) with
        ⟨d2, hd2, hball⟩
      refine ⟨min ‖cArc P j sm - q‖ (d2 / 2), lt_min hd1 (by linarith),
        fun s hs => le_trans (min_le_left _ _) (hmin hs),
        fun w hw => (Set.mem_Ioi.mp (hball (by
          rw [dist_eq_norm]; exact lt_of_le_of_lt hw
            (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hd2))))).le⟩
    by_cases hne : pairs.Nonempty
    · choose df hdf hdf1 hdf2 using fun qj (h : qj ∈ pairs) =>
        hp_ex qj (Finset.mem_filter.mp h).2
      let dm := pairs.inf' hne fun qj => if h : qj ∈ pairs then df qj h else 1
      have hdm : 0 < dm := (Finset.lt_inf'_iff hne).mpr fun qj hqj => by
        simp only [dif_pos hqj]; exact hdf qj hqj
      refine ⟨dm, hdm, fun q hq j hj => ?_⟩
      have hm : (q, j) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq, Finset.mem_univ j⟩, hj⟩
      have hle : dm ≤ df (q, j) hm := by
        simpa only [dif_pos hm] using
          Finset.inf'_le (fun qj => if h : qj ∈ pairs then df qj h else 1) hm
      exact ⟨fun s hs => le_trans hle (hdf1 (q, j) hm s hs),
        fun w hw => hdf2 (q, j) hm w (le_trans hw hle)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, fun q hq j hj => ?_⟩
      have hmp : (q, j) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq, Finset.mem_univ j⟩, hj⟩
      rw [hne] at hmp; exact absurd hmp (Finset.notMem_empty _)
  rcases hS_sep with ⟨dS, hdS, hdS_j⟩
  -- Filter small ε > 0:
  have hδ_small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j : Fin 5,
      deltaJ P j ε < Real.pi / 6 ∧
      (∀ a : ℝ, a = -sStart P j ∨ a ∈ us j →
        ∀ b : ℝ, b = -sEnd P j ∨ b ∈ us j → a < b → 3 * deltaJ P j ε < b - a) := by
    rw [eventually_all]; intro j
    -- Finite set of gaps on side j
    let pts : Finset ℝ := insert (-sStart P j) (insert (-sEnd P j) (us j).toFinset)
    let gpairs := (pts ×ˢ pts).filter fun ab => ab.1 < ab.2
    have hgne : gpairs.Nonempty := ⟨(-sStart P j, -sEnd P j), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩,
        neg_lt_neg (sEnd_lt_sStart P j)⟩⟩
    let gmin := gpairs.inf' hgne fun ab => ab.2 - ab.1
    have hgmin : 0 < gmin := (Finset.lt_inf'_iff hgne).mpr fun ab hab =>
      sub_pos.mpr (Finset.mem_filter.mp hab).2
    filter_upwards [(tendsto_order.mp (hδ_tend j)).2 (min (Real.pi / 6) (gmin / 3))
      (lt_min (by linarith [Real.pi_pos]) (by linarith))] with ε hlt
    refine ⟨lt_of_lt_of_le hlt (min_le_left _ _), fun a ha b hb hab => ?_⟩
    have ha' : a ∈ pts := by
      rcases ha with rfl | h
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h))
    have hb' : b ∈ pts := by
      rcases hb with rfl | h
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h))
    have hmp : (a, b) ∈ gpairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha', hb'⟩, hab⟩
    have : gmin ≤ b - a := Finset.inf'_le (fun x : ℝ × ℝ => x.2 - x.1) hmp
    linarith [min_le_right (Real.pi / 6) (gmin / 3)]
  set εtop := min (r' - rc) (min dZ (min dS
    (Finset.univ.inf' Finset.univ_nonempty fun j => cR P j)))
  have hεtop : 0 < εtop := lt_min (by linarith) (lt_min hdZ (lt_min hdS
    ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => cR_pos P j)))
  filter_upwards [Ioo_mem_nhdsGT hεtop, hδ_small] with ε ⟨hε0, hεlt⟩ hδs
  have hε_rc : ε < r' - rc := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hε_dZ : ε < dZ := lt_of_lt_of_le hεlt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_dS : ε < dS := lt_of_lt_of_le hεlt
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε_R : ∀ j : Fin 5, ε < cR P j := fun j => lt_of_lt_of_le hεlt
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ j)))))
  have hε_2R : ∀ j : Fin 5, ε ≤ 2 * cR P j := fun j => by linarith [hε_R j, cR_pos P j]
  have hδ_pos : ∀ j : Fin 5, 0 < deltaJ P j ε := fun j => mul_pos (by norm_num)
    (Real.arcsin_pos.mpr (div_pos hε0 (by linarith [cR_pos P j])))
  -- Helper 1: any indentation point z at q₀ ∈ Z with ‖z - q₀‖ = ε lies in ball 0 r', ∉ Z, and ∀ q ∈ Zbdry, ε ≤ ‖z - q‖!
  have hind_common : ∀ q₀ ∈ Z, q₀ ∈ cPoly P → ∀ z : ℂ, ‖z - q₀‖ = ε →
      z ∈ Metric.ball (0 : ℂ) r' ∧ z ∉ Z ∧ ∀ q ∈ Zbdry, ε ≤ ‖z - q‖ := by
    intro q₀ hq₀Z hq₀P z hzn
    have hq₀_rc : ‖q₀‖ ≤ rc := by simpa [Metric.mem_closedBall] using hcsub hq₀P
    have hzb : z ∈ Metric.ball (0 : ℂ) r' := by
      rw [Metric.mem_ball, dist_zero_right]
      have : ‖z‖ ≤ ‖q₀‖ + ‖z - q₀‖ := by simpa using norm_add_le q₀ (z - q₀)
      linarith
    have hzZ : z ∉ Z := fun hm => by
      by_cases he : z = q₀
      · rw [he, sub_self, norm_zero] at hzn; linarith
      · have := hdZ_le z hm q₀ hq₀Z he; linarith
    have hsep : ∀ q ∈ Zbdry, ε ≤ ‖z - q‖ := fun q hq => by
      by_cases he : q = q₀
      · rw [he, hzn]
      · have hqZ : q ∈ Z := (Finset.mem_filter.mp hq).1
        have h1 := hdZ_le q₀ hq₀Z q hqZ (Ne.symm he)
        have h2 : ‖q₀ - q‖ ≤ ‖z - q₀‖ + ‖z - q‖ := by
          have := norm_sub_le (q₀ - z) (q - z)
          rw [norm_sub_rev q₀, norm_sub_rev q] at this; simpa using this
        linarith
    exact ⟨hzb, hzZ, hsep⟩
  -- Helper 2: open-side semicircle at u ∈ us j is valid in Uset ε!
  have hsemi_v : ∀ j : Fin 5, ∀ u ∈ us j,
      (indentSeg (cArc P j (-u)) (cTan P j (-u)) ε
        (Real.pi + deltaJ P j ε / 2) (-deltaJ P j ε / 2)).Valid (Uset ε) := by
    intro j u hu
    set δ := deltaJ P j ε
    have hu_m := (hus_iff j u).mp hu
    have hsu : -u ∈ Set.Ioo (sEnd P j) (sStart P j) := ⟨by linarith [hu_m.1.2], by linarith [hu_m.1.1]⟩
    have hqP := cArc_mem_cPoly P j ⟨hsu.1.le, hsu.2.le⟩
    refine ⟨by dsimp [indentSeg]; fun_prop, fun t ht => ⟨hasDerivAt_indentSeg _ _ _ _ _ t, ?_⟩⟩
    dsimp only [vertSeg, indentSeg] at ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    set θ := (Real.pi + δ / 2) + t * (-δ / 2 - (Real.pi + δ / 2))
    set z := cArc P j (-u) + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * cTan P j (-u)
    have hzn : ‖z - cArc P j (-u)‖ = ε := by
      simp only [z, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hε0, Complex.norm_exp_ofReal_mul_I, norm_cTan, mul_one]
    rcases hind_common _ hu_m.2 hqP.1 z hzn with ⟨hzb, hzZ, hzsep⟩
    refine ⟨hzb, hzZ, fun k => ?_, hzsep⟩
    by_cases hkj : k = j
    · subst hkj
      change 0 ≤ sideFn (cn P k) (cc P k) z
      rw [sideFn_indent P k (-u) ε θ]
      have hδ6 : δ < Real.pi / 6 := (hδs k).1
      have hδ0 := hδ_pos k
      have hθ_lo : -δ / 2 ≤ θ := by
        have : 0 ≤ (1 - t) * (Real.pi + δ) := mul_nonneg (by linarith [ht.2]) (by linarith [Real.pi_pos])
        simp only [θ]; linarith
      have hθ_hi : θ ≤ Real.pi + δ / 2 := by
        have : 0 ≤ t * (Real.pi + δ) := mul_nonneg ht.1 (by linarith [Real.pi_pos])
        simp only [θ]; linarith
      have hsin_ge : -Real.sin (δ / 2) ≤ Real.sin θ := by
        by_cases h1 : θ ≤ Real.pi / 2
        · have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h1 hθ_lo
          rwa [neg_div, Real.sin_neg] at this
        · have h2 : Real.pi - θ ≤ Real.pi / 2 := by linarith
          have h3 : -δ / 2 ≤ Real.pi - θ := by linarith
          have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h2 h3
          rwa [neg_div, Real.sin_neg, Real.sin_pi_sub] at this
      have h2R : 0 ≤ 2 * cR P k * Real.sin θ + ε := by
        have hs := sin_deltaJ_half P k hε0.le (hε_2R k)
        nlinarith [cR_pos P k]
      exact mul_nonneg (mul_nonneg (by linarith [cc_neg P k]) hε0.le) h2R
    · exact (hdS_j _ hu_m.2 k (hqP.2 hsu k hkj)).2 z (by linarith)
  -- Helper 3: vertex indentation at cp P i is valid in Uset ε!
  have hvert_v : ∀ j : Fin 5,
      (vertSeg P (j + 1) ε (deltaJ P j ε) (deltaJ P (j + 1) ε)).Valid (Uset ε) := by
    intro j
    set i := j + 1
    set δ1 := deltaJ P j ε; set δ2 := deltaJ P i ε
    refine ⟨by dsimp [vertSeg, indentSeg]; fun_prop,
      fun t ht => ⟨hasDerivAt_indentSeg _ _ _ _ _ t, ?_⟩⟩
    dsimp only [vertSeg, indentSeg] at ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    set θ := (Real.pi / 3 + δ1 / 2) + t * (-δ2 / 2 - (Real.pi / 3 + δ1 / 2))
    set z := cp P i + (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * cTan P i (sStart P i)
    have hzn : ‖z - cp P i‖ = ε := by
      simp only [z, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hε0, Complex.norm_exp_ofReal_mul_I, norm_cTan, mul_one]
    rcases hind_common _ (hcp_ord i).1 (cp_mem_cPoly P i) z hzn with ⟨hzb, hzZ, hzsep⟩
    have hδ10 := hδ_pos j; have hδ20 := hδ_pos i
    have hδ16 := (hδs j).1; have hδ26 := (hδs i).1
    have hθ_lo : -δ2 / 2 ≤ θ := by
      have : 0 ≤ (1 - t) * (Real.pi / 3 + (δ1 + δ2) / 2) :=
        mul_nonneg (by linarith [ht.2]) (by linarith [Real.pi_pos])
      simp only [θ]; linarith
    have hθ_hi : θ ≤ Real.pi / 3 + δ1 / 2 := by
      have : 0 ≤ t * (Real.pi / 3 + (δ1 + δ2) / 2) :=
        mul_nonneg ht.1 (by linarith [Real.pi_pos])
      simp only [θ]; linarith
    refine ⟨hzb, hzZ, fun k => ?_, hzsep⟩
    by_cases hki : k = i
    · rw [hki]
      have hz' : z = cArc P i (sStart P i) +
          (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * cTan P i (sStart P i) := by
        simp [z, cArc_sStart]
      change 0 ≤ sideFn (cn P i) (cc P i) z
      rw [hz', sideFn_indent P i (sStart P i) ε θ]
      have hsin_ge : -Real.sin (δ2 / 2) ≤ Real.sin θ := by
        have := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hθ_lo
        rwa [neg_div, Real.sin_neg] at this
      have h2R : 2 * cR P i * Real.sin (δ2 / 2) = ε := sin_deltaJ_half P i hε0.le (hε_2R i)
      exact mul_nonneg (mul_nonneg (by linarith [cc_neg P i]) hε0.le)
        (by nlinarith [cR_pos P i])
    · by_cases hkj : k = j
      · subst hkj
        -- Rewrite z around cArc k (sEnd k) = cp i with angle π + (θ - π/3)!
        have hv : cTan P i (sStart P i) =
            Complex.exp (((Real.pi - Real.pi / 3 : ℝ) : ℂ) * Complex.I) *
              cTan P k (sEnd P k) := by
          have := cTan_vertex_eq P i
          rw [show i - 1 = k by simp [i]] at this
          rw [this, tau]; congr 2; push_cast; ring
        have hz' : z = cArc P k (sEnd P k) +
            (ε : ℂ) * Complex.exp (((Real.pi + (θ - Real.pi / 3) : ℝ) : ℂ) * Complex.I) *
              cTan P k (sEnd P k) := by
          simp only [z, show cp P i = cArc P k (sEnd P k) from (cArc_sEnd P k).symm]
          rw [hv, ← mul_assoc, mul_assoc (ε : ℂ), ← Complex.exp_add]; congr 3; push_cast; ring
        change 0 ≤ sideFn (cn P k) (cc P k) z
        rw [hz', sideFn_indent P k (sEnd P k) ε (Real.pi + (θ - Real.pi / 3))]
        have hsin_eq : Real.sin (Real.pi + (θ - Real.pi / 3)) = Real.sin (Real.pi / 3 - θ) := by
          rw [add_comm, Real.sin_add_pi, ← Real.sin_neg]; congr 1; ring
        rw [hsin_eq]
        have hsin_ge : -Real.sin (δ1 / 2) ≤ Real.sin (Real.pi / 3 - θ) := by
          have := Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
            (show -δ1 / 2 ≤ Real.pi / 3 - θ by linarith)
          rwa [neg_div, Real.sin_neg] at this
        have hs := sin_deltaJ_half P k hε0.le (hε_2R k)
        exact mul_nonneg (mul_nonneg (by linarith [cc_neg P k]) hε0.le)
          (by nlinarith [cR_pos P k])
      · exact (hdS_j _ (hcp_ord i).1 k
          (cp_sideFn_other P i k hki (by simpa [i] using hkj))).2 z (by linarith)
  -- Helper 4: trimmed arc segment [a + δ, b - δ] on side j (no zeros in (a, b)) is valid in Uset ε!
  have harc_v : ∀ j : Fin 5, ∀ a b : ℝ,
      (a = -sStart P j ∨ a ∈ us j) → (b = -sEnd P j ∨ b ∈ us j) → a < b →
      (∀ r ∈ Set.Ioo a b, cArc P j (-r) ∉ Z) →
      (arcSeg P j (a + deltaJ P j ε) (b - deltaJ P j ε)).Valid (Uset ε) := by
    intro j a b ha hb hab hnoZ
    set δ := deltaJ P j ε
    have hδ0 := hδ_pos j
    have hgap := (hδs j).2 a ha b hb hab
    have ha_ge : -sStart P j ≤ a := by
      rcases ha with rfl | h
      · exact le_rfl
      · exact (hus_mem j a h).1.le
    have hb_le : b ≤ -sEnd P j := by
      rcases hb with rfl | h
      · exact le_rfl
      · exact (hus_mem j b h).2.le
    refine ⟨by dsimp [arcSeg]; unfold cTan; fun_prop,
      fun t ht => ⟨hasDerivAt_cArc_neg P j t, ?_⟩⟩
    dsimp only [arcSeg] at ht ⊢
    rw [Set.uIcc_of_le (by linarith)] at ht
    have hst : -t ∈ Set.Ioo (sEnd P j) (sStart P j) :=
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hcp_t := (cArc_mem_cPoly P j ⟨hst.1.le, hst.2.le⟩).1
    have hzb : cArc P j (-t) ∈ Metric.ball (0 : ℂ) r' :=
      Metric.closedBall_subset_ball hrc_r' (hcsub hcp_t)
    refine ⟨hzb, hnoZ t ⟨by linarith [ht.1], by linarith [ht.2]⟩, hcp_t.2, fun q hq => ?_⟩
    have hqZ : q ∈ Z := (Finset.mem_filter.mp hq).1
    by_cases hfn_pos : 0 < sideFn (cn P j) (cc P j) q
    · exact le_trans hε_dS.le ((hdS_j q hqZ j hfn_pos).1 (-t) ⟨hst.1.le, hst.2.le⟩)
    · -- q lies on side j: so q = cArc j (-u₀) with u₀ = -sStart j, u₀ = -sEnd j, or u₀ ∈ us j!
      have hfn0 : sideFn (cn P j) (cc P j) q = 0 :=
        le_antisymm (not_lt.mp hfn_pos) ((Finset.mem_filter.mp hq).2.1.2 j)
      have hqd : q ∈ disk := (Finset.mem_filter.mp hq).2.1.1
      set u₀ : ℝ := -circleAngle P j q
      have hq_arc : q = cArc P j (-u₀) := by
        simpa [u₀] using ((cArc_circleAngle P j hqd hfn0).1).symm
      have hu₀_abs := abs_lt.mp (cArc_circleAngle P j hqd hfn0).2.1
      have hnot_in : ¬ (a < u₀ ∧ u₀ < b) := fun hin => hnoZ u₀ hin (hq_arc ▸ hqZ)
      have hdiff_ge : δ / 2 ≤ |(-u₀ - -t) / 2| := by
        rcases not_and_or.mp hnot_in with h1 | h2
        · rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
        · rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]
      have hdiff_lt : |(-u₀ - -t) / 2| < Real.pi / 2 := by
        rw [abs_lt]; constructor <;>
          linarith [hst.1, hst.2, (abs_lt.mp (abs_sStart_lt P j)).2,
            (abs_lt.mp (abs_sEnd_lt P j)).1]
      rw [hq_arc, norm_cArc_sub, ← sin_deltaJ_half P j hε0.le (hε_2R j)]
      have hsin_le : Real.sin (δ / 2) ≤ |Real.sin ((-u₀ - -t) / 2)| := by
        have hsin_abs : |Real.sin ((-u₀ - -t) / 2)| = Real.sin |(-u₀ - -t) / 2| := by
          rcases le_or_gt 0 ((-u₀ - -t) / 2) with hnn | hng
          · rw [abs_of_nonneg hnn] at hdiff_lt ⊢
            exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [Real.pi_pos]))
          · rw [abs_of_neg hng] at hdiff_lt ⊢
            have hsn : Real.sin ((-u₀ - -t) / 2) = -Real.sin (-((-u₀ - -t) / 2)) := by
              rw [Real.sin_neg]; ring
            rw [hsn, abs_neg]
            exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))
        rw [hsin_abs]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [(hδs j).1, Real.pi_pos]) hdiff_lt.le hdiff_ge
      nlinarith [cR_pos P j]
  -- Assemble validity across sideChain, sidePiece, pentLoop!
  have hpiece_v : ∀ j : Fin 5, ∀ s ∈ sidePiece P us ε j, s.Valid (Uset ε) := by
    intro j
    have hrec : ∀ (l : List ℝ) (a : ℝ),
        (a = -sStart P j ∨ a ∈ us j) → a < -sEnd P j →
        List.Pairwise (· < ·) l → (∀ u ∈ l, u ∈ us j) →
        (∀ u : ℝ, u ∈ l ↔ u ∈ Set.Ioo a (-sEnd P j) ∧ cArc P j (-u) ∈ Z) →
        ∀ s ∈ sideChain P j ε (deltaJ P j ε) (a + deltaJ P j ε) l (-sEnd P j - deltaJ P j ε),
          s.Valid (Uset ε) := by
      intro l; induction l with
      | nil =>
          intro a ha hab _ _ hiff s hs
          simp only [sideChain, List.mem_singleton] at hs; subst hs
          exact harc_v j a (-sEnd P j) ha (Or.inl rfl) hab fun r hr hZ' =>
            by simpa using (hiff r).mpr ⟨hr, hZ'⟩
      | cons u rest ih =>
          intro a ha _ hpw hsub hiff s hs
          have hu_us : u ∈ us j := hsub u List.mem_cons_self
          have hu_ab := ((hiff u).mp List.mem_cons_self).1
          rcases List.mem_cons.mp hs with rfl | hs1
          · exact harc_v j a u ha (Or.inr hu_us) hu_ab.1 fun r hr hZ' => by
              rcases List.mem_cons.mp ((hiff r).mpr ⟨⟨hr.1, lt_trans hr.2 hu_ab.2⟩, hZ'⟩) with
                rfl | hrr
              · exact hr.2.false
              · linarith [List.rel_of_pairwise_cons hpw hrr, hr.2]
          · rcases List.mem_cons.mp hs1 with rfl | hs2
            · exact hsemi_v j u hu_us
            · exact ih u (Or.inr hu_us) hu_ab.2 (List.Pairwise.of_cons hpw)
                (fun x hx => hsub x (List.mem_cons_of_mem u hx))
                (fun r => ⟨fun hr => ⟨⟨List.rel_of_pairwise_cons hpw hr,
                    ((hiff r).mp (List.mem_cons_of_mem u hr)).1.2⟩,
                    ((hiff r).mp (List.mem_cons_of_mem u hr)).2⟩,
                  fun ⟨hr1, hr2⟩ => (List.mem_cons.mp
                    ((hiff r).mpr ⟨⟨lt_trans hu_ab.1 hr1.1, hr1.2⟩, hr2⟩)).resolve_left
                    hr1.1.ne'⟩) s hs2
    intro s hs
    rcases List.mem_append.mp hs with hsc | hsv
    · exact hrec (us j) (-sStart P j) (Or.inl rfl) (neg_lt_neg (sEnd_lt_sStart P j))
        (hus_pw j) (fun _ h => h) (hus_iff j) s hsc
    · simp only [List.mem_singleton] at hsv; subst hsv; exact hvert_v j
  refine ⟨fun s hs => ?_, pentLoop_telescope P us hε0.le hε_2R⟩
  simp only [pentLoop, List.mem_append] at hs
  rcases hs with (((h0 | h1) | h2) | h3) | h4
  · exact hpiece_v 0 s h0
  · exact hpiece_v 1 s h1
  · exact hpiece_v 2 s h2
  · exact hpiece_v 3 s h3
  · exact hpiece_v 4 s h4

/-- Every homogeneous solution `IsSolution P 0 f` vanishes identically on `disk`. -/
theorem homogeneous_eq_zero (P : Pentagon) (f : Tuple) (hf : IsSolution P 0 f) :
    ∀ k : Fin 5, ∀ z ∈ disk, f k z = 0 := by
  by_contra hne'; push Not at hne'
  rcases cWron_props hf hne' with ⟨hW, hWne, hWrefl, hWvert⟩
  rcases cPoly_subset_closedBall P with ⟨rc, hrc0, hrc1, hcsub⟩
  set r' : ℝ := (rc + 1) / 2
  have hr'0 : 0 < r' := by simp only [r']; linarith
  have hr'1 : r' < 1 := by simp only [r']; linarith
  have hrc_r' : rc < r' := by simp only [r']; linarith
  rcases factor_zeros_ball hW hWne hr'0 hr'1 with ⟨Z, ord, H, hZ, hH, hHn, hfac⟩
  have hZ_iff : ∀ z ∈ Metric.ball (0 : ℂ) r', cWron P f z = 0 ↔ z ∈ Z := by
    intro z hz
    have hzd : z ∈ disk := by
      change ‖z‖ < 1; rw [Metric.mem_ball, dist_zero_right] at hz; linarith
    rw [hfac z hzd, mul_eq_zero]
    constructor
    · intro h
      rcases Finset.prod_eq_zero_iff.mp (h.resolve_right (hHn z hz)) with ⟨q, hq, hzq⟩
      rwa [sub_eq_zero.mp (eq_zero_of_pow_eq_zero hzq)]
    · intro hzZ; left
      exact Finset.prod_eq_zero hzZ (by rw [sub_self]; exact zero_pow (Nat.ne_zero_of_lt (hZ z hzZ).2))
  have hcp_ball : ∀ i : Fin 5, cp P i ∈ Metric.ball (0 : ℂ) r' := fun i =>
    Metric.closedBall_subset_ball hrc_r' (hcsub (cp_mem_cPoly P i))
  have hcp_ord : ∀ i : Fin 5, cp P i ∈ Z ∧ 6 ≤ ord (cp P i) := fun i => by
    rcases hWvert i with ⟨V, hV, hVeq⟩
    exact ord_ge_six_of_order6 (hcp_ball i) hr'1 hH (hHn _ (hcp_ball i)) hfac hV hVeq
  -- Sorted list of open-side zero parameters us j ⊆ Ioo (-sStart j) (-sEnd j) for each side j
  have hex_us : ∀ j : Fin 5, ∃ l : List ℝ,
      List.Pairwise (· < ·) l ∧
      (∀ u : ℝ, u ∈ l ↔ u ∈ Set.Ioo (-sStart P j) (-sEnd P j) ∧ cArc P j (-u) ∈ Z) := by
    intro j
    let S : Set ℝ := {u ∈ Set.Ioo (-sStart P j) (-sEnd P j) | cArc P j (-u) ∈ Z}
    have hinj : Set.InjOn (fun u : ℝ => cArc P j (-u)) (Set.Ioo (-sStart P j) (-sEnd P j)) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have h1 := abs_lt.mp (abs_sStart_lt P j); have h2 := abs_lt.mp (abs_sEnd_lt P j)
      have hn := norm_cArc_sub P j (-u₁) (-u₂)
      dsimp only at heq; rw [heq, sub_self, norm_zero] at hn
      have hsin0 : Real.sin ((-u₂ - -u₁) / 2) = 0 :=
        abs_eq_zero.mp ((mul_eq_zero.mp hn.symm).resolve_left (by linarith [cR_pos P j]))
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsp : 0 < Real.sin ((u₂ - u₁) / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith)
            (by linarith [h1.1, h1.2, h2.1, h2.2, hu₁.1, hu₁.2, hu₂.1, hu₂.2, Real.pi_pos])
        rw [show (-u₂ - -u₁) / 2 = -((u₂ - u₁) / 2) by ring, Real.sin_neg] at hsin0
        linarith
      · have hsp : 0 < Real.sin ((-u₂ - -u₁) / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith)
            (by linarith [h1.1, h1.2, h2.1, h2.2, hu₁.1, hu₁.2, hu₂.1, hu₂.2, Real.pi_pos])
        linarith
    have hSfin : S.Finite :=
      Set.Finite.of_injOn (f := fun u : ℝ => cArc P j (-u)) (fun _ h => h.2)
        (hinj.mono fun _ h => h.1) Z.finite_toSet
    have hpw_lt : List.Pairwise (· < ·) (hSfin.toFinset.sort (· ≤ ·)) :=
      ((hSfin.toFinset.pairwise_sort (· ≤ ·)).and (hSfin.toFinset.sort_nodup (· ≤ ·))).imp
        fun h => lt_of_le_of_ne h.1 h.2
    refine ⟨hSfin.toFinset.sort (· ≤ ·), hpw_lt, fun u => ?_⟩
    simp [Finset.mem_sort, Set.Finite.mem_toFinset, S]
  choose us hus_pw hus_iff using hex_us
  have hus_mem : ∀ j, ∀ u ∈ us j, u ∈ Set.Ioo (-sStart P j) (-sEnd P j) :=
    fun j u hu => ((hus_iff j u).mp hu).1
  have hδ_tend : ∀ j : Fin 5, Tendsto (deltaJ P j) (𝓝[>] 0) (𝓝 0) := fun j => by
    have hc : Continuous (deltaJ P j) := by unfold deltaJ; fun_prop
    have ht : Tendsto (deltaJ P j) (𝓝 0) (𝓝 (deltaJ P j 0)) := hc.continuousAt.tendsto
    rw [show deltaJ P j 0 = 0 by simp [deltaJ]] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  -- PART A: Upper bound — as ε → 0⁺, (loopInt (pentLoop P us ε) (W'/W)).im → L_lim ≤ -2π < 0!
  let sideLim : Fin 5 → ℝ := fun j =>
    6 * (sStart P j - sEnd P j) -
      ((us j).map fun u => (ord (cArc P j (-u)) : ℝ) * Real.pi).sum -
      (ord (cp P (j + 1)) : ℝ) * (Real.pi / 3)
  have hpiece_lim : ∀ j : Fin 5,
      Tendsto (fun ε => (loopInt (sidePiece P us ε j)
        (fun z => deriv (cWron P f) z / cWron P f z)).im) (𝓝[>] 0) (𝓝 (sideLim j)) := by
    intro j
    have hrec : ∀ (l : List ℝ) (a : ℝ),
        a ∈ Set.Icc (-sStart P j) (-sEnd P j) → a < -sEnd P j →
        List.Pairwise (· < ·) l →
        (∀ u : ℝ, u ∈ l ↔ u ∈ Set.Ioo a (-sEnd P j) ∧ cArc P j (-u) ∈ Z) →
        Tendsto (fun ε => (loopInt (sideChain P j ε (deltaJ P j ε)
          (a + deltaJ P j ε) l (-sEnd P j - deltaJ P j ε))
          (fun z => deriv (cWron P f) z / cWron P f z)).im) (𝓝[>] 0)
          (𝓝 (6 * (-sEnd P j - a) -
            (l.map fun u => (ord (cArc P j (-u)) : ℝ) * Real.pi).sum)) := by
      intro l; induction l with
      | nil =>
          intro a ha hab _ hiff
          have ht : Tendsto (fun ε => 6 * ((-sEnd P j - deltaJ P j ε) - (a + deltaJ P j ε)))
              (𝓝[>] 0) (𝓝 (6 * (-sEnd P j - a) - 0)) := by
            have h0 := (((tendsto_const_nhds (x := -sEnd P j)).sub (hδ_tend j)).sub
              ((tendsto_const_nhds (x := a)).add (hδ_tend j))).const_mul (6 : ℝ)
            simpa only [sub_zero, add_zero] using h0
          refine (by simpa using ht : Tendsto _ _ _).congr' ?_
          filter_upwards [self_mem_nhdsWithin,
            (tendsto_order.mp (hδ_tend j)).2 ((-sEnd P j - a) / 3) (by linarith)] with ε hε hδlt
          have hδ0 : 0 < deltaJ P j ε := mul_pos (by norm_num)
            (Real.arcsin_pos.mpr (div_pos (Set.mem_Ioi.mp hε) (by linarith [cR_pos P j])))
          simp only [sideChain, loopInt, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero]
          refine (segInt_arcSeg_im P j hW (hWrefl j) (by linarith) fun u hu => ?_).symm
          have hsu : -u ∈ Set.Icc (sEnd P j) (sStart P j) :=
            ⟨by linarith [hu.2], by linarith [hu.1, ha.1]⟩
          have hcp_u := (cArc_mem_cPoly P j hsu).1
          have hbu : cArc P j (-u) ∈ Metric.ball (0 : ℂ) r' :=
            Metric.closedBall_subset_ball hrc_r' (hcsub hcp_u)
          refine ⟨hcp_u.1, fun h0 => ?_⟩
          have hm : u ∈ ([] : List ℝ) :=
            (hiff u).mpr ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, (hZ_iff _ hbu).mp h0⟩
          simp at hm
      | cons u rest ih =>
          intro a ha _ hpw hiff
          have hu : u ∈ Set.Ioo a (-sEnd P j) ∧ cArc P j (-u) ∈ Z :=
            (hiff u).mp List.mem_cons_self
          have hu_Icc : u ∈ Set.Icc (-sStart P j) (-sEnd P j) :=
            ⟨le_trans ha.1 hu.1.1.le, hu.1.2.le⟩
          have ht1_base : Tendsto (fun ε => 6 * ((u - deltaJ P j ε) - (a + deltaJ P j ε)))
              (𝓝[>] 0) (𝓝 (6 * (u - a))) := by
            have h0 := (((tendsto_const_nhds (x := u)).sub (hδ_tend j)).sub
              ((tendsto_const_nhds (x := a)).add (hδ_tend j))).const_mul (6 : ℝ)
            simpa only [sub_zero, add_zero] using h0
          have ht1 : Tendsto (fun ε => (segInt (arcSeg P j (a + deltaJ P j ε) (u - deltaJ P j ε))
              (fun z => deriv (cWron P f) z / cWron P f z)).im) (𝓝[>] 0) (𝓝 (6 * (u - a))) := by
            refine ht1_base.congr' ?_
            filter_upwards [self_mem_nhdsWithin,
              (tendsto_order.mp (hδ_tend j)).2 ((u - a) / 3) (by linarith [hu.1.1])]
              with ε hε hδlt
            have hδ0 : 0 < deltaJ P j ε := mul_pos (by norm_num)
              (Real.arcsin_pos.mpr (div_pos (Set.mem_Ioi.mp hε) (by linarith [cR_pos P j])))
            refine (segInt_arcSeg_im P j hW (hWrefl j) (by linarith) fun r hr => ?_).symm
            have hsr : -r ∈ Set.Icc (sEnd P j) (sStart P j) :=
              ⟨by linarith [hr.2, hu_Icc.2], by linarith [hr.1, ha.1]⟩
            have hcp_r := (cArc_mem_cPoly P j hsr).1
            have hbr : cArc P j (-r) ∈ Metric.ball (0 : ℂ) r' :=
              Metric.closedBall_subset_ball hrc_r' (hcsub hcp_r)
            refine ⟨hcp_r.1, fun h0 => ?_⟩
            have hmr : r ∈ u :: rest := (hiff r).mpr
              ⟨⟨by linarith [hr.1], by linarith [hr.2, hu.1.2]⟩, (hZ_iff _ hbr).mp h0⟩
            rcases List.mem_cons.mp hmr with rfl | hrest
            · linarith [hr.2]
            · linarith [List.rel_of_pairwise_cons hpw hrest, hr.2]
          have hwu_b : cArc P j (-u) ∈ Metric.ball (0 : ℂ) r' :=
            Metric.closedBall_subset_ball hrc_r' (hcsub
              (cArc_mem_cPoly P j ⟨by linarith [hu_Icc.2], by linarith [hu_Icc.1]⟩).1)
          have ht2 := segInt_indentSeg_tendsto hr'1 hH hHn hfac hu.2 hwu_b
            (norm_cTan P j (-u)) (α₀ := Real.pi) (β₀ := 0)
            (by simpa using tendsto_const_nhds.add ((hδ_tend j).div_const 2))
            (by simpa using (hδ_tend j).neg.div_const 2)
          have ht3 := ih u hu_Icc hu.1.2 (List.Pairwise.of_cons hpw) fun r => by
            constructor
            · intro hr
              have h1 := (hiff r).mp (List.mem_cons_of_mem u hr)
              exact ⟨⟨List.rel_of_pairwise_cons hpw hr, h1.1.2⟩, h1.2⟩
            · intro ⟨hr1, hr2⟩
              have h1 := (hiff r).mpr ⟨⟨lt_trans hu.1.1 hr1.1, hr1.2⟩, hr2⟩
              exact (List.mem_cons.mp h1).resolve_left hr1.1.ne'
          have hcomb := (ht1.add ht2).add ht3
          convert hcomb using 1
          · ext ε; simp only [sideChain, loopInt, List.map_cons, List.sum_cons, Complex.add_im]
            ring
          · simp only [List.map_cons, List.sum_cons]; ring
    have hc_t := hrec (us j) (-sStart P j)
      ⟨le_rfl, (neg_lt_neg (sEnd_lt_sStart P j)).le⟩ (neg_lt_neg (sEnd_lt_sStart P j))
      (hus_pw j) (hus_iff j)
    have hv_t := segInt_indentSeg_tendsto hr'1 hH hHn hfac (hcp_ord (j + 1)).1
      (hcp_ball (j + 1)) (norm_cTan P (j + 1) (sStart P (j + 1))) (α₀ := Real.pi / 3) (β₀ := 0)
      (by simpa using tendsto_const_nhds.add ((hδ_tend j).div_const 2))
      (by simpa using (hδ_tend (j + 1)).neg.div_const 2)
    convert hc_t.add hv_t using 1
    · ext ε; simp [sidePiece, vertSeg, loopInt, List.map_append, List.sum_append]
    · congr 1; simp only [sideLim]; ring
  have htot_lim : Tendsto (fun ε => (loopInt (pentLoop P us ε)
      (fun z => deriv (cWron P f) z / cWron P f z)).im) (𝓝[>] 0)
      (𝓝 (∑ j : Fin 5, sideLim j)) := by
    rw [Fin.sum_univ_five]
    simpa only [pentLoop, loopInt, List.map_append, List.sum_append, Complex.add_im] using
      ((((hpiece_lim 0).add (hpiece_lim 1)).add (hpiece_lim 2)).add (hpiece_lim 3)).add
        (hpiece_lim 4)
  have hsum_neg : (∑ j : Fin 5, sideLim j) < 0 := by
    have hturn := sum_side_turn_le P
    have hopen_nn : ∀ j : Fin 5,
        0 ≤ ((us j).map fun u => (ord (cArc P j (-u)) : ℝ) * Real.pi).sum := fun j =>
      List.sum_nonneg (by
        intro x hx; rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
        exact mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le)
    have hvert_ge : ∀ j : Fin 5,
        2 * Real.pi ≤ (ord (cp P (j + 1)) : ℝ) * (Real.pi / 3) := fun j => by
      have h6 : (6 : ℝ) ≤ (ord (cp P (j + 1)) : ℝ) := by exact_mod_cast (hcp_ord (j + 1)).2
      nlinarith [Real.pi_pos]
    have hsum_le : (∑ j : Fin 5, sideLim j) ≤
        ∑ j : Fin 5, (6 * (sStart P j - sEnd P j) - 2 * Real.pi) :=
      Finset.sum_le_sum fun j _ => by
        simp only [sideLim]; linarith [hopen_nn j, hvert_ge j]
    have hrhs : (∑ j : Fin 5, (6 * (sStart P j - sEnd P j) - 2 * Real.pi)) =
        6 * (∑ j : Fin 5, (sStart P j - sEnd P j)) - 10 * Real.pi := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring
    linarith [Real.pi_pos]
  -- PART B: Lower bound — for sufficiently small ε > 0, pentLoop P us ε is a closed loop in
  -- U_ε ⊆ {w ∈ ball 0 r' \ Z | ∀ k, 0 ≤ sideFn (cn P k) (cc P k) w} with ε ≤ ‖w - q‖ for every
  -- boundary zero q ∈ Z ∩ (cPoly P \ cPolyInt P), hence (loopInt (W'/W)).im ≥ 0!
  let Zbdry : Finset ℂ := Z.filter fun q => q ∈ cPoly P ∧ q ∉ cPolyInt P
  let Uset : ℝ → Set ℂ := fun ε =>
    {w ∈ Metric.ball (0 : ℂ) r' |
      w ∉ Z ∧ (∀ k : Fin 5, 0 ≤ sideFn (cn P k) (cc P k) w) ∧ ∀ q ∈ Zbdry, ε ≤ ‖w - q‖}
  -- Classify every q ∈ Zbdry: either q = cp P i for some i, or q = cArc P j (-u) for some j and u ∈ us j!
  have hZbdry_class : ∀ q ∈ Zbdry,
      (∃ i : Fin 5, q = cp P i) ∨ (∃ j : Fin 5, ∃ u ∈ us j, q = cArc P j (-u)) := by
    intro q hq
    simp only [Zbdry, Finset.mem_filter] at hq
    rcases hq with ⟨hqZ, ⟨hqd, hq_ge⟩, hq_nint⟩
    have hex_j : ∃ j : Fin 5, sideFn (cn P j) (cc P j) q = 0 := by
      by_contra hall; push Not at hall
      exact hq_nint ⟨hqd, fun j => lt_of_le_of_ne (hq_ge j) (hall j).symm⟩
    rcases hex_j with ⟨j, hj0⟩
    -- Map q to Klein point z = klein (mob (pb P) q): lies on line (v_j, v_{j+1}) and ≥ 0 on all 5 sides,
    -- hence z = (1 - t) v_j + t v_{j+1} for some t ∈ [0, 1]!
    have hpb := pb_mem_disk P
    set w0 := mob (pb P) q
    have hw0 : w0 ∈ disk := mob_mem_disk hpb hqd
    set z := klein w0
    have hz : z ∈ disk := klein_mem_disk hw0
    have hz_ge : ∀ k : Fin 5, 0 ≤ rcross (P.vertex (k + 1) - P.vertex k) (z - P.vertex k) := by
      intro k
      have h1 := hq_ge k
      rw [sideFn_cn_eq P k hqd, show mob (pb P) q = poincare z from (poincare_klein hw0).symm,
        sideFn_poincare _ _ hz] at h1
      have h2 := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h1
        (Complex.normSq_pos.mpr (mob_denom_ne hpb (le_of_lt hqd))))
        (by linarith [Complex.normSq_nonneg (poincare z)])
      have heq : rdot (sideN P k) z - sideC P k =
          rcross (P.vertex (k + 1) - P.vertex k) (z - P.vertex k) := by
        simp only [sideC, sideN, rdot, rcross, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
      rwa [heq] at h2
    have hzj : rcross (P.vertex (j + 1) - P.vertex j) (z - P.vertex j) = 0 := by
      have h1 := hj0
      rw [sideFn_cn_eq P j hqd, show mob (pb P) q = poincare z from (poincare_klein hw0).symm,
        sideFn_poincare _ _ hz] at h1
      have h1' := (mul_eq_zero.mp h1).resolve_left
        (Complex.normSq_pos.mpr (mob_denom_ne hpb (le_of_lt hqd))).ne'
      have h2 := (mul_eq_zero.mp h1').resolve_left
        (by linarith [Complex.normSq_nonneg (poincare z)])
      have heq : rdot (sideN P j) z - sideC P j =
          rcross (P.vertex (j + 1) - P.vertex j) (z - P.vertex j) := by
        simp only [sideC, sideN, rdot, rcross, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
      rwa [heq] at h2
    set d := P.vertex (j + 1) - P.vertex j
    have hd_ne : d ≠ 0 := fun h0 => sideN_ne_zero P j (by simp [sideN, d, h0])
    have hd_ns : 0 < Complex.normSq d := Complex.normSq_pos.mpr hd_ne
    set t : ℝ := rdot d (z - P.vertex j) / Complex.normSq d
    have hz_eq : z = ((1 - t : ℝ) : ℂ) * P.vertex j + (t : ℂ) * P.vertex (j + 1) := by
      have hsub : z - P.vertex j = (t : ℂ) * d := by
        have hdn : d.re * d.re + d.im * d.im ≠ 0 := hd_ns.ne'
        have hzj' : d.re * (z.im - (P.vertex j).im) - d.im * (z.re - (P.vertex j).re) = 0 := hzj
        apply Complex.ext
        · simp only [t, rdot, Complex.normSq_apply, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
          rw [zero_mul, sub_zero, div_mul_eq_mul_div, eq_div_iff hdn]
          linear_combination -d.im * hzj'
        · simp only [t, rdot, Complex.normSq_apply, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
          rw [zero_mul, add_zero, div_mul_eq_mul_div, eq_div_iff hdn]
          linear_combination d.re * hzj'
      calc z = P.vertex j + (z - P.vertex j) := by ring
        _ = P.vertex j + (t : ℂ) * d := by rw [hsub]
        _ = _ := by simp only [d]; push_cast; ring
    have ht0 : 0 ≤ t := by
      have hprev := hz_ge (j - 1)
      have heq : rcross (P.vertex (j - 1 + 1) - P.vertex (j - 1)) (z - P.vertex (j - 1)) =
          t * rcross (P.vertex j - P.vertex (j - 1)) (P.vertex (j + 1) - P.vertex (j - 1)) := by
        rw [sub_add_cancel, hz_eq]
        simp only [rcross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [heq] at hprev
      have hne1 : j + 1 ≠ j - 1 := by
        intro e; have h' : (2 : Fin 5) = 0 := by
          calc (2 : Fin 5) = (j + 1) - (j - 1) := by rw [sub_eq_add_neg]; abel
            _ = 0 := by rw [e, sub_self]
        exact absurd (congr_arg Fin.val h') (by norm_num)
      have hne2 : j + 1 ≠ j - 1 + 1 := by
        rw [sub_add_cancel]; intro e; exact absurd (congr_arg Fin.val (add_eq_left.mp e)) (by norm_num)
      exact nonneg_of_mul_nonneg_left hprev (by simpa [sub_add_cancel] using pentagon_left P (j - 1) (j + 1) hne1 hne2)
    have ht1 : t ≤ 1 := by
      have hnext := hz_ge (j + 1)
      have heq : rcross (P.vertex (j + 1 + 1) - P.vertex (j + 1)) (z - P.vertex (j + 1)) =
          (1 - t) * rcross (P.vertex (j + 1 + 1) - P.vertex (j + 1))
            (P.vertex j - P.vertex (j + 1)) := by
        rw [hz_eq]
        simp only [rcross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [heq] at hnext
      have hne1 : j ≠ j + 1 := fun e =>
        absurd (congr_arg Fin.val (add_eq_left.mp e.symm)) (by norm_num)
      have hne2 : j ≠ j + 1 + 1 := by
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Fin.reduceAdd, ne_eq, Fin.reduceEq, not_false_eq_true]
      linarith [nonneg_of_mul_nonneg_left hnext (pentagon_left P (j + 1) j hne1 hne2)]
    have hq_eq : q = mobInv (pb P) (poincare z) := by
      rw [poincare_klein hw0, mobInv_mob hpb hqd]
    by_cases ht0' : t = 0
    · left; refine ⟨j, ?_⟩; rw [hq_eq, hz_eq, ht0']; simp [cp]
    · by_cases ht1' : t = 1
      · left; refine ⟨j + 1, ?_⟩; rw [hq_eq, hz_eq, ht1']; simp [cp]
      · right
        have hto : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht0 (Ne.symm ht0'), lt_of_le_of_ne ht1 ht1'⟩
        set s := circleAngle P j q
        have hs_eq : cArc P j s = q := (cArc_circleAngle P j hqd hj0).1
        have hq_other : ∀ k : Fin 5, k ≠ j → 0 < sideFn (cn P k) (cc P k) q := by
          have := (cSideCurve_props P j ⟨ht0, ht1⟩).2.2 hto
          simpa only [cSideCurve, ← hz_eq, ← hq_eq] using this
        -- Show s ∈ Ioo (sEnd P j) (sStart P j) via injectivity + IVT on cSideCurve P j
        let φ : ℝ → ℝ := fun r => circleAngle P j (cSideCurve P j r)
        have hφ_inj : Set.InjOn φ (Set.Icc (0 : ℝ) 1) := by
          intro r₁ hr₁ r₂ hr₂ he
          have hp₁ := cSideCurve_props P j hr₁; have hp₂ := cSideCurve_props P j hr₂
          have hc_eq : cSideCurve P j r₁ = cSideCurve P j r₂ := by
            have h1 := (cArc_circleAngle P j hp₁.1.1 hp₁.2.1).1
            have h2 := (cArc_circleAngle P j hp₂.1.1 hp₂.2.1).1
            change cArc P j (φ r₁) = _ at h1; change cArc P j (φ r₂) = _ at h2
            rw [← h1, ← h2, he]
          have hseg_d : ∀ r ∈ Set.Icc (0 : ℝ) 1,
              ((1 - r : ℝ) : ℂ) * P.vertex j + (r : ℂ) * P.vertex (j + 1) ∈ disk := fun r hr => by
            change ‖_‖ < 1
            have h1 : ‖P.vertex j‖ < 1 := P.vertex_mem j
            have h2 : ‖P.vertex (j + 1)‖ < 1 := P.vertex_mem (j + 1)
            refine lt_of_le_of_lt (norm_add_le _ _) ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_nonneg (by linarith [hr.2]), abs_of_nonneg hr.1]
            calc (1 - r) * ‖P.vertex j‖ + r * ‖P.vertex (j + 1)‖ ≤ (1 - r) * max ‖P.vertex j‖ ‖P.vertex (j + 1)‖ + r * max ‖P.vertex j‖ ‖P.vertex (j + 1)‖ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith [hr.2])) (mul_le_mul_of_nonneg_left (le_max_right _ _) hr.1)
                _ = max ‖P.vertex j‖ ‖P.vertex (j + 1)‖ := by ring
                _ < 1 := max_lt h1 h2
          have hz₁ := hseg_d r₁ hr₁; have hz₂ := hseg_d r₂ hr₂
          have hpm := congr_arg (fun w => klein (mob (pb P) w)) hc_eq
          simp only [cSideCurve, mob_mobInv hpb (poincare_mem_disk hz₁),
            mob_mobInv hpb (poincare_mem_disk hz₂), klein_poincare hz₁, klein_poincare hz₂] at hpm
          have hmul : ((r₁ - r₂ : ℝ) : ℂ) * d = 0 := by
            simp only [d]; push_cast at hpm ⊢; linear_combination hpm
          exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hd_ne))
        have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := by
          intro r hr
          have hcr : ContinuousAt (cSideCurve P j) r := by
            have hz_r : ((1 - r : ℝ) : ℂ) * P.vertex j + (r : ℂ) * P.vertex (j + 1) ∈ disk := by
              change ‖_‖ < 1
              have h1 : ‖P.vertex j‖ < 1 := P.vertex_mem j
              have h2 : ‖P.vertex (j + 1)‖ < 1 := P.vertex_mem (j + 1)
              refine lt_of_le_of_lt (norm_add_le _ _) ?_
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_of_nonneg (by linarith [hr.2]), abs_of_nonneg hr.1]
              calc (1 - r) * ‖P.vertex j‖ + r * ‖P.vertex (j + 1)‖ ≤ (1 - r) * max ‖P.vertex j‖ ‖P.vertex (j + 1)‖ + r * max ‖P.vertex j‖ ‖P.vertex (j + 1)‖ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith [hr.2])) (mul_le_mul_of_nonneg_left (le_max_right _ _) hr.1)
                _ = max ‖P.vertex j‖ ‖P.vertex (j + 1)‖ := by ring
                _ < 1 := max_lt h1 h2
            have hseg_c : Continuous (fun x : ℝ =>
                ((1 - x : ℝ) : ℂ) * P.vertex j + (x : ℂ) * P.vertex (j + 1)) :=
              ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
                continuous_const).add (Complex.continuous_ofReal.mul continuous_const)
            have hp_c : ContinuousAt poincare
                (((1 - r : ℝ) : ℂ) * P.vertex j + (r : ℂ) * P.vertex (j + 1)) := by
              have hns : Complex.normSq
                  (((1 - r : ℝ) : ℂ) * P.vertex j + (r : ℂ) * P.vertex (j + 1)) < 1 :=
                mem_disk_iff_normSq.mp hz_r
              have hden : ((1 + Real.sqrt (1 - Complex.normSq
                  (((1 - r : ℝ) : ℂ) * P.vertex j + (r : ℂ) * P.vertex (j + 1))) : ℝ) : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (by positivity)
              exact continuousAt_id.div
                (Complex.continuous_ofReal.continuousAt.comp
                  (continuousAt_const.add (Real.continuous_sqrt.continuousAt.comp
                    (continuousAt_const.sub Complex.continuous_normSq.continuousAt)))) hden
            have hpr : poincare
                (((1 - r : ℝ) : ℂ) * P.vertex j + (r : ℂ) * P.vertex (j + 1)) ∈ disk :=
              poincare_mem_disk hz_r
            have hm_c : ContinuousAt (mobInv (pb P))
                (poincare (((1 - r : ℝ) : ℂ) * P.vertex j + (r : ℂ) * P.vertex (j + 1))) :=
              (continuousAt_id.sub continuousAt_const).div
                (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
                (by simpa [sub_eq_add_neg] using
                  mob_denom_ne (show -pb P ∈ disk by simpa [disk] using hpb) (le_of_lt hpr))
            have hps : ContinuousAt (fun x : ℝ =>
                poincare (((1 - x : ℝ) : ℂ) * P.vertex j + (x : ℂ) * P.vertex (j + 1))) r :=
              ContinuousAt.comp (g := poincare)
                (f := fun x : ℝ => ((1 - x : ℝ) : ℂ) * P.vertex j + (x : ℂ) * P.vertex (j + 1))
                hp_c hseg_c.continuousAt
            exact ContinuousAt.comp (g := mobInv (pb P)) hm_c hps
          have hcr_ne : ((cR P j : ℂ) * ceo P j) ≠ 0 :=
            mul_ne_zero (Complex.ofReal_ne_zero.mpr (cR_pos P j).ne') (ceo_ne_zero P j)
          have hdiv : ContinuousAt (fun w : ℂ => (w - co P j) / ((cR P j : ℂ) * ceo P j))
              (cSideCurve P j r) :=
            (continuousAt_id.sub continuousAt_const).div_const _
          have hslit : (cSideCurve P j r - co P j) / ((cR P j : ℂ) * ceo P j) ∈
              Complex.slitPlane := by
            rw [Complex.mem_slitPlane_iff]; left
            have hp_r := cSideCurve_props P j hr
            have hcos : 0 < Real.cos (φ r) := by
              have hc := (cArc_circleAngle P j hp_r.1.1 hp_r.2.1).2.2
              have hco_pos : 0 < ‖co P j‖ := norm_pos_iff.mpr (co_ne_zero P j)
              nlinarith [cR_pos P j]
            have hu_eq : (cSideCurve P j r - co P j) / ((cR P j : ℂ) * ceo P j) =
                Complex.exp ((φ r : ℂ) * Complex.I) := by
              have h1 := (cArc_circleAngle P j hp_r.1.1 hp_r.2.1).1
              change cArc P j (φ r) = _ at h1
              rw [div_eq_iff hcr_ne]; simp only [cArc] at h1; linear_combination -h1
            rw [hu_eq, Complex.exp_mul_I]
            simpa [← Complex.ofReal_cos, ← Complex.ofReal_sin] using hcos
          have hc1 : ContinuousAt
              (fun x => (cSideCurve P j x - co P j) / ((cR P j : ℂ) * ceo P j)) r :=
            ContinuousAt.comp (g := fun w => (w - co P j) / ((cR P j : ℂ) * ceo P j)) hdiv hcr
          exact (ContinuousAt.comp (g := Complex.arg)
            (f := fun x => (cSideCurve P j x - co P j) / ((cR P j : ℂ) * ceo P j))
            (Complex.continuousAt_arg hslit) hc1).continuousWithinAt
        have hφ0 : φ 0 = sStart P j := by simp [φ, cSideCurve, cp, sStart]
        have hφ1 : φ 1 = sEnd P j := by simp [φ, cSideCurve, cp, sEnd]
        have hφt : φ t = s := by simp only [φ, cSideCurve, ← hz_eq, ← hq_eq, s]
        have hs_gt : sEnd P j < s := by
          by_contra hle; push Not at hle
          have hmem : φ 1 ∈ Set.Icc (φ t) (φ 0) := by
            rw [hφ1, hφt, hφ0]; exact ⟨hle, (sEnd_lt_sStart P j).le⟩
          rcases intermediate_value_Icc' hto.1.le (hφ_cont.mono (Set.Icc_subset_Icc_right hto.2.le))
            hmem with ⟨r, hr, hr1⟩
          have := hφ_inj ⟨hr.1, le_trans hr.2 hto.2.le⟩ ⟨by norm_num, le_rfl⟩ hr1
          linarith [hr.2, hto.2]
        have hs_lt : s < sStart P j := by
          by_contra hge; push Not at hge
          have hmem : φ 0 ∈ Set.Icc (φ 1) (φ t) := by
            rw [hφ0, hφ1, hφt]; exact ⟨(sEnd_lt_sStart P j).le, hge⟩
          rcases intermediate_value_Icc' hto.2.le (hφ_cont.mono (Set.Icc_subset_Icc_left hto.1.le))
            hmem with ⟨r, hr, hr0⟩
          have := hφ_inj ⟨le_trans hto.1.le hr.1, hr.2⟩ ⟨le_rfl, by norm_num⟩ hr0
          linarith [hr.1, hto.1]
        have hus_in : -s ∈ us j := (hus_iff j (-s)).mpr
          ⟨⟨neg_lt_neg hs_lt, neg_lt_neg hs_gt⟩, by simpa [hs_eq] using hqZ⟩
        exact ⟨j, -s, hus_in, by simp [hs_eq]⟩
  have hloop_valid : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsClosedLoop (pentLoop P us ε) (Uset ε) :=
    pentLoop_eventually_valid P hrc_r' hcsub Z (fun i => (hcp_ord i).1)
      us hus_pw hus_iff hus_mem hδ_tend hZbdry_class
  -- Combine all interior positivity filters (finite set Zint := Z.filter (· ∈ cPolyInt P))!
  let Zint : Finset ℂ := Z.filter fun q => q ∈ cPolyInt P
  have hint_all : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ Zint,
      0 < (loopInt (pentLoop P us ε) (fun z => (z - q)⁻¹)).im := by
    rw [eventually_all_finset]
    intro q hq
    exact loopInt_inv_sub_interior_pos P us hus_pw hus_mem (Finset.mem_filter.mp hq).2
  have hR_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ j : Fin 5, ε < cR P j) ∧ ε < r' - rc := by
    have hpos : 0 < min (Finset.univ.inf' Finset.univ_nonempty fun j => cR P j) (r' - rc) :=
      lt_min ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => cR_pos P j)
        (sub_pos.mpr hrc_r')
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
    exact ⟨fun j => lt_of_lt_of_le hε.2 (le_trans (min_le_left _ _)
        (Finset.inf'_le _ (Finset.mem_univ j))),
      lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
  have hneg_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (loopInt (pentLoop P us ε) (fun z => deriv (cWron P f) z / cWron P f z)).im < 0 :=
    (tendsto_order.mp htot_lim).2 0 hsum_neg
  -- Extract one concrete ε > 0 satisfying all four conditions and derive 0 ≤ Im < 0!
  have hpos_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hall_ev := (hpos_ev.and hloop_valid).and ((hint_all.and hR_bound).and hneg_ev)
  rcases (hall_ev.and self_mem_nhdsWithin).exists with
    ⟨ε, ⟨⟨hε0, hcl⟩, ⟨⟨hint_pos, hεR, hεrc⟩, hlt0⟩⟩, _⟩
  have hε0' : 0 < ε := Set.mem_Ioi.mp hε0
  -- Expand loopInt (W'/W) using factor_logDeriv!
  have hld_eq : loopInt (pentLoop P us ε) (fun z => deriv (cWron P f) z / cWron P f z) =
      (∑ q ∈ Z, (ord q : ℂ) * loopInt (pentLoop P us ε) (fun z => (z - q)⁻¹)) +
        loopInt (pentLoop P us ε) (fun z => deriv H z / H z) := by
    have hcongr : loopInt (pentLoop P us ε) (fun z => deriv (cWron P f) z / cWron P f z) =
        loopInt (pentLoop P us ε)
          (fun z => (∑ q ∈ Z, (ord q : ℂ) / (z - q)) + deriv H z / H z) :=
      loopInt_congr hcl.1 fun z ⟨hzb, hzZ, _, _⟩ =>
        (factor_logDeriv hH hfac
          (by change ‖z‖ < 1; rw [Metric.mem_ball, dist_zero_right] at hzb; linarith)
          hzZ (hHn z hzb)).2
    have hc_pole : ∀ q ∈ Z, ContinuousOn (fun z : ℂ => (ord q : ℂ) / (z - q)) (Uset ε) :=
      fun q hq => continuousOn_const.div (continuousOn_id.sub continuousOn_const)
        fun z ⟨_, hzZ, _, _⟩ h0 => hzZ (sub_eq_zero.mp h0 ▸ hq)
    have hc_H : ContinuousOn (fun z => deriv H z / H z) (Uset ε) := by
      have hsub_d : Uset ε ⊆ disk := fun z ⟨hzb, _⟩ => by
        change ‖z‖ < 1; rw [Metric.mem_ball, dist_zero_right] at hzb; linarith
      exact (hH.deriv.continuousOn.mono hsub_d).div (hH.continuousOn.mono hsub_d)
        fun z ⟨hzb, _⟩ => hHn z hzb
    rw [hcongr, loopInt_add hcl.1 (continuousOn_finsetSum Z hc_pole) hc_H,
      loopInt_sum Z hcl.1 hc_pole]
    congr 1; refine Finset.sum_congr rfl fun q _ => ?_
    simp_rw [div_eq_mul_inv]; exact loopInt_const_mul (ord q : ℂ) _
  have hH_zero : loopInt (pentLoop P us ε) (fun z => deriv H z / H z) = 0 := by
    have hH_ana : AnalyticOnNhd ℂ (fun z => deriv H z / H z) (Metric.ball 0 r') := fun z hz => by
      have hzd : z ∈ disk := by
        change ‖z‖ < 1; rw [Metric.mem_ball, dist_zero_right] at hz; linarith
      exact (hH.deriv z hzd).div (hH z hzd) (hHn z hz)
    exact loopInt_analytic_ball ⟨fun s hs => ⟨(hcl.1 s hs).1,
      fun t ht => ⟨((hcl.1 s hs).2 t ht).1, ((hcl.1 s hs).2 t ht).2.1⟩⟩, hcl.2⟩ hH_ana
  have hq_nn : ∀ q ∈ Z, 0 ≤ ((ord q : ℂ) *
      loopInt (pentLoop P us ε) (fun z => (z - q)⁻¹)).im := by
    intro q hq
    have him : ((ord q : ℂ) * loopInt (pentLoop P us ε) (fun z => (z - q)⁻¹)).im =
        (ord q : ℝ) * (loopInt (pentLoop P us ε) (fun z => (z - q)⁻¹)).im := by
      rw [← Complex.ofReal_natCast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
    rw [him]
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    have hUsub : Uset ε ⊆ {w ∈ Metric.ball (0 : ℂ) r' | ∀ k, 0 ≤ sideFn (cn P k) (cc P k) w} :=
      fun w ⟨hwb, _, hwk, _⟩ => ⟨hwb, hwk⟩
    by_cases hqP : q ∈ cPoly P
    · by_cases hqI : q ∈ cPolyInt P
      · exact (hint_pos q (Finset.mem_filter.mpr ⟨hq, hqI⟩)).le
      · have hqB : q ∈ Zbdry := Finset.mem_filter.mpr ⟨hq, hqP, hqI⟩
        have hex_j : ∃ j : Fin 5, sideFn (cn P j) (cc P j) q = 0 := by
          rcases hZbdry_class q hqB with ⟨i, rfl⟩ | ⟨j, _, _, rfl⟩
          · exact ⟨i, cp_sideFn_out P i⟩
          · exact ⟨j, sideFn_cArc P j _⟩
        rcases hex_j with ⟨j, hj0⟩
        have hq_rc : ‖q‖ ≤ rc := by simpa [Metric.mem_closedBall] using hcsub hqP
        have h0 := loopInt_inv_sub_bdry P hr'0 hr'1 hε0' j (hεR j) hcl hUsub (hZ q hq).1 hj0
          (fun z hz => hz.2.2.2 q hqB) (by linarith)
        simp [h0]
    · have h0 := loopInt_inv_sub_ext P hr'0 hr'1 hcl hUsub (hZ q hq).1 hqP
      simp [h0]
  have hge0 : 0 ≤ (loopInt (pentLoop P us ε)
      (fun z => deriv (cWron P f) z / cWron P f z)).im := by
    rw [hld_eq, hH_zero, add_zero, Complex.im_sum]
    exact Finset.sum_nonneg fun q hq => hq_nn q hq
  linarith

lemma isSolution_sub {P : Pentagon} {f g : Tuple}
    (hf : IsSolution P 1 f) (hg : IsSolution P 1 g) :
    IsSolution P 0 (fun j z => f j z - g j z) := by
  refine ⟨fun j => (hf.1 j).sub (hg.1 j), fun z hz => ?_, fun j z hz => ?_⟩
  · simp only [Finset.sum_sub_distrib, hf.2.1 z hz, hg.2.1 z hz, sub_self]
  · rcases hf.2.2 j z hz with ⟨a1, a2, a3, a4, a5⟩
    rcases hg.2.2 j z hz with ⟨b1, b2, b3, b4, b5⟩
    refine ⟨by simp [a1, b1], by rw [mul_sub]; simp [a2, b2],
      by rw [mul_sub, Complex.sub_im, a3, b3, sub_self], ?_, ?_⟩
    · rw [show f (j + 1) z - g (j + 1) z + (f (j - 2) z - g (j - 2) z) =
        (f (j + 1) z + f (j - 2) z) - (g (j + 1) z + g (j - 2) z) by ring]
      simp [a4, b4]
    · rw [show f (j - 1) z - g (j - 1) z + (f (j + 2) z - g (j + 2) z) =
        (f (j - 1) z + f (j + 2) z) - (g (j - 1) z + g (j + 2) z) by ring]
      simp [a5, b5]

end Mo322751

theorem OMA.solution : type_of% @OMA.S_mo_322751.main := by
  intro P
  refine ⟨fun _ => ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun f hf =>
    ⟨Fin.elim0, fun j z hz => by simp [Mo322751.homogeneous_eq_zero P f hf j z hz]⟩⟩,
    fun f g hf hg j z hz => sub_eq_zero.mp
      (Mo322751.homogeneous_eq_zero P _ (Mo322751.isSolution_sub hf hg) j z hz)⟩
