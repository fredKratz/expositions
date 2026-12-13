-- SPDX-License-Identifier: Apache-2.0
-- Upstream statement: @happycamper, commit b2e9b7f813d0d3275b0c05d3f9dbaea9844d6677.
-- Proof adapted from lefttosolve2/open-math-agents PR #161816 by @tmarkovich, Apache-2.0.

import OMAStatements.S_arxiv_1803_05008
import Mathlib

-- Problem: Explicit tight bounds on the stably recoverable information for the inverse source problem
-- Upstream: formal-conjectures statements/arxiv-1803.05008.lean:0 (declaration OMA.S_arxiv_1803_05008.main)
-- Credit: @tmarkovich
--
-- Proof sketch. With N_m = J_m^2 + Y_m^2 and I_m(x) = int_0^x t J_m^2, one needs
-- N_{m+1}(r) I_{m+1}(x) < N_m(r) I_m(x) whenever Y_m < 0 on (0,x) and r >= x.
-- (1) J_m' + Y_m and Y_m' - J_m are O(1/x), so x N_m -> W (the Wronskian constant); this identifies N_m with
--     Nicholson's integral F_m = int_0^oo K_0(2x sinh t) cosh(2mt) dt up to a constant factor.
-- (2) Integration by parts in F_m, K_0 <= K_1 and a tangent-line (Jensen) bound give, for s^2 = N_{m+1}/N_m,
--     x (s^4 - 1) <= 2 s ((m+1) s^2 - m).
-- (3) With p = J_{m+1}/J_m, Lommel's formula gives I_{m+1}/I_m = u/(u+1), u = x(p+1/p)/2 - m - 1, and a case
--     split on p s(r) <= 1, 1/s(r) < p < s(r), p >= s(r) finishes the comparison.

open MeasureTheory Set Filter Topology
namespace OMA.Bsl

lemma sinh_ge {t : ℝ} (ht : 0 ≤ t) : t^2/4 ≤ Real.sinh t := by
  rw [Real.sinh_eq]
  have h1 := Real.quadratic_le_exp_of_nonneg ht
  have h2 : Real.exp (-t) ≤ 1 := by simpa using ht
  nlinarith

lemma dom {a : ℝ} (ha : 0 < a) (n : ℝ) : ∃ C > 0, ∀ t ≥ 0, ∀ x ≥ a,
    Real.exp (n*t) * Real.exp (-(x * Real.sinh t)) ≤ C * Real.exp (-t) := by
  refine ⟨Real.exp ((n+1)^2/a), Real.exp_pos _, fun t ht x hx => ?_⟩
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := sinh_ge ht
  have h2 : a * (t^2/4) ≤ x * Real.sinh t := mul_le_mul hx h1 (by positivity) (by linarith)
  have h3 : (n+1)*t ≤ a*(t^2/4) + (n+1)^2/a := by
    have : a*(t^2/4) + (n+1)^2/a - (n+1)*t = (a*t/2 - (n+1))^2 / a := by field_simp; ring
    have : 0 ≤ (a*t/2 - (n+1))^2 / a := by positivity
    linarith
  linarith

lemma intOn {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {C : ℝ}
    (h : ∀ t > 0, |f t| ≤ C * Real.exp (-t)) : IntegrableOn f (Ioi 0) := by
  have h0 : IntegrableOn (fun t : ℝ => C * Real.exp (-t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 one_pos |>.congr_fun (by intro t _; simp only [neg_mul, one_mul]) measurableSet_Ioi).const_mul C
  refine Integrable.mono' h0 (hf.aestronglyMeasurable measurableSet_Ioi) ?_
  exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => by simpa using h t ht)

noncomputable def E (n x : ℝ) : ℝ := ∫ t in Ioi (0:ℝ), Real.exp (n*t) * Real.exp (-(x * Real.sinh t))

lemma E_int (n : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (n*t) * Real.exp (-(x * Real.sinh t))) (Ioi 0) := by
  obtain ⟨C, hC, h⟩ := dom hx n
  refine intOn (by fun_prop) (C := C) fun t ht => ?_
  rw [abs_of_pos (by positivity)]
  exact h t ht.le x le_rfl

lemma sinh_mul_exp (n t : ℝ) : Real.sinh t * Real.exp (n*t) =
    (Real.exp ((n+1)*t) - Real.exp ((n-1)*t))/2 := by
  rw [Real.sinh_eq, add_mul, sub_mul, Real.exp_add, Real.exp_sub, Real.exp_neg, one_mul]
  field_simp

lemma cosh_mul_exp (n t : ℝ) : Real.cosh t * Real.exp (n*t) =
    (Real.exp ((n+1)*t) + Real.exp ((n-1)*t))/2 := by
  rw [Real.cosh_eq, add_mul, sub_mul, Real.exp_add, Real.exp_sub, Real.exp_neg, one_mul]
  field_simp

lemma E_deriv (n : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (E n) (-(E (n+1) x - E (n-1) x)/2) x := by
  obtain ⟨C, hC, h⟩ := dom (half_pos hx) (n+1)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0:ℝ))) (𝕜 := ℝ) (x₀ := x) (s := Ioi (x/2))
    (F := fun y t => Real.exp (n*t) * Real.exp (-(y * Real.sinh t)))
    (F' := fun y t => -(Real.sinh t * Real.exp (n*t)) * Real.exp (-(y * Real.sinh t)))
    (bound := fun t => C * Real.exp (-t))
    (Ioi_mem_nhds (by linarith)) (Eventually.of_forall fun y => by
      apply Continuous.aestronglyMeasurable; fun_prop)
    (E_int n hx) (by apply Continuous.aestronglyMeasurable; fun_prop) ?_ ?_ ?_
  · refine HasDerivAt.congr_deriv (f := E n) key.2 ?_
    have e : ∀ t : ℝ, -(Real.sinh t * Real.exp (n*t)) * Real.exp (-(x * Real.sinh t)) =
      -(Real.exp ((n+1)*t) * Real.exp (-(x * Real.sinh t)) - Real.exp ((n-1)*t) * Real.exp (-(x * Real.sinh t)))/2 := by
      intro t; rw [sinh_mul_exp]; ring
    rw [integral_congr_ae (ae_of_all _ e)]
    rw [integral_div, integral_neg, integral_sub (E_int _ hx) (E_int _ hx)]
    rfl
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht y hy => ?_)
    have ht' : 0 < t := ht
    have hs : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht'
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    refine le_trans ?_ (h t ht'.le y (le_of_lt hy))
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    rw [sinh_mul_exp]
    have := Real.exp_pos ((n-1)*t); have := Real.exp_pos ((n+1)*t); linarith
  · exact (exp_neg_integrableOn_Ioi 0 one_pos |>.congr_fun (by intro t _; simp only [neg_mul, one_mul]) measurableSet_Ioi).const_mul C
  · refine ae_of_all _ fun t y hy => ?_
    have := (((hasDerivAt_id y).mul_const (Real.sinh t)).neg.exp).const_mul (Real.exp (n*t))
    refine this.congr_deriv ?_
    simp only [id, Pi.neg_apply]; ring

lemma E_rec (n : ℝ) {x : ℝ} (hx : 0 < x) :
    x * (E (n+1) x + E (n-1) x)/2 - n * E n x = 1 := by
  obtain ⟨C, hC, h⟩ := dom hx n
  have hd : ∀ t ∈ Ici (0:ℝ), HasDerivAt (fun t => Real.exp (n*t) * Real.exp (-(x * Real.sinh t)))
     (n * (Real.exp (n*t) * Real.exp (-(x * Real.sinh t))) - x * ((Real.exp ((n+1)*t) * Real.exp (-(x * Real.sinh t)) + Real.exp ((n-1)*t) * Real.exp (-(x * Real.sinh t)))/2)) t := by
    intro t _
    have h1 := (((hasDerivAt_id t).const_mul n).exp).mul ((((Real.hasDerivAt_sinh t).const_mul x).neg).exp)
    refine h1.congr_deriv ?_
    have := cosh_mul_exp n t
    simp only [id]
    linear_combination (-x * Real.exp (-(x * Real.sinh t))) * this
  have i1 : IntegrableOn (fun t : ℝ => Real.exp ((n+1)*t) * Real.exp (-(x * Real.sinh t)) + Real.exp ((n-1)*t) * Real.exp (-(x * Real.sinh t))) (Ioi 0) :=
    (E_int (n+1) hx).add (E_int (n-1) hx)
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (((E_int n hx).const_mul n).sub ((i1.div_const 2).const_mul x)) (m := 0) ?_
  · have e1 := integral_sub ((E_int n hx).const_mul n) ((i1.div_const 2).const_mul x)
    have e2 := integral_add (E_int (n+1) hx) (E_int (n-1) hx)
    rw [integral_const_mul, integral_const_mul, integral_div] at e1
    have e3 := e1.symm.trans hi
    erw [e2] at e3
    replace hi := e3
    simp at hi
    change n * E n x - x * ((E (n+1) x + E (n-1) x)/2) = -1 at hi
    linarith
  · have h2 : Tendsto (fun t : ℝ => C * Real.exp (-t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun t => by positivity) ?_ h2
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using h t ht x le_rfl

lemma E_nonneg (n x : ℝ) : 0 ≤ E n x := integral_nonneg fun t => by positivity

lemma E_bound (n : ℝ) : ∃ C > 0, ∀ x ≥ 1, E n x ≤ C / x := by
  obtain ⟨C, hC, h⟩ := dom (a := 1/2) (by norm_num) n
  refine ⟨2*C, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hI : ∫ t in Ioi (0:ℝ), C * Real.exp (-(x/2) * t) = 2*C/x := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
    simp; field_simp
  rw [← hI]
  refine setIntegral_mono_on (E_int n hx0)
    ((integrableOn_exp_mul_Ioi (by linarith) 0).const_mul C) measurableSet_Ioi fun t ht => ?_
  have ht' : 0 < t := ht
  have h1 := h t ht'.le (1/2) le_rfl
  have h2 : t ≤ Real.sinh t := Real.self_le_sinh_iff.mpr ht'.le
  have h3 : Real.exp (-(x * Real.sinh t)) ≤ Real.exp (-(1/2 * Real.sinh t)) * Real.exp (t/2 -x/2*t) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  calc _ ≤ Real.exp (n*t) * (Real.exp (-(1/2 * Real.sinh t)) * Real.exp (t/2 -x/2*t)) := by gcongr
    _ = (Real.exp (n*t) * Real.exp (-(1/2 * Real.sinh t))) * Real.exp (t/2 -x/2*t) := by ring
    _ ≤ (C * Real.exp (-t)) * Real.exp (t/2 -x/2*t) := by gcongr
    _ = C * Real.exp (-t/2 + -(x/2)*t) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := by gcongr; linarith

noncomputable def Lc (n x : ℝ) : ℝ := ∫ θ in (0:ℝ)..Real.pi, Real.cos (x * Real.sin θ - n*θ)
noncomputable def Ls (n x : ℝ) : ℝ := ∫ θ in (0:ℝ)..Real.pi, Real.sin (x * Real.sin θ - n*θ)

lemma Lc_deriv (n x : ℝ) : HasDerivAt (Lc n) ((Lc (n-1) x - Lc (n+1) x)/2) x := by
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (𝕜 := ℝ) (a := 0) (b := Real.pi) (x₀ := x) (s := univ)
    (F := fun y θ => Real.cos (y * Real.sin θ - n*θ))
    (F' := fun y θ => -Real.sin (y * Real.sin θ - n*θ) * Real.sin θ)
    (bound := fun _ => 1) univ_mem
    (Eventually.of_forall fun y => by apply Continuous.aestronglyMeasurable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.aestronglyMeasurable; fun_prop)
    (ae_of_all _ fun θ _ y _ => by
      rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _))
    (by apply Continuous.intervalIntegrable; fun_prop)
    (ae_of_all _ fun θ _ y _ => by
      have := (((hasDerivAt_id y).mul_const (Real.sin θ)).sub_const (n*θ)).cos
      refine this.congr_deriv ?_
      simp only [id]; ring)
  refine HasDerivAt.congr_deriv (f := Lc n) key.2 ?_
  unfold Lc
  rw [← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), ← intervalIntegral.integral_div]
  congr 1; ext θ
  have e1 : x * Real.sin θ - (n-1)*θ = (x * Real.sin θ - n*θ) + θ := by ring
  have e2 : x * Real.sin θ - (n+1)*θ = (x * Real.sin θ - n*θ) - θ := by ring
  rw [e1, e2, Real.cos_add (_ - _), Real.cos_sub (_ - _)]; ring

lemma Ls_deriv (n x : ℝ) : HasDerivAt (Ls n) ((Ls (n-1) x - Ls (n+1) x)/2) x := by
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (𝕜 := ℝ) (a := 0) (b := Real.pi) (x₀ := x) (s := univ)
    (F := fun y θ => Real.sin (y * Real.sin θ - n*θ))
    (F' := fun y θ => Real.cos (y * Real.sin θ - n*θ) * Real.sin θ)
    (bound := fun _ => 1) univ_mem
    (Eventually.of_forall fun y => by apply Continuous.aestronglyMeasurable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.aestronglyMeasurable; fun_prop)
    (ae_of_all _ fun θ _ y _ => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _))
    (by apply Continuous.intervalIntegrable; fun_prop)
    (ae_of_all _ fun θ _ y _ => by
      have := (((hasDerivAt_id y).mul_const (Real.sin θ)).sub_const (n*θ)).sin
      refine this.congr_deriv ?_
      simp only [id]; ring)
  refine HasDerivAt.congr_deriv (f := Ls n) key.2 ?_
  unfold Ls
  rw [← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), ← intervalIntegral.integral_div]
  congr 1; ext θ
  have e1 : x * Real.sin θ - (n-1)*θ = (x * Real.sin θ - n*θ) + θ := by ring
  have e2 : x * Real.sin θ - (n+1)*θ = (x * Real.sin θ - n*θ) - θ := by ring
  rw [e1, e2, Real.sin_add (_ - _), Real.sin_sub (_ - _)]; ring

lemma Lc_rec (n x : ℝ) (hn : Real.sin (n*Real.pi) = 0) :
    x * (Lc (n-1) x + Lc (n+1) x)/2 - n * Lc n x = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi)
    (f := fun θ => Real.sin (x * Real.sin θ - n*θ))
    (f' := fun θ => x * ((Real.cos (x * Real.sin θ - (n-1)*θ) + Real.cos (x * Real.sin θ - (n+1)*θ))/2) - n * Real.cos (x * Real.sin θ - n*θ))
    (fun θ _ => by
      have := (((Real.hasDerivAt_sin θ).const_mul x).sub ((hasDerivAt_id θ).const_mul n)).sin
      refine this.congr_deriv ?_
      have e1 : x * Real.sin θ - (n-1)*θ = (x * Real.sin θ - n*θ) + θ := by ring
      have e2 : x * Real.sin θ - (n+1)*θ = (x * Real.sin θ - n*θ) - θ := by ring
      rw [e1, e2, Real.cos_add (_ - _), Real.cos_sub (_ - _)]; simp only [id, Pi.sub_apply]; ring)
    (by apply Continuous.intervalIntegrable; fun_prop)
  have i1 : IntervalIntegrable (fun θ => Real.cos (x * Real.sin θ - (n-1)*θ)) volume 0 Real.pi := by
    apply Continuous.intervalIntegrable; fun_prop
  have i2 : IntervalIntegrable (fun θ => Real.cos (x * Real.sin θ - (n+1)*θ)) volume 0 Real.pi := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_add i1 i2] at h
  simp [hn] at h
  unfold Lc; linarith

lemma Ls_rec (n x : ℝ) :
    x * (Ls (n-1) x + Ls (n+1) x)/2 - n * Ls n x = 1 - Real.cos (n*Real.pi) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi)
    (f := fun θ => -Real.cos (x * Real.sin θ - n*θ))
    (f' := fun θ => x * ((Real.sin (x * Real.sin θ - (n-1)*θ) + Real.sin (x * Real.sin θ - (n+1)*θ))/2) - n * Real.sin (x * Real.sin θ - n*θ))
    (fun θ _ => by
      have := (((Real.hasDerivAt_sin θ).const_mul x).sub ((hasDerivAt_id θ).const_mul n)).cos.neg
      refine this.congr_deriv ?_
      have e1 : x * Real.sin θ - (n-1)*θ = (x * Real.sin θ - n*θ) + θ := by ring
      have e2 : x * Real.sin θ - (n+1)*θ = (x * Real.sin θ - n*θ) - θ := by ring
      rw [e1, e2, Real.sin_add (_ - _), Real.sin_sub (_ - _)]; simp only [id, Pi.sub_apply]; ring)
    (by apply Continuous.intervalIntegrable; fun_prop)
  have i1 : IntervalIntegrable (fun θ => Real.sin (x * Real.sin θ - (n-1)*θ)) volume 0 Real.pi := by
    apply Continuous.intervalIntegrable; fun_prop
  have i2 : IntervalIntegrable (fun θ => Real.sin (x * Real.sin θ - (n+1)*θ)) volume 0 Real.pi := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_add i1 i2] at h
  simp at h
  unfold Ls; linarith

/-- integer-order versions -/
noncomputable def Jz (n : ℤ) (x : ℝ) : ℝ := Lc n x / Real.pi
noncomputable def Yz (n : ℤ) (x : ℝ) : ℝ := (Ls n x - (E n x + (-1:ℝ)^n * E (-n) x)) / Real.pi

lemma Jz_deriv (n : ℤ) (x : ℝ) : HasDerivAt (Jz n) ((Jz (n-1) x - Jz (n+1) x)/2) x := by
  have := (Lc_deriv n x).div_const Real.pi
  refine HasDerivAt.congr_deriv (f := Jz n) this ?_
  unfold Jz; push_cast; ring

lemma Jz_rec (n : ℤ) (x : ℝ) : x * (Jz (n-1) x + Jz (n+1) x) = 2 * n * Jz n x := by
  have := Lc_rec n x (Real.sin_int_mul_pi n)
  unfold Jz; push_cast
  have hp := Real.pi_pos.ne'
  field_simp; linarith

lemma Yz_deriv (n : ℤ) {x : ℝ} (hx : 0 < x) : HasDerivAt (Yz n) ((Yz (n-1) x - Yz (n+1) x)/2) x := by
  have := ((Ls_deriv n x).sub ((E_deriv n hx).add ((E_deriv (-n) hx).const_mul ((-1:ℝ)^n)))).div_const Real.pi
  refine HasDerivAt.congr_deriv (f := Yz n) this ?_
  unfold Yz; push_cast
  rw [zpow_add_one₀ (by norm_num), zpow_sub_one₀ (by norm_num),
    show -((n:ℝ)-1) = -n+1 by ring, show -((n:ℝ)+1) = -n-1 by ring]
  norm_num; ring

lemma Yz_rec (n : ℤ) {x : ℝ} (hx : 0 < x) : x * (Yz (n-1) x + Yz (n+1) x) = 2 * n * Yz n x := by
  have h1 := Ls_rec n x
  have h2 := E_rec n hx
  have h3 := E_rec (-n) hx
  have hc : Real.cos (n*Real.pi) = (-1:ℝ)^n := Real.cos_int_mul_pi n
  rw [hc] at h1
  unfold Yz; push_cast
  rw [zpow_add_one₀ (by norm_num), zpow_sub_one₀ (by norm_num),
    show -((n:ℝ)-1) = -n+1 by ring, show -((n:ℝ)+1) = -n-1 by ring]
  have hp := Real.pi_pos.ne'
  field_simp
  linear_combination 2 * h1 - 2*h2 + 2*(-1:ℝ)^n * h3

/-- a pair (Z_m, Z_{m+1}) of consecutive Bessel functions -/
def Pair (m : ℝ) (Z Zp : ℝ → ℝ) : Prop := ∀ x > 0,
  HasDerivAt Z (m/x * Z x - Zp x) x ∧ HasDerivAt Zp (Z x - (m+1)/x * Zp x) x

lemma Jz_pair (m : ℕ) : Pair m (Jz m) (Jz (m+1)) := by
  intro x hx
  constructor
  · refine (Jz_deriv m x).congr_deriv ?_
    have := Jz_rec m x
    push_cast at this
    field_simp; linarith
  · refine (Jz_deriv (m+1) x).congr_deriv ?_
    have := Jz_rec (m+1) x
    push_cast at this
    rw [show (m:ℤ)+1-1 = m by ring] at *
    field_simp; linarith

lemma Yz_pair (m : ℕ) : Pair m (Yz m) (Yz (m+1)) := by
  intro x hx
  constructor
  · refine (Yz_deriv m hx).congr_deriv ?_
    have := Yz_rec m hx
    push_cast at this
    field_simp; linarith
  · refine (Yz_deriv (m+1) hx).congr_deriv ?_
    have := Yz_rec (m+1) hx
    push_cast at this
    rw [show (m:ℤ)+1-1 = m by ring] at *
    field_simp; linarith

lemma Jz_abs_le (n : ℤ) (x : ℝ) : |Jz n x| ≤ 1 := by
  have h : ‖Lc n x‖ ≤ 1 * |Real.pi - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ _; exact Real.abs_cos_le_one _
  rw [Real.norm_eq_abs, one_mul, sub_zero, abs_of_pos Real.pi_pos] at h
  unfold Jz
  rw [abs_div, abs_of_pos Real.pi_pos]
  exact (div_le_one Real.pi_pos).mpr h

lemma Ls_abs_le (n x : ℝ) : |Ls n x| ≤ Real.pi := by
  have h : ‖Ls n x‖ ≤ 1 * |Real.pi - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ _; exact Real.abs_sin_le_one _
  rwa [Real.norm_eq_abs, one_mul, sub_zero, abs_of_pos Real.pi_pos] at h

lemma const_of_deriv_zero {f : ℝ → ℝ} (h : ∀ x > 0, HasDerivAt f 0 x) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    f x = f y := by
  have := (convex_Ioi (0:ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := f)
    (fun z hz => (h z hz).differentiableAt.differentiableWithinAt) (fun z hz => by
      rw [fderivWithin_of_isOpen isOpen_Ioi hz]
      ext
      simpa using (h z hz).deriv) hx hy
  exact this

lemma wr_deriv {m : ℝ} {Z Zp V Vp : ℝ → ℝ} (h1 : Pair m Z Zp) (h2 : Pair m V Vp) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => x * (Zp x * V x - Z x * Vp x)) 0 x := by
  obtain ⟨a, b⟩ := h1 x hx
  obtain ⟨c, d⟩ := h2 x hx
  have := (hasDerivAt_id x).mul ((b.mul c).sub (a.mul d))
  refine this.congr_deriv ?_
  simp only [id, Pi.sub_apply, Pi.mul_apply]
  field_simp; ring

noncomputable def Wc : ℝ := 1 * (Jz (0+1) 1 * Yz 0 1 - Jz 0 1 * Yz (0+1) 1)

lemma wr0 {x : ℝ} (hx : 0 < x) : x * (Jz (0+1) x * Yz 0 x - Jz 0 x * Yz (0+1) x) = Wc := by
  have := const_of_deriv_zero (fun x hx => wr_deriv (Jz_pair 0) (Yz_pair 0) (x := x) hx) hx one_pos
  simpa [Wc] using this

lemma wr (m : ℕ) {x : ℝ} (hx : 0 < x) : x * (Jz (m+1) x * Yz m x - Jz m x * Yz (m+1) x) = Wc := by
  induction m with
  | zero => simpa using wr0 hx
  | succ k ih =>
    rw [← ih]
    have h1 := Jz_rec (k+1) x
    have h2 := Yz_rec (k+1) hx
    rw [show (k:ℤ)+1-1 = k by ring] at h1 h2
    push_cast at *
    linear_combination (Yz (k+1) x) * h1 - (Jz (k+1) x) * h2

lemma E_neg_one_le {x : ℝ} (hx : 0 < x) : E (-1) x ≤ 1 := by
  have : ∫ t in Ioi (0:ℝ), Real.exp (-1*t) = 1 := by
    rw [integral_exp_mul_Ioi (by norm_num)]; simp
  refine le_of_le_of_eq ?_ this
  refine setIntegral_mono_on (E_int _ hx) (integrableOn_exp_mul_Ioi (by norm_num) 0) measurableSet_Ioi fun t ht => ?_
  have ht' : 0 < t := ht
  have hs : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht'
  have : Real.exp (-(x * Real.sinh t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hx hs])
  exact mul_le_of_le_one_right (Real.exp_pos _).le this

lemma E_zero_le {x : ℝ} (hx : 0 < x) : x * E 0 x ≤ 1 := by
  have h := E_rec 0 hx
  have h2 : E 0 x ≤ (E 1 x + E (-1) x)/2 := by
    unfold E
    have i1 := E_int 1 hx
    have i2 := E_int (-1) hx
    have e : (∫ t in Ioi (0:ℝ), (Real.exp (1*t) * Real.exp (-(x * Real.sinh t)) + Real.exp (-1*t) * Real.exp (-(x * Real.sinh t)))) = _ := integral_add i1 i2
    rw [← e, ← integral_div]
    refine setIntegral_mono_on (E_int _ hx) ((i1.add i2).div_const 2) measurableSet_Ioi fun t ht => ?_
    have h3 : Real.exp (1*t) + Real.exp (-1*t) ≥ 2 := by
      have := Real.one_le_cosh t
      rw [Real.cosh_eq] at this; rw [one_mul, neg_one_mul]; linarith
    have := Real.exp_pos (-(x * Real.sinh t))
    simp only [zero_mul, Real.exp_zero, one_mul]
    rw [one_mul] at h3
    nlinarith
  norm_num at h
  nlinarith

lemma Wc_pos : 0 < Wc := by
  have hp := Real.pi_pos
  have J0 : Jz 0 0 = 1 := by simp [Jz, Lc, hp.ne']
  have J1 : Jz (0+1) 0 = 0 := by simp [Jz, Lc]
  have c0 : Tendsto (Jz 0) (𝓝[>] 0) (𝓝 1) := by
    rw [← J0]; exact (Jz_deriv 0 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have c1 : Tendsto (Jz (0+1)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (Jz (0+1)) (𝓝 0) (𝓝 (Jz (0+1) 0)) := (Jz_deriv (0+1) 0).continuousAt.tendsto
    rw [J1] at h; exact h.mono_left nhdsWithin_le_nhds
  have cx : Tendsto (fun x:ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun x => Jz 0 x * ((2 - (Real.pi+2)*x)/Real.pi) - 2 * |Jz (0+1) x|) (𝓝[>] 0) (𝓝 (2/Real.pi)) := by
    have := (c0.mul ((tendsto_const_nhds (x := (2:ℝ))).sub (cx.const_mul (Real.pi+2)) |>.div_const Real.pi)).sub (c1.abs.const_mul 2)
    simpa using this
  have : 2/Real.pi ≤ Wc := by
    refine le_of_tendsto hl ?_
    filter_upwards [self_mem_nhdsWithin, c0.eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
      cx.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx hj hx1
    have hx : 0 < x := hx
    rw [← wr0 hx]
    have hy1 : x * Yz (0+1) x ≤ -((2 - (Real.pi+2)*x)/Real.pi) := by
      have h1 := E_rec 0 hx
      have h2 := E_neg_one_le hx
      have h3 := (abs_le.mp (Ls_abs_le 1 x)).2
      have : x * Yz (0+1) x = (x * Ls 1 x - 2 + 2 * (x * E (-1) x))/Real.pi := by
        unfold Yz; norm_num at h1 ⊢
        rw [← mul_div_assoc]; congr 1; linear_combination -2*h1
      rw [this, ← neg_div]
      gcongr
      nlinarith
    have hy0 : |x * Yz 0 x| ≤ 2 := by
      have h1 := E_zero_le hx
      have h3 := Ls_abs_le 0 x
      have h4 := E_nonneg 0 x
      have h5 : x * Yz 0 x = (x * Ls 0 x - 2 * (x * E 0 x))/Real.pi := by
        unfold Yz; simp; ring
      have h6 : |x * Ls 0 x| ≤ Real.pi := by
        rw [abs_mul, abs_of_pos hx]; nlinarith [abs_nonneg (Ls 0 x)]
      have h7 : 0 ≤ x * E 0 x := by positivity
      rw [h5, abs_div, abs_of_pos hp, div_le_iff₀ hp]
      have := Real.pi_gt_three
      rw [abs_le] at *
      constructor <;> nlinarith
    have h8 : |Jz (0+1) x * (x * Yz 0 x)| ≤ 2 * |Jz (0+1) x| := by
      rw [abs_mul]; nlinarith [abs_nonneg (Jz (0+1) x)]
    have h9 := (abs_le.mp h8).1
    have h10 := mul_le_mul_of_nonneg_left hy1 hj.le
    have e : x * (Jz (0 + 1) x * Yz 0 x - Jz 0 x * Yz (0 + 1) x) = Jz (0 + 1) x * (x * Yz 0 x) - Jz 0 x * (x * Yz (0 + 1) x) := by ring
    rw [e]
    rw [mul_neg] at h10
    generalize Jz 0 x * ((2 - (Real.pi + 2) * x) / Real.pi) = u1 at *
    generalize Jz 0 x * (x * Yz (0 + 1) x) = u2 at *
    generalize Jz (0 + 1) x * (x * Yz 0 x) = u3 at *
    generalize |Jz (0 + 1) x| = u4 at *
    linarith
  exact lt_of_lt_of_le (by positivity) this

lemma u_bound {θ : ℝ} (h : θ ∈ Icc 0 Real.pi) : 1 ≤ 1 + Real.sin θ := by
  have := Real.sin_nonneg_of_mem_Icc h; linarith

lemma osc (n : ℝ) : ∃ C, ∀ x > 0, |∫ θ in (0:ℝ)..Real.pi, (1 - Real.sin θ) * Real.sin (x * Real.sin θ - n*θ)| ≤ C / x := by
  refine ⟨2 + Real.pi * (1 + |n|), fun x hx => ?_⟩
  have hI : ∀ θ ∈ uIcc 0 Real.pi, 1 ≤ 1 + Real.sin θ := fun θ hθ => u_bound (by rwa [uIcc_of_le Real.pi_pos.le] at hθ)
  have cc : ContinuousOn (fun θ => Real.cos (x * Real.sin θ - n*θ) / (1 + Real.sin θ) - n * (Real.cos θ / (1 + Real.sin θ)) * Real.sin (x * Real.sin θ - n*θ)) (uIcc 0 Real.pi) := by
    apply ContinuousOn.sub
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun θ hθ => by linarith [hI θ hθ])
    · exact ContinuousOn.mul (continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) (fun θ hθ => by linarith [hI θ hθ]))) (by fun_prop)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi)
    (f := fun θ => Real.cos θ / (1 + Real.sin θ) * -Real.cos (x * Real.sin θ - n*θ))
    (f' := fun θ => x * ((1 - Real.sin θ) * Real.sin (x * Real.sin θ - n*θ)) + (Real.cos (x * Real.sin θ - n*θ) / (1 + Real.sin θ) - n * (Real.cos θ / (1 + Real.sin θ)) * Real.sin (x * Real.sin θ - n*θ)))
    (fun θ hθ => by
      have h1 := hI θ hθ
      have h2 := ((Real.hasDerivAt_cos θ).div ((Real.hasDerivAt_sin θ).const_add 1) (by linarith)).mul
        (((Real.hasDerivAt_sin θ).const_mul x).sub ((hasDerivAt_id θ).const_mul n)).cos.neg
      refine h2.congr_deriv ?_
      have h3 := Real.sin_sq_add_cos_sq θ
      have h4 : 1 + Real.sin θ ≠ 0 := by linarith
      simp only [id, Pi.sub_apply, Pi.neg_apply, Pi.div_apply]
      have e1 : (-Real.sin θ * (1 + Real.sin θ) - Real.cos θ * Real.cos θ) / (1 + Real.sin θ)^2 = -(1/(1 + Real.sin θ)) := by
        field_simp; nlinarith
      have e2 : Real.cos θ / (1 + Real.sin θ) * Real.cos θ = 1 - Real.sin θ := by
        field_simp; nlinarith
      rw [e1]
      linear_combination (x * Real.sin (x * Real.sin θ - n*θ)) * e2)
    (by
      apply ContinuousOn.intervalIntegrable
      exact (Continuous.continuousOn (by fun_prop)).add cc)
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) cc.intervalIntegrable,
    intervalIntegral.integral_const_mul] at h
  have hb : |∫ θ in (0:ℝ)..Real.pi, (Real.cos (x * Real.sin θ - n*θ) / (1 + Real.sin θ) - n * (Real.cos θ / (1 + Real.sin θ)) * Real.sin (x * Real.sin θ - n*θ))| ≤ (1 + |n|) * |Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (E := ℝ) fun θ hθ => ?_
    rw [Real.norm_eq_abs]
    have h1 := hI θ (uIoc_subset_uIcc hθ)
    have hd : ∀ a : ℝ, |a| ≤ 1 → |a / (1 + Real.sin θ)| ≤ 1 := fun a ha => by
      rw [abs_div, abs_of_pos (by linarith : 0 < 1 + Real.sin θ)]
      exact (div_le_one (by linarith)).mpr (by linarith)
    refine (abs_sub _ _).trans (add_le_add (hd _ (Real.abs_cos_le_one _)) ?_)
    rw [abs_mul, abs_mul]
    have := hd _ (Real.abs_cos_le_one θ)
    calc _ ≤ |n| * 1 * 1 := by gcongr; exact Real.abs_sin_le_one _
      _ = _ := by ring
  rw [sub_zero, abs_of_pos Real.pi_pos] at hb
  have c1 := Real.abs_cos_le_one (n * Real.pi)
  simp at h
  rw [le_div_iff₀ hx]
  refine le_of_eq_of_le (by rw [abs_mul, abs_of_pos hx, mul_comm] : _ = |x * ∫ θ in (0:ℝ)..Real.pi, (1 - Real.sin θ) * Real.sin (x * Real.sin θ - n*θ)|) ?_
  rw [abs_le]
  rw [abs_le] at hb c1
  constructor <;> nlinarith

lemma osc' (n : ℝ) : ∃ C, ∀ x > 0, |∫ θ in (0:ℝ)..Real.pi, (1 - Real.sin θ) * Real.cos (x * Real.sin θ - n*θ)| ≤ C / x := by
  refine ⟨2 + Real.pi * (1 + |n|), fun x hx => ?_⟩
  have hI : ∀ θ ∈ uIcc 0 Real.pi, 1 ≤ 1 + Real.sin θ := fun θ hθ => u_bound (by rwa [uIcc_of_le Real.pi_pos.le] at hθ)
  have cc : ContinuousOn (fun θ => -(Real.sin (x * Real.sin θ - n*θ) / (1 + Real.sin θ)) - n * (Real.cos θ / (1 + Real.sin θ)) * Real.cos (x * Real.sin θ - n*θ)) (uIcc 0 Real.pi) := by
    apply ContinuousOn.sub
    · exact (ContinuousOn.div (by fun_prop) (by fun_prop) (fun θ hθ => by linarith [hI θ hθ])).neg
    · exact ContinuousOn.mul (continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) (fun θ hθ => by linarith [hI θ hθ]))) (by fun_prop)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi)
    (f := fun θ => Real.cos θ / (1 + Real.sin θ) * Real.sin (x * Real.sin θ - n*θ))
    (f' := fun θ => x * ((1 - Real.sin θ) * Real.cos (x * Real.sin θ - n*θ)) + (-(Real.sin (x * Real.sin θ - n*θ) / (1 + Real.sin θ)) - n * (Real.cos θ / (1 + Real.sin θ)) * Real.cos (x * Real.sin θ - n*θ)))
    (fun θ hθ => by
      have h1 := hI θ hθ
      have h2 := ((Real.hasDerivAt_cos θ).div ((Real.hasDerivAt_sin θ).const_add 1) (by linarith)).mul
        (((Real.hasDerivAt_sin θ).const_mul x).sub ((hasDerivAt_id θ).const_mul n)).sin
      refine h2.congr_deriv ?_
      have h3 := Real.sin_sq_add_cos_sq θ
      have h4 : 1 + Real.sin θ ≠ 0 := by linarith
      simp only [id, Pi.sub_apply, Pi.div_apply]
      have e1 : (-Real.sin θ * (1 + Real.sin θ) - Real.cos θ * Real.cos θ) / (1 + Real.sin θ)^2 = -(1/(1 + Real.sin θ)) := by
        field_simp; nlinarith
      have e2 : Real.cos θ / (1 + Real.sin θ) * Real.cos θ = 1 - Real.sin θ := by
        field_simp; nlinarith
      rw [e1]
      linear_combination (x * Real.cos (x * Real.sin θ - n*θ)) * e2)
    (by
      apply ContinuousOn.intervalIntegrable
      exact (Continuous.continuousOn (by fun_prop)).add cc)
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) cc.intervalIntegrable,
    intervalIntegral.integral_const_mul] at h
  have hb : |∫ θ in (0:ℝ)..Real.pi, (-(Real.sin (x * Real.sin θ - n*θ) / (1 + Real.sin θ)) - n * (Real.cos θ / (1 + Real.sin θ)) * Real.cos (x * Real.sin θ - n*θ))| ≤ (1 + |n|) * |Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (E := ℝ) fun θ hθ => ?_
    rw [Real.norm_eq_abs]
    have h1 := hI θ (uIoc_subset_uIcc hθ)
    have hd : ∀ a : ℝ, |a| ≤ 1 → |a / (1 + Real.sin θ)| ≤ 1 := fun a ha => by
      rw [abs_div, abs_of_pos (by linarith : 0 < 1 + Real.sin θ)]
      exact (div_le_one (by linarith)).mpr (by linarith)
    refine (abs_sub _ _).trans (add_le_add (by rw [abs_neg]; exact hd _ (Real.abs_sin_le_one _)) ?_)
    rw [abs_mul, abs_mul]
    have := hd _ (Real.abs_cos_le_one θ)
    calc _ ≤ |n| * 1 * 1 := by gcongr; exact Real.abs_cos_le_one _
      _ = _ := by ring
  rw [sub_zero, abs_of_pos Real.pi_pos] at hb
  have c1 := Real.abs_sin_le_one (n * Real.pi)
  simp at h
  rw [le_div_iff₀ hx]
  refine le_of_eq_of_le (by rw [abs_mul, abs_of_pos hx, mul_comm] : _ = |x * ∫ θ in (0:ℝ)..Real.pi, (1 - Real.sin θ) * Real.cos (x * Real.sin θ - n*θ)|) ?_
  rw [abs_le]
  rw [abs_le] at hb c1
  constructor <;> nlinarith

lemma LcLs (n x : ℝ) : (Lc (n-1) x - Lc (n+1) x)/2 + Ls n x =
    ∫ θ in (0:ℝ)..Real.pi, (1 - Real.sin θ) * Real.sin (x * Real.sin θ - n*θ) := by
  unfold Lc Ls
  rw [← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  congr 1; ext θ
  have e1 : x * Real.sin θ - (n-1)*θ = (x * Real.sin θ - n*θ) + θ := by ring
  have e2 : x * Real.sin θ - (n+1)*θ = (x * Real.sin θ - n*θ) - θ := by ring
  rw [e1, e2, Real.cos_add (_ - _), Real.cos_sub (_ - _)]; ring

lemma LsLc (n x : ℝ) : (Ls (n-1) x - Ls (n+1) x)/2 - Lc n x =
    -∫ θ in (0:ℝ)..Real.pi, (1 - Real.sin θ) * Real.cos (x * Real.sin θ - n*θ) := by
  unfold Lc Ls
  rw [← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), ← intervalIntegral.integral_neg]
  congr 1; ext θ
  have e1 : x * Real.sin θ - (n-1)*θ = (x * Real.sin θ - n*θ) + θ := by ring
  have e2 : x * Real.sin θ - (n+1)*θ = (x * Real.sin θ - n*θ) - θ := by ring
  rw [e1, e2, Real.sin_add (_ - _), Real.sin_sub (_ - _)]; ring

lemma abs_neg_one_zpow' (n : ℤ) : |(-1:ℝ)^n| = 1 := by rw [abs_zpow]; simp

lemma D1 (m : ℕ) : ∃ C, ∀ x ≥ 1, |m/x * Jz m x - Jz (m+1) x + Yz m x| ≤ C / x := by
  obtain ⟨C0, h0⟩ := osc m
  obtain ⟨C1, p1, h1⟩ := E_bound m
  obtain ⟨C2, p2, h2⟩ := E_bound (-m)
  refine ⟨(C0 + C1 + C2)/Real.pi, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have e := (Jz_deriv m x).unique (Jz_pair m x hx0).1
  have hp := Real.pi_pos
  have e2 : m/x * Jz m x - Jz (m+1) x + Yz m x =
    ((∫ θ in (0:ℝ)..Real.pi, (1 - Real.sin θ) * Real.sin (x * Real.sin θ - m*θ)) - (E m x + (-1:ℝ)^(m:ℤ) * E (-m) x))/Real.pi := by
    rw [← e, ← LcLs]; unfold Jz Yz; push_cast; ring
  rw [e2, abs_div, abs_of_pos hp, div_div, mul_comm Real.pi x, ← div_div]
  gcongr
  refine (abs_sub _ _).trans ?_
  have := h0 x hx0
  have a1 := h1 x hx
  have a2 := h2 x hx
  have a3 : |E m x + (-1:ℝ)^(m:ℤ) * E (-m) x| ≤ E m x + E (-m) x := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg_one_zpow', one_mul, abs_of_nonneg (E_nonneg _ _), abs_of_nonneg (E_nonneg _ _)]
  rw [add_div, add_div]; linarith

lemma D2 (m : ℕ) : ∃ C, ∀ x ≥ 1, |m/x * Yz m x - Yz (m+1) x - Jz m x| ≤ C / x := by
  obtain ⟨C0, h0⟩ := osc' m
  obtain ⟨C1, p1, h1⟩ := E_bound (m+1)
  obtain ⟨C2, p2, h2⟩ := E_bound (m-1)
  obtain ⟨C3, p3, h3⟩ := E_bound (-m+1)
  obtain ⟨C4, p4, h4⟩ := E_bound (-m-1)
  refine ⟨(C0 + C1 + C2 + C3 + C4)/Real.pi, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have e := (Yz_deriv m hx0).unique (Yz_pair m x hx0).1
  have hp := Real.pi_pos
  have e2 : m/x * Yz m x - Yz (m+1) x - Jz m x =
    ((-∫ θ in (0:ℝ)..Real.pi, (1 - Real.sin θ) * Real.cos (x * Real.sin θ - m*θ)) - ((-(E (m+1) x - E (m-1) x)/2) + (-1:ℝ)^(m:ℤ) * (-(E (-m+1) x - E (-m-1) x)/2)))/Real.pi := by
    rw [← e, ← LsLc]; unfold Jz Yz; push_cast
    rw [zpow_add_one₀ (by norm_num), zpow_sub_one₀ (by norm_num),
      show -((m:ℝ)-1) = -m+1 by ring, show -((m:ℝ)+1) = -m-1 by ring]
    norm_num; ring
  rw [e2, abs_div, abs_of_pos hp, div_div, mul_comm Real.pi x, ← div_div]
  gcongr
  refine (abs_sub _ _).trans ?_
  have := h0 x hx0
  have a1 := h1 x hx
  have a2 := h2 x hx
  have a3 := h3 x hx
  have a4 := h4 x hx
  have b1 := E_nonneg (m+1) x
  have b2 := E_nonneg (m-1) x
  have b3 := E_nonneg (-m+1) x
  have b4 := E_nonneg (-m-1) x
  have a5 : |(-(E (m+1) x - E (m-1) x)/2) + (-1:ℝ)^(m:ℤ) * (-(E (-m+1) x - E (-m-1) x)/2)| ≤ E (m+1) x + E (m-1) x + E (-m+1) x + E (-m-1) x := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg_one_zpow', one_mul]
    have c1 : |-(E (m+1) x - E (m-1) x)/2| ≤ E (m+1) x + E (m-1) x := by
      rw [abs_le]; constructor <;> linarith
    have c2 : |-(E (-m+1) x - E (-m-1) x)/2| ≤ E (-m+1) x + E (-m-1) x := by
      rw [abs_le]; constructor <;> linarith
    linarith
  rw [abs_neg]
  simp only [add_div]; linarith

noncomputable def Nz (m : ℤ) (x : ℝ) : ℝ := Jz m x ^ 2 + Yz m x ^ 2

lemma Nz_lim (m : ℕ) : Tendsto (fun x => x * Nz m x) atTop (𝓝 Wc) := by
  obtain ⟨C, hC⟩ := D1 m
  obtain ⟨C', hC'⟩ := D2 m
  set a : ℝ → ℝ := fun x => x * Nz m x with ha
  set b : ℝ → ℝ := fun x => x * ((m/x * Jz m x - Jz (m+1) x)^2 + (m/x * Yz m x - Yz (m+1) x)^2) with hb
  have hsum : Tendsto (fun x => a x + b x) atTop (𝓝 (2*Wc)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    have hz : Tendsto (fun x : ℝ => (C^2 + C'^2)/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have e : a x + b x - 2*Wc = x * ((m/x * Jz m x - Jz (m+1) x + Yz m x)^2 + (m/x * Yz m x - Yz (m+1) x - Jz m x)^2) := by
      simp only [ha, hb, Nz]; rw [← wr m hx0]; field_simp; ring
    have h1 := sq_le_sq' (abs_le.mp (hC x hx)).1 (abs_le.mp (hC x hx)).2
    have h2 := sq_le_sq' (abs_le.mp (hC' x hx)).1 (abs_le.mp (hC' x hx)).2
    rw [e, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ x * ((C/x)^2 + (C'/x)^2) := by gcongr
      _ = _ := by field_simp
  have hmul : ∀ x > 0, Wc^2 ≤ a x * b x := by
    intro x hx
    have : a x * b x = Wc^2 + (x * (Jz m x * (m/x * Jz m x - Jz (m+1) x) + Yz m x * (m/x * Yz m x - Yz (m+1) x)))^2 := by
      simp only [ha, hb, Nz]; rw [← wr m hx]; ring
    rw [this]; nlinarith [sq_nonneg (x * (Jz m x * (m/x * Jz m x - Jz (m+1) x) + Yz m x * (m/x * Yz m x - Yz (m+1) x)))]
  have hdiff : Tendsto (fun x => a x - b x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x => Real.sqrt ((a x + b x)^2 - 4*Wc^2)) atTop (𝓝 0) := by
      have := ((hsum.pow 2).sub_const (4*Wc^2)).sqrt
      rwa [show (2*Wc)^2 - 4*Wc^2 = 0 by ring, Real.sqrt_zero] at this
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    nlinarith [hmul x hx]
  have := (hsum.add hdiff).div_const 2
  simp only [add_zero] at this
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at this
  refine this.congr fun x => ?_
  ring

/-- `∫₀^∞ cosh^k v e^{-z cosh v} dv`; `KG 0 = K₀`, `KG 1 = K₁`. -/
noncomputable def KG (k : ℕ) (z : ℝ) : ℝ := ∫ v in Ioi (0:ℝ), Real.cosh v ^ k * Real.exp (-(z * Real.cosh v))

lemma cosh_le_exp {v : ℝ} (hv : 0 ≤ v) : Real.cosh v ≤ Real.exp v := by
  rw [Real.cosh_eq]
  have : Real.exp (-v) ≤ Real.exp v := Real.exp_le_exp.mpr (by linarith)
  linarith

lemma sinh_le_cosh (v : ℝ) : Real.sinh v ≤ Real.cosh v := by
  rw [Real.cosh_eq, Real.sinh_eq]; have := Real.exp_pos (-v); linarith

lemma KG_dom {a : ℝ} (ha : 0 < a) (k : ℕ) : ∃ C > 0, ∀ v > 0, ∀ z ≥ a,
    Real.cosh v ^ k * Real.exp (-(z * Real.cosh v)) ≤ C * Real.exp (-v) := by
  obtain ⟨C, hC, h⟩ := dom ha k
  refine ⟨C, hC, fun v hv z hz => le_trans ?_ (h v hv.le z hz)⟩
  have h1 : Real.cosh v ^ k ≤ Real.exp (k*v) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.cosh_pos v).le (cosh_le_exp hv.le) k
  have h2 : Real.exp (-(z * Real.cosh v)) ≤ Real.exp (-(z * Real.sinh v)) :=
    Real.exp_le_exp.mpr (by nlinarith [sinh_le_cosh v])
  gcongr

lemma KG_int (k : ℕ) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun v : ℝ => Real.cosh v ^ k * Real.exp (-(z * Real.cosh v))) (Ioi 0) := by
  obtain ⟨C, hC, h⟩ := KG_dom hz k
  refine intOn (by fun_prop) (C := C) fun v hv => ?_
  have := Real.cosh_pos v
  rw [abs_of_pos (by positivity)]
  exact h v hv z le_rfl

lemma expneg_int (C : ℝ) : IntegrableOn (fun t : ℝ => C * Real.exp (-t)) (Ioi 0) :=
  (exp_neg_integrableOn_Ioi 0 one_pos |>.congr_fun (by intro t _; simp only [neg_mul, one_mul]) measurableSet_Ioi).const_mul C

lemma KG_deriv (k : ℕ) {z : ℝ} (hz : 0 < z) : HasDerivAt (KG k) (-KG (k+1) z) z := by
  obtain ⟨C, hC, h⟩ := KG_dom (half_pos hz) (k+1)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0:ℝ))) (𝕜 := ℝ) (x₀ := z) (s := Ioi (z/2))
    (F := fun y v => Real.cosh v ^ k * Real.exp (-(y * Real.cosh v)))
    (F' := fun y v => -(Real.cosh v ^ (k+1) * Real.exp (-(y * Real.cosh v))))
    (bound := fun t => C * Real.exp (-t))
    (Ioi_mem_nhds (by linarith)) (Eventually.of_forall fun y => by
      apply Continuous.aestronglyMeasurable; fun_prop)
    (KG_int k hz) (by apply Continuous.aestronglyMeasurable; fun_prop) ?_ (expneg_int C) ?_
  · refine HasDerivAt.congr_deriv (f := KG k) key.2 ?_
    rw [integral_neg]; rfl
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun v hv y hy => ?_)
    have := Real.cosh_pos v
    rw [norm_neg, Real.norm_of_nonneg (by positivity)]
    exact h v hv y (le_of_lt hy)
  · refine ae_of_all _ fun v y hy => ?_
    have := (((hasDerivAt_id y).mul_const (Real.cosh v)).neg.exp).const_mul (Real.cosh v ^ k)
    refine this.congr_deriv ?_
    simp only [id, Pi.neg_apply]; ring

lemma KG_pos (k : ℕ) {z : ℝ} (hz : 0 < z) : 0 < KG k z := by
  unfold KG
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun v => by
    have := Real.cosh_pos v; positivity) (KG_int k hz)]
  have : Function.support (fun v : ℝ => Real.cosh v ^ k * Real.exp (-(z * Real.cosh v))) = univ := by
    ext v; have := Real.cosh_pos v; simp [this.ne']
  rw [this]; simp

lemma K0_le_K1 {z : ℝ} (hz : 0 < z) : KG 0 z ≤ KG 1 z := by
  refine setIntegral_mono_on (KG_int 0 hz) (KG_int 1 hz) measurableSet_Ioi fun v _ => ?_
  have := Real.one_le_cosh v
  gcongr
  simp_all

lemma KG_parts {z : ℝ} (hz : 0 < z) : KG 1 z - z * (KG 2 z - KG 0 z) = 0 := by
  have i0 := KG_int 0 hz
  have i1 := KG_int 1 hz
  have i2 := KG_int 2 hz
  have hI : IntegrableOn (fun v => Real.cosh v ^ 1 * Real.exp (-(z * Real.cosh v)) - z * (Real.cosh v ^ 2 * Real.exp (-(z * Real.cosh v)) - Real.cosh v ^ 0 * Real.exp (-(z * Real.cosh v)))) (Ioi 0) :=
    i1.sub ((i2.sub i0).const_mul z)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (m := 0)
    (f := fun v => Real.sinh v * Real.exp (-(z * Real.cosh v))) (fun v _ => by
      have := (Real.hasDerivAt_sinh v).mul ((Real.hasDerivAt_cosh v).const_mul z).neg.exp
      refine this.congr_deriv ?_
      have := Real.cosh_sq v
      simp only [Pi.neg_apply, pow_zero, pow_one, one_mul]
      rw [this]; ring) hI ?_
  · have e1 := integral_sub i1 ((i2.sub i0).const_mul z)
    have e2 := integral_sub i2 i0
    rw [integral_const_mul] at e1
    have e3 := e1.symm.trans h
    erw [e2] at e3
    simpa [KG] using e3
  · obtain ⟨C, hC, h⟩ := KG_dom hz 1
    have h2 : Tendsto (fun t : ℝ => C * Real.exp (-t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul C
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      have := Real.sinh_pos_iff.mpr ht; positivity
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      refine le_trans ?_ (h t ht z le_rfl)
      rw [pow_one]
      exact mul_le_mul_of_nonneg_right (sinh_le_cosh t) (Real.exp_pos _).le

lemma zK1_deriv {z : ℝ} (hz : 0 < z) : HasDerivAt (fun z => z * KG 1 z) (-(z * KG 0 z)) z := by
  refine ((hasDerivAt_id z).mul (KG_deriv 1 hz)).congr_deriv ?_
  have := KG_parts hz
  simp only [id]; linarith

lemma zK1_le_one {z : ℝ} (hz : 0 < z) : z * KG 1 z ≤ 1 := by
  have h := E_rec 0 hz
  have i1 := E_int 1 hz
  have i2 := E_int (-1) hz
  have e : (∫ t in Ioi (0:ℝ), (Real.exp (1*t) * Real.exp (-(z * Real.sinh t)) + Real.exp (-1*t) * Real.exp (-(z * Real.sinh t)))) = _ := integral_add i1 i2
  have : KG 1 z ≤ (E 1 z + E (-1) z)/2 := by
    unfold E
    rw [← e, ← integral_div]
    refine setIntegral_mono_on (KG_int 1 hz) ((i1.add i2).div_const 2) measurableSet_Ioi fun t _ => ?_
    have h2 : Real.exp (-(z * Real.cosh t)) ≤ Real.exp (-(z * Real.sinh t)) :=
      Real.exp_le_exp.mpr (by nlinarith [sinh_le_cosh t])
    have h3 := Real.cosh_pos t
    calc _ ≤ Real.cosh t * Real.exp (-(z * Real.sinh t)) := by rw [pow_one]; gcongr
      _ = _ := by rw [Real.cosh_eq, one_mul, neg_one_mul]; ring
  norm_num at h
  nlinarith

lemma KG_half (k : ℕ) {z : ℝ} (hz : 0 < z) : KG k z ≤ Real.exp (-(z/2)) * KG k (z/2) := by
  unfold KG
  rw [← integral_const_mul]
  refine setIntegral_mono_on (KG_int k hz) ((KG_int k (half_pos hz)).const_mul _) measurableSet_Ioi fun t _ => ?_
  have h3 := Real.one_le_cosh t
  have : Real.exp (-(z * Real.cosh t)) ≤ Real.exp (-(z/2)) * Real.exp (-(z/2 * Real.cosh t)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  calc _ ≤ Real.cosh t ^ k * (Real.exp (-(z/2)) * Real.exp (-(z/2 * Real.cosh t))) := by gcongr
    _ = _ := by ring

lemma zK1_le {z : ℝ} (hz : 0 < z) : z * KG 1 z ≤ 2 * Real.exp (-(z/2)) := by
  have h1 := KG_half 1 hz
  have h2 := zK1_le_one (half_pos hz)
  have := Real.exp_pos (-(z/2))
  nlinarith

lemma K0_le_rpow : ∃ C > 0, ∀ z > 0, KG 0 z ≤ C * z ^ (-(1/2):ℝ) := by
  refine ⟨Real.sqrt Real.pi, by positivity, fun z hz => ?_⟩
  have hI : ∫ v in Ioi (0:ℝ), Real.exp (-(z/4) * v^2) = Real.sqrt Real.pi * z ^ (-(1/2):ℝ) := by
    rw [integral_gaussian_Ioi, Real.rpow_neg hz.le, ← Real.sqrt_eq_rpow,
      show Real.pi / (z/4) = 2^2 * (Real.pi / z) by field_simp; norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_div Real.pi_pos.le]
    ring
  rw [← hI]
  refine setIntegral_mono_on (KG_int 0 hz) (integrable_exp_neg_mul_sq (by linarith)).integrableOn measurableSet_Ioi fun t ht => ?_
  rw [pow_zero, one_mul]
  apply Real.exp_le_exp.mpr
  have := sinh_ge (le_of_lt ht)
  have := sinh_le_cosh t
  nlinarith

lemma K0_le : ∃ C > 0, ∀ z > 0, KG 0 z ≤ C * z ^ (-(1/2):ℝ) * Real.exp (-(z/2)) := by
  obtain ⟨C, hC, h⟩ := K0_le_rpow
  refine ⟨C * 2 ^ ((1/2):ℝ), by positivity, fun z hz => ?_⟩
  have h1 := KG_half 0 hz
  have h2 := h (z/2) (half_pos hz)
  have e : (z/2) ^ (-(1/2):ℝ) = 2^((1/2):ℝ) * z ^ (-(1/2):ℝ) := by
    rw [Real.div_rpow hz.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
  rw [e] at h2
  calc _ ≤ _ := h1
    _ ≤ Real.exp (-(z/2)) * (C * (2^((1/2):ℝ) * z ^ (-(1/2):ℝ))) := by gcongr
    _ = _ := by ring

def Adm (f : ℝ → ℝ) : Prop := Continuous f ∧ ∃ C ≥ 0, ∃ n : ℝ, ∀ t ≥ 0, |f t| ≤ C * Real.exp (n*t)

lemma Adm.mul {f g : ℝ → ℝ} (hf : Adm f) (hg : Adm g) : Adm (fun t => f t * g t) := by
  obtain ⟨cf, C, hC, n, h⟩ := hf
  obtain ⟨cg, D, hD, k, h'⟩ := hg
  refine ⟨cf.mul cg, C*D, by positivity, n+k, fun t ht => ?_⟩
  rw [abs_mul, add_mul, Real.exp_add]
  calc _ ≤ (C * Real.exp (n*t)) * (D * Real.exp (k*t)) := mul_le_mul (h t ht) (h' t ht) (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma Adm.add {f g : ℝ → ℝ} (hf : Adm f) (hg : Adm g) : Adm (fun t => f t + g t) := by
  obtain ⟨cf, C, hC, n, h⟩ := hf
  obtain ⟨cg, D, hD, k, h'⟩ := hg
  refine ⟨cf.add cg, C+D, by positivity, max n k, fun t ht => ?_⟩
  have e1 : Real.exp (n*t) ≤ Real.exp (max n k*t) := Real.exp_le_exp.mpr (by gcongr; exact le_max_left _ _)
  have e2 : Real.exp (k*t) ≤ Real.exp (max n k*t) := Real.exp_le_exp.mpr (by gcongr; exact le_max_right _ _)
  have a1 := h t ht
  have a2 := h' t ht
  have := abs_add_le (f t) (g t)
  rw [add_mul]
  nlinarith [mul_le_mul_of_nonneg_left e1 hC, mul_le_mul_of_nonneg_left e2 hD]

lemma Adm.const (c : ℝ) : Adm (fun _ => c) :=
  ⟨continuous_const, |c|, abs_nonneg _, 0, fun t _ => by simp⟩

lemma Adm.smul {f : ℝ → ℝ} (hf : Adm f) (c : ℝ) : Adm (fun t => c * f t) := (Adm.const c).mul hf

lemma Adm.exp (a : ℝ) : Adm (fun t => Real.exp (a*t)) :=
  ⟨by fun_prop, 1, zero_le_one, a, fun t _ => by rw [abs_of_pos (Real.exp_pos _), one_mul]⟩

lemma Adm.cosh (a : ℝ) : Adm (fun t => Real.cosh (a*t)) := by
  have := ((Adm.exp a).add (Adm.exp (-a))).smul (1/2)
  convert this using 2 with t
  rw [Real.cosh_eq, neg_mul]; ring

lemma Adm.sinh (a : ℝ) : Adm (fun t => Real.sinh (a*t)) := by
  have := ((Adm.exp a).add ((Adm.exp (-a)).smul (-1))).smul (1/2)
  convert this using 2 with t
  rw [Real.sinh_eq, neg_mul]; ring

lemma Adm.cosh1 : Adm Real.cosh := by simpa using Adm.cosh 1
lemma Adm.sinh1 : Adm Real.sinh := by simpa using Adm.sinh 1

lemma zpos {x t : ℝ} (hx : 0 < x) (ht : 0 < t) : 0 < 2*x*Real.sinh t := by
  have := Real.sinh_pos_iff.mpr ht; positivity

lemma bd1 {f : ℝ → ℝ} (hf : Adm f) {a : ℝ} (ha : 0 < a) : ∃ C ≥ 0, ∀ t > 0, ∀ x ≥ a,
    |2*x*Real.sinh t * KG 1 (2*x*Real.sinh t) * f t| ≤ C * Real.exp (-t) := by
  obtain ⟨_, D, hD, n, h⟩ := hf
  obtain ⟨C, hC, h'⟩ := dom ha n
  refine ⟨2*D*C, by positivity, fun t ht x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le ha hx
  have hz := zpos hx0 ht
  have h1 := zK1_le hz
  have h2 := KG_pos 1 hz
  rw [abs_mul, abs_of_pos (by positivity)]
  rw [show 2*x*Real.sinh t/2 = x * Real.sinh t by ring] at h1
  calc _ ≤ (2 * Real.exp (-(x * Real.sinh t))) * (D * Real.exp (n*t)) := by
        gcongr; exact h t ht.le
    _ = 2*D*(Real.exp (n*t) * Real.exp (-(x * Real.sinh t))) := by ring
    _ ≤ 2*D*(C * Real.exp (-t)) := mul_le_mul_of_nonneg_left (h' t ht.le x hx) (by positivity)
    _ = _ := by ring

lemma bd0 {f : ℝ → ℝ} (hf : Adm f) {a : ℝ} (ha : 0 < a) : ∃ C ≥ 0, ∀ t > 0, ∀ x ≥ a,
    |KG 0 (2*x*Real.sinh t) * f t| ≤ C * (Real.exp (-t) * t ^ (-(1/2):ℝ)) := by
  obtain ⟨_, D, hD, n, h⟩ := hf
  obtain ⟨C, hC, h'⟩ := dom ha n
  obtain ⟨B, hB, hb⟩ := K0_le
  refine ⟨B*(2*a)^(-(1/2):ℝ)*D*C, by positivity, fun t ht x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le ha hx
  have hz := zpos hx0 ht
  have h1 := hb _ hz
  have h2 := KG_pos 0 hz
  rw [abs_mul, abs_of_pos h2]
  rw [show 2*x*Real.sinh t/2 = x * Real.sinh t by ring] at h1
  have h3 : (2*x*Real.sinh t)^(-(1/2):ℝ) ≤ (2*a)^(-(1/2):ℝ) * t^(-(1/2):ℝ) := by
    rw [← Real.mul_rpow (by positivity) ht.le]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
    have : t ≤ Real.sinh t := Real.self_le_sinh_iff.mpr ht.le
    gcongr
  calc _ ≤ (B * ((2*a)^(-(1/2):ℝ) * t^(-(1/2):ℝ)) * Real.exp (-(x * Real.sinh t))) * (D * Real.exp (n*t)) := by
        refine mul_le_mul (h1.trans ?_) (h t ht.le) (abs_nonneg _) (by positivity)
        gcongr
    _ = B*(2*a)^(-(1/2):ℝ)*D* t^(-(1/2):ℝ) *(Real.exp (n*t) * Real.exp (-(x * Real.sinh t))) := by ring
    _ ≤ B*(2*a)^(-(1/2):ℝ)*D* t^(-(1/2):ℝ) *(C * Real.exp (-t)) := mul_le_mul_of_nonneg_left (h' t ht.le x hx) (by positivity)
    _ = _ := by ring

lemma KG_contOn (k : ℕ) : ContinuousOn (KG k) (Ioi 0) := fun _ hz => (KG_deriv k hz).continuousAt.continuousWithinAt

lemma KG_comp_contOn (k : ℕ) {x : ℝ} (hx : 0 < x) : ContinuousOn (fun t => KG k (2*x*Real.sinh t)) (Ioi 0) :=
  (KG_contOn k).comp (Continuous.continuousOn (by fun_prop)) (fun _ ht => zpos hx ht)

lemma gamma_int (C : ℝ) : IntegrableOn (fun t : ℝ => C * (Real.exp (-t) * t ^ (-(1/2):ℝ))) (Ioi 0) := by
  have := Real.GammaIntegral_convergent (s := 1/2) (by norm_num)
  rw [show (1/2:ℝ) - 1 = -(1/2) by norm_num] at this
  exact this.const_mul C

lemma int0 {f : ℝ → ℝ} (hf : Adm f) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => KG 0 (2*x*Real.sinh t) * f t) (Ioi 0) := by
  obtain ⟨C, hC, h⟩ := bd0 hf hx
  refine Integrable.mono' (gamma_int C) (((KG_comp_contOn 0 hx).mul hf.1.continuousOn).aestronglyMeasurable measurableSet_Ioi) ?_
  exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => h t ht x le_rfl)

lemma int1_cont {f : ℝ → ℝ} (hf : Adm f) {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun t => 2*x*Real.sinh t * KG 1 (2*x*Real.sinh t) * f t) (Ioi 0) :=
  (ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) (KG_comp_contOn 1 hx)).mul hf.1.continuousOn

lemma int1 {f : ℝ → ℝ} (hf : Adm f) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => 2*x*Real.sinh t * KG 1 (2*x*Real.sinh t) * f t) (Ioi 0) := by
  obtain ⟨C, hC, h⟩ := bd1 hf hx
  exact intOn (int1_cont hf hx) (fun t ht => h t ht x le_rfl)

noncomputable def Lam (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Ioi (0:ℝ), KG 0 (2*x*Real.sinh t) * f t
noncomputable def Del (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Ioi (0:ℝ), 2*x*Real.sinh t * KG 1 (2*x*Real.sinh t) * f t

lemma Lam_add {f g : ℝ → ℝ} (hf : Adm f) (hg : Adm g) {x : ℝ} (hx : 0 < x) :
    Lam (fun t => f t + g t) x = Lam f x + Lam g x := by
  unfold Lam; simp_rw [mul_add]; exact integral_add (int0 hf hx) (int0 hg hx)

lemma Lam_smul (f : ℝ → ℝ) (c x : ℝ) : Lam (fun t => c * f t) x = c * Lam f x := by
  unfold Lam; rw [← integral_const_mul]; congr 1; ext t; ring

lemma Del_add {f g : ℝ → ℝ} (hf : Adm f) (hg : Adm g) {x : ℝ} (hx : 0 < x) :
    Del (fun t => f t + g t) x = Del f x + Del g x := by
  unfold Del; simp_rw [mul_add]; exact integral_add (int1 hf hx) (int1 hg hx)

lemma Del_smul (f : ℝ → ℝ) (c x : ℝ) : Del (fun t => c * f t) x = c * Del f x := by
  unfold Del; rw [← integral_const_mul]; congr 1; ext t; ring

lemma Lam_mono {f g : ℝ → ℝ} (hf : Adm f) (hg : Adm g) {x : ℝ} (hx : 0 < x) (h : ∀ t > 0, f t ≤ g t) :
    Lam f x ≤ Lam g x := by
  refine setIntegral_mono_on (int0 hf hx) (int0 hg hx) measurableSet_Ioi fun t ht => ?_
  exact mul_le_mul_of_nonneg_left (h t ht) (KG_pos 0 (zpos hx ht)).le

lemma Lam_le_Del {f : ℝ → ℝ} (hf : Adm f) {x : ℝ} (hx : 0 < x) (h : ∀ t > 0, 0 ≤ f t) :
    Lam (fun t => 2*x*Real.sinh t * f t) x ≤ Del f x := by
  have ha : Adm (fun t => 2*x*Real.sinh t * f t) := (Adm.sinh1.smul (2*x)).mul hf
  refine setIntegral_mono_on (int0 ha hx) (int1 hf hx) measurableSet_Ioi fun t ht => ?_
  have hz := zpos hx ht
  have := mul_le_mul_of_nonneg_right (K0_le_K1 hz) (mul_nonneg hz.le (h t ht))
  linarith

lemma Lam_pos {f : ℝ → ℝ} (hf : Adm f) {x : ℝ} (hx : 0 < x) (h : ∀ t, 0 < f t) : 0 < Lam f x := by
  unfold Lam
  rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ (int0 hf hx)]
  · have : Ioi (0:ℝ) ⊆ Function.support (fun t => KG 0 (2*x*Real.sinh t) * f t) := fun t ht =>
      (mul_pos (KG_pos 0 (zpos hx ht)) (h t)).ne'
    rw [inter_eq_right.mpr this]; simp
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => (mul_pos (KG_pos 0 (zpos hx ht)) (h t)).le)

lemma Lam_deriv {f : ℝ → ℝ} (hf : Adm f) {x : ℝ} (hx : 0 < x) : HasDerivAt (Lam f) (-(Del f x)/x) x := by
  obtain ⟨C, hC, h⟩ := bd1 hf (half_pos hx)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0:ℝ))) (𝕜 := ℝ) (x₀ := x) (s := Ioi (x/2))
    (F := fun y t => KG 0 (2*y*Real.sinh t) * f t)
    (F' := fun y t => -(2*y*Real.sinh t * KG 1 (2*y*Real.sinh t) * f t)/y)
    (bound := fun t => (2/x * C) * Real.exp (-t))
    (Ioi_mem_nhds (by linarith)) (by
      filter_upwards [lt_mem_nhds hx] with y hy
      exact ((KG_comp_contOn 0 hy).mul hf.1.continuousOn).aestronglyMeasurable measurableSet_Ioi)
    (int0 hf hx) ((int1_cont hf hx).neg.div_const x |>.aestronglyMeasurable measurableSet_Ioi) ?_ (expneg_int _) ?_
  · refine HasDerivAt.congr_deriv (f := Lam f) key.2 ?_
    rw [integral_div, integral_neg]; rfl
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht y hy => ?_)
    have hy' : x/2 < y := hy
    have hy0 : 0 < y := by linarith
    rw [norm_div, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg hy0.le]
    calc _ ≤ (C * Real.exp (-t))/(x/2) := by gcongr; exact h t ht y hy'.le
      _ = _ := by field_simp
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht y hy => ?_)
    have hy' : x/2 < y := hy
    have hy0 : 0 < y := by linarith
    have hz := zpos hy0 ht
    have h1 : HasDerivAt (fun y => 2*y*Real.sinh t) (2*Real.sinh t) y := by
      have := ((hasDerivAt_id y).const_mul 2).mul_const (Real.sinh t)
      simpa using this
    have := ((KG_deriv 0 hz).comp y h1).mul_const (f t)
    refine this.congr_deriv ?_
    field_simp

lemma Del_deriv {f : ℝ → ℝ} (hf : Adm f) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Del f) (-(4*x*Lam (fun t => Real.sinh t * (Real.sinh t * f t)) x)) x := by
  have ha : Adm (fun t => Real.sinh t * f t) := Adm.sinh1.mul hf
  have ha2 : Adm (fun t => Real.sinh t * (Real.sinh t * f t)) := Adm.sinh1.mul ha
  obtain ⟨C, hC, h⟩ := bd1 ha (half_pos hx)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0:ℝ))) (𝕜 := ℝ) (x₀ := x) (s := Ioi (x/2))
    (F := fun y t => 2*y*Real.sinh t * KG 1 (2*y*Real.sinh t) * f t)
    (F' := fun y t => -(4*y*(KG 0 (2*y*Real.sinh t) * (Real.sinh t * (Real.sinh t * f t)))))
    (bound := fun t => (2 * C) * Real.exp (-t))
    (Ioi_mem_nhds (by linarith)) (by
      filter_upwards [lt_mem_nhds hx] with y hy
      exact (int1_cont hf hy).aestronglyMeasurable measurableSet_Ioi)
    (int1 hf hx) ((((KG_comp_contOn 0 hx).mul ha2.1.continuousOn).const_smul (4*x)).neg.aestronglyMeasurable measurableSet_Ioi) ?_ (expneg_int _) ?_
  · refine HasDerivAt.congr_deriv (f := Del f) key.2 ?_
    rw [integral_neg, integral_const_mul]; rfl
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht y hy => ?_)
    have hy' : x/2 < y := hy
    have hy0 : 0 < y := by linarith
    have hz := zpos hy0 ht
    have b := h t ht y hy'.le
    rw [norm_neg, Real.norm_eq_abs]
    rw [abs_mul, abs_of_pos (mul_pos hz (KG_pos 1 hz))] at b
    have e : 4*y*(KG 0 (2*y*Real.sinh t) * (Real.sinh t * (Real.sinh t * f t))) = 2 * ((2*y*Real.sinh t * KG 0 (2*y*Real.sinh t)) * (Real.sinh t * f t)) := by ring
    rw [e, abs_mul, abs_mul, abs_of_pos (mul_pos hz (KG_pos 0 hz)), abs_two]
    have := K0_le_K1 hz
    calc _ ≤ 2 * ((2*y*Real.sinh t * KG 1 (2*y*Real.sinh t)) * |Real.sinh t * f t|) := by gcongr
      _ ≤ 2 * (C * Real.exp (-t)) := by gcongr
      _ = _ := by ring
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht y hy => ?_)
    have hy' : x/2 < y := hy
    have hy0 : 0 < y := by linarith
    have hz := zpos hy0 ht
    have h1 : HasDerivAt (fun y => 2*y*Real.sinh t) (2*Real.sinh t) y := by
      have := ((hasDerivAt_id y).const_mul 2).mul_const (Real.sinh t)
      simpa using this
    have := ((zK1_deriv hz).comp y h1).mul_const (f t)
    refine this.congr_deriv ?_
    ring

lemma z_tendsto {x : ℝ} (hx : 0 < x) : Tendsto (fun t => 2*x*Real.sinh t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have : Continuous (fun t => 2*x*Real.sinh t) := by fun_prop
    have := this.tendsto 0
    simp at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht using zpos hx ht

lemma zK0_tendsto : Tendsto (fun z => z * KG 0 z) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := K0_le_rpow
  have h1 : Tendsto (fun z : ℝ => C * z ^ ((1/2):ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun z : ℝ => z ^ ((1/2):ℝ)) (𝓝 0) (𝓝 (0 ^ ((1/2):ℝ))) :=
      (Real.continuousAt_rpow_const 0 (1/2) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at this
    simpa using (this.mono_left nhdsWithin_le_nhds).const_mul C
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [self_mem_nhdsWithin] with z hz using mul_nonneg (le_of_lt hz) (KG_pos 0 hz).le
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hz : 0 < z := hz
    have e : z ^ ((1/2):ℝ) = z * z ^ (-(1/2):ℝ) := by
      rw [← Real.rpow_one_add' hz.le (by norm_num)]; norm_num
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left (h z hz) hz.le]

lemma parts0 {h h' : ℝ → ℝ} (hd : ∀ t, HasDerivAt h (h' t) t) (ah : Adm h) (ah' : Adm h') {x : ℝ} (hx : 0 < x) :
    Lam (fun t => Real.cosh t * h t + Real.sinh t * h' t) x = Del (fun t => Real.cosh t * h t) x := by
  have a1 : Adm (fun t => Real.cosh t * h t + Real.sinh t * h' t) := (Adm.cosh1.mul ah).add (Adm.sinh1.mul ah')
  have a2 : Adm (fun t => Real.cosh t * h t) := Adm.cosh1.mul ah
  have a3 : Adm (fun t => Real.sinh t * h t) := Adm.sinh1.mul ah
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
    (f := fun t => KG 0 (2*x*Real.sinh t) * (Real.sinh t * h t))
    (f' := fun t => KG 0 (2*x*Real.sinh t) * (Real.cosh t * h t + Real.sinh t * h' t) - 2*x*Real.sinh t * KG 1 (2*x*Real.sinh t) * (Real.cosh t * h t))
    ?_ (fun t ht => ?_) ((int0 a1 hx).sub (int1 a2 hx)) ?_
  · have e := integral_sub (int0 a1 hx) (int1 a2 hx)
    have e2 := e.symm.trans hi
    simp at e2
    unfold Lam Del; linarith
  · rw [← continuousWithinAt_Ioi_iff_Ici]
    unfold ContinuousWithinAt
    simp only [Real.sinh_zero, zero_mul, mul_zero]
    have h1 := ((zK0_tendsto.comp (z_tendsto hx)).mul ((hd 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).const_mul (1/(2*x))
    simp only [zero_mul, mul_zero] at h1
    refine h1.congr fun t => ?_
    simp only [Function.comp]
    field_simp
  · have hz := zpos hx ht
    have h1 := ((KG_deriv 0 hz).comp t ((Real.hasDerivAt_sinh t).const_mul (2*x))).mul ((Real.hasDerivAt_sinh t).mul (hd t))
    refine h1.congr_deriv ?_
    simp only [Function.comp, Pi.mul_apply]
    ring
  · obtain ⟨C, hC, b⟩ := bd0 a3 hx
    have h2 : Tendsto (fun t : ℝ => C * Real.exp (-t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul C
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    refine (b t (by linarith) x le_rfl).trans ?_
    have : t ^ (-(1/2):ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)
    have := Real.exp_pos (-t)
    gcongr
    nlinarith

lemma parts1 {h h' : ℝ → ℝ} (h0 : h 0 = 0) (hd : ∀ t, HasDerivAt h (h' t) t) (ah : Adm h) (ah' : Adm h') {x : ℝ} (hx : 0 < x) :
    Del h' x = 4*x^2 * Lam (fun t => Real.sinh t * (Real.cosh t * h t)) x := by
  have a1 : Adm (fun t => Real.sinh t * (Real.cosh t * h t)) := Adm.sinh1.mul (Adm.cosh1.mul ah)
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
    (f := fun t => 2*x*Real.sinh t * KG 1 (2*x*Real.sinh t) * h t)
    (f' := fun t => 2*x*Real.sinh t * KG 1 (2*x*Real.sinh t) * h' t - 4*x^2*(KG 0 (2*x*Real.sinh t) * (Real.sinh t * (Real.cosh t * h t))))
    ?_ (fun t ht => ?_) ((int1 ah' hx).sub ((int0 a1 hx).const_mul (4*x^2))) ?_
  · have e := integral_sub (int1 ah' hx) ((int0 a1 hx).const_mul (4*x^2))
    have e2 := e.symm.trans hi
    rw [integral_const_mul] at e2
    simp [h0] at e2
    unfold Lam Del; linarith
  · rw [← continuousWithinAt_Ioi_iff_Ici]
    unfold ContinuousWithinAt
    simp only [h0, mul_zero]
    have h1 : Tendsto (fun t => |h t|) (𝓝[>] 0) (𝓝 0) := by
      have := ((hd 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).abs
      simpa [h0] using this
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hz := zpos hx ht
    rw [norm_mul, Real.norm_of_nonneg (mul_pos hz (KG_pos 1 hz)).le]
    exact mul_le_of_le_one_left (abs_nonneg _) (zK1_le_one hz)
  · have hz := zpos hx ht
    have h1 := ((zK1_deriv hz).comp t ((Real.hasDerivAt_sinh t).const_mul (2*x))).mul (hd t)
    refine h1.congr_deriv ?_
    simp only [Function.comp]
    ring
  · obtain ⟨C, hC, b⟩ := bd1 ah hx
    have h2 : Tendsto (fun t : ℝ => C * Real.exp (-t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul C
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using b t ht x le_rfl

lemma Lam_small {f : ℝ → ℝ} (hf : Adm f) {C n : ℝ} (hC : 0 ≤ C) (h : ∀ t > 0, |f t| ≤ C * Real.exp (n*t) * Real.sinh t) :
    Tendsto (fun x => x * Lam f x) atTop (𝓝 0) := by
  obtain ⟨D, hD, hE⟩ := E_bound n
  have hz : Tendsto (fun x : ℝ => (C*D)/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have h1 : |x * Lam f x| ≤ C * E n x := by
    unfold Lam E
    rw [← integral_const_mul, ← integral_const_mul]
    refine (norm_integral_le_integral_norm (G := ℝ) _).trans ?_
    refine setIntegral_mono_on ((int0 hf hx0).const_mul x).norm ((E_int n hx0).const_mul C) measurableSet_Ioi fun t ht => ?_
    have hz := zpos hx0 ht
    have b1 := zK1_le hz
    have b2 := K0_le_K1 hz
    have b3 := KG_pos 0 hz
    rw [show 2*x*Real.sinh t/2 = x * Real.sinh t by ring] at b1
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hx0.le, Real.norm_of_nonneg b3.le, Real.norm_eq_abs]
    calc _ ≤ x * (KG 0 (2*x*Real.sinh t) * (C * Real.exp (n*t) * Real.sinh t)) := by gcongr; exact h t ht
      _ = C * Real.exp (n*t) * ((2*x*Real.sinh t * KG 0 (2*x*Real.sinh t))/2) := by ring
      _ ≤ C * Real.exp (n*t) * ((2 * Real.exp (-(x * Real.sinh t)))/2) := by
          have b4 := (mul_le_mul_of_nonneg_left b2 hz.le).trans b1
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  rw [Real.norm_eq_abs]
  refine h1.trans ?_
  rw [mul_div_assoc]
  gcongr
  exact hE x hx

noncomputable def Fc (n : ℝ) : ℝ → ℝ := Lam (fun t => Real.cosh (2*n*t))
noncomputable def Dc (n : ℝ) : ℝ → ℝ := Del (fun t => Real.cosh (2*n*t))

lemma Fc_deriv (n : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (Fc n) (-(Dc n x)/x) x := Lam_deriv (Adm.cosh _) hx

lemma S3 (n : ℝ) {x : ℝ} (hx : 0 < x) : Dc n x + Dc (n+1) x = 2*(n+1)*Fc (n+1) x - 2*n*Fc n x := by
  have h := parts0 (h := fun t => Real.cosh ((2*n+1)*t)) (h' := fun t => (2*n+1) * Real.sinh ((2*n+1)*t))
    (fun t => by
      have := ((hasDerivAt_id t).const_mul (2*n+1)).cosh
      refine this.congr_deriv ?_; simp only [id]; ring) (Adm.cosh _) ((Adm.sinh _).smul _) hx
  have e1 : (fun t => Real.cosh t * Real.cosh ((2*n+1)*t)) = fun t => (1/2) * (Real.cosh (2*n*t) + Real.cosh (2*(n+1)*t)) := by
    ext t
    rw [show 2*n*t = (2*n+1)*t - t by ring, show 2*(n+1)*t = (2*n+1)*t + t by ring, Real.cosh_add, Real.cosh_sub]; ring
  have e2 : (fun t => Real.cosh t * Real.cosh ((2*n+1)*t) + Real.sinh t * ((2*n+1) * Real.sinh ((2*n+1)*t))) = fun t => (-n) * Real.cosh (2*n*t) + (n+1) * Real.cosh (2*(n+1)*t) := by
    ext t
    rw [show 2*n*t = (2*n+1)*t - t by ring, show 2*(n+1)*t = (2*n+1)*t + t by ring, Real.cosh_add, Real.cosh_sub]; ring
  rw [e1, e2, Del_smul, Del_add (Adm.cosh _) (Adm.cosh _) hx, Lam_add ((Adm.cosh _).smul _) ((Adm.cosh _).smul _) hx, Lam_smul, Lam_smul] at h
  unfold Dc Fc; linarith

lemma Fdiff (n : ℝ) {x : ℝ} (hx : 0 < x) : Fc (n+1) x - Fc n x = 2 * Lam (fun t => Real.sinh t * Real.sinh ((2*n+1)*t)) x := by
  have e : (fun t => Real.cosh (2*(n+1)*t)) = fun t => Real.cosh (2*n*t) + 2 * (Real.sinh t * Real.sinh ((2*n+1)*t)) := by
    ext t
    rw [show 2*n*t = (2*n+1)*t - t by ring, show 2*(n+1)*t = (2*n+1)*t + t by ring, Real.cosh_add, Real.cosh_sub]; ring
  unfold Fc
  rw [e, Lam_add (Adm.cosh _) ((Adm.sinh1.mul (Adm.sinh _)).smul _) hx, Lam_smul]; ring

lemma S2 (n : ℝ) {x : ℝ} (hx : 0 < x) :
    n * Dc n x / x + 2*x*Lam (fun t => Real.sinh t * (Real.sinh t * Real.cosh (2*n*t))) x = x * (Fc (n+1) x - Fc n x) := by
  have h := parts1 (h := fun t => Real.sinh (2*n*t)) (h' := fun t => (2*n) * Real.cosh (2*n*t)) (by simp)
    (fun t => by
      have := ((hasDerivAt_id t).const_mul (2*n)).sinh
      refine this.congr_deriv ?_; simp only [id]; ring) (Adm.sinh _) ((Adm.cosh _).smul _) hx
  rw [Del_smul] at h
  have e : (fun t => Real.sinh t * Real.sinh ((2*n+1)*t)) = fun t => Real.sinh t * (Real.cosh t * Real.sinh (2*n*t)) + Real.sinh t * (Real.sinh t * Real.cosh (2*n*t)) := by
    ext t
    rw [show (2*n+1)*t = 2*n*t + t by ring, Real.sinh_add]; ring
  rw [Fdiff n hx, e, Lam_add (Adm.sinh1.mul (Adm.cosh1.mul (Adm.sinh _))) (Adm.sinh1.mul (Adm.sinh1.mul (Adm.cosh _))) hx]
  have : n * Dc n x / x = 2 * x * Lam (fun t => Real.sinh t * (Real.cosh t * Real.sinh (2*n*t))) x := by
    rw [div_eq_iff hx.ne']; unfold Dc; linarith
  rw [this]; ring

noncomputable def Gc (n x : ℝ) : ℝ := (n * Fc n x + Dc n x / 2)/x

def Tri (m : ℝ) (X1 X2 X3 : ℝ → ℝ) : Prop := ∀ x > 0,
  HasDerivAt X1 (2*(m/x*X1 x - X2 x)) x ∧ HasDerivAt X2 (X1 x - X3 x - X2 x/x) x ∧
  HasDerivAt X3 (2*(X2 x - (m+1)/x * X3 x)) x

lemma Fc_tri (n : ℝ) : Tri n (Fc n) (Gc n) (Fc (n+1)) := by
  intro x hx
  refine ⟨(Fc_deriv n hx).congr_deriv ?_, ?_, (Fc_deriv (n+1) hx).congr_deriv ?_⟩
  · unfold Gc; field_simp; ring
  · have h1 := (((Fc_deriv n hx).const_mul n).add ((Del_deriv (Adm.cosh (2*n)) hx).div_const 2)).div (hasDerivAt_id x) hx.ne'
    refine HasDerivAt.congr_deriv (f := Gc n) h1 ?_
    have h2 := S2 n hx
    simp only [id, Pi.add_apply]
    have h3 : n * (-Dc n x / x) + -(4 * x * Lam (fun t => Real.sinh t * (Real.sinh t * Real.cosh (2*n*t))) x)/2 = x * (Fc n x - Fc (n+1) x) := by
      linear_combination -h2
    rw [h3]
    unfold Gc Dc
    field_simp
  · have := S3 n hx
    unfold Gc; field_simp; linarith

lemma Pair.add {m : ℝ} {Z Zp V Vp : ℝ → ℝ} (h1 : Pair m Z Zp) (h2 : Pair m V Vp) :
    Pair m (fun x => Z x + V x) (fun x => Zp x + Vp x) := fun x hx =>
  ⟨((h1 x hx).1.add (h2 x hx).1).congr_deriv (by ring), ((h1 x hx).2.add (h2 x hx).2).congr_deriv (by ring)⟩

lemma Pair.tri {m : ℝ} {Z Zp : ℝ → ℝ} (h1 : Pair m Z Zp) : Tri m (fun x => Z x^2) (fun x => Z x * Zp x) (fun x => Zp x^2) := by
  intro x hx
  obtain ⟨a, b⟩ := h1 x hx
  refine ⟨(a.pow 2).congr_deriv ?_, (a.mul b).congr_deriv ?_, (b.pow 2).congr_deriv ?_⟩
  · simp; ring
  · field_simp; ring
  · simp; ring

lemma Tri.add {m : ℝ} {X1 X2 X3 Y1 Y2 Y3 : ℝ → ℝ} (h : Tri m X1 X2 X3) (h' : Tri m Y1 Y2 Y3) (c : ℝ) :
    Tri m (fun x => X1 x + c * Y1 x) (fun x => X2 x + c * Y2 x) (fun x => X3 x + c * Y3 x) := by
  intro x hx
  obtain ⟨a1, a2, a3⟩ := h x hx
  obtain ⟨b1, b2, b3⟩ := h' x hx
  exact ⟨(a1.add (b1.const_mul c)).congr_deriv (by ring), (a2.add (b2.const_mul c)).congr_deriv (by ring),
    (a3.add (b3.const_mul c)).congr_deriv (by ring)⟩

lemma T_zero {m : ℝ} {X1 X2 X3 Z Zp : ℝ → ℝ} (h : Tri m X1 X2 X3) (hZ : Pair m Z Zp)
    (l1 : Tendsto (fun x => x * X1 x) atTop (𝓝 0)) (l2 : Tendsto (fun x => x * X2 x) atTop (𝓝 0))
    (l3 : Tendsto (fun x => x * X3 x) atTop (𝓝 0)) (B : ℝ)
    (hB : ∀ᶠ x in atTop, x * Z x^2 ≤ B ∧ x * Zp x^2 ≤ B) {x : ℝ} (hx : 0 < x) :
    X1 x * Zp x^2 - 2 * X2 x * (Z x * Zp x) + X3 x * Z x^2 = 0 := by
  set T : ℝ → ℝ := fun x => x^2 * (X1 x * Zp x^2 - 2 * X2 x * (Z x * Zp x) + X3 x * Z x^2) with hT
  have hd : ∀ x > 0, HasDerivAt T 0 x := by
    intro x hx
    obtain ⟨a1, a2, a3⟩ := h x hx
    obtain ⟨b1, b2⟩ := hZ x hx
    have := (hasDerivAt_pow 2 x).mul (((a1.mul (b2.pow 2)).sub ((a2.const_mul 2).mul (b1.mul b2))).add (a3.mul (b1.pow 2)))
    refine this.congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp; push_cast; ring
  have hl : Tendsto T atTop (𝓝 0) := by
    have h1 : Tendsto (fun x => B * (|x * X1 x| + 2 * |x * X2 x| + |x * X3 x|)) atTop (𝓝 0) := by
      have := ((l1.abs.add (l2.abs.const_mul 2)).add l3.abs).const_mul B
      simpa using this
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hB, eventually_gt_atTop (0:ℝ)] with y hy hy0
    obtain ⟨c1, c2⟩ := hy
    have e : T y = (y * X1 y) * (y * Zp y^2) - 2 * (y * X2 y) * (y * (Z y * Zp y)) + (y * X3 y) * (y * Z y^2) := by
      simp only [hT]; ring
    have c3 : |y * (Z y * Zp y)| ≤ B := by
      rw [abs_le]; constructor
      · nlinarith [mul_nonneg hy0.le (sq_nonneg (Z y + Zp y))]
      · nlinarith [mul_nonneg hy0.le (sq_nonneg (Z y - Zp y))]
    have c1' : |y * Z y^2| ≤ B := by rwa [abs_of_nonneg (by positivity)]
    have c2' : |y * Zp y^2| ≤ B := by rwa [abs_of_nonneg (by positivity)]
    rw [e, Real.norm_eq_abs]
    calc _ ≤ |(y * X1 y) * (y * Zp y^2)| + |2 * (y * X2 y) * (y * (Z y * Zp y))| + |(y * X3 y) * (y * Z y^2)| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ = |y * X1 y| * |y * Zp y^2| + 2 * |y * X2 y| * |y * (Z y * Zp y)| + |y * X3 y| * |y * Z y^2| := by
          simp only [abs_mul, abs_two]
      _ ≤ |y * X1 y| * B + 2 * |y * X2 y| * B + |y * X3 y| * B := by gcongr
      _ = _ := by ring
  have hc : T x = 0 := by
    have : Tendsto T atTop (𝓝 (T x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
      exact const_of_deriv_zero hd hx hy
    exact tendsto_nhds_unique this hl
  have : x^2 ≠ 0 := by positivity
  simpa [hT, this, hx.ne'] using hc

noncomputable def kap : ℝ := 1 * Lam Real.cosh 1

lemma kap_pos : 0 < kap := by
  unfold kap; rw [one_mul]; exact Lam_pos Adm.cosh1 one_pos Real.cosh_pos

lemma kap_eq {x : ℝ} (hx : 0 < x) : x * Lam Real.cosh x = kap := by
  refine const_of_deriv_zero (f := fun x => x * Lam Real.cosh x) (fun x hx => ?_) hx one_pos
  refine ((hasDerivAt_id x).mul (Lam_deriv Adm.cosh1 hx)).congr_deriv ?_
  have := parts0 (h := fun _ => 1) (h' := fun _ => 0) (fun t => hasDerivAt_const t 1) (Adm.const 1) (Adm.const 0) hx
  simp only [mul_one, mul_zero, add_zero] at this
  simp only [id]; rw [this]; field_simp; ring

lemma Fc_lim (n : ℕ) : Tendsto (fun x => x * Fc n x) atTop (𝓝 kap) := by
  induction n with
  | zero =>
    have hs : Adm (fun t => Real.cosh t + (-1) * Real.cosh (2*((0:ℕ):ℝ)*t)) := Adm.cosh1.add ((Adm.cosh _).smul _)
    have h := Lam_small hs (C := 1) (n := 0) zero_le_one (fun t ht => by
      simp
      have h1 := Real.one_le_cosh t
      have h2 := Real.sinh_pos_iff.mpr ht
      have h3 := Real.cosh_sq t
      rw [abs_of_nonneg (by linarith)]
      nlinarith)
    have h2 : Tendsto (fun x => kap - x * Lam (fun t => Real.cosh t + (-1) * Real.cosh (2*((0:ℕ):ℝ)*t)) x) atTop (𝓝 kap) := by
      simpa using tendsto_const_nhds.sub h
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [Lam_add Adm.cosh1 ((Adm.cosh _).smul _) hx, Lam_smul, ← kap_eq hx]
    unfold Fc; ring
  | succ k ih =>
    have h := Lam_small (Adm.sinh1.mul (Adm.sinh (2*k+1))) (C := 1) (n := 2*k+1) zero_le_one (fun t ht => by
      have h2 := Real.sinh_pos_iff.mpr ht
      have h3 : 0 < Real.sinh ((2*(k:ℝ)+1)*t) := Real.sinh_pos_iff.mpr (by positivity)
      rw [abs_of_pos (by positivity), one_mul, mul_comm]
      gcongr
      exact (sinh_le_cosh _).trans (cosh_le_exp (by positivity)))
    have h2 := ih.add (h.const_mul 2)
    simp only [mul_zero, add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have := Fdiff k hx
    push_cast
    linear_combination (-x) * this

lemma Dc_nonneg (n : ℝ) {x : ℝ} (hx : 0 < x) : 0 ≤ Dc n x := by
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  have hz := zpos hx ht
  have := KG_pos 1 hz
  have := Real.cosh_pos (2*n*t)
  positivity

lemma tend_zero_of_mul {f : ℝ → ℝ} {c : ℝ} (h : Tendsto (fun x => x * f x) atTop (𝓝 c)) : Tendsto f atTop (𝓝 0) := by
  have := h.div_atTop tendsto_id
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [id]; field_simp

lemma Gc_lim (n : ℕ) : Tendsto (fun x => x * Gc n x) atTop (𝓝 0) := by
  have f1 := tend_zero_of_mul (Fc_lim n)
  have f2 := tend_zero_of_mul (Fc_lim (n+1))
  push_cast at f2
  have d : Tendsto (fun x => Dc n x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x => 2*((n:ℝ)+1)*Fc (n+1) x - 2*n*Fc n x) atTop (𝓝 0) := by
      simpa using (f2.const_mul (2*((n:ℝ)+1))).sub (f1.const_mul (2*(n:ℝ)))
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx using Dc_nonneg _ hx
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      rw [← S3 _ hx]; linarith [Dc_nonneg ((n:ℝ)+1) hx]
  have h2 : Tendsto (fun x => n * Fc n x + Dc n x/2) atTop (𝓝 0) := by
    simpa using (f1.const_mul (n:ℝ)).add (d.div_const 2)
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  unfold Gc; field_simp

lemma Cz_lim (m : ℕ) : Tendsto (fun x => x * (Jz m x * Jz (m+1) x + Yz m x * Yz (m+1) x)) atTop (𝓝 0) := by
  have h1 := Nz_lim m
  have h2 := Nz_lim (m+1)
  push_cast at h2
  have h3 : Tendsto (fun x => Real.sqrt ((x * Nz m x) * (x * Nz (m+1) x) - Wc^2)) atTop (𝓝 0) := by
    have := ((h1.mul h2).sub_const (Wc^2)).sqrt
    rwa [show Wc*Wc - Wc^2 = 0 by ring, Real.sqrt_zero] at this
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  apply le_of_eq
  rw [← wr m hx]; unfold Nz; ring

/-- Nicholson's formula, up to the constant. -/
lemma nicholson (m : ℕ) {x : ℝ} (hx : 0 < x) : Nz m x = Wc/kap * Fc m x ∧ Nz (m+1) x = Wc/kap * Fc (m+1) x := by
  set c := Wc/kap with hc
  have hk := kap_pos
  have hJ := Jz_pair m
  have hY := Yz_pair m
  have ht := (hJ.tri.add hY.tri 1).add (Fc_tri m) (-c)
  have l1 : Tendsto (fun x => x * ((Jz m x^2 + 1 * Yz m x^2) + (-c) * Fc m x)) atTop (𝓝 0) := by
    have := (Nz_lim m).add ((Fc_lim m).const_mul (-c))
    rw [show Wc + -c*kap = 0 by rw [hc]; field_simp; ring] at this
    refine this.congr fun x => ?_
    unfold Nz; ring
  have l3 : Tendsto (fun x => x * ((Jz (m+1) x^2 + 1 * Yz (m+1) x^2) + (-c) * Fc (m+1) x)) atTop (𝓝 0) := by
    have := (Nz_lim (m+1)).add ((Fc_lim (m+1)).const_mul (-c))
    rw [show Wc + -c*kap = 0 by rw [hc]; field_simp; ring] at this
    push_cast at this
    refine this.congr fun x => ?_
    unfold Nz; ring
  have l2 : Tendsto (fun x => x * ((Jz m x * Jz (m+1) x + 1 * (Yz m x * Yz (m+1) x)) + (-c) * Gc m x)) atTop (𝓝 0) := by
    have := (Cz_lim m).add ((Gc_lim m).const_mul (-c))
    simp only [mul_zero, add_zero] at this
    refine this.congr fun x => ?_
    ring
  have b1 := (Nz_lim m).eventually (gt_mem_nhds (lt_add_one Wc))
  have b2 := (Nz_lim (m+1)).eventually (gt_mem_nhds (lt_add_one Wc))
  push_cast at b2
  have bb : ∀ᶠ x in atTop, 0 < x ∧ x * Nz m x < Wc + 1 ∧ x * Nz (m+1) x < Wc + 1 :=
    (eventually_gt_atTop 0).and (b1.and b2)
  have hW := Wc_pos
  have TJ := T_zero ht hJ l1 l2 l3 (2*(Wc+1)) (bb.mono fun y hy => by
    obtain ⟨p, q, r⟩ := hy; unfold Nz at q r
    constructor <;> nlinarith [mul_nonneg p.le (sq_nonneg (Yz m y)), mul_nonneg p.le (sq_nonneg (Yz (m+1) y))]) hx
  have TY := T_zero ht hY l1 l2 l3 (2*(Wc+1)) (bb.mono fun y hy => by
    obtain ⟨p, q, r⟩ := hy; unfold Nz at q r
    constructor <;> nlinarith [mul_nonneg p.le (sq_nonneg (Jz m y)), mul_nonneg p.le (sq_nonneg (Jz (m+1) y))]) hx
  have TS := T_zero ht (hJ.add hY) l1 l2 l3 (2*(Wc+1)) (bb.mono fun y hy => by
    obtain ⟨p, q, r⟩ := hy; unfold Nz at q r
    constructor <;> nlinarith [mul_nonneg p.le (sq_nonneg (Jz m y - Yz m y)), mul_nonneg p.le (sq_nonneg (Jz (m+1) y - Yz (m+1) y))]) hx
  have w := wr m hx
  have w0 : Jz (m+1) x * Yz m x - Jz m x * Yz (m+1) x ≠ 0 := by
    intro h; rw [h] at w; simp at w; linarith
  unfold Nz
  generalize Jz m x = a at *
  generalize Jz (m+1) x = b at *
  generalize Yz m x = p at *
  generalize Yz (m+1) x = q at *
  generalize Fc m x = f1 at *
  generalize Fc (m+1) x = f3 at *
  generalize Gc m x = f2 at *
  constructor
  · have : (a^2 + p^2 - c*f1) * (b*p - a*q)^2 = 0 := by
      linear_combination (p^2 + a*p) * TJ + (a^2 + a*p) * TY - a*p * TS
    have := (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 w0)
    linarith
  · have : (b^2 + q^2 - c*f3) * (b*p - a*q)^2 = 0 := by
      linear_combination (q^2 + b*q) * TJ + (b^2 + b*q) * TY - b*q * TS
    have := (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 w0)
    linarith

lemma Fc_pos (n : ℝ) {x : ℝ} (hx : 0 < x) : 0 < Fc n x := Lam_pos (Adm.cosh _) hx fun t => Real.cosh_pos (2 * n * t)

lemma tangent {x m s z : ℝ} (hx : 0 < x) (hs : 1 ≤ s) (hz : 1 ≤ z) :
    z^2 + m*(z^2-1) - x/2*(z^3 - 1/z) ≤
    -((x/2*(s^3-1/s) - m*(s^2-1) - s^2) + (x/2*(3*s/2 + 1/(2*s^3)) - (m+1))*(z^2 - s^2)) := by
  have h0 : 0 < s := by linarith
  have h1 : 0 < z := by linarith
  have key : z^3 - 1/z - (s^3-1/s) - (3*s/2 + 1/(2*s^3))*(z^2-s^2) = (z-s)^2 * (z + s/2 - (z+2*s)/(2*z*s^3)) := by
    field_simp; ring
  have h2 : (z+2*s)/(2*z*s^3) ≤ z + s/2 := by
    rw [div_le_iff₀ (by positivity)]
    have e1 : 1 ≤ s^3 := one_le_pow₀ hs
    have e2 : 1 ≤ s^4 := one_le_pow₀ hs
    have e3 : s ≤ s^4 := by nlinarith
    have : z ≤ z*z := by nlinarith
    have e5 : z + 2*s ≤ 2*(z*z)*s^3 + z * s^4 := by
      have : s ≤ s^3 := by nlinarith [sq_nonneg s]
      have t1 : z*z*1 ≤ z*z*s^3 := by gcongr
      have t2 : 1*s ≤ z*z*s^3 := by
        have : 1 ≤ z*z := by nlinarith
        gcongr
      have t3 : 1 * s ≤ z*s^4 := by gcongr
      linarith
    nlinarith
  have h3 : 0 ≤ (z-s)^2 * (z + s/2 - (z+2*s)/(2*z*s^3)) := mul_nonneg (sq_nonneg _) (by linarith)
  rw [← key] at h3
  nlinarith [mul_nonneg hx.le h3]

lemma keyF (m : ℕ) {x s : ℝ} (hx : 0 < x) (hs : 1 ≤ s) (h : Fc (m+1) x = s^2 * Fc m x) :
    x * (s^4-1) ≤ 2*s*((m+1)*s^2 - m) := by
  have h0 : 0 < s := by linarith
  set f0 := x/2*(s^3-1/s) - m*(s^2-1) - s^2 with hf0
  set c := x/2*(3*s/2 + 1/(2*s^3)) - (m+1) with hc
  have suff : f0 ≤ 0 := by
    rcases le_total 0 c with hc0 | hc0
    · have ac : Adm (fun t => Real.cosh (2*m*t)) := Adm.cosh _
      have as : Adm (fun t => Real.sinh (2*m*t)) := Adm.sinh _
      have ae : Adm Real.exp := by simpa using Adm.exp 1
      have ah : Adm (fun t => Real.exp t * Real.cosh (2*m*t)) := ae.mul ac
      have ah' : Adm (fun t => Real.exp t * (Real.cosh (2*m*t) + (2*m) * Real.sinh (2*m*t))) := ae.mul (ac.add (as.smul _))
      have p := parts0 (h := fun t => Real.exp t * Real.cosh (2*m*t))
        (h' := fun t => Real.exp t * (Real.cosh (2*m*t) + (2*m) * Real.sinh (2*m*t))) (fun t => by
          have := (Real.hasDerivAt_exp t).mul (((hasDerivAt_id t).const_mul (2*(m:ℝ))).cosh)
          refine this.congr_deriv ?_; simp only [id]; ring) ah ah' hx
      have q := Lam_le_Del (Adm.cosh1.mul ah) hx (fun t _ => by
        have := Real.cosh_pos t; have := Real.cosh_pos (2*m*t); have := Real.exp_pos t; positivity)
      rw [← p] at q
      have ap := (Adm.cosh1.mul ah).add (Adm.sinh1.mul ah')
      have aq := (Adm.sinh1.smul (2*x)).mul (Adm.cosh1.mul ah)
      have aP : Adm (fun t => Real.exp (2*t) * Real.cosh (2*m*t)) := (Adm.exp 2).mul ac
      have r : Lam (fun t => ((Real.cosh t * (Real.exp t * Real.cosh (2*m*t)) + Real.sinh t * (Real.exp t * (Real.cosh (2*m*t) + (2*m) * Real.sinh (2*m*t))))) + (c*s^2 - f0) * (-1) * Real.cosh (2*m*t) + c * (Real.exp (2*t) * Real.cosh (2*m*t))) x ≤ Lam (fun t => 2*x*Real.sinh t * (Real.cosh t * (Real.exp t * Real.cosh (2*m*t)))) x := by
        refine Lam_mono ((ap.add (ac.smul _)).add (aP.smul _)) aq hx fun t ht => ?_
        have hz : 1 ≤ Real.exp t := Real.one_le_exp ht.le
        have tg := tangent (m := m) hx hs hz
        rw [← hf0, ← hc] at tg
        have e2 : Real.exp (2*t) = Real.exp t ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        have ec : Real.cosh t = (Real.exp t + 1/Real.exp t)/2 := by rw [Real.cosh_eq, Real.exp_neg]; ring
        have es : Real.sinh t = (Real.exp t - 1/Real.exp t)/2 := by rw [Real.sinh_eq, Real.exp_neg]; ring
        have sc := sinh_le_cosh (2*m*t)
        have cp := Real.cosh_pos (2*m*t)
        rw [e2, ec, es]
        generalize Real.exp t = z at *
        generalize Real.cosh (2*m*t) = u at *
        generalize Real.sinh (2*m*t) = v at *
        have hz0 : 0 < z := by linarith
        have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
        have E1 : (z + 1/z)/2 * (z*u) + (z - 1/z)/2 * (z * (u + 2*m*v)) = z^2*u + m*(z^2-1)*v := by field_simp; ring
        have E2 : 2*x*((z - 1/z)/2) * ((z + 1/z)/2 * (z*u)) = x/2*(z^3 - 1/z)*u := by field_simp; ring
        rw [E1, E2]
        have hzz : 0 ≤ m*(z^2-1) := mul_nonneg hm (by nlinarith)
        have k1 := mul_le_mul_of_nonneg_left sc hzz
        have k2 := mul_le_mul_of_nonneg_right tg cp.le
        linarith
      rw [Lam_add (ap.add (ac.smul _)) (aP.smul _) hx, Lam_add ap (ac.smul _) hx, Lam_smul, Lam_smul] at r
      have P : Fc (m+1) x ≤ Lam (fun t => Real.exp (2*t) * Real.cosh (2*m*t)) x := by
        refine Lam_mono (Adm.cosh _) aP hx fun t ht => ?_
        rw [show 2*((m:ℝ)+1)*t = 2*t + 2*m*t by ring, Real.cosh_add]
        have e1 : Real.exp (2*t) = Real.cosh (2*t) + Real.sinh (2*t) := by rw [Real.cosh_add_sinh]
        have sc := sinh_le_cosh (2*m*t)
        have : 0 < Real.sinh (2*t) := Real.sinh_pos_iff.mpr (by linarith)
        rw [e1]; nlinarith
      rw [h] at P
      have Fp := Fc_pos m hx
      change _ + (c*s^2 - f0)*(-1) * Fc m x + _ ≤ _ at r
      have : 0 ≤ -f0 * Fc m x := by nlinarith [mul_le_mul_of_nonneg_left P hc0]
      by_contra hcon
      push Not at hcon
      nlinarith
    · have e1 : s + 1/s ≤ 3*s/2 + 1/(2*s^3) := by
        have : 3*s/2 + 1/(2*s^3) - (s+1/s) = (s^2-1)^2/(2*s^3) := by field_simp; ring
        have : 0 ≤ (s^2-1)^2/(2*s^3) := by positivity
        linarith
      have e2 : x/2*(s+1/s) ≤ m+1 := by
        have : x/2*(s+1/s) ≤ x/2*(3*s/2 + 1/(2*s^3)) := by gcongr
        linarith
      have e3 : s^3 - 1/s = (s^2-1)*(s+1/s) := by field_simp; ring
      have e4 : 0 ≤ s^2-1 := by nlinarith
      rw [hf0, e3]
      nlinarith [mul_le_mul_of_nonneg_left e2 e4]
  have : x*(s^4-1) = 2*s*(f0 + m*(s^2-1) + s^2) := by rw [hf0]; field_simp; ring
  rw [this]; nlinarith

lemma Nz_pos (m : ℕ) {x : ℝ} (hx : 0 < x) : 0 < Nz m x := by
  rw [(nicholson m hx).1]; have := Wc_pos; have := kap_pos; have := Fc_pos m hx; positivity

lemma Nz_mono (m : ℕ) {x : ℝ} (hx : 0 < x) : Nz m x ≤ Nz (m+1) x := by
  rw [(nicholson m hx).1, (nicholson m hx).2]
  have := Wc_pos; have := kap_pos
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Lam_mono (Adm.cosh _) (Adm.cosh _) hx fun t ht => ?_
  rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  nlinarith

lemma keyN (m : ℕ) {x s : ℝ} (hx : 0 < x) (hs : 1 ≤ s) (h : Nz (m+1) x = s^2 * Nz m x) :
    x * (s^4-1) ≤ 2*s*((m+1)*s^2 - m) := by
  apply keyF m hx hs
  rw [(nicholson m hx).1, (nicholson m hx).2] at h
  have := Wc_pos; have := kap_pos
  have hc : Wc/kap ≠ 0 := by positivity
  apply mul_left_cancel₀ hc
  linarith

noncomputable def Bz (m : ℕ) (x : ℝ) : ℝ := E (m:ℤ) x + (-1:ℝ)^(m:ℤ) * E (-(m:ℤ)) x

lemma brk_lower (m : ℕ) {t : ℝ} (_ : 0 ≤ t) :
    2 * Real.sinh (m*t) ≤ Real.exp (m*t) + (-1:ℝ)^m * Real.exp (-(m:ℝ)*t) := by
  have h : -1 ≤ (-1:ℝ)^m := by rcases neg_one_pow_eq_or ℝ m with h | h <;> norm_num [h]
  rw [Real.sinh_eq, neg_mul]
  have := Real.exp_pos (-(m*t))
  nlinarith

lemma Bz_eq (m : ℕ) {x : ℝ} (hx : 0 < x) : Bz m x =
    ∫ t in Ioi (0:ℝ), (Real.exp (m*t) + (-1:ℝ)^m * Real.exp (-(m:ℝ)*t)) * Real.exp (-(x * Real.sinh t)) := by
  unfold Bz E
  rw [← integral_const_mul]
  have e := integral_add (E_int m hx) ((E_int (-m) hx).const_mul ((-1:ℝ)^m))
  simp only [Int.cast_natCast, zpow_natCast]
  rw [← e]
  congr 1; ext t; ring

lemma brk_int (m : ℕ) {x : ℝ} (hx : 0 < x) : IntegrableOn (fun t : ℝ =>
    (Real.exp (m*t) + (-1:ℝ)^m * Real.exp (-(m:ℝ)*t)) * Real.exp (-(x * Real.sinh t))) (Ioi 0) := by
  refine ((E_int m hx).add ((E_int (-m) hx).const_mul ((-1:ℝ)^m))).congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply]; ring

lemma Bz_lower (m : ℕ) {x T c : ℝ} (hx : 0 < x) (hT : 1 ≤ T) (hc : 0 ≤ c)
    (h : ∀ t ≥ 1, c ≤ Real.exp (m*t) + (-1:ℝ)^m * Real.exp (-(m:ℝ)*t)) :
    c * (T-1) * Real.exp (-(x * Real.sinh T)) ≤ Bz m x := by
  rw [Bz_eq m hx]
  have nn : ∀ t ∈ Ioi (0:ℝ), 0 ≤ (Real.exp (m*t) + (-1:ℝ)^m * Real.exp (-(m:ℝ)*t)) * Real.exp (-(x * Real.sinh t)) := by
    intro t ht
    have ht : 0 < t := ht
    refine mul_nonneg (le_trans ?_ (brk_lower m ht.le)) (Real.exp_pos _).le
    have : 0 ≤ Real.sinh (m*t) := Real.sinh_nonneg_iff.mpr (by positivity)
    linarith
  have sub : Ioc 1 T ⊆ Ioi (0:ℝ) := fun t ht => lt_trans one_pos ht.1
  calc c * (T-1) * Real.exp (-(x * Real.sinh T)) = ∫ t in Ioc 1 T, c * Real.exp (-(x * Real.sinh T)) := by
        rw [setIntegral_const]
        simp [Measure.real, hT]; ring
    _ ≤ ∫ t in Ioc 1 T, (Real.exp (m*t) + (-1:ℝ)^m * Real.exp (-(m:ℝ)*t)) * Real.exp (-(x * Real.sinh t)) := by
        refine setIntegral_mono_on continuous_const.integrableOn_Ioc ((brk_int m hx).mono_set sub) measurableSet_Ioc fun t ht => ?_
        have h1 := h t ht.1.le
        have h2 : Real.sinh t ≤ Real.sinh T := Real.sinh_le_sinh.mpr ht.2
        gcongr
        exact hc.trans h1
    _ ≤ _ := setIntegral_mono_set (brk_int m hx)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ nn)) (LE.le.eventuallyLE sub)

lemma brk_two (m : ℕ) : ∀ t ≥ 1, (2:ℝ) ≤ Real.exp (m*t) + (-1:ℝ)^m * Real.exp (-(m:ℝ)*t) := by
  intro t ht
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp; norm_num
  · refine le_trans ?_ (brk_lower m (by linarith))
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    have : 1 ≤ m*t := by nlinarith
    have : m*t ≤ Real.sinh (m*t) := Real.self_le_sinh_iff.mpr (by linarith)
    linarith

lemma brk_m (m : ℕ) : ∀ t ≥ 1, 2*(m:ℝ) ≤ Real.exp (m*t) + (-1:ℝ)^m * Real.exp (-(m:ℝ)*t) := by
  intro t ht
  refine le_trans ?_ (brk_lower m (by linarith))
  have hm' : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have : m ≤ m*t := by nlinarith
  have : m*t ≤ Real.sinh (m*t) := Real.self_le_sinh_iff.mpr (by positivity)
  linarith

lemma Yz_le (m : ℕ) (x : ℝ) : Yz m x ≤ 1 - Bz m x / Real.pi := by
  have h := (abs_le.mp (Ls_abs_le (m:ℤ) x)).2
  have hp := Real.pi_pos
  unfold Yz Bz
  rw [sub_div]
  have : Ls (m:ℤ) x / Real.pi ≤ 1 := (div_le_one hp).mpr h
  linarith

lemma Bz_nonneg (m : ℕ) {x : ℝ} (hx : 0 < x) : 0 ≤ Bz m x := by
  have := Bz_lower m hx le_rfl (c := 2) (by norm_num) (brk_two m)
  simpa using this

lemma Yz_le_one (m : ℕ) {x : ℝ} (hx : 0 < x) : Yz m x ≤ 1 := by
  have := Yz_le m x
  have : 0 ≤ Bz m x / Real.pi := div_nonneg (Bz_nonneg m hx) Real.pi_pos.le
  linarith

lemma Y_small (m : ℕ) (M : ℝ) (hM : 0 ≤ M) : ∃ δ > 0, ∀ x, 0 < x → x ≤ δ → Yz m x ≤ -M := by
  have hp := Real.pi_pos
  set T := 1 + (M+1)*Real.pi*Real.exp 1/2 with hT
  have hT1 : 1 ≤ T := by rw [hT]; have : 0 ≤ (M+1)*Real.pi*Real.exp 1/2 := by positivity
                         linarith
  have hs : 0 < Real.sinh T := Real.sinh_pos_iff.mpr (by linarith)
  refine ⟨1/Real.sinh T, by positivity, fun x hx hxd => ?_⟩
  have h1 := Bz_lower m hx hT1 (c := 2) (by norm_num) (brk_two m)
  have h2 : Real.exp (-1) ≤ Real.exp (-(x * Real.sinh T)) := by
    apply Real.exp_le_exp.mpr
    have := (le_div_iff₀ hs).mp hxd
    linarith
  have h3 : (M+1)*Real.pi ≤ Bz m x := by
    have e : (M+1)*Real.pi = 2*(T-1)*Real.exp (-1) := by
      have : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
      rw [hT]; linear_combination (-(M+1)*Real.pi) * this
    rw [e]
    refine le_trans ?_ h1
    have : 0 ≤ T - 1 := by linarith
    gcongr
  have h4 := Yz_le m x
  have : M+1 ≤ Bz m x / Real.pi := (le_div_iff₀ hp).mpr h3
  linarith

lemma Y_large (x : ℝ) : ∃ m : ℕ, ∀ z, 0 < z → z ≤ x → Yz m z < 0 := by
  have hp := Real.pi_pos
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.pi * Real.exp (x * Real.sinh 2))
  refine ⟨m, fun z hz hzx => ?_⟩
  have h1 := Bz_lower m hz (T := 2) (by norm_num) (c := 2*m) (by positivity) (brk_m m)
  have hs : 0 < Real.sinh 2 := Real.sinh_pos_iff.mpr (by norm_num)
  have h2 : Real.exp (-(x * Real.sinh 2)) ≤ Real.exp (-(z * Real.sinh 2)) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have h3 : Real.exp (x * Real.sinh 2) * Real.exp (-(x * Real.sinh 2)) = 1 := by rw [← Real.exp_add]; simp
  have h4 : Real.pi < Bz m z := by
    have p := Real.exp_pos (-(x * Real.sinh 2))
    have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have a1 := mul_lt_mul_of_pos_right hm p
    have a2 := mul_le_mul_of_nonneg_left h2 m0
    have a3 : 0 ≤ m * Real.exp (-(z * Real.sinh 2)) := by positivity
    rw [mul_assoc, h3] at a1
    nlinarith
  have h5 := Yz_le m z
  have : 1 < Bz m z / Real.pi := (one_lt_div hp).mpr h4
  linarith

lemma Yz_cont (m : ℤ) {x : ℝ} (hx : 0 < x) : ContinuousAt (Yz m) x := (Yz_deriv m hx).continuousAt
lemma Jz_cont (m : ℤ) : Continuous (Jz m) := continuous_iff_continuousAt.mpr fun x => (Jz_deriv m x).continuousAt

/-- J > 0 where Y < 0 -/
lemma J_pos (m : ℕ) {x : ℝ} (hY : ∀ z, 0 < z → z < x → Yz m z < 0) : ∀ z, 0 < z → z < x → 0 < Jz m z := by
  intro z hz hzx
  have hW := Wc_pos
  have anti : StrictAntiOn (fun t => Jz m t / Yz m t) (Ioo 0 x) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo 0 x)
    · intro t ht
      exact ((Jz_cont m).continuousAt.div (Yz_cont m ht.1) (hY t ht.1 ht.2).ne).continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      have hy := hY t ht.1 ht.2
      have hd := ((Jz_pair m t ht.1).1.div (Yz_pair m t ht.1).1 hy.ne).deriv
      have w := wr m ht.1
      have ht0 := ht.1
      have e : (m/t * Jz m t - Jz (m+1) t) * Yz m t - Jz m t * (m/t * Yz m t - Yz (m+1) t) = -(Wc/t) := by
        rw [← w]; field_simp; ring
      change deriv (Jz m / Yz m) t < 0
      rw [hd, e]
      have : 0 < Yz m t ^ 2 := sq_pos_of_neg hy
      have : 0 < Wc/t := by positivity
      apply div_neg_of_neg_of_pos <;> linarith
  have hhalf : Jz m (z/2) / Yz m (z/2) ≤ 0 := by
    by_contra hcon
    push Not at hcon
    set r := Jz m (z/2) / Yz m (z/2) with hr
    obtain ⟨δ, hδ, h⟩ := Y_small m (2/r) (by positivity)
    set w := min δ (z/4) with hw
    have w0 : 0 < w := lt_min hδ (by linarith)
    have w1 : w ≤ z/4 := min_le_right _ _
    have hy := h w w0 (min_le_left _ _)
    have hlt := anti (⟨w0, by linarith⟩ : w ∈ Ioo 0 x) (⟨by linarith, by linarith⟩ : z/2 ∈ Ioo 0 x) (by linarith)
    change r < Jz m w / Yz m w at hlt
    have hp : 0 < 2/r := by positivity
    have hyn : Yz m w < 0 := by linarith
    rw [lt_div_iff_of_neg hyn] at hlt
    have hj := (abs_le.mp (Jz_abs_le m w)).1
    have : r * Yz m w ≤ r * (-(2/r)) := mul_le_mul_of_nonneg_left hy hcon.le
    have e : r * (-(2/r)) = -2 := by field_simp
    linarith
  have hlt := anti (⟨by linarith, by linarith⟩ : z/2 ∈ Ioo 0 x) (⟨hz, hzx⟩ : z ∈ Ioo 0 x) (by linarith)
  have hn : Jz m z / Yz m z < 0 := lt_of_lt_of_le hlt hhalf
  have hy := hY z hz hzx
  by_contra hcon
  push Not at hcon
  have := div_nonneg_of_nonpos hcon hy.le
  linarith

lemma pow_deriv {m : ℕ} {Z Zp : ℝ → ℝ} (h : Pair m Z Zp) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => t^(m+1) * Zp t) (t^(m+1) * Z t) t := by
  refine ((hasDerivAt_pow (m+1) t).mul (h t ht).2).congr_deriv ?_
  push_cast; field_simp; ring

lemma Jp_pos (m : ℕ) {x : ℝ} (hJ : ∀ z, 0 < z → z < x → 0 < Jz m z) : ∀ z, 0 < z → z ≤ x → 0 < Jz (m+1) z := by
  intro z hz hzx
  have mono : StrictMonoOn (fun t => t^(m+1) * Jz (m+1) t) (Icc 0 z) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 z)
    · exact (Continuous.mul (by fun_prop) (Jz_cont _)).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      rw [(pow_deriv (Jz_pair m) ht.1).deriv]
      have := hJ t ht.1 (by linarith [ht.2])
      have := ht.1
      positivity
  have := mono (⟨le_rfl, hz.le⟩ : (0:ℝ) ∈ Icc 0 z) (⟨hz.le, le_rfl⟩ : z ∈ Icc 0 z) hz
  simp at this
  by_contra hcon
  push Not at hcon
  have : z^(m+1) * Jz (m+1) z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hcon
  linarith

lemma Yp_neg (m : ℕ) {x : ℝ} (hY : ∀ z, 0 < z → z < x → Yz m z < 0) : ∀ z, 0 < z → z ≤ x → Yz (m+1) z < 0 := by
  intro z hz hzx
  have anti : StrictAntiOn (fun t => t^(m+1) * Yz (m+1) t) (Ioc 0 z) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc 0 z)
    · intro t ht
      exact (ContinuousAt.mul (by fun_prop) (Yz_cont _ ht.1)).continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      rw [(pow_deriv (Yz_pair m) ht.1).deriv]
      have := hY t ht.1 (by linarith [ht.2])
      have := ht.1
      exact mul_neg_of_pos_of_neg (by positivity) (hY t ht.1 (by linarith [ht.2]))
  have hhalf : (z/2)^(m+1) * Yz (m+1) (z/2) ≤ 0 := by
    by_contra hcon
    push Not at hcon
    set r := (z/2)^(m+1) * Yz (m+1) (z/2) with hr
    set w := min (min r 1) (z/4) with hw
    have w0 : 0 < w := lt_min (lt_min hcon one_pos) (by linarith)
    have w1 : w ≤ z/4 := min_le_right _ _
    have w2 : w ≤ r := (min_le_left _ _).trans (min_le_left _ _)
    have w3 : w ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hlt := anti (⟨w0, by linarith⟩ : w ∈ Ioc 0 z) (⟨by linarith, by linarith⟩ : z/2 ∈ Ioc 0 z) (by linarith)
    change r < w^(m+1) * Yz (m+1) w at hlt
    have h1 := Yz_le_one (m+1) w0
    push_cast at h1
    have h2 : w^(m+1) ≤ w := by
      rw [pow_succ]; exact mul_le_of_le_one_left w0.le (pow_le_one₀ w0.le w3)
    have : w^(m+1) * Yz (m+1) w ≤ w^(m+1) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hlt := anti (⟨by linarith, by linarith⟩ : z/2 ∈ Ioc 0 z) (⟨hz, le_rfl⟩ : z ∈ Ioc 0 z) (by linarith)
  have hn : z^(m+1) * Yz (m+1) z < 0 := lt_of_lt_of_le hlt hhalf
  by_contra hcon
  push Not at hcon
  have : 0 ≤ z^(m+1) * Yz (m+1) z := mul_nonneg (by positivity) hcon
  linarith

/-- Y has a positive zero -/
lemma Y_zero (m : ℕ) : ∃ z, 0 < z ∧ Yz m z = 0 := by
  by_contra hcon
  push Not at hcon
  have hY : ∀ z, 0 < z → Yz m z < 0 := by
    intro z hz
    by_contra hc
    push Not at hc
    obtain ⟨δ, hδ, h⟩ := Y_small m 1 zero_le_one
    set w := min δ z with hw
    have w0 : 0 < w := lt_min hδ hz
    have hy := h w w0 (min_le_left _ _)
    have : (0:ℝ) ∈ Icc (Yz m w) (Yz m z) := ⟨by linarith, hc⟩
    obtain ⟨y, hy1, hy2⟩ := intermediate_value_Icc (min_le_right δ z) (fun t ht => (Yz_cont m (lt_of_lt_of_le w0 ht.1)).continuousWithinAt) this
    exact hcon y (lt_of_lt_of_le w0 hy1.1) hy2
  have hJ : ∀ z, 0 < z → 0 < Jz m z := fun z hz => J_pos m (x := z+1) (fun t ht _ => hY t ht) z hz (by linarith)
  obtain ⟨C, hC⟩ := D1 m
  obtain ⟨C', hC'⟩ := D2 m
  have hW := Wc_pos
  have hl := Nz_lim m
  have b1 := hl.eventually (lt_mem_nhds (show Wc/4 < Wc by linarith))
  -- J + Y tends to zero
  have hJY : Tendsto (fun x => Jz m x + Yz m x) atTop (𝓝 0) := by
    have hN := tend_zero_of_mul hl
    have h1 : Tendsto (fun x => Real.sqrt (2 * Nz m x)) atTop (𝓝 0) := by
      have := (hN.const_mul 2).sqrt; simpa using this
    refine squeeze_zero_norm (fun x => ?_) h1
    rw [Real.norm_eq_abs]; apply Real.abs_le_sqrt; unfold Nz
    nlinarith [sq_nonneg (Jz m x - Yz m x)]
  set c := Real.sqrt (Wc/4) with hc
  have hc0 : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have b2 : ∀ᶠ x : ℝ in atTop, (|C| + |C'|) * 2 / c ≤ Real.sqrt x := by
    exact Real.tendsto_sqrt_atTop.eventually_ge_atTop _
  obtain ⟨X, hX⟩ := (b1.and (b2.and (eventually_ge_atTop (1:ℝ)))).exists_forall_of_atTop
  have hX1 : 1 ≤ X := (hX X le_rfl).2.2
  have mono : MonotoneOn (fun x => Jz m x + Yz m x - c * Real.sqrt x) (Ici X) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici X)
    · intro t ht
      have ht0 : 0 < t := by have : X ≤ t := ht; linarith
      exact (((Jz_cont m).continuousAt.add (Yz_cont m ht0)).sub (by fun_prop)).continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := by have : X < t := ht; linarith
      exact ((((Jz_pair m t ht0).1.add (Yz_pair m t ht0).1).sub ((Real.hasDerivAt_sqrt ht0.ne').const_mul c)).differentiableAt).differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hXt : X < t := ht
      have ht0 : 0 < t := by linarith
      have hd := (((Jz_pair m t ht0).1.add (Yz_pair m t ht0).1).sub ((Real.hasDerivAt_sqrt ht0.ne').const_mul c)).deriv
      change 0 ≤ deriv ((Jz m + Yz m) - fun x => c * Real.sqrt x) t
      rw [hd]
      obtain ⟨x1, x2, x3⟩ := hX t hXt.le
      have d1 := (abs_le.mp (hC t x3)).1
      have d2 := (abs_le.mp (hC' t x3)).1
      have hy := hY t ht0
      have hj := hJ t ht0
      have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
      have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
      have hcs : c^2 = Wc/4 := Real.sq_sqrt (by linarith)
      -- J - Y ≥ c / sqrt t
      have k1 : c ≤ Real.sqrt t * (Jz m t - Yz m t) := by
        apply le_of_sq_le_sq _ (by nlinarith)
        rw [mul_pow, hsq, hcs]
        unfold Nz at x1
        nlinarith [mul_pos hj (neg_pos.mpr hy)]
      set s := Real.sqrt t with hs
      have x2' : (|C| + |C'|) * 2 ≤ c * s := by
        have := (div_le_iff₀ hc0).mp x2; linarith
      have e1 : c / s ≤ Jz m t - Yz m t := (div_le_iff₀ hs0).mpr (by linarith)
      have e2 : C/t + C'/t ≤ c/(2*s) := by
        rw [← add_div, ← hsq, div_le_div_iff₀ (by positivity) (by positivity)]
        have a1 := le_abs_self C
        have a2 := le_abs_self C'
        nlinarith [mul_le_mul_of_nonneg_right x2' hs0.le]
      have e3 : c * (1/(2*s)) = c/(2*s) := by ring
      have e4 : c / s = c/(2*s) + c/(2*s) := by field_simp; norm_num
      rw [e3]
      linarith
  have : ∀ᶠ x in atTop, Jz m x + Yz m x - c * Real.sqrt x < Jz m X + Yz m X - c * Real.sqrt X := by
    have : Tendsto (fun x => Jz m x + Yz m x - c * Real.sqrt x) atTop atBot := by
      have h1 := Real.tendsto_sqrt_atTop.const_mul_atTop hc0
      exact hJY.add_atBot (tendsto_neg_atTop_atBot.comp h1)
    exact this.eventually_lt_atBot _
  obtain ⟨x, hx1, hx2⟩ := (this.and (eventually_ge_atTop X)).exists
  have := mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx2) hx2
  simp only at this
  linarith

noncomputable def Iz (m : ℤ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, t * Jz m t ^ 2

lemma lommel (m : ℕ) (x : ℝ) : Iz m x = (x^2 * Jz m x^2 + x^2 * Jz (m+1) x^2 - 2*m*x*(Jz m x*Jz (m+1) x))/2 := by
  unfold Iz
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (f := fun x => (x^2 * Jz m x^2 + x^2 * Jz (m+1) x^2 - 2*m*x*(Jz m x*Jz (m+1) x))/2)
    (f' := fun t => t * Jz m t ^ 2) (fun t _ => by
      have a := Jz_deriv m t
      have b := Jz_deriv (m+1) t
      have r1 := Jz_rec m t
      have r2 := Jz_rec (m+1) t
      rw [show (m:ℤ)+1-1 = m by ring] at b r2
      push_cast at r1 r2
      have := ((((hasDerivAt_pow 2 t).mul (a.pow 2)).add ((hasDerivAt_pow 2 t).mul (b.pow 2))).sub
        (((hasDerivAt_id t).const_mul (2*(m:ℝ))).mul (a.mul b))).div_const 2
      refine this.congr_deriv ?_
      simp only [id, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      linear_combination (t * Jz m t - m * Jz (m+1) t)/2 * r1 - (t * Jz (m+1) t - m * Jz m t)/2 * r2)
    (by apply Continuous.intervalIntegrable; exact continuous_id.mul ((Jz_cont m).pow 2))
  rw [h]; simp

lemma Iz_succ (m : ℕ) {x : ℝ} (_hx : 0 < x) : Iz (m+1) x = Iz m x - x * Jz m x * Jz (m+1) x := by
  have h1 := lommel m x
  have h2 := lommel (m+1) x
  have r2 := Jz_rec (m+1) x
  rw [show (m:ℤ)+1-1 = m by ring] at r2
  push_cast at h2 r2
  rw [h1, h2]
  have e : x * Jz (m+1+1) x = 2*(m+1)*Jz (m+1) x - x * Jz m x := by linarith
  have e2 : x^2 * Jz (m+1+1) x^2 = (2*(m+1)*Jz (m+1) x - x * Jz m x)^2 := by rw [← e]; ring
  rw [e2]
  linear_combination (-((m:ℝ)+1) * Jz (m+1) x) * e

lemma Iz_pos (m : ℤ) {x : ℝ} (hx : 0 < x) (hJ : ∀ z, 0 < z → z < x → Jz m z ≠ 0) : 0 < Iz m x := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · apply Continuous.intervalIntegrable; exact continuous_id.mul ((Jz_cont m).pow 2)
  · intro t ht
    have := hJ t ht.1 ht.2
    have := ht.1
    positivity
  · exact hx

set_option maxHeartbeats 1000000 in
lemma ratio_lt (m : ℕ) {x : ℝ} (hx : 0 < x) (hJ : ∀ z, 0 < z → z ≤ x → 0 < Jz m z)
    (hJp : ∀ z, 0 < z → z ≤ x → 0 < Jz (m+1) z) : Jz m x^2 * Iz (m+1) x < Jz (m+1) x^2 * Iz m x := by
  have mono : StrictMonoOn (fun t => Jz (m+1) t / Jz m t) (Ioc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 x)
    · intro t ht
      exact ((Jz_cont _).continuousAt.div (Jz_cont _).continuousAt (hJ t ht.1 ht.2).ne').continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      have hj := hJ t ht.1 ht.2.le
      have hd := ((Jz_pair m t ht.1).2.div (Jz_pair m t ht.1).1 hj.ne').deriv
      change 0 < deriv (Jz (m+1) / Jz m) t
      rw [hd]
      apply div_pos _ (by positivity)
      have i1 := Iz_pos m ht.1 (fun z h1 h2 => (hJ z h1 (by linarith [ht.2])).ne')
      have i2 := Iz_pos (m+1) ht.1 (fun z h1 h2 => (hJp z h1 (by linarith [ht.2])).ne')
      rw [Iz_succ m ht.1] at i2
      rw [lommel] at i1 i2
      have t0 := ht.1
      have e : t^2 * ((Jz m t - (m+1)/t * Jz (m+1) t) * Jz m t - Jz (m+1) t * (m/t * Jz m t - Jz (m+1) t)) =
        t^2 * Jz m t^2 + t^2 * Jz (m+1) t^2 - (2*m+1) * t * (Jz m t * Jz (m+1) t) := by field_simp; ring
      have : 0 < t^2 * ((Jz m t - (m+1)/t * Jz (m+1) t) * Jz m t - Jz (m+1) t * (m/t * Jz m t - Jz (m+1) t)) := by
        rw [e]; linarith
      exact (mul_pos_iff_of_pos_left (by positivity)).mp this
  unfold Iz
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  have key : ∀ t, 0 < t → t < x → Jz m x^2 * (t * Jz (m+1) t^2) < Jz (m+1) x^2 * (t * Jz m t^2) := by
    intro t t0 tx
    have h := mono (⟨t0, tx.le⟩ : t ∈ Ioc 0 x) (⟨hx, le_rfl⟩ : x ∈ Ioc 0 x) tx
    simp only at h
    have a := hJ t t0 tx.le
    have b := hJ x hx le_rfl
    have c := hJp t t0 tx.le
    rw [div_lt_div_iff₀ a b] at h
    have : (Jz (m+1) t * Jz m x)^2 < (Jz (m+1) x * Jz m t)^2 := by
      apply pow_lt_pow_left₀ h (by positivity) (by norm_num)
    nlinarith
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hx
  · exact (continuous_const.mul (continuous_id.mul ((Jz_cont _).pow 2))).continuousOn
  · exact (continuous_const.mul (continuous_id.mul ((Jz_cont _).pow 2))).continuousOn
  · intro t ht
    rcases ht.2.lt_or_eq with h | h
    · exact (key t ht.1 h).le
    · subst h; apply le_of_eq; ring
  · exact ⟨x/2, ⟨by linarith, by linarith⟩, key _ (by linarith) (by linarith)⟩

lemma mono_key {m x p σ : ℝ} (hm : 0 ≤ m) (p1 : 1 ≤ p) (pσ : p < σ)
    (KX : x*(σ^4-1) ≤ 2*σ*((m+1)*σ^2-m)) : x*(p^4-1) < 2*p*((m+1)*p^2-m) := by
  have p0 : 0 < p := by linarith
  have σ0 : 0 < σ := by linarith
  have σ1 : 1 < σ := by linarith
  have P4 : 0 ≤ p^4-1 := by have := one_le_pow₀ p1 (n := 4); linarith
  have S4 : 0 < σ^4-1 := by have := one_lt_pow₀ σ1 (n := 4) (by norm_num); linarith
  -- multiply by σ^4 - 1
  have g1 : x*(σ^4-1)*(p^4-1) ≤ 2*σ*((m+1)*σ^2-m)*(p^4-1) := mul_le_mul_of_nonneg_right KX P4
  have g2 : 2*σ*((m+1)*σ^2-m)*(p^4-1) < 2*p*((m+1)*p^2-m)*(σ^4-1) := by
    have e : 2*p*((m+1)*p^2-m)*(σ^4-1) - 2*σ*((m+1)*σ^2-m)*(p^4-1) =
      2*m*((p^2-1)*(σ^2-1)*((σ-p)*(σ*p-1))) + 2*(σ^3*p^3*(σ-p) + (σ^3-p^3)) := by ring
    have t1 : 0 ≤ 2*m*((p^2-1)*(σ^2-1)*((σ-p)*(σ*p-1))) := by
      have a1 : 0 ≤ p^2-1 := by nlinarith
      have a2 : 0 ≤ σ^2-1 := by nlinarith
      have a3 : 0 ≤ σ-p := by linarith
      have a4 : 0 ≤ σ*p-1 := by nlinarith
      positivity
    have t2 : 0 < σ^3*p^3*(σ-p) := mul_pos (by positivity) (by linarith)
    have t3 : p^3 < σ^3 := pow_lt_pow_left₀ pσ p0.le (by norm_num)
    linarith
  have g3 : (x*(p^4-1))*(σ^4-1) < (2*p*((m+1)*p^2-m))*(σ^4-1) := by linarith
  exact lt_of_mul_lt_mul_right g3 S4.le

set_option maxHeartbeats 1000000 in
lemma alg {m x r a b I I' Nx Nxp Nr Nrp : ℝ} (hm : 0 ≤ m) (hx : 0 < x) (hr : x ≤ r) (ha : 0 < a) (hb : 0 < b)
    (hI : I = (x^2*a^2 + x^2*b^2 - 2*m*x*(a*b))/2) (hI' : I' = I - x*a*b) (I'pos : 0 < I')
    (hφ : a^2 * I' < b^2 * I) (px : 0 < Nx) (pr : 0 < Nr) (mx : Nx ≤ Nxp) (mr : Nr ≤ Nrp)
    (hY : b^2 * Nx < a^2 * Nxp)
    (kx : ∀ s ≥ 1, Nxp = s^2*Nx → x*(s^4-1) ≤ 2*s*((m+1)*s^2-m))
    (kr : ∀ s ≥ 1, Nrp = s^2*Nr → r*(s^4-1) ≤ 2*s*((m+1)*s^2-m)) :
    Nrp * I' < Nr * I := by
  set p := b/a with hp
  have p0 : 0 < p := by positivity
  have hb' : b = p*a := by rw [hp]; field_simp
  set u := x*(p+1/p)/2 - m - 1 with hu
  have eI' : I' = x*a*b*u := by rw [hI', hI, hu, hb']; field_simp; ring
  have eI : I = x*a*b*(u+1) := by rw [hI, hu, hb']; field_simp; ring
  have q0 : 0 < x*a*b := by positivity
  have u0 : 0 < u := by rw [eI'] at I'pos; exact (mul_pos_iff_of_pos_left q0).mp I'pos
  have hφ' : u < p^2*(u+1) := by
    rw [eI', eI, hb'] at hφ
    have : a^2*(x*a*(p*a))*u < a^2*(x*a*(p*a))*(p^2*(u+1)) := by linarith
    exact lt_of_mul_lt_mul_left this (by positivity)
  obtain ⟨s, hs1, hs⟩ : ∃ s ≥ 1, Nrp = s^2*Nr := ⟨Real.sqrt (Nrp/Nr), Real.one_le_sqrt.mpr ((one_le_div pr).mpr mr), by
    rw [Real.sq_sqrt (by rw [le_div_iff₀ pr]; linarith)]; field_simp⟩
  obtain ⟨σ, hσ1, hσ⟩ : ∃ s ≥ 1, Nxp = s^2*Nx := ⟨Real.sqrt (Nxp/Nx), Real.one_le_sqrt.mpr ((one_le_div px).mpr mx), by
    rw [Real.sq_sqrt (by rw [le_div_iff₀ px]; linarith)]; field_simp⟩
  have KR := kr s hs1 hs
  have KX := kx σ hσ1 hσ
  have pσ : p < σ := by
    rw [hσ, hb'] at hY
    have : (a^2*Nx)*p^2 < (a^2*Nx)*σ^2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) (lt_of_mul_lt_mul_left this (by positivity))
  suffices h : s^2*u < u+1 by
    rw [hs, eI', eI]
    have : (Nr*(x*a*b))*(s^2*u) < (Nr*(x*a*b))*(u+1) := mul_lt_mul_of_pos_left h (by positivity)
    linarith
  have s0 : 0 < s := by linarith
  rcases le_or_gt (p*s) 1 with c1 | c1
  · have : p^2*s^2 ≤ 1 := by rw [← mul_pow]; exact pow_le_one₀ (by positivity) c1
    have h1 : s^2*u < s^2*(p^2*(u+1)) := mul_lt_mul_of_pos_left hφ' (by positivity)
    have h2 : (p^2*s^2)*(u+1) ≤ 1*(u+1) := mul_le_mul_of_nonneg_right this (by linarith)
    linarith
  rcases lt_or_ge p s with c2 | c2
  · have hs' : 1 < s := by nlinarith
    have h1 : p+1/p < s+1/s := by
      have : s+1/s - (p+1/p) = (s-p)*(p*s-1)/(p*s) := by field_simp; ring
      have : 0 < (s-p)*(p*s-1)/(p*s) := div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
      linarith
    have h2 : u < r*(s+1/s)/2 - m - 1 := by
      have : x*(p+1/p) < r*(s+1/s) := by
        calc x*(p+1/p) < x*(s+1/s) := mul_lt_mul_of_pos_left h1 hx
          _ ≤ _ := mul_le_mul_of_nonneg_right hr (by positivity)
      linarith
    have h3 : (s^2-1)*(r*(s+1/s)/2 - m - 1) ≤ 1 := by
      have e : (s^2-1)*(r*(s+1/s)/2 - m - 1) = (r*(s^4-1) - 2*s*((m+1)*s^2-m))/(2*s) + 1 := by field_simp; ring
      have : (r*(s^4-1) - 2*s*((m+1)*s^2-m))/(2*s) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      linarith
    have h4 : (s^2-1)*u < (s^2-1)*(r*(s+1/s)/2 - m - 1) := mul_lt_mul_of_pos_left h2 (by nlinarith)
    linarith
  · have p1 : 1 ≤ p := by linarith
    have hps : s^2 ≤ p^2 := pow_le_pow_left₀ s0.le c2 2
    have h0 : (p^2-1)*u < 1 := by
      have e : (p^2-1)*u = (x*(p^4-1) - 2*p*((m+1)*p^2-m))/(2*p) + 1 := by rw [hu]; field_simp; ring
      have : (x*(p^4-1) - 2*p*((m+1)*p^2-m))/(2*p) < 0 := by
        apply div_neg_of_neg_of_pos _ (by positivity)
        have := mono_key hm p1 pσ KX
        linarith
      linarith
    have : (s^2-1)*u ≤ (p^2-1)*u := mul_le_mul_of_nonneg_right (by linarith) u0.le
    linarith

set_option maxHeartbeats 1000000 in
lemma descent (m : ℕ) {x r : ℝ} (hx : 0 < x) (hr : x ≤ r) (hY : ∀ z, 0 < z → z < x → Yz m z < 0) :
    Nz (m+1) r * Iz (m+1) x < Nz m r * Iz m x := by
  have hW := Wc_pos
  have hr0 : 0 < r := by linarith
  have J1 := J_pos m hY
  have Jp := Jp_pos m J1
  have Yp := Yp_neg m hY
  have w := wr m hx
  have hne : (𝓝[<] x).NeBot := inferInstance
  have Yx : Yz m x ≤ 0 := by
    refine le_of_tendsto ((Yz_cont m hx).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio x))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hx)] with z h1 h2 using (hY z h2 h1).le
  have Jx0 : 0 ≤ Jz m x := by
    refine ge_of_tendsto ((Jz_cont m).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio x))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hx)] with z h1 h2 using (J1 z h2 h1).le
  have Jpx := Jp x hx le_rfl
  have Ypx := Yp x hx le_rfl
  have Jx : 0 < Jz m x := by
    rcases Jx0.lt_or_eq with h | h
    · exact h
    · rw [← h] at w
      have : x * (Jz (m+1) x * Yz m x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx.le (mul_nonpos_of_nonneg_of_nonpos Jpx.le Yx)
      linarith
  have J2 : ∀ z, 0 < z → z ≤ x → 0 < Jz m z := fun z h1 h2 => by
    rcases h2.lt_or_eq with h | h
    · exact J1 z h1 h
    · rw [h]; exact Jx
  refine alg (m := m) (x := x) (r := r) (a := Jz m x) (b := Jz (m+1) x) (Nx := Nz m x) (Nxp := Nz (m+1) x)
    (Nat.cast_nonneg m) hx hr Jx Jpx (lommel m x) (Iz_succ m hx)
    (Iz_pos _ hx fun z h1 h2 => (Jp z h1 h2.le).ne') (ratio_lt m hx J2 Jp) (Nz_pos m hx) (Nz_pos m hr0)
    (Nz_mono m hx) (Nz_mono m hr0) ?_ (fun s hs h => keyN m hx hs h) (fun s hs h => keyN m hr0 hs h)
  have lt : Jz (m+1) x * (-Yz m x) < Jz m x * (-Yz (m+1) x) := by
    have : 0 < Jz (m+1) x * Yz m x - Jz m x * Yz (m+1) x := (mul_pos_iff_of_pos_left hx).mp (by rw [w]; exact hW)
    linarith
  have sq : (Jz (m+1) x * (-Yz m x))^2 < (Jz m x * (-Yz (m+1) x))^2 :=
    pow_lt_pow_left₀ lt (mul_nonneg Jpx.le (by linarith)) (by norm_num)
  unfold Nz
  nlinarith

open OMA.S_arxiv_1803_05008

lemma bJ (m : ℕ) (x : ℝ) : besselJ m x = Jz m x := by simp [besselJ, Jz, Lc]

lemma bY (m : ℕ) {x : ℝ} (hx : 0 < x) : besselY m x = Yz m x := by
  unfold besselY Yz
  rw [← Bz_eq m hx]
  simp [Ls, Bz]

lemma neg_of_zero (m : ℕ) {x : ℝ} (_hx : 0 < x) (h : x ≤ firstPositiveYZero m) : ∀ z, 0 < z → z < x → Yz m z < 0 := by
  intro z hz hzx
  have nz : ∀ y, 0 < y → y < x → Yz m y ≠ 0 := by
    intro y hy hyx h0
    have : firstPositiveYZero m ≤ y := csInf_le ⟨0, fun w hw => hw.1.le⟩ ⟨hy, by rw [bY m hy, h0]⟩
    linarith
  by_contra hc
  push Not at hc
  obtain ⟨δ, hδ, h⟩ := Y_small m 1 zero_le_one
  set w := min δ z with hw
  have w0 : 0 < w := lt_min hδ hz
  have hy := h w w0 (min_le_left _ _)
  have : (0:ℝ) ∈ Icc (Yz m w) (Yz m z) := ⟨by linarith, hc⟩
  obtain ⟨y, hy1, hy2⟩ := intermediate_value_Icc (min_le_right δ z) (fun t ht => (Yz_cont m (lt_of_lt_of_le w0 ht.1)).continuousWithinAt) this
  exact nz y (lt_of_lt_of_le w0 hy1.1) (by linarith [hy1.2]) hy2

lemma exists_upper (x : ℝ) : ∃ m : ℕ, x ≤ firstPositiveYZero m := by
  obtain ⟨m, hm⟩ := Y_large x
  refine ⟨m, ?_⟩
  obtain ⟨z, hz, h0⟩ := Y_zero m
  refine le_csInf ⟨z, hz, by rw [bY m hz, h0]⟩ ?_
  rintro y ⟨hy, hy0⟩
  rw [bY m hy] at hy0
  by_contra hc
  push Not at hc
  have := hm y hy hc.le
  linarith

lemma neg_tail (m : ℕ) {x : ℝ} (h : ∀ z, 0 < z → z < x → Yz m z < 0) (n : ℕ) : ∀ z, 0 < z → z < x → Yz (m+n : ℕ) z < 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro z h1 h2
    have := Yp_neg (m+n) ih z h1 h2.le
    rw [← add_assoc]; push_cast at *; exact this

set_option maxHeartbeats 1000000 in
theorem goal : ∀ k sourceRadius measurementRadius : ℝ,
      0 < k → 0 < sourceRadius → sourceRadius ≤ measurementRadius →
      ∃ bandwidth upperBound : ℕ,
        IsLeast (decreasingTailStarts k sourceRadius measurementRadius) bandwidth ∧
          IsLeast {m : ℕ | k * sourceRadius ≤ firstPositiveYZero m} upperBound ∧
            bandwidth ≤ upperBound := by
  classical
  intro k s r hk hs hsr
  have hx : 0 < k*s := by positivity
  have hxr : k*s ≤ k*r := by gcongr
  have hr : 0 < k*r := by linarith
  have hr' : 0 < r := by linarith
  have ex := exists_upper (k*s)
  set U := Nat.find ex with hU
  have hUs : k*s ≤ firstPositiveYZero U := Nat.find_spec ex
  have mem : U ∈ decreasingTailStarts k s r := by
    intro n
    have d := descent (U+n) hx hxr (neg_tail U (neg_of_zero U hx hUs) n)
    unfold angularSingularValue
    simp only [bJ, bY _ hr]
    have pI : ∀ j : ℕ, 0 ≤ ∫ t in (0:ℝ)..(k*s), t * Jz j t ^ 2 := fun j =>
      intervalIntegral.integral_nonneg hx.le fun t ht => mul_nonneg ht.1 (sq_nonneg _)
    apply Real.sqrt_lt_sqrt
    · have := pI (U+n+1)
      positivity
    · have c : 0 < 4*r*Real.pi^2/k^2 := by positivity
      have := mul_lt_mul_of_pos_left d c
      unfold Nz Iz at this
      push_cast at *
      linarith
  have exT : ∃ m, m ∈ decreasingTailStarts k s r := ⟨U, mem⟩
  refine ⟨Nat.find exT, U, ⟨Nat.find_spec exT, fun j hj => Nat.find_min' exT hj⟩,
    ⟨hUs, fun j hj => Nat.find_min' ex hj⟩, Nat.find_min' exT mem⟩

end OMA.Bsl

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_05008.main := OMA.Bsl.goal
