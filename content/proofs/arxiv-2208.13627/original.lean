/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Marcus Buffett (upstream commit cb211a783e8128fcb444f35d58a354faa47d52ea).
Proof from @marcusbuffett (PR #127050, commit 7d6f83f5297ff195ded3c4d9600ee9b4d87654d1).
Source: https://github.com/lefttosolve2/open-math-agents/blob/7d6f83f5297ff195ded3c4d9600ee9b4d87654d1/proofs/arxiv-2208.13627.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_2208_13627

/-!
# Critical and turning shadowing distances

Source https://arxiv.org/abs/2208.13627

Definitions 3.13 and 3.15, and Conjecture 5.1.
-/

namespace OMA.S_arxiv_2208_13627

open Filter Set
open scoped Topology ContDiff

/-- Angular velocity in the periodic angular coordinate obtained by removing radial motion. -/
private noncomputable def velocity (u x : ℝ) : ℝ :=
  (-(1 + u) * Real.exp (-u) * (1 + Real.cos x) +
    (u - 1) * Real.exp u * (1 - Real.cos x)) / 2

/-- Rotation of the shadowing equation. The absolute angle adds one turn to the
relative angle, and the periodic angular coordinate change has bounded displacement. -/
private def IsRotation (r ρ : ℝ → ℝ) : Prop :=
  ∀ R > 0, ∃ y : ℝ → ℝ,
    y 0 = 0 ∧ (∀ t, HasDerivAt y (velocity (r t / R) (y t)) t) ∧
      Tendsto (fun t : ℝ => 1 + y t / t) atTop (𝓝 (ρ R))

private noncomputable def boost (q x : ℝ) : ℝ :=
  x + 2 * Real.arctan (q * Real.sin x / (1 - q * Real.cos x))

private theorem den_pos {q : ℝ} (hq : |q| < 1) (x : ℝ) :
    0 < 1 - q * Real.cos x := by
  have hc : |Real.cos x| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩
  have hm : |q * Real.cos x| ≤ |q| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left hc (abs_nonneg q)
  linarith [le_abs_self (q * Real.cos x)]

private theorem boost_cos {q : ℝ} (hq : |q| < 1) (x : ℝ) :
    Real.cos (boost q x) = ((1 + q^2) * Real.cos x - 2*q) /
      ((1 - q * Real.cos x)^2 + (q * Real.sin x)^2) := by
  let D := 1 - q * Real.cos x
  let N := q * Real.sin x
  have hD : 0 < D := den_pos hq x
  have hK : 0 < D^2 + N^2 := by positivity
  let v := N / D
  have hv : 0 < 1 + v^2 := by positivity
  have hs := Real.sq_sqrt hv.le
  have hz := (Real.sqrt_pos.2 hv).ne'
  have hc : Real.cos (2 * Real.arctan v) = (1 - v^2) / (1 + v^2) := by
    rw [Real.cos_two_mul, Real.cos_arctan, div_pow, hs]
    field_simp [hv.ne']
    ring
  have hs' : Real.sin (2 * Real.arctan v) = 2*v / (1 + v^2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    field_simp [hz, hv.ne']
    rw [hs]
  change Real.cos (x + 2 * Real.arctan v) = _ / (D^2 + N^2)
  rw [Real.cos_add, hc, hs']
  have hv' : 1 + v^2 = (D^2 + N^2) / D^2 := by
    dsimp [v]
    field_simp [hD.ne']
  rw [hv']
  dsimp only [v]
  field_simp [hD.ne', hK.ne']
  dsimp [D, N]
  generalize hc : Real.cos x = c
  generalize hs : Real.sin x = s
  have h := Real.sin_sq_add_cos_sq x
  rw [hc, hs] at h
  linear_combination (q^2*c - 2*q) * h

private theorem boost_deriv {u x : ℝ → ℝ} {t du dx : ℝ}
    (hu : HasDerivAt u du t) (hx : HasDerivAt x dx t)
    (hode : dx = du * Real.sin (x t) - (1 + u t * Real.cos (x t))) :
    HasDerivAt
      (fun s ↦ boost ((1 - Real.exp (u s)) / (1 + Real.exp (u s))) (x s))
      (velocity (u t)
        (boost ((1 - Real.exp (u t)) / (1 + Real.exp (u t))) (x t))) t := by
  let q := fun s ↦ (1 - Real.exp (u s)) / (1 + Real.exp (u s))
  have he : 0 < Real.exp (u t) := Real.exp_pos _
  have hE : 0 < 1 + Real.exp (u t) := by positivity
  have hqabs : |q t| < 1 := by
    rw [abs_lt]
    constructor
    · dsimp [q]; rw [lt_div_iff₀ hE]; linarith
    · dsimp [q]; rw [div_lt_iff₀ hE]; linarith
  have hq : HasDerivAt q (-(1 - (q t)^2) * du / 2) t := by
    have hd := (hu.exp.const_sub 1).div (hu.exp.const_add 1) hE.ne'
    refine hd.congr_deriv ?_
    dsimp [q]
    field_simp [hE.ne']
    ring
  let D := 1 - q t * Real.cos (x t)
  let N := q t * Real.sin (x t)
  let K := D^2 + N^2
  have hd : 0 < D := den_pos hqabs _
  have hk : 0 < K := by dsimp [K]; positivity
  have hv : 0 < 1 + (N / D)^2 := by positivity
  have hF := hx.add (((hq.mul hx.sin).div ((hq.mul hx.cos).const_sub 1) hd.ne').arctan.const_mul 2)
  have hG : HasDerivAt (fun s ↦ boost (q s) (x s))
      ((1 - (q t)^2) * (-(1 + u t * Real.cos (x t))) / K) t := by
    refine hF.congr_deriv ?_
    change dx + 2 * (1 / (1 + (N/D)^2) * (_ / D^2)) =
      (1 - (q t)^2) * (-(1 + u t * Real.cos (x t))) / K
    have hv' : 1 + (N / D)^2 = K / D^2 := by
      unfold K
      field_simp [hd.ne']
    rw [hv']
    field_simp [hd.ne', hk.ne']
    dsimp [K, D, N]
    rw [hode]
    generalize hc : Real.cos (x t) = c
    generalize hs : Real.sin (x t) = s
    have h := Real.sin_sq_add_cos_sq (x t)
    rw [hc, hs] at h
    linear_combination (q t ^ 2 * (1 + u t * c - du * s)) * h
  refine hG.congr_deriv ?_
  symm
  change velocity (u t) (boost (q t) (x t)) = _
  unfold velocity
  rw [boost_cos hqabs, Real.exp_neg]
  change (-(1 + u t) * (Real.exp (u t))⁻¹ *
      (1 + ((1 + (q t)^2) * Real.cos (x t) - 2 * q t) / K) +
    (u t - 1) * Real.exp (u t) *
      (1 - ((1 + (q t)^2) * Real.cos (x t) - 2 * q t) / K)) / 2 = _
  field_simp [hk.ne', he.ne']
  dsimp [K, D, N, q]
  field_simp [hE.ne']
  ring_nf
  let c := Real.cos (x t)
  let s := Real.sin (x t)
  have hh : s ^ 2 = 1 - c ^ 2 := by nlinarith only [Real.sin_sq_add_cos_sq (x t)]
  simp only [show Real.sin (x t) = s from rfl, show Real.cos (x t) = c from rfl, hh]
  ring

private theorem velocity_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (x : ℝ) :
    velocity a x < velocity b x := by
  have hd (u : ℝ) : HasDerivAt (fun v ↦ velocity v x)
      ((u * Real.exp (-u) * (1 + Real.cos x) +
        u * Real.exp u * (1 - Real.cos x)) / 2) u := by
    unfold velocity
    have hleft := (((hasDerivAt_id u).const_add 1).neg.mul
      (hasDerivAt_id u).neg.exp).mul_const (1 + Real.cos x)
    have hright := (((hasDerivAt_id u).sub_const 1).mul
      (Real.hasDerivAt_exp u)).mul_const (1 - Real.cos x)
    refine ((hleft.add hright).div_const 2).congr_deriv ?_
    simp [Pi.neg_apply]
    ring
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (0 : ℝ))
    (fun u _ ↦ (hd u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hd u).hasDerivWithinAt) ?_ ha (ha.trans hab.le) hab
  intro u hu
  rw [interior_Ici] at hu
  have hu' : 0 < u := hu
  have h₁ := Real.neg_one_le_cos x
  have h₂ := Real.cos_le_one x
  rcases lt_or_ge (Real.cos x) 1 with h | h
  · exact div_pos (add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg hu'.le (Real.exp_pos _).le) (by linarith))
      (mul_pos (mul_pos hu' (Real.exp_pos _)) (by linarith))) (by norm_num)
  · exact div_pos (add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos hu' (Real.exp_pos _)) (by linarith))
      (mul_nonneg (mul_nonneg hu'.le (Real.exp_pos _).le) (by linarith))) (by norm_num)

private theorem fence {y z : ℝ → ℝ} {a b : ℝ → ℝ}
    (hy : ∀ t, HasDerivAt y (a t) t) (hz : ∀ t, HasDerivAt z (b t) t)
    (h0 : y 0 ≤ z 0) (hc : ∀ t, y t = z t → a t < b t) :
    ∀ t ≥ 0, y t ≤ z t := by
  intro t ht
  exact image_le_of_deriv_right_lt_deriv_boundary
    (fun x _ ↦ (hy x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hy x).hasDerivWithinAt) h0 hz (fun x _ ↦ hc x) ⟨ht, le_rfl⟩

private theorem rotation_antitone {r ρ : ℝ → ℝ} (hr : ∀ t, 0 < r t)
    (hρ : IsRotation r ρ) : AntitoneOn ρ (Ioi 0) := by
  intro A hA B hB hAB
  rcases hAB.eq_or_lt with rfl | hAB
  · exact le_rfl
  obtain ⟨y, hy0, hy, hyl⟩ := hρ A hA
  obtain ⟨z, hz0, hz, hzl⟩ := hρ B hB
  apply le_of_tendsto_of_tendsto hzl hyl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have h : z t ≤ y t := fence hz hy (hz0.trans hy0.symm).le
    (fun x hx ↦ by
      rw [hx]
      exact velocity_lt (div_nonneg (hr x).le hB.le)
        (div_lt_div_of_pos_left (hr x) hA hAB) _) t ht.le
  exact add_le_add_right (div_le_div_of_nonneg_right h ht.le) _

private theorem initial_plateau {r ρ : ℝ → ℝ} (hρ : IsRotation r ρ)
    {m R : ℝ} (hR : 0 < R) (hm : R < m) (hlow : ∀ t, m ≤ r t) : ρ R = 1 := by
  obtain ⟨y, hy0, hy, hyl⟩ := hρ R hR
  have hu (t : ℝ) : 1 < r t / R := (lt_div_iff₀ hR).mpr (by linarith [hlow t])
  have hyhi : ∀ t ≥ 0, y t ≤ 0 :=
    fence hy (fun t ↦ hasDerivAt_const t (0 : ℝ)) hy0.le (fun t ht ↦ by
      change y t = 0 at ht
      rw [ht]
      simp only [velocity, Real.cos_zero]
      have hneg : -(1 + r t / R) * Real.exp (-(r t / R)) < 0 :=
        mul_neg_of_neg_of_pos (by linarith [hu t]) (Real.exp_pos _)
      linarith)
  have hylo : ∀ t ≥ 0, -Real.pi ≤ y t :=
    fence (fun t ↦ hasDerivAt_const t (-Real.pi)) hy (by linarith [Real.pi_pos]) (fun t ht ↦ by
      change -Real.pi = y t at ht
      rw [← ht]
      simp only [velocity, Real.cos_neg, Real.cos_pi]
      have hpos : 0 < (r t / R - 1) * Real.exp (r t / R) :=
        mul_pos (by linarith [hu t]) (Real.exp_pos _)
      linarith)
  have htop : ρ R ≤ 1 := by
    apply le_of_tendsto hyl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    linarith [div_nonpos_of_nonpos_of_nonneg (hyhi t ht.le) ht.le]
  have hlo : 1 ≤ ρ R := by
    have hlim : Tendsto (fun t : ℝ ↦ 1 + (-Real.pi) * t⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_zero.const_mul (-Real.pi)).const_add (1 : ℝ)
    apply le_of_tendsto_of_tendsto hlim hyl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simpa only [div_eq_mul_inv] using add_le_add_right
      (div_le_div_of_nonneg_right (hylo t ht.le) ht.le) (1 : ℝ)
  exact le_antisymm htop hlo

private theorem tail_below {r ρ : ℝ → ℝ} (hρ : IsRotation r ρ)
    {M : ℝ} (hM : 0 < M) (hbound : ∀ t, r t ≤ M) (hr : ∀ t, 0 < r t) :
    ρ (2 * M) < 1 := by
  let R := 2 * M
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨y, hy0, hy, hyl⟩ := hρ R hR
  let c := Real.exp (-1 / 2) / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hvel (t x : ℝ) : velocity (r t / R) x ≤ -c := by
    have hu : r t / R ≤ 1 / 2 := (div_le_iff₀ hR).mpr (by dsimp [R]; linarith [hbound t])
    have hv : velocity (r t / R) x ≤ velocity (1 / 2) x :=
      hu.eq_or_lt.elim (fun h ↦ le_of_eq (congrArg (fun u ↦ velocity u x) h))
        (fun h ↦ (velocity_lt (div_nonneg (hr t).le hR.le) h x).le)
    apply hv.trans
    have h₁ := Real.exp_pos (-1 / 2)
    have h₂ : Real.exp (-1 / 2) ≤ Real.exp (1 / 2) :=
      Real.exp_le_exp.mpr (by norm_num)
    have h₃ := Real.neg_one_le_cos x
    have h₄ := Real.cos_le_one x
    dsimp [velocity, c]
    nlinarith [mul_nonneg h₁.le (show 0 ≤ 1 + Real.cos x by linarith),
      mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ 1 - Real.cos x by linarith)]
  have hanti : Antitone (fun t ↦ y t + c * t) :=
    antitone_of_deriv_nonpos (fun x ↦
      ((hy x).add ((hasDerivAt_id x).const_mul c)).differentiableAt) (fun x ↦ by
        have hd : HasDerivAt (fun t : ℝ ↦ y t + c * t)
            (velocity (r x / R) (y x) + c * 1) x :=
          (hy x).add ((hasDerivAt_id x).const_mul c)
        rw [hd.deriv]
        linarith [hvel x (y x)])
  have hlim : ρ R ≤ 1 - c := by
    apply le_of_tendsto hyl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hv := hanti ht.le
    simp [hy0] at hv
    have : y t / t ≤ -c := (div_le_iff₀ ht).mpr (by linarith)
    linarith
  exact hlim.trans_lt (by linarith)

private theorem normalize_rotation {r ρ : ℝ → ℝ}
    (hr : Differentiable ℝ r) (hρ : IsShadowRotation r ρ) : IsRotation r ρ := by
  intro R hR
  obtain ⟨x, hx0, hx, hlim⟩ := hρ R hR
  let q : ℝ → ℝ := fun s ↦ (1 - Real.exp (r s / R)) / (1 + Real.exp (r s / R))
  let d : ℝ → ℝ := fun s ↦ 2 * Real.arctan (q s * Real.sin (x s) /
    (1 - q s * Real.cos (x s)))
  refine ⟨fun s ↦ boost (q s) (x s), by simp [boost, hx0], ?_, ?_⟩
  · intro t
    exact boost_deriv ((hr t).hasDerivAt.div_const R) (hx t) rfl
  · have hb (s : ℝ) : |d s| ≤ Real.pi := by
      unfold d
      rw [abs_le]
      have hb := Real.arctan_mem_Ioo (q s * Real.sin (x s) / (1 - q s * Real.cos (x s)))
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hd : Tendsto (fun t : ℝ ↦ d t / t) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (g := fun t : ℝ ↦ Real.pi / t) (Eventually.of_forall fun t ↦ norm_nonneg _) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [Real.norm_eq_abs, abs_div, abs_of_pos ht]
        exact div_le_div_of_nonneg_right (hb t) ht.le
      · simpa only [div_eq_mul_inv, mul_zero] using
          (tendsto_inv_atTop_zero.const_mul Real.pi)
    convert hlim.add hd using 1
    · ext t
      change 1 + (x t + d t) / t = 1 + x t / t + d t / t
      rw [add_div]
      ring
    · simp

theorem distances_eq (r ρ : ℝ → ℝ) (smooth : ContDiff ℝ ∞ r)
    (periodic : Function.Periodic r (2 * Real.pi)) (pos : ∀ t, 0 < r t)
    (_convex : StrictConvex ℝ (radialRegion r)) (original : IsShadowRotation r ρ) :
    critical ρ = turning ρ := by
  have rotation := normalize_rotation (smooth.differentiable (by simp)) original
  have hab := rotation_antitone pos rotation
  have hcomp := periodic.compact_of_continuous (ne_of_gt Real.two_pi_pos) smooth.continuous
  obtain ⟨_, ⟨x, rfl⟩, hlo⟩ := hcomp.exists_isMinOn (Set.range_nonempty r) continuous_id.continuousOn
  obtain ⟨_, ⟨z, rfl⟩, hhi⟩ := hcomp.exists_isMaxOn (Set.range_nonempty r) continuous_id.continuousOn
  let P : Set ℝ := {a | 0 < a ∧ ∀ b ∈ Ioc 0 a, ρ b = 1}
  have hP : P.Nonempty := ⟨r x / 2, by
    refine ⟨by linarith [pos x], fun b hb ↦ ?_⟩
    exact initial_plateau rotation (m := r x) hb.1 (by linarith [hb.2, pos x])
      (fun t ↦ hlo (mem_range_self t))⟩
  have hb : BddAbove P := ⟨2 * r z, by
    intro a ha
    by_contra! h
    exact (ne_of_lt (tail_below rotation (pos z) (fun t ↦ hhi (mem_range_self t)) pos))
      (ha.2 _ ⟨by linarith [pos z], h.le⟩)⟩
  have hpos : 0 < critical ρ :=
    hP.choose_spec.1.trans_le (le_csSup hb hP.choose_spec)
  have hne (a : ℝ) (ha : critical ρ < a) : ρ a ≠ 1 := by
    intro h
    have hA : a ∈ P := ⟨hpos.trans ha, fun b hB ↦ by
      have h₁ := hab hB.1 (hpos.trans ha) hB.2
      have h₂ : ρ b ≤ 1 := by
        rcases le_total b hP.choose with hB' | hB'
        · exact (hP.choose_spec.2 _ ⟨hB.1, hB'⟩).le
        · exact (hab hP.choose_spec.1 hB.1 hB').trans (hP.choose_spec.2 _
            ⟨hP.choose_spec.1, le_rfl⟩).le
      linarith⟩
    exact (not_le_of_gt ha) (le_csSup hb hA)
  let Q : Set ℝ := {a | critical ρ ≤ a ∧ (∀ b > a, ρ b ≠ 1) ∧
    (MonotoneOn ρ (Ioi a) ∨ AntitoneOn ρ (Ioi a))}
  have hc : critical ρ ∈ Q := ⟨le_rfl, hne, Or.inr
    (fun _ hx _ hy hxy ↦ hab (hpos.trans hx) (hpos.trans hy) hxy)⟩
  exact le_antisymm (le_csInf ⟨_, hc⟩ (fun _ ha ↦ ha.1))
    (csInf_le ⟨_, fun _ ha ↦ ha.1⟩ hc)

end OMA.S_arxiv_2208_13627

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_13627.main :=
  OMA.S_arxiv_2208_13627.distances_eq
