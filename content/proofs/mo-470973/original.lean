import OMAStatements.S_mo_470973

/-!
# MathOverflow 470973: iterated Taylor series depend on the order of the variables

The example is `f x y = y * g x y` with `g` piecewise linear and continuous, `g x y = x` for
`|y| ≤ |x| / 2` and `g x y = 0` for `|x| ≤ |y|`. For fixed `y` it vanishes for `x` near `0`
(`f0_zero`), and for fixed `x` it equals `x * y` for `y` near `0` (`f0_mul`).
-/

open Filter Topology

namespace OMA.P470973

/-- The example. -/
noncomputable def f0 (x y : ℝ) : ℝ :=
  y * (min (max x 0) (max 0 (2 * (|x| - |y|))) - min (max (-x) 0) (max 0 (2 * (|x| - |y|))))

lemma f0_zero {x y : ℝ} (h : |x| ≤ |y|) : f0 x y = 0 := by
  have h1 : max 0 (2 * (|x| - |y|)) = 0 := max_eq_left (by linarith)
  rw [f0, h1, min_eq_right (le_max_right _ _), min_eq_right (le_max_right _ _), sub_self,
    mul_zero]

lemma f0_mul {x y : ℝ} (h : |y| ≤ |x| / 2) : f0 x y = x * y := by
  have hM : |x| ≤ max 0 (2 * (|x| - |y|)) := le_max_of_le_right (by linarith)
  have h1 : max x 0 ≤ |x| := max_le (le_abs_self x) (abs_nonneg x)
  have h2 : max (-x) 0 ≤ |x| := max_le (neg_le_abs x) (abs_nonneg x)
  rw [f0, min_eq_left (h1.trans hM), min_eq_left (h2.trans hM), max_zero_sub_eq_self, mul_comm]

lemma ev_x (y : ℝ) : (fun x => f0 x y) =ᶠ[𝓝 0] fun _ => 0 := by
  by_cases hy : y = 0
  · exact Eventually.of_forall fun x => by simp [f0, hy]
  · have h := (continuous_abs.tendsto (0 : ℝ)).eventually_lt_const
      (show |(0 : ℝ)| < |y| by simpa using hy)
    exact h.mono fun x hx => f0_zero hx.le

lemma ev_y (x : ℝ) : (fun y => f0 x y) =ᶠ[𝓝 0] fun y => x * y := by
  by_cases hx : x = 0
  · exact Eventually.of_forall fun y => by
      show f0 x y = x * y
      rw [f0_zero (by simp [hx]), hx, zero_mul]
  · have h := (continuous_abs.tendsto (0 : ℝ)).eventually_lt_const
      (show |(0 : ℝ)| < |x| / 2 by simpa using hx)
    exact h.mono fun y hy => f0_mul hy.le

lemma iter_mul (x : ℝ) : ∀ b : ℕ, iteratedDeriv b (fun y => x * y) 0 = if b = 1 then x else 0
  | 0 => by simp
  | b + 1 => by
    have hd : deriv (fun y : ℝ => x * y) = fun _ => x := funext fun y => by simp
    rw [iteratedDeriv_succ', hd]
    cases b with
    | zero => simp
    | succ n =>
      rw [iteratedDeriv_succ', deriv_const', if_neg (by omega)]
      cases n <;> simp

end OMA.P470973

open OMA.P470973 in
theorem OMA.solution : type_of% @OMA.S_mo_470973.main := by
  refine ⟨f0, ?_, fun y n => ?_, fun a y => ?_, fun x n => ?_, fun b x => ?_, ?_, ?_⟩
  · unfold f0; fun_prop
  · exact contDiffAt_const.congr_of_eventuallyEq (ev_x y)
  · rw [(ev_x y).iteratedDeriv_eq a]; cases a <;> simp
  · exact (contDiffAt_const.mul contDiffAt_id).congr_of_eventuallyEq (ev_y x)
  · rw [(ev_y x).iteratedDeriv_eq b, iter_mul]
  · have h : (fun x => deriv (fun y => f0 x y) 0) = fun x => x :=
      funext fun x => by rw [(ev_y x).deriv_eq]; simp
    rw [h]; simp
  · have h : (fun y => deriv (fun x => f0 x y) 0) = fun _ => 0 :=
      funext fun y => by rw [(ev_x y).deriv_eq]; simp
    rw [h]; simp
