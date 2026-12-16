import OMAStatements.S_oeis_a088913
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.LinearCombination

namespace OMA.A088913

open OMA.S_oeis_a088913

/-- Identify a Euclidean step by its quotient and a remainder in the required interval. -/
theorem step_of (a b r : ℝ) (q : ℤ) (hb : 0 < b) (hr : 0 ≤ r) (hlt : r < b)
    (h : a = q * b + r) : euclidStep (a, b) = (b, r) := by
  have hf : ⌊a / b⌋ = q := Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hb).mpr (by linarith),
    (div_lt_iff₀ hb).mpr (by linarith)⟩
  simp [euclidStep, hb.ne', hf]
  linarith

/-- After the first quotient, successive pairs of remainders sum to x, xt, xt², and so on. -/
theorem kappa_closed (x t : ℝ) (b c : ℤ) (hx : 0 < x) (ht : 0 < t) (hhalf : t < 1 / 2)
    (hb : 1 / x = (b : ℝ) - t) (hc : 1 / t = (c : ℝ) - t) :
    kappa x = x / (1 - t) := by
  have ht' : 0 < 1 - t := by linarith
  have hs (y : ℝ) (hy : 0 < y) :
      euclidStep (y, y * (1 - t)) = (y * (1 - t), y * t) := by
    apply step_of _ _ _ 1 (by positivity) (by positivity) (by gcongr; linarith)
    push_cast
    ring
  have hl (y : ℝ) (hy : 0 < y) :
      euclidStep (y * (1 - t), y * t) = (y * t, y * t * (1 - t)) := by
    refine step_of _ _ _ (c - 2) (by positivity) (by positivity) ?_ ?_
    · simpa using mul_lt_mul_of_pos_left (show 1 - t < 1 by linarith) (mul_pos hy ht)
    · push_cast
      linear_combination y * ((div_eq_iff ht.ne').mp hc)
  -- Two steps multiply both entries of the Euclidean pair by t.
  have pairs (k : ℕ) : (euclidStep^[2 * k + 1]) (1, x) =
      (x * t ^ k, x * t ^ k * (1 - t)) := by
    induction k with
    | zero =>
      simp only [Nat.mul_zero, zero_add, Function.iterate_one, pow_zero, mul_one]
      refine step_of _ _ _ (b - 1) hx (by positivity) ?_ ?_
      · simpa using mul_lt_mul_of_pos_left (show 1 - t < 1 by linarith) hx
      · push_cast
        linear_combination (div_eq_iff hx.ne').mp hb
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1).succ.succ by omega,
        Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        hs _ (by positivity), hl _ (by positivity), pow_succ, mul_assoc x]
  let f (k : ℕ) := ((euclidStep^[k + 1]) (1, x)).2
  have he (k : ℕ) : f (2 * k) = (x * (1 - t)) * t ^ k := by
    change ((euclidStep^[2 * k + 1]) (1, x)).2 = _
    rw [pairs]
    ring
  have ho (k : ℕ) : f (2 * k + 1) = (x * t) * t ^ k := by
    change ((euclidStep^[(2 * k + 1).succ]) (1, x)).2 = _
    rw [Function.iterate_succ_apply', pairs, hs _ (by positivity)]
    ring
  have hg := hasSum_geometric_of_lt_one ht.le (show t < 1 by linarith)
  have hg₀ : HasSum (fun k => f (2 * k)) ((x * (1 - t)) * (1 - t)⁻¹) := by
    simpa only [he] using hg.mul_left (x * (1 - t))
  have hg₁ : HasSum (fun k => f (2 * k + 1)) ((x * t) * (1 - t)⁻¹) := by
    simpa only [ho] using hg.mul_left (x * t)
  change ∑' k, f k = _
  rw [(hg₀.even_add_odd hg₁).tsum_eq]
  ring

end OMA.A088913

namespace OMA.S_oeis_a088913

open Real

theorem phi_eq : phi = goldenRatio := rfl

theorem conj_even_pow {k : ℕ} (hk : Even k) :
    goldenConj ^ k = (goldenRatio ^ k)⁻¹ := by
  have h : goldenConj = -(goldenRatio⁻¹) := by rw [inv_goldenRatio, neg_neg]
  rw [h, hk.neg_pow, inv_pow]

theorem fib_four_quot (n : ℕ) (hn : 1 ≤ n) :
    (Nat.fib (4 * n) : ℝ) / phi =
      (Nat.fib (4 * n - 1) : ℝ) - (phi ^ (4 * n))⁻¹ := by
  have h := fib_succ_sub_goldenRatio_mul_fib (4 * n)
  rw [conj_even_pow ((by decide : Even 4).mul_right n),
    Nat.fib_add_one (by omega : 4 * n ≠ 0), Nat.cast_add] at h
  have hi : goldenRatio⁻¹ = goldenRatio - 1 := by
    rw [inv_goldenRatio]
    linarith [goldenRatio_add_goldenConj]
  rw [phi_eq, div_eq_mul_inv, hi]
  linarith

theorem lucas_binet (k : ℕ) : (lucas k : ℝ) = goldenRatio ^ k + goldenConj ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => simp [lucas]
  | more k ih jh =>
    rw [lucas, Nat.cast_add, ih, jh]
    simp only [pow_add, goldenRatio_sq, goldenConj_sq, pow_one]
    ring

theorem lucas_four_pow (n : ℕ) :
    phi ^ (4 * n) = (lucas (4 * n) : ℝ) - (phi ^ (4 * n))⁻¹ := by
  rw [phi_eq, lucas_binet, conj_even_pow ((by decide : Even 4).mul_right n)]
  ring

/-- With u = φ^(2n), Binet's formulas reduce the quotient to (u - 1/u)(u² - 1/u²). -/
theorem close_algebra (n : ℕ)
    (hk : kappa (phi / (Nat.fib (4*n) : ℝ)) =
      (phi / (Nat.fib (4*n) : ℝ)) / (1 - (phi ^ (4*n))⁻¹)) :
    a n = (lucas (6*n) : ℝ) - (lucas (2*n) : ℝ) := by
  have hnum : (lucas (2*n) : ℝ) + (lucas (2*n+1) : ℝ) * phi =
      phi ^ (2*n) * (Real.sqrt 5 * phi) := by
    rw [phi_eq, lucas_binet, lucas_binet, pow_succ, pow_succ, ← goldenRatio_sub_goldenConj]
    linear_combination (goldenConj ^ (2*n) + goldenRatio ^ (2*n)) * goldenRatio_mul_goldenConj
  rw [a, hk, hnum, coe_fib_eq, lucas_binet, lucas_binet, phi_eq]
  rw [conj_even_pow ((by decide : Even 4).mul_right n), conj_even_pow ((by decide : Even 6).mul_right n),
    conj_even_pow (even_two_mul n)]
  rw [show 4*n = 2*n*2 by omega, show 6*n = 2*n*3 by omega,
    pow_mul goldenRatio (2*n) 2, pow_mul goldenRatio (2*n) 3]
  have hu : goldenRatio ^ (2*n) ≠ 0 := pow_ne_zero _ goldenRatio_ne_zero
  generalize goldenRatio ^ (2*n) = u at hu ⊢
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp [goldenRatio_ne_zero]
  ring

end OMA.S_oeis_a088913

open Real OMA.S_oeis_a088913

theorem OMA.solution : type_of% @OMA.S_oeis_a088913.main := by
  intro n hn
  apply close_algebra n
  have hf : 0 < (Nat.fib (4 * n) : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (show 0 < 4 * n by omega)
  have hp : 0 < phi := goldenRatio_pos
  have htwo : (2 : ℝ) < phi ^ (4 * n) := calc
    (2 : ℝ) < goldenRatio ^ 2 := by rw [goldenRatio_sq]; linarith [one_lt_goldenRatio]
    _ ≤ phi ^ (4 * n) := pow_le_pow_right₀ one_lt_goldenRatio.le (by omega)
  apply OMA.A088913.kappa_closed _ _ (Nat.fib (4 * n - 1) : ℤ) (lucas (4 * n) : ℤ)
    (div_pos hp hf) (by positivity)
  · simpa only [one_div] using one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) htwo
  · simpa only [one_div, inv_div, Int.cast_natCast] using fib_four_quot n hn
  · simpa only [one_div, inv_inv, Int.cast_natCast] using lucas_four_pow n
