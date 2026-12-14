import OMAStatements.S_arxiv_2503_23286
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-
Approximation of real numbers by multiple zeta-star values, divergence case
(Conjecture 1.3 of arXiv:2503.23286, J. Li). For an admissible index k = (k_1, ..., k_r), k_1 >= 2, let
zeta*(k) = sum over n_1 >= n_2 >= ... >= n_r >= 1 of the product of the n_i ^ (-k_i), |k| = k_1 + ... + k_r.
Claim: if f(r) >= 1 and the series of 2^(-f(r)) diverges, then almost every x > 1 satisfies
|x - zeta*(k)| < 2^(-|k| - f(r)) for indices k of arbitrarily large depth r.

Proof. Sums of nonnegative terms are taken in [0, oo].

1. (states) For k = (k_1, ..., k_r) put S(m) = sum over n_1 >= ... >= n_r >= m of the product of the
   n_i ^ (-k_i) (`st`, `Z`, `st_eq_Z`); S = 1 for the empty index. Thus zeta*(k) = S(1), and adding the
   exponent c replaces S by (step c S)(n) = sum_{m >= n} m^(-c) S(m). Put V(S) = sum_{m >= 2} S(m) and
   b_c(S) = sum_{m >= 2} m^(-c) S(m). Then (step c S)(1) = S(1) + b_c(S), b_0(S) = V(S) and, exchanging
   the order of summation, V(step c S) = sum_{m >= 2} (m - 1) m^(-c) S(m) = b_{c-1}(S) - b_c(S) (`V_add_b`).
2. (expansion) Let C(S) be the interval of the x with S(1) < x <= S(1) + V(S); its length is at most V(S).
   By 1 the intervals C(step c S), c >= 1, decompose C(S), because b_c(S) tends to 0. Hence every x > 1
   has exponents k_1, k_2, ... such that x lies in the interval of every state of the prefixes
   (`exists_digits`). After finitely many exponents the interval is bounded (`exists_bounded`): otherwise
   the exponents would be 2, 1, 1, 1, ..., with S(m) >= 1/m and unbounded values S(1).
3. (large exponents occur) Let N_r be integers >= 0 such that the series of 2^(-N_r) diverges, and let
   V(S) be finite, S of depth r. The set of the x in C(S) whose next n exponents k_{r+1}, k_{r+2}, ...
   satisfy k_{r+i+1} <= N_{r+i} has measure at most sum_{m >= 2} q_n(r, m) S(m) where q_0 = 1 and
   q_{n+1}(r, m) = (m^-1 + ... + m^-N_r) (q_n(r+1, 2) + ... + q_n(r+1, m)) (`volume_A`). Since
   m^-1 + m^-2 + ... = 1/(m-1), we have q <= 1; for m = 2 it is the product of the 1 - 2^(-N_{r+j}), which
   tends to 0, and for m > 2 one obtains q_n(r, m) -> 0 by induction on m, because
   q_{n+1}(r, m) <= (q_n(r+1, m) + sum_{j<m} q_n(r+1, j))/2 (`q_tendsto`). By dominated convergence the
   measure tends to 0 (`null_A`). So for almost every x in C(S) one of the exponents k_{r+i+1} is larger
   than N_{r+i}.
4. (the normalized lengths are bounded) Let Y(S) = sum_{m >= 2} (m-2)(m-1) S(m). From 1 one gets
   2^c V(step c S) <= a_c V(S) with a_1 = 2 and a_c = 1 for c >= 2, and
   sum_c a_c Y(step c S) = sum_m (1/m + 1/(m-1)) (m-2)(m-1)m/3 S(m) <= (5/6) Y(S).
   Hence the integral over C(S) of 2^(k_{r+1} + ... + k_{r+n}) Y(S_{r+n}) is at most (5/6)^n V(S) Y(S)
   (`lintegral_G`), and if V(S), Y(S) are finite, the sum over n of these functions is finite almost
   everywhere. As 2^c V(step c S) <= V(S) + Y(S), the numbers 2^|k| V(S_k) stay bounded along the
   expansion of almost every x (`V_bound`). Here Y becomes finite after an exponent >= 3, and such an
   exponent occurs almost surely by 3 (take N = 2).
5. (conclusion) For almost every x > 1 let B be a bound of the numbers 2^|k| V(S_k) for the prefixes k of
   the expansion, and 2^K > B. By 3 with N_r = ceil(f(r)) + K there are arbitrarily long prefixes k, of
   depth r, such that the next exponent c is larger than N_r. Then
   0 < x - zeta*(k) <= b_{c-1}(S_k) <= 2^(-N_r) V(S_k) < 2^(-f(r) - |k|).

The thresholds are taken for all K and all finite prefixes simultaneously (countably many conditions).
In the code the digit d stands for the exponent d + 1 (`stp`).

Reference for the conjecture and for the expansion of real numbers as multiple zeta-star values:
J. Li, arXiv:2503.23286 and the references there. The argument above is self-contained.

Credit: the Lean proof is by yohann-bearzi (Claude Opus 5.5 in Claude Code).
-/

namespace R4.mzv

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

/-- `m ^ (-c)`. -/
def pw (c m : ℕ) : ℝ≥0∞ := ((m : ℝ≥0∞) ^ c)⁻¹

theorem pw_one (c : ℕ) : pw c 1 = 1 := by simp [pw]

theorem pw_zero (m : ℕ) : pw 0 m = 1 := by simp [pw]

theorem pw_ne_top (c : ℕ) {m : ℕ} (hm : 0 < m) : pw c m ≠ ⊤ := by
  unfold pw
  rw [Ne, ENNReal.inv_eq_top]
  exact pow_ne_zero _ (by exact_mod_cast hm.ne')

theorem mul_pw_succ (c : ℕ) {m : ℕ} (hm : 0 < m) : (m : ℝ≥0∞) * pw (c + 1) m = pw c m := by
  unfold pw
  have h0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
  have ht : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  rw [pow_succ, ENNReal.mul_inv (Or.inr ht) (Or.inr h0), mul_comm, mul_assoc, ENNReal.inv_mul_cancel h0 ht,
    mul_one]

theorem pw_anti (c : ℕ) {m n : ℕ} (h : m ≤ n) : pw c n ≤ pw c m := by
  unfold pw
  rw [ENNReal.inv_le_inv]
  exact pow_le_pow_left₀ (by simp) (by exact_mod_cast h) c

theorem pw_exp_anti {c d m : ℕ} (hm : 0 < m) (h : c ≤ d) : pw d m ≤ pw c m := by
  unfold pw
  rw [ENNReal.inv_le_inv]
  exact pow_le_pow_right₀ (by exact_mod_cast hm) h

theorem pw_add (c d m : ℕ) (hm : 0 < m) : pw (c + d) m = pw c m * pw d m := by
  unfold pw
  rw [pow_add, ENNReal.mul_inv]
  · left; exact pow_ne_zero _ (by exact_mod_cast hm.ne')
  · left; exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top m)

/-- One more exponent. -/
def step (c : ℕ) (S : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := ∑' i : ℕ, pw c (n + i) * S (n + i)

def V (S : ℕ → ℝ≥0∞) : ℝ≥0∞ := ∑' i : ℕ, S (i + 2)

def b (c : ℕ) (S : ℕ → ℝ≥0∞) : ℝ≥0∞ := ∑' i : ℕ, pw c (i + 2) * S (i + 2)

def Y (S : ℕ → ℝ≥0∞) : ℝ≥0∞ := ∑' i : ℕ, ((i * (i + 1) : ℕ) : ℝ≥0∞) * S (i + 2)

theorem tsum_shift (h : ℕ → ℝ≥0∞) (j : ℕ) : ∑' l, h (j + l) = ∑' i, if j ≤ i then h i else 0 := by
  have h1 := Summable.sum_add_tsum_nat_add' (f := fun i => if j ≤ i then h i else 0) (k := j)
    ENNReal.summable
  rw [← h1]
  have h2 : ∑ i ∈ Finset.range j, (if j ≤ i then h i else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (by have := Finset.mem_range.1 hi; omega)]
  rw [h2, zero_add]
  apply tsum_congr
  intro l
  rw [if_pos (by omega), add_comm]

theorem tsum_step (w : ℕ → ℝ≥0∞) (c : ℕ) (S : ℕ → ℝ≥0∞) :
    ∑' j, w j * step c S (j + 2) =
      ∑' i, (∑ j ∈ Finset.range (i + 1), w j) * (pw c (i + 2) * S (i + 2)) := by
  have h1 : ∀ j, w j * step c S (j + 2) =
      ∑' i, w j * (if j ≤ i then pw c (i + 2) * S (i + 2) else 0) := by
    intro j
    rw [ENNReal.tsum_mul_left]
    congr 1
    rw [← tsum_shift (fun i => pw c (i + 2) * S (i + 2)) j]
    unfold step
    apply tsum_congr
    intro l
    rw [show j + 2 + l = j + l + 2 by omega]
  rw [tsum_congr h1, ENNReal.tsum_comm]
  apply tsum_congr
  intro i
  rw [Finset.sum_mul]
  rw [tsum_eq_sum (s := Finset.range (i + 1))]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [if_pos (by have := Finset.mem_range.1 hj; omega)]
  · intro j hj
    rw [if_neg (by intro h; exact hj (Finset.mem_range.2 (by omega))), mul_zero]

theorem step_one (c : ℕ) (S : ℕ → ℝ≥0∞) : step c S 1 = S 1 + b c S := by
  unfold step b
  have h1 := Summable.sum_add_tsum_nat_add' (f := fun i => pw c (1 + i) * S (1 + i)) (k := 1)
    ENNReal.summable
  rw [← h1, Finset.sum_range_one, show 1 + 0 = 1 by norm_num, pw_one, one_mul]
  congr 1
  apply tsum_congr
  intro i
  rw [show 1 + (i + 1) = i + 2 by omega]

theorem V_step (c : ℕ) (S : ℕ → ℝ≥0∞) :
    V (step c S) = ∑' i : ℕ, ((i + 1 : ℕ) : ℝ≥0∞) * (pw c (i + 2) * S (i + 2)) := by
  have := tsum_step (fun _ => 1) c S
  simp only [one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
  exact this

theorem V_add_b (c : ℕ) (S : ℕ → ℝ≥0∞) : V (step (c + 1) S) + b (c + 1) S = b c S := by
  rw [V_step]
  unfold b
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro i
  rw [← mul_pw_succ c (show 0 < i + 2 by omega)]
  push_cast
  ring

theorem b_zero (S : ℕ → ℝ≥0∞) : b 0 S = V S := by
  unfold b V
  apply tsum_congr
  intro i
  rw [pw_zero, one_mul]

theorem b_add_le (c d : ℕ) (S : ℕ → ℝ≥0∞) : b (c + d) S ≤ pw d 2 * b c S := by
  unfold b
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  rw [pw_add _ _ _ (by omega), ← mul_assoc, mul_comm (pw c (i + 2))]
  gcongr
  exact pw_anti d (by omega)

theorem b_le (c : ℕ) (S : ℕ → ℝ≥0∞) : b c S ≤ pw c 2 * V S := by
  have := b_add_le 0 c S
  rwa [zero_add, b_zero] at this

theorem b_anti {c d : ℕ} (h : c ≤ d) (S : ℕ → ℝ≥0∞) : b d S ≤ b c S := by
  unfold b
  apply ENNReal.tsum_le_tsum
  intro i
  gcongr
  exact pw_exp_anti (by omega) h

theorem V_step_le (c : ℕ) (S : ℕ → ℝ≥0∞) : V (step (c + 1) S) ≤ b c S := by
  rw [← V_add_b c S]; exact le_self_add

theorem V_step_le' (c : ℕ) (S : ℕ → ℝ≥0∞) : V (step (c + 1) S) ≤ V S := by
  refine (V_step_le c S).trans ?_
  rw [← b_zero]; exact b_anti (Nat.zero_le _) S

theorem Y_step (c : ℕ) (S : ℕ → ℝ≥0∞) : Y (step c S) =
    ∑' i : ℕ, ((∑ j ∈ Finset.range (i + 1), j * (j + 1) : ℕ) : ℝ≥0∞) * (pw c (i + 2) * S (i + 2)) := by
  have := tsum_step (fun j => ((j * (j + 1) : ℕ) : ℝ≥0∞)) c S
  simp only [← Nat.cast_sum] at this
  exact this

theorem sum_tri (i : ℕ) : 3 * ∑ j ∈ Finset.range (i + 1), j * (j + 1) = i * (i + 1) * (i + 2) := by
  induction i with
  | zero => simp
  | succ i ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-- Geometric sums. -/
theorem geom (i N : ℕ) : ((i + 1 : ℕ) : ℝ≥0∞) * ∑ c ∈ Finset.range N, pw (c + 1) (i + 2) + pw N (i + 2) = 1 := by
  induction N with
  | zero => simp [pw_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, add_assoc]
    have : ((i + 1 : ℕ) : ℝ≥0∞) * pw (N + 1) (i + 2) + pw (N + 1) (i + 2) = pw N (i + 2) := by
      rw [← mul_pw_succ N (show 0 < i + 2 by omega)]
      push_cast; ring
    rw [this, ih]

theorem geom_le (i N : ℕ) : ((i + 1 : ℕ) : ℝ≥0∞) * ∑ c ∈ Finset.range N, pw (c + 1) (i + 2) ≤ 1 := by
  rw [← geom i N]; exact le_self_add

theorem geom_le' (i N : ℕ) : ∑ c ∈ Finset.range N, pw (c + 1) (i + 2) ≤ ((i + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [ENNReal.le_inv_iff_mul_le, mul_comm]
  exact geom_le i N

theorem geom_tsum (i : ℕ) : ∑' c : ℕ, pw (c + 1) (i + 2) ≤ ((i + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun N => geom_le' i N

end

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

/-- The interval of a state. -/
def C (S : ℕ → ℝ≥0∞) : Set ℝ := {x | S 1 < ENNReal.ofReal x ∧ ENNReal.ofReal x ≤ S 1 + V S}

theorem measurable_C (S : ℕ → ℝ≥0∞) : MeasurableSet (C S) := by
  have h : Measurable (fun x : ℝ => ENNReal.ofReal x) := ENNReal.measurable_ofReal
  exact (measurableSet_lt measurable_const h).inter (measurableSet_le h measurable_const)

theorem volume_C (S : ℕ → ℝ≥0∞) : volume (C S) ≤ V S := by
  by_cases hV : V S = ⊤
  · rw [hV]; exact le_top
  by_cases h1 : S 1 = ⊤
  · have : C S = ∅ := by
      ext x
      simp [C, h1]
    rw [this]; simp
  have hsub : C S ⊆ Set.Ioc (S 1).toReal ((S 1).toReal + (V S).toReal) := by
    rintro x ⟨hx1, hx2⟩
    have hx0 : 0 < x := by
      by_contra hcon
      rw [ENNReal.ofReal_of_nonpos (not_lt.1 hcon)] at hx1
      simp at hx1
    constructor
    · exact (ENNReal.lt_ofReal_iff_toReal_lt h1).1 hx1
    · rw [← ENNReal.toReal_add h1 hV]
      exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨h1, hV⟩)).1 hx2
  refine (measure_mono hsub).trans ?_
  rw [Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_toReal hV]

/-- One more digit; the digit `c` stands for the exponent `c + 1`. -/
def stp (c : ℕ) (S : ℕ → ℝ≥0∞) : ℕ → ℝ≥0∞ := step (c + 1) S

theorem pw_tendsto : Tendsto (fun c => pw c 2) atTop (𝓝 0) := by
  have h : (fun c => pw c 2) = fun c => ((2 : ℝ≥0∞)⁻¹) ^ c := by
    funext c
    unfold pw
    rw [ENNReal.inv_pow]
    simp
  rw [h]
  exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
    rw [ENNReal.inv_lt_one]; norm_num)

theorem exists_digit {S : ℕ → ℝ≥0∞} {x : ℝ} (hx : x ∈ C S) {c₀ : ℕ} (hc₀ : b c₀ S ≠ ⊤) :
    ∃ c, x ∈ C (stp c S) := by
  obtain ⟨hx1, hx2⟩ := hx
  have hS1 : S 1 ≠ ⊤ := ne_top_of_lt hx1
  have hex : ∃ c, S 1 + b c S < ENNReal.ofReal x := by
    have hlim : Tendsto (fun d => S 1 + pw d 2 * b c₀ S) atTop (𝓝 (S 1 + 0 * b c₀ S)) := by
      apply Tendsto.const_add
      exact ENNReal.Tendsto.mul_const pw_tendsto (Or.inr hc₀)
    rw [zero_mul, add_zero] at hlim
    obtain ⟨d, hd⟩ := ((hlim.eventually_lt_const hx1)).exists
    refine ⟨c₀ + d, lt_of_le_of_lt ?_ hd⟩
    gcongr
    exact b_add_le c₀ d S
  classical
  have hspec := Nat.find_spec hex
  have hmin := fun m => @Nat.find_min _ _ hex m
  set c := Nat.find hex with hc
  match hcc : c with
  | 0 =>
    rw [b_zero] at hspec
    exact absurd hx2 (not_le.2 hspec)
  | c' + 1 =>
    refine ⟨c', ?_, ?_⟩
    · change step (c' + 1) S 1 < _
      rw [step_one]; exact hspec
    · change _ ≤ step (c' + 1) S 1 + V (step (c' + 1) S)
      rw [step_one, add_assoc, add_comm (b (c' + 1) S), V_add_b]
      exact not_lt.1 (hmin c' (Nat.lt_succ_self c'))

theorem step_le_one (c : ℕ) (S : ℕ → ℝ≥0∞) (n : ℕ) (hn : 1 ≤ n) : step c S n ≤ step c S 1 := by
  unfold step
  have h := ENNReal.tsum_comp_le_tsum_of_injective (f := fun i : ℕ => (n - 1) + i)
    (fun a b hab => by simpa using hab) (fun i => pw c (1 + i) * S (1 + i))
  refine le_trans (le_of_eq ?_) h
  apply tsum_congr
  intro i
  rw [show 1 + (n - 1 + i) = n + i by omega]

theorem pw_eq_ofReal (c : ℕ) {m : ℕ} (hm : 0 < m) : pw c m = ENNReal.ofReal (1 / (m : ℝ) ^ c) := by
  unfold pw
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast]

theorem pw_two_le (n : ℕ) (hn : 1 ≤ n) : ∑' i : ℕ, pw 2 (n + i) ≤ 2 * pw 1 n := by
  have key : ∀ N : ℕ, ∑ i ∈ Finset.range (N + 1), 1 / ((n + i : ℕ) : ℝ) ^ 2 ≤ 2 / n - 1 / ((n + N : ℕ) : ℝ) := by
    intro N
    have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    induction N with
    | zero =>
      rw [zero_add, Finset.sum_range_one, add_zero]
      have : (2 : ℝ) / n - 1 / n = 1 / n := by ring
      rw [this, div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by positivity)]
      nlinarith
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hM : (0 : ℝ) < ((n + N : ℕ) : ℝ) := by
        have : 0 < n + N := by omega
        exact_mod_cast this
      have hM' : ((n + (N + 1) : ℕ) : ℝ) = ((n + N : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hM']
      set M : ℝ := ((n + N : ℕ) : ℝ) with hMdef
      have h3 : 1 / (M + 1) ^ 2 ≤ 1 / M - 1 / (M + 1) := by
        rw [div_sub_div _ _ hM.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro N
  have h1 : ∑ i ∈ Finset.range N, pw 2 (n + i) ≤ ∑ i ∈ Finset.range (N + 1), pw 2 (n + i) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ N))
  refine h1.trans ?_
  have h2 : ∑ i ∈ Finset.range (N + 1), pw 2 (n + i) =
      ENNReal.ofReal (∑ i ∈ Finset.range (N + 1), 1 / ((n + i : ℕ) : ℝ) ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    exact Finset.sum_congr rfl fun i _ => pw_eq_ofReal 2 (by omega)
  rw [h2, pw_eq_ofReal 1 (by omega), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have h4 : (0 : ℝ) ≤ 1 / ((n + N : ℕ) : ℝ) := by positivity
  have h5 := key N
  rw [pow_one, mul_one_div]
  linarith

theorem pw_one_le (n : ℕ) (hn : 1 ≤ n) : pw 1 n ≤ ∑' i : ℕ, pw 2 (n + i) := by
  have key : ∀ N : ℕ, pw 1 n ≤ ∑ i ∈ Finset.range N, pw 2 (n + i) + pw 1 (n + N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      refine ih.trans ?_
      rw [Finset.sum_range_succ, add_assoc]
      gcongr
      have hM : 0 < n + N := by omega
      rw [pw_eq_ofReal 1 hM, pw_eq_ofReal 2 hM, pw_eq_ofReal 1 (by omega : 0 < n + (N + 1)),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hM' : ((n + (N + 1) : ℕ) : ℝ) = ((n + N : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hM']
      have hM0 : (0 : ℝ) < ((n + N : ℕ) : ℝ) := by exact_mod_cast hM
      set M : ℝ := ((n + N : ℕ) : ℝ) with hMdef
      rw [pow_one, pow_one, div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ hM0 (by positivity)]
      nlinarith
  have key2 : ∀ N : ℕ, pw 1 n ≤ ∑' i : ℕ, pw 2 (n + i) + pw 1 (n + N) := fun N =>
    (key N).trans (add_le_add (ENNReal.sum_le_tsum _) le_rfl)
  have hlim : Tendsto (fun N : ℕ => ∑' i : ℕ, pw 2 (n + i) + pw 1 (n + N)) atTop
      (𝓝 (∑' i : ℕ, pw 2 (n + i) + 0)) := by
    apply Tendsto.const_add
    unfold pw
    simp only [pow_one]
    have h1 : Tendsto (fun N : ℕ => ((N : ℝ≥0∞))⁻¹) atTop (𝓝 0) := ENNReal.tendsto_inv_nat_nhds_zero
    have h2 := (tendsto_add_atTop_iff_nat n).2 h1
    refine h2.congr fun N => ?_
    rw [add_comm]
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim key2

/-- The states decrease at least as fast as `1 / m`. -/
def Dec (S : ℕ → ℝ≥0∞) : Prop := ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ m, 1 ≤ m → S m ≤ K * pw 1 m

theorem Dec.next {S : ℕ → ℝ≥0∞} (h : Dec S) (c : ℕ) : Dec (stp c S) := by
  obtain ⟨K, hK, h⟩ := h
  refine ⟨K * 2, ENNReal.mul_ne_top hK (by norm_num), ?_⟩
  intro m hm
  unfold stp step
  calc ∑' i : ℕ, pw (c + 1) (m + i) * S (m + i)
      ≤ ∑' i : ℕ, K * pw 2 (m + i) := by
        apply ENNReal.tsum_le_tsum
        intro i
        calc pw (c + 1) (m + i) * S (m + i) ≤ pw 1 (m + i) * (K * pw 1 (m + i)) := by
              gcongr
              · exact pw_exp_anti (by omega) (by omega)
              · exact h _ (by omega)
          _ = K * pw 2 (m + i) := by
              rw [show (2 : ℕ) = 1 + 1 from rfl, pw_add 1 1 _ (by omega)]; ring
    _ = K * ∑' i : ℕ, pw 2 (m + i) := ENNReal.tsum_mul_left
    _ ≤ K * (2 * pw 1 m) := by gcongr; exact pw_two_le m hm
    _ = K * 2 * pw 1 m := by ring

theorem Dec.base (c : ℕ) (hc : 1 ≤ c) : Dec (stp c (fun _ => 1)) := by
  refine ⟨2, by norm_num, ?_⟩
  intro m hm
  unfold stp step
  simp only [mul_one]
  refine le_trans (ENNReal.tsum_le_tsum fun i => ?_) (pw_two_le m hm)
  exact pw_exp_anti (by omega) (by omega)

theorem sum_pw_two : ∑' i : ℕ, pw 2 (i + 2) ≠ ⊤ := by
  have h := pw_two_le 2 (by norm_num)
  have h2 : ∑' i : ℕ, pw 2 (i + 2) = ∑' i : ℕ, pw 2 (2 + i) := tsum_congr fun i => by rw [add_comm]
  rw [h2]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) (pw_ne_top 1 (by norm_num))) h

theorem Dec.b_one {S : ℕ → ℝ≥0∞} (h : Dec S) : b 1 S ≠ ⊤ := by
  obtain ⟨K, hK, h⟩ := h
  unfold b
  have : ∑' i : ℕ, pw 1 (i + 2) * S (i + 2) ≤ K * ∑' i : ℕ, pw 2 (i + 2) := by
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro i
    calc pw 1 (i + 2) * S (i + 2) ≤ pw 1 (i + 2) * (K * pw 1 (i + 2)) := by
          gcongr; exact h _ (by omega)
      _ = K * pw 2 (i + 2) := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, pw_add 1 1 _ (by omega)]; ring
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hK sum_pw_two) this

theorem b_two_one : b 2 (fun _ => 1) ≠ ⊤ := by
  unfold b
  simp only [mul_one]
  exact sum_pw_two

theorem b_two_stp {S : ℕ → ℝ≥0∞} {c : ℕ} (h : stp c S 1 ≠ ⊤) : b 2 (stp c S) ≠ ⊤ := by
  unfold b
  have : ∑' i : ℕ, pw 2 (i + 2) * stp c S (i + 2) ≤ (∑' i : ℕ, pw 2 (i + 2)) * stp c S 1 := by
    rw [← ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro i
    gcongr
    exact step_le_one _ _ _ (by omega)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top sum_pw_two h) this

theorem harmonic_top : stp 0 (fun _ => 1) 1 = ⊤ := by
  by_contra h
  unfold stp step at h
  simp only [mul_one, zero_add] at h
  have h1 := ENNReal.summable_toReal h
  have h2 : (fun i : ℕ => (pw 1 (1 + i)).toReal) = fun i : ℕ => 1 / ((i + 1 : ℕ) : ℝ) := by
    funext i
    rw [pw_eq_ofReal 1 (by omega), ENNReal.toReal_ofReal (by positivity), pow_one, add_comm]
  rw [h2] at h1
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 h1)

/-- The states of the digit sequence `c`. -/
def st (c : ℕ → ℕ) : ℕ → ℕ → ℝ≥0∞
  | 0 => fun _ => 1
  | n + 1 => stp (c n) (st c n)

theorem exists_digits {x : ℝ} (hx : 1 < x) : ∃ c : ℕ → ℕ, ∀ n, x ∈ C (st c n) := by
  classical
  let nxt : (ℕ → ℝ≥0∞) → ℕ := fun S => if h : ∃ c, x ∈ C (stp c S) then h.choose else 0
  let T : ℕ → ℕ → ℝ≥0∞ := fun n => Nat.rec (fun _ => 1) (fun _ S => stp (nxt S) S) n
  let c : ℕ → ℕ := fun n => nxt (T n)
  have hT : ∀ n, st c n = T n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change stp (c n) (st c n) = stp (nxt (T n)) (T n)
      rw [ih]
  have key : ∀ n, x ∈ C (T n) ∧ b 2 (T n) ≠ ⊤ := by
    intro n
    induction n with
    | zero =>
      refine ⟨⟨?_, ?_⟩, b_two_one⟩
      · change (1 : ℝ≥0∞) < ENNReal.ofReal x
        rwa [ENNReal.one_lt_ofReal]
      · have : V (fun _ : ℕ => (1 : ℝ≥0∞)) = ⊤ := by
          unfold V
          exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
        change _ ≤ _ + V (fun _ : ℕ => (1 : ℝ≥0∞))
        rw [this]; simp
    | succ n ih =>
      have hex := exists_digit ih.1 ih.2
      have h1 : x ∈ C (stp (nxt (T n)) (T n)) := by
        change x ∈ C (stp (if h : ∃ c, x ∈ C (stp c (T n)) then h.choose else 0) (T n))
        rw [dif_pos hex]
        exact hex.choose_spec
      exact ⟨h1, b_two_stp (ne_top_of_lt h1.1)⟩
  exact ⟨c, fun n => by rw [hT n]; exact (key n).1⟩

/-- After finitely many digits the interval is bounded. -/
theorem exists_bounded {x : ℝ} {c : ℕ → ℕ} (hc : ∀ n, x ∈ C (st c n)) :
    ∃ n, 1 ≤ n ∧ V (st c n) ≠ ⊤ := by
  by_contra hcon
  push Not at hcon
  -- the first digit is not 0
  have h0 : 1 ≤ c 0 := by
    by_contra h
    have h1 := (hc 1).1
    change stp (c 0) (fun _ => 1) 1 < _ at h1
    rw [show c 0 = 0 by omega, harmonic_top] at h1
    exact not_top_lt h1
  have h01 : c 0 = 1 := by
    by_contra h
    have h1 := hcon 1 le_rfl
    have h2 : V (st c 1) ≤ b 2 (fun _ => 1) := (V_step_le (c 0) _).trans (b_anti (by omega) _)
    exact b_two_one (top_le_iff.1 (h1 ▸ h2))
  have hD : ∀ n, Dec (st c (n + 1)) := by
    intro n
    induction n with
    | zero => exact Dec.base _ h0
    | succ n ih => exact ih.next _
  have hz : ∀ n, c (n + 1) = 0 := by
    intro n
    by_contra h
    have h1 := hcon (n + 2) (by omega)
    have h2 : V (st c (n + 2)) ≤ b 1 (st c (n + 1)) := (V_step_le (c (n + 1)) _).trans (b_anti (by omega) _)
    exact (hD n).b_one (top_le_iff.1 (h1 ▸ h2))
  have hlow : ∀ n m, 1 ≤ m → pw 1 m ≤ st c (n + 1) m := by
    intro n
    induction n with
    | zero =>
      intro m hm
      change _ ≤ stp (c 0) (fun _ => 1) m
      rw [h01]
      unfold stp step
      simp only [mul_one]
      exact pw_one_le m hm
    | succ n ih =>
      intro m hm
      change _ ≤ stp (c (n + 1)) (st c (n + 1)) m
      rw [hz n]
      refine (pw_one_le m hm).trans ?_
      unfold stp step
      apply ENNReal.tsum_le_tsum
      intro i
      rw [show (2 : ℕ) = 1 + 1 from rfl, pw_add 1 1 _ (by omega), zero_add]
      gcongr
      exact ih _ (by omega)
  have hgrow : ∀ n : ℕ, (n : ℝ≥0∞) * 4⁻¹ ≤ st c (n + 1) 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      change _ ≤ stp (c (n + 1)) (st c (n + 1)) 1
      rw [hz n]
      unfold stp
      rw [step_one]
      push_cast
      rw [add_mul, one_mul]
      refine add_le_add ih ?_
      unfold b
      refine le_trans ?_ (ENNReal.le_tsum 0)
      have h1 := hlow n 2 (by norm_num)
      calc (4 : ℝ≥0∞)⁻¹ = pw 1 2 * pw 1 2 := by
            rw [← pw_add 1 1 2 (by norm_num)]
            unfold pw
            norm_num
        _ ≤ pw (0 + 1) (0 + 2) * st c (n + 1) (0 + 2) := by
            rw [zero_add, zero_add]
            gcongr
  have hlt : ∀ n : ℕ, (n : ℝ≥0∞) * 4⁻¹ < ENNReal.ofReal x := fun n => lt_of_le_of_lt (hgrow n) (hc (n + 1)).1
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * x)
  have h1 := hlt n
  have h2 : ENNReal.ofReal x ≤ (n : ℝ≥0∞) * 4⁻¹ := by
    rw [← ENNReal.ofReal_natCast n, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith
  exact absurd h1 (not_lt.2 h2)

end

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

/-- The points all of whose next `n` digits are small. -/
def A (N : ℕ → ℕ) : ℕ → ℕ → (ℕ → ℝ≥0∞) → Set ℝ
  | 0, _, S => C S
  | n + 1, r, S => ⋃ c ∈ Finset.range (N r), A N n (r + 1) (stp c S)

/-- The coefficients of the measure of `A`. -/
def q (N : ℕ → ℕ) : ℕ → ℕ → ℕ → ℝ≥0∞
  | 0, _, _ => 1
  | n + 1, r, i => (∑ c ∈ Finset.range (N r), pw (c + 1) (i + 2)) * ∑ j ∈ Finset.range (i + 1), q N n (r + 1) j

theorem volume_A (N : ℕ → ℕ) (n : ℕ) : ∀ (r : ℕ) (S : ℕ → ℝ≥0∞),
    volume (A N n r S) ≤ ∑' i, q N n r i * S (i + 2) := by
  induction n with
  | zero =>
    intro r S
    refine (volume_C S).trans (le_of_eq ?_)
    unfold V
    exact tsum_congr fun i => by simp [q]
  | succ n ih =>
    intro r S
    have h1 : volume (A N (n + 1) r S) ≤ ∑ c ∈ Finset.range (N r), volume (A N n (r + 1) (stp c S)) :=
      measure_biUnion_finset_le _ _
    refine h1.trans ?_
    calc ∑ c ∈ Finset.range (N r), volume (A N n (r + 1) (stp c S))
        ≤ ∑ c ∈ Finset.range (N r), ∑' i, (∑ j ∈ Finset.range (i + 1), q N n (r + 1) j) *
            (pw (c + 1) (i + 2) * S (i + 2)) := by
          apply Finset.sum_le_sum
          intro c _
          rw [← tsum_step]
          exact ih (r + 1) (stp c S)
      _ = ∑' i, ∑ c ∈ Finset.range (N r), (∑ j ∈ Finset.range (i + 1), q N n (r + 1) j) *
            (pw (c + 1) (i + 2) * S (i + 2)) :=
          (Summable.tsum_finsetSum (fun c _ => ENNReal.summable)).symm
      _ = ∑' i, q N (n + 1) r i * S (i + 2) := by
          apply tsum_congr
          intro i
          change _ = (∑ c ∈ Finset.range (N r), pw (c + 1) (i + 2)) *
            (∑ j ∈ Finset.range (i + 1), q N n (r + 1) j) * S (i + 2)
          rw [← Finset.mul_sum, ← Finset.sum_mul]
          ring

theorem q_le_one (N : ℕ → ℕ) (n : ℕ) : ∀ r i, q N n r i ≤ 1 := by
  induction n with
  | zero => intro r i; exact le_rfl
  | succ n ih =>
    intro r i
    change (∑ c ∈ Finset.range (N r), pw (c + 1) (i + 2)) * ∑ j ∈ Finset.range (i + 1), q N n (r + 1) j ≤ 1
    calc (∑ c ∈ Finset.range (N r), pw (c + 1) (i + 2)) * ∑ j ∈ Finset.range (i + 1), q N n (r + 1) j
        ≤ (∑ c ∈ Finset.range (N r), pw (c + 1) (i + 2)) * ∑ j ∈ Finset.range (i + 1), 1 := by
          gcongr with j _
          exact ih _ _
      _ = ((i + 1 : ℕ) : ℝ≥0∞) * ∑ c ∈ Finset.range (N r), pw (c + 1) (i + 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, mul_comm]
      _ ≤ 1 := geom_le i (N r)

theorem q_zero (N : ℕ → ℕ) (n : ℕ) : ∀ r, q N n r 0 =
    ENNReal.ofReal (∏ j ∈ Finset.range n, (1 - 1 / (2 : ℝ) ^ (N (r + j)))) := by
  induction n with
  | zero => intro r; simp [q]
  | succ n ih =>
    intro r
    change (∑ c ∈ Finset.range (N r), pw (c + 1) (0 + 2)) * ∑ j ∈ Finset.range (0 + 1), q N n (r + 1) j = _
    rw [zero_add, zero_add, Finset.sum_range_one, ih (r + 1), Finset.prod_range_succ']
    have h1 := geom 0 (N r)
    rw [zero_add, Nat.cast_one, one_mul, zero_add] at h1
    have h2 : ∑ c ∈ Finset.range (N r), pw (c + 1) 2 = ENNReal.ofReal (1 - 1 / (2 : ℝ) ^ (N r)) := by
      rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
      have h3 := pw_eq_ofReal (N r) (show 0 < 2 by norm_num)
      rw [Nat.cast_ofNat] at h3
      rw [← h3]
      exact ENNReal.eq_sub_of_add_eq (pw_ne_top _ (by norm_num)) h1
    rw [h2, mul_comm, ← ENNReal.ofReal_mul]
    · congr 1
      rw [add_zero]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      rw [show r + 1 + j = r + (j + 1) by omega]
    · apply Finset.prod_nonneg
      intro j _
      rw [sub_nonneg, div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)

theorem q_zero_tendsto (N : ℕ → ℕ) (hN : ¬ Summable (fun r : ℕ => 1 / (2 : ℝ) ^ (N r))) (r : ℕ) :
    Tendsto (fun n => q N n r 0) atTop (𝓝 0) := by
  have hN' : ¬ Summable (fun j : ℕ => 1 / (2 : ℝ) ^ (N (r + j))) := by
    intro h
    apply hN
    rw [← summable_nat_add_iff r]
    refine h.congr fun j => ?_
    rw [add_comm]
  have hsum := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j => by positivity)).1 hN'
  have hexp : Tendsto (fun n => Real.exp (-∑ j ∈ Finset.range n, 1 / (2 : ℝ) ^ (N (r + j)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hsum
  have hprod : Tendsto (fun n => ∏ j ∈ Finset.range n, (1 - 1 / (2 : ℝ) ^ (N (r + j)))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp ?_ ?_
    · intro n
      apply Finset.prod_nonneg
      intro j _
      rw [sub_nonneg, div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    · intro n
      change ∏ j ∈ Finset.range n, (1 - 1 / (2 : ℝ) ^ (N (r + j))) ≤
        Real.exp (-∑ j ∈ Finset.range n, 1 / (2 : ℝ) ^ (N (r + j)))
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      apply Finset.prod_le_prod
      · intro j _
        rw [sub_nonneg, div_le_one (by positivity)]
        exact one_le_pow₀ (by norm_num)
      · intro j _
        have := Real.add_one_le_exp (-(1 / (2 : ℝ) ^ (N (r + j))))
        linarith
  have h2 : (fun n => q N n r 0) =
      fun n => ENNReal.ofReal (∏ j ∈ Finset.range n, (1 - 1 / (2 : ℝ) ^ (N (r + j)))) := by
    funext n; exact q_zero N n r
  rw [h2, ← ENNReal.ofReal_zero]
  exact ENNReal.tendsto_ofReal hprod

theorem q_tendsto (N : ℕ → ℕ) (hN : ¬ Summable (fun r : ℕ => 1 / (2 : ℝ) ^ (N r))) (i : ℕ) :
    ∀ r, Tendsto (fun n => q N n r i) atTop (𝓝 0) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact q_zero_tendsto N hN
  -- the recursion
  have hrec : ∀ n r, q N (n + 1) r i ≤ 2⁻¹ * (q N n (r + 1) i + ∑ j ∈ Finset.range i, q N n (r + 1) j) := by
    intro n r
    change (∑ c ∈ Finset.range (N r), pw (c + 1) (i + 2)) * ∑ j ∈ Finset.range (i + 1), q N n (r + 1) j ≤ _
    rw [Finset.sum_range_succ, add_comm (∑ j ∈ Finset.range i, _)]
    gcongr
    refine (geom_le' i (N r)).trans ?_
    rw [ENNReal.inv_le_inv]
    have : 2 ≤ i + 1 := by omega
    exact_mod_cast this
  have hs : ∀ r, Tendsto (fun n => ∑ j ∈ Finset.range i, q N n r j) atTop (𝓝 0) := by
    intro r
    have := tendsto_finsetSum (Finset.range i) (fun j hj => ih j (Finset.mem_range.1 hj) r)
    simpa using this
  have key : ∀ l r, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, q N n r i ≤ (2⁻¹) ^ l + ε := by
    intro l
    induction l with
    | zero =>
      intro r ε hε
      refine Filter.Eventually.of_forall fun n => ?_
      rw [pow_zero]
      exact (q_le_one N n r i).trans le_self_add
    | succ l ihl =>
      intro r ε hε
      have h1 := ihl (r + 1) ε hε
      have h2 := (ENNReal.tendsto_nhds_zero.1 (hs (r + 1))) ε hε
      have h3 : ∀ᶠ n in atTop, q N (n + 1) r i ≤ 2⁻¹ ^ (l + 1) + ε := by
        filter_upwards [h1, h2] with n hn1 hn2
        calc q N (n + 1) r i ≤ 2⁻¹ * (q N n (r + 1) i + ∑ j ∈ Finset.range i, q N n (r + 1) j) := hrec n r
          _ ≤ 2⁻¹ * ((2⁻¹ ^ l + ε) + ε) := by gcongr
          _ = 2⁻¹ ^ (l + 1) + ε := by
              rw [add_assoc, mul_add, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
                one_mul, pow_succ, mul_comm]
      exact (eventually_map (m := fun n => n + 1) (f := atTop) (P := fun n => q N n r i ≤ 2⁻¹ ^ (l + 1) + ε)).2 h3
        |> fun h => by rwa [map_add_atTop_eq_nat] at h
  intro r
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hl : ∃ l : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ l ≤ ε / 2 := by
    have := ENNReal.tendsto_nhds_zero.1 (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (2 : ℝ≥0∞)⁻¹ < 1 by rw [ENNReal.inv_lt_one]; norm_num)) (ε / 2) hε2
    exact this.exists
  obtain ⟨l, hl⟩ := hl
  filter_upwards [key l r (ε / 2) hε2] with n hn
  calc q N n r i ≤ 2⁻¹ ^ l + ε / 2 := hn
    _ ≤ ε / 2 + ε / 2 := by gcongr
    _ = ε := ENNReal.add_halves ε

theorem null_A (N : ℕ → ℕ) (hN : ¬ Summable (fun r : ℕ => 1 / (2 : ℝ) ^ (N r))) (r : ℕ)
    {S : ℕ → ℝ≥0∞} (hV : V S ≠ ⊤) : volume (⋂ n, A N n r S) = 0 := by
  have hlim : Tendsto (fun n => ∑' i, q N n r i * S (i + 2)) atTop (𝓝 0) := by
    have h1 := tendsto_lintegral_of_dominated_convergence (μ := Measure.count)
      (F := fun n (i : ℕ) => q N n r i * S (i + 2)) (f := fun _ => 0) (fun i => S (i + 2))
      (fun n => measurable_of_countable _) (fun n => Filter.Eventually.of_forall fun i => by
        change q N n r i * S (i + 2) ≤ S (i + 2)
        calc q N n r i * S (i + 2) ≤ 1 * S (i + 2) := by
              gcongr; exact q_le_one N n r i
          _ = S (i + 2) := one_mul _)
      (by rw [lintegral_count]; exact hV)
      (Filter.Eventually.of_forall fun i => by
        have hS : S (i + 2) ≠ ⊤ := ne_top_of_le_ne_top hV (ENNReal.le_tsum i)
        have := ENNReal.Tendsto.mul_const (b := S (i + 2)) (q_tendsto N hN i r) (Or.inr hS)
        rwa [zero_mul] at this)
    simp only [lintegral_count] at h1
    simpa using h1
  have hle : ∀ n, volume (⋂ n, A N n r S) ≤ ∑' i, q N n r i * S (i + 2) := fun n =>
    (measure_mono (Set.iInter_subset _ n)).trans (volume_A N n r S)
  exact le_antisymm (ge_of_tendsto' hlim hle) bot_le

theorem mem_A (N : ℕ → ℕ) (c : ℕ → ℕ) {x : ℝ} (n : ℕ) : ∀ (m r : ℕ), (∀ i, i < n → c (m + i) < N (r + i)) →
    x ∈ C (st c (m + n)) → x ∈ A N n r (st c m) := by
  induction n with
  | zero => intro m r _ hx; exact hx
  | succ n ih =>
    intro m r h hx
    change x ∈ ⋃ a ∈ Finset.range (N r), A N n (r + 1) (stp a (st c m))
    simp only [Set.mem_iUnion]
    refine ⟨c m, Finset.mem_range.2 (by simpa using h 0 (Nat.succ_pos n)), ?_⟩
    refine ih (m + 1) (r + 1) (fun i hi => ?_) ?_
    · have := h (i + 1) (by omega)
      rwa [show m + (i + 1) = m + 1 + i by omega, show r + (i + 1) = r + 1 + i by omega] at this
    · rwa [show m + 1 + n = m + (n + 1) by omega]

end

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

/-- The weighted excess, as a function of the point. -/
def G : ℕ → (ℕ → ℝ≥0∞) → ℝ → ℝ≥0∞
  | 0, S, x => (C S).indicator (fun _ => Y S) x
  | n + 1, S, x => ∑' c : ℕ, (2 : ℝ≥0∞) ^ (c + 1) * G n (stp c S) x

theorem measurable_G (n : ℕ) : ∀ S, Measurable (G n S) := by
  induction n with
  | zero =>
    intro S
    exact measurable_const.indicator (measurable_C S)
  | succ n ih =>
    intro S
    exact Measurable.tsum fun c => (ih (stp c S)).const_mul _

/-- The constants of the estimate of one step. -/
def aa (c : ℕ) : ℝ≥0∞ := if c = 0 then 2 else 1

theorem two_pow_pw (c i : ℕ) : (2 : ℝ≥0∞) ^ (c + 1) * (((i + 1 : ℕ) : ℝ≥0∞) * pw (c + 1) (i + 2)) ≤ aa c := by
  unfold aa
  by_cases hc : c = 0
  · rw [if_pos hc, hc, zero_add, pow_one]
    have h1 : ((i + 1 : ℕ) : ℝ≥0∞) * pw 1 (i + 2) ≤ 1 := by
      have h2 := mul_pw_succ 0 (show 0 < i + 2 by omega)
      rw [zero_add, pw_zero] at h2
      rw [← h2]
      gcongr
      omega
    calc (2 : ℝ≥0∞) * (((i + 1 : ℕ) : ℝ≥0∞) * pw 1 (i + 2)) ≤ 2 * 1 := by gcongr
      _ = 2 := mul_one 2
  · rw [if_neg hc]
    have hnat : 2 ^ (c + 1) * (i + 1) ≤ (i + 2) ^ (c + 1) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
      clear hc
      induction d with
      | zero => simp; nlinarith
      | succ d ih =>
        calc 2 ^ (d + 1 + 1 + 1) * (i + 1) = 2 * (2 ^ (d + 1 + 1) * (i + 1)) := by ring
          _ ≤ (i + 2) * (i + 2) ^ (d + 1 + 1) := Nat.mul_le_mul (by omega) ih
          _ = (i + 2) ^ (d + 1 + 1 + 1) := by ring
    have hpos : (((i + 2 : ℕ) : ℝ≥0∞) ^ (c + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : i + 2 ≠ 0))
    have htop : (((i + 2 : ℕ) : ℝ≥0∞) ^ (c + 1)) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
    unfold pw
    rw [← mul_assoc, ← div_eq_mul_inv, ENNReal.div_le_iff hpos htop, one_mul]
    exact_mod_cast hnat

theorem V_stp_le (c : ℕ) (S : ℕ → ℝ≥0∞) : (2 : ℝ≥0∞) ^ (c + 1) * V (stp c S) ≤ aa c * V S := by
  unfold stp
  rw [V_step]
  unfold V
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  rw [← mul_assoc, ← mul_assoc, mul_assoc ((2 : ℝ≥0∞) ^ (c + 1))]
  gcongr
  exact two_pow_pw c i

/-- The contraction factor. -/
def rho : ℝ≥0∞ := ENNReal.ofReal (5 / 6)

theorem Y_sum_le (S : ℕ → ℝ≥0∞) : ∑' c : ℕ, aa c * Y (stp c S) ≤ rho * Y S := by
  have h1 : ∀ c : ℕ, aa c * Y (stp c S) = ∑' i : ℕ, aa c *
      (((∑ j ∈ Finset.range (i + 1), j * (j + 1) : ℕ) : ℝ≥0∞) * (pw (c + 1) (i + 2) * S (i + 2))) := by
    intro c
    unfold stp
    rw [Y_step, ENNReal.tsum_mul_left]
  rw [tsum_congr h1, ENNReal.tsum_comm]
  unfold Y
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  have h2 : ∑' c : ℕ, aa c *
      (((∑ j ∈ Finset.range (i + 1), j * (j + 1) : ℕ) : ℝ≥0∞) * (pw (c + 1) (i + 2) * S (i + 2))) =
      (∑' c : ℕ, aa c * pw (c + 1) (i + 2)) *
        (((∑ j ∈ Finset.range (i + 1), j * (j + 1) : ℕ) : ℝ≥0∞) * S (i + 2)) := by
    rw [← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro c
    ring
  rw [h2]
  have h3 : ∑' c : ℕ, aa c * pw (c + 1) (i + 2) ≤
      ((i + 2 : ℕ) : ℝ≥0∞)⁻¹ + ((i + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    have h4 : ∀ c : ℕ, aa c * pw (c + 1) (i + 2) =
        (if c = 0 then pw 1 (i + 2) else 0) + pw (c + 1) (i + 2) := by
      intro c
      unfold aa
      by_cases hc : c = 0
      · rw [if_pos hc, if_pos hc, hc, two_mul, zero_add]
      · rw [if_neg hc, if_neg hc, one_mul, zero_add]
    rw [tsum_congr h4, ENNReal.tsum_add, tsum_ite_eq]
    refine add_le_add (le_of_eq ?_) (geom_tsum i)
    unfold pw
    rw [pow_one]
  have h5 : (((i + 2 : ℕ) : ℝ≥0∞)⁻¹ + ((i + 1 : ℕ) : ℝ≥0∞)⁻¹) *
      ((∑ j ∈ Finset.range (i + 1), j * (j + 1) : ℕ) : ℝ≥0∞) ≤ rho * ((i * (i + 1) : ℕ) : ℝ≥0∞) := by
    have e1 : ((i + 2 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / ((i : ℝ) + 2)) := by
      have := pw_eq_ofReal 1 (show 0 < i + 2 by omega)
      unfold pw at this
      rw [pow_one, pow_one] at this
      rw [this]; push_cast; rfl
    have e2 : ((i + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / ((i : ℝ) + 1)) := by
      have := pw_eq_ofReal 1 (show 0 < i + 1 by omega)
      unfold pw at this
      rw [pow_one, pow_one] at this
      rw [this]; push_cast; rfl
    have hT : (((∑ j ∈ Finset.range (i + 1), j * (j + 1) : ℕ)) : ℝ) = (i : ℝ) * (i + 1) * (i + 2) / 3 := by
      have := sum_tri i
      have h6 : ((3 * ∑ j ∈ Finset.range (i + 1), j * (j + 1) : ℕ) : ℝ) = ((i * (i + 1) * (i + 2) : ℕ) : ℝ) := by
        rw [this]
      push_cast at h6 ⊢
      linarith
    unfold rho
    rw [e1, e2, ← ENNReal.ofReal_natCast (∑ j ∈ Finset.range (i + 1), j * (j + 1)),
      ← ENNReal.ofReal_natCast (i * (i + 1)), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [hT]
    push_cast
    have h7 : (1 / ((i : ℝ) + 2) + 1 / ((i : ℝ) + 1)) * ((i : ℝ) * (i + 1) * (i + 2) / 3) =
        (i : ℝ) * (2 * i + 3) / 3 := by
      field_simp
      ring
    rw [h7]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · have : (1 : ℝ) ≤ i := by exact_mod_cast hi
      nlinarith
  calc (∑' c : ℕ, aa c * pw (c + 1) (i + 2)) *
        (((∑ j ∈ Finset.range (i + 1), j * (j + 1) : ℕ) : ℝ≥0∞) * S (i + 2))
      ≤ (((i + 2 : ℕ) : ℝ≥0∞)⁻¹ + ((i + 1 : ℕ) : ℝ≥0∞)⁻¹) *
        (((∑ j ∈ Finset.range (i + 1), j * (j + 1) : ℕ) : ℝ≥0∞) * S (i + 2)) := by gcongr
    _ = (((i + 2 : ℕ) : ℝ≥0∞)⁻¹ + ((i + 1 : ℕ) : ℝ≥0∞)⁻¹) *
        ((∑ j ∈ Finset.range (i + 1), j * (j + 1) : ℕ) : ℝ≥0∞) * S (i + 2) := by ring
    _ ≤ rho * ((i * (i + 1) : ℕ) : ℝ≥0∞) * S (i + 2) := by gcongr
    _ = rho * (((i * (i + 1) : ℕ) : ℝ≥0∞) * S (i + 2)) := by ring

theorem lintegral_G (n : ℕ) : ∀ S, ∫⁻ x, G n S x ≤ rho ^ n * (V S * Y S) := by
  induction n with
  | zero =>
    intro S
    change ∫⁻ x, (C S).indicator (fun _ => Y S) x ≤ _
    rw [lintegral_indicator_const (measurable_C S), pow_zero, one_mul, mul_comm]
    gcongr
    exact volume_C S
  | succ n ih =>
    intro S
    change ∫⁻ x, ∑' c : ℕ, (2 : ℝ≥0∞) ^ (c + 1) * G n (stp c S) x ≤ _
    rw [lintegral_tsum (fun c => ((measurable_G n (stp c S)).const_mul _).aemeasurable)]
    calc ∑' c : ℕ, ∫⁻ x, (2 : ℝ≥0∞) ^ (c + 1) * G n (stp c S) x
        ≤ ∑' c : ℕ, rho ^ n * V S * (aa c * Y (stp c S)) := by
          apply ENNReal.tsum_le_tsum
          intro c
          rw [lintegral_const_mul _ (measurable_G n (stp c S))]
          calc (2 : ℝ≥0∞) ^ (c + 1) * ∫⁻ x, G n (stp c S) x
              ≤ (2 : ℝ≥0∞) ^ (c + 1) * (rho ^ n * (V (stp c S) * Y (stp c S))) := by
                gcongr; exact ih (stp c S)
            _ = rho ^ n * ((2 : ℝ≥0∞) ^ (c + 1) * V (stp c S)) * Y (stp c S) := by ring
            _ ≤ rho ^ n * (aa c * V S) * Y (stp c S) := by
                exact mul_le_mul' (mul_le_mul' le_rfl (V_stp_le c S)) le_rfl
            _ = rho ^ n * V S * (aa c * Y (stp c S)) := by ring
      _ = rho ^ n * V S * ∑' c : ℕ, aa c * Y (stp c S) := ENNReal.tsum_mul_left
      _ ≤ rho ^ n * V S * (rho * Y S) := by gcongr; exact Y_sum_le S
      _ = rho ^ (n + 1) * (V S * Y S) := by rw [pow_succ]; ring

theorem rho_lt : rho < 1 := by
  unfold rho
  rw [ENNReal.ofReal_lt_one]
  norm_num

theorem null_G {S : ℕ → ℝ≥0∞} (hV : V S ≠ ⊤) (hY : Y S ≠ ⊤) :
    volume {x | ∑' n, G n S x = ⊤} = 0 := by
  have hint : ∫⁻ x, ∑' n, G n S x ≠ ⊤ := by
    rw [lintegral_tsum (fun n => (measurable_G n S).aemeasurable)]
    have h1 : ∑' n, ∫⁻ x, G n S x ≤ ∑' n, rho ^ n * (V S * Y S) := ENNReal.tsum_le_tsum fun n => lintegral_G n S
    refine ne_top_of_le_ne_top ?_ h1
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    refine ENNReal.mul_ne_top ?_ (ENNReal.mul_ne_top hV hY)
    rw [Ne, ENNReal.inv_eq_top, tsub_eq_zero_iff_le, not_le]
    exact rho_lt
  have h2 := ae_lt_top (Measurable.tsum fun n => measurable_G n S) hint
  rw [ae_iff] at h2
  refine measure_mono_null ?_ h2
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  rw [hx]; simp

/-- The sum of the first exponents. -/
def wt (c : ℕ → ℕ) (m n : ℕ) : ℕ := ∑ i ∈ Finset.range n, (c (m + i) + 1)

theorem le_G (c : ℕ → ℕ) {x : ℝ} (n : ℕ) : ∀ m, x ∈ C (st c (m + n)) →
    (2 : ℝ≥0∞) ^ (wt c m n) * Y (st c (m + n)) ≤ G n (st c m) x := by
  induction n with
  | zero =>
    intro m hx
    change _ ≤ (C (st c m)).indicator (fun _ => Y (st c m)) x
    rw [Set.indicator_of_mem (by simpa using hx)]
    simp [wt]
  | succ n ih =>
    intro m hx
    change _ ≤ ∑' a : ℕ, (2 : ℝ≥0∞) ^ (a + 1) * G n (stp a (st c m)) x
    refine le_trans ?_ (ENNReal.le_tsum (c m))
    have h1 := ih (m + 1) (by rwa [show m + 1 + n = m + (n + 1) by omega])
    have h2 : wt c m (n + 1) = (c m + 1) + wt c (m + 1) n := by
      unfold wt
      rw [Finset.sum_range_succ', add_comm, add_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [show m + (i + 1) = m + 1 + i by omega]
    rw [h2, pow_add, mul_assoc]
    gcongr
    rw [show m + (n + 1) = m + 1 + n by omega]
    exact h1

theorem V_stp_le_add (c : ℕ) (S : ℕ → ℝ≥0∞) : (2 : ℝ≥0∞) ^ (c + 1) * V (stp c S) ≤ V S + Y S := by
  by_cases hc : c = 0
  · rw [hc, zero_add, pow_one]
    unfold stp
    rw [V_step]
    unfold V Y
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro i
    have h1 : (2 : ℝ≥0∞) * (((i + 1 : ℕ) : ℝ≥0∞) * pw 1 (i + 2)) ≤ 1 + ((i * (i + 1) : ℕ) : ℝ≥0∞) := by
      have hpos : ((i + 2 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : i + 2 ≠ 0)
      unfold pw
      rw [pow_one, ← mul_assoc, ← div_eq_mul_inv, ENNReal.div_le_iff hpos (ENNReal.natCast_ne_top _)]
      have : 2 * (i + 1) ≤ (1 + i * (i + 1)) * (i + 2) := by
        calc 2 * (i + 1) ≤ 2 * (i + 1) + (i ^ 3 + 3 * i ^ 2 + i) := Nat.le_add_right _ _
          _ = (1 + i * (i + 1)) * (i + 2) := by ring
      exact_mod_cast this
    calc (2 : ℝ≥0∞) * (((i + 1 : ℕ) : ℝ≥0∞) * (pw (0 + 1) (i + 2) * S (i + 2)))
        = (2 * (((i + 1 : ℕ) : ℝ≥0∞) * pw 1 (i + 2))) * S (i + 2) := by rw [zero_add]; ring
      _ ≤ (1 + ((i * (i + 1) : ℕ) : ℝ≥0∞)) * S (i + 2) := by gcongr
      _ = S (i + 2) + ((i * (i + 1) : ℕ) : ℝ≥0∞) * S (i + 2) := by ring
  · have h1 := V_stp_le c S
    unfold aa at h1
    rw [if_neg hc, one_mul] at h1
    exact h1.trans le_self_add

theorem wt_succ (c : ℕ → ℕ) (m n : ℕ) : wt c m (n + 1) = wt c m n + (c (m + n) + 1) := by
  unfold wt; rw [Finset.sum_range_succ]

/-- The normalized lengths are bounded. -/
theorem V_bound (c : ℕ → ℕ) {x : ℝ} (hc : ∀ n, x ∈ C (st c n)) (m n : ℕ) :
    (2 : ℝ≥0∞) ^ (wt c m n) * V (st c (m + n)) ≤ V (st c m) + ∑ i ∈ Finset.range n, G i (st c m) x := by
  induction n with
  | zero => simp [wt]
  | succ n ih =>
    rw [wt_succ, pow_add, mul_assoc, Finset.sum_range_succ]
    have h1 : (2 : ℝ≥0∞) ^ (c (m + n) + 1) * V (st c (m + (n + 1))) ≤ V (st c (m + n)) + Y (st c (m + n)) :=
      V_stp_le_add (c (m + n)) (st c (m + n))
    calc (2 : ℝ≥0∞) ^ (wt c m n) * ((2 : ℝ≥0∞) ^ (c (m + n) + 1) * V (st c (m + (n + 1))))
        ≤ (2 : ℝ≥0∞) ^ (wt c m n) * (V (st c (m + n)) + Y (st c (m + n))) := by gcongr
      _ = (2 : ℝ≥0∞) ^ (wt c m n) * V (st c (m + n)) + (2 : ℝ≥0∞) ^ (wt c m n) * Y (st c (m + n)) := by ring
      _ ≤ V (st c m) + ∑ i ∈ Finset.range n, G i (st c m) x + G n (st c m) x :=
          add_le_add ih (le_G c n m (hc _))
      _ = V (st c m) + (∑ i ∈ Finset.range n, G i (st c m) x + G n (st c m) x) := add_assoc _ _ _

end

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

/-- The index set of the multiple zeta-star sums, with lower bound `m`. -/
abbrev Ix (r m : ℕ) := {n : Fin r → ℕ // Antitone n ∧ ∀ i, m ≤ n i}

def Z (r : ℕ) (k : Fin r → ℕ) (m : ℕ) : ℝ≥0∞ := ∑' n : Ix r m, ∏ i, pw (k i) (n.1 i)

theorem snoc_antitone {r m i : ℕ} (n : Ix r (m + i)) :
    Antitone (Fin.snoc (α := fun _ => ℕ) n.1 (m + i)) ∧
      ∀ j, m ≤ (Fin.snoc (α := fun _ => ℕ) n.1 (m + i) : Fin (r + 1) → ℕ) j := by
  constructor
  · intro a b' hab
    refine Fin.lastCases ?_ (fun b => ?_) b' hab
    · intro _
      refine Fin.lastCases ?_ (fun a => ?_) a
      · exact le_rfl
      · rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact n.2.2 a
    · refine Fin.lastCases ?_ (fun a => ?_) a
      · intro h
        exact absurd h (not_le.2 (Fin.castSucc_lt_last b))
      · intro h
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact n.2.1 h
  · intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.snoc_last]; omega
    · rw [Fin.snoc_castSucc]
      exact le_trans (by omega) (n.2.2 j)

/-- Splitting off the smallest summation variable. -/
def splitLast (r m : ℕ) : Ix (r + 1) m ≃ Σ i : ℕ, Ix r (m + i) where
  toFun n := ⟨n.1 (Fin.last r) - m, ⟨fun j => n.1 j.castSucc, fun a b h => n.2.1 (by simpa using h), fun j => by
    have h1 := n.2.2 (Fin.last r)
    have h2 := n.2.1 (Fin.le_last j.castSucc)
    change m + (n.1 (Fin.last r) - m) ≤ n.1 j.castSucc
    omega⟩⟩
  invFun p := ⟨Fin.snoc (α := fun _ => ℕ) p.2.1 (m + p.1), snoc_antitone p.2⟩
  left_inv n := by
    apply Subtype.ext
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · have h1 := n.2.2 (Fin.last r)
      simp only [Fin.snoc_last]
      omega
    · simp only [Fin.snoc_castSucc]
  right_inv p := by
    obtain ⟨i, n⟩ := p
    have h1 : (Fin.snoc (α := fun _ => ℕ) n.1 (m + i) : Fin (r + 1) → ℕ) (Fin.last r) - m = i := by
      rw [Fin.snoc_last]; omega
    have h2 : (fun j : Fin r => (Fin.snoc (α := fun _ => ℕ) n.1 (m + i) : Fin (r + 1) → ℕ) j.castSucc) = n.1 := by
      funext j
      rw [Fin.snoc_castSucc]
    refine Sigma.ext h1 ?_
    refine (Subtype.heq_iff_coe_eq ?_).2 h2
    intro f
    simp only
    rw [h1]

theorem Z_succ (r : ℕ) (k : Fin (r + 1) → ℕ) (m : ℕ) :
    Z (r + 1) k m = step (k (Fin.last r)) (Z r (fun i => k i.castSucc)) m := by
  unfold Z step
  rw [← (splitLast r m).symm.tsum_eq, ENNReal.tsum_sigma']
  apply tsum_congr
  intro i
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [Fin.prod_univ_castSucc, mul_comm]
  change pw (k (Fin.last r)) ((Fin.snoc (α := fun _ => ℕ) n.1 (m + i) : Fin (r + 1) → ℕ) (Fin.last r)) *
    ∏ j : Fin r, pw (k j.castSucc) ((Fin.snoc (α := fun _ => ℕ) n.1 (m + i) : Fin (r + 1) → ℕ) j.castSucc) = _
  simp only [Fin.snoc_last, Fin.snoc_castSucc]

theorem Z_zero (k : Fin 0 → ℕ) (m : ℕ) : Z 0 k m = 1 := by
  unfold Z
  rw [tsum_eq_single (⟨fun i => i.elim0, fun a => a.elim0, fun a => a.elim0⟩ : Ix 0 m)]
  · simp
  · intro n hn
    exact absurd (Subtype.ext (funext fun i => i.elim0)) hn

theorem st_eq_Z (c : ℕ → ℕ) (n : ℕ) : ∀ m, st c n m = Z n (fun i : Fin n => c i + 1) m := by
  induction n with
  | zero => intro m; rw [Z_zero]; rfl
  | succ n ih =>
    intro m
    rw [Z_succ]
    change step (c n + 1) (st c n) m = _
    have : st c n = Z n (fun i : Fin n => c i + 1) := funext ih
    rw [this]
    rfl

theorem Z_toReal (r : ℕ) (k : Fin (r + 1) → ℕ) : (Z (r + 1) k 1).toReal =
    ∑' n : {n : Fin (r + 1) → ℕ // Antitone n ∧ ∀ i, 0 < n i}, 1 / ∏ i : Fin (r + 1), (n.val i : ℝ) ^ k i := by
  unfold Z
  rw [ENNReal.tsum_toReal_eq]
  · change ∑' n : {n : Fin (r + 1) → ℕ // Antitone n ∧ ∀ i, 0 < n i}, _ = _
    apply tsum_congr
    intro n
    rw [ENNReal.toReal_prod, one_div, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [pw_eq_ofReal _ (n.2.2 i), ENNReal.toReal_ofReal (by positivity), one_div]
  · intro n
    exact ENNReal.prod_ne_top fun i _ => pw_ne_top _ (n.2.2 i)

end

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

/-- The states of finite digit lists (last digit first). -/
def stl : List ℕ → ℕ → ℝ≥0∞
  | [] => fun _ => 1
  | a :: l => stp a (stl l)

theorem exists_stl (c : ℕ → ℕ) (m : ℕ) : ∃ l : List ℕ, l.length = m ∧ stl l = st c m := by
  induction m with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ m ih =>
    obtain ⟨l, hl, hs⟩ := ih
    exact ⟨c m :: l, by simp [hl], by change stp (c m) (stl l) = stp (c m) (st c m); rw [hs]⟩

theorem Y_stp_le (c : ℕ) (hc : 2 ≤ c) (S : ℕ → ℝ≥0∞) : Y (stp c S) ≤ V S := by
  unfold stp
  rw [Y_step]
  unfold V
  apply ENNReal.tsum_le_tsum
  intro i
  have h1 : ((∑ j ∈ Finset.range (i + 1), j * (j + 1) : ℕ) : ℝ≥0∞) * pw (c + 1) (i + 2) ≤ 1 := by
    have h2 : ((∑ j ∈ Finset.range (i + 1), j * (j + 1) : ℕ) : ℝ≥0∞) * pw (c + 1) (i + 2) ≤
        ((∑ j ∈ Finset.range (i + 1), j * (j + 1) : ℕ) : ℝ≥0∞) * pw 3 (i + 2) := by
      gcongr
      exact pw_exp_anti (by omega) (by omega)
    refine h2.trans ?_
    have hpos : (((i + 2 : ℕ) : ℝ≥0∞) ^ 3) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : i + 2 ≠ 0))
    have htop : (((i + 2 : ℕ) : ℝ≥0∞) ^ 3) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
    unfold pw
    rw [← div_eq_mul_inv, ENNReal.div_le_iff hpos htop, one_mul]
    have h3 : ∑ j ∈ Finset.range (i + 1), j * (j + 1) ≤ (i + 2) ^ 3 := by
      have h4 := sum_tri i
      have h5 : i * (i + 1) * (i + 2) ≤ (i + 2) ^ 3 := by
        calc i * (i + 1) * (i + 2) ≤ (i + 2) * (i + 2) * (i + 2) := by gcongr <;> omega
          _ = (i + 2) ^ 3 := by ring
      omega
    exact_mod_cast h3
  calc ((∑ j ∈ Finset.range (i + 1), j * (j + 1) : ℕ) : ℝ≥0∞) * (pw (c + 1) (i + 2) * S (i + 2))
      = ((∑ j ∈ Finset.range (i + 1), j * (j + 1) : ℕ) : ℝ≥0∞) * pw (c + 1) (i + 2) * S (i + 2) := by ring
    _ ≤ 1 * S (i + 2) := by gcongr
    _ = S (i + 2) := one_mul _

theorem V_mono (c : ℕ → ℕ) {m : ℕ} (h : V (st c m) ≠ ⊤) (n : ℕ) : V (st c (m + n)) ≠ ⊤ := by
  induction n with
  | zero => exact h
  | succ n ih => exact ne_top_of_le_ne_top ih (V_step_le' (c (m + n)) (st c (m + n)))

/-- The thresholds. -/
def thr (f : ℕ → ℝ) (K : ℕ) (r : ℕ) : ℕ := ⌈f r⌉₊ + K

theorem thr_not_summable (f : ℕ → ℝ) (hf : ∀ r : ℕ, 0 < r → 1 ≤ f r)
    (hs : ¬ Summable (fun r : ℕ => 1 / Real.rpow 2 (f (r + 1)))) (K : ℕ) :
    ¬ Summable (fun r : ℕ => 1 / (2 : ℝ) ^ (thr f K r)) := by
  intro h
  apply hs
  have h1 := ((summable_nat_add_iff 1).2 h).mul_left ((2 : ℝ) ^ (K + 1))
  refine Summable.of_nonneg_of_le (fun r => ?_) (fun r => ?_) h1
  · exact div_nonneg zero_le_one (Real.rpow_nonneg (by norm_num) _)
  · change 1 / Real.rpow 2 (f (r + 1)) ≤ 2 ^ (K + 1) * (1 / (2 : ℝ) ^ (thr f K (r + 1)))
    have h2 : (⌈f (r + 1)⌉₊ : ℝ) ≤ f (r + 1) + 1 :=
      (Nat.ceil_lt_add_one (by linarith [hf (r + 1) (Nat.succ_pos r)])).le
    have h3 : (2 : ℝ) ^ (⌈f (r + 1)⌉₊) ≤ 2 * Real.rpow 2 (f (r + 1)) := by
      rw [← Real.rpow_natCast]
      have : 2 * Real.rpow 2 (f (r + 1)) = (2 : ℝ) ^ (f (r + 1) + 1) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]; rfl
      rw [this]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
    have h4 : 0 < Real.rpow 2 (f (r + 1)) := Real.rpow_pos_of_pos (by norm_num) _
    unfold thr
    have e1 : (2 : ℝ) ^ (⌈f (r + 1)⌉₊ + K) = 2 ^ ⌈f (r + 1)⌉₊ * 2 ^ K := pow_add _ _ _
    have e2 : (2 : ℝ) ^ (K + 1) = 2 ^ K * 2 := pow_succ _ _
    rw [mul_one_div, div_le_div_iff₀ h4 (by positivity), one_mul, e1, e2]
    calc (2 : ℝ) ^ ⌈f (r + 1)⌉₊ * 2 ^ K ≤ 2 * Real.rpow 2 (f (r + 1)) * 2 ^ K := by gcongr
      _ = 2 ^ K * 2 * Real.rpow 2 (f (r + 1)) := by ring

theorem wt_add (c : ℕ → ℕ) (m n : ℕ) : wt c 0 (m + n) = wt c 0 m + wt c m n := by
  unfold wt
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [zero_add]

/-- The value of the multiple zeta-star series. -/
def zs {r : ℕ} (k : Fin (r + 1) → ℕ) : ℝ :=
  ∑' n : {n : Fin (r + 1) → ℕ // Antitone n ∧ ∀ i, 0 < n i}, 1 / ∏ i : Fin (r + 1), (n.val i : ℝ) ^ k i

def appr (f : ℕ → ℝ) : Set ℝ :=
  {x | 1 ≤ x ∧ ∀ R : ℕ, ∃ (r : ℕ) (k : Fin (r + 1) → ℕ),
      R ≤ r + 1 ∧ 2 ≤ k 0 ∧ (∀ i, 1 ≤ k i) ∧
      |x - zs k| < 1 / Real.rpow 2 ((↑(∑ i : Fin (r + 1), k i) : ℝ) + f (r + 1))}

theorem main_thm (f : ℕ → ℝ) (hf : ∀ r : ℕ, 0 < r → 1 ≤ f r)
    (hs : ¬ Summable (fun r : ℕ => 1 / Real.rpow 2 (f (r + 1)))) :
    volume (Set.Ioi (1 : ℝ) \ appr f) = 0 := by
  have a1 : ∀ᵐ x : ℝ, ∀ (l : List ℕ) (K : ℕ), V (stl l) ≠ ⊤ → x ∉ ⋂ n, A (thr f K) n l.length (stl l) := by
    rw [ae_all_iff]; intro l
    rw [ae_all_iff]; intro K
    by_cases hV : V (stl l) = ⊤
    · exact Filter.Eventually.of_forall fun x h => absurd hV h
    · have h0 := null_A (thr f K) (thr_not_summable f hf hs K) l.length hV
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx _
      exact hx
  have a2 : ∀ᵐ x : ℝ, ∀ (l : List ℕ), V (stl l) ≠ ⊤ → x ∉ ⋂ n, A (fun _ => 2) n l.length (stl l) := by
    rw [ae_all_iff]; intro l
    by_cases hV : V (stl l) = ⊤
    · exact Filter.Eventually.of_forall fun x h => absurd hV h
    · have h2 : ¬ Summable (fun _ : ℕ => 1 / (2 : ℝ) ^ 2) := by
        rw [summable_const_iff]; norm_num
      have h0 := null_A (fun _ => 2) h2 l.length hV
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx _
      exact hx
  have a3 : ∀ᵐ x : ℝ, ∀ (l : List ℕ), V (stl l) ≠ ⊤ → Y (stl l) ≠ ⊤ → ∑' n, G n (stl l) x ≠ ⊤ := by
    rw [ae_all_iff]; intro l
    by_cases hV : V (stl l) = ⊤
    · exact Filter.Eventually.of_forall fun x h => absurd hV h
    by_cases hY : Y (stl l) = ⊤
    · exact Filter.Eventually.of_forall fun x _ h => absurd hY h
    · have h0 := null_G hV hY
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx _ _
      exact hx
  have hae : ∀ᵐ x : ℝ, 1 < x → x ∈ appr f := by
    filter_upwards [a1, a2, a3] with x h1 h2 h3 hx
    refine ⟨hx.le, ?_⟩
    intro R
    obtain ⟨c, hc⟩ := exists_digits hx
    obtain ⟨m0, hm0, hV0⟩ := exists_bounded hc
    -- a digit which is at least 2
    obtain ⟨m1, hm1, hcm1⟩ : ∃ m1, m0 ≤ m1 ∧ 2 ≤ c m1 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨l, hl, hls⟩ := exists_stl c m0
      refine h2 l (by rw [hls]; exact hV0) ?_
      rw [Set.mem_iInter]
      intro n
      rw [hls, hl]
      exact mem_A (fun _ => 2) c n m0 m0 (fun i _ => hcon (m0 + i) (by omega)) (hc _)
    have hV1 : V (st c m1) ≠ ⊤ := by
      have := V_mono c hV0 (m1 - m0)
      rwa [show m0 + (m1 - m0) = m1 by omega] at this
    set m2 := m1 + 1 with hm2
    have hV2 : V (st c m2) ≠ ⊤ := V_mono c hV1 1
    have hY2 : Y (st c m2) ≠ ⊤ := ne_top_of_le_ne_top hV1 (Y_stp_le (c m1) hcm1 (st c m1))
    have hG : ∑' n, G n (st c m2) x ≠ ⊤ := by
      obtain ⟨l, hl, hls⟩ := exists_stl c m2
      have := h3 l (by rw [hls]; exact hV2) (by rw [hls]; exact hY2)
      rwa [hls] at this
    set B : ℝ≥0∞ := V (st c m2) + ∑' n, G n (st c m2) x with hB
    have hBtop : B ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hV2, hG⟩
    have hbd : ∀ n, (2 : ℝ≥0∞) ^ (wt c m2 n) * V (st c (m2 + n)) ≤ B := fun n =>
      (V_bound c hc m2 n).trans (add_le_add le_rfl (ENNReal.sum_le_tsum _))
    obtain ⟨K, hK⟩ : ∃ K : ℕ, (2 : ℝ≥0∞) ^ (wt c 0 m2) * B < 2 ^ K := by
      obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt (ENNReal.mul_ne_top
        (ENNReal.pow_ne_top (by norm_num) : (2 : ℝ≥0∞) ^ (wt c 0 m2) ≠ ⊤) hBtop)
      refine ⟨K, hK.trans ?_⟩
      exact_mod_cast Nat.lt_two_pow_self
    -- a large digit
    obtain ⟨m, hm, hcm⟩ : ∃ m, max m2 R ≤ m ∧ thr f K m ≤ c m := by
      by_contra hcon
      push Not at hcon
      obtain ⟨l, hl, hls⟩ := exists_stl c (max m2 R)
      have hVm : V (st c (max m2 R)) ≠ ⊤ := by
        have := V_mono c hV2 (max m2 R - m2)
        rwa [show m2 + (max m2 R - m2) = max m2 R by omega] at this
      refine h1 l K (by rw [hls]; exact hVm) ?_
      rw [Set.mem_iInter]
      intro n
      rw [hls, hl]
      exact mem_A (thr f K) c n (max m2 R) (max m2 R) (fun i _ => hcon (max m2 R + i) (by omega)) (hc _)
    have hm2m : m2 ≤ m := le_trans (le_max_left _ _) hm
    have hRm : R ≤ m := le_trans (le_max_right _ _) hm
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    refine ⟨r, fun i => c i + 1, hRm, ?_, fun i => Nat.succ_le_succ (Nat.zero_le _), ?_⟩
    · have h0 : 1 ≤ c 0 := by
        by_contra h
        have h1 := (hc 1).1
        change stp (c 0) (fun _ => 1) 1 < _ at h1
        rw [show c 0 = 0 by omega, harmonic_top] at h1
        exact not_top_lt h1
      change 2 ≤ c ((0 : Fin (r + 1)) : ℕ) + 1
      rw [Fin.val_zero]
      omega
    · set S := st c (r + 1) with hS
      have hzs : zs (fun i : Fin (r + 1) => c i + 1) = (S 1).toReal := by
        unfold zs
        rw [← Z_toReal, hS, st_eq_Z]
      have hx1 := (hc (r + 1)).1
      rw [← hS] at hx1
      have hS1 : S 1 ≠ ⊤ := ne_top_of_lt hx1
      have hx2 : ENNReal.ofReal x ≤ S 1 + b (c (r + 1)) S := by
        have h5 := (hc (r + 2)).2
        change _ ≤ step (c (r + 1) + 1) S 1 + V (step (c (r + 1) + 1) S) at h5
        rwa [step_one, add_assoc, add_comm (b _ S), V_add_b] at h5
      have hVS : V S ≠ ⊤ := by
        have := V_mono c hV2 (r + 1 - m2)
        rwa [show m2 + (r + 1 - m2) = r + 1 by omega] at this
      have hwt : wt c 0 (r + 1) = wt c 0 m2 + wt c m2 (r + 1 - m2) := by
        rw [← wt_add, show m2 + (r + 1 - m2) = r + 1 by omega]
      have hVK : (2 : ℝ≥0∞) ^ (wt c 0 (r + 1)) * V S < 2 ^ K := by
        refine lt_of_le_of_lt ?_ hK
        rw [hwt, pow_add, mul_assoc]
        gcongr
        have := hbd (r + 1 - m2)
        rwa [show m2 + (r + 1 - m2) = r + 1 by omega] at this
      -- everything in real numbers
      have hv : (2 : ℝ) ^ (wt c 0 (r + 1)) * (V S).toReal < 2 ^ K := by
        have h6 := (ENNReal.toReal_lt_toReal (ne_top_of_lt hVK) (ENNReal.pow_ne_top (by norm_num))).2 hVK
        rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at h6
      have hb : b (c (r + 1)) S ≤ pw (thr f K (r + 1)) 2 * V S :=
        (b_anti hcm S).trans (b_le _ S)
      have hbtop : pw (thr f K (r + 1)) 2 * V S ≠ ⊤ := ENNReal.mul_ne_top (pw_ne_top _ (by norm_num)) hVS
      have hx3 : x ≤ (S 1).toReal + 1 / 2 ^ (thr f K (r + 1)) * (V S).toReal := by
        have h7 : ENNReal.ofReal x ≤ S 1 + pw (thr f K (r + 1)) 2 * V S := hx2.trans (add_le_add le_rfl hb)
        have h8 := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨hS1, hbtop⟩)).1 h7
        rw [ENNReal.toReal_add hS1 hbtop, ENNReal.toReal_mul, pw_eq_ofReal _ (by norm_num),
          ENNReal.toReal_ofReal (by positivity)] at h8
        exact_mod_cast h8
      have hx4 : (S 1).toReal < x := (ENNReal.lt_ofReal_iff_toReal_lt hS1).1 hx1
      rw [hzs, abs_of_pos (by linarith)]
      have hsum : (∑ i : Fin (r + 1), (c i + 1)) = wt c 0 (r + 1) := by
        unfold wt
        rw [Fin.sum_univ_eq_sum_range (fun i => c i + 1)]
        apply Finset.sum_congr rfl
        intro i _
        rw [zero_add]
      rw [hsum]
      have hceil : f (r + 1) ≤ (⌈f (r + 1)⌉₊ : ℝ) := Nat.le_ceil _
      have hpow : Real.rpow 2 ((wt c 0 (r + 1) : ℝ) + f (r + 1)) ≤ 2 ^ (wt c 0 (r + 1)) * 2 ^ (⌈f (r + 1)⌉₊) := by
        rw [← pow_add, ← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        linarith
      have hrp : 0 < Real.rpow 2 ((wt c 0 (r + 1) : ℝ) + f (r + 1)) := Real.rpow_pos_of_pos (by norm_num) _
      have h9 : 1 / (2 : ℝ) ^ (thr f K (r + 1)) * (V S).toReal < 1 / (2 ^ (wt c 0 (r + 1)) * 2 ^ (⌈f (r + 1)⌉₊)) := by
        unfold thr
        rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul, pow_add]
        calc (V S).toReal * (2 ^ wt c 0 (r + 1) * 2 ^ ⌈f (r + 1)⌉₊)
            = (2 ^ wt c 0 (r + 1) * (V S).toReal) * 2 ^ ⌈f (r + 1)⌉₊ := by ring
          _ < 2 ^ K * 2 ^ ⌈f (r + 1)⌉₊ := by gcongr
          _ = 2 ^ ⌈f (r + 1)⌉₊ * 2 ^ K := by ring
      have h10 : 1 / ((2 : ℝ) ^ (wt c 0 (r + 1)) * 2 ^ (⌈f (r + 1)⌉₊)) ≤
          1 / Real.rpow 2 ((wt c 0 (r + 1) : ℝ) + f (r + 1)) := one_div_le_one_div_of_le hrp hpow
      linarith
  rw [ae_iff] at hae
  refine measure_mono_null ?_ hae
  rintro x ⟨hx1, hx2⟩
  exact fun h => hx2 (h hx1)

end
end R4.mzv

/-- Conjecture 1.3 of arXiv:2503.23286. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_23286.main := by
  intro f hf hs
  exact R4.mzv.main_thm f hf hs
