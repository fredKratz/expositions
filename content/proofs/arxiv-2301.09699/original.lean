import OMAStatements.S_arxiv_2301_09699
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

open Set Filter Finset
open scoped Topology BigOperators

namespace Proof_S_arxiv_2301_09699

noncomputable section

private def q5 (t : ℝ) := Real.log (Real.Gamma t)
private def q4 (N : ℕ) (t : ℝ) := Real.BohrMollerup.logGammaSeq t N
private def q9 (N : ℕ) (t : ℝ) :=
  Real.log (N : ℝ) - ∑ i ∈ range (N + 1), (t + i)⁻¹

private lemma q27 {t : ℝ} (ht : 0 < t) :
    HasDerivAt q5 (deriv Real.Gamma t / Real.Gamma t) t := by
  have hd : DifferentiableAt ℝ Real.Gamma t :=
    Real.differentiableAt_Gamma (fun i => by
      have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith)
  exact hd.hasDerivAt.log (Real.Gamma_pos_of_pos ht).ne'

private lemma q7 (N : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (q4 N) (q9 N t) t := by
  have h (i : ℕ) : HasDerivAt (fun u : ℝ => Real.log (u + i)) (t + i)⁻¹ t := by
    have hp : 0 < t + (i : ℝ) := by positivity
    simpa [one_div] using ((hasDerivAt_id t).add_const (i : ℝ)).log hp.ne'
  change HasDerivAt (fun u : ℝ => u * Real.log (N : ℝ) + Real.log (N.factorial : ℝ) -
    ∑ i ∈ range (N + 1), Real.log (u + i)) _ t
  simpa [q9] using
    (((hasDerivAt_id t).mul_const (Real.log (N : ℝ))).add_const
      (Real.log (N.factorial : ℝ))).fun_sub (HasDerivAt.fun_sum fun i _ => h i)

private lemma q61 (N : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (q9 N) (∑ i ∈ range (N + 1), ((t + i)⁻¹)^2) t := by
  have h (i : ℕ) : HasDerivAt (fun u : ℝ => (u + i)⁻¹) (-((t + i)⁻¹)^2) t := by
    have hp : 0 < t + (i : ℝ) := by positivity
    simpa [div_eq_mul_inv, inv_pow] using ((hasDerivAt_id t).add_const (i : ℝ)).fun_inv hp.ne'
  change HasDerivAt (fun u : ℝ => Real.log (N : ℝ) - ∑ i ∈ range (N + 1), (u + i)⁻¹) _ t
  simpa [sum_neg_distrib] using
    (hasDerivAt_const t (Real.log (N : ℝ))).fun_sub (HasDerivAt.fun_sum fun i _ => h i)

/-- Removing the first logarithmic term leaves a convex function. Its limit gives
strict convexity of log-Gamma when the first term is restored. -/
private lemma q21 (N : ℕ) :
    ConvexOn ℝ (Ioi 0) (fun t => q4 N t + Real.log t) := by
  have hlog (i : ℕ) : ConcaveOn ℝ (Ioi 0) (fun t : ℝ => Real.log (t + i)) := by
    refine (strictConcaveOn_log_Ioi.concaveOn.translate_left (i : ℝ)).subset ?_ (convex_Ioi _)
    intro t ht
    change 0 < (i : ℝ) + t
    have h : 0 < t := ht
    positivity
  have hsum (m : ℕ) :
      ConcaveOn ℝ (Ioi 0) (fun t => ∑ i ∈ range m, Real.log (t + (i : ℝ) + 1)) := by
    induction m with
    | zero => simpa using (concaveOn_const (c := (0 : ℝ)) (convex_Ioi (0 : ℝ)))
    | succ m hm =>
        refine (hm.add (hlog (m + 1))).congr ?_
        intro t _
        simp [Finset.sum_range_succ, Nat.cast_add, add_assoc]
  have hlin : ConvexOn ℝ (Ioi 0) (fun t : ℝ => t * Real.log (N : ℝ) + Real.log (N.factorial : ℝ)) := by
    refine ⟨convex_Ioi _, ?_⟩
    intro x _ y _ a b _ _ hab
    simp only [smul_eq_mul]
    linear_combination -(Real.log (N.factorial : ℝ)) * hab
  refine (hlin.sub (hsum N)).congr ?_
  intro t _
  simp [q4, Real.BohrMollerup.logGammaSeq, Finset.sum_range_succ', Nat.cast_add_one, add_assoc]
  ring

private lemma q18 (N : ℕ) : StrictConvexOn ℝ (Ioi 0) (q4 N) :=
  ((q21 N).sub_strictConcaveOn strictConcaveOn_log_Ioi).congr (fun _ _ => by simp)

private lemma q22 : StrictConvexOn ℝ (Ioi 0) q5 := by
  have h : ConvexOn ℝ (Ioi 0) (fun t => q5 t + Real.log t) := by
    refine ⟨convex_Ioi _, ?_⟩
    intro x hx y hy a b ha hb hab
    have hz := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
    exact le_of_tendsto_of_tendsto
      ((Real.BohrMollerup.tendsto_log_gamma hz).add_const _)
      (((Real.BohrMollerup.tendsto_log_gamma hx).add_const _).const_smul a |>.add
        ((Real.BohrMollerup.tendsto_log_gamma hy).add_const _ |>.const_smul b))
      (Eventually.of_forall fun N => (q21 N).2 hx hy ha hb hab)
  exact (h.sub_strictConcaveOn strictConcaveOn_log_Ioi).congr (fun _ _ => by simp)

private lemma q10 {F : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hF : StrictConvexOn ℝ (Ioi 0) F)
    (hd : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ F t)
    (hc' : 0 ≤ deriv F c) :
    StrictMonoOn F (Ici c) ∧ SurjOn F (Ioi c) (Ioi (F c)) := by
  have hs {u v : ℝ} (hu : c ≤ u) (huv : u < v) : F u < F v := by
    have hc0 : c ∈ Ioi (0 : ℝ) := hc
    have hu0 : u ∈ Ioi (0 : ℝ) := hc.trans_le hu
    have hv0 : v ∈ Ioi (0 : ℝ) := hu0.trans huv
    have hd0 : 0 ≤ deriv F u :=
      hc'.trans ((hF.strictMonoOn_deriv hd).monotoneOn hc0 hu0 hu)
    have hh := hd0.trans_lt (hF.deriv_lt_slope hu0 hv0 huv (hd u hu0))
    rwa [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr huv), sub_pos] at hh
  refine ⟨fun _ hu _ _ huv => hs hu huv, ?_⟩
  intro z hz
  have hd1 : 0 < deriv F (c + 1) :=
    hc'.trans_lt (hF.strictMonoOn_deriv hd hc (by change 0 < c + 1; linarith) (by linarith))
  let v := c + 1 + (|z - F (c + 1)| + 1) / deriv F (c + 1)
  have hv : c + 1 < v := by
    dsimp [v]
    have : 0 < (|z - F (c + 1)| + 1) / deriv F (c + 1) := by positivity
    linarith
  have hp : 0 < v - (c + 1) := sub_pos.mpr hv
  have hslope := hF.convexOn.deriv_le_slope (show 0 < c + 1 by linarith)
    (show 0 < v by linarith) hv (hd _ (by linarith))
  rw [slope_def_field, le_div_iff₀ hp] at hslope
  have hv' : deriv F (c + 1) * (v - (c + 1)) = |z - F (c + 1)| + 1 := by
    dsimp [v]
    field_simp
    ring
  rw [hv'] at hslope
  have hzv : z ≤ F v := by linarith [le_abs_self (z - F (c + 1))]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (by linarith : c ≤ v)
    (fun t ht => (hd t (hc.trans_le ht.1)).continuousAt.continuousWithinAt)
    (show z ∈ Icc (F c) (F v) from ⟨hz.le, hzv⟩)
  have hct : c < t := lt_of_le_of_ne ht.1 (by
    intro h
    subst t
    exact hz.ne he)
  exact ⟨t, hct, he⟩

private def q8 (F : ℝ → ℝ) (c : ℝ) := Function.invFunOn F (Ioi c)

private lemma q6 {F : ℝ → ℝ} {c z : ℝ}
    (hF : SurjOn F (Ioi c) (Ioi (F c))) (hz : F c < z) :
    c < q8 F c z ∧ F (q8 F c z) = z := by
  obtain ⟨t, ht, rfl⟩ := hF hz
  exact ⟨Function.invFunOn_mem ⟨t, ht, rfl⟩, Function.invFunOn_eq ⟨t, ht, rfl⟩⟩

private lemma q62 {F : ℝ → ℝ} {c z : ℝ}
    (hm : StrictMonoOn F (Ici c)) (hs : SurjOn F (Ioi c) (Ioi (F c)))
    (hz : F c < z) : ContinuousAt (q8 F c) z := by
  have hy := q6 hs hz
  rw [Metric.continuousAt_iff]
  intro ε he
  let d := min (ε / 2) ((q8 F c z - c) / 2)
  have hd : 0 < d := lt_min (by positivity) (by linarith [hy.1])
  have hde : d < ε := (min_le_left _ _).trans_lt (by linarith)
  let u := q8 F c z - d
  let v := q8 F c z + d
  have hu : c < u := by
    dsimp [u]
    have := min_le_right (ε / 2) ((q8 F c z - c) / 2)
    linarith [hy.1]
  have huv : u < q8 F c z ∧ q8 F c z < v := by
    dsimp [u, v]
    constructor <;> linarith
  have hFu : F u < z := hy.2 ▸ hm hu.le hy.1.le huv.1
  have hFv : z < F v := hy.2 ▸ hm hy.1.le (hy.1.trans huv.2).le huv.2
  refine ⟨min (z - F u) (F v - z), lt_min (sub_pos.mpr hFu) (sub_pos.mpr hFv), ?_⟩
  intro w hw
  rw [Real.dist_eq, abs_lt] at hw
  have huw : F u < w := by linarith [hw.1, min_le_left (z - F u) (F v - z)]
  have hvw : w < F v := by linarith [hw.2, min_le_right (z - F u) (F v - z)]
  have hws := q6 hs ((hm self_mem_Ici hu.le hu).trans huw)
  have hl : u < q8 F c w := by
    by_contra! hh
    exact huw.not_ge (hws.2 ▸ hm.monotoneOn hws.1.le hu.le hh)
  have hr : q8 F c w < v := by
    by_contra! hh
    exact hvw.not_ge (hws.2 ▸ hm.monotoneOn (hu.le.trans (huv.1.trans huv.2).le) hws.1.le hh)
  rw [Real.dist_eq, abs_lt]
  dsimp [u] at hl
  dsimp [v] at hr
  constructor <;> linarith


private lemma q57 {F : ℝ → ℝ} {A : ℕ → ℝ → ℝ} {c z : ℝ}
    (hc : 0 < c) (hF : SurjOn F (Ioi c) (Ioi (F c)))
    (hm : StrictMonoOn F (Ici c)) (hz : F c < z)
    (hA : ∀ᶠ n in atTop, StrictMonoOn (A n) (Ici c) ∧ SurjOn (A n) (Ioi c) (Ioi (A n c)))
    (ht : ∀ t : ℝ, 0 < t → Tendsto (fun n => A n t) atTop (𝓝 (F t))) :
    Tendsto (fun n => q8 (A n) c z) atTop (𝓝 (q8 F c z)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hy := q6 hF hz
  let d := min (ε / 2) ((q8 F c z - c) / 2)
  have hd : 0 < d := lt_min (by positivity) (by linarith [hy.1])
  have hde : d < ε := (min_le_left _ _).trans_lt (by linarith)
  let u := q8 F c z - d
  let v := q8 F c z + d
  have hu : c < u := by
    dsimp [u]
    have := min_le_right (ε / 2) ((q8 F c z - c) / 2)
    linarith [hy.1]
  have huv : u < q8 F c z ∧ q8 F c z < v := by
    dsimp [u, v]
    constructor <;> linarith
  have hFu : F u < z := hy.2 ▸ hm hu.le hy.1.le huv.1
  have hFv : z < F v := hy.2 ▸ hm hy.1.le (hy.1.trans huv.2).le huv.2
  filter_upwards [hA, (ht u (hc.trans hu)).eventually_lt_const hFu,
    (ht v (hc.trans (hy.1.trans huv.2))).eventually_const_lt hFv] with n hn hnu hnv
  have hws := q6 hn.2 ((hn.1 self_mem_Ici hu.le hu).trans hnu)
  have hl : u < q8 (A n) c z := by
    by_contra! hh
    exact hnu.not_ge (hws.2 ▸ hn.1.monotoneOn hws.1.le hu.le hh)
  have hr : q8 (A n) c z < v := by
    by_contra! hh
    exact hnv.not_ge (hws.2 ▸ hn.1.monotoneOn (hu.le.trans (huv.1.trans huv.2).le) hws.1.le hh)
  rw [Real.dist_eq, abs_lt]
  dsimp [u] at hl
  dsimp [v] at hr
  constructor <;> linarith

/-- The inverse slope and the reciprocals of translated arguments generate a
class of nonnegative functions closed under the negative derivative. -/
private inductive Weight
  | zero
  | recip (i : ℕ)
  | slopeInv
  | add (u v : Weight)
  | mul (u v : Weight)

private def Weight.val (N : ℕ) (t : ℝ) : Weight → ℝ
  | .zero => 0
  | .recip i => (t + i)⁻¹
  | .slopeInv => (q9 N t)⁻¹
  | .add u v => u.val N t + v.val N t
  | .mul u v => u.val N t * v.val N t

private def q24 : ℕ → Weight
  | 0 => .zero
  | n + 1 => .add (q24 n) (.mul (.recip n) (.recip n))

private lemma q52 (N n : ℕ) (t : ℝ) :
    (q24 n).val N t = ∑ i ∈ range n, ((t + i)⁻¹)^2 := by
  induction n with
  | zero => simp [q24, Weight.val]
  | succ n ih => simp [q24, Weight.val, ih, Finset.sum_range_succ, pow_two]

private def Weight.next (N : ℕ) : Weight → Weight
  | .zero => .zero
  | .recip i => .mul (.recip i) (.recip i)
  | .slopeInv => .mul (.mul .slopeInv .slopeInv) (q24 (N + 1))
  | .add u v => .add (u.next N) (v.next N)
  | .mul u v => .add (.mul (u.next N) v) (.mul u (v.next N))

private lemma q53 (N : ℕ) {t : ℝ} (ht : 0 < t) (hs : 0 < q9 N t)
    (w : Weight) : 0 ≤ w.val N t := by
  induction w with
  | zero => simp [Weight.val]
  | recip i => simp only [Weight.val]; positivity
  | slopeInv => exact inv_nonneg.mpr hs.le
  | add u v hu hv => exact add_nonneg hu hv
  | mul u v hu hv => exact mul_nonneg hu hv

private lemma q58 (N : ℕ) {t : ℝ} (ht : 0 < t) (hs : 0 < q9 N t)
    (w : Weight) :
    HasDerivAt (fun u => w.val N u) (-((w.next N).val N t)) t := by
  induction w with
  | zero => simpa [Weight.val, Weight.next] using hasDerivAt_const t (0 : ℝ)
  | recip i =>
      have hp : 0 < t + (i : ℝ) := by positivity
      simpa [Weight.val, Weight.next, div_eq_mul_inv, inv_pow, pow_two] using
        ((hasDerivAt_id t).add_const (i : ℝ)).fun_inv hp.ne'
  | slopeInv =>
      convert! (q61 N ht).fun_inv hs.ne' using 1
      simp only [Weight.val, Weight.next, q52, div_eq_mul_inv, pow_two]
      ring
  | add u v hu hv =>
      convert! hu.fun_add hv using 1
      simp only [Weight.val, Weight.next]
      ring
  | mul u v hu hv =>
      convert! hu.fun_mul hv using 1
      simp only [Weight.val, Weight.next]
      ring

private def q19 (N : ℕ) : ℕ → Weight
  | 0 => .slopeInv
  | n + 1 => .mul ((q19 N n).next N) .slopeInv

private def q3 (N : ℕ) (c : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun z => q8 (q4 N) c z - 2
  | n + 1 => fun z => (-1 : ℝ)^n * (q19 N n).val N (q8 (q4 N) c z)

private lemma q43 {N : ℕ} {c z : ℝ} (hc : 0 < c)
    (h : 0 < q9 N c) (hz : q4 N c < z) :
    HasDerivAt (q8 (q4 N) c) (q9 N (q8 (q4 N) c z))⁻¹ z := by
  have hB := q10 hc (q18 N) (fun t ht => (q7 N ht).differentiableAt)
    (by rw [(q7 N hc).deriv]; exact h.le)
  have hy := q6 hB.2 hz
  have hhy := hc.trans hy.1
  have hp := (q18 N).strictMonoOn_deriv (fun _ ht => (q7 N ht).differentiableAt)
    hc hhy hy.1
  rw [(q7 N hc).deriv, (q7 N hhy).deriv] at hp
  exact (q7 N hhy).of_local_left_inverse (q62 hB.1 hB.2 hz)
    (h.trans hp).ne' ((eventually_gt_nhds hz).mono fun _ hw => (q6 hB.2 hw).2)

private lemma q46 {N : ℕ} {c z : ℝ} (hc : 0 < c)
    (h : 0 < q9 N c) (hz : q4 N c < z) (n : ℕ) :
    HasDerivAt (q3 N c n) (q3 N c (n + 1) z) z := by
  have hg := q43 hc h hz
  cases n with
  | zero => simpa [q3, q19, Weight.val] using hg.sub_const 2
  | succ n =>
      have hs := q10 hc (q18 N) (fun t ht => (q7 N ht).differentiableAt)
        (by rw [(q7 N hc).deriv]; exact h.le)
      have hy := (q6 hs.2 hz).1
      have hhy := hc.trans hy
      have hp := (q18 N).strictMonoOn_deriv
        (fun _ ht => (q7 N ht).differentiableAt) hc hhy hy
      rw [(q7 N hc).deriv, (q7 N hhy).deriv] at hp
      convert! (((q58 N hhy (h.trans hp) (q19 N n)).comp z hg).const_mul
        ((-1 : ℝ)^n)) using 1
      all_goals simp [q3, q19, Weight.val, pow_succ]

private lemma q54 {N : ℕ} {c z : ℝ} (hc : 0 < c)
    (h : 0 < q9 N c) (hz : q4 N c < z) (n : ℕ) :
    0 ≤ (-1 : ℝ)^n * q3 N c (n + 1) z := by
  have hs := q10 hc (q18 N) (fun t ht => (q7 N ht).differentiableAt)
    (by rw [(q7 N hc).deriv]; exact h.le)
  have hy := (q6 hs.2 hz).1
  have hhy := hc.trans hy
  have hp := (q18 N).strictMonoOn_deriv
    (fun _ ht => (q7 N ht).differentiableAt) hc hhy hy
  rw [(q7 N hc).deriv, (q7 N hhy).deriv] at hp
  simp only [q3, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  exact q53 N hhy (h.trans hp) _

private lemma q47 (b : ℝ) (n : ℕ) (g : ℕ → ℝ → ℝ)
    (hg : ∀ k t, b < t → HasDerivAt (g k) (g (k + 1) t) t)
    (r : Fin (n + 1) → ℝ) (hr : StrictMono r)
    (hb : ∀ i, b < r i) (hz : ∀ i, g 0 (r i) = 0) :
    ∃ t, b < t ∧ g n t = 0 := by
  classical
  induction n generalizing g with
  | zero => exact ⟨r 0, hb 0, hz 0⟩
  | succ n ih =>
      have hex (i : Fin (n + 1)) :
          ∃ t ∈ Ioo (r i.castSucc) (r i.succ), g 1 t = 0 := by
        have hi : i.castSucc < i.succ := by exact Nat.lt_succ_self i.val
        refine exists_hasDerivAt_eq_zero (hr hi) (fun t ht => ?_)
          ((hz i.castSucc).trans (hz i.succ).symm) (fun t ht => hg 0 t ((hb _).trans ht.1))
        exact (hg 0 t ((hb _).trans_le ht.1)).continuousAt.continuousWithinAt
      choose w hw hwz using hex
      have hmono : StrictMono w := by
        intro i j hij
        have hle : i.succ ≤ j.castSucc := by
          exact Nat.succ_le_of_lt hij
        exact ((hw i).2.trans_le (hr.monotone hle)).trans (hw j).1
      obtain ⟨t, ht, hz⟩ := ih (fun k => g (k + 1)) (fun k t ht => hg (k + 1) t ht)
        w hmono (fun i => (hb _).trans (hw i).1) hwz
      exact ⟨t, ht, hz⟩

open Polynomial in
private lemma q33 {P : ℝ[X]} {n : ℕ} (h : P.natDegree ≤ n) (t : ℝ) :
    ((Polynomial.derivative^[n]) P).eval t = (n.factorial : ℝ) * P.coeff n := by
  have hdeg : ((Polynomial.derivative^[n]) P).natDegree ≤ 0 :=
    (Polynomial.natDegree_iterate_derivative P n).trans (by omega)
  rw [Polynomial.eq_C_of_natDegree_le_zero hdeg, Polynomial.eval_C, Polynomial.coeff_iterate_derivative]
  simp [Nat.descFactorial_self, nsmul_eq_mul]

open Polynomial in
/-- Repeated Rolle gives the sign of the highest coefficient from the derivative
of the same order at a point between interpolation q12. -/
private lemma q25 (b : ℝ) (n : ℕ) (g : ℕ → ℝ → ℝ)
    (hg : ∀ k t, b < t → HasDerivAt (g k) (g (k + 1) t) t)
    (hpos : ∀ t, b < t → 0 ≤ (-1 : ℝ)^n * g (n + 1) t)
    (s : Finset ℝ) (hcard : s.card = n + 2) (hb : ∀ t ∈ s, b < t)
    (P : ℝ[X]) (hP : P.natDegree ≤ n + 1) (he : ∀ t ∈ s, P.eval t = g 0 t) :
    0 ≤ (-1 : ℝ)^n * P.coeff (n + 1) := by
  let G : ℕ → ℝ → ℝ := fun k t => g k t - ((Polynomial.derivative^[k]) P).eval t
  have hG k t (ht : b < t) : HasDerivAt (G k) (G (k + 1) t) t := by
    simpa [G, Function.iterate_succ_apply'] using
      (hg k t ht).fun_sub (((Polynomial.derivative^[k]) P).hasDerivAt t)
  let r := s.orderEmbOfFin hcard
  have hr i : r i ∈ s := s.orderEmbOfFin_mem hcard i
  obtain ⟨t, ht, hzero⟩ := q47 b (n + 1) G hG r r.strictMono
    (fun i => hb _ (hr i)) (fun i => sub_eq_zero.mpr (he _ (hr i)).symm)
  have heq : g (n + 1) t = ((n + 1).factorial : ℝ) * P.coeff (n + 1) :=
    (sub_eq_zero.mp hzero).trans (q33 hP t)
  have hpos' := hpos t ht
  rw [heq, mul_left_comm] at hpos'
  exact nonneg_of_mul_nonneg_right hpos' (by positivity)

open Polynomial Lagrange

private def q1 (f : ℝ → ℝ) (s : Finset ℝ) : ℝ[X] := interpolate s id f
private def q2 (f : ℝ → ℝ) (s : Finset ℝ) (n : ℕ) := (q1 f s).coeff n

private lemma q28 (f : ℝ → ℝ) (s : Finset ℝ) : (q1 f s).degree < s.card :=
  degree_interpolate_lt f (Set.injOn_id _)

private lemma q44 {f : ℝ → ℝ} {s : Finset ℝ} {t : ℝ} (ht : t ∈ s) :
    (q1 f s).eval t = f t :=
  eval_interpolate_at_node f (Set.injOn_id _) ht

private lemma q49 (f : ℝ → ℝ) (s : Finset ℝ) :
    q2 f s (s.card - 1) = ∑ t ∈ s, f t / ∏ u ∈ s.erase t, (t - u) := by
  rw [q2, Lagrange.coeff_eq_sum (v := id) (Set.injOn_id _) (q28 f s)]
  exact Finset.sum_congr rfl fun t ht => by simp only [id_eq, q44 ht]

private lemma q64 {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {s : Finset ℝ} {n : ℕ}
    (hn : s.card = n + 1) (h : ∀ t ∈ s, Tendsto (fun N => F N t) atTop (𝓝 (f t))) :
    Tendsto (fun N => q2 (F N) s n) atTop (𝓝 (q2 f s n)) := by
  have he (g : ℝ → ℝ) := q49 g s
  have hsub : s.card - 1 = n := by omega
  simp_rw [hsub] at he
  simp_rw [he]
  exact tendsto_finsetSum _ (fun t ht => (h t ht).div_const _)

private lemma q29 (f : ℝ → ℝ) (s : Finset ℝ) {t : ℝ} (ht : t ∉ s) :
    q1 f (insert t s) = q1 f s + C (q2 f (insert t s) s.card) * nodal s id := by
  classical
  let Q := nodal s (id : ℝ → ℝ)
  have hQ : Q.eval t ≠ 0 :=
    eval_nodal_not_at_node (fun u hu => by exact fun h => ht (h.symm ▸ hu))
  let d := (f t - (q1 f s).eval t) / Q.eval t
  let P := q1 f s + C d * Q
  have hcard : (insert t s).card = s.card + 1 := card_insert_of_notMem ht
  have hP : P.degree < ((insert t s).card : WithBot ℕ) := by
    rw [hcard]
    have h : P.degree ≤ (s.card : WithBot ℕ) := by
      refine (degree_add_le _ _).trans (max_le (q28 f s).le ?_)
      simpa [Q] using degree_mul_le_of_le (degree_C_le (a := d))
        (show Q.degree ≤ (s.card : WithBot ℕ) by simp [Q])
    exact h.trans_lt (by exact_mod_cast Nat.lt_succ_self s.card)
  have heq : P = q1 f (insert t s) := by
    apply Lagrange.eq_interpolate_of_eval_eq (v := id) f (Set.injOn_id _) hP
    intro u hu
    simp only [id_eq, P, eval_add, eval_mul, eval_C]
    rcases mem_insert.mp hu with rfl | hu
    · dsimp only [d]
      field_simp
      ring
    · rw [q44 hu, show Q.eval u = 0 from eval_nodal_at_node (v := id) hu,
        mul_zero, add_zero]
  have hcoeff : P.coeff s.card = d := by
    have hQ' : Q.coeff s.card = 1 := by
      rw [← show Q.natDegree = s.card from natDegree_nodal]
      exact (show Q.Monic from nodal_monic).coeff_natDegree
    simp only [P, coeff_add, coeff_C_mul, coeff_eq_zero_of_degree_lt (q28 f s),
      hQ', mul_one, zero_add]
  have hd : q2 f (insert t s) s.card = d := by rw [q2, ← heq, hcoeff]
  rw [hd]
  exact heq.symm

private lemma q30 (f : ℝ → ℝ) (s : Finset ℝ) {t : ℝ} (ht : t ∉ s) :
    f t - (q1 f s).eval t = q2 f (insert t s) s.card * ∏ u ∈ s, (t - u) := by
  have he := congrArg (Polynomial.eval t) (q29 f s ht)
  rw [q44 (mem_insert_self _ _), eval_add, eval_mul, eval_C, eval_nodal] at he
  simp only [id_eq] at he
  linarith only [he]

/-- Replacing an interpolation q23 changes the divided difference by the
difference of those q12 times the divided difference with both included. -/
private lemma q66 (f : ℝ → ℝ) (s : Finset ℝ) {b z : ℝ}
    (hb : b ∉ s) (hz : z ∉ s) (hbz : b < z) :
    q2 f (insert z s) s.card =
      q2 f (insert b s) s.card + (z - b) * q2 f (insert z (insert b s)) (s.card + 1) := by
  classical
  have hz' : z ∉ insert b s := by simp [hbz.ne', hz]
  have hne : (∏ u ∈ s, (z - u)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun u hu => sub_ne_zero.mpr (fun h => hz (h.symm ▸ hu)))
  have h := q30 f (insert b s) hz'
  have he := congrArg (Polynomial.eval z) (q29 f s hb)
  simp only [eval_add, eval_mul, eval_C, eval_nodal, id_eq] at he
  rw [he, card_insert_of_notMem hb, prod_insert hb] at h
  have h' := q30 f s hz
  apply mul_right_cancel₀ hne
  linear_combination h - h'

private def q14 (b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (s : Finset ℝ) (n : ℕ), s.card = n + 2 → (∀ t ∈ s, b < t) →
    0 ≤ (-1 : ℝ)^n * q2 f s (n + 1)

private lemma q40 {a : ℝ} (ha : 0 < a) (hd : deriv q5 a = 0) :
    q14 (q5 a) (fun z => q8 q5 a z - 2) := by
  classical
  intro s n hn hs
  have hdiff (t : ℝ) (ht : 0 < t) := (q27 ht).differentiableAt
  have hB := q10 ha q22 hdiff (by rw [hd])
  have hne : s.Nonempty := card_pos.mp (by omega)
  let z := s.min' hne
  have hz : q5 a < z := hs _ (min'_mem _ _)
  obtain ⟨c, hac, hcy⟩ := exists_between (q6 hB.2 hz).1
  have hc := ha.trans hac
  have hcz : q5 c < z :=
    (q6 hB.2 hz).2 ▸ hB.1 hac.le (hac.trans hcy).le hcy
  have hdc : 0 < deriv q5 c := by
    rw [← hd]
    exact q22.strictMonoOn_deriv hdiff ha hc hac
  have hC := q10 hc q22 hdiff hdc.le
  obtain ⟨d, had, hdc'⟩ := exists_between hac
  have hc0 : 0 < d := ha.trans had
  have hlt : q5 d < q5 c := hB.1 had.le hac.le hdc'
  have hlim (t : ℝ) (ht : 0 < t) : Tendsto (fun N => q4 N t) atTop (𝓝 (q5 t)) :=
    Real.BohrMollerup.tendsto_log_gamma ht
  have hsl : ∀ᶠ N in atTop, 0 < q9 N c := by
    filter_upwards [(hlim d hc0).eventually_lt (hlim c hc) hlt] with N hN
    have hsec := (q18 N).convexOn.slope_le_of_hasDerivAt hc0 hc hdc' (q7 N hc)
    apply lt_of_lt_of_le _ hsec
    rw [slope_def_field]
    exact div_pos (sub_pos.mpr hN) (sub_pos.mpr hdc')
  have hA : ∀ᶠ N in atTop, StrictMonoOn (q4 N) (Ici c) ∧
      SurjOn (q4 N) (Ioi c) (Ioi (q4 N c)) := hsl.mono fun N hN =>
    q10 hc (q18 N) (fun t ht => (q7 N ht).differentiableAt)
      (by rw [(q7 N hc).deriv]; exact hN.le)
  have hbr (t : ℝ) (ht : t ∈ s) :
      Tendsto (fun N => q3 N c 0 t) atTop (𝓝 (q8 q5 a t - 2)) := by
    have hct := hcz.trans_le (min'_le _ _ ht)
    have hcB := q6 hC.2 hct
    have haB := q6 hB.2 (hs _ ht)
    have heq : q8 q5 c t = q8 q5 a t :=
      hB.1.injOn (hac.trans hcB.1).le haB.1.le (hcB.2.trans haB.2.symm)
    simpa only [q3, heq] using (q57 hc hC.2 hC.1 hct hA hlim).sub_const 2
  have hcoef := q64 (n := n + 1) (by omega : s.card = (n + 1) + 1) hbr
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (hcoef.const_mul ((-1 : ℝ)^n))
  filter_upwards [hsl, (hlim c hc).eventually_lt_const hcz] with N hN hNz
  have hp := q28 (q3 N c 0) s
  have hp' : (q1 (q3 N c 0) s).natDegree ≤ n + 1 := by
    by_cases h0 : q1 (q3 N c 0) s = 0
    · simp [h0]
    · rw [hn] at hp
      exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt h0).mpr hp)
  exact q25 (q4 N c) n (q3 N c)
    (fun k t ht => q46 hc hN ht k) (fun _ ht => q54 hc hN ht n)
    s hn (fun t ht => hNz.trans_le (min'_le _ _ ht)) _ hp' (fun _ ht => q44 ht)

private def q23 (i : ℕ) : ℝ := Real.log ((i + 1).factorial : ℝ)

private lemma q11 (i : ℕ) : 0 < (i.factorial : ℝ) := by
  exact_mod_cast Nat.factorial_pos i

private lemma q20 : StrictMono q23 := by
  intro i j hij
  apply Real.log_lt_log (q11 _)
  exact_mod_cast Nat.factorial_lt_of_lt (by omega : 0 < i + 1) (by omega : i + 1 < j + 1)

private lemma q59 : q23 0 = 0 := by simp [q23]

private lemma q16 (i : ℕ) : 0 ≤ q23 i := by
  rw [← q59]
  exact q20.monotone (Nat.zero_le _)

private def q12 (n : ℕ) : Finset ℝ := (range n).image q23

private lemma q13 (n : ℕ) : (q12 n).card = n := by
  simp [q12, Finset.card_image_of_injective, q20.injective]

private lemma q26 (n : ℕ) : q23 n ∉ q12 n := by
  intro h
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
  exact (Nat.ne_of_lt (Finset.mem_range.mp hi)) (q20.injective he)

private lemma q50 (n : ℕ) : q12 (n + 1) = insert (q23 n) (q12 n) := by
  simp [q12, Finset.range_add_one]

private lemma q15 {n : ℕ} {u : ℝ} (hu : u ∈ q12 n) : 0 ≤ u := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  exact q16 i

private lemma q34 (n : ℕ) (f : ℝ → ℝ) :
    ∏ u ∈ q12 n, f u = ∏ i ∈ range n, f (q23 i) :=
  Finset.prod_image (fun _ _ _ _ h => q20.injective h)

private lemma q51 (s : Finset ℝ) (b : ℝ) :
    (∏ u ∈ s, (b - u)) = (-1 : ℝ)^s.card * ∏ u ∈ s, (u - b) := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => by ring

/-- At a point left of every q23, the interpolants decrease and are bounded
below by the target function. -/
private lemma q35 {f : ℝ → ℝ} {L b : ℝ} (hf : q14 L f)
    (hb : L < b) (hb0 : b < 0) (n : ℕ) (hn : 1 ≤ n) :
    f b ≤ (q1 f (q12 n)).eval b ∧ (q1 f (q12 n)).eval b ≤ f 0 := by
  classical
  have hbmem (k : ℕ) : b ∉ q12 k := fun h => hb0.not_ge (q15 h)
  have hnpos (k : ℕ) : 0 ≤ ∏ u ∈ q12 k, (u - b) :=
    prod_nonneg fun u hu => sub_nonneg.mpr (hb0.le.trans (q15 hu))
  have hs (t : ℝ) (ht : L < t) (k : ℕ) (ht' : t ∉ q12 (k+1)) :
      0 ≤ (-1 : ℝ)^k * q2 f (insert t (q12 (k+1))) (k+1) := by
    apply hf _ k
    · simp [Finset.card_insert_of_notMem ht', q13]
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ht
      · exact hb.trans (hb0.trans_le (q15 hu))
  constructor
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h := q30 f (q12 (k+1)) (hbmem (k+1))
    rw [q13, q51, q13, pow_succ] at h
    have hnon := mul_nonneg (hs b hb k (hbmem (k+1))) (hnpos (k+1))
    linarith only [show f b - (q1 f (q12 (k+1))).eval b =
      - (((-1 : ℝ)^k * q2 f (insert b (q12 (k+1))) (k+1)) *
        ∏ u ∈ q12 (k+1), (u - b)) from h.trans (by ring), hnon]
  · induction n, hn using Nat.le_induction with
    | base => simp [q12, q59, q1]
    | succ k hk ih =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [q50]
        have h := congrArg (Polynomial.eval b) (q29 f (q12 (m+1)) (q26 (m+1)))
        simp only [eval_add, eval_mul, eval_C, eval_nodal, id_eq] at h
        rw [q13, q51, q13, pow_succ] at h
        have hnon := mul_nonneg
          (hs (q23 (m+1)) (hb.trans (hb0.trans_le (q16 _))) m (q26 _))
          (hnpos (m+1))
        linarith only [ih, hnon, show
          (q1 f (insert (q23 (m+1)) (q12 (m+1)))).eval b =
            (q1 f (q12 (m+1))).eval b -
              (((-1 : ℝ)^m * q2 f (insert (q23 (m+1)) (q12 (m+1))) (m+1)) *
                ∏ u ∈ q12 (m+1), (u - b)) from h.trans (by ring)]

private def q48 (b z : ℝ) (i : ℕ) := |z - q23 i| / (q23 i - b)

private lemma q45 {f : ℝ → ℝ} {L b z : ℝ} (hf : q14 L f)
    (hb : L < b) (hb0 : b < 0) (hbz : b < z) (n : ℕ) (hn : 1 ≤ n) :
    |f z - (q1 f (q12 n)).eval z| ≤
      (∏ i ∈ range n, q48 b z i) * (f 0 - f b) := by
  classical
  have hbase := q35 hf hb hb0 n hn
  have hnon : 0 ≤ f 0 - f b := sub_nonneg.mpr (hbase.1.trans hbase.2)
  by_cases hz : z ∈ q12 n
  · rw [q44 hz, sub_self, abs_zero]
    exact mul_nonneg (prod_nonneg fun i _ => div_nonneg (abs_nonneg _) (by
      linarith [q16 i])) hnon
  have hb' : b ∉ q12 n := fun h => hb0.not_ge (q15 h)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let s := q12 (k+1)
  have hcard : s.card = k+1 := q13 _
  have hs (u : ℝ) (hu : u ∈ s) : b < u := hb0.trans_le (q15 hu)
  let A := q2 f (insert z s) (k+1)
  let B := q2 f (insert b s) (k+1)
  let C' := q2 f (insert z (insert b s)) (k+2)
  have hz' : z ∉ insert b s := by simp [hbz.ne', hz, s]
  have hrs (t : ℝ) (ht : L < t) : ∀ u ∈ insert t s, L < u := by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact ht
    · exact hb.trans (hs _ hu)
  have hA : 0 ≤ (-1 : ℝ)^k * A :=
    hf (insert z s) k (by rw [card_insert_of_notMem (show z ∉ s from hz), hcard]) (hrs z (hb.trans hbz))
  have hB : 0 ≤ (-1 : ℝ)^k * B :=
    hf (insert b s) k (by rw [card_insert_of_notMem (show b ∉ s from hb'), hcard]) (hrs b hb)
  have hC : 0 ≤ (-1 : ℝ)^(k+1) * C' := by
    apply hf _ (k+1)
    · rw [card_insert_of_notMem hz', card_insert_of_notMem (show b ∉ s from hb'), hcard]
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact hb.trans hbz
      · exact hrs b hb _ hu
  have hD := q66 f s hb' hz hbz
  rw [hcard] at hD
  have hle : |A| ≤ |B| := by
    have hσ : |(-1 : ℝ)^k| = 1 := by simp
    have hC' : (-1 : ℝ)^k * C' ≤ 0 := by
      rw [pow_succ, mul_neg_one, neg_mul, neg_nonneg] at hC
      exact hC
    calc
      |A| = |(-1 : ℝ)^k * A| := by rw [abs_mul, hσ, one_mul]
      _ = (-1 : ℝ)^k * A := abs_of_nonneg hA
      _ ≤ (-1 : ℝ)^k * B := by
        change A = B + (z-b)*C' at hD
        rw [hD, mul_add, mul_left_comm ((-1 : ℝ)^k)]
        exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbz.le) hC')
      _ = |B| := by rw [← abs_of_nonneg hB, abs_mul, hσ, one_mul]
  have hez := q30 f s hz
  have heb := q30 f s hb'
  rw [hcard] at hez heb
  let P := ∏ u ∈ s, |z-u|
  let Q := ∏ u ∈ s, (u-b)
  have hP : 0 ≤ P := prod_nonneg fun _ _ => abs_nonneg _
  have hQ : 0 < Q := prod_pos fun u hu => sub_pos.mpr (hs _ hu)
  have hQ' : |f b - (q1 f s).eval b| = |B| * Q := by
    rw [heb, abs_mul, Finset.abs_prod]
    congr 1
    exact Finset.prod_congr rfl fun u hu => by rw [abs_of_neg (sub_neg.mpr (hs u hu))]; ring
  have hr : (∏ i ∈ range (k+1), q48 b z i) = P / Q := by
    change (∏ i ∈ range (k+1), |z-q23 i| / (q23 i-b)) = P / Q
    rw [Finset.prod_div_distrib, ← q34 (k+1) (fun u => |z-u|),
      ← q34 (k+1) (fun u => u-b)]
  rw [hez, abs_mul, Finset.abs_prod, hr]
  change |A| * P ≤ P / Q * (f 0 - f b)
  calc
    |A| * P ≤ |B| * P := mul_le_mul_of_nonneg_right hle hP
    _ = P / Q * (|B| * Q) := by field_simp
    _ ≤ P / Q * (f 0 - f b) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hP hQ.le)
      rw [← hQ', abs_of_nonpos (sub_nonpos.mpr hbase.1)]
      linarith [hbase.2]

private lemma q39 : Tendsto q23 atTop atTop := by
  have hnat : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  refine tendsto_atTop_mono (fun i => ?_) (Real.tendsto_log_atTop.comp hnat)
  apply Real.log_le_log (by positivity)
  change ((i+1 : ℕ) : ℝ) ≤ ((i+1).factorial : ℝ)
  exact_mod_cast Nat.self_le_factorial (i+1)

private lemma q55 (i : ℕ) :
    q23 i ≤ (i + 2 : ℝ) * Real.log (i + 2) := by
  have h : q23 i ≤ (i + 1 : ℝ) * Real.log (i + 1) := by
    rw [q23, ← Nat.cast_add_one, ← Real.log_pow]
    apply Real.log_le_log (q11 _)
    exact_mod_cast Nat.factorial_le_pow (i+1)
  refine h.trans ?_
  apply mul_le_mul
  · linarith
  · apply Real.log_le_log (by positivity)
    linarith
  · exact Real.log_nonneg (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
  · positivity

private lemma q63 (t : ℝ) (ht : 1 < t) :
    Real.log (Real.log (t+1)) - Real.log (Real.log t) ≤ 1 / (t * Real.log t) := by
  have ht' : 0 < t := by linarith
  have ht1 : 0 < t+1 := by positivity
  have hL : 0 < Real.log t := Real.log_pos ht
  have hU : 0 < Real.log (t+1) := Real.log_pos (by linarith)
  have hlog : Real.log (t+1) - Real.log t ≤ 1 / t := by
    rw [← Real.log_div ht1.ne' ht'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ht1 ht')).trans ?_
    field_simp
    linarith
  calc
    Real.log (Real.log (t+1)) - Real.log (Real.log t) ≤
        (Real.log (t+1) - Real.log t) / Real.log t := by
      rw [← Real.log_div hU.ne' hL.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hU hL)).trans ?_
      field_simp
      linarith
    _ ≤ (1 / t) / Real.log t := div_le_div_of_nonneg_right hlog hL.le
    _ = 1 / (t * Real.log t) := by ring

private lemma q65 {b z : ℝ} (hb : b < 0) (hbz : b < z) (i : ℕ)
    (hi : z ≤ q23 i) (hi' : -b ≤ Real.log (i+2 : ℝ)) :
    q48 b z i ≤ Real.exp ((z-b)/2 *
      (Real.log (Real.log (i+2 : ℝ)) - Real.log (Real.log (i+3 : ℝ)))) := by
  let t : ℝ := i + 2
  let p := t * Real.log t
  have ht : 1 < t := by dsimp [t]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hL := Real.log_pos ht
  have hp : 0 < p := mul_pos (by linarith) hL
  have hden : 0 < q23 i - b := sub_pos.mpr (hb.trans_le (q16 i))
  have hden' : q23 i - b ≤ 2*p := by
    have hi'' : Real.log t ≤ p := by
      dsimp [p]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht.le) hL.le]
    have hnode : q23 i ≤ p := q55 i
    change -b ≤ Real.log t at hi'
    linarith
  have hdelta :
      (z-b)/2 * (Real.log (Real.log (t+1)) - Real.log (Real.log t)) ≤
        (z-b)/(q23 i-b) := by
    calc
      _ ≤ (z-b)/2 * (1 / p) :=
        mul_le_mul_of_nonneg_left (q63 t ht) (by linarith)
      _ = (z-b)/(2*p) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr hbz.le) hden hden'
  have hratio : q48 b z i = 1 - (z-b)/(q23 i-b) := by
    rw [q48, abs_of_nonpos (sub_nonpos.mpr hi)]
    field_simp
    ring
  rw [hratio]
  have he := Real.add_one_le_exp (-((z-b)/(q23 i-b)))
  rw [neg_add_eq_sub] at he
  refine he.trans (Real.exp_le_exp.mpr ?_)
  have ht' : t + 1 = (i + 3 : ℝ) := by dsimp [t]; ring
  rw [← ht']
  linarith

/-- A telescoping log-log bound controls the interpolation remainder product. -/
private lemma q41 {b z : ℝ} (hb : b < 0) (hbz : b < z) :
    Tendsto (fun n => ∏ i ∈ range n, q48 b z i) atTop (𝓝 0) := by
  let LL (i : ℕ) := Real.log (Real.log (i + 2 : ℝ))
  have hnat : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
  have hlog : Tendsto (fun n : ℕ => Real.log (n + 2 : ℝ)) atTop atTop := by
    simpa [Function.comp_def, Nat.cast_add] using Real.tendsto_log_atTop.comp hnat
  have hLL : Tendsto LL atTop atTop := Real.tendsto_log_atTop.comp hlog
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_atTop.mp q39 z).and (tendsto_atTop.mp hlog (-b)))
  have hn (i : ℕ) : 0 ≤ q48 b z i :=
    div_nonneg (abs_nonneg _) (sub_nonneg.mpr (hb.le.trans (q16 i)))
  let c := (z-b)/2
  have hc : 0 < c := by dsimp [c]; linarith
  have hprod (n : ℕ) : (∏ i ∈ range n, q48 b z (K+i)) ≤ Real.exp (c*(LL K-LL (K+n))) := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.prod_range_succ]
        have h := hK (K+n) (by omega)
        have hstep := q65 hb hbz (K+n) h.1 h.2
        have hstep' : q48 b z (K+n) ≤ Real.exp (c*(LL (K+n)-LL (K+(n+1)))) := by
          have he : ((K + (n+1) : ℕ) : ℝ) + 2 = ((K+n : ℕ) : ℝ) + 3 := by
            push_cast
            ring
          simpa only [LL, c, he] using hstep
        refine (mul_le_mul ih hstep' (hn _) (Real.exp_nonneg _)).trans_eq ?_
        rw [← Real.exp_add]
        congr 1
        ring
  have hLL' : Tendsto (fun n => LL (K+n)) atTop atTop := by
    simpa [Function.comp_def, Nat.add_comm] using hLL.comp (tendsto_add_atTop_nat K)
  have hExp : Tendsto (fun n => Real.exp (c*(LL K-LL (K+n)))) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    have he : Tendsto (fun n => c * LL (K+n)) atTop atTop := hLL'.const_mul_atTop hc
    refine tendsto_atBot.mpr fun y => ?_
    filter_upwards [tendsto_atTop.mp he (c*LL K-y)] with n hn
    change c*(LL K-LL (K+n)) ≤ y
    linarith only [hn, show c * (LL K - LL (K+n)) = c * LL K - c * LL (K+n) by ring]
  have htail := squeeze_zero (fun n => prod_nonneg fun i _ => hn (K+i)) hprod hExp
  apply (tendsto_add_atTop_iff_nat K).mp
  have hlim := htail.const_mul (∏ i ∈ range K, q48 b z i)
  simpa only [mul_zero, Nat.add_comm _ K, Finset.prod_range_add] using hlim

private lemma q60 {f : ℝ → ℝ} {L z : ℝ} (hf : q14 L f)
    (hL : L < 0) (hz : L < z) :
    Tendsto (fun n => (q1 f (q12 n)).eval z) atTop (𝓝 (f z)) := by
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_min hL hz)
  have hb0 := hb'.trans_le (min_le_left _ _)
  have hbz := hb'.trans_le (min_le_right _ _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim := ((q41 hb0 hbz).mul_const (f 0-f b)).eventually_lt_const
    (show 0*(f 0-f b) < ε by simpa)
  filter_upwards [hlim, eventually_ge_atTop 1] with n hn hn'
  rw [Real.dist_eq, abs_sub_comm]
  exact (q45 hf hb hb0 hbz _ hn').trans_lt hn

private def q17 (f : ℝ → ℝ) (z : ℝ) (n : ℕ) :=
  q2 f (q12 (n+1)) n * ∏ i ∈ range n, (z - q23 i)

private lemma q42 (f : ℝ → ℝ) (z : ℝ) (n : ℕ) :
    (∑ i ∈ range n, q17 f z i) = (q1 f (q12 n)).eval z := by
  induction n with
  | zero => simp [q12, q1]
  | succ n ih =>
      have h := congrArg (Polynomial.eval z) (q29 f (q12 n) (q26 n))
      simp only [eval_add, eval_mul, eval_C, eval_nodal, id_eq, q13,
        ← q50, q34] at h
      rw [Finset.sum_range_succ, ih, q17]
      exact h.symm

/-- Beyond the last q23 below the evaluation point, the terms have a fixed
sign, so convergence of the ordered finite sums implies summability. -/
private lemma q56 {f : ℝ → ℝ} {L z : ℝ} (hf : q14 L f)
    (hL : L < 0) (hz : L < z) : HasSum (q17 f z) (f z) := by
  classical
  let T := q17 f z
  have hlim : Tendsto (fun n => ∑ i ∈ range n, T i) atTop (𝓝 (f z)) := by
    simpa only [T, q42] using q60 hf hL hz
  obtain ⟨K, hK⟩ := eventually_atTop.mp (tendsto_atTop.mp q39 z)
  let P := ∏ i ∈ range (K+1), (z-q23 i)
  let Q (n : ℕ) := ∏ i ∈ range n, (q23 (K+1+i)-z)
  have hQ (n : ℕ) : 0 ≤ Q n := by
    exact prod_nonneg fun i _ => sub_nonneg.mpr (hK _ (by omega))
  let D (n : ℕ) := q2 f (q12 (K+1+n+1)) (K+1+n)
  have hD (n : ℕ) : 0 ≤ (-1 : ℝ)^(K+n) * D n := by
    have he : K+1+n=K+n+1 := by omega
    change 0 ≤ (-1 : ℝ)^(K+n) * q2 f (q12 (K+1+n+1)) (K+1+n)
    rw [he]
    apply hf _ (K+n)
    · rw [q13]
    · intro u hu
      exact hL.trans_le (q15 hu)
  have ht (n : ℕ) : T (n+(K+1)) = D n * (P * ((-1 : ℝ)^n * Q n)) := by
    have he : n+(K+1)=K+1+n := by omega
    rw [he]
    change D n * (∏ i ∈ range (K+1+n), (z-q23 i)) = _
    rw [Finset.prod_range_add]
    congr 2
    change (∏ i ∈ range n, (z-q23 (K+1+i))) =
      (-1 : ℝ)^n * ∏ i ∈ range n, (q23 (K+1+i)-z)
    have hp : (∏ _i ∈ range n, (-1 : ℝ)) = (-1 : ℝ)^n := by simp
    rw [← hp, ← Finset.prod_mul_distrib]
    exact prod_congr rfl fun _ _ => by ring
  refine (Summable.hasSum_iff_tendsto_nat ?_).mpr hlim
  apply (summable_nat_add_iff (K+1)).mp
  by_cases hP : P = 0
  · change Summable (fun n => T (n+(K+1)))
    have hzero : (fun n => T (n+(K+1))) = (fun _ : ℕ => (0 : ℝ)) := by
      funext n
      rw [ht, hP, zero_mul, mul_zero]
    rw [hzero]
    exact summable_zero
  have hscale : (-1 : ℝ)^K * P ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hP
  apply (summable_mul_left_iff hscale).mp
  have hnn (n : ℕ) : 0 ≤ ((-1 : ℝ)^K * P) * T (n+(K+1)) := by
    rw [ht]
    calc
      _ = P^2 * (((-1 : ℝ)^(K+n) * D n) * Q n) := by rw [pow_add]; ring
      _ ≥ 0 := mul_nonneg (sq_nonneg P) (mul_nonneg (hD n) (hQ n))
  refine ((hasSum_iff_tendsto_nat_of_nonneg hnn
    (((-1 : ℝ)^K * P) * (f z - ∑ i ∈ range (K+1), T i))).mpr ?_).summable
  have hh := (tendsto_add_atTop_iff_nat (K+1)).mpr hlim
  have hh' : Tendsto (fun n => ∑ i ∈ range n, T (i+(K+1))) atTop
      (𝓝 (f z - ∑ i ∈ range (K+1), T i)) := by
    refine (hh.sub_const _).congr (fun n => ?_)
    rw [show n+(K+1)=K+1+n from by omega, Finset.sum_range_add]
    simp [Nat.add_comm]
  simpa only [Finset.mul_sum] using hh'.const_mul ((-1 : ℝ)^K * P)

open OMA.S_arxiv_2301_09699

private lemma q36 (n k : ℕ) (hk : k ≤ n) :
    (range (n+1)).erase k = range k ∪ (range (n-k)).image (fun i => k+i+1) := by
  ext i
  simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_image]
  constructor
  · intro hi
    by_cases h : i < k
    · exact Or.inl h
    · exact Or.inr ⟨i-k-1, by omega, by omega⟩
  · rintro (hi | ⟨j, hj, rfl⟩) <;> omega

private lemma q31 (k i : ℕ) :
    q23 k - q23 i =
      Real.log (((k + 1).factorial : ℝ) / ((i + 1).factorial : ℝ)) :=
  (Real.log_div (q11 _).ne' (q11 _).ne').symm

private lemma q32 (f : ℝ → ℝ) (hf : ∀ k : ℕ, f (q23 k) = k) (n : ℕ) :
    newtonCoeff n = q2 f (q12 (n+1)) n := by
  classical
  have h := q49 f (q12 (n+1))
  rw [q13, Nat.add_sub_cancel] at h
  rw [newtonCoeff, h]
  simp only [q12]
  rw [Finset.sum_image (fun _ _ _ _ h => q20.injective h)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hf k, ← Finset.image_erase q20.injective, Finset.prod_image
    (fun _ _ _ _ h => q20.injective h)]
  congr 1
  have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have hd : Disjoint (range k) ((range (n-k)).image (fun i => k+i+1)) := by
    refine Finset.disjoint_left.mpr fun i hi hi' => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi'
    have := mem_range.mp hi
    omega
  rw [q36 n k hk', Finset.prod_union hd, Finset.prod_image (by
    intro i _ j _ h
    change k+i+1 = k+j+1 at h
    omega)]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => (q31 k i).symm
  · exact Finset.prod_congr rfl fun i _ => (q31 k (k+i+1)).symm

private lemma q37 (f : ℝ → ℝ) (hf : ∀ k : ℕ, f (q23 k) = k)
    {x : ℝ} (hx : 0 < x) (n : ℕ) :
    newtonTerm x n = q17 f (Real.log x) n := by
  rw [newtonTerm, q17, q32 f hf]
  congr 1
  exact Finset.prod_congr rfl fun i _ =>
    Real.log_div hx.ne' (q11 _).ne'

private lemma q67 (k : ℕ) : q5 ((k : ℝ) + 2) = q23 k := by
  have h := Real.Gamma_nat_eq_factorial (k + 1)
  unfold q5 q23
  rw [← h]
  push_cast
  ring_nf

private lemma q38 {a : ℝ} (ha : 0 < a) (hd : deriv q5 a = 0) :
    a < 2 := by
  have h1 : q5 1 = 0 := by simp [q5, Real.Gamma_one]
  have h2 : q5 2 = 0 := by simp [q5]
  have hs := q22.slope_lt_deriv (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)
    (show (2 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num) (by norm_num) (q27 (by norm_num)).differentiableAt
  have hp : 0 < deriv q5 2 := by
    simpa [slope_def_field, h1, h2] using hs
  by_contra! h
  have hm := q22.strictMonoOn_deriv (fun _ ht => (q27 ht).differentiableAt)
  have hle := hm.monotoneOn (show (2 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num) ha h
  linarith

theorem inverse_gamma_series (a : ℝ) (ha : 0 < a) (hd : deriv Real.Gamma a = 0)
    (x : ℝ) (hx : Real.Gamma a < x) :
    ∃ y : ℝ, a < y ∧ Real.Gamma y = x ∧ HasSum (newtonTerm x) (y - 2) := by
  have hd' : deriv q5 a = 0 := by rw [(q27 ha).deriv, hd, zero_div]
  have ha2 := q38 ha hd'
  have hm := q10 ha q22 (fun _ ht => (q27 ht).differentiableAt) (by rw [hd'])
  have hL : q5 a < 0 := by
    have h := hm.1 self_mem_Ici ha2.le ha2
    simpa [q5, Real.Gamma_two] using h
  have hx0 := (Real.Gamma_pos_of_pos ha).trans hx
  have hlog : q5 a < Real.log x := Real.log_lt_log (Real.Gamma_pos_of_pos ha) hx
  let y := q8 q5 a (Real.log x)
  have hy : a < y ∧ q5 y = Real.log x := q6 hm.2 hlog
  have hyeq : Real.Gamma y = x :=
    Real.strictMonoOn_log.injOn (Real.Gamma_pos_of_pos (ha.trans hy.1)) hx0 hy.2
  let f : ℝ → ℝ := fun z => q8 q5 a z - 2
  have hf : q14 (q5 a) f := q40 ha hd'
  have hnode (n : ℕ) : f (q23 n) = n := by
    have hpre : a < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hv := q6 hm.2 (hL.trans_le (q16 n))
    have he : q8 q5 a (q23 n) = (n : ℝ) + 2 :=
      hm.1.injOn hv.1.le hpre.le (hv.2.trans (q67 n).symm)
    simp [f, he]
  have hs := q56 hf hL hlog
  refine ⟨y, hy.1, hyeq, ?_⟩
  rw [show newtonTerm x = q17 f (Real.log x) from funext (q37 f hnode hx0)]
  exact hs

end
end Proof_S_arxiv_2301_09699

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_09699.main := by
  exact Proof_S_arxiv_2301_09699.inverse_gamma_series
