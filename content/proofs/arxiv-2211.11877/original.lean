import OMAStatements.S_arxiv_2211_11877
import Mathlib.Data.Int.Interval
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Int.GCD
import Mathlib.Data.ENNReal.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Data.ENNReal.Inv
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Tactic.Push
import Mathlib.Analysis.Subadditive
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Tactic.FunProp
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fin.SuccPred

/-!
Whole-root proof of arxiv-2211.11877, the infinitely-even sharpness
conjecture for the ASYMPTOTIC balanced repetitive threshold.

The independently implemented lower bound for arbitrary balanced words,
CF/congruent-return/dyadic-period argument, explicit recursive Fibonacci
upper construction and canonical infimum closure form our target proof.
No external proof of this same target is copied or assumed.

Uses: #28889 — @gdyan2022, Apache-2.0 generic Simpson/hyperplane/CRT.
https://github.com/lefttosolve2/open-math-agents/pull/28889
Uses: #11430 — @paynebrowning, Apache-2.0 generic Fourier/Kronecker.
https://github.com/lefttosolve2/open-math-agents/pull/11430
Uses: #85820 — @romechenko, canonical statement.
https://github.com/lefttosolve2/open-math-agents/pull/85820
Their full ingredient provenance headers are retained below. No source's
BBMST or Lonely Runner target proof is copied. @jwiedeman's brief note
(1Dec03:01; numerical note id not exposed) supplied the upper-only scope
warning, not a mathematical proof ingredient.

Tyler B. Hughes / @mathdiscoveries, Apache-2.0 generic mechanical balance,
counts, alphabet use and three-gap upper run bound, from
https://github.com/mathdiscoveries/balanced-sequences-critical-exponent .
Balanced-Sequence Repetition Threshold Refutation: Exact RTB(7)=6/5,
RTB(9)=8/7, and RTB(10)=9/8, DOI10.5281/zenodo.24706999,
v4 DOI10.5281/zenodo.24707000, UNREFEREED. No headline RTB7/9/10 target,
finite lower tree or witness proof is copied. Exact source archive/hash
and extraction scope are retained in the ingredient header below.

Refereed mathematical references for independently implemented steps:
R. J. Simpson, Regular coverings of the integers by arithmetic
progressions, Acta Arith45(1985)145–152, DOI10.4064/aa-45-2-145-152.
R. L. Graham, Covering the positive integers by disjoint sets of the form
floor(nalpha+beta), JCTA15(1973)354–358, DOI10.1016/0097-3165(73)90084-8.
Pascal Hubert, Suites equilibrees, TCS242(2000)91–108,
DOI10.1016/S0304-3975(98)00202-3.
Lubomira Dvorakova, Daniela Opocenska and Edita Pelantova, Asymptotic
repetitive threshold of balanced sequences, Math.Comp92(2023)1403–1429,
DOI10.1090/mcom/3816.
Lubomira Dvorakova and Edita Pelantova, An upper bound on asymptotic
repetitive threshold of balanced sequences via colouring of the Fibonacci
sequence, TCS995(2024)114490, DOI10.1016/j.tcs.2024.114490,
https://arxiv.org/html/2211.11877 . Its Theorem12 is UPPER ONLY;
Section6(2), the equality conjecture, is our exact canonical target.

Classical CF framework: Paloma Bengoechea, On a theorem of Serret on
continued fractions, https://arxiv.org/html/1301.5944v2 (primary PREPRINT,
refereed publication not verified); Frits Beukers, Elementary Number
Theory, Fall2013, Theorems8.2.2–8.2.3,
https://webspace.science.uu.nl/~beuke106/getaltheorie/getalscript.pdf
(author lecture notes, NOT a refereed paper). No Lean code copied from
these classical references; the finite reduced-state/GL2 proofs are ours.
-/

namespace BalancedReturn

noncomputable def prefixOnes (theta x : ℝ) (j : ℕ) : ℤ :=
  ⌊x + (j : ℝ) * theta⌋

noncomputable def step (theta x : ℝ) (j : ℕ) : ℤ :=
  prefixOnes theta x (j + 1) - prefixOnes theta x j

noncomputable def color {A : Type*} (theta x : ℝ) (zero one : ℤ → A)
    (j : ℕ) : A :=
  if step theta x j = 1 then one (prefixOnes theta x j)
  else zero ((j : ℤ) - prefixOnes theta x j)

lemma prefix_shift_of_floor_stable (theta x : ℝ) (q j : ℕ) (p : ℤ)
    (hs : ⌊x + (j : ℝ) * theta + ((q : ℝ) * theta - (p : ℝ))⌋ =
      ⌊x + (j : ℝ) * theta⌋) :
    prefixOnes theta x (q + j) = prefixOnes theta x j + p := by
  unfold prefixOnes
  rw [show x + ((q + j : ℕ) : ℝ) * theta =
      (x + (j : ℝ) * theta + ((q : ℝ) * theta - (p : ℝ))) + (p : ℝ) by
    simp only [Nat.cast_add]
    ring]
  rw [Int.floor_add_intCast, hs]

lemma color_shift_of_floor_stable {A : Type*} (theta x : ℝ)
    (zero one : ℤ → A) (q L : ℕ) (p : ℤ)
    (hzero : Function.Periodic zero ((q : ℤ) - p))
    (hone : Function.Periodic one p)
    (hs : ∀ j ≤ L,
      ⌊x + (j : ℝ) * theta + ((q : ℝ) * theta - (p : ℝ))⌋ =
        ⌊x + (j : ℝ) * theta⌋) :
    ∀ j < L, color theta x zero one (q + j) = color theta x zero one j := by
  intro j hj
  have h0 := prefix_shift_of_floor_stable theta x q j p (hs j (by omega))
  have h1 := prefix_shift_of_floor_stable theta x q (j + 1) p
    (hs (j + 1) (by omega))
  have hstep : step theta x (q + j) = step theta x j := by
    unfold step
    rw [show q + j + 1 = q + (j + 1) by omega, h1, h0]
    ring
  unfold color
  rw [hstep]
  split_ifs
  · rw [h0, hone]
  · rw [h0]
    have hz : ((q + j : ℕ) : ℤ) - (prefixOnes theta x j + p) =
        ((j : ℤ) - prefixOnes theta x j) + ((q : ℤ) - p) := by
      simp only [Nat.cast_add]
      ring
    rw [hz, hzero]

/-- At a CF digit at least six, the base bispecial rectangle already has
normalized area strictly larger than eight thirds. -/
lemma base_area_gt_eight_thirds {a x y : ℝ}
    (ha : 6 ≤ a) (hx : 0 < x) (hy : 0 < y) :
    (8 : ℝ) / 3 < (4 + x) * (a - 2 + y) / (a + x + y) := by
  have hd : 0 < a + x + y := by linarith
  apply (lt_div_iff₀ hd).2
  have hax : 0 ≤ (a - 6) * x := mul_nonneg (by linarith) hx.le
  have hxy : 0 < x * y := mul_pos hx hy
  nlinarith



end BalancedReturn


/-! Own floor-average ingredient for the proposed colored-return lower bound.
No assertion of a whole-root proof or a new submitted target. -/
namespace BalancedReturn
open MeasureTheory Set

lemma floor_shift_integrable (t a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => (⌊x + t⌋ : ℝ)) volume a b := by
  apply Monotone.intervalIntegrable
  intro x y hxy
  apply Int.cast_le.mpr
  exact Int.floor_mono (show x + t ≤ y + t by linarith)

lemma fract_integrable (a b : ℝ) :
    IntervalIntegrable (Int.fract : ℝ → ℝ) volume a b := by
  have hi : IntervalIntegrable (fun x : ℝ => x) volume a b :=
    continuous_id.intervalIntegrable a b
  have hf : IntervalIntegrable (fun x : ℝ => (⌊x⌋ : ℝ)) volume a b := by
    simpa only [add_zero] using floor_shift_integrable 0 a b
  exact hi.sub hf

lemma integral_fract_shift_unit (t : ℝ) :
    (∫ x in (0 : ℝ)..1, Int.fract (x + t)) =
      ∫ x in (0 : ℝ)..1, Int.fract x := by
  have hper : Function.Periodic (Int.fract : ℝ → ℝ) 1 := Int.fract_add_one
  rw [intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_zero, add_comm] using hper.intervalIntegral_add_eq t 0

lemma fract_shift_integrable (t a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => Int.fract (x + t)) volume a b := by
  have hi : IntervalIntegrable (fun x : ℝ => x + t) volume a b :=
    (continuous_id.add continuous_const).intervalIntegrable a b
  exact hi.sub (floor_shift_integrable t a b)

lemma integral_floor_difference_unit (t delta : ℝ) :
    (∫ x in (0 : ℝ)..1, ((⌊x + t + delta⌋ : ℝ) - (⌊x + t⌋ : ℝ))) = delta := by
  have hid : (fun x : ℝ => ((⌊x + t + delta⌋ : ℝ) - (⌊x + t⌋ : ℝ))) =
      fun x => delta + Int.fract (x + t) - Int.fract (x + (t + delta)) := by
    ext x
    change ((⌊x + t + delta⌋ : ℝ) - (⌊x + t⌋ : ℝ)) =
      delta + ((x + t) - (⌊x + t⌋ : ℝ)) -
        ((x + (t + delta)) - (⌊x + (t + delta)⌋ : ℝ))
    rw [show x + (t + delta) = x + t + delta by ring]
    ring
  rw [hid, intervalIntegral.integral_sub
    (intervalIntegrable_const.add (fract_shift_integrable t 0 1))
    (fract_shift_integrable (t + delta) 0 1)]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (fract_shift_integrable t 0 1), intervalIntegral.integral_const,
    integral_fract_shift_unit t, integral_fract_shift_unit (t + delta)]
  simp

/-- A finite family of shifts has a common floor-stable intercept when the
sum of the bad-interval lengths is smaller than one. -/
lemma exists_floor_stable_nonneg (N : ℕ) (t : Fin N → ℝ) (delta : ℝ)
    (hd : 0 ≤ delta) (hsize : (N : ℝ) * delta < 1) :
    ∃ x ∈ Ioo (0 : ℝ) 1, ∀ i : Fin N,
      ⌊x + t i + delta⌋ = ⌊x + t i⌋ := by
  classical
  let D : Fin N → ℝ → ℝ := fun i x =>
    (⌊x + t i + delta⌋ : ℝ) - (⌊x + t i⌋ : ℝ)
  have hnonneg : ∀ i x, 0 ≤ D i x := by
    intro i x
    have h := Int.floor_mono (show x + t i ≤ x + t i + delta by linarith)
    dsimp [D]
    exact_mod_cast Int.sub_nonneg.mpr h
  have hint : ∀ i, IntervalIntegrable (D i) volume 0 1 := by
    intro i
    have h := (floor_shift_integrable (t i + delta) 0 1).sub
      (floor_shift_integrable (t i) 0 1)
    simpa only [D, add_assoc] using h
  have hsumint : IntervalIntegrable (fun x => ∑ i, D i x) volume 0 1 := by
    have hfun : (∑ i : Fin N, D i) = (fun x => ∑ i, D i x) := by
      funext x
      simp only [Finset.sum_apply]
    rw [← hfun]
    exact IntervalIntegrable.sum Finset.univ (fun i _ => hint i)
  have hsum : (∫ x in (0 : ℝ)..1, ∑ i, D i x) = (N : ℝ) * delta := by
    rw [intervalIntegral.integral_finsetSum (fun i _ => hint i)]
    simp only [D, integral_floor_difference_unit, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  by_contra hno
  have hbad : ∀ x ∈ Ioo (0 : ℝ) 1, (1 : ℝ) ≤ ∑ i, D i x := by
    intro x hx
    have hxno : ¬ ∀ i : Fin N, ⌊x + t i + delta⌋ = ⌊x + t i⌋ :=
      fun h => hno ⟨x, hx, h⟩
    obtain ⟨i, hi⟩ := Classical.not_forall.mp hxno
    have hmono := Int.floor_mono (show x + t i ≤ x + t i + delta by linarith)
    have honeZ : (1 : ℤ) ≤ ⌊x + t i + delta⌋ - ⌊x + t i⌋ := by omega
    have hone : (1 : ℝ) ≤ D i x := by
      dsimp [D]
      exact_mod_cast honeZ
    exact hone.trans (Finset.single_le_sum (fun k _ => hnonneg k x) (Finset.mem_univ i))
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo
    (show (0 : ℝ) ≤ 1 by norm_num) intervalIntegrable_const hsumint hbad
  rw [intervalIntegral.integral_const, hsum] at hmono
  norm_num at hmono
  linarith


end BalancedReturn
namespace BalancedReturn
open Set

lemma exists_floor_stable (N : ℕ) (t : Fin N → ℝ) (delta : ℝ)
    (hsize : (N : ℝ) * |delta| < 1) :
    ∃ x ∈ Ioo (0 : ℝ) 1, ∀ i : Fin N,
      ⌊x + t i + delta⌋ = ⌊x + t i⌋ := by
  by_cases hd : 0 ≤ delta
  · exact exists_floor_stable_nonneg N t delta hd (by simpa [abs_of_nonneg hd] using hsize)
  · have hd' : delta ≤ 0 := le_of_not_ge hd
    obtain ⟨x, hx, hs⟩ := exists_floor_stable_nonneg N (fun i => t i + delta) (-delta)
      (by linarith) (by simpa [abs_of_nonpos hd'] using hsize)
    refine ⟨x, hx, fun i => ?_⟩
    have h := hs i
    rw [show x + (t i + delta) + -delta = x + t i by ring] at h
    simpa only [add_assoc] using h.symm

lemma floor_const_right (z : ℝ) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ u, 0 ≤ u → u < eta → ⌊z + u⌋ = ⌊z⌋ := by
  refine ⟨(⌊z⌋ : ℝ) + 1 - z, ?_, ?_⟩
  · linarith [Int.lt_floor_add_one z]
  · intro u hu hueta
    apply Int.floor_eq_iff.mpr
    constructor
    · linarith [Int.floor_le z]
    · linarith

lemma exists_colored_near_return {A : Type*} (theta : ℝ)
    (zero one : ℤ → A) (q L : ℕ) (p : ℤ)
    (hzero : Function.Periodic zero ((q : ℤ) - p))
    (hone : Function.Periodic one p)
    (hsize : ((L + 1 : ℕ) : ℝ) * |(q : ℝ) * theta - (p : ℝ)| < 1) :
    ∃ x ∈ Ioo (0 : ℝ) 1, ∀ j < L,
      color theta x zero one (q + j) = color theta x zero one j := by
  obtain ⟨x, hx, hs⟩ := exists_floor_stable (L + 1)
    (fun i : Fin (L + 1) => (i.val : ℝ) * theta)
    ((q : ℝ) * theta - (p : ℝ)) hsize
  refine ⟨x, hx, color_shift_of_floor_stable theta x zero one q L p hzero hone ?_⟩
  intro j hj
  exact hs ⟨j, by omega⟩

lemma finite_floors_const_right (s : Finset ℝ) (x : ℝ) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ t ∈ s, ∀ u, 0 ≤ u → u < eta →
      ⌊x + t + u⌋ = ⌊x + t⌋ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert t s ht ih =>
    obtain ⟨eta, heta, hs⟩ := ih
    obtain ⟨et, het, hft⟩ := floor_const_right (x + t)
    refine ⟨min eta et, lt_min heta het, ?_⟩
    intro z hz u hu hueta
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hft u hu (hueta.trans_le (min_le_right _ _))
    · exact hs z hz u hu (hueta.trans_le (min_le_left _ _))

lemma exists_open_interval_floor_stable (N : ℕ) (t : Fin N → ℝ) (delta : ℝ)
    (hsize : (N : ℝ) * |delta| < 1) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ ∀ x ∈ Ioo a b,
      ∀ i : Fin N, ⌊x + t i + delta⌋ = ⌊x + t i⌋ := by
  classical
  obtain ⟨x, hx, hstable⟩ := exists_floor_stable N t delta hsize
  let offsets := Finset.univ.image t ∪ Finset.univ.image (fun i => t i + delta)
  obtain ⟨eta, heta, hloc⟩ := finite_floors_const_right offsets x
  let e := min eta ((1 - x) / 2)
  have he : 0 < e := lt_min heta (by linarith [hx.2])
  have heeta : e ≤ eta := min_le_left _ _
  have heone : e ≤ (1 - x) / 2 := min_le_right _ _
  refine ⟨x, x + e, hx.1, by linarith, by linarith [hx.2], ?_⟩
  intro y hy i
  have hu : 0 ≤ y - x := by linarith [hy.1]
  have hue : y - x < eta := by linarith [hy.2]
  have h0 := hloc (t i) (Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨i, Finset.mem_univ _, rfl⟩)) (y - x) hu hue
  have h1 := hloc (t i + delta) (Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨i, Finset.mem_univ _, rfl⟩)) (y - x) hu hue
  rw [show x + t i + (y - x) = y + t i by ring] at h0
  rw [show x + (t i + delta) + (y - x) = y + t i + delta by ring] at h1
  have hi : ⌊x + (t i + delta)⌋ = ⌊x + t i⌋ := by
    simpa only [add_assoc] using hstable i
  exact h1.trans (hi.trans h0.symm)

lemma exists_open_colored_near_return {A : Type*} (theta : ℝ)
    (zero one : ℤ → A) (q L : ℕ) (p : ℤ)
    (hzero : Function.Periodic zero ((q : ℤ) - p))
    (hone : Function.Periodic one p)
    (hsize : ((L + 1 : ℕ) : ℝ) * |(q : ℝ) * theta - (p : ℝ)| < 1) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ ∀ x ∈ Ioo a b, ∀ j < L,
      color theta x zero one (q + j) = color theta x zero one j := by
  obtain ⟨a, b, ha, hab, hb, hs⟩ := exists_open_interval_floor_stable (L + 1)
    (fun i : Fin (L + 1) => (i.val : ℝ) * theta)
    ((q : ℝ) * theta - (p : ℝ)) hsize
  refine ⟨a, b, ha, hab, hb, fun x hx =>
    color_shift_of_floor_stable theta x zero one q L p hzero hone ?_⟩
  intro j hj
  exact hs x hx ⟨j, by omega⟩


end BalancedReturn

/-! Own irrational-rotation bridge for the balanced-word root attempt.
This is an ingredient, not a proof of the root. -/
namespace BalancedReturn
open Set Function

lemma exists_rotation_in_interval (theta x a b : ℝ) (hirr : Irrational theta)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ n : ℕ, Int.fract (x + (n : ℝ) * theta) ∈ Ioo a b := by
  have hz : DenseRange (fun n : ℤ => n • (theta : AddCircle (1 : ℝ))) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hirr)
  have hn : DenseRange (fun n : ℕ => n • (theta : AddCircle (1 : ℝ))) :=
    denseRange_zsmul_iff_nsmul.mp hz
  have hs : Surjective (fun y : AddCircle (1 : ℝ) => (x : AddCircle (1 : ℝ)) + y) := by
    intro y
    exact ⟨y - (x : AddCircle (1 : ℝ)), by simp [sub_eq_add_neg]⟩
  have hadd := hs.denseRange
  have hc : Continuous (fun y : AddCircle (1 : ℝ) => (x : AddCircle (1 : ℝ)) + y) :=
    (continuous_const : Continuous (fun _ : AddCircle (1 : ℝ) =>
      (x : AddCircle (1 : ℝ)))).add continuous_id
  have horbit := hadd.comp hn hc
  have hopen : IsOpen (((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo a b) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hne : (((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo a b).Nonempty :=
    ⟨((a + b) / 2 : ℝ), ⟨(a + b) / 2, by constructor <;> linarith, rfl⟩⟩
  obtain ⟨n, y, hy, heq⟩ := horbit.exists_mem_open hopen hne
  refine ⟨n, ?_⟩
  have heq' : (y : AddCircle (1 : ℝ)) =
      (↑(Int.fract (x + (n : ℝ) * theta)) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_fract]
    simpa only [Function.comp_apply, AddCircle.coe_add,
      ← AddCircle.coe_nsmul, nsmul_eq_mul] using heq
  have hy' : y ∈ Ico (0 : ℝ) (0 + 1) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hf : Int.fract (x + (n : ℝ) * theta) ∈ Ico (0 : ℝ) (0 + 1) :=
    ⟨Int.fract_nonneg _, by simpa only [zero_add] using Int.fract_lt_one _⟩
  have hreal := (AddCircle.coe_eq_coe_iff_of_mem_Ico hy' hf).mp heq'
  simpa only [hreal] using hy

end BalancedReturn

namespace BalancedReturn
open Set

lemma floor_stable_of_fract (x t delta : ℝ)
    (hs : ⌊Int.fract x + t + delta⌋ = ⌊Int.fract x + t⌋) :
    ⌊x + t + delta⌋ = ⌊x + t⌋ := by
  have hx := Int.fract_add_floor x
  rw [show x + t + delta = (Int.fract x + t + delta) + (⌊x⌋ : ℝ) by linarith,
    show x + t = (Int.fract x + t) + (⌊x⌋ : ℝ) by linarith,
    Int.floor_add_intCast, Int.floor_add_intCast, hs]

lemma color_shift_of_two_floor_stable {A : Type*} (theta x : ℝ)
    (zero one : ℤ → A) (q j : ℕ) (p : ℤ)
    (hzero : Function.Periodic zero ((q : ℤ) - p))
    (hone : Function.Periodic one p)
    (hs0 : ⌊x + (j : ℝ) * theta + ((q : ℝ) * theta - (p : ℝ))⌋ =
      ⌊x + (j : ℝ) * theta⌋)
    (hs1 : ⌊x + ((j + 1 : ℕ) : ℝ) * theta + ((q : ℝ) * theta - (p : ℝ))⌋ =
      ⌊x + ((j + 1 : ℕ) : ℝ) * theta⌋) :
    color theta x zero one (q + j) = color theta x zero one j := by
  have h0 := prefix_shift_of_floor_stable theta x q j p hs0
  have h1 := prefix_shift_of_floor_stable theta x q (j + 1) p hs1
  have hstep : step theta x (q + j) = step theta x j := by
    unfold step
    rw [show q + j + 1 = q + (j + 1) by omega, h1, h0]
    ring
  unfold color
  rw [hstep]
  split_ifs
  · rw [h0, hone]
  · rw [h0]
    rw [show ((q + j : ℕ) : ℤ) - (prefixOnes theta x j + p) =
      ((j : ℤ) - prefixOnes theta x j) + ((q : ℤ) - p) by
      simp only [Nat.cast_add]; ring, hzero]

/-- Every fixed irrational mechanical word, with arbitrary colour phases,
contains the repetition supplied by a congruent near-return. -/
lemma exists_near_return_in_fixed_word {A : Type*} (theta x : ℝ)
    (hirr : Irrational theta) (zero one : ℤ → A) (q L : ℕ) (p : ℤ)
    (hzero : Function.Periodic zero ((q : ℤ) - p))
    (hone : Function.Periodic one p)
    (hsize : ((L + 1 : ℕ) : ℝ) * |(q : ℝ) * theta - (p : ℝ)| < 1) :
    ∃ n : ℕ, ∀ j < L,
      color theta x zero one (n + q + j) = color theta x zero one (n + j) := by
  obtain ⟨a, b, ha, hab, hb, hs⟩ := exists_open_interval_floor_stable (L + 1)
    (fun i : Fin (L + 1) => (i.val : ℝ) * theta)
    ((q : ℝ) * theta - (p : ℝ)) hsize
  obtain ⟨n, hn⟩ := exists_rotation_in_interval theta x a b hirr ha hab hb
  have hfloor : ∀ j ≤ L,
      ⌊x + ((n + j : ℕ) : ℝ) * theta + ((q : ℝ) * theta - (p : ℝ))⌋ =
        ⌊x + ((n + j : ℕ) : ℝ) * theta⌋ := by
    intro j hj
    have ht := floor_stable_of_fract (x + (n : ℝ) * theta)
      ((j : ℝ) * theta) ((q : ℝ) * theta - (p : ℝ))
      (hs _ hn ⟨j, by omega⟩)
    simpa only [Nat.cast_add, add_mul, add_assoc] using ht
  refine ⟨n, fun j hj => ?_⟩
  have h := color_shift_of_two_floor_stable theta x zero one q (n + j) p
    hzero hone (hfloor j (by omega)) ?_
  · simpa only [show q + (n + j) = n + q + j by omega] using h
  · simpa only [show n + j + 1 = n + (j + 1) by omega] using
      hfloor (j + 1) (by omega)

end BalancedReturn

namespace BalancedReturn
open scoped ENNReal

/- These definitions deliberately match the canonical root's definitions,
generalized to any alphabet. A final root proof must transport by rfl. -/
def PeriodOn {A : Type*} (w : ℕ → A) (i len p : ℕ) : Prop :=
  0 < p ∧ ∀ j : ℕ, j + p < len → w (i + j) = w (i + j + p)

def exponents {A : Type*} (w : ℕ → A) (N : ℕ) : Set ℝ≥0∞ :=
  {x | ∃ i len p : ℕ, N ≤ p ∧ PeriodOn w i len p ∧ x = (len : ℝ≥0∞) / p}

noncomputable def asymptoticExponent {A : Type*} (w : ℕ → A) : ℝ≥0∞ := by
  classical
  exact if sSup (exponents w 0) = ⊤ then ⊤ else ⨅ N : ℕ, sSup (exponents w N)

lemma le_asymptoticExponent_of_unbounded_periods {A : Type*} (w : ℕ → A)
    (r : ℝ≥0∞)
    (h : ∀ N : ℕ, ∃ i len p : ℕ, N ≤ p ∧ PeriodOn w i len p ∧
      r ≤ (len : ℝ≥0∞) / p) :
    r ≤ asymptoticExponent w := by
  classical
  unfold asymptoticExponent
  split_ifs with htop
  · exact le_top
  · apply le_iInf
    intro N
    obtain ⟨i, len, p, hp, hper, hr⟩ := h N
    exact hr.trans (le_sSup ⟨i, len, p, hp, hper, rfl⟩)

lemma near_return_period {A : Type*} (theta x : ℝ) (hirr : Irrational theta)
    (zero one : ℤ → A) (q L : ℕ) (p : ℤ) (hq : 0 < q)
    (hzero : Function.Periodic zero ((q : ℤ) - p))
    (hone : Function.Periodic one p)
    (hsize : ((L + 1 : ℕ) : ℝ) * |(q : ℝ) * theta - (p : ℝ)| < 1) :
    ∃ n : ℕ, PeriodOn (color theta x zero one) n (q + L) q := by
  obtain ⟨n, hn⟩ := exists_near_return_in_fixed_word theta x hirr zero one q L p
    hzero hone hsize
  refine ⟨n, hq, ?_⟩
  intro j hj
  have h := (hn j (by omega)).symm
  simpa only [show n + q + j = n + j + q by omega] using h

/-- Quantitative near-returns at arbitrarily large denominators give a
lower bound for the exact nested-infimum definition in the root. -/
lemma le_asymptoticExponent_of_near_returns {A : Type*} (theta x r : ℝ)
    (hirr : Irrational theta) (hr : 0 ≤ r) (zero one : ℤ → A)
    (hreturns : ∀ N : ℕ, ∃ q : ℕ, ∃ p : ℤ, N ≤ q ∧ 0 < q ∧
      Function.Periodic zero ((q : ℤ) - p) ∧ Function.Periodic one p ∧
      (r * (q : ℝ) + 2) * |(q : ℝ) * theta - (p : ℝ)| < 1) :
    ENNReal.ofReal (1 + r) ≤ asymptoticExponent (color theta x zero one) := by
  apply le_asymptoticExponent_of_unbounded_periods
  intro N
  obtain ⟨q, p, hN, hq, hz, ho, hs⟩ := hreturns N
  let L := Nat.ceil (r * (q : ℝ))
  have hnonneg : 0 ≤ r * (q : ℝ) := mul_nonneg hr (Nat.cast_nonneg q)
  have hL : (L : ℝ) < r * (q : ℝ) + 1 := Nat.ceil_lt_add_one hnonneg
  have hsize : ((L + 1 : ℕ) : ℝ) * |(q : ℝ) * theta - (p : ℝ)| < 1 := by
    have he : 0 ≤ |(q : ℝ) * theta - (p : ℝ)| := abs_nonneg _
    have hL' : ((L + 1 : ℕ) : ℝ) ≤ r * (q : ℝ) + 2 := by
      simp only [Nat.cast_add, Nat.cast_one]
      linarith
    exact (mul_le_mul_of_nonneg_right hL' he).trans_lt hs
  obtain ⟨n, hn⟩ := near_return_period theta x hirr zero one q L p hq hz ho hsize
  refine ⟨n, q + L, q, hN, hn, ?_⟩
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hceil : r * (q : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
  have hratio : 1 + r ≤ ((q + L : ℕ) : ℝ) / q := by
    apply (le_div_iff₀ hqR).mpr
    simp only [Nat.cast_add]
    nlinarith
  have hh := ENNReal.ofReal_le_ofReal hratio
  rw [ENNReal.ofReal_div_of_pos hqR] at hh
  simpa only [ENNReal.ofReal_natCast] using hh

end BalancedReturn

namespace BalancedReturn
open scoped ENNReal

/-- A strict congruence-approximation constant gives its full limiting
lower bound, with the rounding loss absorbed by larger denominators. -/
lemma le_asymptoticExponent_of_approximation_constant {A : Type*}
    (theta x R : ℝ) (hirr : Irrational theta) (hR : 0 < R)
    (zero one : ℤ → A)
    (happrox : ∀ N : ℕ, ∃ q : ℕ, ∃ p : ℤ, N ≤ q ∧ 0 < q ∧
      Function.Periodic zero ((q : ℤ) - p) ∧ Function.Periodic one p ∧
      (q : ℝ) * |(q : ℝ) * theta - (p : ℝ)| < 1 / R) :
    ENNReal.ofReal (1 + R) ≤ asymptoticExponent (color theta x zero one) := by
  have hsmall : ∀ r : ℝ, 0 ≤ r → r < R →
      ENNReal.ofReal (1 + r) ≤ asymptoticExponent (color theta x zero one) := by
    intro r hr hrR
    apply le_asymptoticExponent_of_near_returns theta x r hirr hr zero one
    intro N
    let M := max N (Nat.ceil (2 / (R - r)))
    obtain ⟨q, p, hMq, hq, hz, ho, he⟩ := happrox M
    have hN : N ≤ q := (le_max_left _ _).trans hMq
    have hceil : (Nat.ceil (2 / (R - r)) : ℝ) ≤ (q : ℝ) :=
      Nat.cast_le.mpr ((le_max_right _ _).trans hMq)
    have hdiv : 2 / (R - r) ≤ (q : ℝ) := (Nat.le_ceil _).trans hceil
    have hgap : 2 ≤ (R - r) * (q : ℝ) := by
      have hh := (div_le_iff₀ (show 0 < R - r by linarith)).mp hdiv
      nlinarith
    have herr := (lt_div_iff₀ hR).mp he
    have hd : 0 ≤ |(q : ℝ) * theta - (p : ℝ)| := abs_nonneg _
    refine ⟨q, p, hN, hq, hz, ho, ?_⟩
    calc
      (r * (q : ℝ) + 2) * |(q : ℝ) * theta - (p : ℝ)| ≤
          (R * (q : ℝ)) * |(q : ℝ) * theta - (p : ℝ)| :=
        mul_le_mul_of_nonneg_right (by nlinarith) hd
      _ < 1 := by nlinarith
  by_cases htop : asymptoticExponent (color theta x zero one) = ⊤
  · simp only [htop, le_top]
  · rw [ENNReal.ofReal_le_iff_le_toReal htop]
    by_contra hno
    have hlt : (asymptoticExponent (color theta x zero one)).toReal < 1 + R :=
      lt_of_not_ge hno
    let r := max 0 (((asymptoticExponent (color theta x zero one)).toReal - 1 + R) / 2)
    have hr : 0 ≤ r := le_max_left _ _
    have hrR : r < R := by
      apply max_lt hR
      linarith
    have hh := (ENNReal.ofReal_le_iff_le_toReal htop).mp (hsmall r hr hrR)
    have hlow : ((asymptoticExponent (color theta x zero one)).toReal - 1 + R) / 2 ≤ r :=
      le_max_right _ _
    linarith

end BalancedReturn

/-! Own exact change of slope for the proposed balanced-word root argument.
No OMA root theorem is claimed. -/
namespace BalancedReturn
open Filter
open scoped Topology

noncomputable def transformedSlope (P P' theta : ℝ) : ℝ :=
  P * theta / (P' * (1 - theta))

lemma transformed_error_identity (P P' theta u v : ℝ)
    (hP' : P' ≠ 0) (htheta : theta ≠ 1) :
    (P' * u + P * v) * theta - P' * u =
      -P' * (1 - theta) * (u - transformedSlope P P' theta * v) := by
  unfold transformedSlope
  field_simp [hP', show 1 - theta ≠ 0 by exact sub_ne_zero.mpr (Ne.symm htheta)]
  <;> ring

lemma transformed_denominator_identity (P P' theta u v : ℝ)
    (hP' : P' ≠ 0) (htheta : theta ≠ 1) :
    P' * u + P * v = P / (1 - theta) * v +
      P' * (u - transformedSlope P P' theta * v) := by
  unfold transformedSlope
  field_simp [hP', show 1 - theta ≠ 0 by exact sub_ne_zero.mpr (Ne.symm htheta)]
  <;> ring

lemma transformed_absolute_error_identity (P P' theta u v : ℝ)
    (hP' : 0 < P') (htheta : theta < 1) :
    (P' * u + P * v) * |(P' * u + P * v) * theta - P' * u| =
      (P * P') * (v * |u - transformedSlope P P' theta * v|) +
      P' ^ 2 * (1 - theta) *
        ((u - transformedSlope P P' theta * v) *
          |u - transformedSlope P P' theta * v|) := by
  rw [transformed_error_identity P P' theta u v hP'.ne' (ne_of_lt htheta),
    abs_mul, abs_mul, abs_neg, abs_of_pos hP', abs_of_pos (by linarith : 0 < 1 - theta)]
  rw [transformed_denominator_identity P P' theta u v hP'.ne' (ne_of_lt htheta)]
  field_simp [show 1 - theta ≠ 0 by linarith]
  <;> ring

lemma transformed_denominator_tendsto_atTop (P P' theta : ℝ)
    (hP : 0 < P) (hP' : P' ≠ 0) (htheta : theta < 1)
    (u v : ℕ → ℝ) (hv : Tendsto v atTop atTop)
    (he : Tendsto (fun n => u n - transformedSlope P P' theta * v n) atTop (𝓝 0)) :
    Tendsto (fun n => P' * u n + P * v n) atTop atTop := by
  have hA : 0 < P / (1 - theta) := div_pos hP (by linarith)
  have hmain := hv.const_mul_atTop hA
  have hsmall : Tendsto (fun n => P' * (u n - transformedSlope P P' theta * v n))
      atTop (𝓝 0) := by simpa only [mul_zero] using he.const_mul P'
  have hh := hmain.atTop_add hsmall
  convert hh using 1
  funext n
  exact transformed_denominator_identity P P' theta (u n) (v n) hP' (ne_of_lt htheta)

lemma transformed_error_tendsto (P P' theta C : ℝ)
    (hP' : 0 < P') (htheta : theta < 1) (u v : ℕ → ℝ)
    (he : Tendsto (fun n => u n - transformedSlope P P' theta * v n) atTop (𝓝 0))
    (hC : Tendsto (fun n => v n * |u n - transformedSlope P P' theta * v n|)
      atTop (𝓝 C)) :
    Tendsto (fun n => (P' * u n + P * v n) *
      |(P' * u n + P * v n) * theta - P' * u n|)
      atTop (𝓝 ((P * P') * C)) := by
  have hsmall : Tendsto (fun n =>
      P' ^ 2 * (1 - theta) * ((u n - transformedSlope P P' theta * v n) *
        |u n - transformedSlope P P' theta * v n|)) atTop (𝓝 0) := by
    simpa only [abs_zero, mul_zero] using (he.mul he.abs).const_mul (P' ^ 2 * (1 - theta))
  have hh := (hC.const_mul (P * P')).add hsmall
  simp only [add_zero] at hh
  convert hh using 1
  funext n
  exact transformed_absolute_error_identity P P' theta (u n) (v n) hP' htheta

end BalancedReturn

namespace BalancedReturn
open Filter
open scoped Topology ENNReal

lemma ofReal_one_add_le_of_forall_lt (B : ℝ) (hB : 0 < B) (E : ℝ≥0∞)
    (h : ∀ R : ℝ, 0 < R → R < B → ENNReal.ofReal (1 + R) ≤ E) :
    ENNReal.ofReal (1 + B) ≤ E := by
  by_cases htop : E = ⊤
  · simp only [htop, le_top]
  · rw [ENNReal.ofReal_le_iff_le_toReal htop]
    by_contra hno
    have hlt : E.toReal < 1 + B := lt_of_not_ge hno
    let R := (max 0 (E.toReal - 1) + B) / 2
    have hm : max 0 (E.toReal - 1) < B := max_lt hB (by linarith)
    have hR : 0 < R := by dsimp [R]; linarith [le_max_left 0 (E.toReal - 1)]
    have hRB : R < B := by dsimp [R]; linarith
    have hh := (ENNReal.ofReal_le_iff_le_toReal htop).mp (h R hR hRB)
    have hlow := le_max_right 0 (E.toReal - 1)
    dsimp [R] at hh
    linarith

/-- Own congruence-Lagrange transfer. A sequence attaining any finite
Diophantine constant at the transformed slope forces the corresponding
product-scaled lower bound for every fixed coloured mechanical word. -/
lemma colored_lagrange_sequence_lower_bound {A : Type*}
    (P P' : ℕ) (hP : 0 < P) (hP' : 0 < P')
    (theta x mu : ℝ) (hirr : Irrational theta) (htheta : theta < 1) (hmu : 0 < mu)
    (zero one : ℤ → A)
    (hz : Function.Periodic zero (P : ℤ))
    (ho : Function.Periodic one (P' : ℤ))
    (u : ℕ → ℤ) (v : ℕ → ℕ)
    (hv : Tendsto (fun n => (v n : ℝ)) atTop atTop)
    (he : Tendsto (fun n => (u n : ℝ) - transformedSlope P P' theta * (v n : ℝ))
      atTop (𝓝 0))
    (hc : Tendsto (fun n => (v n : ℝ) *
      |(u n : ℝ) - transformedSlope P P' theta * (v n : ℝ)|)
      atTop (𝓝 (1 / mu))) :
    ENNReal.ofReal (1 + mu / ((P : ℝ) * (P' : ℝ))) ≤
      asymptoticExponent (color theta x zero one) := by
  have hPR : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hP'R : (0 : ℝ) < P' := Nat.cast_pos.mpr hP'
  have hprod : 0 < (P : ℝ) * (P' : ℝ) := mul_pos hPR hP'R
  apply ofReal_one_add_le_of_forall_lt _ (div_pos hmu hprod)
  intro R hR hRB
  apply le_asymptoticExponent_of_approximation_constant theta x R hirr hR zero one
  intro Q
  have hq := transformed_denominator_tendsto_atTop P P' theta hPR hP'R.ne' htheta
    (fun n => (u n : ℝ)) (fun n => (v n : ℝ)) hv he
  have herr := transformed_error_tendsto P P' theta (1 / mu) hP'R htheta
    (fun n => (u n : ℝ)) (fun n => (v n : ℝ)) he hc
  have hlim : (P : ℝ) * (P' : ℝ) * (1 / mu) < 1 / R := by
    have hh := (lt_div_iff₀ hprod).mp hRB
    rw [mul_one_div]
    apply (div_lt_div_iff₀ hmu hR).mpr
    nlinarith
  obtain ⟨i, hqi, hei⟩ := ((hq.eventually_ge_atTop (max (Q : ℝ) 1)).and
    (herr.eventually (isOpen_Iio.mem_nhds hlim))).exists
  let qi : ℤ := (P' : ℤ) * u i + (P : ℤ) * (v i : ℤ)
  let pi : ℤ := (P' : ℤ) * u i
  have hqireal : (qi : ℝ) = (P' : ℝ) * (u i : ℝ) + (P : ℝ) * (v i : ℝ) := by
    simp only [qi, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have hqiposR : (0 : ℝ) < qi := by
    rw [hqireal]
    have hh := (le_max_right (Q : ℝ) 1).trans hqi
    linarith
  have hqipos : 0 < qi := by exact_mod_cast hqiposR
  have hqcast : (qi.toNat : ℤ) = qi := Int.toNat_of_nonneg hqipos.le
  have hqcastR : (qi.toNat : ℝ) =
      (P' : ℝ) * (u i : ℝ) + (P : ℝ) * (v i : ℝ) := by
    have hh := congrArg (fun z : ℤ => (z : ℝ)) hqcast
    simpa only [Int.cast_natCast, hqireal] using hh
  refine ⟨qi.toNat, pi, ?_, ?_, ?_, ?_, ?_⟩
  · have hh : (Q : ℝ) ≤ (qi.toNat : ℝ) := by
      rw [hqcastR]
      exact (le_max_left _ _).trans hqi
    exact_mod_cast hh
  · have hh : (0 : ℤ) < (qi.toNat : ℤ) := by rw [hqcast]; exact hqipos
    exact_mod_cast hh
  · rw [show (qi.toNat : ℤ) - pi = (v i : ℤ) * (P : ℤ) by
      rw [hqcast]; dsimp [qi, pi]; ring]
    exact hz.int_mul _
  · simpa only [Function.Periodic, pi, mul_comm, Int.cast_id] using ho.int_mul (u i)
  · rw [hqcastR]
    simpa only [pi, Int.cast_mul, Int.cast_natCast] using hei

end BalancedReturn

namespace BalancedReturn
open Filter
open scoped Topology ENNReal

lemma return_from_integer_parameters {A : Type*} (P P' Q : ℕ) (theta R : ℝ)
    (zero one : ℤ → A) (hz : Function.Periodic zero (P : ℤ))
    (ho : Function.Periodic one (P' : ℤ)) (u : ℤ) (v : ℕ)
    (hden : max (Q : ℝ) 1 ≤ (P' : ℝ) * (u : ℝ) + (P : ℝ) * (v : ℝ))
    (herr : ((P' : ℝ) * (u : ℝ) + (P : ℝ) * (v : ℝ)) *
      |((P' : ℝ) * (u : ℝ) + (P : ℝ) * (v : ℝ)) * theta - (P' : ℝ) * (u : ℝ)| < 1 / R) :
    ∃ q : ℕ, ∃ p : ℤ, Q ≤ q ∧ 0 < q ∧
      Function.Periodic zero ((q : ℤ) - p) ∧ Function.Periodic one p ∧
      (q : ℝ) * |(q : ℝ) * theta - (p : ℝ)| < 1 / R := by
  let qi : ℤ := (P' : ℤ) * u + (P : ℤ) * (v : ℤ)
  let pi : ℤ := (P' : ℤ) * u
  have hqireal : (qi : ℝ) = (P' : ℝ) * (u : ℝ) + (P : ℝ) * (v : ℝ) := by
    simp only [qi, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have hqiposR : (0 : ℝ) < qi := by
    rw [hqireal]
    have hh := (le_max_right (Q : ℝ) 1).trans hden
    linarith
  have hqipos : 0 < qi := by exact_mod_cast hqiposR
  have hqcast : (qi.toNat : ℤ) = qi := Int.toNat_of_nonneg hqipos.le
  have hqcastR : (qi.toNat : ℝ) =
      (P' : ℝ) * (u : ℝ) + (P : ℝ) * (v : ℝ) := by
    have hh := congrArg (fun z : ℤ => (z : ℝ)) hqcast
    simpa only [Int.cast_natCast, hqireal] using hh
  refine ⟨qi.toNat, pi, ?_, ?_, ?_, ?_, ?_⟩
  · have hh : (Q : ℝ) ≤ (qi.toNat : ℝ) := by
      rw [hqcastR]
      exact (le_max_left _ _).trans hden
    exact_mod_cast hh
  · have hh : (0 : ℤ) < (qi.toNat : ℤ) := by rw [hqcast]; exact hqipos
    exact_mod_cast hh
  · rw [show (qi.toNat : ℤ) - pi = (v : ℤ) * (P : ℤ) by
      rw [hqcast]; dsimp [qi, pi]; ring]
    exact hz.int_mul _
  · simpa only [Function.Periodic, pi, mul_comm, Int.cast_id] using ho.int_mul u
  · rw [hqcastR]
    simpa only [pi, Int.cast_mul, Int.cast_natCast] using herr

/-- The near-return lower bound only needs a cofinal upper bound on the
classical approximation products, not an attained Lagrange limit. -/
lemma colored_cofinal_lower_bound {A : Type*} (P P' : ℕ)
    (hP : 0 < P) (hP' : 0 < P') (theta x R C : ℝ)
    (hirr : Irrational theta) (htheta : theta < 1) (hR : 0 < R)
    (zero one : ℤ → A) (hz : Function.Periodic zero (P : ℤ))
    (ho : Function.Periodic one (P' : ℤ))
    (u : ℕ → ℤ) (v : ℕ → ℕ)
    (hv : Tendsto (fun n => (v n : ℝ)) atTop atTop)
    (he : Tendsto (fun n => (u n : ℝ) - transformedSlope P P' theta * (v n : ℝ))
      atTop (𝓝 0))
    (hgood : ∃ᶠ n in atTop, (v n : ℝ) *
      |(u n : ℝ) - transformedSlope P P' theta * (v n : ℝ)| ≤ C)
    (hgap : (P : ℝ) * (P' : ℝ) * C < 1 / R) :
    ENNReal.ofReal (1 + R) ≤ asymptoticExponent (color theta x zero one) := by
  have hPR : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hP'R : (0 : ℝ) < P' := Nat.cast_pos.mpr hP'
  have hq := transformed_denominator_tendsto_atTop P P' theta hPR hP'R.ne' htheta
    (fun n => (u n : ℝ)) (fun n => (v n : ℝ)) hv he
  have hsmall : Tendsto (fun n => (P' : ℝ) ^ 2 * (1 - theta) *
      (((u n : ℝ) - transformedSlope P P' theta * (v n : ℝ)) *
        |(u n : ℝ) - transformedSlope P P' theta * (v n : ℝ)|)) atTop (𝓝 0) := by
    simpa only [abs_zero, mul_zero] using
      (he.mul he.abs).const_mul ((P' : ℝ) ^ 2 * (1 - theta))
  apply le_asymptoticExponent_of_approximation_constant theta x R hirr hR zero one
  intro Q
  have hpos : 0 < 1 / R - (P : ℝ) * (P' : ℝ) * C := by linarith
  obtain ⟨i, hgi, hqi, hsi⟩ := (hgood.and_eventually
    ((hq.eventually_ge_atTop (max (Q : ℝ) 1)).and
      (hsmall.eventually (isOpen_Iio.mem_nhds hpos)))).exists
  apply return_from_integer_parameters P P' Q theta R zero one hz ho (u i) (v i) hqi
  rw [transformed_absolute_error_identity P P' theta (u i) (v i) hP'R htheta]
  have hbound := mul_le_mul_of_nonneg_left hgi (mul_pos hPR hP'R).le
  linarith

end BalancedReturn


/-! Own finite rational CF-gap argument for the balanced-root attempt.
The data below must still be constructed from actual convergents.
No full-root proof, spectrum theorem or submitted target is claimed. -/
namespace BalancedCF

structure Data where
  a : ℕ → ℕ
  t : ℕ → ℝ
  x : ℕ → ℝ
  a_pos : ∀ n, 1 ≤ a n
  t_lower : ∀ n, (a n : ℝ) < t n
  t_upper : ∀ n, t n < (a n : ℝ) + 1
  t_rec : ∀ n, t n = (a n : ℝ) + 1 / t (n + 1)
  x_pos : ∀ n, 0 < x n
  x_lt_one : ∀ n, x n < 1
  x_rec : ∀ n, x (n + 1) = 1 / ((a n : ℝ) + x n)

def coeff (d : Data) (n : ℕ) : ℝ := d.t n + d.x n

lemma t_pos (d : Data) (n : ℕ) : 0 < d.t n := by
  have hh : (0 : ℝ) ≤ d.a n := Nat.cast_nonneg _
  linarith [d.t_lower n]

lemma inv_t_gt_third (d : Data) (n : ℕ) (ha : d.a n ≤ 2) :
    (1 : ℝ) / 3 < 1 / d.t n := by
  apply (div_lt_div_iff₀ (by norm_num) (t_pos d n)).mpr
  have hR : (d.a n : ℝ) ≤ 2 := by exact_mod_cast ha
  linarith [d.t_upper n]

lemma inv_t_gt_half (d : Data) (n : ℕ) (ha : d.a n = 1) :
    (1 : ℝ) / 2 < 1 / d.t n := by
  apply (div_lt_div_iff₀ (by norm_num) (t_pos d n)).mpr
  have hh := d.t_upper n
  rw [ha] at hh
  norm_num at hh
  linarith

lemma x_succ_gt_third (d : Data) (n : ℕ) (ha : d.a n ≤ 2) :
    (1 : ℝ) / 3 < d.x (n + 1) := by
  rw [d.x_rec]
  apply (div_lt_div_iff₀ (by norm_num) (by
    have hh : (0 : ℝ) ≤ d.a n := Nat.cast_nonneg _
    linarith [d.x_pos n])).mpr
  have hR : (d.a n : ℝ) ≤ 2 := by exact_mod_cast ha
  linarith [d.x_lt_one n]

lemma x_succ_gt_half (d : Data) (n : ℕ) (ha : d.a n = 1) :
    (1 : ℝ) / 2 < d.x (n + 1) := by
  rw [d.x_rec, ha]
  norm_num only [Nat.cast_one]
  apply (div_lt_div_iff₀ (by norm_num) (by linarith [d.x_pos n])).mpr
  linarith [d.x_lt_one n]

lemma digit_le_two_of_coeff_bound (d : Data) (n : ℕ)
    (h : coeff d n ≤ (11 : ℝ) / 4) : d.a n ≤ 2 := by
  have hh := d.t_lower n
  have hx := d.x_pos n
  unfold coeff at h
  have ha : (d.a n : ℝ) < 3 := by linarith
  have : d.a n < 3 := by exact_mod_cast ha
  omega

lemma adjacent_equal_of_coeff_bounds (d : Data) (n : ℕ)
    (ha : ∀ j ≤ 3, d.a (n + j) ≤ 2)
    (h1 : coeff d (n + 1) ≤ (11 : ℝ) / 4)
    (h2 : coeff d (n + 2) ≤ (11 : ℝ) / 4) :
    d.a (n + 1) = d.a (n + 2) := by
  have hapos1 := d.a_pos (n + 1)
  have hapos2 := d.a_pos (n + 2)
  have ha1 := ha 1 (by omega)
  have ha2 := ha 2 (by omega)
  by_contra hne
  have hcases : (d.a (n + 1) = 1 ∧ d.a (n + 2) = 2) ∨
      (d.a (n + 1) = 2 ∧ d.a (n + 2) = 1) := by omega
  rcases hcases with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
  · have hx := x_succ_gt_half d (n + 1) hc1
    have ht := inv_t_gt_third d (n + 3) (ha 3 (by omega))
    have hrec := d.t_rec (n + 2)
    rw [hc2] at hrec
    norm_num only [Nat.cast_ofNat] at hrec
    rw [show n + 1 + 1 = n + 2 by omega] at hx
    unfold coeff at h2
    rw [show n + 2 + 1 = n + 3 by omega] at hrec
    linarith
  · have hx := x_succ_gt_third d n (by simpa using ha 0 (by omega))
    have ht := inv_t_gt_half d (n + 2) hc2
    have hrec := d.t_rec (n + 1)
    rw [hc1] at hrec
    norm_num only [Nat.cast_ofNat] at hrec
    unfold coeff at h1
    rw [show n + 1 + 1 = n + 2 by omega] at hrec
    linarith

lemma coeff_gt_fourteen_fifths_of_five_twos (d : Data) (n : ℕ)
    (ha : ∀ j ≤ 4, d.a (n + j) = 2) :
    (14 : ℝ) / 5 < coeff d (n + 2) := by
  have hx1 : d.x (n + 1) < (1 : ℝ) / 2 := by
    rw [d.x_rec, show d.a n = 2 by simpa using ha 0 (by omega)]
    norm_num only [Nat.cast_ofNat]
    apply (div_lt_div_iff₀ (by linarith [d.x_pos n]) (by norm_num)).mpr
    linarith [d.x_pos n]
  have hx2 : (2 : ℝ) / 5 < d.x (n + 2) := by
    rw [show n + 2 = (n + 1) + 1 by omega, d.x_rec, ha 1 (by omega)]
    norm_num only [Nat.cast_ofNat]
    apply (div_lt_div_iff₀ (by norm_num) (by linarith [d.x_pos (n + 1)])).mpr
    linarith
  have ht3 : d.t (n + 3) < (5 : ℝ) / 2 := by
    have ht4 := d.t_lower (n + 4)
    rw [ha 4 (by omega)] at ht4
    norm_num only [Nat.cast_ofNat] at ht4
    have hi : 1 / d.t (n + 4) < (1 : ℝ) / 2 := by
      apply (div_lt_div_iff₀ (t_pos d _) (by norm_num)).mpr
      linarith
    rw [d.t_rec, ha 3 (by omega)]
    norm_num only [Nat.cast_ofNat]
    rw [show n + 3 + 1 = n + 4 by omega]
    linarith
  have hinv : (2 : ℝ) / 5 < 1 / d.t (n + 3) := by
    apply (div_lt_div_iff₀ (by norm_num) (t_pos d _)).mpr
    linarith
  unfold coeff
  rw [d.t_rec, ha 2 (by omega)]
  norm_num only [Nat.cast_ofNat]
  rw [show n + 2 + 1 = n + 3 by omega]
  linarith

lemma eventually_one_of_coeff_bound (d : Data) (N : ℕ)
    (h : ∀ n, N ≤ n → coeff d n ≤ (11 : ℝ) / 4) :
    ∀ n, N + 3 ≤ n → d.a n = 1 := by
  have hb : ∀ n, N ≤ n → d.a n ≤ 2 :=
    fun n hn => digit_le_two_of_coeff_bound d n (h n hn)
  have heq : ∀ n, N ≤ n → d.a (n + 1) = d.a (n + 2) := by
    intro n hn
    exact adjacent_equal_of_coeff_bounds d n (fun j _ => hb _ (by omega))
      (h _ (by omega)) (h _ (by omega))
  have hone : ∀ n, N + 1 ≤ n → d.a (n + 2) = 1 := by
    intro n hn
    by_contra hnot
    have hcenter : d.a (n + 2) = 2 := by
      have hh := hb (n + 2) (by omega)
      have hp := d.a_pos (n + 2)
      omega
    have ha0 : d.a n = 2 := by
      have hh := heq (n - 1) (by omega)
      have hh1 := heq n (by omega)
      rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] at hh
      omega
    have ha1 : d.a (n + 1) = 2 := by have hh := heq n (by omega); omega
    have ha3 : d.a (n + 3) = 2 := by
      have hh : d.a (n + 2) = d.a (n + 3) := by
        simpa [Nat.add_assoc] using heq (n + 1) (by omega)
      omega
    have ha4 : d.a (n + 4) = 2 := by
      have hh : d.a (n + 3) = d.a (n + 4) := by
        simpa [Nat.add_assoc] using heq (n + 2) (by omega)
      omega
    have hbad := coeff_gt_fourteen_fifths_of_five_twos d n (by
      intro j hj
      interval_cases j <;> simp_all)
    have hh := h (n + 2) (by omega)
    linarith
  intro n hn
  have hh := hone (n - 2) (by omega)
  simpa only [show n - 2 + 2 = n by omega] using hh

end BalancedCF

/-! Own construction of positive CF tails from an irrational real.
Supporting infrastructure only, not an OMA root proof. -/
namespace BalancedCF

noncomputable def tail (beta : ℝ) : ℕ → ℝ
  | 0 => beta
  | n + 1 => (Int.fract (tail beta n))⁻¹

lemma tail_irrational (beta : ℝ) (hb : Irrational beta) (n : ℕ) :
    Irrational (tail beta n) := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    apply Irrational.inv
    change Irrational (tail beta n - (⌊tail beta n⌋ : ℝ))
    exact ih.sub_intCast _

lemma tail_succ_gt_one (beta : ℝ) (hb : Irrational beta) (n : ℕ) :
    1 < tail beta (n + 1) := by
  have hp : 0 < Int.fract (tail beta n) := Int.fract_pos.mpr
    ((tail_irrational beta hb n).ne_int _)
  exact (one_lt_inv₀ hp).mpr (Int.fract_lt_one _)

noncomputable def digit (beta : ℝ) (n : ℕ) : ℕ := Nat.floor (tail beta (n + 1))

lemma digit_pos (beta : ℝ) (hb : Irrational beta) (n : ℕ) :
    1 ≤ digit beta n := by
  apply Nat.le_floor
  simpa only [Nat.cast_one] using (tail_succ_gt_one beta hb n).le

lemma digit_intCast (beta : ℝ) (hb : Irrational beta) (n : ℕ) :
    (digit beta n : ℤ) = ⌊tail beta (n + 1)⌋ :=
  Int.natCast_floor_eq_floor (by linarith [tail_succ_gt_one beta hb n])

lemma digit_realCast (beta : ℝ) (hb : Irrational beta) (n : ℕ) :
    (digit beta n : ℝ) = (⌊tail beta (n + 1)⌋ : ℝ) := by
  exact_mod_cast digit_intCast beta hb n

lemma digit_lt_tail (beta : ℝ) (hb : Irrational beta) (n : ℕ) :
    (digit beta n : ℝ) < tail beta (n + 1) := by
  rw [digit_realCast beta hb]
  refine lt_of_le_of_ne (Int.floor_le _) ?_
  exact ((tail_irrational beta hb (n + 1)).ne_int _).symm

lemma tail_lt_digit_add_one (beta : ℝ) (n : ℕ) :
    tail beta (n + 1) < (digit beta n : ℝ) + 1 := Nat.lt_floor_add_one _

lemma tail_recurrence (beta : ℝ) (n : ℕ) :
    tail beta n = (⌊tail beta n⌋ : ℝ) + 1 / tail beta (n + 1) := by
  rw [tail, one_div, inv_inv]
  exact (Int.floor_add_fract _).symm

lemma positive_tail_recurrence (beta : ℝ) (hb : Irrational beta) (n : ℕ) :
    tail beta (n + 1) = (digit beta n : ℝ) + 1 / tail beta (n + 2) := by
  rw [digit_realCast beta hb]
  exact tail_recurrence beta (n + 1)

end BalancedCF

namespace BalancedCF

structure Convergent where
  p : ℤ
  pp : ℤ
  q : ℕ
  qp : ℕ

noncomputable def conv (beta : ℝ) : ℕ → Convergent
  | 0 => ⟨⌊beta⌋, 1, 1, 0⟩
  | n + 1 =>
    let c := conv beta n
    ⟨(digit beta n : ℤ) * c.p + c.pp, c.p,
      digit beta n * c.q + c.qp, c.q⟩

lemma conv_q_pos (beta : ℝ) (hb : Irrational beta) (n : ℕ) :
    0 < (conv beta n).q := by
  induction n with
  | zero => norm_num [conv]
  | succ n ih =>
    change 0 < digit beta n * (conv beta n).q + (conv beta n).qp
    have ha := digit_pos beta hb n
    nlinarith

lemma conv_q_succ_le (beta : ℝ) (hb : Irrational beta) (n : ℕ) :
    (conv beta n).q ≤ (conv beta (n + 1)).q := by
  change (conv beta n).q ≤ digit beta n * (conv beta n).q + (conv beta n).qp
  have ha := digit_pos beta hb n
  nlinarith

lemma conv_q_succ_succ_gt (beta : ℝ) (hb : Irrational beta) (n : ℕ) :
    (conv beta (n + 1)).q < (conv beta (n + 2)).q := by
  change (conv beta (n + 1)).q <
    digit beta (n + 1) * (conv beta (n + 1)).q + (conv beta n).q
  have ha := digit_pos beta hb (n + 1)
  have hq := conv_q_pos beta hb n
  nlinarith

lemma conv_q_ge_index (beta : ℝ) (hb : Irrational beta) (n : ℕ) :
    n ≤ (conv beta n).q := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact conv_q_pos beta hb 1
    | succ n =>
      change n + 1 ≤ (conv beta (n + 1)).q at ih
      change n + 2 ≤ (conv beta (n + 2)).q
      have hlt := conv_q_succ_succ_gt beta hb n
      omega

lemma conv_determinant (beta : ℝ) (n : ℕ) :
    (conv beta n).p * ((conv beta n).qp : ℤ) -
      (conv beta n).pp * ((conv beta n).q : ℤ) = (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero => norm_num [conv]
  | succ n ih =>
    change ((digit beta n : ℤ) * (conv beta n).p + (conv beta n).pp) *
      ((conv beta n).q : ℤ) -
      (conv beta n).p * ((digit beta n * (conv beta n).q + (conv beta n).qp : ℕ) : ℤ) = _
    push_cast
    calc
      _ = -((conv beta n).p * ((conv beta n).qp : ℤ) -
          (conv beta n).pp * ((conv beta n).q : ℤ)) := by ring
      _ = (-1 : ℤ) ^ (n + 1 + 1) := by rw [ih, pow_succ]; ring

lemma conv_value_identity (beta : ℝ) (hb : Irrational beta) (n : ℕ) :
    beta * ((conv beta n).q * tail beta (n + 1) + (conv beta n).qp) =
      (conv beta n).p * tail beta (n + 1) + (conv beta n).pp := by
  induction n with
  | zero =>
    have h := tail_recurrence beta 0
    change beta = (⌊beta⌋ : ℝ) + 1 / tail beta 1 at h
    have ht : tail beta 1 ≠ 0 := ne_of_gt (by linarith [tail_succ_gt_one beta hb 0])
    have hh := congrArg (fun z : ℝ => z * tail beta 1) h
    field_simp [ht] at hh
    simpa only [conv, Nat.cast_one, Nat.cast_zero, Int.cast_one, one_mul, add_zero,
      Nat.zero_add, mul_comm, mul_one] using hh
  | succ n ih =>
    rw [positive_tail_recurrence beta hb n] at ih
    have ht : tail beta (n + 2) ≠ 0 := ne_of_gt (by
      have hh := tail_succ_gt_one beta hb (n + 1)
      linarith)
    field_simp [ht] at ih
    simp only [conv, Nat.cast_add, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    nlinarith [ih]

end BalancedCF

namespace BalancedCF
open Filter
open scoped Topology

noncomputable def ratio (beta : ℝ) (n : ℕ) : ℝ :=
  (conv beta n).qp / (conv beta n).q

lemma ratio_nonneg (beta : ℝ) (n : ℕ) : 0 ≤ ratio beta n :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma ratio_succ_pos (beta : ℝ) (hb : Irrational beta) (n : ℕ) :
    0 < ratio beta (n + 1) := by
  unfold ratio
  change (0 : ℝ) < (conv beta n).q / (conv beta (n + 1)).q
  exact div_pos (Nat.cast_pos.mpr (conv_q_pos beta hb n))
    (Nat.cast_pos.mpr (conv_q_pos beta hb (n + 1)))

lemma ratio_succ_succ_lt_one (beta : ℝ) (hb : Irrational beta) (n : ℕ) :
    ratio beta (n + 2) < 1 := by
  unfold ratio
  change (conv beta (n + 1)).q / ((conv beta (n + 2)).q : ℝ) < 1
  apply (div_lt_one (Nat.cast_pos.mpr (conv_q_pos beta hb (n + 2)))).mpr
  exact_mod_cast conv_q_succ_succ_gt beta hb n

lemma ratio_recurrence (beta : ℝ) (hb : Irrational beta) (n : ℕ) :
    ratio beta (n + 1) = 1 / ((digit beta n : ℝ) + ratio beta n) := by
  have hq : ((conv beta n).q : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (conv_q_pos beta hb n))
  have hnext : (digit beta n : ℝ) * (conv beta n).q + (conv beta n).qp ≠ 0 := by
    have hh : (0 : ℝ) < (conv beta (n + 1)).q :=
      Nat.cast_pos.mpr (conv_q_pos beta hb (n + 1))
    simpa only [conv, Nat.cast_add, Nat.cast_mul] using hh.ne'
  unfold ratio
  change (conv beta n).q / ((digit beta n * (conv beta n).q + (conv beta n).qp : ℕ) : ℝ) = _
  simp only [Nat.cast_add, Nat.cast_mul]
  field_simp [hq, hnext]

lemma conv_error_times_denominator (beta : ℝ) (hb : Irrational beta) (n : ℕ) :
    (((conv beta n).q : ℝ) * beta - (conv beta n).p) *
      ((conv beta n).q * tail beta (n + 1) + (conv beta n).qp) = (-1 : ℝ) ^ n := by
  have hv := conv_value_identity beta hb n
  have hd : ((conv beta n).p : ℝ) * (conv beta n).qp -
      (conv beta n).pp * (conv beta n).q = (-1 : ℝ) ^ (n + 1) := by
    exact_mod_cast conv_determinant beta n
  calc
    _ = (conv beta n).q *
        (beta * ((conv beta n).q * tail beta (n + 1) + (conv beta n).qp)) -
        (conv beta n).p * ((conv beta n).q * tail beta (n + 1) + (conv beta n).qp) := by ring
    _ = (conv beta n).q * ((conv beta n).p * tail beta (n + 1) + (conv beta n).pp) -
        (conv beta n).p * ((conv beta n).q * tail beta (n + 1) + (conv beta n).qp) := by rw [hv]
    _ = -(((conv beta n).p : ℝ) * (conv beta n).qp -
        (conv beta n).pp * (conv beta n).q) := by ring
    _ = (-1 : ℝ) ^ n := by rw [hd, pow_succ]; ring

lemma conv_perron_identity (beta : ℝ) (hb : Irrational beta) (n : ℕ) :
    ((conv beta n).q : ℝ) * |((conv beta n).q : ℝ) * beta - (conv beta n).p| =
      1 / (tail beta (n + 1) + ratio beta n) := by
  have hq : (0 : ℝ) < (conv beta n).q := Nat.cast_pos.mpr (conv_q_pos beta hb n)
  have ht : 0 < tail beta (n + 1) := by linarith [tail_succ_gt_one beta hb n]
  have hden : 0 < (conv beta n).q * tail beta (n + 1) + ((conv beta n).qp : ℝ) := by
    have hh := mul_pos hq ht
    have hqp : (0 : ℝ) ≤ (conv beta n).qp := Nat.cast_nonneg _
    linarith
  have hh := congrArg abs (conv_error_times_denominator beta hb n)
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hden] at hh
  have hcoeff : 0 < tail beta (n + 1) + ratio beta n :=
    add_pos_of_pos_of_nonneg ht (ratio_nonneg beta n)
  apply (eq_div_iff hcoeff.ne').mpr
  have hmul : ((conv beta n).q : ℝ) * (tail beta (n + 1) + ratio beta n) =
      (conv beta n).q * tail beta (n + 1) + ((conv beta n).qp : ℝ) := by
    unfold ratio
    field_simp [hq.ne']
  calc
    _ = |((conv beta n).q : ℝ) * beta - (conv beta n).p| *
        (((conv beta n).q : ℝ) * (tail beta (n + 1) + ratio beta n)) := by ring
    _ = 1 := by rw [hmul]; exact hh

lemma conv_q_tendsto_atTop (beta : ℝ) (hb : Irrational beta) :
    Tendsto (fun n => ((conv beta n).q : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro n
  exact_mod_cast conv_q_ge_index beta hb n

lemma conv_error_bound (beta : ℝ) (hb : Irrational beta) (n : ℕ) :
    |((conv beta n).q : ℝ) * beta - (conv beta n).p| ≤ 1 / (conv beta n).q := by
  have hq : (0 : ℝ) < (conv beta n).q := Nat.cast_pos.mpr (conv_q_pos beta hb n)
  apply (le_div_iff₀ hq).mpr
  rw [mul_comm, conv_perron_identity beta hb]
  apply (div_le_one (by linarith [tail_succ_gt_one beta hb n, ratio_nonneg beta n])).mpr
  linarith [tail_succ_gt_one beta hb n, ratio_nonneg beta n]

lemma conv_error_tendsto_zero (beta : ℝ) (hb : Irrational beta) :
    Tendsto (fun n => ((conv beta n).q : ℝ) * beta - (conv beta n).p) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hinv : Tendsto (fun n => 1 / ((conv beta n).q : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (conv_q_tendsto_atTop beta hb)
  exact squeeze_zero (fun _ => abs_nonneg _) (conv_error_bound beta hb) hinv

end BalancedCF

namespace BalancedCF

noncomputable def actualData (beta : ℝ) (hb : Irrational beta) : Data where
  a n := digit beta (n + 2)
  t n := tail beta (n + 3)
  x n := ratio beta (n + 2)
  a_pos n := digit_pos beta hb (n + 2)
  t_lower n := digit_lt_tail beta hb (n + 2)
  t_upper n := tail_lt_digit_add_one beta (n + 2)
  t_rec n := positive_tail_recurrence beta hb (n + 2)
  x_pos n := ratio_succ_pos beta hb (n + 1)
  x_lt_one n := ratio_succ_succ_lt_one beta hb n
  x_rec n := by simpa [Nat.add_assoc] using ratio_recurrence beta hb (n + 2)

lemma actual_perron_identity (beta : ℝ) (hb : Irrational beta) (n : ℕ) :
    ((conv beta (n + 2)).q : ℝ) *
      |((conv beta (n + 2)).q : ℝ) * beta - (conv beta (n + 2)).p| =
      1 / coeff (actualData beta hb) n := by
  exact conv_perron_identity beta hb (n + 2)

lemma actual_eventually_one_of_coeff_bound (beta : ℝ) (hb : Irrational beta) (N : ℕ)
    (h : ∀ n, N ≤ n → coeff (actualData beta hb) n ≤ (11 : ℝ) / 4) :
    ∀ n, N + 3 ≤ n → digit beta (n + 2) = 1 :=
  eventually_one_of_coeff_bound (actualData beta hb) N h

end BalancedCF

namespace BalancedCF
open Filter

lemma coeff_gt_two_of_three_ones (d : Data) (n : ℕ)
    (ha0 : d.a n = 1) (ha1 : d.a (n + 1) = 1) (ha2 : d.a (n + 2) = 1) :
    2 < coeff d (n + 1) := by
  have hx := x_succ_gt_half d n ha0
  have ht := inv_t_gt_half d (n + 2) ha2
  have hr := d.t_rec (n + 1)
  rw [ha1] at hr
  norm_num only [Nat.cast_one] at hr
  rw [show n + 1 + 1 = n + 2 by omega] at hr
  unfold coeff
  linarith

lemma frequently_coeff_gt_two (d : Data) : ∃ᶠ n in atTop, 2 < coeff d n := by
  by_contra hno
  have hle : ∀ᶠ n in atTop, coeff d n ≤ 2 := by
    simpa only [not_lt] using (not_frequently.mp hno)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hle
  have h11 : ∀ n, N ≤ n → coeff d n ≤ (11 : ℝ) / 4 := by
    intro n hn
    have hh := hN n hn
    linarith
  have hone := eventually_one_of_coeff_bound d N h11
  have hgt := coeff_gt_two_of_three_ones d (N + 3)
    (hone _ (by omega)) (hone _ (by omega)) (hone _ (by omega))
  have hbad := hN (N + 4) (by omega)
  rw [show N + 3 + 1 = N + 4 by omega] at hgt
  linarith

end BalancedCF


/-! Own elementary dyadic-Fibonacci ingredient for the proposed balanced-root
argument. No full target proof is claimed. -/
namespace BalancedFib

lemma next_odd_of_two_dvd {m : ℕ} (hm : 2 ∣ Nat.fib m) : Odd (Nat.fib (m + 1)) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro hnext
  have hg := Nat.dvd_gcd hm hnext
  rw [(Nat.fib_coprime_fib_succ m).gcd_eq_one] at hg
  norm_num at hg

/-- Exact two-adic order at the powers needed for the projective orbit length. -/
lemma fib_three_two_pow_odd_factor (r : ℕ) :
    ∃ u : ℕ, Odd u ∧ Nat.fib (3 * 2 ^ (r + 1)) = 2 ^ (r + 3) * u := by
  induction r with
  | zero =>
    refine ⟨1, by decide, ?_⟩
    norm_num [Nat.fib]
  | succ r ih =>
    obtain ⟨u, hu, hfu⟩ := ih
    let m := 3 * 2 ^ (r + 1)
    let b := 2 ^ (r + 2) * u
    have hfm : Nat.fib m = 2 * b := by
      dsimp [m, b]
      rw [hfu, pow_succ]
      ring
    have h2 : 2 ∣ Nat.fib m := by rw [hfm]; exact dvd_mul_right 2 b
    have ho := next_odd_of_two_dvd h2
    have hbound : b ≤ Nat.fib (m + 1) := by
      have hmon := Nat.fib_le_fib_succ (n := m)
      rw [hfm] at hmon
      omega
    have hbeven : Even b := by
      refine ⟨2 ^ (r + 1) * u, ?_⟩
      dsimp [b]
      rw [show r + 2 = (r + 1) + 1 by omega, pow_succ]
      ring
    have hdiff : Odd (Nat.fib (m + 1) - b) := Nat.Odd.sub_even hbound ho hbeven
    refine ⟨u * (Nat.fib (m + 1) - b), hu.mul hdiff, ?_⟩
    rw [show 3 * 2 ^ (r + 1 + 1) = 2 * m by
      dsimp [m]
      rw [pow_succ]
      ring, Nat.fib_two_mul, hfm]
    rw [← Nat.mul_sub_left_distrib]
    dsimp [b]
    simp only [pow_succ]
    ring


lemma pow_two_dvd_pow_two_mul_odd_iff (r s u : ℕ) (hu : Odd u) :
    2 ^ r ∣ 2 ^ s * u ↔ r ≤ s := by
  constructor
  · intro h
    by_contra hno
    have hrs : s + 1 ≤ r := by omega
    have hh : 2 ^ (s + 1) ∣ 2 ^ s * u := (pow_dvd_pow 2 hrs).trans h
    rw [pow_succ, mul_comm (2 ^ s) 2] at hh
    have htwo : 2 ∣ u := (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 2) s)).mp
      (by simpa only [mul_comm, mul_left_comm, mul_assoc] using hh)
    exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr htwo)
  · intro hrs
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hrs) u

lemma two_dvd_fib_iff_three_dvd (n : ℕ) : 2 ∣ Nat.fib n ↔ 3 ∣ n := by
  constructor
  · intro h
    have hh : 2 ∣ Nat.fib (Nat.gcd n 3) := by
      rw [Nat.fib_gcd]
      exact Nat.dvd_gcd h (by norm_num [Nat.fib])
    obtain hg | hg := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (Nat.gcd_dvd_right n 3)
    · rw [hg] at hh
      norm_num at hh
    · rw [← hg]
      exact Nat.gcd_dvd_left n 3
  · intro h
    have hh := Nat.fib_dvd 3 n h
    norm_num [Nat.fib] at hh ⊢
    exact hh

/-- The exact rank of apparition at every dyadic level at least eight. -/
lemma pow_two_dvd_fib_iff (r n : ℕ) :
    2 ^ (r + 3) ∣ Nat.fib n ↔ 3 * 2 ^ (r + 1) ∣ n := by
  let T := 3 * 2 ^ (r + 1)
  obtain ⟨u, hu, hT⟩ := fib_three_two_pow_odd_factor r
  constructor
  · intro h
    let g := Nat.gcd n T
    have hFg : 2 ^ (r + 3) ∣ Nat.fib g := by
      rw [show g = Nat.gcd n T from rfl, Nat.fib_gcd]
      apply Nat.dvd_gcd h
      change 2 ^ (r + 3) ∣ Nat.fib (3 * 2 ^ (r + 1))
      rw [hT]
      exact dvd_mul_right _ _
    have htwo : 2 ∣ 2 ^ (r + 3) := by
      refine ⟨2 ^ (r + 2), ?_⟩
      rw [show r + 3 = r + 2 + 1 by omega, pow_succ]
      ring
    have hthree : 3 ∣ g := (two_dvd_fib_iff_three_dvd g).mp (htwo.trans hFg)
    obtain ⟨c, hgc⟩ := hthree
    have hc : c ∣ 2 ^ (r + 1) := by
      apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp
      rw [← hgc]
      exact Nat.gcd_dvd_right n T
    obtain ⟨s, hs, hcs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hc
    rw [hcs] at hgc
    cases s with
    | zero =>
      have h8 : 8 ∣ Nat.fib g :=
        (pow_dvd_pow 2 (show 3 ≤ r + 3 by omega)).trans hFg
      rw [hgc] at h8
      norm_num [Nat.fib] at h8
    | succ s =>
      obtain ⟨v, hv, hsv⟩ := fib_three_two_pow_odd_factor s
      have hgv : Nat.fib g = 2 ^ (s + 3) * v := by
        rw [hgc]
        exact hsv
      rw [hgv] at hFg
      have hle : r + 3 ≤ s + 3 := (pow_two_dvd_pow_two_mul_odd_iff _ _ _ hv).mp hFg
      have hsr : s = r := by omega
      have hgT : g = T := by simpa only [hsr] using hgc
      change T ∣ n
      rw [← hgT]
      exact Nat.gcd_dvd_left n T
  · intro h
    have hh := Nat.fib_dvd (3 * 2 ^ (r + 1)) n h
    rw [hT] at hh
    exact (dvd_mul_right _ _).trans hh

end BalancedFib

/-! Own algebraic ingredient for the proposed dyadic-projective argument.
No root proof is claimed. -/
namespace BalancedFib

def rowStep (r : ℤ × ℤ) : ℤ × ℤ := (r.2, r.1 + r.2)

def rowIter (a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (a, b)
  | n + 1 => rowStep (rowIter a b n)

def fibRow (a b : ℤ) (n : ℕ) : ℤ × ℤ :=
  (((Nat.fib (n + 1) : ℤ) - Nat.fib n) * a + (Nat.fib n : ℤ) * b,
    (Nat.fib n : ℤ) * a + (Nat.fib (n + 1) : ℤ) * b)

def quadratic (a b : ℤ) : ℤ := a ^ 2 + a * b - b ^ 2

def wedge (a b : ℤ) (r : ℤ × ℤ) : ℤ := a * r.2 - b * r.1

lemma fibRow_zero (a b : ℤ) : fibRow a b 0 = (a, b) := by
  simp only [fibRow, Nat.zero_add, Nat.fib_zero, Nat.fib_one,
    Nat.cast_zero, Nat.cast_one, sub_zero, one_mul, zero_mul, add_zero, zero_add]

lemma fibRow_succ (a b : ℤ) (n : ℕ) :
    fibRow a b (n + 1) = rowStep (fibRow a b n) := by
  apply Prod.ext <;> simp only [fibRow, rowStep, Nat.fib_add_two, Nat.cast_add]
  all_goals ring

lemma rowIter_eq_fibRow (a b : ℤ) (n : ℕ) : rowIter a b n = fibRow a b n := by
  induction n with
  | zero => exact (fibRow_zero a b).symm
  | succ n ih => rw [rowIter, ih, fibRow_succ]

lemma wedge_rowIter (a b : ℤ) (n : ℕ) :
    wedge a b (rowIter a b n) = (Nat.fib n : ℤ) * quadratic a b := by
  rw [rowIter_eq_fibRow]
  simp only [wedge, fibRow, quadratic]
  ring

lemma quadratic_step (a b : ℤ) : quadratic b (a + b) = -quadratic a b := by
  simp only [quadratic]
  ring

lemma quadratic_odd_of_primitive (a b : ℤ) (h : Odd a ∨ Odd b) :
    Odd (quadratic a b) := by
  simp only [Int.odd_iff] at h ⊢
  have ha0 : 0 ≤ a % 2 := Int.emod_nonneg a (by decide)
  have ha2 : a % 2 < 2 := Int.emod_lt_of_pos a (by decide)
  have hb0 : 0 ≤ b % 2 := Int.emod_nonneg b (by decide)
  have hb2 : b % 2 < 2 := Int.emod_lt_of_pos b (by decide)
  interval_cases ha : a % 2 <;> interval_cases hb : b % 2
  all_goals first | omega |
    norm_num [quadratic, pow_two, Int.add_emod, Int.sub_emod, Int.mul_emod, ha, hb]

lemma pow_two_dvd_wedge_iff (a b : ℤ) (h : Odd a ∨ Odd b) (k n : ℕ) :
    (2 : ℤ) ^ k ∣ wedge a b (rowIter a b n) ↔ (2 : ℤ) ^ k ∣ (Nat.fib n : ℤ) := by
  have hc : IsCoprime ((2 : ℤ) ^ k) (quadratic a b) :=
    (Int.isCoprime_two_left.mpr (quadratic_odd_of_primitive a b h)).pow_left
  rw [wedge_rowIter]
  exact ⟨hc.dvd_of_dvd_mul_right, fun hd => dvd_mul_of_dvd_left hd _⟩

end BalancedFib

namespace BalancedFib

def ProjectivelyFixedMod (N a b : ℤ) (n : ℕ) : Prop :=
  ∃ t : ℤ, Odd t ∧ N ∣ (rowIter a b n).1 - t * a ∧
    N ∣ (rowIter a b n).2 - t * b

lemma projectivelyFixedMod_iff_fib_dvd (a b : ℤ) (h : Odd a ∨ Odd b)
    (k n : ℕ) (hk : 1 ≤ k) :
    ProjectivelyFixedMod ((2 : ℤ) ^ k) a b n ↔ (2 : ℤ) ^ k ∣ (Nat.fib n : ℤ) := by
  constructor
  · rintro ⟨t, ht, ha, hb⟩
    apply (pow_two_dvd_wedge_iff a b h k n).mp
    have hh := dvd_sub (dvd_mul_of_dvd_right hb a) (dvd_mul_of_dvd_right ha b)
    have he : wedge a b (rowIter a b n) =
        a * ((rowIter a b n).2 - t * b) - b * ((rowIter a b n).1 - t * a) := by
      unfold wedge
      ring
    rw [he]
    exact hh
  · intro hd
    have hdNat : 2 ^ k ∣ Nat.fib n := by exact_mod_cast hd
    have htwo : 2 ∣ Nat.fib n := by
      exact (show 2 ^ 1 ∣ 2 ^ k from pow_dvd_pow 2 hk).trans hdNat
    have hodd : Odd (Nat.fib (n + 1)) := next_odd_of_two_dvd htwo
    refine ⟨(Nat.fib (n + 1) : ℤ), by exact_mod_cast hodd, ?_, ?_⟩
    · rw [rowIter_eq_fibRow]
      have he : (fibRow a b n).1 - (Nat.fib (n + 1) : ℤ) * a =
          (Nat.fib n : ℤ) * (b - a) := by simp only [fibRow]; ring
      rw [he]
      exact dvd_mul_of_dvd_left hd _
    · rw [rowIter_eq_fibRow]
      have he : (fibRow a b n).2 - (Nat.fib (n + 1) : ℤ) * b =
          (Nat.fib n : ℤ) * a := by simp only [fibRow]; ring
      rw [he]
      exact dvd_mul_of_dvd_left hd _

lemma projectivelyFixedMod_dyadic_iff (a b : ℤ) (h : Odd a ∨ Odd b) (r n : ℕ) :
    ProjectivelyFixedMod ((2 : ℤ) ^ (r + 3)) a b n ↔ 3 * 2 ^ (r + 1) ∣ n := by
  rw [projectivelyFixedMod_iff_fib_dvd a b h (r + 3) n (by omega)]
  exact_mod_cast pow_two_dvd_fib_iff r n

end BalancedFib

namespace BalancedReturn
open Filter
open scoped Topology ENNReal

lemma transformedSlope_irrational (P P' : ℕ) (hP : P ≠ 0) (hP' : P' ≠ 0)
    (theta : ℝ) (hirr : Irrational theta) :
    Irrational (transformedSlope P P' theta) := by
  have h1 : Irrational (1 - theta) := by simpa using hirr.ratCast_sub (q := 1)
  have h2 : Irrational ((1 - theta)⁻¹ - 1) := by
    simpa using h1.inv.sub_ratCast (q := 1)
  have hh := (h2.natCast_mul hP).div_natCast hP'
  convert hh using 1
  unfold transformedSlope
  field_simp [show (P' : ℝ) ≠ 0 by exact_mod_cast hP',
    show 1 - theta ≠ 0 from h1.ne_zero]
  ring

lemma colored_cf_coefficient_lower_bound {A : Type*} (P P' : ℕ)
    (hP : 0 < P) (hP' : 0 < P') (theta x K : ℝ)
    (hirr : Irrational theta) (htheta : theta < 1) (hK : 0 < K)
    (zero one : ℤ → A) (hz : Function.Periodic zero (P : ℤ))
    (ho : Function.Periodic one (P' : ℤ))
    (hb : Irrational (transformedSlope P P' theta))
    (hfreq : ∃ᶠ n in atTop, K < BalancedCF.coeff
      (BalancedCF.actualData (transformedSlope P P' theta) hb) n) :
    ENNReal.ofReal (1 + K / ((P : ℝ) * (P' : ℝ))) ≤
      asymptoticExponent (color theta x zero one) := by
  let beta := transformedSlope P P' theta
  let u : ℕ → ℤ := fun n => (BalancedCF.conv beta (n + 2)).p
  let v : ℕ → ℕ := fun n => (BalancedCF.conv beta (n + 2)).q
  have hv : Tendsto (fun n => (v n : ℝ)) atTop atTop := by
    simpa only [v, Function.comp_def] using
      (BalancedCF.conv_q_tendsto_atTop beta hb).comp (tendsto_add_atTop_nat 2)
  have he : Tendsto (fun n => (u n : ℝ) - beta * (v n : ℝ)) atTop (𝓝 0) := by
    have hh := ((BalancedCF.conv_error_tendsto_zero beta hb).comp
      (tendsto_add_atTop_nat 2)).neg
    simpa only [u, v, Function.comp_def, neg_zero, neg_sub, mul_comm] using hh
  have hgood : ∃ᶠ n in atTop, (v n : ℝ) * |(u n : ℝ) - beta * (v n : ℝ)| ≤ 1 / K := by
    apply hfreq.mono
    intro n hn
    have hpos : 0 < BalancedCF.coeff (BalancedCF.actualData beta hb) n :=
      hK.trans hn
    have hh : 1 / BalancedCF.coeff (BalancedCF.actualData beta hb) n ≤ 1 / K := by
      exact (div_le_div_iff₀ hpos hK).mpr (by linarith)
    have hi := BalancedCF.actual_perron_identity beta hb n
    rw [← hi] at hh
    simpa only [u, v, abs_sub_comm, mul_comm] using hh
  have hPR : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hP'R : (0 : ℝ) < P' := Nat.cast_pos.mpr hP'
  have hprod := mul_pos hPR hP'R
  apply ofReal_one_add_le_of_forall_lt _ (div_pos hK hprod)
  intro R hR hRB
  apply colored_cofinal_lower_bound P P' hP hP' theta x R (1 / K) hirr htheta hR
    zero one hz ho u v hv he hgood
  have hh := (lt_div_iff₀ hprod).mp hRB
  rw [mul_one_div]
  exact (div_lt_div_iff₀ hK hR).mpr (by nlinarith)

/-- Unconditional elementary product-period lower bound, for every fixed
irrational mechanical code with arbitrary periodic colour functions. -/
lemma colored_two_over_product_lower_bound {A : Type*} (P P' : ℕ)
    (hP : 0 < P) (hP' : 0 < P') (theta x : ℝ)
    (hirr : Irrational theta) (htheta : theta < 1)
    (zero one : ℤ → A) (hz : Function.Periodic zero (P : ℤ))
    (ho : Function.Periodic one (P' : ℤ)) :
    ENNReal.ofReal (1 + 2 / ((P : ℝ) * (P' : ℝ))) ≤
      asymptoticExponent (color theta x zero one) := by
  have hb := transformedSlope_irrational P P' hP.ne' hP'.ne' theta hirr
  exact colored_cf_coefficient_lower_bound P P' hP hP' theta x 2 hirr htheta (by norm_num)
    zero one hz ho hb (BalancedCF.frequently_coeff_gt_two _)

/-- A small coloured exponent forces an eventual all-one CF tail of the
transformed slope. This avoids an assumed Markov spectrum theorem. -/
lemma eventually_one_of_colored_exponent_lt {A : Type*} (P P' : ℕ)
    (hP : 0 < P) (hP' : 0 < P') (theta x : ℝ)
    (hirr : Irrational theta) (htheta : theta < 1)
    (zero one : ℤ → A) (hz : Function.Periodic zero (P : ℤ))
    (ho : Function.Periodic one (P' : ℤ))
    (hE : asymptoticExponent (color theta x zero one) <
      ENNReal.ofReal (1 + ((11 : ℝ) / 4) / ((P : ℝ) * (P' : ℝ)))) :
    ∃ N : ℕ, ∀ n, N ≤ n → BalancedCF.digit (transformedSlope P P' theta) n = 1 := by
  have hb := transformedSlope_irrational P P' hP.ne' hP'.ne' theta hirr
  have hevent : ∀ᶠ n in atTop, BalancedCF.coeff
      (BalancedCF.actualData (transformedSlope P P' theta) hb) n ≤ (11 : ℝ) / 4 := by
    by_contra hno
    have hfreq : ∃ᶠ n in atTop, (11 : ℝ) / 4 < BalancedCF.coeff
        (BalancedCF.actualData (transformedSlope P P' theta) hb) n := by
      simpa only [not_le] using (not_eventually.mp hno)
    have hlow := colored_cf_coefficient_lower_bound P P' hP hP' theta x ((11 : ℝ) / 4)
      hirr htheta (by norm_num) zero one hz ho hb hfreq
    exact (not_lt_of_ge hlow) hE
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  have hone := BalancedCF.actual_eventually_one_of_coeff_bound
    (transformedSlope P P' theta) hb N hN
  refine ⟨N + 5, ?_⟩
  intro n hn
  have hh := hone (n - 2) (by omega)
  simpa only [show n - 2 + 2 = n by omega] using hh

end BalancedReturn


/-! Own bounded-tail uniqueness argument. An ingredient, not a root proof. -/
namespace BalancedCF
open Set

lemma one_tail_eq_goldenRatio (g : ℕ → ℝ)
    (hg : ∀ n, 1 < g n ∧ g n < 2)
    (hrec : ∀ n, g n = 1 + 1 / g (n + 1)) :
    ∀ n, g n = Real.goldenRatio := by
  let s := Set.range g
  let m := sInf s
  let M := sSup s
  have hne : s.Nonempty := ⟨g 0, ⟨0, rfl⟩⟩
  have hbelow : BddBelow s := ⟨1, by rintro _ ⟨n, rfl⟩; exact (hg n).1.le⟩
  have habove : BddAbove s := ⟨2, by rintro _ ⟨n, rfl⟩; exact (hg n).2.le⟩
  have hmn : ∀ n, m ≤ g n := fun n => csInf_le hbelow ⟨n, rfl⟩
  have hnM : ∀ n, g n ≤ M := fun n => le_csSup habove ⟨n, rfl⟩
  have hm1 : 1 ≤ m := le_csInf hne (by rintro _ ⟨n, rfl⟩; exact (hg n).1.le)
  have hmpos : 0 < m := by linarith
  have hMpos : 0 < M := by linarith [(hg 0).1, hnM 0]
  have hmlow : 1 + 1 / M ≤ m := by
    apply le_csInf hne
    rintro _ ⟨n, rfl⟩
    rw [hrec n]
    have hh := one_div_le_one_div_of_le (by linarith [(hg (n + 1)).1]) (hnM (n + 1))
    linarith
  have hMup : M ≤ 1 + 1 / m := by
    apply csSup_le hne
    rintro _ ⟨n, rfl⟩
    rw [hrec n]
    have hh := one_div_le_one_div_of_le hmpos (hmn (n + 1))
    linarith
  have hmlow' : 1 ≤ (m - 1) * M := by
    apply (div_le_iff₀ hMpos).mp
    linarith
  have hMup' : (M - 1) * m ≤ 1 := by
    apply (le_div_iff₀ hmpos).mp
    linarith
  have hMm : M ≤ m := by nlinarith
  have heq : ∀ n, g n = m := by intro n; linarith [hmn n, hnM n]
  have hfix : m = 1 + 1 / m := by simpa only [heq] using hrec 0
  have hsq : m ^ 2 = m + 1 := by
    have hh := congrArg (fun z : ℝ => z * m) hfix
    field_simp [hmpos.ne'] at hh
    nlinarith
  have hf : (m - Real.goldenRatio) * (m + Real.goldenRatio - 1) = 0 := by
    nlinarith [Real.goldenRatio_sq]
  have hmphi : m = Real.goldenRatio := by
    rcases mul_eq_zero.mp hf with h | h
    · linarith
    · linarith [Real.one_lt_goldenRatio]
  intro n
  rw [heq, hmphi]

end BalancedCF

namespace BalancedCF

lemma actual_tail_eq_goldenRatio_of_ones (beta : ℝ) (hb : Irrational beta) (N : ℕ)
    (hones : ∀ n, N ≤ n → digit beta n = 1) :
    tail beta (N + 1) = Real.goldenRatio := by
  let g : ℕ → ℝ := fun n => tail beta (N + n + 1)
  have hg : ∀ n, 1 < g n ∧ g n < 2 := by
    intro n
    refine ⟨tail_succ_gt_one beta hb (N + n), ?_⟩
    have hh := tail_lt_digit_add_one beta (N + n)
    rw [hones _ (by omega)] at hh
    norm_num only [Nat.cast_one] at hh
    exact hh
  have hrec : ∀ n, g n = 1 + 1 / g (n + 1) := by
    intro n
    have hh := positive_tail_recurrence beta hb (N + n)
    rw [hones _ (by omega)] at hh
    simpa only [g, Nat.cast_one, Nat.add_assoc] using hh
  simpa only [g, Nat.add_zero] using one_tail_eq_goldenRatio g hg hrec 0

def GoldenEquivalent (beta : ℝ) : Prop :=
  ∃ a b c d : ℤ, (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
    (c : ℝ) * Real.goldenRatio + d ≠ 0 ∧
    beta = ((a : ℝ) * Real.goldenRatio + b) / ((c : ℝ) * Real.goldenRatio + d)

lemma goldenEquivalent_of_eventually_ones (beta : ℝ) (hb : Irrational beta)
    (hones : ∃ N : ℕ, ∀ n, N ≤ n → digit beta n = 1) : GoldenEquivalent beta := by
  obtain ⟨N, hN⟩ := hones
  have htail := actual_tail_eq_goldenRatio_of_ones beta hb N hN
  have hv := conv_value_identity beta hb N
  rw [htail] at hv
  refine ⟨(conv beta N).p, (conv beta N).pp, (conv beta N).q, (conv beta N).qp,
    ?_, ?_, ?_⟩
  · rw [conv_determinant]
    exact neg_one_pow_eq_or ℤ (N + 1)
  · simp only [Int.cast_natCast]
    apply ne_of_gt
    have hq : (0 : ℝ) < (conv beta N).q := Nat.cast_pos.mpr (conv_q_pos beta hb N)
    have hqp : (0 : ℝ) ≤ (conv beta N).qp := Nat.cast_nonneg _
    have hh := mul_pos hq Real.goldenRatio_pos
    linarith
  · simp only [Int.cast_natCast]
    have hq : (0 : ℝ) < (conv beta N).q := Nat.cast_pos.mpr (conv_q_pos beta hb N)
    have hqp : (0 : ℝ) ≤ (conv beta N).qp := Nat.cast_nonneg _
    have hden : (0 : ℝ) < (conv beta N).q * Real.goldenRatio + (conv beta N).qp := by
      have hh := mul_pos hq Real.goldenRatio_pos
      linarith
    exact (eq_div_iff hden.ne').mpr hv

end BalancedCF

namespace BalancedReturn
open scoped ENNReal

lemma golden_cover_of_colored_exponent_lt {A : Type*} (P P' : ℕ)
    (hP : 0 < P) (hP' : 0 < P') (theta x : ℝ)
    (hirr : Irrational theta) (htheta : theta < 1)
    (zero one : ℤ → A) (hz : Function.Periodic zero (P : ℤ))
    (ho : Function.Periodic one (P' : ℤ))
    (hE : asymptoticExponent (color theta x zero one) <
      ENNReal.ofReal (1 + ((11 : ℝ) / 4) / ((P : ℝ) * (P' : ℝ)))) :
    BalancedCF.GoldenEquivalent (transformedSlope P P' theta) := by
  have hb := transformedSlope_irrational P P' hP.ne' hP'.ne' theta hirr
  exact BalancedCF.goldenEquivalent_of_eventually_ones _ hb
    (eventually_one_of_colored_exponent_lt P P' hP hP' theta x hirr htheta zero one hz ho hE)

end BalancedReturn



namespace BalancedFib

def crossQ (a b c d : ℤ) : ℤ := a * c + b * c - b * d

lemma crossQ_odd_of_even_wedge (a b c d : ℤ)
    (hr : Odd a ∨ Odd b) (hs : Odd c ∨ Odd d)
    (hw : 2 ∣ a * d - b * c) : Odd (crossQ a b c d) := by
  simp only [Int.odd_iff] at hr hs ⊢
  have hw0 := Int.emod_eq_zero_of_dvd hw
  have ha0 : 0 ≤ a % 2 := Int.emod_nonneg a (by decide)
  have hb0 : 0 ≤ b % 2 := Int.emod_nonneg b (by decide)
  have hc0 : 0 ≤ c % 2 := Int.emod_nonneg c (by decide)
  have hd0 : 0 ≤ d % 2 := Int.emod_nonneg d (by decide)
  have ha2 : a % 2 < 2 := Int.emod_lt_of_pos a (by decide)
  have hb2 : b % 2 < 2 := Int.emod_lt_of_pos b (by decide)
  have hc2 : c % 2 < 2 := Int.emod_lt_of_pos c (by decide)
  have hd2 : d % 2 < 2 := Int.emod_lt_of_pos d (by decide)
  interval_cases ha : a % 2 <;> interval_cases hb : b % 2 <;>
    interval_cases hc : c % 2 <;> interval_cases hd : d % 2
  all_goals try omega
  all_goals try norm_num [Int.sub_emod, Int.mul_emod, ha, hb, hc, hd] at hw0
  all_goals norm_num [crossQ, Int.sub_emod, Int.add_emod, Int.mul_emod, ha, hb, hc, hd]

lemma rowStep_primitive (a b : ℤ) (h : Odd a ∨ Odd b) : Odd b ∨ Odd (a + b) := by
  rcases h with ha | hb
  · by_cases hb : Odd b
    · exact Or.inl hb
    · exact Or.inr (ha.add_even (Int.not_odd_iff_even.mp hb))
  · exact Or.inl hb

lemma rowIter_primitive (a b : ℤ) (h : Odd a ∨ Odd b) (n : ℕ) :
    Odd (rowIter a b n).1 ∨ Odd (rowIter a b n).2 := by
  induction n with
  | zero => exact h
  | succ n ih => exact rowStep_primitive _ _ ih

lemma rowIter_add (a b : ℤ) (m n : ℕ) :
    rowIter a b (m + n) = rowIter (rowIter a b m).1 (rowIter a b m).2 n := by
  induction n with
  | zero => simp only [Nat.add_zero, rowIter, Prod.mk.eta]
  | succ n ih => rw [show m + (n + 1) = (m + n) + 1 by omega, rowIter, ih, rowIter]

lemma wedge_rowIter_cross (a b c d : ℤ) (n : ℕ) :
    wedge a b (rowIter c d n) = (Nat.fib n : ℤ) * crossQ a b c d +
      (Nat.fib (n + 1) : ℤ) * wedge a b (c, d) := by
  rw [rowIter_eq_fibRow]
  simp only [wedge, fibRow, crossQ]
  ring

lemma lift_wedge_dyadic (a b c d : ℤ) (hr : Odd a ∨ Odd b) (hs : Odd c ∨ Odd d)
    (r : ℕ) (hw : (2 : ℤ) ^ (r + 3) ∣ wedge a b (c, d)) :
    (2 : ℤ) ^ (r + 4) ∣ wedge a b (c, d) ∨
      (2 : ℤ) ^ (r + 4) ∣ wedge a b (rowIter c d (3 * 2 ^ (r + 1))) := by
  obtain ⟨w, hw⟩ := hw
  by_cases heven : Even w
  · left
    obtain ⟨z, hz⟩ := heven
    refine ⟨z, ?_⟩
    rw [hw, hz, show r + 4 = (r + 3) + 1 by omega, pow_succ]
    ring
  · right
    have hwodd : Odd w := Int.not_even_iff_odd.mp heven
    have htwo : (2 : ℤ) ∣ wedge a b (c, d) := by
      rw [hw]
      exact dvd_mul_of_dvd_left (show (2 : ℤ) ^ 1 ∣ 2 ^ (r + 3) from
        pow_dvd_pow 2 (by omega)) _
    have hB := crossQ_odd_of_even_wedge a b c d hr hs htwo
    obtain ⟨u, hu, hfu⟩ := fib_three_two_pow_odd_factor r
    have hfuZ : (Nat.fib (3 * 2 ^ (r + 1)) : ℤ) = (2 : ℤ) ^ (r + 3) * (u : ℤ) := by
      exact_mod_cast hfu
    have h2nat : 2 ∣ Nat.fib (3 * 2 ^ (r + 1)) := by
      rw [hfu]
      exact dvd_mul_of_dvd_left (show 2 ^ 1 ∣ 2 ^ (r + 3) from pow_dvd_pow 2 (by omega)) _
    have hnext : Odd (Nat.fib (3 * 2 ^ (r + 1) + 1) : ℤ) := by
      exact_mod_cast next_odd_of_two_dvd h2nat
    have huZ : Odd (u : ℤ) := by exact_mod_cast hu
    have hsum : Even ((u : ℤ) * crossQ a b c d +
        (Nat.fib (3 * 2 ^ (r + 1) + 1) : ℤ) * w) :=
      (huZ.mul hB).add_odd (hnext.mul hwodd)
    obtain ⟨z, hz⟩ := hsum
    refine ⟨z, ?_⟩
    rw [wedge_rowIter_cross, hfuZ, hw]
    rw [show r + 4 = (r + 3) + 1 by omega, pow_succ]
    calc
      _ = (2 : ℤ) ^ (r + 3) * ((u : ℤ) * crossQ a b c d +
          (Nat.fib (3 * 2 ^ (r + 1) + 1) : ℤ) * w) := by ring
      _ = _ := by rw [hz]; ring

end BalancedFib

namespace BalancedFib

def representative (s : Bool) : ℤ × ℤ := if s then (1, -2) else (0, 1)

lemma representative_primitive (s : Bool) :
    Odd (representative s).1 ∨ Odd (representative s).2 := by
  cases s <;> norm_num [representative]

set_option maxRecDepth 4096 in
lemma base_eight : ∀ a b : Fin 8, Odd a.val ∨ Odd b.val →
    ∃ s : Bool, ∃ n : Fin 6, (8 : ℤ) ∣ wedge (a.val : ℤ) (b.val : ℤ)
      (rowIter (representative s).1 (representative s).2 n.val) := by decide

lemma wedge_emod_dvd_iff (M a b c d : ℤ) :
    M ∣ wedge a b (c, d) ↔ M ∣ wedge (a % M) (b % M) (c, d) := by
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
  simp only [wedge, Int.sub_emod, Int.mul_emod, Int.emod_emod]

lemma orbit_cover_eight (a b : ℤ) (h : Odd a ∨ Odd b) :
    ∃ s : Bool, ∃ n : ℕ, (8 : ℤ) ∣ wedge a b
      (rowIter (representative s).1 (representative s).2 n) := by
  let ai : Fin 8 := ⟨(a % 8).toNat, by
    have h0 := Int.emod_nonneg a (by decide : (8 : ℤ) ≠ 0)
    have h8 := Int.emod_lt_of_pos a (by decide : (0 : ℤ) < 8)
    omega⟩
  let bi : Fin 8 := ⟨(b % 8).toNat, by
    have h0 := Int.emod_nonneg b (by decide : (8 : ℤ) ≠ 0)
    have h8 := Int.emod_lt_of_pos b (by decide : (0 : ℤ) < 8)
    omega⟩
  have hai : (ai.val : ℤ) = a % 8 := Int.toNat_of_nonneg (Int.emod_nonneg a (by decide))
  have hbi : (bi.val : ℤ) = b % 8 := Int.toNat_of_nonneg (Int.emod_nonneg b (by decide))
  have hres : Odd (ai.val : ℤ) ∨ Odd (bi.val : ℤ) := by
    rw [hai, hbi]
    simpa only [Int.odd_iff, Int.emod_emod_of_dvd _ (by decide : (2 : ℤ) ∣ 8)] using h
  have hresNat : Odd ai.val ∨ Odd bi.val := by exact_mod_cast hres
  obtain ⟨s, n, hn⟩ := base_eight ai bi hresNat
  refine ⟨s, n.val, ?_⟩
  have hh := hn
  rw [hai, hbi] at hh
  exact (wedge_emod_dvd_iff 8 a b _ _).mpr hh

/-- Uniform complete covering by the two explicit Fibonacci row orbits.
Only the base mod8 is finite computation; the induction covers all levels. -/
lemma two_orbit_cover_dyadic (a b : ℤ) (h : Odd a ∨ Odd b) (r : ℕ) :
    ∃ s : Bool, ∃ n : ℕ, (2 : ℤ) ^ (r + 3) ∣ wedge a b
      (rowIter (representative s).1 (representative s).2 n) := by
  induction r with
  | zero => simpa only [zero_add, show (2 : ℤ) ^ 3 = 8 by norm_num]
      using orbit_cover_eight a b h
  | succ r ih =>
    obtain ⟨s, n, hn⟩ := ih
    have hv := rowIter_primitive (representative s).1 (representative s).2
      (representative_primitive s) n
    obtain h0 | h1 := lift_wedge_dyadic a b (rowIter (representative s).1 (representative s).2 n).1
      (rowIter (representative s).1 (representative s).2 n).2 h hv r hn
    · exact ⟨s, n, h0⟩
    · refine ⟨s, n + 3 * 2 ^ (r + 1), ?_⟩
      rw [rowIter_add]
      exact h1

end BalancedFib

namespace BalancedFib

lemma kernel_transfer_dyadic (a b c d x y : ℤ) (k : ℕ) (h : Odd a ∨ Odd b)
    (hw : (2 : ℤ) ^ k ∣ wedge a b (c, d))
    (hform : (2 : ℤ) ^ k ∣ a * x + b * y) :
    (2 : ℤ) ^ k ∣ c * x + d * y := by
  rcases h with ha | hb
  · have hc : IsCoprime ((2 : ℤ) ^ k) a := (Int.isCoprime_two_left.mpr ha).pow_left
    apply hc.dvd_of_dvd_mul_left
    have hd := dvd_add (dvd_mul_of_dvd_right hform c) (dvd_mul_of_dvd_left hw y)
    have he : a * (c * x + d * y) = c * (a * x + b * y) + wedge a b (c, d) * y := by
      unfold wedge
      ring
    rw [he]
    exact hd
  · have hc : IsCoprime ((2 : ℤ) ^ k) b := (Int.isCoprime_two_left.mpr hb).pow_left
    apply hc.dvd_of_dvd_mul_left
    have hd := dvd_sub (dvd_mul_of_dvd_right hform d) (dvd_mul_of_dvd_left hw x)
    have he : b * (c * x + d * y) = d * (a * x + b * y) - wedge a b (c, d) * x := by
      unfold wedge
      ring
    rw [he]
    exact hd

lemma kernel_eq_of_wedge_dyadic (a b c d x y : ℤ) (k : ℕ)
    (hr : Odd a ∨ Odd b) (hs : Odd c ∨ Odd d)
    (hw : (2 : ℤ) ^ k ∣ wedge a b (c, d)) :
    ((2 : ℤ) ^ k ∣ a * x + b * y ↔ (2 : ℤ) ^ k ∣ c * x + d * y) := by
  refine ⟨kernel_transfer_dyadic a b c d x y k hr hw, ?_⟩
  apply kernel_transfer_dyadic c d a b x y k hs
  have he : wedge c d (a, b) = -wedge a b (c, d) := by unfold wedge; ring
  rw [he]
  exact dvd_neg.mpr hw

/-- Every primitive dyadic congruence kernel has one of the two explicit
Fibonacci representatives, after an integer Fibonacci basis change. -/
lemma two_kernel_cover_dyadic (a b : ℤ) (h : Odd a ∨ Odd b) (r : ℕ) :
    ∃ s : Bool, ∃ n : ℕ, ∀ x y : ℤ,
      ((2 : ℤ) ^ (r + 3) ∣ a * x + b * y ↔
        (2 : ℤ) ^ (r + 3) ∣ (rowIter (representative s).1 (representative s).2 n).1 * x +
          (rowIter (representative s).1 (representative s).2 n).2 * y) := by
  obtain ⟨s, n, hn⟩ := two_orbit_cover_dyadic a b h r
  have hv := rowIter_primitive _ _ (representative_primitive s) n
  exact ⟨s, n, fun x y => kernel_eq_of_wedge_dyadic a b _ _ x y (r + 3) h hv hn⟩

end BalancedFib

namespace BalancedFib

set_option maxRecDepth 4096 in
lemma base_four : ∀ a b : Fin 4, Odd a.val ∨ Odd b.val →
    ∃ n : Fin 6, (4 : ℤ) ∣ wedge (a.val : ℤ) (b.val : ℤ) (rowIter 0 1 n.val) := by decide

lemma orbit_cover_four (a b : ℤ) (h : Odd a ∨ Odd b) :
    ∃ n : ℕ, (4 : ℤ) ∣ wedge a b (rowIter 0 1 n) := by
  let ai : Fin 4 := ⟨(a % 4).toNat, by
    have h0 := Int.emod_nonneg a (by decide : (4 : ℤ) ≠ 0)
    have h4 := Int.emod_lt_of_pos a (by decide : (0 : ℤ) < 4)
    omega⟩
  let bi : Fin 4 := ⟨(b % 4).toNat, by
    have h0 := Int.emod_nonneg b (by decide : (4 : ℤ) ≠ 0)
    have h4 := Int.emod_lt_of_pos b (by decide : (0 : ℤ) < 4)
    omega⟩
  have hai : (ai.val : ℤ) = a % 4 := Int.toNat_of_nonneg (Int.emod_nonneg a (by decide))
  have hbi : (bi.val : ℤ) = b % 4 := Int.toNat_of_nonneg (Int.emod_nonneg b (by decide))
  have hres : Odd (ai.val : ℤ) ∨ Odd (bi.val : ℤ) := by
    rw [hai, hbi]
    simpa only [Int.odd_iff, Int.emod_emod_of_dvd _ (by decide : (2 : ℤ) ∣ 4)] using h
  have hresNat : Odd ai.val ∨ Odd bi.val := by exact_mod_cast hres
  obtain ⟨n, hn⟩ := base_four ai bi hresNat
  refine ⟨n.val, ?_⟩
  rw [hai, hbi] at hn
  exact (wedge_emod_dvd_iff 4 a b _ _).mpr hn

lemma two_kernel_cover_even_power (a b : ℤ) (h : Odd a ∨ Odd b) (s : ℕ) (hs : 0 < s) :
    ∃ t : Bool, ∃ n : ℕ, (s = 1 → t = false) ∧ ∀ x y : ℤ,
      ((4 : ℤ) ^ s ∣ a * x + b * y ↔
        (4 : ℤ) ^ s ∣ (rowIter (representative t).1 (representative t).2 n).1 * x +
          (rowIter (representative t).1 (representative t).2 n).2 * y) := by
  by_cases hs1 : s = 1
  · subst s
    obtain ⟨n, hn⟩ := orbit_cover_four a b h
    refine ⟨false, n, fun _ => rfl, ?_⟩
    intro x y
    have hv := rowIter_primitive 0 1 (by norm_num) n
    have hh := kernel_eq_of_wedge_dyadic a b (rowIter 0 1 n).1 (rowIter 0 1 n).2
      x y 2 h hv (by simpa using hn)
    simpa only [pow_one, representative, Bool.false_eq_true, if_false,
      show (2 : ℤ) ^ 2 = 4 by norm_num] using hh
  · have hs2 : 2 ≤ s := by omega
    obtain ⟨t, n, hn⟩ := two_kernel_cover_dyadic a b h (2 * s - 3)
    have hp : (2 : ℤ) ^ (2 * s - 3 + 3) = (4 : ℤ) ^ s := by
      rw [show 2 * s - 3 + 3 = 2 * s by omega, pow_mul]
      norm_num
    exact ⟨t, n, fun hfalse => (hs1 hfalse).elim, fun x y => by simpa only [hp] using hn x y⟩

end BalancedFib

namespace BalancedFib

noncomputable def evalGolden (p : ℤ × ℤ) : ℝ := (p.1 : ℝ) + (p.2 : ℝ) * Real.goldenRatio

lemma evalGolden_step (p : ℤ × ℤ) :
    evalGolden (rowStep p) = Real.goldenRatio * evalGolden p := by
  simp only [evalGolden, rowStep, Int.cast_add]
  calc
    _ = (p.1 : ℝ) * Real.goldenRatio + (p.2 : ℝ) * (Real.goldenRatio + 1) := by ring
    _ = _ := by rw [← Real.goldenRatio_sq]; ring

lemma evalGolden_iter (a b : ℤ) (n : ℕ) :
    evalGolden (rowIter a b n) = Real.goldenRatio ^ n * evalGolden (a, b) := by
  induction n with
  | zero => simp only [rowIter, pow_zero, one_mul]
  | succ n ih => rw [rowIter, evalGolden_step, ih, pow_succ]; ring

lemma rowIter_dot_symmetric (a b x y : ℤ) (n : ℕ) :
    (rowIter a b n).1 * x + (rowIter a b n).2 * y =
      a * (rowIter x y n).1 + b * (rowIter x y n).2 := by
  rw [rowIter_eq_fibRow, rowIter_eq_fibRow]
  simp only [fibRow]
  ring

lemma rowIter_surjective (n : ℕ) :
    Function.Surjective (fun p : ℤ × ℤ => rowIter p.1 p.2 n) := by
  induction n with
  | zero => intro p; exact ⟨p, Prod.mk.eta⟩
  | succ n ih =>
    intro p
    obtain ⟨u, hu⟩ := ih (p.2 - p.1, p.1)
    refine ⟨u, ?_⟩
    change rowStep (rowIter u.1 u.2 n) = p
    change rowIter u.1 u.2 n = (p.2 - p.1, p.1) at hu
    rw [hu]
    apply Prod.ext <;> simp only [rowStep] <;> ring

def kernelSet (N a b : ℤ) : Set ℝ :=
  {z | ∃ x y : ℤ, N ∣ a * x + b * y ∧ z = evalGolden (x, y)}

def latticeZero (N : ℤ) : Set ℝ :=
  {z | ∃ x y : ℤ, z = (x : ℝ) + (N : ℝ) * (y : ℝ) * Real.goldenRatio}

def latticeOne (N : ℤ) : Set ℝ :=
  {z | ∃ x y : ℤ, z = (N : ℝ) * (x : ℝ) + (Real.goldenRatio + 2) * (y : ℝ)}

def representativeLattice (N : ℤ) (t : Bool) : Set ℝ :=
  if t then latticeOne N else latticeZero N

lemma kernelSet_zero (N : ℤ) : kernelSet N 0 1 = latticeZero N := by
  ext z
  constructor
  · rintro ⟨x, y, hxy, hz⟩
    simp only [zero_mul, one_mul, zero_add] at hxy
    obtain ⟨v, hv⟩ := hxy
    refine ⟨x, v, ?_⟩
    rw [hz, hv]
    simp only [evalGolden, Int.cast_mul]
  · rintro ⟨x, y, hz⟩
    refine ⟨x, N * y, ?_, ?_⟩
    · simp only [zero_mul, one_mul, zero_add]
      exact dvd_mul_right _ _
    · rw [hz]
      simp only [evalGolden, Int.cast_mul]

lemma kernelSet_one (N : ℤ) : kernelSet N 1 (-2) = latticeOne N := by
  ext z
  constructor
  · rintro ⟨x, y, hxy, hz⟩
    obtain ⟨v, hv⟩ := hxy
    have hx : x = N * v + 2 * y := by linarith
    refine ⟨v, y, ?_⟩
    rw [hz, hx]
    simp only [evalGolden, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    ring
  · rintro ⟨x, y, hz⟩
    refine ⟨N * x + 2 * y, y, ?_, ?_⟩
    · have he : 1 * (N * x + 2 * y) + -2 * y = N * x := by ring
      rw [he]
      exact dvd_mul_right _ _
    · rw [hz]
      simp only [evalGolden, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      ring

lemma kernelSet_representative (N : ℤ) (t : Bool) :
    kernelSet N (representative t).1 (representative t).2 = representativeLattice N t := by
  cases t
  · exact kernelSet_zero N
  · exact kernelSet_one N

lemma kernelSet_iter_iff (N a b : ℤ) (n : ℕ) (z : ℝ) :
    z ∈ kernelSet N (rowIter a b n).1 (rowIter a b n).2 ↔
      Real.goldenRatio ^ n * z ∈ kernelSet N a b := by
  constructor
  · rintro ⟨x, y, hxy, hz⟩
    refine ⟨(rowIter x y n).1, (rowIter x y n).2, ?_, ?_⟩
    · rwa [← rowIter_dot_symmetric]
    · rw [hz, ← evalGolden_iter]
  · rintro ⟨x, y, hxy, hz⟩
    obtain ⟨p, hp⟩ := rowIter_surjective n (x, y)
    change rowIter p.1 p.2 n = (x, y) at hp
    refine ⟨p.1, p.2, ?_, ?_⟩
    · rw [rowIter_dot_symmetric, hp]
      exact hxy
    · have he : evalGolden (x, y) = Real.goldenRatio ^ n * evalGolden p := by
        rw [← hp, evalGolden_iter]
      rw [he] at hz
      exact mul_left_cancel₀ (pow_ne_zero n Real.goldenRatio_ne_zero) hz

/-- Explicit real-lattice form of the uniform dyadic kernel classification. -/
lemma golden_lattice_two_forms (a b : ℤ) (h : Odd a ∨ Odd b) (s : ℕ) (hs : 0 < s) :
    ∃ t : Bool, ∃ n : ℕ, (s = 1 → t = false) ∧ ∀ z : ℝ,
      (z ∈ kernelSet ((4 : ℤ) ^ s) a b ↔
        Real.goldenRatio ^ n * z ∈ representativeLattice ((4 : ℤ) ^ s) t) := by
  obtain ⟨t, n, hsmall, hn⟩ := two_kernel_cover_even_power a b h s hs
  have heq : kernelSet ((4 : ℤ) ^ s) a b =
      kernelSet ((4 : ℤ) ^ s) (rowIter (representative t).1 (representative t).2 n).1
        (rowIter (representative t).1 (representative t).2 n).2 := by
    ext z
    constructor
    · rintro ⟨x, y, hxy, hz⟩
      exact ⟨x, y, (hn x y).mp hxy, hz⟩
    · rintro ⟨x, y, hxy, hz⟩
      exact ⟨x, y, (hn x y).mpr hxy, hz⟩
  refine ⟨t, n, hsmall, ?_⟩
  intro z
  rw [heq, kernelSet_iter_iff, kernelSet_representative]

end BalancedFib

namespace BalancedFib

noncomputable def evalConj (p : ℤ × ℤ) : ℝ := (p.1 : ℝ) + (p.2 : ℝ) * Real.goldenConj

lemma evalConj_step (p : ℤ × ℤ) : evalConj (rowStep p) = Real.goldenConj * evalConj p := by
  simp only [evalConj, rowStep, Int.cast_add]
  calc
    _ = (p.1 : ℝ) * Real.goldenConj + (p.2 : ℝ) * (Real.goldenConj + 1) := by ring
    _ = _ := by rw [← Real.goldenConj_sq]; ring

lemma evalConj_iter (a b : ℤ) (n : ℕ) :
    evalConj (rowIter a b n) = Real.goldenConj ^ n * evalConj (a, b) := by
  induction n with
  | zero => simp only [rowIter, pow_zero, one_mul]
  | succ n ih => rw [rowIter, evalConj_step, ih, pow_succ]; ring

lemma golden_rectangle_empty (a b : ℤ)
    (hx : 0 < evalGolden (a, b)) (hx1 : evalGolden (a, b) < 1)
    (hy : |evalConj (a, b)| < Real.goldenRatio) : False := by
  have hphi := Real.one_lt_goldenRatio
  have hphi2 := Real.goldenRatio_lt_two
  have hconj := Real.goldenRatio_add_goldenConj
  have hylo := (abs_lt.mp hy).1
  have hyhi := (abs_lt.mp hy).2
  simp only [evalGolden, evalConj] at hx hx1 hylo hyhi
  rw [← Real.one_sub_goldenConj] at hylo hyhi
  have hb0 : 0 ≤ b := by
    by_contra hno
    have hb : (b : ℝ) + 1 ≤ 0 := by
      have hh : b ≤ -1 := by omega
      have hhR : (b : ℝ) ≤ -1 := by exact_mod_cast hh
      linarith
    have hh := mul_nonpos_of_nonpos_of_nonneg hb
      (show 0 ≤ 2 * Real.goldenRatio - 1 by linarith)
    nlinarith
  have hb1 : b ≤ 1 := by
    by_contra hno
    have hb : 0 ≤ (b : ℝ) - 2 := by
      have hh : 2 ≤ b := by omega
      have hhR : (2 : ℝ) ≤ b := by exact_mod_cast hh
      linarith
    have hh := mul_nonneg hb (show 0 ≤ 2 * Real.goldenRatio - 1 by linarith)
    nlinarith
  have hbcase : b = 0 ∨ b = 1 := by omega
  rcases hbcase with rfl | rfl
  · norm_num at hx hx1
    have ha0 : 0 < a := by exact_mod_cast hx
    have ha1 : a < 1 := by exact_mod_cast hx1
    omega
  · norm_num at hx hx1 hylo hyhi
    have ha0 : (-2 : ℝ) < a := by linarith
    have ha1 : (a : ℝ) < 0 := by linarith
    have hza0 : (-2 : ℤ) < a := by exact_mod_cast ha0
    have hza1 : a < 0 := by exact_mod_cast ha1
    have ha : a = -1 := by omega
    rw [ha] at hylo
    norm_num at hylo

lemma abs_goldenConj_pow (n : ℕ) : |Real.goldenConj ^ n| = 1 / Real.goldenRatio ^ n := by
  rw [abs_pow, abs_of_neg Real.goldenConj_neg, ← Real.inv_goldenRatio,
    inv_pow, one_div]

lemma scaled_golden_rectangle_empty (a b : ℤ) (n : ℕ)
    (hx : 0 < evalGolden (a, b)) (hx1 : evalGolden (a, b) < Real.goldenRatio ^ n)
    (hy : |evalConj (a, b)| < Real.goldenRatio / Real.goldenRatio ^ n) : False := by
  obtain ⟨p, hp⟩ := rowIter_surjective n (a, b)
  change rowIter p.1 p.2 n = (a, b) at hp
  have hx' : evalGolden (a, b) = Real.goldenRatio ^ n * evalGolden p := by
    rw [← hp, evalGolden_iter]
  have hy' : evalConj (a, b) = Real.goldenConj ^ n * evalConj p := by
    rw [← hp, evalConj_iter]
  have hpow : 0 < Real.goldenRatio ^ n := pow_pos Real.goldenRatio_pos _
  have hp0 : 0 < evalGolden p := by rw [hx'] at hx; exact pos_of_mul_pos_right hx hpow.le
  have hp1 : evalGolden p < 1 := by
    rw [hx'] at hx1
    exact (mul_lt_iff_lt_one_right hpow).mp hx1
  have hpconj : |evalConj p| < Real.goldenRatio := by
    rw [hy', abs_mul, abs_goldenConj_pow, one_div_mul_eq_div] at hy
    exact (div_lt_div_iff_of_pos_right hpow).mp hy
  exact golden_rectangle_empty p.1 p.2 hp0 hp1 hpconj

/-- Exact minimum in a golden-lattice strip. The word/formula bridge is
still required before this can give the Fibonacci threshold. -/
lemma golden_strip_minimum (n : ℕ) (W : ℝ)
    (hlo : 1 / Real.goldenRatio ^ n < W)
    (hhi : W ≤ Real.goldenRatio / Real.goldenRatio ^ n) :
    (∃ a b : ℤ, evalGolden (a, b) = Real.goldenRatio ^ n ∧ |evalConj (a, b)| < W) ∧
      ∀ a b : ℤ, 0 < evalGolden (a, b) → |evalConj (a, b)| < W →
        Real.goldenRatio ^ n ≤ evalGolden (a, b) := by
  constructor
  · refine ⟨(rowIter 1 0 n).1, (rowIter 1 0 n).2, ?_, ?_⟩
    · simpa only [evalGolden_iter, evalGolden, Int.cast_one, Int.cast_zero, zero_mul,
        add_zero, mul_one] using evalGolden_iter 1 0 n
    · change |evalConj (rowIter 1 0 n)| < W
      rw [evalConj_iter]
      simpa only [evalConj, Int.cast_one, Int.cast_zero, zero_mul,
        add_zero, mul_one, abs_goldenConj_pow] using hlo
  · intro a b hx hy
    by_contra hno
    exact scaled_golden_rectangle_empty a b n hx (lt_of_not_ge hno) (hy.trans_le hhi)

end BalancedFib




namespace BalancedReturn
open Real

lemma goldenRatio_pow_succ_irrational (n : ℕ) : Irrational (Real.goldenRatio ^ (n + 1)) := by
  rw [← Real.goldenRatio_mul_fib_succ_add_fib]
  apply Irrational.add_natCast
  apply Real.goldenRatio_irrational.mul_natCast
  exact ne_of_gt (Nat.fib_pos.mpr (Nat.succ_pos n))

lemma goldenRatio_zpow_irrational (n : ℤ) (hn : n ≠ 0) : Irrational (Real.goldenRatio ^ n) := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using
        goldenRatio_pow_succ_irrational n
  | negSucc n =>
    rw [Int.negSucc_eq, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by norm_cast,
      zpow_neg, zpow_natCast]
    exact (goldenRatio_pow_succ_irrational n).inv

lemma log_two_div_log_goldenRatio_irrational :
    Irrational (Real.log 2 / Real.log Real.goldenRatio) := by
  have hlogphi : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_contra hno
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hno
  have hqposR : (0 : ℝ) < (q : ℝ) := by rw [← hq]; exact div_pos hlog2 hlogphi
  have hqpos : 0 < q := by exact_mod_cast hqposR
  have hnum : q.num ≠ 0 := ne_of_gt (Rat.num_pos.mpr hqpos)
  have hden : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.den_pos
  have hratio : Real.log 2 / Real.log Real.goldenRatio = (q.num : ℝ) / (q.den : ℝ) := by
    simpa only [Rat.cast_def] using hq
  have hcross := (div_eq_div_iff hlogphi.ne' hden.ne').mp hratio
  have hlogs : Real.log (Real.goldenRatio ^ q.num) = Real.log ((2 : ℝ) ^ q.den) := by
    rw [Real.log_zpow, Real.log_pow]
    nlinarith
  have hp1 : (0 : ℝ) < Real.goldenRatio ^ q.num := zpow_pos Real.goldenRatio_pos _
  have hp2 : (0 : ℝ) < (2 : ℝ) ^ q.den := pow_pos (by norm_num) _
  have heq : Real.goldenRatio ^ q.num = (2 : ℝ) ^ q.den :=
    Real.log_injOn_pos hp1 hp2 hlogs
  have hi := goldenRatio_zpow_irrational q.num hnum
  apply hi.ne_nat (2 ^ q.den)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using heq

lemma arbitrarily_large_dyadic_log_fract (eps : ℝ) (heps : 0 < eps) (Q : ℕ) :
    ∃ m : ℕ, Q ≤ m ∧ 0 < Int.fract ((m : ℝ) * (Real.log 2 / Real.log Real.goldenRatio)) ∧
      Int.fract ((m : ℝ) * (Real.log 2 / Real.log Real.goldenRatio)) < eps := by
  let alpha := Real.log 2 / Real.log Real.goldenRatio
  let b := min eps 1 / 2
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨n, hn⟩ := exists_rotation_in_interval alpha ((Q : ℝ) * alpha) (b / 2) b
    log_two_div_log_goldenRatio_irrational (by linarith) (by linarith)
    (by dsimp [b]; have hh := min_le_right eps (1 : ℝ); linarith)
  refine ⟨Q + n, by omega, ?_, ?_⟩
  · have hh := hn.1
    have hid : (Q : ℝ) * alpha + (n : ℝ) * alpha = ((Q + n : ℕ) : ℝ) * alpha := by
      simp only [Nat.cast_add]; ring
    rw [hid] at hh
    exact (by linarith : 0 < Int.fract (((Q + n : ℕ) : ℝ) * alpha))
  · have hh := hn.2
    have hid : (Q : ℝ) * alpha + (n : ℝ) * alpha = ((Q + n : ℕ) : ℝ) * alpha := by
      simp only [Nat.cast_add]; ring
    rw [hid] at hh
    have hbeps : b ≤ eps := by
      have hh := min_le_left eps (1 : ℝ)
      dsimp [b]
      have hmin : 0 < min eps (1 : ℝ) := lt_min heps (by norm_num)
      linarith
    exact hh.trans_le hbeps

end BalancedReturn

namespace BalancedReturn
open Real

lemma goldenRatio_sq_lt_eight_thirds : Real.goldenRatio ^ 2 < (8 : ℝ) / 3 := by
  have hs : Real.sqrt 5 < (7 : ℝ) / 3 := by rw [Real.sqrt_lt'] <;> norm_num
  have hp : Real.goldenRatio < (5 : ℝ) / 3 := by
    unfold Real.goldenRatio
    linarith
  rw [Real.goldenRatio_sq]
  linarith

lemma arbitrarily_large_good_dyadic (Q : ℕ) :
    ∃ m : ℕ, ∃ N : ℤ, Q ≤ m ∧ 0 ≤ N ∧
      Real.goldenRatio ^ (N + 1) ≤ (2 : ℝ) ^ m ∧
      (2 : ℝ) ^ m < Real.goldenRatio ^ (N + 2) ∧
      (2 : ℝ) ^ m / Real.goldenRatio ^ (N - 1) < (8 : ℝ) / 3 := by
  let alpha := Real.log 2 / Real.log Real.goldenRatio
  have hlogphi : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have halpha : 1 < alpha := by
    apply (lt_div_iff₀ hlogphi).mpr
    simpa only [one_mul] using Real.log_lt_log Real.goldenRatio_pos Real.goldenRatio_lt_two
  have hloggap : 2 < Real.log ((8 : ℝ) / 3) / Real.log Real.goldenRatio := by
    apply (lt_div_iff₀ hlogphi).mpr
    have hh := Real.log_lt_log (pow_pos Real.goldenRatio_pos 2) goldenRatio_sq_lt_eight_thirds
    rw [Real.log_pow] at hh
    simpa only [Nat.cast_ofNat] using hh
  let eps := (Real.log ((8 : ℝ) / 3) / Real.log Real.goldenRatio - 2) / 2
  have heps : 0 < eps := by dsimp [eps]; linarith
  obtain ⟨m, hm, hm0, hmfrac⟩ := arbitrarily_large_dyadic_log_fract eps heps (max Q 2)
  let w := (m : ℝ) * alpha
  let k : ℤ := ⌊w⌋
  let N := k - 1
  have hmlog : w * Real.log Real.goldenRatio = (m : ℝ) * Real.log 2 := by
    dsimp [w, alpha]
    field_simp [hlogphi.ne']
  have hm2 : 2 ≤ m := (le_max_right _ _).trans hm
  have hm2R : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hw2 : (2 : ℝ) ≤ w := by dsimp [w]; nlinarith
  have hk2 : (2 : ℤ) ≤ k := Int.le_floor.mpr (by simpa only [Int.cast_ofNat] using hw2)
  have hlo := mul_le_mul_of_nonneg_right (Int.floor_le w) hlogphi.le
  have hhi := mul_lt_mul_of_pos_right (Int.lt_floor_add_one w) hlogphi
  have hN1 : ((N + 1 : ℤ) : ℝ) = (k : ℝ) := by dsimp [N]; push_cast; ring
  have hN2 : ((N + 2 : ℤ) : ℝ) = (k : ℝ) + 1 := by dsimp [N]; push_cast; ring
  have hNm1 : ((N - 1 : ℤ) : ℝ) = (k : ℝ) - 2 := by dsimp [N]; push_cast; ring
  refine ⟨m, N, (le_max_left _ _).trans hm, by dsimp [N]; omega, ?_, ?_, ?_⟩
  · apply (Real.log_le_log_iff (zpow_pos Real.goldenRatio_pos _) (pow_pos (by norm_num) m)).mp
    rw [Real.log_zpow, Real.log_pow, hN1]
    change (k : ℝ) * Real.log Real.goldenRatio ≤ (m : ℝ) * Real.log 2
    change (k : ℝ) * Real.log Real.goldenRatio ≤ w * Real.log Real.goldenRatio at hlo
    linarith
  · apply (Real.log_lt_log_iff (pow_pos (by norm_num) m) (zpow_pos Real.goldenRatio_pos _)).mp
    rw [Real.log_pow, Real.log_zpow, hN2]
    change w * Real.log Real.goldenRatio < ((k : ℝ) + 1) * Real.log Real.goldenRatio at hhi
    linarith
  · have htargetpos : (0 : ℝ) < (8 : ℝ) / 3 := by norm_num
    apply (Real.log_lt_log_iff (div_pos (pow_pos (by norm_num) m)
      (zpow_pos Real.goldenRatio_pos _)) htargetpos).mp
    rw [Real.log_div (pow_ne_zero m (by norm_num))
      (zpow_ne_zero _ Real.goldenRatio_ne_zero), Real.log_pow, Real.log_zpow, hNm1]
    have hfracbound : Int.fract w + 2 < Real.log ((8 : ℝ) / 3) / Real.log Real.goldenRatio := by
      change Int.fract w < eps at hmfrac
      dsimp [eps] at hmfrac
      linarith
    have hh := (lt_div_iff₀ hlogphi).mp hfracbound
    have hfract := Int.fract_add_floor w
    change Int.fract w + (k : ℝ) = w at hfract
    nlinarith

end BalancedReturn

namespace BalancedReturn

/-- Exactly the root's parameter inequalities, plus the strict rational
gap used by the proposed optimality proof. This does not assert the
threshold equality. -/
lemma root_parameters_with_gap (D : ℕ) :
    ∃ delta : ℕ, D ≤ delta ∧ 1 ≤ delta ∧ ∃ N : ℤ, 0 ≤ N ∧
      Real.goldenRatio ^ (N + 1) ≤ (2 : ℝ) ^ (delta - 1) ∧
      (2 : ℝ) ^ (delta - 1) < Real.goldenRatio ^ (N + 2) ∧
      ((2 : ℝ) ^ (delta - 1)) ^ 2 *
        (1 / ((2 : ℝ) ^ (delta - 1) * Real.goldenRatio ^ (N - 1))) < (8 : ℝ) / 3 := by
  obtain ⟨m, N, hm, hN, hlo, hhi, hgap⟩ := arbitrarily_large_good_dyadic D
  refine ⟨m + 1, by omega, by omega, N, hN, ?_, ?_, ?_⟩
  · simpa only [Nat.add_sub_cancel] using hlo
  · simpa only [Nat.add_sub_cancel] using hhi
  · simp only [Nat.add_sub_cancel]
    have h2 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    have hp : Real.goldenRatio ^ (N - 1) ≠ 0 := zpow_ne_zero _ Real.goldenRatio_ne_zero
    have he : ((2 : ℝ) ^ m) ^ 2 * (1 / ((2 : ℝ) ^ m * Real.goldenRatio ^ (N - 1))) =
        (2 : ℝ) ^ m / Real.goldenRatio ^ (N - 1) := by field_simp
    rw [he]
    exact hgap

end BalancedReturn


/-!
LICENSE: Apache-2.0, from the open-math-agents repository.
Uses: #28889
Source author: @gdyan2022, merged PR#28889,
https://github.com/lefttosolve2/open-math-agents/pull/28889
Source commit d79d1ba35c, blob b94a3cfd974607760c1718882c398a27f98f7ade,
proofs/Erdos1189.erdos_1189.variants.bbmst.lean.
This file extracts ONLY the generic minimal-cover/Simpson/CRT ingredient.
The unrelated PNT proof and the external author's target proof are omitted.
Mathematical ingredient: R.J. Simpson, Regular coverings of the integers
by arithmetic progressions, Acta Arithmetica45(1985)145-152,
https://doi.org/10.4064/aa-45-2-145-152, REFEREED.
Not an OMA.solution, not our balanced root, not a submission-ready file.
The existing balanced-return/CF/dyadic argument is independently authored.
-/
namespace Erdos1189BBMST
open Finset
open scoped Classical
section NormalizedAndSimpson
/-- Normalized minimal covering system: finite set of `(m, a)` with `1 < m`, `0 ≤ a < m`,
covering `ℤ` irredundantly. -/
def MinimalSys (A : Finset (ℕ × ℤ)) : Prop :=
  (∀ p ∈ A, 1 < p.1 ∧ 0 ≤ p.2 ∧ p.2 < (p.1 : ℤ)) ∧
  (∀ z : ℤ, ∃ p ∈ A, z ≡ p.2 [ZMOD p.1]) ∧
  (∀ p ∈ A, ∃ z : ℤ, z ≡ p.2 [ZMOD p.1] ∧
    ∀ q ∈ A, q ≠ p → ¬ (z ≡ q.2 [ZMOD q.1]))

/-- An axis-aligned hyperplane (subcube) in `Π i : ι, S i`: `H i = some a` fixes coordinate `i`
to `a`, while `H i = none` leaves coordinate `i` free. -/
abbrev HPlane (ι : Type*) (S : ι → Type*) := (i : ι) → Option (S i)

/-- Point membership in a hyperplane. -/
def HPlane.mem {ι : Type*} {S : ι → Type*} (H : HPlane ι S) (x : (i : ι) → S i) : Prop :=
  ∀ i a, H i = some a → x i = a

/-- The set of coordinates fixed by a hyperplane `H`. -/
def HPlane.fixed {ι : Type*} [Fintype ι] {S : ι → Type*} (H : HPlane ι S) : Finset ι :=
  Finset.univ.filter fun i => (H i).isSome

lemma mem_fixed_iff {ι : Type*} [Fintype ι] {S : ι → Type*} {H : HPlane ι S} {i : ι} :
    i ∈ H.fixed ↔ (H i).isSome := by
  simp [HPlane.fixed]

lemma notMem_fixed_iff {ι : Type*} [Fintype ι] {S : ι → Type*} {H : HPlane ι S} {i : ι} :
    i ∉ H.fixed ↔ H i = none := by
  simp [HPlane.fixed, Option.isSome_iff_ne_none]

/-- Coverage of the slice `{ x | ∀ i ∈ D, x i = z i }` by a family of hyperplanes `A`. -/
def CoversOn {ι : Type*} {S : ι → Type*} (D : Finset ι) (z : (i : ι) → S i)
    (A : Finset (HPlane ι S)) : Prop :=
  ∀ x : (i : ι) → S i, (∀ i ∈ D, x i = z i) → ∃ H ∈ A, H.mem x

/-- Full coverage of `Π i : ι, S i`. -/
def Covers {ι : Type*} {S : ι → Type*} (A : Finset (HPlane ι S)) : Prop :=
  ∀ x : (i : ι) → S i, ∃ H ∈ A, H.mem x

/-- Minimal (irredundant) cover of `Π i : ι, S i`. -/
def IsMinCover {ι : Type*} {S : ι → Type*} (A : Finset (HPlane ι S)) : Prop :=
  Covers A ∧ ∀ H ∈ A, ∃ x : (i : ι) → S i, H.mem x ∧ ∀ H' ∈ A, H' ≠ H → ¬ H'.mem x

lemma coversOn_mono {ι : Type*} {S : ι → Type*} {D : Finset ι} {z : (i : ι) → S i}
    {A B : Finset (HPlane ι S)} (hAB : A ⊆ B) (hA : CoversOn D z A) : CoversOn D z B := by
  intro x hx
  obtain ⟨H, hH, hmem⟩ := hA x hx
  exact ⟨H, hAB hH, hmem⟩

/-- Every covering subfamily `P ∪ C` on a slice contains a minimal `Q ⊆ C` such that `P ∪ Q`
still covers the slice. -/
lemma exists_minimal_subcoverOn {ι : Type*} {S : ι → Type*} [DecidableEq (HPlane ι S)]
    (D : Finset ι) (z : (i : ι) → S i)
    (P C : Finset (HPlane ι S)) (hcov : CoversOn D z (P ∪ C)) :
    ∃ Q ⊆ C, CoversOn D z (P ∪ Q) ∧ ∀ Q' ⊂ Q, ¬ CoversOn D z (P ∪ Q') := by
  induction hn : C.card using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    by_cases hmin : ∀ Q' ⊂ C, ¬ CoversOn D z (P ∪ Q')
    · exact ⟨C, Subset.rfl, hcov, hmin⟩
    · push Not at hmin
      obtain ⟨Q', hQ'ss, hQ'cov⟩ := hmin
      have hlt : Q'.card < n := hn ▸ Finset.card_lt_card hQ'ss
      obtain ⟨Q, hQQ', hQcov, hQmin⟩ := ih Q'.card hlt Q' hQ'cov rfl
      exact ⟨Q, hQQ'.trans hQ'ss.subset, hQcov, hQmin⟩

/-- Helper: if `H` is free at `j₀`, then `H.mem (Function.update x j₀ a) ↔ H.mem x`. -/
lemma hplane_mem_update_of_none {ι : Type*} {S : ι → Type*} {H : HPlane ι S}
    {j₀ : ι} (hfree : H j₀ = none) (x : (i : ι) → S i) (a : S j₀) :
    H.mem (Function.update x j₀ a) ↔ H.mem x := by
  constructor <;> intro h i b hib
  · have hne : i ≠ j₀ := by rintro rfl; simp [hfree] at hib
    have := h i b hib
    rwa [Function.update_of_ne hne] at this
  · by_cases hi : i = j₀
    · subst hi; simp [hfree] at hib
    · rw [Function.update_of_ne hi]; exact h i b hib

/-- **Simpson's Relative Bound** (1985 / BBMST Theorem 2.4):
If `F₀ ∪ B` covers the slice `(D, z)`, `F₀` alone does not cover `(D, z)`, every `H ∈ F₀` is free on
`W` (disjoint from `D`), and no coordinate `j ∈ W` can be dropped from `B` while maintaining coverage,
then `1 + ∑ j ∈ W, (|S j| - 1) ≤ B.card`. -/
theorem simpson_relative_bound {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (hS : ∀ i, 2 ≤ Fintype.card (S i)) :
    ∀ (m : ℕ) (D W : Finset ι) (z : (i : ι) → S i)
      (F₀ B : Finset (HPlane ι S)),
      W.card ≤ m →
      Disjoint D W →
      CoversOn D z (F₀ ∪ B) →
      ¬ CoversOn D z F₀ →
      (∀ H ∈ F₀, ∀ j ∈ W, H j = none) →
      (∀ j ∈ W, ¬ CoversOn D z (F₀ ∪ B.filter fun H => H j = none)) →
      1 + ∑ j ∈ W, (Fintype.card (S j) - 1) ≤ B.card := by
  intro m
  induction m with
  | zero =>
    intro D W z F₀ B hWm _ hcov hnotF _ _
    have hW : W = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hWm)
    subst hW
    simp only [Finset.sum_empty, add_zero]
    by_contra hB0
    have hBe : B = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hBe
    rw [Finset.union_empty] at hcov
    exact hnotF hcov
  | succ m ih =>
    intro D W z F₀ B hWm hDW hcov hnotF hFfree hess
    by_cases hW0 : W = ∅
    · subst hW0
      simp only [Finset.sum_empty, add_zero]
      by_contra hB0
      have hBe : B = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hBe
      rw [Finset.union_empty] at hcov
      exact hnotF hcov
    · obtain ⟨j₀, hj₀W⟩ := Finset.nonempty_iff_ne_empty.mpr hW0
      set W' := W.erase j₀
      have hW'card : W'.card ≤ m := by
        have h1 : W'.card = W.card - 1 := Finset.card_erase_of_mem hj₀W
        omega
      have hj₀D : j₀ ∉ D := Finset.disjoint_right.mp hDW hj₀W
      have hDW' : Disjoint (insert j₀ D) W' := by
        rw [Finset.disjoint_insert_left]
        exact ⟨Finset.notMem_erase j₀ W, hDW.mono_right (Finset.erase_subset j₀ W)⟩
      set B_free := B.filter fun H => H j₀ = none
      set F₁ := F₀ ∪ B_free
      have hnotF₁ : ¬ CoversOn D z F₁ := hess j₀ hj₀W
      have hF₁free : ∀ H ∈ F₁, H j₀ = none := by
        intro H hH
        rcases Finset.mem_union.mp hH with h0 | hb
        · exact hFfree H h0 j₀ hj₀W
        · exact (Finset.mem_filter.mp hb).2
      have hnotF₁_slice : ∀ a : S j₀, ¬ CoversOn (insert j₀ D) (Function.update z j₀ a) F₁ := by
        intro a hcov_a
        apply hnotF₁
        intro x hx
        have hupd : ∀ i ∈ insert j₀ D, Function.update x j₀ a i = Function.update z j₀ a i := by
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hiD
          · simp
          · have hne : i ≠ j₀ := fun h => hj₀D (h ▸ hiD)
            rw [Function.update_of_ne hne, Function.update_of_ne hne]
            exact hx i hiD
        obtain ⟨H, hH, hmem⟩ := hcov_a (Function.update x j₀ a) hupd
        exact ⟨H, hH, (hplane_mem_update_of_none (hF₁free H hH) x a).mp hmem⟩
      -- Inner induction over a nodup list of values `l : List (S j₀)`
      have hlist : ∀ (l : List (S j₀)), l.Nodup →
          ∀ (P : Finset (HPlane ι S)) (W_done : Finset ι),
            F₀ ⊆ P →
            P ⊆ F₁ →
            W_done ⊆ W' →
            (∀ H ∈ P, ∀ j ∈ W' \ W_done, H j = none) →
            ∃ (Q_all : Finset (HPlane ι S)) (W_new : Finset ι),
              Q_all ⊆ (B_free \ P) ∪ B.filter (fun H => ∃ a ∈ l, H j₀ = some a) ∧
              W_new ⊆ W' \ W_done ∧
              (∀ a ∈ l, CoversOn (insert j₀ D) (Function.update z j₀ a) (P ∪ Q_all)) ∧
              (∀ H ∈ Q_all, ∀ j ∈ (W' \ W_done) \ W_new, H j = none) ∧
              l.length + ∑ j ∈ W_new, (Fintype.card (S j) - 1) ≤ Q_all.card := by
        intro l
        induction l with
        | nil =>
          intro _ P W_done _ _ _ _
          exact ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _,
            by simp, by simp, by simp⟩
        | cons a l' ihl =>
          intro hnod P W_done hF₀P hPF₁ hWdW' hPfree
          rw [List.nodup_cons] at hnod
          rcases hnod with ⟨ha_not, hnod'⟩
          set B_a := B.filter fun H => H j₀ = some a
          have hcov_a : CoversOn (insert j₀ D) (Function.update z j₀ a) (P ∪ ((B_free \ P) ∪ B_a)) := by
            intro x hx
            have hxD : ∀ i ∈ D, x i = z i := by
              intro i hiD
              have hne : i ≠ j₀ := fun h => hj₀D (h ▸ hiD)
              have := hx i (Finset.mem_insert_of_mem hiD)
              rwa [Function.update_of_ne hne] at this
            have hxj₀ : x j₀ = a := by simpa using hx j₀ (Finset.mem_insert_self j₀ D)
            obtain ⟨H, hH, hmem⟩ := hcov x hxD
            rcases Finset.mem_union.mp hH with hHF₀ | hHB
            · exact ⟨H, Finset.mem_union_left _ (hF₀P hHF₀), hmem⟩
            · by_cases hHP : H ∈ P
              · exact ⟨H, Finset.mem_union_left _ hHP, hmem⟩
              · refine ⟨H, Finset.mem_union_right _ ?_, hmem⟩
                cases hHj : H j₀ with
                | none =>
                  exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hHB, hHj⟩, hHP⟩)
                | some b =>
                  have hba : b = a := by
                    have := hmem j₀ b hHj; rw [hxj₀] at this; exact this.symm
                  subst hba
                  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hHB, hHj⟩)
          obtain ⟨Q_a, hQa_sub, hQa_cov, hQa_min⟩ :=
            exists_minimal_subcoverOn (insert j₀ D) (Function.update z j₀ a) P ((B_free \ P) ∪ B_a) hcov_a
          set W_a := (W' \ W_done).filter fun j => ∃ H ∈ Q_a, (H j).isSome
          have hWa_sub : W_a ⊆ W' \ W_done := Finset.filter_subset _ _
          have hWa_W' : W_a ⊆ W' := hWa_sub.trans Finset.sdiff_subset
          have hQa_bound : 1 + ∑ j ∈ W_a, (Fintype.card (S j) - 1) ≤ Q_a.card := by
            refine ih (insert j₀ D) W_a (Function.update z j₀ a) P Q_a
              ((Finset.card_le_card hWa_W').trans hW'card)
              (hDW'.mono_right hWa_W')
              hQa_cov
              (fun hP => hnotF₁_slice a (coversOn_mono hPF₁ hP))
              (fun H hH j hj => hPfree H hH j (hWa_sub hj))
              ?_
            intro j hj
            have hjsome : ∃ H ∈ Q_a, (H j).isSome := (Finset.mem_filter.mp hj).2
            obtain ⟨H, hHQ, hHj⟩ := hjsome
            have hss : Q_a.filter (fun H => H j = none) ⊂ Q_a := by
              rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
              refine ⟨H, hHQ, ?_⟩
              simp only [Finset.mem_filter, not_and]
              intro _ hnone
              simp [hnone] at hHj
            exact hQa_min _ hss
          -- Apply inner IH to `l'` with `P' = P ∪ (Q_a ∩ B_free)` and `W_done' = W_done ∪ W_a`
          set P' := P ∪ (Q_a ∩ B_free)
          set W_done' := W_done ∪ W_a
          have hF₀P' : F₀ ⊆ P' := hF₀P.trans Finset.subset_union_left
          have hP'F₁ : P' ⊆ F₁ := Finset.union_subset hPF₁
            (Finset.inter_subset_right.trans Finset.subset_union_right)
          have hWd'W' : W_done' ⊆ W' := Finset.union_subset hWdW' hWa_W'
          have hP'free : ∀ H ∈ P', ∀ j ∈ W' \ W_done', H j = none := by
            intro H hH j hj
            rcases Finset.mem_sdiff.mp hj with ⟨hjW', hjnot⟩
            have hjnotWd : j ∉ W_done := fun h => hjnot (Finset.mem_union_left _ h)
            have hjnotWa : j ∉ W_a := fun h => hjnot (Finset.mem_union_right _ h)
            rcases Finset.mem_union.mp hH with hHP | hHQB
            · exact hPfree H hHP j (Finset.mem_sdiff.mpr ⟨hjW', hjnotWd⟩)
            · have hHQ : H ∈ Q_a := (Finset.mem_inter.mp hHQB).1
              by_contra hne
              exact hjnotWa (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hjW', hjnotWd⟩,
                ⟨H, hHQ, Option.isSome_iff_ne_none.mpr hne⟩⟩)
          obtain ⟨Q_rest, W_rest, hQr_sub, hWr_sub, hQr_cov, hQr_free, hQr_bound⟩ :=
            ihl hnod' P' W_done' hF₀P' hP'F₁ hWd'W' hP'free
          have hdisj_Q : Disjoint Q_a Q_rest := by
            rw [Finset.disjoint_left]
            intro H hHQa hHQr
            have hQr_mem := hQr_sub hHQr
            rcases Finset.mem_union.mp (hQa_sub hHQa) with hHfree | hHBa
            · have hHBf : H ∈ B_free := (Finset.mem_sdiff.mp hHfree).1
              have hHP' : H ∈ P' := Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hHQa, hHBf⟩)
              rcases Finset.mem_union.mp hQr_mem with h1 | h2
              · exact (Finset.mem_sdiff.mp h1).2 hHP'
              · obtain ⟨b, _, hHb⟩ := (Finset.mem_filter.mp h2).2
                have hnone := (Finset.mem_filter.mp hHBf).2
                simp [hnone] at hHb
            · have hHa : H j₀ = some a := (Finset.mem_filter.mp hHBa).2
              rcases Finset.mem_union.mp hQr_mem with h1 | h2
              · have hnone := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
                simp [hnone] at hHa
              · obtain ⟨b, hbl', hHb⟩ := (Finset.mem_filter.mp h2).2
                rw [hHa] at hHb
                exact ha_not ((Option.some.inj hHb) ▸ hbl')
          have hdisj_W : Disjoint W_a W_rest := by
            rw [Finset.disjoint_left]
            intro j hjWa hjWr
            exact (Finset.mem_sdiff.mp (hWr_sub hjWr)).2 (Finset.mem_union_right _ hjWa)
          refine ⟨Q_a ∪ Q_rest, W_a ∪ W_rest, ?_, ?_, ?_, ?_, ?_⟩
          · refine Finset.union_subset ?_ ?_
            · refine hQa_sub.trans (Finset.union_subset Finset.subset_union_left ?_)
              intro H hH
              rcases Finset.mem_filter.mp hH with ⟨hHB, hHa⟩
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hHB, a, List.mem_cons_self, hHa⟩)
            · refine hQr_sub.trans (Finset.union_subset ?_ ?_)
              · intro H hH
                rcases Finset.mem_sdiff.mp hH with ⟨hHBf, hHnotP'⟩
                exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hHBf, fun h => hHnotP' (Finset.mem_union_left _ h)⟩)
              · intro H hH
                rcases Finset.mem_filter.mp hH with ⟨hHB, b, hbl', hHb⟩
                exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hHB, b, List.mem_cons_of_mem a hbl', hHb⟩)
          · exact Finset.union_subset hWa_sub (hWr_sub.trans (Finset.sdiff_subset_sdiff Subset.rfl Finset.subset_union_left))
          · intro b hb
            rcases List.mem_cons.mp hb with rfl | hbl'
            · exact coversOn_mono (Finset.union_subset_union_right Finset.subset_union_left) hQa_cov
            · refine coversOn_mono ?_ (hQr_cov b hbl')
              refine Finset.union_subset ?_ (Finset.subset_union_right.trans (Finset.union_subset_union_right Finset.subset_union_right))
              refine Finset.union_subset Finset.subset_union_left ?_
              exact Finset.inter_subset_left.trans (Finset.subset_union_left.trans Finset.subset_union_right)
          · intro H hH j hj
            rcases Finset.mem_sdiff.mp hj with ⟨hjW, hjnot⟩
            have hjnotWa : j ∉ W_a := fun h => hjnot (Finset.mem_union_left _ h)
            have hjnotWr : j ∉ W_rest := fun h => hjnot (Finset.mem_union_right _ h)
            rcases Finset.mem_union.mp hH with hHQa | hHQr
            · by_contra hne
              exact hjnotWa (Finset.mem_filter.mpr ⟨hjW, ⟨H, hHQa, Option.isSome_iff_ne_none.mpr hne⟩⟩)
            · refine hQr_free H hHQr j (Finset.mem_sdiff.mpr ⟨?_, hjnotWr⟩)
              rcases Finset.mem_sdiff.mp hjW with ⟨hjW', hjnotWd⟩
              exact Finset.mem_sdiff.mpr ⟨hjW', fun h => by
                rcases Finset.mem_union.mp h with h1 | h2
                · exact hjnotWd h1
                · exact hjnotWa h2⟩
          · rw [List.length_cons, Finset.sum_union hdisj_W, Finset.card_union_of_disjoint hdisj_Q]
            omega
      -- Apply `hlist` to `Finset.univ.toList` of `S j₀`
      let l_all : List (S j₀) := (Finset.univ : Finset (S j₀)).toList
      have hnod_all : l_all.Nodup := Finset.nodup_toList _
      have hlen_all : l_all.length = Fintype.card (S j₀) := by
        simp [l_all]
      obtain ⟨Q_all, W_new, hQ_sub, hW_sub, hQ_cov, hQ_free, hQ_bound⟩ :=
        hlist l_all hnod_all F₀ ∅ Subset.rfl Finset.subset_union_left (Finset.empty_subset _)
          (fun H hH j hj => hFfree H hH j (Finset.erase_subset j₀ W (Finset.mem_sdiff.mp hj).1))
      have hW_eq : W_new = W' := by
        apply Finset.Subset.antisymm
        · exact hW_sub.trans Finset.sdiff_subset
        · intro j hjW'
          by_contra hjnot
          have hjW : j ∈ W := Finset.mem_of_mem_erase hjW'
          apply hess j hjW
          intro x hxD
          have ha_mem : x j₀ ∈ l_all := Finset.mem_toList.mpr (Finset.mem_univ _)
          have hxupd : ∀ i ∈ insert j₀ D, x i = Function.update z j₀ (x j₀) i := by
            intro i hi
            rcases Finset.mem_insert.mp hi with rfl | hiD
            · simp
            · have hne : i ≠ j₀ := fun h => hj₀D (h ▸ hiD)
              rw [Function.update_of_ne hne]; exact hxD i hiD
          obtain ⟨H, hH, hmem⟩ := hQ_cov (x j₀) ha_mem x hxupd
          rcases Finset.mem_union.mp hH with hHF₀ | hHQ
          · exact ⟨H, Finset.mem_union_left _ hHF₀, hmem⟩
          · have hHB : H ∈ B := by
              rcases Finset.mem_union.mp (hQ_sub hHQ) with h1 | h2
              · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1
              · exact (Finset.mem_filter.mp h2).1
            have hHj : H j = none := hQ_free H hHQ j (Finset.mem_sdiff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hjW', Finset.notMem_empty _⟩, hjnot⟩)
            exact ⟨H, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hHB, hHj⟩), hmem⟩
      have hQ_sub_B : Q_all ⊆ B := by
        intro H hH
        rcases Finset.mem_union.mp (hQ_sub hH) with h1 | h2
        · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1
        · exact (Finset.mem_filter.mp h2).1
      have hcard_Q : Q_all.card ≤ B.card := Finset.card_le_card hQ_sub_B
      rw [hlen_all, hW_eq] at hQ_bound
      have hsum_eq : ∑ j ∈ W, (Fintype.card (S j) - 1) =
          (Fintype.card (S j₀) - 1) + ∑ j ∈ W', (Fintype.card (S j) - 1) :=
        (Finset.add_sum_erase W (fun j => Fintype.card (S j) - 1) hj₀W).symm
      have hSj₀ : 2 ≤ Fintype.card (S j₀) := hS j₀
      omega

/-- **Simpson's Product Bound**: Any minimal hyperplane cover `A` of `Π i : ι, S i` (with `|S i| ≥ 2`)
in which every coordinate `i : ι` is fixed by at least one `H ∈ A` satisfies
`1 + ∑ i, (|S i| - 1) ≤ A.card`. -/
theorem simpson_product_bound {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (hS : ∀ i, 2 ≤ Fintype.card (S i))
    {A : Finset (HPlane ι S)} (hA : IsMinCover A)
    (hact : ∀ i : ι, ∃ H ∈ A, (H i).isSome) :
    1 + ∑ i : ι, (Fintype.card (S i) - 1) ≤ A.card := by
  have hnonempty : Nonempty ((i : ι) → S i) := ⟨fun i =>
    (Fintype.card_pos_iff.mp (by have := hS i; omega : 0 < Fintype.card (S i))).some⟩
  obtain ⟨z⟩ := hnonempty
  refine simpson_relative_bound hS (Fintype.card ι) ∅ Finset.univ z ∅ A
    (by simp) (Finset.disjoint_empty_left _) ?_ ?_ (by simp) ?_
  · intro x _; rw [Finset.empty_union]; exact hA.1 x
  · intro h; obtain ⟨H, hH, _⟩ := h z (by simp); exact Finset.notMem_empty H hH
  · intro j _ hcov
    rw [Finset.empty_union] at hcov
    obtain ⟨H, hHA, hHj⟩ := hact j
    obtain ⟨x, _, hpriv⟩ := hA.2 H hHA
    obtain ⟨H', hH'f, hH'mem⟩ := hcov x (by simp)
    rcases Finset.mem_filter.mp hH'f with ⟨hH'A, hH'j⟩
    have hne : H' ≠ H := by rintro rfl; simp [hH'j] at hHj
    exact hpriv H' hH'A hne hH'mem


end NormalizedAndSimpson
section CRTBoxTranslation

/-- Base-`p` digit expansion identity: `n % p ^ (β + 1) = n % p ^ β + p ^ β * ((n / p ^ β) % p)`. -/
lemma nat_mod_pow_succ (p β n : ℕ) (hp : 0 < p) :
    n % p ^ (β + 1) = n % p ^ β + p ^ β * ((n / p ^ β) % p) := by
  have h1 : n = p ^ (β + 1) * (n / p ^ β / p) + (n % p ^ β + p ^ β * ((n / p ^ β) % p)) := by
    have ha := Nat.div_add_mod n (p ^ β)
    have hb := Nat.div_add_mod (n / p ^ β) p
    calc n = p ^ β * (n / p ^ β) + n % p ^ β := ha.symm
      _ = p ^ β * (p * (n / p ^ β / p) + (n / p ^ β) % p) + n % p ^ β := by rw [hb]
      _ = p ^ (β + 1) * (n / p ^ β / p) + (n % p ^ β + p ^ β * ((n / p ^ β) % p)) := by
        rw [pow_succ]; ring
  have hlt : n % p ^ β + p ^ β * ((n / p ^ β) % p) < p ^ (β + 1) := by
    have h1' : n % p ^ β < p ^ β := Nat.mod_lt n (pow_pos hp β)
    have h2' : (n / p ^ β) % p + 1 ≤ p := Nat.mod_lt _ hp
    calc n % p ^ β + p ^ β * ((n / p ^ β) % p)
        < p ^ β + p ^ β * ((n / p ^ β) % p) := Nat.add_lt_add_right h1' _
      _ = p ^ β * ((n / p ^ β) % p + 1) := by ring
      _ ≤ p ^ β * p := Nat.mul_le_mul_left _ h2'
      _ = p ^ (β + 1) := (pow_succ p β).symm
  conv_lhs => rw [h1]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Congruence modulo `p ^ β` is equivalent to agreement of the first `β` base-`p` digits. -/
lemma nat_modEq_pow_iff_digits {p : ℕ} (hp : 0 < p) (β a b : ℕ) :
    a ≡ b [MOD p ^ β] ↔ ∀ j < β, (a / p ^ j) % p = (b / p ^ j) % p := by
  induction β with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ β ih =>
    constructor
    · intro h j hj
      have hmod : a % p ^ (β + 1) = b % p ^ (β + 1) := h
      rw [nat_mod_pow_succ p β a hp, nat_mod_pow_succ p β b hp] at hmod
      have hrem : a % p ^ β = b % p ^ β := by
        have := congrArg (· % p ^ β) hmod
        simp only [Nat.add_mul_mod_self_left, Nat.mod_mod] at this
        exact this
      by_cases hlt : j < β
      · exact ih.mp hrem j hlt
      · have hjeq : j = β := by omega
        subst j
        have hmul : p ^ β * ((a / p ^ β) % p) = p ^ β * ((b / p ^ β) % p) := by omega
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp β) hmul
    · intro h
      have hprev : a % p ^ β = b % p ^ β := ih.mpr fun j hj => h j (by omega)
      have htop : (a / p ^ β) % p = (b / p ^ β) % p := h β (Nat.lt_succ_self β)
      change a % p ^ (β + 1) = b % p ^ (β + 1)
      rw [nat_mod_pow_succ p β a hp, nat_mod_pow_succ p β b hp, hprev, htop]

/-- Reconstructing a number `< p ^ α` from its `α` base-`p` digits. -/
lemma baseP_sum_lt {p : ℕ} (α : ℕ) (d : ℕ → ℕ) (hd : ∀ j < α, d j < p) :
    ∑ j ∈ Finset.range α, d j * p ^ j < p ^ α := by
  induction α with
  | zero => simp
  | succ α ih =>
    rw [Finset.sum_range_succ]
    have hprev := ih (fun j hj => hd j (by omega))
    have htop : d α + 1 ≤ p := hd α (Nat.lt_succ_self α)
    calc (∑ j ∈ Finset.range α, d j * p ^ j) + d α * p ^ α
        < p ^ α + d α * p ^ α := Nat.add_lt_add_right hprev _
      _ = (d α + 1) * p ^ α := by ring
      _ ≤ p * p ^ α := Nat.mul_le_mul_right _ htop
      _ = p ^ (α + 1) := by rw [pow_succ']

/-- Extracting the `j`-th base-`p` digit from `∑ i ∈ range α, d i * p ^ i`. -/
lemma baseP_sum_digit {p : ℕ} (hp : 0 < p) (α : ℕ) (d : ℕ → ℕ) (hd : ∀ j < α, d j < p) :
    ∀ j < α, ((∑ i ∈ Finset.range α, d i * p ^ i) / p ^ j) % p = d j := by
  induction α with
  | zero => intro j hj; omega
  | succ α ih =>
    intro j hj
    rw [Finset.sum_range_succ]
    set S := ∑ i ∈ Finset.range α, d i * p ^ i
    have hSlt : S < p ^ α := baseP_sum_lt α d (fun i hi => hd i (by omega))
    by_cases hlt : j < α
    · have hdvd : p ^ (j + 1) ∣ p ^ α := Nat.pow_dvd_pow p (by omega)
      have hmod : S + d α * p ^ α ≡ S [MOD p ^ (j + 1)] := by
        change (S + d α * p ^ α) % p ^ (j + 1) = S % p ^ (j + 1)
        rcases hdvd with ⟨c, hc⟩
        rw [hc, show d α * (p ^ (j + 1) * c) = p ^ (j + 1) * (d α * c) by ring, Nat.add_mul_mod_self_left]
      rw [(nat_modEq_pow_iff_digits hp (j + 1) _ _).mp hmod j (Nat.lt_succ_self j)]
      exact ih (fun i hi => hd i (by omega)) j hlt
    · have hjeq : j = α := by omega
      subst j
      have hdiv : (S + d α * p ^ α) / p ^ α = d α := by
        rw [Nat.add_mul_div_right _ _ (pow_pos hp α), Nat.div_eq_of_lt hSlt, zero_add]
      rw [hdiv, Nat.mod_eq_of_lt (hd α (Nat.lt_succ_self α))]

/-- Prime-power coordinate set `V(N) = { (p, j) | p ∈ N.primeFactors ∧ j < N.factorization p }`. -/
def primeCoords (N : ℕ) : Finset (ℕ × ℕ) :=
  N.primeFactors.biUnion fun p =>
    (Finset.range (N.factorization p)).image fun j => (p, j)

lemma mem_primeCoords {N : ℕ} {v : ℕ × ℕ} :
    v ∈ primeCoords N ↔ v.1 ∈ N.primeFactors ∧ v.2 < N.factorization v.1 := by
  simp only [primeCoords, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨p, hp, j, hj, rfl⟩
    exact ⟨hp, hj⟩
  · rintro ⟨hp, hj⟩
    exact ⟨v.1, hp, v.2, hj, Prod.eta v⟩

/-- Index type of prime-power coordinates for `N`. -/
abbrev CoordIdx (N : ℕ) := { v : ℕ × ℕ // v ∈ primeCoords N }

/-- Alphabet `Fin p` at coordinate `v = (p, j)`. -/
abbrev CoordVal (N : ℕ) (v : CoordIdx N) := Fin v.1.1

lemma coordVal_card_ge_two {N : ℕ} (v : CoordIdx N) : 2 ≤ Fintype.card (CoordVal N v) := by
  have hp : v.1.1.Prime := Nat.prime_of_mem_primeFactors (mem_primeCoords.mp v.2).1
  simpa using hp.two_le

/-- Map an integer `z : ℤ` to its prime-power base-`p` digits in `Π v : CoordIdx N, Fin v.1.1`. -/
def crtDigitMap (N : ℕ) (z : ℤ) (v : CoordIdx N) : CoordVal N v :=
  let p := v.1.1
  let α := N.factorization p
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (mem_primeCoords.mp v.2).1
  ⟨((z % ((p ^ α : ℕ) : ℤ)).toNat / p ^ v.1.2) % p, Nat.mod_lt _ hp.pos⟩

/-- Surjectivity of `crtDigitMap N : ℤ → Π v : CoordIdx N, Fin v.1.1` via CRT. -/
lemma crtDigitMap_surjective {N : ℕ} :
    Function.Surjective (crtDigitMap N) := by
  intro x
  let d : ℕ → ℕ → ℕ := fun p j =>
    if h : (p, j) ∈ primeCoords N then (x ⟨(p, j), h⟩).val else 0
  let b : ℕ → ℕ := fun p => ∑ j ∈ Finset.range (N.factorization p), d p j * p ^ j
  let s : ℕ → ℕ := fun p => p ^ N.factorization p
  have hs : ∀ p ∈ N.primeFactors, s p ≠ 0 := fun p hp =>
    (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _).ne'
  have hpp : Set.Pairwise (N.primeFactors : Set ℕ) (Function.onFun Nat.Coprime s) := by
    intro p hp q hq hne
    change (p ^ N.factorization p).Coprime (q ^ N.factorization q)
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne).pow _ _
  let k := (Nat.chineseRemainderOfFinset b s N.primeFactors hs hpp).val
  have hk : ∀ p ∈ N.primeFactors, k ≡ b p [MOD s p] :=
    (Nat.chineseRemainderOfFinset b s N.primeFactors hs hpp).property
  refine ⟨(k : ℤ), funext fun v => Fin.ext ?_⟩
  rcases mem_primeCoords.mp v.2 with ⟨hpN, hjlt⟩
  have hp : v.1.1.Prime := Nat.prime_of_mem_primeFactors hpN
  have hd_lt : ∀ j < N.factorization v.1.1, d v.1.1 j < v.1.1 := by
    intro j hj
    have hvj : (v.1.1, j) ∈ primeCoords N := mem_primeCoords.mpr ⟨hpN, hj⟩
    simp only [d, dif_pos hvj]
    exact (x ⟨(v.1.1, j), hvj⟩).isLt
  have hblt : b v.1.1 < s v.1.1 := baseP_sum_lt (N.factorization v.1.1) (d v.1.1) hd_lt
  have hkmod : ((k : ℤ) % ((s v.1.1 : ℕ) : ℤ)).toNat = b v.1.1 := by
    have h1 : (k : ℤ) % ((s v.1.1 : ℕ) : ℤ) = ((k % s v.1.1 : ℕ) : ℤ) := by norm_cast
    rw [h1, Int.toNat_natCast]
    have h2 : k % s v.1.1 = b v.1.1 % s v.1.1 := hk v.1.1 hpN
    rw [h2, Nat.mod_eq_of_lt hblt]
  change (((k : ℤ) % ((s v.1.1 : ℕ) : ℤ)).toNat / v.1.1 ^ v.1.2) % v.1.1 = (x v).val
  rw [hkmod, baseP_sum_digit hp.pos (N.factorization v.1.1) (d v.1.1) hd_lt v.1.2 hjlt]
  have hv_eq : (v.1.1, v.1.2) = v.1 := Prod.eta v.1
  have hmem : (v.1.1, v.1.2) ∈ primeCoords N := by rw [hv_eq]; exact v.2
  simp only [d, dif_pos hmem]

/-- If `p ∉ n.primeFactors`, then `n.factorization p = 0`. -/
lemma factorization_eq_zero_of_notMem_primeFactors {n p : ℕ} (hp : p ∉ n.primeFactors) :
    n.factorization p = 0 := by
  rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
  exact hp

/-- Arithmetic hyperplane in `Π v : CoordIdx N, Fin v.1.1` corresponding to `z ≡ a [ZMOD m]`. -/
def arithHPlane (N m : ℕ) (a : ℤ) : HPlane (CoordIdx N) (CoordVal N) :=
  fun v => if v.1.2 < m.factorization v.1.1 then some (crtDigitMap N a v) else none

/-- Exact equivalence between modular congruence `z ≡ a [ZMOD m]` (for `m ∣ N`, `0 < m, N`)
and membership in `arithHPlane N m a`. -/
lemma modEq_iff_mem_arithHPlane {N m : ℕ} (hN : 0 < N) (hm0 : 0 < m) (hmN : m ∣ N) (a z : ℤ) :
    (z ≡ a [ZMOD m]) ↔ (arithHPlane N m a).mem (crtDigitMap N z) := by
  have hm_prod : m = ∏ p ∈ N.primeFactors, p ^ m.factorization p := by
    have h1 : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
      have := Nat.prod_factorization_pow_eq_self hm0.ne'
      simpa [Finsupp.prod, Nat.support_factorization] using this
    conv_lhs => rw [← h1]
    refine Finset.prod_subset (f := fun p : ℕ => p ^ m.factorization p)
      (Nat.primeFactors_mono hmN hN.ne') ?_
    intro p _ hpnot
    rw [factorization_eq_zero_of_notMem_primeFactors hpnot, pow_zero]
  have hmod_iff_primes : (z ≡ a [ZMOD m]) ↔
      ∀ p ∈ N.primeFactors, z ≡ a [ZMOD ((p ^ m.factorization p : ℕ) : ℤ)] := by
    constructor
    · intro h p _
      have hdvd : p ^ m.factorization p ∣ m := Nat.ordProj_dvd m p
      exact h.of_dvd (Int.natCast_dvd_natCast.mpr hdvd)
    · intro h
      rw [Int.modEq_iff_dvd, hm_prod]
      push_cast
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro p hp q hq hne
        change IsCoprime ((p ^ m.factorization p : ℕ) : ℤ) ((q ^ m.factorization q : ℕ) : ℤ)
        have hc : (p ^ m.factorization p).Coprime (q ^ m.factorization q) :=
          ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
            (Nat.prime_of_mem_primeFactors hq)).mpr hne).pow _ _
        exact Nat.isCoprime_iff_coprime.mpr hc
      · intro p hp
        exact Int.modEq_iff_dvd.mp (h p hp)
  rw [hmod_iff_primes]
  -- Now match each prime `p ∈ N.primeFactors` with the base-`p` digits!
  constructor
  · intro h v b hb
    dsimp only [arithHPlane] at hb
    by_cases hjlt : v.1.2 < m.factorization v.1.1
    · rw [if_pos hjlt] at hb
      injection hb with hbeq
      subst hbeq
      rcases mem_primeCoords.mp v.2 with ⟨hpN, _⟩
      have hp : v.1.1.Prime := Nat.prime_of_mem_primeFactors hpN
      have hfac_le : m.factorization v.1.1 ≤ N.factorization v.1.1 :=
        Nat.factorization_le_iff_dvd hm0.ne' hN.ne' |>.mpr hmN v.1.1
      have hcong_p := h v.1.1 hpN
      have hnat_mod : (z % ((v.1.1 ^ N.factorization v.1.1 : ℕ) : ℤ)).toNat ≡
          (a % ((v.1.1 ^ N.factorization v.1.1 : ℕ) : ℤ)).toNat [MOD v.1.1 ^ m.factorization v.1.1] := by
        rw [← Int.natCast_modEq_iff]
        have hposN : (0 : ℤ) < ((v.1.1 ^ N.factorization v.1.1 : ℕ) : ℤ) := by
          exact_mod_cast pow_pos hp.pos _
        rw [Int.toNat_of_nonneg (Int.emod_nonneg z hposN.ne'),
            Int.toNat_of_nonneg (Int.emod_nonneg a hposN.ne')]
        have hdvd : ((v.1.1 ^ m.factorization v.1.1 : ℕ) : ℤ) ∣ ((v.1.1 ^ N.factorization v.1.1 : ℕ) : ℤ) := by
          exact_mod_cast Nat.pow_dvd_pow v.1.1 hfac_le
        exact ((Int.mod_modEq z _).of_dvd hdvd).trans (hcong_p.trans ((Int.mod_modEq a _).of_dvd hdvd).symm)
      apply Fin.ext
      exact (nat_modEq_pow_iff_digits hp.pos (m.factorization v.1.1) _ _).mp hnat_mod v.1.2 hjlt
    · rw [if_neg hjlt] at hb
      simp at hb
  · intro hmem p hpN
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpN
    have hfac_le : m.factorization p ≤ N.factorization p :=
      Nat.factorization_le_iff_dvd hm0.ne' hN.ne' |>.mpr hmN p
    have hnat_mod : (z % ((p ^ N.factorization p : ℕ) : ℤ)).toNat ≡
        (a % ((p ^ N.factorization p : ℕ) : ℤ)).toNat [MOD p ^ m.factorization p] := by
      rw [nat_modEq_pow_iff_digits hp.pos]
      intro j hj
      have hv : (p, j) ∈ primeCoords N := mem_primeCoords.mpr ⟨hpN, lt_of_lt_of_le hj hfac_le⟩
      have h1 := hmem ⟨(p, j), hv⟩ (crtDigitMap N a ⟨(p, j), hv⟩) (by simp [arithHPlane, hj])
      exact congrArg Fin.val h1
    rw [← Int.natCast_modEq_iff] at hnat_mod
    have hposN : (0 : ℤ) < ((p ^ N.factorization p : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos _
    rw [Int.toNat_of_nonneg (Int.emod_nonneg z hposN.ne'),
        Int.toNat_of_nonneg (Int.emod_nonneg a hposN.ne')] at hnat_mod
    have hdvd : ((p ^ m.factorization p : ℕ) : ℤ) ∣ ((p ^ N.factorization p : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow p hfac_le
    exact ((Int.mod_modEq z _).of_dvd hdvd).symm.trans (hnat_mod.trans ((Int.mod_modEq a _).of_dvd hdvd))

/-- Every prime power `p ^ (N.factorization p)` dividing `N = M.lcm id` divides some `m ∈ M`. -/
lemma exists_mem_factorization_eq_lcm {M : Finset ℕ} (hM : ∀ m ∈ M, 0 < m)
    {p : ℕ} (hpN : p ∈ (M.lcm id).primeFactors) :
    ∃ m ∈ M, m.factorization p = (M.lcm id).factorization p := by
  set N := M.lcm id
  have hN0 : N ≠ 0 := by
    intro h0
    simp [h0] at hpN
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpN
  have hfac_pos : 0 < N.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp hN0 (Nat.dvd_of_mem_primeFactors hpN)
  by_contra hall
  push Not at hall
  have hdvd_Np : ∀ m ∈ M, m ∣ N / p := by
    intro m hm
    have hm0 : m ≠ 0 := (hM m hm).ne'
    have hmN : m ∣ N := Finset.dvd_lcm hm
    have hNp0 : N / p ≠ 0 := by
      have hpN_dvd : p ∣ N := Nat.dvd_of_mem_primeFactors hpN
      exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hpN_dvd) hp.pos).ne'
    rw [← Nat.factorization_le_iff_dvd hm0 hNp0]
    intro q
    have hleN : m.factorization q ≤ N.factorization q :=
      (Nat.factorization_le_iff_dvd hm0 hN0).mpr hmN q
    have hNp_fac : (N / p).factorization q = N.factorization q - (if q = p then 1 else 0) := by
      have hpN_dvd : p ∣ N := Nat.dvd_of_mem_primeFactors hpN
      rw [Nat.factorization_div hpN_dvd]
      simp [Nat.Prime.factorization hp, Finsupp.single_apply, eq_comm]
    rw [hNp_fac]
    by_cases hqp : q = p
    · subst hqp
      have hne := hall m hm
      simp only [↓reduceIte]; omega
    · simp only [hqp, ↓reduceIte, Nat.sub_zero]; exact hleN
  have hN_dvd : N ∣ N / p := Finset.lcm_dvd fun m hm => hdvd_Np m hm
  have hN_le : N ≤ N / p := Nat.le_of_dvd
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) (Nat.dvd_of_mem_primeFactors hpN)) hp.pos) hN_dvd
  have hdiv_lt : N / p < N := Nat.div_lt_self (Nat.pos_of_ne_zero hN0) hp.one_lt
  omega

/-- Translating a normalized minimal covering system `A` to a minimal hyperplane cover of `CoordIdx N`. -/
lemma minimalSys_to_minCover {A : Finset (ℕ × ℤ)} (hA : MinimalSys A) :
    let N := (A.image Prod.fst).lcm id
    0 < N ∧
    (∀ p ∈ A, p.1 ∣ N) ∧
    (A.image fun p => arithHPlane N p.1 p.2).card = A.card ∧
    IsMinCover (A.image fun p => arithHPlane N p.1 p.2) ∧
    (∀ v : CoordIdx N, ∃ H ∈ A.image fun p => arithHPlane N p.1 p.2, (H v).isSome) := by
  intro N
  have hNpos : 0 < N := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have := Finset.lcm_eq_zero_iff.mp h0
    obtain ⟨m, hm, hm0⟩ := this
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    have := (hA.1 p hp).1
    simp at hm0; omega
  have hdvdN : ∀ p ∈ A, p.1 ∣ N := fun p hp =>
    Finset.dvd_lcm (Finset.mem_image_of_mem Prod.fst hp)
  have hinj : Set.InjOn (fun p : ℕ × ℤ => arithHPlane N p.1 p.2) A := by
    intro p hp q hq heq
    dsimp only at heq
    by_contra hne
    obtain ⟨z, hz1, hz2⟩ := hA.2.2 p hp
    have hmemp : (arithHPlane N p.1 p.2).mem (crtDigitMap N z) :=
      (modEq_iff_mem_arithHPlane hNpos (by have := (hA.1 p hp).1; omega) (hdvdN p hp) p.2 z).mp hz1
    rw [heq] at hmemp
    exact hz2 q hq (fun h => hne h.symm)
      ((modEq_iff_mem_arithHPlane hNpos (by have := (hA.1 q hq).1; omega) (hdvdN q hq) q.2 z).mpr hmemp)
  refine ⟨hNpos, hdvdN, Finset.card_image_of_injOn hinj, ⟨?_, ?_⟩, ?_⟩
  · intro x
    obtain ⟨z, rfl⟩ := crtDigitMap_surjective x
    obtain ⟨p, hp, hcong⟩ := hA.2.1 z
    exact ⟨arithHPlane N p.1 p.2, Finset.mem_image_of_mem _ hp,
      (modEq_iff_mem_arithHPlane hNpos (by have := (hA.1 p hp).1; omega) (hdvdN p hp) p.2 z).mp hcong⟩
  · intro H hH
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨z, hz1, hz2⟩ := hA.2.2 p hp
    refine ⟨crtDigitMap N z,
      (modEq_iff_mem_arithHPlane hNpos (by have := (hA.1 p hp).1; omega) (hdvdN p hp) p.2 z).mp hz1, ?_⟩
    intro H' hH' hne hmem'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hH'
    have hqp : q ≠ p := fun h => hne (by rw [h])
    exact hz2 q hq hqp
      ((modEq_iff_mem_arithHPlane hNpos (by have := (hA.1 q hq).1; omega) (hdvdN q hq) q.2 z).mpr hmem')
  · intro v
    rcases mem_primeCoords.mp v.2 with ⟨hpN, hjlt⟩
    have hMpos : ∀ m ∈ A.image Prod.fst, 0 < m := by
      intro m hm
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
      have := (hA.1 p hp).1; omega
    obtain ⟨m, hm, hmfac⟩ := exists_mem_factorization_eq_lcm hMpos hpN
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    change p.1.factorization v.1.1 = N.factorization v.1.1 at hmfac
    refine ⟨arithHPlane N p.1 p.2, Finset.mem_image_of_mem _ hp, ?_⟩
    simp [arithHPlane, hmfac, hjlt]

/-- Sum of `v.1 - 1` over `primeCoords N` equals `∑ p ∈ N.primeFactors, N.factorization p * (p - 1)`. -/
lemma sum_primeCoords_sub_one (N : ℕ) :
    ∑ v ∈ primeCoords N, (v.1 - 1) = ∑ p ∈ N.primeFactors, N.factorization p * (p - 1) := by
  unfold primeCoords
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    simp [Finset.sum_const, smul_eq_mul]
  · intro p _ q _ hne
    change Disjoint ((Finset.range (N.factorization p)).image fun j => (p, j))
      ((Finset.range (N.factorization q)).image fun j => (q, j))
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨j2, _, h⟩ := Finset.mem_image.mp hv2
    exact hne (Prod.mk.inj h).1.symm


end CRTBoxTranslation
end Erdos1189BBMST

/-! Wrapper generalizing the credited PR's distinct-modulus application
to ANY minimal system of modulus/residue pairs, including repeated moduli.
The generic proof above is external, credited ingredient code. -/
namespace BalancedPeriod
open Erdos1189BBMST

def budget (N : ℕ) : ℕ := ∑ p ∈ N.primeFactors, N.factorization p * (p - 1)

lemma minimal_system_budget {A : Finset (ℕ × ℤ)} (hA : MinimalSys A) :
    let N := (A.image Prod.fst).lcm id
    0 < N ∧ 1 + budget N ≤ A.card := by
  obtain ⟨hNpos, _, hcard, hmin, hact⟩ := minimalSys_to_minCover hA
  have hsb := simpson_product_bound (fun v => coordVal_card_ge_two v) hmin hact
  rw [hcard] at hsb
  have hsum : ∑ v : CoordIdx ((A.image Prod.fst).lcm id),
      (Fintype.card (CoordVal ((A.image Prod.fst).lcm id) v) - 1) =
      ∑ v ∈ primeCoords ((A.image Prod.fst).lcm id), (v.1 - 1) := by
    simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort (primeCoords ((A.image Prod.fst).lcm id)) (fun v => v.1 - 1)
  rw [hsum, sum_primeCoords_sub_one] at hsb
  exact ⟨hNpos, hsb⟩

end BalancedPeriod

/-!
Own strict period-gap refinement for the balanced-root argument.
Uses: #28889
The weak product-vs-budget estimate follows @gdyan2022's merged PR#28889,
https://github.com/lefttosolve2/open-math-agents/pull/28889 .
Underlying known result: R.J.Simpson, Regular coverings of the integers
by arithmetic progressions, Acta Arith.45(1985)145–152,
DOI10.4064/aa-45-2-145-152, REFEREED. The strict3/4 estimate below is our
elementary argument. This is an ingredient, not an OMA root proof.
-/
namespace BalancedPeriodGap

def budget (N : ℕ) : ℕ := ∑ p ∈ N.primeFactors, N.factorization p * (p - 1)

lemma prime_product (N : ℕ) (hN : N ≠ 0) :
    N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
  have hh := Nat.prod_factorization_pow_eq_self hN
  simpa [Finsupp.prod, Nat.support_factorization] using hh.symm

lemma le_two_pow_sub_one (p : ℕ) : 1 ≤ p → p ≤ 2 ^ (p - 1) := by
  induction p with
  | zero => omega
  | succ p ih =>
    intro hp
    cases p with
    | zero => norm_num
    | succ p =>
      have hh := ih (by omega)
      simp only [Nat.add_sub_cancel] at hh ⊢
      rw [pow_succ]
      omega

lemma weak_budget_bound (N : ℕ) (hN : N ≠ 0) : N ≤ 2 ^ budget N := by
  calc
    N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := prime_product N hN
    _ ≤ ∏ p ∈ N.primeFactors, (2 ^ (p - 1)) ^ N.factorization p :=
      Finset.prod_le_prod' fun p hp => Nat.pow_le_pow_left
        (le_two_pow_sub_one p (Nat.prime_of_mem_primeFactors hp).one_le) _
    _ = ∏ p ∈ N.primeFactors, 2 ^ (N.factorization p * (p - 1)) := by
      apply Finset.prod_congr rfl
      intro p _
      rw [← pow_mul, mul_comm]
    _ = 2 ^ budget N := by rw [Finset.prod_pow_eq_pow_sum]; rfl

lemma four_mul_le_three_mul_two_pow (p : ℕ) : 3 ≤ p → 4 * p ≤ 3 * 2 ^ (p - 1) := by
  induction p with
  | zero => omega
  | succ p ih =>
    intro hp
    by_cases hp2 : p = 2
    · subst p; norm_num
    have hp3 : 3 ≤ p := by omega
    have hh := ih hp3
    have he : 2 ^ p = 2 ^ (p - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    simp only [Nat.add_sub_cancel]
    rw [he]
    omega

lemma four_mul_prime_power_le (p e : ℕ) (hp : 3 ≤ p) (he : 0 < e) :
    4 * p ^ e ≤ 3 * 2 ^ (e * (p - 1)) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have hstrong := four_mul_le_three_mul_two_pow p hp
  have hweak := le_two_pow_sub_one p (by omega)
  have hpow := Nat.pow_le_pow_left hweak t
  rw [show (t + 1) * (p - 1) = (p - 1) * (t + 1) by ring, pow_mul, pow_succ, pow_succ]
  calc
    4 * (p ^ t * p) = (4 * p) * p ^ t := by ring
    _ ≤ (3 * 2 ^ (p - 1)) * (2 ^ (p - 1)) ^ t := Nat.mul_le_mul hstrong hpow
    _ = _ := by ring

lemma strict_budget_bound_of_odd_prime (N p : ℕ) (hN : N ≠ 0)
    (hp : Nat.Prime p) (hdiv : p ∣ N) (hodd : Odd p) :
    4 * N ≤ 3 * 2 ^ budget N := by
  have hp3 : 3 ≤ p := by
    have hh := hp.two_le
    have hne : p ≠ 2 := by intro h; subst p; obtain ⟨k, hk⟩ := hodd; omega
    omega
  have hmem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdiv, hN⟩
  have hep : 0 < N.factorization p := Nat.Prime.factorization_pos_of_dvd hp hN hdiv
  have hrest : (∏ q ∈ N.primeFactors.erase p, q ^ N.factorization q) ≤
      ∏ q ∈ N.primeFactors.erase p, 2 ^ (N.factorization q * (q - 1)) := by
    apply Finset.prod_le_prod'
    intro q hq
    have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
    have hh := Nat.pow_le_pow_left (le_two_pow_sub_one q hprime.one_le) (N.factorization q)
    simpa only [← pow_mul, mul_comm] using hh
  have hsplit : N = p ^ N.factorization p *
      ∏ q ∈ N.primeFactors.erase p, q ^ N.factorization q :=
    (prime_product N hN).trans (Finset.mul_prod_erase N.primeFactors _ hmem).symm
  calc
    4 * N = (4 * p ^ N.factorization p) *
        (∏ q ∈ N.primeFactors.erase p, q ^ N.factorization q) := by nlinarith [hsplit]
    _ ≤ (3 * 2 ^ (N.factorization p * (p - 1))) *
        (∏ q ∈ N.primeFactors.erase p, 2 ^ (N.factorization q * (q - 1))) :=
      Nat.mul_le_mul (four_mul_prime_power_le p _ hp3 hep) hrest
    _ = 3 * 2 ^ budget N := by
      rw [Finset.prod_pow_eq_pow_sum, mul_assoc, ← pow_add]
      congr 2
      exact Finset.add_sum_erase N.primeFactors (fun q => N.factorization q * (q - 1)) hmem

lemma maximum_or_three_quarters (N B : ℕ) (hN : N ≠ 0) (hb : budget N ≤ B) :
    N = 2 ^ B ∨ 4 * N ≤ 3 * 2 ^ B := by
  obtain ⟨e, he⟩ | ⟨p, hp, hd, ho⟩ := Nat.eq_two_pow_or_exists_odd_prime_and_dvd N
  · have hweak : N ≤ 2 ^ B := (weak_budget_bound N hN).trans
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hb)
    by_cases hEq : N = 2 ^ B
    · exact Or.inl hEq
    right
    have heB : e < B := by
      rw [he] at hweak
      have hh : e ≤ B := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hweak
      have hne : e ≠ B := by intro h; exact hEq (he.trans (by rw [h]))
      omega
    have hdouble : 2 * N ≤ 2 ^ B := by
      rw [he, ← pow_succ']
      exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    omega
  · right
    exact (strict_budget_bound_of_odd_prime N p hN hp hd ho).trans
      (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hb))

end BalancedPeriodGap

namespace BalancedCoset
open Erdos1189BBMST

variable {d : ℕ} (w : ℤ → Fin d) (g : Fin d → ℕ) (r : Fin d → ℤ)

/-- Each letter occupies exactly one arithmetic progression. -/
def CosetCode : Prop := ∀ i n, w n = i ↔ n ≡ r i [ZMOD g i]

lemma gaps_gt_one (hd : 2 ≤ d) (hg : ∀ i, 0 < g i)
    (hw : CosetCode w g r) (i : Fin d) : 1 < g i := by
  classical
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨j, hji⟩ := exists_ne i
  by_contra hi
  have he : g i = 1 := by have := hg i; omega
  have hwi : w (r j) = i := (hw i (r j)).mpr (by simp [he, Int.ModEq])
  have hwj : w (r j) = j := (hw j (r j)).mpr Int.ModEq.rfl
  exact hji (hwj.symm.trans hwi)

def pair (i : Fin d) : ℕ × ℤ := (g i, r i % (g i : ℤ))
def family : Finset (ℕ × ℤ) := Finset.univ.image (pair g r)

lemma mem_pair_iff (i : Fin d) (z : ℤ) :
    z ≡ (pair g r i).2 [ZMOD (pair g r i).1] ↔ z ≡ r i [ZMOD g i] := by
  exact ⟨fun h => h.trans (Int.mod_modEq _ _),
    fun h => h.trans (Int.mod_modEq _ _).symm⟩

lemma pair_injective (hw : CosetCode w g r) : Function.Injective (pair g r) := by
  intro i j hij
  have hi : w (r i) = i := (hw i (r i)).mpr Int.ModEq.rfl
  have hc : r i ≡ (pair g r j).2 [ZMOD (pair g r j).1] := by
    rw [← hij]
    exact (mem_pair_iff g r i (r i)).mpr Int.ModEq.rfl
  exact hi.symm.trans ((hw j (r i)).mpr ((mem_pair_iff g r j (r i)).mp hc))

lemma minimal_family (hd : 2 ≤ d) (hg : ∀ i, 0 < g i)
    (hw : CosetCode w g r) : MinimalSys (family g r) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    refine ⟨gaps_gt_one w g r hd hg hw i, ?_, ?_⟩
    · exact Int.emod_nonneg _ (by exact_mod_cast (hg i).ne')
    · exact Int.emod_lt_of_pos _ (by exact_mod_cast hg i)
  · intro z
    refine ⟨pair g r (w z), Finset.mem_image.mpr ⟨w z, Finset.mem_univ _, rfl⟩, ?_⟩
    exact (mem_pair_iff g r (w z) z).mpr ((hw (w z) z).mp rfl)
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    refine ⟨r i, (mem_pair_iff g r i (r i)).mpr Int.ModEq.rfl, ?_⟩
    intro q hq hqi hqz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    have hi : w (r i) = i := (hw i (r i)).mpr Int.ModEq.rfl
    have hj : w (r i) = j := (hw j (r i)).mpr ((mem_pair_iff g r j (r i)).mp hqz)
    exact hqi (congrArg (pair g r) (hj.symm.trans hi))

lemma period_budget (hd : 2 ≤ d) (hg : ∀ i, 0 < g i)
    (hw : CosetCode w g r) :
    let N := Finset.univ.lcm g
    0 < N ∧ BalancedPeriod.budget N ≤ d - 1 := by
  classical
  have hA := minimal_family w g r hd hg hw
  have hB := BalancedPeriod.minimal_system_budget hA
  have hcard : (family g r).card = d := by
    rw [family, Finset.card_image_of_injective _ (pair_injective w g r hw)]
    simp
  have hlcm : ((family g r).image Prod.fst).lcm id = Finset.univ.lcm g := by
    simp only [family, Finset.image_image, Finset.lcm_image]
    rfl
  rw [hlcm, hcard] at hB
  exact ⟨hB.1, by omega⟩

lemma period_maximum_or_gap (hd : 2 ≤ d) (hg : ∀ i, 0 < g i)
    (hw : CosetCode w g r) :
    let N := Finset.univ.lcm g
    N = 2 ^ (d - 1) ∨ 4 * N ≤ 3 * 2 ^ (d - 1) := by
  have hb := period_budget w g r hd hg hw
  exact BalancedPeriodGap.maximum_or_three_quarters _ _ hb.1.ne'
    (by simpa [BalancedPeriodGap.budget, BalancedPeriod.budget] using hb.2)

lemma code_periodic (hg : ∀ i, 0 < g i) (hw : CosetCode w g r) :
    Function.Periodic w ((Finset.univ.lcm g : ℕ) : ℤ) := by
  classical
  intro z
  have hi : z ≡ r (w z) [ZMOD g (w z)] := (hw (w z) z).mp rfl
  apply (hw (w z) _).mpr
  have hd : (g (w z) : ℤ) ∣ ((Finset.univ.lcm g : ℕ) : ℤ) := by
    exact_mod_cast (Finset.dvd_lcm (f := g) (Finset.mem_univ (w z)))
  have hzero : ((Finset.univ.lcm g : ℕ) : ℤ) ≡ 0 [ZMOD g (w z)] := Int.modEq_zero_iff_dvd.mpr hd
  simpa using hi.add hzero

lemma singleton_period (hw : CosetCode w g r) (hd : d = 1) :
    Finset.univ.lcm g = 1 := by
  subst d
  have hconstant : ∀ n, w n = 0 := fun _ => Subsingleton.elim _ _
  have h0 := (hw 0 0).mp (hconstant 0)
  have h1 := (hw 0 1).mp (hconstant 1)
  have hc : (g 0 : ℤ) ∣ 1 := by
    have hm : (1 : ℤ) ≡ 0 [ZMOD g 0] := h1.trans h0.symm
    exact Int.modEq_zero_iff_dvd.mp hm
  have hg0 : g 0 = 1 := Nat.dvd_one.mp (by exact_mod_cast hc)
  simp [hg0]

lemma period_maximum_or_gap_nonempty (hd : 1 ≤ d) (hg : ∀ i, 0 < g i)
    (hw : CosetCode w g r) :
    let N := Finset.univ.lcm g
    N = 2 ^ (d - 1) ∨ 4 * N ≤ 3 * 2 ^ (d - 1) := by
  by_cases h2 : 2 ≤ d
  · exact period_maximum_or_gap w g r h2 hg hw
  have hd1 : d = 1 := by omega
  exact Or.inl (by simpa [hd1] using singleton_period w g r hw hd1)

end BalancedCoset

namespace BalancedPeriodGap

lemma product_maximum_or_gap (P Q B C T : ℕ) (hBC : B + C ≤ T)
    (hP : P = 2 ^ B ∨ 4 * P ≤ 3 * 2 ^ B)
    (hQ : Q = 2 ^ C ∨ 4 * Q ≤ 3 * 2 ^ C) :
    (P = 2 ^ B ∧ Q = 2 ^ C ∧ B + C = T) ∨
      4 * (P * Q) ≤ 3 * 2 ^ T := by
  have hPweak : P ≤ 2 ^ B := by rcases hP with h | h <;> omega
  have hQweak : Q ≤ 2 ^ C := by rcases hQ with h | h <;> omega
  have hpower : 2 ^ B * 2 ^ C ≤ 2 ^ T := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hBC
  rcases hP with hp | hp
  · rcases hQ with hq | hq
    · by_cases hEq : B + C = T
      · exact Or.inl ⟨hp, hq, hEq⟩
      right
      have hstrict : B + C + 1 ≤ T := by omega
      have hdouble : 2 * (P * Q) ≤ 2 ^ T := by
        rw [hp, hq, ← pow_add, ← pow_succ']
        exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hstrict
      omega
    · right
      calc
        4 * (P * Q) = P * (4 * Q) := by ring
        _ ≤ 2 ^ B * (3 * 2 ^ C) := Nat.mul_le_mul hPweak hq
        _ = 3 * (2 ^ B * 2 ^ C) := by ring
        _ ≤ 3 * 2 ^ T := Nat.mul_le_mul_left 3 hpower
  · right
    calc
      4 * (P * Q) = (4 * P) * Q := by ring
      _ ≤ (3 * 2 ^ B) * 2 ^ C := Nat.mul_le_mul hp hQweak
      _ = 3 * (2 ^ B * 2 ^ C) := by ring
      _ ≤ 3 * 2 ^ T := Nat.mul_le_mul_left 3 hpower

lemma alphabet_product_maximum_or_gap (P Q d e δ : ℕ)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hδ : 1 ≤ δ) (hde : d + e ≤ 2 * δ)
    (hP : P = 2 ^ (d - 1) ∨ 4 * P ≤ 3 * 2 ^ (d - 1))
    (hQ : Q = 2 ^ (e - 1) ∨ 4 * Q ≤ 3 * 2 ^ (e - 1)) :
    (P = 2 ^ (d - 1) ∧ Q = 2 ^ (e - 1) ∧ d + e = 2 * δ) ∨
      4 * (P * Q) ≤ 3 * (2 ^ (δ - 1)) ^ 2 := by
  have hsum : d - 1 + (e - 1) ≤ 2 * (δ - 1) := by omega
  rcases product_maximum_or_gap P Q (d - 1) (e - 1) (2 * (δ - 1)) hsum hP hQ with hm | hg
  · exact Or.inl ⟨hm.1, hm.2.1, by omega⟩
  · right
    simpa only [mul_comm 2 (δ - 1), pow_mul] using hg

end BalancedPeriodGap

namespace BalancedReturn

/-- A small normalized coloured exponent leaves only maximal colour periods
using every allowed letter. No Hubert representation is assumed here. -/
lemma small_colored_forces_maximal_periods {A : Type*} (P Q d e δ : ℕ)
    (hP : 0 < P) (hQ : 0 < Q) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hδ : 1 ≤ δ) (hde : d + e ≤ 2 * δ)
    (hPB : P = 2 ^ (d - 1) ∨ 4 * P ≤ 3 * 2 ^ (d - 1))
    (hQB : Q = 2 ^ (e - 1) ∨ 4 * Q ≤ 3 * 2 ^ (e - 1))
    (theta x : ℝ) (hirr : Irrational theta) (htheta : theta < 1)
    (zero one : ℤ → A) (hz : Function.Periodic zero (P : ℤ))
    (ho : Function.Periodic one (Q : ℤ))
    (hE : asymptoticExponent (color theta x zero one) <
      ENNReal.ofReal (1 + ((8 : ℝ) / 3) / ((2 : ℝ) ^ (δ - 1)) ^ 2)) :
    P = 2 ^ (d - 1) ∧ Q = 2 ^ (e - 1) ∧ d + e = 2 * δ ∧
      BalancedCF.GoldenEquivalent (transformedSlope P Q theta) := by
  have hPQ : 0 < (P : ℝ) * (Q : ℝ) := by positivity
  have hH : 0 < ((2 : ℝ) ^ (δ - 1)) ^ 2 := by positivity
  have hprod := BalancedPeriodGap.alphabet_product_maximum_or_gap P Q d e δ
    hd he hδ hde hPB hQB
  have hmax : P = 2 ^ (d - 1) ∧ Q = 2 ^ (e - 1) ∧ d + e = 2 * δ := by
    rcases hprod with hm | hg
    · exact hm
    exfalso
    have hgr : 4 * ((P : ℝ) * (Q : ℝ)) ≤ 3 * ((2 : ℝ) ^ (δ - 1)) ^ 2 := by
      exact_mod_cast hg
    have hcompare : (8 / 3 : ℝ) / ((2 : ℝ) ^ (δ - 1)) ^ 2 ≤
        2 / ((P : ℝ) * (Q : ℝ)) := by
      apply (div_le_div_iff₀ hH hPQ).mpr
      nlinarith
    have hlower := colored_two_over_product_lower_bound P Q hP hQ theta x hirr htheta
      zero one hz ho
    exact (not_lt_of_ge ((ENNReal.ofReal_le_ofReal (by linarith :
      1 + (8 / 3 : ℝ) / ((2 : ℝ) ^ (δ - 1)) ^ 2 ≤
        1 + 2 / ((P : ℝ) * (Q : ℝ)))).trans hlower)) hE
  have hproduct : (P : ℝ) * (Q : ℝ) = ((2 : ℝ) ^ (δ - 1)) ^ 2 := by
    rw [hmax.1, hmax.2.1]
    push_cast
    rw [← pow_add, ← pow_mul]
    congr 1
    omega
  refine ⟨hmax.1, hmax.2.1, hmax.2.2, ?_⟩
  apply golden_cover_of_colored_exponent_lt P Q hP hQ theta x hirr htheta zero one hz ho
  apply lt_of_lt_of_le hE
  apply ENNReal.ofReal_le_ofReal
  rw [hproduct]
  have hc : (8 / 3 : ℝ) ≤ 11 / 4 := by norm_num
  simpa only [add_comm] using add_le_add_left (div_le_div_of_nonneg_right hc hH.le) 1

end BalancedReturn

namespace BalancedFib

/-- A primitive-index sublattice described by an integral unimodular basis.
The coordinate order is (constant coefficient, phi coefficient). -/
def unimodularLattice (J r s t u : ℤ) : Set ℝ :=
  {z | ∃ a b : ℤ, z = (a : ℝ) * evalGolden (r, s) +
    (J : ℝ) * (b : ℝ) * evalGolden (t, u)}

lemma unimodularLattice_eq_kernel (J r s t u : ℤ)
    (hdet : r * u - s * t = 1 ∨ r * u - s * t = -1) :
    unimodularLattice J r s t u = kernelSet J s (-r) := by
  ext z
  constructor
  · rintro ⟨a, b, hz⟩
    refine ⟨a * r + J * b * t, a * s + J * b * u, ?_, ?_⟩
    · have he : s * (a * r + J * b * t) + -r * (a * s + J * b * u) =
          J * (b * (s * t - r * u)) := by ring
      rw [he]
      exact dvd_mul_right _ _
    · rw [hz]
      simp only [evalGolden, Int.cast_add, Int.cast_mul]
      ring
  · rintro ⟨x, y, hxy, hz⟩
    obtain ⟨b, hb⟩ := hxy
    rcases hdet with hdet | hdet
    · refine ⟨u * x - t * y, -b, ?_⟩
      have hx : (u * x - t * y) * r + J * -b * t = x := by
        linear_combination x * hdet + t * hb
      have hy : (u * x - t * y) * s + J * -b * u = y := by
        linear_combination y * hdet + u * hb
      rw [hz]
      calc
        evalGolden (x, y) = evalGolden ((u * x - t * y) * r + J * -b * t,
            (u * x - t * y) * s + J * -b * u) := by rw [hx, hy]
        _ = _ := by
          simp only [evalGolden, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_neg]
          ring
    · refine ⟨-(u * x - t * y), b, ?_⟩
      have hx : -(u * x - t * y) * r + J * b * t = x := by
        linear_combination -x * hdet - t * hb
      have hy : -(u * x - t * y) * s + J * b * u = y := by
        linear_combination -y * hdet - u * hb
      rw [hz]
      calc
        evalGolden (x, y) = evalGolden (-(u * x - t * y) * r + J * b * t,
            -(u * x - t * y) * s + J * b * u) := by rw [hx, hy]
        _ = _ := by
          simp only [evalGolden, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_neg]
          ring

lemma primitive_row_of_unimodular (r s t u : ℤ)
    (hdet : r * u - s * t = 1 ∨ r * u - s * t = -1) : Odd s ∨ Odd (-r) := by
  by_contra hn
  push_neg at hn
  have hs : Even s := Int.not_odd_iff_even.mp hn.1
  have hr : Even r := by simpa using (Int.not_odd_iff_even.mp hn.2)
  have he : Even (r * u - s * t) := (hr.mul_right u).sub (hs.mul_right t)
  rcases hdet with h | h <;> rw [h] at he <;> norm_num at he

lemma unimodular_lattice_two_forms (r s t u : ℤ)
    (hdet : r * u - s * t = 1 ∨ r * u - s * t = -1)
    (e : ℕ) (he : 0 < e) :
    ∃ v : Bool, ∃ n : ℕ, (e = 1 → v = false) ∧ ∀ z : ℝ,
      (z ∈ unimodularLattice ((4 : ℤ) ^ e) r s t u ↔
        Real.goldenRatio ^ n * z ∈ representativeLattice ((4 : ℤ) ^ e) v) := by
  rw [unimodularLattice_eq_kernel _ _ _ _ _ hdet]
  exact golden_lattice_two_forms s (-r) (primitive_row_of_unimodular r s t u hdet) e he

end BalancedFib

namespace BalancedFib

/-- The integer lattice generated by 1 and a frequency. -/
def frequencyLattice (theta : ℝ) : Set ℝ :=
  {z | ∃ k l : ℤ, z = (k : ℝ) + (l : ℝ) * theta}

lemma transformed_ratio_scale {P Q theta A B : ℝ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (ht : theta ≠ 1) (hA : A ≠ 0)
    (hbeta : P * theta / (Q * (1 - theta)) = B / A) :
    (P * A + Q * B) * theta = Q * B ∧ P * A + Q * B ≠ 0 := by
  have hd : Q * (1 - theta) ≠ 0 := mul_ne_zero hQ (sub_ne_zero.mpr ht.symm)
  have hprod := (div_eq_div_iff hd hA).mp hbeta
  have hrel : (P * A + Q * B) * theta = Q * B := by
    linear_combination hprod
  refine ⟨hrel, ?_⟩
  intro hzero
  have hzeroB : Q * B = 0 := by rw [hzero, zero_mul] at hrel; exact hrel.symm
  have hzeroA : P * A = 0 := by linarith
  exact (mul_ne_zero hP hA) hzeroA

lemma frequency_lattice_to_unimodular (J r s t u : ℤ) (theta : ℝ)
    (hscale : evalGolden (r, s) + (J : ℝ) * evalGolden (t, u) ≠ 0)
    (hrel : (evalGolden (r, s) + (J : ℝ) * evalGolden (t, u)) * theta =
      (J : ℝ) * evalGolden (t, u)) (z : ℝ) :
    z ∈ frequencyLattice theta ↔
      (evalGolden (r, s) + (J : ℝ) * evalGolden (t, u)) * z ∈
        unimodularLattice J r s t u := by
  constructor
  · rintro ⟨k, l, rfl⟩
    refine ⟨k, k + l, ?_⟩
    calc
      _ = (k : ℝ) * (evalGolden (r, s) + (J : ℝ) * evalGolden (t, u)) +
          (l : ℝ) * ((evalGolden (r, s) + (J : ℝ) * evalGolden (t, u)) * theta) := by ring
      _ = _ := by rw [hrel]; push_cast; ring
  · rintro ⟨k, l, hz⟩
    refine ⟨k, l - k, ?_⟩
    apply mul_left_cancel₀ hscale
    calc
      _ = (k : ℝ) * evalGolden (r, s) + (J : ℝ) * (l : ℝ) * evalGolden (t, u) := hz
      _ = (k : ℝ) * (evalGolden (r, s) + (J : ℝ) * evalGolden (t, u)) +
          ((l - k : ℤ) : ℝ) * ((evalGolden (r, s) + (J : ℝ) * evalGolden (t, u)) * theta) := by
        rw [hrel]; push_cast; ring
      _ = _ := by ring

lemma frequency_lattice_two_forms (r s t u : ℤ) (theta : ℝ)
    (hdet : r * u - s * t = 1 ∨ r * u - s * t = -1)
    (e : ℕ) (he : 0 < e)
    (hscale : evalGolden (r, s) + (↑((4 : ℤ) ^ e) : ℝ) * evalGolden (t, u) ≠ 0)
    (hrel : (evalGolden (r, s) + (↑((4 : ℤ) ^ e) : ℝ) * evalGolden (t, u)) * theta =
      (↑((4 : ℤ) ^ e) : ℝ) * evalGolden (t, u)) :
    ∃ v : Bool, ∃ n : ℕ, (e = 1 → v = false) ∧ ∀ z : ℝ,
      (z ∈ frequencyLattice theta ↔
        Real.goldenRatio ^ n * ((evalGolden (r, s) + (↑((4 : ℤ) ^ e) : ℝ) *
          evalGolden (t, u)) * z) ∈ representativeLattice ((4 : ℤ) ^ e) v) := by
  obtain ⟨v, n, hv, hn⟩ := unimodular_lattice_two_forms r s t u hdet e he
  refine ⟨v, n, hv, fun z => ?_⟩
  exact (frequency_lattice_to_unimodular ((4 : ℤ) ^ e) r s t u theta hscale hrel z).trans (hn _)

end BalancedFib

namespace BalancedFib

lemma frequencyLattice_one_sub (theta : ℝ) :
    frequencyLattice theta = frequencyLattice (1 - theta) := by
  ext z
  constructor
  · rintro ⟨k, l, hz⟩
    refine ⟨k + l, -l, ?_⟩
    rw [hz]
    push_cast
    ring
  · rintro ⟨k, l, hz⟩
    refine ⟨k + l, -l, ?_⟩
    rw [hz]
    push_cast
    ring

/-- The actual frequency lattice of a dyadic-ratio golden cover, with either
assignment of the two colour periods, has one of the classified two forms. -/
lemma golden_dyadic_ratio_lattice_forms (theta : ℝ) (ht : theta ≠ 1)
    (e : ℕ) (he : 0 < e)
    (hgold : BalancedCF.GoldenEquivalent
        (theta / ((↑((4 : ℤ) ^ e) : ℝ) * (1 - theta))) ∨
      BalancedCF.GoldenEquivalent
        ((↑((4 : ℤ) ^ e) : ℝ) * theta / (1 - theta))) :
    ∃ S : ℝ, S ≠ 0 ∧ ∃ v : Bool, ∃ n : ℕ,
      (e = 1 → v = false) ∧ ∀ z : ℝ,
        (z ∈ frequencyLattice theta ↔ Real.goldenRatio ^ n * (S * z) ∈
          representativeLattice ((4 : ℤ) ^ e) v) := by
  have hJ : (↑((4 : ℤ) ^ e) : ℝ) ≠ 0 := by positivity
  rcases hgold with hgold | hgold
  · obtain ⟨a, b, c, d, hdet, hden, hbeta⟩ := hgold
    have hden' : evalGolden (d, c) ≠ 0 := by simpa [evalGolden, add_comm] using hden
    have hbeta' : 1 * theta / ((↑((4 : ℤ) ^ e) : ℝ) * (1 - theta)) =
        evalGolden (b, a) / evalGolden (d, c) := by
      simpa [evalGolden, add_comm] using hbeta
    have hr := transformed_ratio_scale (by norm_num : (1 : ℝ) ≠ 0) hJ ht hden' hbeta'
    have hdet' : d * a - c * b = 1 ∨ d * a - c * b = -1 := by
      simpa only [mul_comm] using hdet
    obtain ⟨v, n, hv, hn⟩ := frequency_lattice_two_forms d c b a theta hdet' e he
      (by simpa using hr.2) (by simpa using hr.1)
    exact ⟨evalGolden (d, c) + (↑((4 : ℤ) ^ e) : ℝ) * evalGolden (b, a),
      by simpa using hr.2, v, n, hv, hn⟩
  · obtain ⟨a, b, c, d, hdet, hden, hbeta⟩ := hgold
    have hden' : evalGolden (d, c) ≠ 0 := by simpa [evalGolden, add_comm] using hden
    have hbeta' : (↑((4 : ℤ) ^ e) : ℝ) * theta / (1 * (1 - theta)) =
        evalGolden (b, a) / evalGolden (d, c) := by
      simpa [evalGolden, add_comm] using hbeta
    have hr := transformed_ratio_scale hJ (by norm_num : (1 : ℝ) ≠ 0) ht hden' hbeta'
    let S := evalGolden (b, a) + (↑((4 : ℤ) ^ e) : ℝ) * evalGolden (d, c)
    have hSnz : S ≠ 0 := by simpa [S, add_comm] using hr.2
    have hrel : S * (1 - theta) = (↑((4 : ℤ) ^ e) : ℝ) * evalGolden (d, c) := by
      dsimp [S]
      linear_combination -hr.1
    have hdet' : b * c - a * d = 1 ∨ b * c - a * d = -1 := by
      rcases hdet with h | h
      · right; linear_combination -h
      · left; linear_combination -h
    obtain ⟨v, n, hv, hn⟩ := frequency_lattice_two_forms b a d c (1 - theta) hdet' e he hSnz hrel
    refine ⟨S, hSnz, v, n, hv, fun z => ?_⟩
    rw [frequencyLattice_one_sub theta]
    exact hn z

end BalancedFib


namespace BalancedPeriodGap

lemma maximal_alphabet_period_ratio (P Q d e δ : ℕ)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hde : d + e = 2 * δ)
    (hP : P = 2 ^ (d - 1)) (hQ : Q = 2 ^ (e - 1)) :
    P = Q ∨ ∃ s : ℕ, 0 < s ∧ (Q = P * 4 ^ s ∨ P = Q * 4 ^ s) := by
  by_cases hEq : d = e
  · left; rw [hP, hQ, hEq]
  right
  rcases lt_or_gt_of_ne hEq with hlt | hgt
  · let s := (e - d) / 2
    have hs : 0 < s := by dsimp [s]; omega
    have heq : e = d + 2 * s := by dsimp [s]; omega
    refine ⟨s, hs, Or.inl ?_⟩
    rw [hP, hQ]
    have hi : e - 1 = (d - 1) + 2 * s := by omega
    rw [hi, pow_add, pow_mul]
    norm_num
  · let s := (d - e) / 2
    have hs : 0 < s := by dsimp [s]; omega
    have heq : d = e + 2 * s := by dsimp [s]; omega
    refine ⟨s, hs, Or.inr ?_⟩
    rw [hP, hQ]
    have hi : d - 1 = (e - 1) + 2 * s := by omega
    rw [hi, pow_add, pow_mul]
    norm_num

end BalancedPeriodGap


/-! Own rectangular covolume consequence of Mathlib's Minkowski theorem.
This is only a supporting geometric ingredient for arxiv-2211.11877.
It does not assume any word-classification or return-word theorem. -/
namespace BalancedRectangle
open MeasureTheory Set
open scoped ENNReal

abbrev Plane := Fin 2 → ℝ

def width (T W : ℝ) (i : Fin 2) : ℝ := if i = 0 then T else W

def rectangle (T W : ℝ) : Set Plane :=
  Set.pi Set.univ (fun i => Set.Ioo (-width T W i) (width T W i))

lemma rectangle_iff (T W : ℝ) (z : Plane) :
    z ∈ rectangle T W ↔ |z 0| < T ∧ |z 1| < W := by
  simp [rectangle, width, Set.mem_pi, Fin.forall_fin_two, abs_lt]

lemma rectangle_symmetric (T W : ℝ) :
    ∀ z ∈ rectangle T W, -z ∈ rectangle T W := by
  intro z hz
  simp only [rectangle_iff, Pi.neg_apply, abs_neg] at *
  exact hz

lemma rectangle_convex (T W : ℝ) : Convex ℝ (rectangle T W) :=
  convex_pi (fun _ _ => convex_Ioo _ _)

lemma volume_rectangle {T W : ℝ} (hT : 0 < T) (hW : 0 < W) :
    volume (rectangle T W) = ENNReal.ofReal (4 * T * W) := by
  unfold rectangle
  rw [Real.volume_pi_Ioo]
  simp only [Fin.prod_univ_two, width, ↓reduceIte, Fin.isValue, one_ne_zero]
  rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ T - -T)]
  congr 1
  ring

lemma covolume_bound_of_empty_rectangle (b : Module.Basis (Fin 2) ℝ Plane)
    (T W : ℝ) (hT : 0 < T) (hW : 0 < W)
    (hempty : ∀ z ∈ Submodule.span ℤ (Set.range b),
      |z 0| < T → |z 1| < W → z = 0) :
    T * W ≤ |(Matrix.of b).det| := by
  by_contra hno
  have hlt : |(Matrix.of b).det| < T * W := lt_of_not_ge hno
  let L : AddSubgroup Plane := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  letI : Countable L := inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  have hvol : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ Plane <
      volume (rectangle T W) := by
    rw [ZSpan.volume_fundamentalDomain, volume_rectangle hT hW]
    have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
    rw [hdim]
    have hh : 0 < 4 * T * W := by positivity
    calc
      ENNReal.ofReal |(Matrix.of b).det| * 2 ^ (2 : ℕ) =
          ENNReal.ofReal (4 * |(Matrix.of b).det|) := by
        norm_num [ENNReal.ofReal_mul, abs_nonneg, mul_comm]
      _ < ENNReal.ofReal (4 * T * W) := (ENNReal.ofReal_lt_ofReal_iff hh).mpr (by linarith)
  obtain ⟨z, hz, hzr⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (L := L) (ZSpan.isAddFundamentalDomain' b volume)
      (rectangle_symmetric T W) (rectangle_convex T W) hvol
  have hc := (rectangle_iff T W (z : Plane)).mp hzr
  have hzz : (z : Plane) = 0 := hempty (z : Plane) z.property hc.1 hc.2
  exact hz (Subtype.ext hzz)

end BalancedRectangle

namespace BalancedRectangle

lemma exists_nonzero_rectangle_point (b : Module.Basis (Fin 2) ℝ Plane)
    (T W : ℝ) (hT : 0 < T) (hW : 0 < W)
    (harea : |(Matrix.of b).det| < T * W) :
    ∃ z ∈ Submodule.span ℤ (Set.range b), z ≠ 0 ∧ |z 0| < T ∧ |z 1| < W := by
  by_contra hn
  have hempty : ∀ z ∈ Submodule.span ℤ (Set.range b),
      |z 0| < T → |z 1| < W → z = 0 := by
    intro z hz hx hy
    by_contra hzero
    exact hn ⟨z, hz, hzero, hx, hy⟩
  have hle := covolume_bound_of_empty_rectangle b T W hT hW hempty
  linarith

lemma exists_positive_strip_point (b : Module.Basis (Fin 2) ℝ Plane)
    (W epsilon : ℝ) (hW : 0 < W) (heps : 0 < epsilon)
    (hvertical : ∀ z ∈ Submodule.span ℤ (Set.range b), z 0 = 0 → z = 0) :
    ∃ z ∈ Submodule.span ℤ (Set.range b),
      0 < z 0 ∧ z 0 < |(Matrix.of b).det| / W + epsilon ∧ |z 1| < W := by
  let T := |(Matrix.of b).det| / W + epsilon
  have hT : 0 < T := add_pos_of_nonneg_of_pos (div_nonneg (abs_nonneg _) hW.le) heps
  have harea : |(Matrix.of b).det| < T * W := by
    dsimp [T]
    rw [add_mul, div_mul_cancel₀ _ hW.ne']
    have := mul_pos heps hW
    linarith
  obtain ⟨z, hz, hnz, hx, hy⟩ := exists_nonzero_rectangle_point b T W hT hW harea
  have hx0 : z 0 ≠ 0 := fun h => hnz (hvertical z hz h)
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · refine ⟨-z, Submodule.neg_mem _ hz, by simpa using neg_pos.mpr hneg, ?_, ?_⟩
    · change -z 0 < T
      rw [abs_of_neg hneg] at hx
      exact hx
    · simpa using hy
  · exact ⟨z, hz, hpos, (lt_of_le_of_lt (le_abs_self _) hx), hy⟩

/-- Points in the open error strip cannot have mixed-sign integral
coefficients. This is the eligibility step for the return rectangle. -/
lemma nonnegative_coefficients_of_strip (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (l k : ℤ) (hx : 0 < u * (l : ℝ) + (k : ℝ))
    (hy : |v * (l : ℝ) - (k : ℝ)| < v + 1) :
    0 ≤ l ∧ 0 ≤ k := by
  have hylow := (abs_lt.mp hy).1
  have hyhigh := (abs_lt.mp hy).2
  have hl : 0 ≤ l := by
    by_contra hn
    have hlint : l ≤ -1 := by omega
    have hlreal : (l : ℝ) ≤ -1 := by exact_mod_cast hlint
    have hprod : u * (l : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu.le (by linarith)
    have hkreal : 0 < (k : ℝ) := by linarith
    have hkint : 1 ≤ k := by
      have hkpos : (0 : ℤ) < k := by exact_mod_cast hkreal
      omega
    have hkreal1 : (1 : ℝ) ≤ k := by exact_mod_cast hkint
    have hvl := mul_le_mul_of_nonneg_left hlreal hv.le
    linarith
  have hk : 0 ≤ k := by
    by_contra hn
    have hkint : k ≤ -1 := by omega
    have hkreal : (k : ℝ) ≤ -1 := by exact_mod_cast hkint
    have hlpos : 0 < l := by
      by_contra hnp
      have hlzero : l = 0 := by omega
      simp only [hlzero, Int.cast_zero, mul_zero, zero_add] at hx
      linarith
    have hlint : 1 ≤ l := by omega
    have hlreal : (1 : ℝ) ≤ l := by exact_mod_cast hlint
    have hvl := mul_le_mul_of_nonneg_left hlreal hv.le
    linarith
  exact ⟨hl, hk⟩

end BalancedRectangle


/-!
LICENSE: Apache-2.0; original source copyright retained by its author.
Source author: Tyler B. Hughes / @mathdiscoveries.
Uses: https://github.com/mathdiscoveries/balanced-sequences-critical-exponent
Title: Balanced-Sequence Repetition Threshold Refutation: Exact RTB(7)=6/5,
RTB(9)=8/7, and RTB(10)=9/8; UNREFEREED preprint,
https://doi.org/10.5281/zenodo.24706999 , v4 DOI10.5281/zenodo.24707000.
Frozen source archive SHA256:
9497b92e053634d7b7902567c89daf2e00436ad4f846c38e2a76255a3579b95a.
Only GENERIC mechanical-word balance, count, and three-gap run-bound
ingredients are extracted here. NONE of the author's same-paper headline
RTB7/9/10 target proofs, lower-bound trees or witness files are copied.
Our target is the different infinitely-even ASYMPTOTIC root2211.11877.
The new congruent-return/CF-gap/dyadic-lattice argument is ours.
This extracted ingredient file is NOT our authorship, NOT a root proof,
and NOT submission-ready; exact source hashes are in its provenance JSON.
-/
namespace BalancedRepetitionThreshold

/-- The contiguous factor of length `L` starting at position `i` in an infinite sequence `w`. -/
def factor {α : Type*} (w : ℕ → α) (i L : ℕ) : List α :=
  (List.range L).map (fun j => w (i + j))

/-- The length of `factor w i L` is `L`. -/
theorem length_factor {α : Type*} (w : ℕ → α) (i L : ℕ) :
    (factor w i L).length = L := by
  simp [factor]

/-- Letter count in `factor w i L` expressed via `Finset.filter` on `Finset.range L`. -/
theorem count_factor_eq_card_filter {α : Type*} [DecidableEq α]
    (w : ℕ → α) (a : α) (i L : ℕ) :
    (factor w i L).count a = ((Finset.range L).filter (fun j => w (i + j) = a)).card := by
  induction L with
  | zero =>
    simp [factor]
  | succ L ih =>
    rw [factor, List.range_succ, List.map_append, List.map_singleton, List.count_append,
      List.count_singleton]
    rw [Finset.range_add_one, Finset.filter_insert]
    have hnotmem : L ∉ (Finset.range L).filter (fun j => w (i + j) = a) := by
      simp
    by_cases h : w (i + L) = a
    · simp only [beq_iff_eq, h, ↓reduceIte, Finset.card_insert_of_notMem hnotmem]
      rw [← ih, factor]
    · have hne : (w (i + L) == a) = false := by
        simp [beq_eq_false_iff_ne, h]
      simp only [hne, Bool.false_eq_true, ↓reduceIte, h]
      rw [← ih, factor, add_zero]

/-- A finite word `u` over `Fin d` is 1-balanced if any two factors of equal length differ in the
count of any letter by at most `1`. -/
def IsBalancedList {d : ℕ} (u : List (Fin d)) : Prop :=
  ∀ (a : Fin d) (L i j : ℕ), i + L ≤ u.length → j + L ≤ u.length →
    |(((u.drop i).take L).count a : ℤ) - (((u.drop j).take L).count a : ℤ)| ≤ 1

/-- An infinite sequence `w : ℕ → Fin d` is 1-balanced (Definition 1 across all five printed
papers) if for every letter `a : Fin d`, every length `L : ℕ`, and all start positions `i, j : ℕ`,
the counts of `a` in `factor w i L` and `factor w j L` differ by at most `1`. -/
def IsBalanced {d : ℕ} (w : ℕ → Fin d) : Prop :=
  ∀ (a : Fin d) (L i j : ℕ),
    |((factor w i L).count a : ℤ) - ((factor w j L).count a : ℤ)| ≤ 1

/-- Every prefix of a balanced infinite sequence is a balanced finite word. -/
theorem isBalancedList_prefix_of_isBalanced {d : ℕ} {w : ℕ → Fin d} (hw : IsBalanced w) (n : ℕ) :
    IsBalancedList (factor w 0 n) := by
  intro a L i j hi hj
  rw [length_factor] at hi hj
  have hslice : ∀ s, s + L ≤ n → ((factor w 0 n).drop s).take L = factor w s L := by
    intro s hs
    apply List.ext_getElem
    · simp [factor]; omega
    · intro k hk1 hk2
      simp only [List.getElem_take, List.getElem_drop, factor, List.getElem_map,
        List.getElem_range, zero_add]
  rw [hslice i hi, hslice j hj]
  exact hw a L i j

/-- A sequence `w : ℕ → Fin d` uses all `d` letters of its alphabet. -/
def UsesAllLetters {d : ℕ} (w : ℕ → Fin d) : Prop :=
  ∀ a : Fin d, ∃ i : ℕ, w i = a


end BalancedRepetitionThreshold

namespace BalancedRepetitionThreshold

/-- Mechanical Sturmian sequence of rare-letter frequency `α ∈ (0, 1)`:
`true` represents the rare letter `a`, `false` represents the frequent letter `b`. -/
noncomputable def sturmian (α : ℝ) (n : ℕ) : Bool :=
  decide (⌊((n + 2 : ℕ) : ℝ) * α⌋ - ⌊((n + 1 : ℕ) : ℝ) * α⌋ = 1)

/-- Number of `true` (`a`) entries in `u` strictly before position `n`. -/
def countTrue (u : ℕ → Bool) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun j => u j = true)).card

/-- Number of `false` (`b`) entries in `u` strictly before position `n`. -/
def countFalse (u : ℕ → Bool) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun j => u j = false)).card

/-- Colouring `colour(u, y, y')`: replaces the `k`-th `true` in `u` by `y k` and the `k`-th
`false` in `u` by `y' k`. -/
def colour {d : ℕ} (u : ℕ → Bool) (y y' : ℕ → Fin d) (n : ℕ) : Fin d :=
  if u n then y (countTrue u n) else y' (countFalse u n)

/-- Helper: for any boolean predicate on `Finset.range n`, `true`-count plus `false`-count is `n`. -/
theorem card_filter_bool_add (f : ℕ → Bool) (n : ℕ) :
    ((Finset.range n).filter (fun j => f j = true)).card +
    ((Finset.range n).filter (fun j => f j = false)).card = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    have h1 : n ∉ (Finset.range n).filter (fun j => f j = true) := by simp
    have h2 : n ∉ (Finset.range n).filter (fun j => f j = false) := by simp
    cases hf : f n
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_insert_of_notMem h2]
      omega
    · simp only [↓reduceIte, Bool.true_eq_false, Finset.card_insert_of_notMem h1]
      omega

/-- `countTrue u n + countFalse u n = n`. -/
theorem countTrue_add_countFalse (u : ℕ → Bool) (n : ℕ) :
    countTrue u n + countFalse u n = n :=
  card_filter_bool_add u n

/-- Step recurrence for `countTrue`. -/
theorem countTrue_succ (u : ℕ → Bool) (n : ℕ) :
    countTrue u (n + 1) = countTrue u n + (if u n = true then 1 else 0) := by
  unfold countTrue
  rw [Finset.range_add_one, Finset.filter_insert]
  have hnotmem : n ∉ (Finset.range n).filter (fun j => u j = true) := by simp
  by_cases h : u n = true
  · simp [h, Finset.card_insert_of_notMem hnotmem]
  · simp [h]

/-- Step recurrence for `countFalse`. -/
theorem countFalse_succ (u : ℕ → Bool) (n : ℕ) :
    countFalse u (n + 1) = countFalse u n + (if u n = false then 1 else 0) := by
  unfold countFalse
  rw [Finset.range_add_one, Finset.filter_insert]
  have hnotmem : n ∉ (Finset.range n).filter (fun j => u j = false) := by simp
  by_cases h : u n = false
  · simp [h, Finset.card_insert_of_notMem hnotmem]
  · simp [h]

/-- Monotonicity of `countTrue`. -/
theorem countTrue_mono (u : ℕ → Bool) {m n : ℕ} (h : m ≤ n) :
    countTrue u m ≤ countTrue u n := by
  unfold countTrue
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

/-- Monotonicity of `countFalse`. -/
theorem countFalse_mono (u : ℕ → Bool) {m n : ℕ} (h : m ≤ n) :
    countFalse u m ≤ countFalse u n := by
  unfold countFalse
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

/-- Interval count of `true` equals `countTrue u (i + L) - countTrue u i`. -/
theorem countTrue_interval (u : ℕ → Bool) (i L : ℕ) :
    ((Finset.range L).filter (fun j => u (i + j) = true)).card + countTrue u i =
      countTrue u (i + L) := by
  induction L with
  | zero =>
    simp
  | succ L ih =>
    rw [Finset.range_add_one, Finset.filter_insert, ← Nat.add_assoc, countTrue_succ]
    have hnotmem : L ∉ (Finset.range L).filter (fun j => u (i + j) = true) := by simp
    by_cases h : u (i + L) = true
    · simp only [h, ↓reduceIte, Finset.card_insert_of_notMem hnotmem]
      omega
    · simp [h, ih]

/-- Interval count of `false` equals `countFalse u (i + L) - countFalse u i`. -/
theorem countFalse_interval (u : ℕ → Bool) (i L : ℕ) :
    ((Finset.range L).filter (fun j => u (i + j) = false)).card + countFalse u i =
      countFalse u (i + L) := by
  induction L with
  | zero =>
    simp
  | succ L ih =>
    rw [Finset.range_add_one, Finset.filter_insert, ← Nat.add_assoc, countFalse_succ]
    have hnotmem : L ∉ (Finset.range L).filter (fun j => u (i + j) = false) := by simp
    by_cases h : u (i + L) = false
    · simp only [h, ↓reduceIte, Finset.card_insert_of_notMem hnotmem]
      omega
    · simp [h, ih]

/-- For `0 < α < 1`, `⌊(n + 2) α⌋ - ⌊(n + 1) α⌋` is either `0` or `1`, and equals the integer
indicator of `sturmian α n`. -/
theorem sturmian_int_indicator {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) :
    (if sturmian α n = true then (1 : ℤ) else 0) =
      ⌊((n + 2 : ℕ) : ℝ) * α⌋ - ⌊((n + 1 : ℕ) : ℝ) * α⌋ := by
  have h1 : ((n + 1 : ℕ) : ℝ) * α ≤ ((n + 2 : ℕ) : ℝ) * α := by
    push_cast; nlinarith
  have h2 : ((n + 2 : ℕ) : ℝ) * α < ((n + 1 : ℕ) : ℝ) * α + 1 := by
    push_cast; nlinarith
  have hlo : ⌊((n + 1 : ℕ) : ℝ) * α⌋ ≤ ⌊((n + 2 : ℕ) : ℝ) * α⌋ :=
    Int.floor_mono h1
  have hhi : ⌊((n + 2 : ℕ) : ℝ) * α⌋ ≤ ⌊((n + 1 : ℕ) : ℝ) * α⌋ + 1 := by
    have : ⌊((n + 2 : ℕ) : ℝ) * α⌋ < ⌊((n + 1 : ℕ) : ℝ) * α⌋ + 2 := by
      rw [Int.floor_lt]
      have hfl : (((⌊((n + 1 : ℕ) : ℝ) * α⌋ : ℤ) : ℝ)) + 1 > ((n + 1 : ℕ) : ℝ) * α :=
        Int.lt_floor_add_one _
      simp only [Int.cast_add, Int.cast_ofNat]
      linarith
    omega
  unfold sturmian
  by_cases heq : ⌊((n + 2 : ℕ) : ℝ) * α⌋ - ⌊((n + 1 : ℕ) : ℝ) * α⌋ = 1
  · simp only [decide_eq_true_eq, heq, ↓reduceIte]
  · simp only [decide_eq_true_eq, heq, ↓reduceIte]
    omega

/-- Exact telescoping formula for `countTrue (sturmian α) n`: equals `⌊(n + 1) α⌋`. -/
theorem sturmian_countTrue_eq_floor {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) :
    (countTrue (sturmian α) n : ℤ) = ⌊((n + 1 : ℕ) : ℝ) * α⌋ := by
  induction n with
  | zero =>
    simp only [countTrue, Finset.range_zero, Finset.filter_empty, Finset.card_empty,
      Nat.cast_zero, zero_add, Nat.cast_one, one_mul]
    exact (Int.floor_eq_zero_iff.mpr ⟨le_of_lt hα0, hα1⟩).symm
  | succ n ih =>
    rw [countTrue_succ, Nat.cast_add]
    have hind := sturmian_int_indicator hα0 hα1 n
    have hcast : ((if sturmian α n = true then 1 else 0 : ℕ) : ℤ) =
        (if sturmian α n = true then (1 : ℤ) else 0) := by
      split_ifs <;> rfl
    rw [hcast, hind, ih]
    ring

/-- Exact telescoping formula for the number of `true` letters in `factor (sturmian α) i L`. -/
theorem sturmian_interval_countTrue_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (i L : ℕ) :
    (((Finset.range L).filter (fun j => sturmian α (i + j) = true)).card : ℤ) =
      ⌊((i + L + 1 : ℕ) : ℝ) * α⌋ - ⌊((i + 1 : ℕ) : ℝ) * α⌋ := by
  have h := countTrue_interval (sturmian α) i L
  have h1 := sturmian_countTrue_eq_floor hα0 hα1 i
  have h2 := sturmian_countTrue_eq_floor hα0 hα1 (i + L)
  omega

/-- Floor super/subadditivity: `⌊x⌋ + ⌊y⌋ ≤ ⌊x + y⌋ ≤ ⌊x⌋ + ⌊y⌋ + 1`. -/
theorem floor_add_bounds (x y : ℝ) :
    ⌊x⌋ + ⌊y⌋ ≤ ⌊x + y⌋ ∧ ⌊x + y⌋ ≤ ⌊x⌋ + ⌊y⌋ + 1 := by
  constructor
  · rw [Int.le_floor]
    push_cast
    linarith [Int.floor_le x, Int.floor_le y]
  · have hlt : ⌊x + y⌋ < ⌊x⌋ + ⌊y⌋ + 2 := by
      rw [Int.floor_lt]
      push_cast
      linarith [Int.lt_floor_add_one x, Int.lt_floor_add_one y]
    omega

/-- Every length-`L` factor of `sturmian α` has `true`-count in `{⌊L α⌋, ⌊L α⌋ + 1}`. -/
theorem sturmian_interval_countTrue_bounds {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (i L : ℕ) :
    ⌊(L : ℝ) * α⌋ ≤ (((Finset.range L).filter (fun j => sturmian α (i + j) = true)).card : ℤ) ∧
    (((Finset.range L).filter (fun j => sturmian α (i + j) = true)).card : ℤ) ≤
      ⌊(L : ℝ) * α⌋ + 1 := by
  rw [sturmian_interval_countTrue_eq hα0 hα1 i L]
  have hsum : ((i + L + 1 : ℕ) : ℝ) * α = ((i + 1 : ℕ) : ℝ) * α + (L : ℝ) * α := by
    push_cast; ring
  rw [hsum]
  have hb := floor_add_bounds (((i + 1 : ℕ) : ℝ) * α) ((L : ℝ) * α)
  omega

/-- Every length-`L` factor of `sturmian α` has `false`-count in
`{L - ⌊L α⌋ - 1, L - ⌊L α⌋}`. -/
theorem sturmian_interval_countFalse_bounds {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (i L : ℕ) :
    (L : ℤ) - ⌊(L : ℝ) * α⌋ - 1 ≤
      (((Finset.range L).filter (fun j => sturmian α (i + j) = false)).card : ℤ) ∧
    (((Finset.range L).filter (fun j => sturmian α (i + j) = false)).card : ℤ) ≤
      (L : ℤ) - ⌊(L : ℝ) * α⌋ := by
  have htot := card_filter_bool_add (fun j => sturmian α (i + j)) L
  have hb := sturmian_interval_countTrue_bounds hα0 hα1 i L
  omega

/-- Fractional-part characterization of `sturmian α n`:
`sturmian α n = true ↔ 1 - α ≤ Int.fract ((n + 1) * α)`. -/
theorem sturmian_iff_fract {α : ℝ} (hα1 : α < 1) (n : ℕ) :
    sturmian α n = true ↔ 1 - α ≤ Int.fract (((n + 1 : ℕ) : ℝ) * α) := by
  have hstep : ((n + 2 : ℕ) : ℝ) * α = ((n + 1 : ℕ) : ℝ) * α + α := by
    push_cast; ring
  have hdecom : ((n + 1 : ℕ) : ℝ) * α = ⌊((n + 1 : ℕ) : ℝ) * α⌋ + Int.fract (((n + 1 : ℕ) : ℝ) * α) :=
    (Int.floor_add_fract _).symm
  have hfl : ⌊((n + 2 : ℕ) : ℝ) * α⌋ - ⌊((n + 1 : ℕ) : ℝ) * α⌋ =
      ⌊Int.fract (((n + 1 : ℕ) : ℝ) * α) + α⌋ := by
    have hfl2 : ⌊((n + 2 : ℕ) : ℝ) * α⌋ =
        ⌊((n + 1 : ℕ) : ℝ) * α⌋ + ⌊Int.fract (((n + 1 : ℕ) : ℝ) * α) + α⌋ := by
      conv_lhs => rw [hstep, hdecom, add_assoc]
      exact Int.floor_intCast_add _ _
    omega
  have hf0 : 0 ≤ Int.fract (((n + 1 : ℕ) : ℝ) * α) := Int.fract_nonneg _
  have hf1 : Int.fract (((n + 1 : ℕ) : ℝ) * α) < 1 := Int.fract_lt_one _
  unfold sturmian
  rw [decide_eq_true_eq, hfl]
  constructor
  · intro h
    have hge : (1 : ℝ) ≤ Int.fract (((n + 1 : ℕ) : ℝ) * α) + α := by
      have := Int.floor_le (Int.fract (((n + 1 : ℕ) : ℝ) * α) + α)
      rw [h] at this
      simpa using this
    linarith
  · intro h
    rw [Int.floor_eq_iff]
    constructor
    · simp only [Int.cast_one]; linarith
    · simp only [Int.cast_one]; linarith

/-- Constant-gap property: letter `c` occurs in `seq` precisely at indices congruent to `r (mod g)`. -/
def HasConstantGap {d : ℕ} (seq : ℕ → Fin d) (c : Fin d) (g r : ℕ) : Prop :=
  0 < g ∧ r < g ∧ ∀ m : ℕ, seq m = c ↔ m % g = r

/-- Counting indices congruent to `r (mod g)` in a contiguous block `[s, s + M)` of length `M`:
the count lies in `[M / g, (M + g - 1) / g]`. -/
theorem card_mod_interval_bounds (s M g r : ℕ) (hg : 0 < g) (hr : r < g) :
    M / g ≤ ((Finset.range M).filter (fun t => (s + t) % g = r)).card ∧
    ((Finset.range M).filter (fun t => (s + t) % g = r)).card ≤ (M + g - 1) / g := by
  -- First prove exact count = 1 on any full block of length g.
  have hfull : ∀ base : ℕ,
      ((Finset.range g).filter (fun t => (base + t) % g = r)).card = 1 := by
    intro base
    let t0 : ℕ := (r + g - base % g) % g
    have ht0_lt : t0 < g := Nat.mod_lt _ hg
    have ht0_mod : (base + t0) % g = r := by
      have hbm : base % g < g := Nat.mod_lt _ hg
      have h1 : (base + t0) % g = (base % g + (r + g - base % g)) % g := by
        dsimp only [t0]
        rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
      rw [h1]
      have h2 : base % g + (r + g - base % g) = r + g := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    have hset : (Finset.range g).filter (fun t => (base + t) % g = r) = {t0} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, hmod⟩
        have hdiff : (base + t) ≡ (base + t0) [MOD g] := by
          change (base + t) % g = (base + t0) % g
          rw [hmod, ht0_mod]
        have hmod_eq : t % g = t0 % g := Nat.ModEq.add_left_cancel' base hdiff
        rw [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt ht0_lt] at hmod_eq
        exact hmod_eq
      · rintro rfl
        exact ⟨ht0_lt, ht0_mod⟩
    rw [hset, Finset.card_singleton]
  -- Next prove for any rem < g, count on range rem is ≤ 1.
  have hrem : ∀ base rem : ℕ, rem < g →
      ((Finset.range rem).filter (fun t => (base + t) % g = r)).card ≤ 1 := by
    intro base rem hrg
    calc ((Finset.range rem).filter (fun t => (base + t) % g = r)).card
        ≤ ((Finset.range g).filter (fun t => (base + t) % g = r)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (le_of_lt hrg)))
      _ = 1 := hfull base
  -- Split an interval of length a + b into [base, base + a) and [base + a, base + a + b).
  have hsplit : ∀ base a b : ℕ,
      ((Finset.range (a + b)).filter (fun t => (base + t) % g = r)).card =
      ((Finset.range a).filter (fun t => (base + t) % g = r)).card +
      ((Finset.range b).filter (fun t => (base + a + t) % g = r)).card := by
    intro base a b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [← Nat.add_assoc, Finset.range_add_one, Finset.filter_insert,
        Finset.range_add_one, Finset.filter_insert]
      have hn1 : a + b ∉ (Finset.range (a + b)).filter (fun t => (base + t) % g = r) := by simp
      have hn2 : b ∉ (Finset.range b).filter (fun t => (base + a + t) % g = r) := by simp
      have heq : base + (a + b) = base + a + b := by omega
      rw [heq]
      by_cases h : (base + a + b) % g = r
      · simp only [h, ↓reduceIte, Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2]
        omega
      · simp only [h, ↓reduceIte]
        exact ih
  -- Exact count on g * q consecutive indices is q.
  have hmul : ∀ base q : ℕ,
      ((Finset.range (g * q)).filter (fun t => (base + t) % g = r)).card = q := by
    intro base q
    induction q generalizing base with
    | zero => simp
    | succ q ih =>
      have h1 : g * (q + 1) = g + g * q := by ring
      rw [h1, hsplit base g (g * q), hfull base, ih (base + g)]
      omega
  -- Write M = g * (M / g) + M % g.
  have hdiv : M = g * (M / g) + M % g := (Nat.div_add_mod M g).symm
  have hrem_lt : M % g < g := Nat.mod_lt M hg
  have hcard :
      ((Finset.range M).filter (fun t => (s + t) % g = r)).card =
      M / g + ((Finset.range (M % g)).filter (fun t => (s + g * (M / g) + t) % g = r)).card := by
    conv_lhs => rw [hdiv]
    rw [hsplit s (g * (M / g)) (M % g), hmul s (M / g)]
  rw [hcard]
  constructor
  · omega
  · by_cases hmod0 : M % g = 0
    · simp only [hmod0, Finset.range_zero, Finset.filter_empty, Finset.card_empty, add_zero]
      have h1 : (M + g - 1) / g = M / g := by
        have hzero : (g - 1) / g = 0 := Nat.div_eq_of_lt (by omega)
        have hsum : M + g - 1 = g * (M / g) + (g - 1) := by omega
        rw [hsum, Nat.mul_add_div hg, hzero, add_zero]
      omega
    · have hle1 := hrem (s + g * (M / g)) (M % g) hrem_lt
      have h1 : (M + g - 1) / g = M / g + 1 := by
        have hzero : (M % g - 1) / g = 0 := Nat.div_eq_of_lt (by omega)
        have hstep : g * (M / g + 1) = g * (M / g) + g := by ring
        have hsum : M + g - 1 = g * (M / g + 1) + (M % g - 1) := by omega
        rw [hsum, Nat.mul_add_div hg, hzero, add_zero]
      omega

/-- Diameter-1 lemma for constant-gap counts over consecutive block sizes `M₁, M₂ ∈ {k, k + 1}`. -/
theorem mod_count_diff_le_one {k M₁ M₂ g c₁ c₂ : ℕ} (hg : 0 < g)
    (hM₁ : k ≤ M₁ ∧ M₁ ≤ k + 1) (hM₂ : k ≤ M₂ ∧ M₂ ≤ k + 1)
    (hc₁ : M₁ / g ≤ c₁ ∧ c₁ ≤ (M₁ + g - 1) / g)
    (hc₂ : M₂ / g ≤ c₂ ∧ c₂ ≤ (M₂ + g - 1) / g) :
    |(c₁ : ℤ) - (c₂ : ℤ)| ≤ 1 := by
  -- Show (k + g) / g = k / g + 1, so both c₁ and c₂ lie in [k / g, k / g + 1].
  have hdiv : g * (k / g) + k % g = k := Nat.div_add_mod k g
  have hrem_lt : k % g < g := Nat.mod_lt k hg
  have hstep : g * (k / g + 1) = g * (k / g) + g := by ring
  have hhi_eq : (k + g) / g = k / g + 1 := by
    have hzero : (k % g) / g = 0 := Nat.div_eq_of_lt hrem_lt
    have hsum : k + g = g * (k / g + 1) + k % g := by omega
    rw [hsum, Nat.mul_add_div hg, hzero, add_zero]
  have hb1 : k / g ≤ c₁ ∧ c₁ ≤ k / g + 1 := by
    have hlo : k / g ≤ M₁ / g := Nat.div_le_div_right hM₁.1
    have hhi : (M₁ + g - 1) / g ≤ (k + g) / g := Nat.div_le_div_right (by omega)
    omega
  have hb2 : k / g ≤ c₂ ∧ c₂ ≤ k / g + 1 := by
    have hlo : k / g ≤ M₂ / g := Nat.div_le_div_right hM₂.1
    have hhi : (M₂ + g - 1) / g ≤ (k + g) / g := Nat.div_le_div_right (by omega)
    omega
  rw [abs_le]; constructor <;> omega

/-- Counting occurrences of a letter `c` belonging strictly to the `true`-colour sequence `y`
in a factor `factor (colour u y y') i L` equals counting `c` in `y` over the contiguous block
`[countTrue u i, countTrue u (i + L))`. -/
theorem count_colour_true_eq {d : ℕ} (u : ℕ → Bool) (y y' : ℕ → Fin d) (c : Fin d)
    (hnot : ∀ m : ℕ, y' m ≠ c) (i L : ℕ) :
    (factor (colour u y y') i L).count c =
      ((Finset.range (countTrue u (i + L) - countTrue u i)).filter
        (fun t => y (countTrue u i + t) = c)).card := by
  rw [count_factor_eq_card_filter]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hnotmem : L ∉ (Finset.range L).filter (fun j => colour u y y' (i + j) = c) := by simp
    have hstep : countTrue u (i + (L + 1)) =
        countTrue u (i + L) + (if u (i + L) = true then 1 else 0) := by
      rw [← Nat.add_assoc, countTrue_succ]
    have hmono : countTrue u i ≤ countTrue u (i + L) := countTrue_mono u (Nat.le_add_right i L)
    by_cases hu : u (i + L) = true
    · have hcol : colour u y y' (i + L) = y (countTrue u (i + L)) := by
        simp [colour, hu]
      have hdiff : countTrue u (i + (L + 1)) - countTrue u i =
          (countTrue u (i + L) - countTrue u i) + 1 := by
        rw [hstep, hu]; simp; omega
      rw [hdiff, Finset.range_add_one, Finset.filter_insert]
      have hnotmem2 : countTrue u (i + L) - countTrue u i ∉
          (Finset.range (countTrue u (i + L) - countTrue u i)).filter
            (fun t => y (countTrue u i + t) = c) := by simp
      have hidx : countTrue u i + (countTrue u (i + L) - countTrue u i) = countTrue u (i + L) := by
        omega
      rw [hcol, hidx]
      by_cases hy : y (countTrue u (i + L)) = c
      · simp [hy, Finset.card_insert_of_notMem hnotmem, Finset.card_insert_of_notMem hnotmem2, ih]
      · simp [hy, ih]
    · have hcol : colour u y y' (i + L) = y' (countFalse u (i + L)) := by
        simp [colour, hu]
      have hne : colour u y y' (i + L) ≠ c := by
        rw [hcol]; exact hnot _
      have hdiff : countTrue u (i + (L + 1)) - countTrue u i =
          countTrue u (i + L) - countTrue u i := by
        rw [hstep]; simp [hu]
      rw [hdiff]
      simp [hne, ih]

/-- Counting occurrences of a letter `c` belonging strictly to the `false`-colour sequence `y'`
in `factor (colour u y y') i L` equals counting `c` in `y'` over
`[countFalse u i, countFalse u (i + L))`. -/
theorem count_colour_false_eq {d : ℕ} (u : ℕ → Bool) (y y' : ℕ → Fin d) (c : Fin d)
    (hnot : ∀ m : ℕ, y m ≠ c) (i L : ℕ) :
    (factor (colour u y y') i L).count c =
      ((Finset.range (countFalse u (i + L) - countFalse u i)).filter
        (fun t => y' (countFalse u i + t) = c)).card := by
  rw [count_factor_eq_card_filter]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hnotmem : L ∉ (Finset.range L).filter (fun j => colour u y y' (i + j) = c) := by simp
    have hstep : countFalse u (i + (L + 1)) =
        countFalse u (i + L) + (if u (i + L) = false then 1 else 0) := by
      rw [← Nat.add_assoc, countFalse_succ]
    have hmono : countFalse u i ≤ countFalse u (i + L) := countFalse_mono u (Nat.le_add_right i L)
    by_cases hu : u (i + L) = false
    · have hcol : colour u y y' (i + L) = y' (countFalse u (i + L)) := by
        simp [colour, hu]
      have hdiff : countFalse u (i + (L + 1)) - countFalse u i =
          (countFalse u (i + L) - countFalse u i) + 1 := by
        rw [hstep, hu]; simp; omega
      rw [hdiff, Finset.range_add_one, Finset.filter_insert]
      have hnotmem2 : countFalse u (i + L) - countFalse u i ∉
          (Finset.range (countFalse u (i + L) - countFalse u i)).filter
            (fun t => y' (countFalse u i + t) = c) := by simp
      have hidx : countFalse u i + (countFalse u (i + L) - countFalse u i) = countFalse u (i + L) := by
        omega
      rw [hcol, hidx]
      by_cases hy : y' (countFalse u (i + L)) = c
      · simp [hy, Finset.card_insert_of_notMem hnotmem, Finset.card_insert_of_notMem hnotmem2, ih]
      · simp [hy, ih]
    · have hut : u (i + L) = true := by
        cases h : u (i + L) <;> simp_all
      have hcol : colour u y y' (i + L) = y (countTrue u (i + L)) := by
        simp [colour, hut]
      have hne : colour u y y' (i + L) ≠ c := by
        rw [hcol]; exact hnot _
      have hdiff : countFalse u (i + (L + 1)) - countFalse u i =
          countFalse u (i + L) - countFalse u i := by
        rw [hstep]; simp [hu]
      rw [hdiff]
      simp [hne, ih]

/-- **Universal Direct Balance Theorem** (no recurrence or Hubert's theorem needed):
if `0 < α < 1` and every letter `c : Fin d` is either constant-gap in `y` (and absent from `y'`)
or constant-gap in `y'` (and absent from `y`), then `colour (sturmian α) y y'` is 1-balanced. -/
theorem colour_isBalanced_of_constantGap {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (y y' : ℕ → Fin d)
    (hcg : ∀ c : Fin d,
      ((∀ m, y' m ≠ c) ∧ ∃ g r, HasConstantGap y c g r) ∨
      ((∀ m, y m ≠ c) ∧ ∃ g r, HasConstantGap y' c g r)) :
    IsBalanced (colour (sturmian α) y y') := by
  intro c L i j
  rcases hcg c with ⟨hnot, g, r, hg, hr, hiff⟩ | ⟨hnot, g, r, hg, hr, hiff⟩
  · -- Letter c occurs in y with constant gap g.
    rw [count_colour_true_eq _ _ _ _ hnot i L, count_colour_true_eq _ _ _ _ hnot j L]
    have hfl_nonneg : 0 ≤ ⌊(L : ℝ) * α⌋ := Int.floor_nonneg.mpr (by positivity)
    let k : ℕ := ⌊(L : ℝ) * α⌋.toNat
    have hk_cast : (k : ℤ) = ⌊(L : ℝ) * α⌋ := Int.toNat_of_nonneg hfl_nonneg
    have hMi : k ≤ countTrue (sturmian α) (i + L) - countTrue (sturmian α) i ∧
        countTrue (sturmian α) (i + L) - countTrue (sturmian α) i ≤ k + 1 := by
      have h1 := countTrue_interval (sturmian α) i L
      have h2 := sturmian_interval_countTrue_bounds hα0 hα1 i L
      omega
    have hMj : k ≤ countTrue (sturmian α) (j + L) - countTrue (sturmian α) j ∧
        countTrue (sturmian α) (j + L) - countTrue (sturmian α) j ≤ k + 1 := by
      have h1 := countTrue_interval (sturmian α) j L
      have h2 := sturmian_interval_countTrue_bounds hα0 hα1 j L
      omega
    have hci := card_mod_interval_bounds (countTrue (sturmian α) i)
      (countTrue (sturmian α) (i + L) - countTrue (sturmian α) i) g r hg hr
    have hcj := card_mod_interval_bounds (countTrue (sturmian α) j)
      (countTrue (sturmian α) (j + L) - countTrue (sturmian α) j) g r hg hr
    have hfi : ((Finset.range (countTrue (sturmian α) (i + L) - countTrue (sturmian α) i)).filter
        (fun t => y (countTrue (sturmian α) i + t) = c)).card =
        ((Finset.range (countTrue (sturmian α) (i + L) - countTrue (sturmian α) i)).filter
        (fun t => (countTrue (sturmian α) i + t) % g = r)).card := by
      congr 1; ext t; simp [hiff]
    have hfj : ((Finset.range (countTrue (sturmian α) (j + L) - countTrue (sturmian α) j)).filter
        (fun t => y (countTrue (sturmian α) j + t) = c)).card =
        ((Finset.range (countTrue (sturmian α) (j + L) - countTrue (sturmian α) j)).filter
        (fun t => (countTrue (sturmian α) j + t) % g = r)).card := by
      congr 1; ext t; simp [hiff]
    rw [hfi, hfj]
    exact mod_count_diff_le_one hg hMi hMj hci hcj
  · -- Letter c occurs in y' with constant gap g.
    rw [count_colour_false_eq _ _ _ _ hnot i L, count_colour_false_eq _ _ _ _ hnot j L]
    by_cases hL0 : L = 0
    · subst hL0; simp
    · have hfl_lt : ⌊(L : ℝ) * α⌋ < (L : ℤ) := by
        rw [Int.floor_lt]
        have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL0)
        simp only [Int.cast_natCast]
        nlinarith
      have hnonneg : 0 ≤ (L : ℤ) - ⌊(L : ℝ) * α⌋ - 1 := by omega
      let k : ℕ := ((L : ℤ) - ⌊(L : ℝ) * α⌋ - 1).toNat
      have hk_cast : (k : ℤ) = (L : ℤ) - ⌊(L : ℝ) * α⌋ - 1 := Int.toNat_of_nonneg hnonneg
      have hMi : k ≤ countFalse (sturmian α) (i + L) - countFalse (sturmian α) i ∧
          countFalse (sturmian α) (i + L) - countFalse (sturmian α) i ≤ k + 1 := by
        have h1 := countFalse_interval (sturmian α) i L
        have h2 := sturmian_interval_countFalse_bounds hα0 hα1 i L
        omega
      have hMj : k ≤ countFalse (sturmian α) (j + L) - countFalse (sturmian α) j ∧
          countFalse (sturmian α) (j + L) - countFalse (sturmian α) j ≤ k + 1 := by
        have h1 := countFalse_interval (sturmian α) j L
        have h2 := sturmian_interval_countFalse_bounds hα0 hα1 j L
        omega
      have hci := card_mod_interval_bounds (countFalse (sturmian α) i)
        (countFalse (sturmian α) (i + L) - countFalse (sturmian α) i) g r hg hr
      have hcj := card_mod_interval_bounds (countFalse (sturmian α) j)
        (countFalse (sturmian α) (j + L) - countFalse (sturmian α) j) g r hg hr
      have hfi : ((Finset.range (countFalse (sturmian α) (i + L) - countFalse (sturmian α) i)).filter
          (fun t => y' (countFalse (sturmian α) i + t) = c)).card =
          ((Finset.range (countFalse (sturmian α) (i + L) - countFalse (sturmian α) i)).filter
          (fun t => (countFalse (sturmian α) i + t) % g = r)).card := by
        congr 1; ext t; simp [hiff]
      have hfj : ((Finset.range (countFalse (sturmian α) (j + L) - countFalse (sturmian α) j)).filter
          (fun t => y' (countFalse (sturmian α) j + t) = c)).card =
          ((Finset.range (countFalse (sturmian α) (j + L) - countFalse (sturmian α) j)).filter
          (fun t => (countFalse (sturmian α) j + t) % g = r)).card := by
        congr 1; ext t; simp [hiff]
      rw [hfi, hfj]
      exact mod_count_diff_le_one hg hMi hMj hci hcj

/-- Every index `k : ℕ` is attained as `countTrue (sturmian α) n` at some `true` position `n`. -/
theorem sturmian_exists_true_index {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    ∃ n : ℕ, sturmian α n = true ∧ countTrue (sturmian α) n = k := by
  have hex : ∃ m : ℕ, k < countTrue (sturmian α) m := by
    obtain ⟨M, hM⟩ := exists_nat_gt (((k + 1 : ℕ) : ℝ) / α)
    refine ⟨M, ?_⟩
    have hfl := sturmian_countTrue_eq_floor hα0 hα1 M
    have hge : ((k + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * α := by
      have h1 : ((k + 1 : ℕ) : ℝ) < (M : ℝ) * α := (div_lt_iff₀ hα0).mp hM
      push_cast at h1 ⊢
      nlinarith
    have hfl_ge : (k + 1 : ℤ) ≤ ⌊((M + 1 : ℕ) : ℝ) * α⌋ := Int.le_floor.mpr (by exact_mod_cast hge)
    omega
  classical
  let m := Nat.find hex
  have hm_spec : k < countTrue (sturmian α) m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hm_spec
    simp [countTrue] at hm_spec
  let n := m - 1
  have hn_lt : n < m := by omega
  have hn_le : countTrue (sturmian α) n ≤ k := by
    have := Nat.find_min hex hn_lt
    omega
  have hstep : countTrue (sturmian α) m = countTrue (sturmian α) n +
      (if sturmian α n = true then 1 else 0) := by
    have hm_eq : m = n + 1 := by omega
    rw [hm_eq, countTrue_succ]
  refine ⟨n, ?_, ?_⟩
  · by_contra hne
    simp [hne] at hstep
    omega
  · by_cases ht : sturmian α n = true
    · simp [ht] at hstep; omega
    · simp [ht] at hstep; omega

/-- Every index `k : ℕ` is attained as `countFalse (sturmian α) n` at some `false` position `n`. -/
theorem sturmian_exists_false_index {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    ∃ n : ℕ, sturmian α n = false ∧ countFalse (sturmian α) n = k := by
  have hex : ∃ m : ℕ, k < countFalse (sturmian α) m := by
    have h1a : 0 < 1 - α := by linarith
    obtain ⟨M, hM⟩ := exists_nat_gt (((k + 2 : ℕ) : ℝ) / (1 - α))
    refine ⟨M, ?_⟩
    have hfl := sturmian_countTrue_eq_floor hα0 hα1 M
    have hsum := countTrue_add_countFalse (sturmian α) M
    have hlt : ⌊((M + 1 : ℕ) : ℝ) * α⌋ ≤ (((M + 1 : ℕ) : ℝ) * α) := Int.floor_le _
    have h1 : ((k + 2 : ℕ) : ℝ) < (M : ℝ) * (1 - α) := (div_lt_iff₀ h1a).mp hM
    have h2 : ((k : ℝ) + 1) < (M : ℝ) - ((M + 1 : ℕ) : ℝ) * α := by
      push_cast at h1 ⊢; linarith
    have h3 : (k : ℝ) < (M : ℝ) - (⌊((M + 1 : ℕ) : ℝ) * α⌋ : ℝ) := by linarith
    have h4 : (k : ℝ) < (countFalse (sturmian α) M : ℝ) := by
      have : (countFalse (sturmian α) M : ℝ) = (M : ℝ) - (⌊((M + 1 : ℕ) : ℝ) * α⌋ : ℝ) := by
        have hzi : (countFalse (sturmian α) M : ℤ) = (M : ℤ) - ⌊((M + 1 : ℕ) : ℝ) * α⌋ := by
          omega
        exact_mod_cast hzi
      linarith
    exact_mod_cast h4
  classical
  let m := Nat.find hex
  have hm_spec : k < countFalse (sturmian α) m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hm_spec
    simp [countFalse] at hm_spec
  let n := m - 1
  have hn_lt : n < m := by omega
  have hn_le : countFalse (sturmian α) n ≤ k := by
    have := Nat.find_min hex hn_lt
    omega
  have hstep : countFalse (sturmian α) m = countFalse (sturmian α) n +
      (if sturmian α n = false then 1 else 0) := by
    have hm_eq : m = n + 1 := by omega
    rw [hm_eq, countFalse_succ]
  refine ⟨n, ?_, ?_⟩
  · by_contra hne
    simp [hne] at hstep
    omega
  · by_cases hf : sturmian α n = false
    · simp [hf] at hstep; omega
    · simp [hf] at hstep; omega

/-- If every letter `c : Fin d` appears in `y` or in `y'`, then `colour (sturmian α) y y'` uses
all `d` letters. -/
theorem colour_usesAllLetters {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (y y' : ℕ → Fin d)
    (hcover : ∀ c : Fin d, (∃ k, y k = c) ∨ (∃ k, y' k = c)) :
    UsesAllLetters (colour (sturmian α) y y') := by
  intro c
  rcases hcover c with ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨n, hnt, hnc⟩ := sturmian_exists_true_index hα0 hα1 k
    exact ⟨n, by simp [colour, hnt, hnc, hk]⟩
  · obtain ⟨n, hnf, hnc⟩ := sturmian_exists_false_index hα0 hα1 k
    exact ⟨n, by simp [colour, hnf, hnc, hk]⟩

end BalancedRepetitionThreshold

namespace BalancedRepetitionThreshold

/-! ## Section 1: Circle Rotation, Match Counts, and Three-Gap Return-Time Bound -/

/-- Helper characterizing `Int.fract x = y` from `x = k + y` with `y ∈ [0, 1)`. -/
theorem fract_eq_of_int_add {x y : ℝ} (k : ℤ) (h : x = (k : ℝ) + y) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Int.fract x = y := by
  rw [Int.fract_eq_iff]
  exact ⟨hy0, hy1, k, by linarith⟩

/-- Every real number `x` has a nearest integer `m` with `|x - m| ≤ 1 / 2`. -/
theorem exists_nearest_int (x : ℝ) : ∃ m : ℤ, |x - (m : ℝ)| ≤ 1 / 2 := by
  refine ⟨⌊x + 1 / 2⌋, ?_⟩
  have h1 : (⌊x + 1 / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le _
  have h2 : x + 1 / 2 < (⌊x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [abs_le]
  constructor <;> linarith

/-- For `0 < α < 1/2`, if `α ≤ |p α - m| ≤ 1/2`, no `true` letter in `sturmian α` matches at
distance `p`. -/
theorem sturmian_no_true_match_of_large_dist {α : ℝ} (hα0 : 0 < α) (hα2 : α < 1 / 2)
    {p : ℕ} {m : ℤ} (hlo : α ≤ |(p : ℝ) * α - (m : ℝ)|)
    (hhi : |(p : ℝ) * α - (m : ℝ)| ≤ 1 / 2) (n : ℕ) :
    ¬ (sturmian α n = true ∧ sturmian α (n + p) = true) := by
  have hα1 : α < 1 := by linarith
  rintro ⟨h1, h2⟩
  rw [sturmian_iff_fract hα1] at h1 h2
  set x := Int.fract (((n + 1 : ℕ) : ℝ) * α)
  set K : ℤ := ⌊((n + 1 : ℕ) : ℝ) * α⌋
  set ε : ℝ := (p : ℝ) * α - (m : ℝ)
  have hx0 : 0 ≤ x := Int.fract_nonneg _
  have hx1 : x < 1 := Int.fract_lt_one _
  have hdecom : ((n + p + 1 : ℕ) : ℝ) * α = ((K + m : ℤ) : ℝ) + (x + ε) := by
    have hfl : ((n + 1 : ℕ) : ℝ) * α = (K : ℝ) + x := (Int.floor_add_fract _).symm
    have hcast : ((n + p + 1 : ℕ) : ℝ) * α = ((n + 1 : ℕ) : ℝ) * α + (p : ℝ) * α := by
      push_cast; ring
    rw [hcast, hfl]
    push_cast
    dsimp only [ε]
    ring
  by_cases hε : 0 ≤ ε
  · have hε_lo : α ≤ ε := by rwa [abs_of_nonneg hε] at hlo
    have hε_hi : ε ≤ 1 / 2 := by rwa [abs_of_nonneg hε] at hhi
    have hfx : Int.fract (((n + p + 1 : ℕ) : ℝ) * α) = x + ε - 1 := by
      apply fract_eq_of_int_add (K + m + 1)
      · rw [hdecom]; push_cast; ring
      · linarith
      · linarith
    rw [hfx] at h2
    linarith
  · push Not at hε
    have hε_lo : α ≤ -ε := by rwa [abs_of_neg hε] at hlo
    have hε_hi : -ε ≤ 1 / 2 := by rwa [abs_of_neg hε] at hhi
    have hfx : Int.fract (((n + p + 1 : ℕ) : ℝ) * α) = x + ε := by
      apply fract_eq_of_int_add (K + m) hdecom
      · linarith
      · linarith
    rw [hfx] at h2
    linarith

/-- Any block of length `K` with `1 ≤ K α` contains a `true` letter of `sturmian α`. -/
theorem exists_true_in_block {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {K i r : ℕ}
    (hK : 1 ≤ (K : ℝ) * α) (hKr : K ≤ r) :
    ∃ k < r, sturmian α (i + k) = true := by
  have hfl : (1 : ℤ) ≤ ⌊(K : ℝ) * α⌋ := Int.le_floor.mpr (by exact_mod_cast hK)
  have hb := (sturmian_interval_countTrue_bounds hα0 hα1 i K).1
  have hpos : 0 < ((Finset.range K).filter (fun j => sturmian α (i + j) = true)).card := by omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_range] at hk
  exact ⟨k, lt_of_lt_of_le hk.1 hKr, hk.2⟩

/-- Any block of length `K` with `1 ≤ K - ⌊K α⌋ - 1` contains a `false` letter of `sturmian α`. -/
theorem exists_false_in_block {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {K i r : ℕ}
    (hK : 1 ≤ (K : ℤ) - ⌊(K : ℝ) * α⌋ - 1) (hKr : K ≤ r) :
    ∃ k < r, sturmian α (i + k) = false := by
  have hb := (sturmian_interval_countFalse_bounds hα0 hα1 i K).1
  have hpos : 0 < ((Finset.range K).filter (fun j => sturmian α (i + j) = false)).card := by omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_range] at hk
  exact ⟨k, lt_of_lt_of_le hk.1 hKr, hk.2⟩

/-- Any block of length `K` with `2 ≤ K - ⌊K α⌋ - 1` contains two `false` letters whose
`countFalse` indices are consecutive (`s` and `s + 1`). -/
theorem exists_two_consec_false_in_block {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {K i r : ℕ}
    (hK : 2 ≤ (K : ℤ) - ⌊(K : ℝ) * α⌋ - 1) (hKr : K ≤ r) :
    ∃ k₁ < r, ∃ k₂ < r,
      sturmian α (i + k₁) = false ∧
      sturmian α (i + k₂) = false ∧
      countFalse (sturmian α) (i + k₂) = countFalse (sturmian α) (i + k₁) + 1 := by
  have hb := (sturmian_interval_countFalse_bounds hα0 hα1 i K).1
  have hint := countFalse_interval (sturmian α) i K
  set s := countFalse (sturmian α) i
  have hge2 : s + 2 ≤ countFalse (sturmian α) (i + K) := by omega
  -- Helper: for any target t with s ≤ t < countFalse u (i + K), find k < K with u (i + k) = false
  -- and countFalse u (i + k) = t.
  have hfind : ∀ t : ℕ, s ≤ t → t < countFalse (sturmian α) (i + K) →
      ∃ k < K, sturmian α (i + k) = false ∧ countFalse (sturmian α) (i + k) = t := by
    intro t ht1 ht2
    classical
    have hex : ∃ m : ℕ, t < countFalse (sturmian α) (i + m) := ⟨K, ht2⟩
    let m := Nat.find hex
    have hm_spec : t < countFalse (sturmian α) (i + m) := Nat.find_spec hex
    have hm_le : m ≤ K := Nat.find_min' hex ht2
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, add_zero] at hm_spec
      omega
    let k := m - 1
    have hk_lt : k < m := by omega
    have hk_le : countFalse (sturmian α) (i + k) ≤ t := by
      have := Nat.find_min hex hk_lt
      omega
    have hstep : countFalse (sturmian α) (i + m) = countFalse (sturmian α) (i + k) +
        (if sturmian α (i + k) = false then 1 else 0) := by
      have heq : i + m = i + k + 1 := by omega
      rw [heq, countFalse_succ]
    refine ⟨k, by omega, ?_, ?_⟩
    · by_contra hne
      simp [hne] at hstep
      omega
    · by_cases hf : sturmian α (i + k) = false
      · simp [hf] at hstep; omega
      · simp [hf] at hstep; omega
  obtain ⟨k₁, hk1, hf1, hc1⟩ := hfind s (le_refl s) (by omega)
  obtain ⟨k₂, hk2, hf2, hc2⟩ := hfind (s + 1) (by omega) (by omega)
  exact ⟨k₁, lt_of_lt_of_le hk1 hKr, k₂, lt_of_lt_of_le hk2 hKr, hf1, hf2, by omega⟩

/-- When `α ≤ |p α - m| ≤ 1/2` and `1 ≤ K α`, every match run of `sturmian α` at period `p` has
length strictly less than `K`. -/
theorem sturmian_run_lt_of_large_dist {α : ℝ} (hα0 : 0 < α) (hα2 : α < 1 / 2)
    {p K i r : ℕ} {m : ℤ} (hK : 1 ≤ (K : ℝ) * α)
    (hlo : α ≤ |(p : ℝ) * α - (m : ℝ)|) (hhi : |(p : ℝ) * α - (m : ℝ)| ≤ 1 / 2)
    (hrun : ∀ k < r, sturmian α (i + k) = sturmian α (i + k + p)) :
    r < K := by
  by_contra hge
  push Not at hge
  obtain ⟨k, hkr, ht⟩ := exists_true_in_block hα0 (by linarith) hK hge
  have ht' : sturmian α (i + k + p) = true := by rw [← hrun k hkr, ht]
  exact sturmian_no_true_match_of_large_dist hα0 hα2 hlo hhi (i + k) ⟨ht, ht'⟩

/-- When `|p α - m| < α` (with `0 < α < 1/2`), every matching position `n` of `sturmian α` at
period `p` has exactly `m` `true` letters and `p - m` `false` letters in `[n, n + p)`. -/
theorem sturmian_match_counts_of_small_dist {α : ℝ} (hα0 : 0 < α) (hα2 : α < 1 / 2)
    {p : ℕ} {m : ℤ} (hδα : |(p : ℝ) * α - (m : ℝ)| < α)
    {n : ℕ} (hmatch : sturmian α n = sturmian α (n + p)) :
    0 ≤ m ∧
    (countTrue (sturmian α) (n + p) : ℤ) - (countTrue (sturmian α) n : ℤ) = m ∧
    (countFalse (sturmian α) (n + p) : ℤ) - (countFalse (sturmian α) n : ℤ) = (p : ℤ) - m := by
  have hα1 : α < 1 := by linarith
  set x := Int.fract (((n + 1 : ℕ) : ℝ) * α)
  set K : ℤ := ⌊((n + 1 : ℕ) : ℝ) * α⌋
  set ε : ℝ := (p : ℝ) * α - (m : ℝ)
  have hx0 : 0 ≤ x := Int.fract_nonneg _
  have hx1 : x < 1 := Int.fract_lt_one _
  have hfl_n := sturmian_countTrue_eq_floor hα0 hα1 n
  have hfl_np := sturmian_countTrue_eq_floor hα0 hα1 (n + p)
  have hdecom : ((n + p + 1 : ℕ) : ℝ) * α = ((K + m : ℤ) : ℝ) + (x + ε) := by
    have hfl : ((n + 1 : ℕ) : ℝ) * α = (K : ℝ) + x := (Int.floor_add_fract _).symm
    have hcast : ((n + p + 1 : ℕ) : ℝ) * α = ((n + 1 : ℕ) : ℝ) * α + (p : ℝ) * α := by
      push_cast; ring
    rw [hcast, hfl]
    push_cast
    dsimp only [ε]
    ring
  have hfl_diff : ⌊((n + p + 1 : ℕ) : ℝ) * α⌋ - K = m + ⌊x + ε⌋ := by
    have h1 : ⌊((n + p + 1 : ℕ) : ℝ) * α⌋ = (K + m) + ⌊x + ε⌋ := by
      rw [hdecom]
      exact Int.floor_intCast_add (K + m) (x + ε)
    omega
  have hxe0 : ⌊x + ε⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    by_cases hε : 0 ≤ ε
    · have hε_lt : ε < α := by rwa [abs_of_nonneg hε] at hδα
      refine ⟨by linarith, ?_⟩
      by_contra hge
      push Not at hge
      have ht1 : sturmian α n = true := (sturmian_iff_fract hα1 n).mpr (by linarith)
      have hfx : Int.fract (((n + p + 1 : ℕ) : ℝ) * α) = x + ε - 1 := by
        apply fract_eq_of_int_add (K + m + 1)
        · rw [hdecom]; push_cast; ring
        · linarith
        · linarith
      have ht2 : sturmian α (n + p) = true := by rw [← hmatch, ht1]
      have h2 := (sturmian_iff_fract hα1 (n + p)).mp ht2
      rw [hfx] at h2
      linarith
    · push Not at hε
      have hε_lt : -ε < α := by rwa [abs_of_neg hε] at hδα
      refine ⟨?_, by linarith⟩
      by_contra hlt
      push Not at hlt
      have hf1 : sturmian α n ≠ true := by
        intro ht1
        have h1 := (sturmian_iff_fract hα1 n).mp ht1
        linarith
      have hfx : Int.fract (((n + p + 1 : ℕ) : ℝ) * α) = x + ε + 1 := by
        apply fract_eq_of_int_add (K + m - 1)
        · rw [hdecom]; push_cast; ring
        · linarith
        · linarith
      have ht2 : sturmian α (n + p) = true := (sturmian_iff_fract hα1 (n + p)).mpr (by rw [hfx]; linarith)
      rw [← hmatch] at ht2
      exact hf1 ht2
  have hct : (countTrue (sturmian α) (n + p) : ℤ) - (countTrue (sturmian α) n : ℤ) = m := by
    rw [hfl_np, hfl_n]
    change ⌊((n + p + 1 : ℕ) : ℝ) * α⌋ - K = m
    omega
  have hmono : countTrue (sturmian α) n ≤ countTrue (sturmian α) (n + p) :=
    countTrue_mono _ (Nat.le_add_right n p)
  have hsum1 := countTrue_add_countFalse (sturmian α) n
  have hsum2 := countTrue_add_countFalse (sturmian α) (n + p)
  exact ⟨by omega, hct, by omega⟩

/-- **Unconditional Three-Gap Return-Time Bound** (zero uniform recurrence or Kronecker needed):
if `0 < α < 1/2`, `0 < δ < α` where `δ = |p α - m|`, and `a, b ≥ 1` satisfy
`0 < a α - pa < δ` and `0 < pb - b α < δ`, then every non-empty match run of `sturmian α` of
length `r ≥ 1` at period `p` satisfies `r + 2 ≤ a + b`. -/
theorem sturmian_three_gap_run_bound {α : ℝ} (_hα0 : 0 < α) (hα2 : α < 1 / 2)
    {p i r a b : ℕ} {m pa pb : ℤ}
    (hr : 1 ≤ r)
    (hδ0 : 0 < |(p : ℝ) * α - (m : ℝ)|)
    (hδα : |(p : ℝ) * α - (m : ℝ)| < α)
    (ha : 0 < a) (hb : 0 < b)
    (he1 : 0 < (a : ℝ) * α - (pa : ℝ) ∧ (a : ℝ) * α - (pa : ℝ) < |(p : ℝ) * α - (m : ℝ)|)
    (he2 : 0 < (pb : ℝ) - (b : ℝ) * α ∧ (pb : ℝ) - (b : ℝ) * α < |(p : ℝ) * α - (m : ℝ)|)
    (hrun : ∀ k < r, sturmian α (i + k) = sturmian α (i + k + p)) :
    r + 2 ≤ a + b := by
  have hα1 : α < 1 := by linarith
  set ε : ℝ := (p : ℝ) * α - (m : ℝ)
  set δ : ℝ := |ε|
  set e₁ : ℝ := (a : ℝ) * α - (pa : ℝ)
  set e₂ : ℝ := (pb : ℝ) - (b : ℝ) * α
  let z : ℤ → ℝ := fun t => Int.fract ((t : ℝ) * α)
  let c : ℝ := if 0 < ε then 1 - α - δ else 1 - α
  have hc0 : 0 ≤ c := by
    dsimp only [c]; split_ifs <;> linarith
  have hc1 : c + δ ≤ 1 := by
    dsimp only [c]; split_ifs <;> linarith
  -- Step 1: No t ∈ [i, i + r] lands in J = [c, c + δ).
  have hmiss : ∀ t : ℤ, (i : ℤ) ≤ t → t ≤ (i + r : ℤ) → ¬ (c ≤ z t ∧ z t < c + δ) := by
    intro t ht1 ht2 ⟨hlo, hhi⟩
    by_cases hti : t = (i : ℤ)
    · -- t = i: then x_i = z (i + 1) lands in the shifted mismatch interval, contradicting match at k = 0.
      subst hti
      have hmatch0 : sturmian α i = sturmian α (i + p) := by
        simpa using hrun 0 (by omega)
      set Ki : ℤ := ⌊((i : ℤ) : ℝ) * α⌋
      have hzi_decom : ((i : ℤ) : ℝ) * α = (Ki : ℝ) + z (i : ℤ) := (Int.floor_add_fract _).symm
      by_cases hε : 0 < ε
      · have hδeq : δ = ε := abs_of_pos hε
        have hceq : c = 1 - α - δ := by simp only [c, hε, ↓reduceIte]
        rw [hceq] at hlo hhi
        -- x_i = z i + α ∈ [1 - δ, 1)
        have hxi : Int.fract (((i + 1 : ℕ) : ℝ) * α) = z (i : ℤ) + α := by
          apply fract_eq_of_int_add Ki
          · have h1 : ((i + 1 : ℕ) : ℝ) * α = ((i : ℤ) : ℝ) * α + α := by push_cast; ring
            rw [h1, hzi_decom]; ring
          · linarith
          · linarith
        have ht1 : sturmian α i = true := (sturmian_iff_fract hα1 i).mpr (by rw [hxi]; linarith)
        have hxip : Int.fract (((i + p + 1 : ℕ) : ℝ) * α) = z (i : ℤ) + α + ε - 1 := by
          apply fract_eq_of_int_add (Ki + m + 1)
          · have h1 : ((i + p + 1 : ℕ) : ℝ) * α = ((i : ℤ) : ℝ) * α + α + (p : ℝ) * α := by
              push_cast; ring
            rw [h1, hzi_decom]; push_cast; dsimp only [ε]; ring
          · linarith
          · linarith
        have ht2 : sturmian α (i + p) = true := by rw [← hmatch0, ht1]
        have h2 := (sturmian_iff_fract hα1 (i + p)).mp ht2
        rw [hxip] at h2
        linarith
      · have hε_neg : ε < 0 := by
          have hne : ε ≠ 0 := fun h0 => by simp [δ, h0] at hδ0
          exact lt_of_le_of_ne (not_lt.mp hε) hne
        have hδeq : δ = -ε := abs_of_neg hε_neg
        have hceq : c = 1 - α := by simp only [c, hε, ↓reduceIte]
        rw [hceq] at hlo hhi
        -- x_i = z i + α - 1 ∈ [0, δ)
        have hxi : Int.fract (((i + 1 : ℕ) : ℝ) * α) = z (i : ℤ) + α - 1 := by
          apply fract_eq_of_int_add (Ki + 1)
          · have h1 : ((i + 1 : ℕ) : ℝ) * α = ((i : ℤ) : ℝ) * α + α := by push_cast; ring
            rw [h1, hzi_decom]; push_cast; ring
          · linarith
          · linarith
        have hf1 : sturmian α i ≠ true := by
          intro ht1
          have h1 := (sturmian_iff_fract hα1 i).mp ht1
          rw [hxi] at h1; linarith
        have hxip : Int.fract (((i + p + 1 : ℕ) : ℝ) * α) = z (i : ℤ) + α + ε := by
          apply fract_eq_of_int_add (Ki + m)
          · have h1 : ((i + p + 1 : ℕ) : ℝ) * α = ((i : ℤ) : ℝ) * α + α + (p : ℝ) * α := by
              push_cast; ring
            rw [h1, hzi_decom]; push_cast; dsimp only [ε]; ring
          · linarith
          · linarith
        have ht2 : sturmian α (i + p) = true :=
          (sturmian_iff_fract hα1 (i + p)).mpr (by rw [hxip]; linarith)
        rw [← hmatch0] at ht2
        exact hf1 ht2
    · -- t = i + k + 1 with k < r: z t = x_{i+k} lands directly in J, contradicting match at k.
      let k : ℕ := (t - (i : ℤ) - 1).toNat
      have hk_lt : k < r := by omega
      have ht_eq : t = ((i + k + 1 : ℕ) : ℤ) := by omega
      have hmatchk := hrun k hk_lt
      have hzt_eq : z t = Int.fract (((i + k + 1 : ℕ) : ℝ) * α) := by
        dsimp only [z]; rw [ht_eq]; push_cast; rfl
      rw [hzt_eq] at hlo hhi
      set Kk : ℤ := ⌊((i + k + 1 : ℕ) : ℝ) * α⌋
      set xk := Int.fract (((i + k + 1 : ℕ) : ℝ) * α)
      have hxk_decom : ((i + k + 1 : ℕ) : ℝ) * α = (Kk : ℝ) + xk := (Int.floor_add_fract _).symm
      by_cases hε : 0 < ε
      · have hδeq : δ = ε := abs_of_pos hε
        have hceq : c = 1 - α - δ := by simp only [c, hε, ↓reduceIte]
        rw [hceq] at hlo hhi
        have hf1 : sturmian α (i + k) ≠ true := by
          intro ht1
          have h1 := (sturmian_iff_fract hα1 (i + k)).mp ht1
          linarith
        have hxkp : Int.fract (((i + k + p + 1 : ℕ) : ℝ) * α) = xk + ε := by
          apply fract_eq_of_int_add (Kk + m)
          · have h1 : ((i + k + p + 1 : ℕ) : ℝ) * α = ((i + k + 1 : ℕ) : ℝ) * α + (p : ℝ) * α := by
              push_cast; ring
            rw [h1, hxk_decom]; push_cast; dsimp only [ε]; ring
          · linarith
          · linarith
        have ht2 : sturmian α (i + k + p) = true :=
          (sturmian_iff_fract hα1 (i + k + p)).mpr (by rw [hxkp]; linarith)
        rw [← hmatchk] at ht2
        exact hf1 ht2
      · have hε_neg : ε < 0 := by
          have hne : ε ≠ 0 := fun h0 => by simp [δ, h0] at hδ0
          exact lt_of_le_of_ne (not_lt.mp hε) hne
        have hδeq : δ = -ε := abs_of_neg hε_neg
        have hceq : c = 1 - α := by simp only [c, hε, ↓reduceIte]
        rw [hceq] at hlo hhi
        have ht1 : sturmian α (i + k) = true :=
          (sturmian_iff_fract hα1 (i + k)).mpr (by linarith)
        have hxkp : Int.fract (((i + k + p + 1 : ℕ) : ℝ) * α) = xk + ε := by
          apply fract_eq_of_int_add (Kk + m)
          · have h1 : ((i + k + p + 1 : ℕ) : ℝ) * α = ((i + k + 1 : ℕ) : ℝ) * α + (p : ℝ) * α := by
              push_cast; ring
            rw [h1, hxk_decom]; push_cast; dsimp only [ε]; ring
          · linarith
          · linarith
        have ht2 : sturmian α (i + k + p) = true := by rw [← hmatchk, ht1]
        have h2 := (sturmian_iff_fract hα1 (i + k + p)).mp ht2
        rw [hxkp] at h2
        linarith
  -- Step 2: Explicit backward hit t₀ ≤ i with z t₀ ∈ [c, c + δ) using step -a (shift -e₁).
  have hhit_back : ∃ t₀ : ℤ, t₀ ≤ (i : ℤ) ∧ c ≤ z t₀ ∧ z t₀ < c + δ := by
    set zi := z (i : ℤ)
    have hzi0 : 0 ≤ zi := Int.fract_nonneg _
    have hzi1 : zi < 1 := Int.fract_lt_one _
    set d₀ : ℝ := if c ≤ zi then zi - c else zi + 1 - c
    have hd0_nonneg : 0 ≤ d₀ := by dsimp only [d₀]; split_ifs <;> linarith
    have hfl_nonneg : 0 ≤ ⌊d₀ / e₁⌋ := Int.floor_nonneg.mpr (div_nonneg hd0_nonneg (le_of_lt he1.1))
    let K : ℕ := ⌊d₀ / e₁⌋.toNat
    have hK_cast : (K : ℝ) = (⌊d₀ / e₁⌋ : ℝ) := by
      have : (K : ℤ) = ⌊d₀ / e₁⌋ := Int.toNat_of_nonneg hfl_nonneg
      exact_mod_cast this
    have hK_lo : (K : ℝ) * e₁ ≤ d₀ := by
      rw [hK_cast]
      exact (le_div_iff₀ he1.1).mp (Int.floor_le (d₀ / e₁))
    have hK_hi : d₀ < ((K : ℝ) + 1) * e₁ := by
      rw [hK_cast]
      exact (div_lt_iff₀ he1.1).mp (Int.lt_floor_add_one (d₀ / e₁))
    let t₀ : ℤ := (i : ℤ) - (K : ℤ) * (a : ℤ)
    have ht0_le : t₀ ≤ (i : ℤ) := by
      have : (0 : ℤ) ≤ (K : ℤ) * (a : ℤ) := by positivity
      omega
    have hzt0 : z t₀ = c + (d₀ - (K : ℝ) * e₁) := by
      set Ki : ℤ := ⌊((i : ℤ) : ℝ) * α⌋
      have hzi_decom : ((i : ℤ) : ℝ) * α = (Ki : ℝ) + zi := (Int.floor_add_fract _).symm
      by_cases hcz : c ≤ zi
      · have hd0_eq : d₀ = zi - c := by simp only [d₀, hcz, ↓reduceIte]
        apply fract_eq_of_int_add (Ki - (K : ℤ) * pa)
        · have h1 : (t₀ : ℝ) * α = ((i : ℤ) : ℝ) * α - (K : ℝ) * ((a : ℝ) * α) := by
            dsimp only [t₀]; push_cast; ring
          rw [h1, hzi_decom, hd0_eq]; push_cast; dsimp only [e₁]; ring
        · linarith
        · linarith [he1.2]
      · have hd0_eq : d₀ = zi + 1 - c := by simp only [d₀, hcz, ↓reduceIte]
        apply fract_eq_of_int_add (Ki - (K : ℤ) * pa - 1)
        · have h1 : (t₀ : ℝ) * α = ((i : ℤ) : ℝ) * α - (K : ℝ) * ((a : ℝ) * α) := by
            dsimp only [t₀]; push_cast; ring
          rw [h1, hzi_decom, hd0_eq]; push_cast; dsimp only [e₁]; ring
        · linarith
        · linarith [he1.2]
    exact ⟨t₀, ht0_le, by rw [hzt0]; linarith, by rw [hzt0]; linarith [he1.2]⟩
  -- Step 3: Maximize t_prev ∈ [t₀, i] with z t_prev ∈ [c, c + δ).
  obtain ⟨t₀, ht0_le, ht0_lo, ht0_hi⟩ := hhit_back
  classical
  let S : Finset ℤ := (Finset.Icc t₀ (i : ℤ)).filter (fun t => c ≤ z t ∧ z t < c + δ)
  have hS_ne : S.Nonempty := ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl t₀, ht0_le⟩, ht0_lo, ht0_hi⟩⟩
  let tp : ℤ := S.max' hS_ne
  have htp_mem : tp ∈ S := Finset.max'_mem S hS_ne
  have htp_le_i : tp ≤ (i : ℤ) := (Finset.mem_Icc.mp (Finset.mem_filter.mp htp_mem).1).2
  have htp_lo : c ≤ z tp := (Finset.mem_filter.mp htp_mem).2.1
  have htp_hi : z tp < c + δ := (Finset.mem_filter.mp htp_mem).2.2
  have htp_lt_i : tp < (i : ℤ) := by
    by_contra hge
    have heq : tp = (i : ℤ) := by omega
    rw [heq] at htp_lo htp_hi
    exact hmiss (i : ℤ) (le_refl _) (by omega) ⟨htp_lo, htp_hi⟩
  -- Step 4: Three-gap forward return step from tp: ∃ s ≤ a + b, 0 < s ∧ z (tp + s) ∈ [c, c + δ).
  have hstep : ∃ s : ℕ, 0 < s ∧ s ≤ a + b ∧ c ≤ z (tp + (s : ℤ)) ∧ z (tp + (s : ℤ)) < c + δ := by
    set y := z tp
    set Kp : ℤ := ⌊(tp : ℝ) * α⌋
    have hyp_decom : (tp : ℝ) * α = (Kp : ℝ) + y := (Int.floor_add_fract _).symm
    by_cases h1 : y < c + δ - e₁
    · refine ⟨a, ha, by omega, ?_, ?_⟩
      · have hza : z (tp + (a : ℤ)) = y + e₁ := by
          apply fract_eq_of_int_add (Kp + pa)
          · have hcast : ((tp + (a : ℤ) : ℤ) : ℝ) * α = (tp : ℝ) * α + (a : ℝ) * α := by
              push_cast; ring
            rw [hcast, hyp_decom]; push_cast; dsimp only [e₁]; ring
          · linarith [he1.1]
          · linarith
        rw [hza]; linarith [he1.1]
      · have hza : z (tp + (a : ℤ)) = y + e₁ := by
          apply fract_eq_of_int_add (Kp + pa)
          · have hcast : ((tp + (a : ℤ) : ℤ) : ℝ) * α = (tp : ℝ) * α + (a : ℝ) * α := by
              push_cast; ring
            rw [hcast, hyp_decom]; push_cast; dsimp only [e₁]; ring
          · linarith [he1.1]
          · linarith
        rw [hza]; linarith
    · by_cases h2 : c + e₂ ≤ y
      · refine ⟨b, hb, by omega, ?_, ?_⟩
        · have hzb : z (tp + (b : ℤ)) = y - e₂ := by
            apply fract_eq_of_int_add (Kp + pb)
            · have hcast : ((tp + (b : ℤ) : ℤ) : ℝ) * α = (tp : ℝ) * α + (b : ℝ) * α := by
                push_cast; ring
              rw [hcast, hyp_decom]; push_cast; dsimp only [e₂]; ring
            · linarith
            · linarith [he2.1]
          rw [hzb]; linarith
        · have hzb : z (tp + (b : ℤ)) = y - e₂ := by
            apply fract_eq_of_int_add (Kp + pb)
            · have hcast : ((tp + (b : ℤ) : ℤ) : ℝ) * α = (tp : ℝ) * α + (b : ℝ) * α := by
                push_cast; ring
              rw [hcast, hyp_decom]; push_cast; dsimp only [e₂]; ring
            · linarith
            · linarith [he2.1]
          rw [hzb]; linarith [he2.1]
      · push Not at h1 h2
        refine ⟨a + b, by omega, le_refl _, ?_, ?_⟩
        · have hzab : z (tp + ((a + b : ℕ) : ℤ)) = y + e₁ - e₂ := by
            apply fract_eq_of_int_add (Kp + pa + pb)
            · have hcast : ((tp + ((a + b : ℕ) : ℤ) : ℤ) : ℝ) * α =
                  (tp : ℝ) * α + (a : ℝ) * α + (b : ℝ) * α := by push_cast; ring
              rw [hcast, hyp_decom]; push_cast; dsimp only [e₁, e₂]; ring
            · linarith [he2.2]
            · linarith [he1.2]
          rw [hzab]; linarith [he2.2]
        · have hzab : z (tp + ((a + b : ℕ) : ℤ)) = y + e₁ - e₂ := by
            apply fract_eq_of_int_add (Kp + pa + pb)
            · have hcast : ((tp + ((a + b : ℕ) : ℤ) : ℤ) : ℝ) * α =
                  (tp : ℝ) * α + (a : ℝ) * α + (b : ℝ) * α := by push_cast; ring
              rw [hcast, hyp_decom]; push_cast; dsimp only [e₁, e₂]; ring
            · linarith [he2.2]
            · linarith [he1.2]
          rw [hzab]; linarith [he1.2]
  obtain ⟨s, hs_pos, hs_le, hs_lo, hs_hi⟩ := hstep
  -- Step 5: By maximality of tp in S, tp + s > i; by hmiss, tp + s > i + r.
  have hgt_i : (i : ℤ) < tp + (s : ℤ) := by
    by_contra hle
    push Not at hle
    have hmem : tp + (s : ℤ) ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, hle⟩, hs_lo, hs_hi⟩
      have htp_ge : t₀ ≤ tp := (Finset.mem_Icc.mp (Finset.mem_filter.mp htp_mem).1).1
      omega
    have hmax := Finset.le_max' S (tp + (s : ℤ)) hmem
    omega
  have hgt_ir : (i + r : ℤ) < tp + (s : ℤ) := by
    by_contra hle
    push Not at hle
    exact hmiss (tp + (s : ℤ)) (by omega) hle ⟨hs_lo, hs_hi⟩
  omega

/-- Symmetric wrapper for `sturmian_three_gap_run_bound`: `a` and `b` may carry opposite signs
`sgn ∈ {1, -1}`. -/
theorem sturmian_three_gap_run_bound_sym {α : ℝ} (hα0 : 0 < α) (hα2 : α < 1 / 2)
    {p i r a b : ℕ} {m pa pb : ℤ} {sgn : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) (hr : 1 ≤ r)
    (hδ0 : 0 < |(p : ℝ) * α - (m : ℝ)|) (hδα : |(p : ℝ) * α - (m : ℝ)| < α)
    (ha : 0 < a) (hb : 0 < b)
    (he1 : 0 < sgn * ((a : ℝ) * α - (pa : ℝ)) ∧ sgn * ((a : ℝ) * α - (pa : ℝ)) < |(p : ℝ) * α - (m : ℝ)|)
    (he2 : 0 < (-sgn) * ((b : ℝ) * α - (pb : ℝ)) ∧ (-sgn) * ((b : ℝ) * α - (pb : ℝ)) < |(p : ℝ) * α - (m : ℝ)|)
    (hrun : ∀ k < r, sturmian α (i + k) = sturmian α (i + k + p)) :
    r + 2 ≤ a + b := by
  rcases hsgn with rfl | rfl
  · simp only [one_mul, neg_mul, neg_sub] at he1 he2
    exact sturmian_three_gap_run_bound hα0 hα2 hr hδ0 hδα ha hb he1 he2 hrun
  · simp only [neg_mul, one_mul, neg_sub, neg_neg] at he1 he2
    have h := sturmian_three_gap_run_bound hα0 hα2 hr hδ0 hδα hb ha he2 he1 hrun
    omega

/-! ## Section 2: Colour Match Projection -/

/-- When `y` and `y'` have disjoint alphabets, a match in `colour u y y'` projects to a match in
`u` and a colour match in `y` or `y'`. -/
theorem colour_match_implies {d : ℕ} {u : ℕ → Bool} {y y' : ℕ → Fin d}
    (hdisj : ∀ a b, y a ≠ y' b) {n p : ℕ}
    (h : colour u y y' n = colour u y y' (n + p)) :
    u n = u (n + p) ∧
    (u n = true → y (countTrue u n) = y (countTrue u (n + p))) ∧
    (u n = false → y' (countFalse u n) = y' (countFalse u (n + p))) := by
  unfold colour at h
  cases h1 : u n <;> cases h2 : u (n + p)
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨rfl, fun hc => Bool.noConfusion hc, fun _ => h⟩
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at h
    exact False.elim (hdisj _ _ h.symm)
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at h
    exact False.elim (hdisj _ _ h)
  · simp only [h1, h2, ↓reduceIte] at h
    exact ⟨rfl, fun _ => h, fun hc => Bool.noConfusion hc⟩


end BalancedRepetitionThreshold



namespace BalancedReturn

/-- The structural conclusion for every periodically coloured mechanical word
below the8/3 budget: either equal periods, or one of two explicit golden
lattices. This theorem does not assert the missing Hubert representation. -/
lemma small_colored_lattice_structure {A : Type*} (P Q d e δ : ℕ)
    (hP : 0 < P) (hQ : 0 < Q) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hδ : 1 ≤ δ) (hde : d + e ≤ 2 * δ)
    (hPB : P = 2 ^ (d - 1) ∨ 4 * P ≤ 3 * 2 ^ (d - 1))
    (hQB : Q = 2 ^ (e - 1) ∨ 4 * Q ≤ 3 * 2 ^ (e - 1))
    (theta x : ℝ) (hirr : Irrational theta) (htheta : theta < 1)
    (zero one : ℤ → A) (hz : Function.Periodic zero (P : ℤ))
    (ho : Function.Periodic one (Q : ℤ))
    (hE : asymptoticExponent (color theta x zero one) <
      ENNReal.ofReal (1 + ((8 : ℝ) / 3) / ((2 : ℝ) ^ (δ - 1)) ^ 2)) :
    P = Q ∨ ∃ s : ℕ, 0 < s ∧ (Q = P * 4 ^ s ∨ P = Q * 4 ^ s) ∧
      ∃ S : ℝ, S ≠ 0 ∧ ∃ v : Bool, ∃ n : ℕ, (s = 1 → v = false) ∧
        ∀ z : ℝ, (z ∈ BalancedFib.frequencyLattice theta ↔
          Real.goldenRatio ^ n * (S * z) ∈
            BalancedFib.representativeLattice ((4 : ℤ) ^ s) v) := by
  obtain ⟨hp, hq, hde', hgold⟩ := small_colored_forces_maximal_periods P Q d e δ
    hP hQ hd he hδ hde hPB hQB theta x hirr htheta zero one hz ho hE
  rcases BalancedPeriodGap.maximal_alphabet_period_ratio P Q d e δ hd he hde' hp hq with
    heq | ⟨s, hs, hratio⟩
  · exact Or.inl heq
  right
  refine ⟨s, hs, hratio, ?_⟩
  have ht : theta ≠ 1 := by simpa using hirr.ne_int 1
  have hrealP : (P : ℝ) ≠ 0 := by positivity
  have hrealQ : (Q : ℝ) ≠ 0 := by positivity
  have hrealJ : (↑((4 : ℤ) ^ s) : ℝ) ≠ 0 := by positivity
  apply BalancedFib.golden_dyadic_ratio_lattice_forms theta ht s hs
  rcases hratio with hratio | hratio
  · left
    have hQR : (Q : ℝ) = (P : ℝ) * (↑((4 : ℤ) ^ s) : ℝ) := by
      exact_mod_cast hratio
    have htrans : transformedSlope (P : ℝ) (Q : ℝ) theta =
        theta / ((↑((4 : ℤ) ^ s) : ℝ) * (1 - theta)) := by
      unfold transformedSlope
      rw [hQR]
      field_simp [hrealP, hrealJ, sub_ne_zero.mpr ht.symm] <;> ring
    rw [← htrans]
    exact hgold
  · right
    have hPR : (P : ℝ) = (Q : ℝ) * (↑((4 : ℤ) ^ s) : ℝ) := by
      exact_mod_cast hratio
    have htrans : transformedSlope (P : ℝ) (Q : ℝ) theta =
        (↑((4 : ℤ) ^ s) : ℝ) * theta / (1 - theta) := by
      unfold transformedSlope
      rw [hPR]
      field_simp [hrealQ, sub_ne_zero.mpr ht.symm] <;> ring
    rw [← htrans]
    exact hgold

end BalancedReturn

/-! Own frequency/homogenization ingredient. No whole-root proof. -/
namespace BalancedFrequency
open Filter Set
open scoped Topology

lemma quasi_additive_frequency (f : ℕ → ℝ) (hzero : f 0 = 0)
    (hbound : ∀ n, 0 ≤ f n ∧ f n ≤ n)
    (hdefect : ∀ m n, |f (m + n) - f m - f n| ≤ 1) :
    ∃ alpha ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => f n / n) atTop (𝓝 alpha) ∧
      ∀ n : ℕ, |f n - (n : ℝ) * alpha| ≤ 1 := by
  let u : ℕ → ℝ := fun n => f n + 1
  let v : ℕ → ℝ := fun n => -f n + 1
  have hu : Subadditive u := by
    intro m n
    have hh := (abs_le.mp (hdefect m n)).2
    dsimp [u]
    linarith
  have hv : Subadditive v := by
    intro m n
    have hh := (abs_le.mp (hdefect m n)).1
    dsimp [v]
    linarith
  have huB : BddBelow (Set.range fun n => u n / n) := by
    refine ⟨0, ?_⟩
    rintro x ⟨n, rfl⟩
    exact div_nonneg (by dsimp [u]; have := (hbound n).1; linarith) (Nat.cast_nonneg n)
  have hvB : BddBelow (Set.range fun n => v n / n) := by
    refine ⟨-1, ?_⟩
    rintro x ⟨n, rfl⟩
    by_cases hn : n = 0
    · simp [hn]
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    apply (le_div_iff₀ hnpos).mpr
    dsimp [v]
    have := (hbound n).2
    linarith
  have huL := hu.tendsto_lim huB
  have hvL := hv.tendsto_lim hvB
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum : hu.lim + hv.lim = 0 := by
    apply tendsto_nhds_unique (huL.add hvL)
    convert h2 using 1
    ext n
    dsimp [u, v]
    ring
  have hF : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 hu.lim) := by
    have hh := huL.sub h1
    simp only [sub_zero] at hh
    convert hh using 1
    ext n
    dsimp [u]
    ring
  have hinterval : hu.lim ∈ Set.Icc (0 : ℝ) 1 := by
    apply isClosed_Icc.mem_of_tendsto hF
    filter_upwards [] with n
    constructor
    · exact div_nonneg (hbound n).1 (Nat.cast_nonneg n)
    · by_cases hn : n = 0
      · simp [hn]
      exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr (hbound n).2
  refine ⟨hu.lim, hinterval, hF, fun n => ?_⟩
  by_cases hn : n = 0
  · simp [hn, hzero]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hU := hu.lim_le_div huB hn
  have hV := hv.lim_le_div hvB hn
  have hU' := (le_div_iff₀ hnpos).mp hU
  have hV' := (le_div_iff₀ hnpos).mp hV
  dsimp [u, v] at hU' hV'
  rw [abs_le]
  constructor <;> nlinarith [congrArg (fun t : ℝ => (n : ℝ) * t) hsum]

end BalancedFrequency

namespace BalancedFrequency
open Filter Set
open scoped Topology

variable {A : Type*} [DecidableEq A]

def count (w : ℕ → A) (a : A) (i n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun j => w (i + j) = a)).card

def OneBalanced (w : ℕ → A) : Prop :=
  ∀ a i j n, count w a i n ≤ count w a j n + 1

lemma count_succ (w : ℕ → A) (a : A) (i n : ℕ) :
    count w a i (n + 1) = count w a i n + if w (i + n) = a then 1 else 0 := by
  classical
  by_cases h : w (i + n) = a <;> simp [count, Finset.range_add_one, Finset.filter_insert, h]

lemma count_add (w : ℕ → A) (a : A) (i m n : ℕ) :
    count w a i (m + n) = count w a i m + count w a (i + m) n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [Nat.add_succ, count_succ, count_succ, ih]
    simp only [Nat.add_assoc]

lemma count_le_length (w : ℕ → A) (a : A) (i n : ℕ) : count w a i n ≤ n := by
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)

lemma count_defect (w : ℕ → A) (hw : OneBalanced w) (a : A) (i m n : ℕ) :
    |(count w a i (m + n) : ℝ) - (count w a i m : ℝ) - (count w a i n : ℝ)| ≤ 1 := by
  rw [count_add]
  push_cast
  have hi : (count w a (i + m) n : ℝ) ≤ (count w a i n : ℝ) + 1 := by
    exact_mod_cast hw a (i + m) i n
  have hj : (count w a i n : ℝ) ≤ (count w a (i + m) n : ℝ) + 1 := by
    exact_mod_cast hw a i (i + m) n
  rw [abs_le]
  constructor <;> linarith

lemma shifted_prefix_frequency (w : ℕ → A) (hw : OneBalanced w) (a : A) (i : ℕ) :
    ∃ alpha ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => (count w a i n : ℝ) / n) atTop (𝓝 alpha) ∧
      ∀ n : ℕ, |(count w a i n : ℝ) - (n : ℝ) * alpha| ≤ 1 := by
  apply quasi_additive_frequency (fun n => (count w a i n : ℝ))
  · simp [count]
  · intro n
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast count_le_length w a i n⟩
  · exact count_defect w hw a i

/-- The same frequency controls every interval, uniformly in the start. -/
lemma balanced_letter_frequency (w : ℕ → A) (hw : OneBalanced w) (a : A) :
    ∃ alpha ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => (count w a 0 n : ℝ) / n) atTop (𝓝 alpha) ∧
      ∀ i n : ℕ, |(count w a i n : ℝ) - (n : ℝ) * alpha| ≤ 1 := by
  obtain ⟨alpha, ha, hlim, hprefix⟩ := shifted_prefix_frequency w hw a 0
  refine ⟨alpha, ha, hlim, fun i n => ?_⟩
  obtain ⟨beta, hb, hlimb, hshift⟩ := shifted_prefix_frequency w hw a i
  have heq : alpha = beta := by
    by_contra hne
    have habs : 0 < |alpha - beta| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨k, hk⟩ := exists_nat_gt (3 / |alpha - beta|)
    have hlarge : 3 < (k : ℝ) * |alpha - beta| := (div_lt_iff₀ habs).mp hk
    have h0 := abs_le.mp (hprefix k)
    have h1 := abs_le.mp (hshift k)
    have hc0 : (count w a 0 k : ℝ) ≤ (count w a i k : ℝ) + 1 := by exact_mod_cast hw a 0 i k
    have hc1 : (count w a i k : ℝ) ≤ (count w a 0 k : ℝ) + 1 := by exact_mod_cast hw a i 0 k
    have hsmall : |(k : ℝ) * (alpha - beta)| ≤ 3 := by
      rw [abs_le]
      constructor <;> nlinarith
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)] at hsmall
    linarith
  rw [heq]
  exact hshift n

end BalancedFrequency

/-! Own intercept construction for an integral prefix-count sequence.
No Hubert/Beatty-cover classification is assumed. Supporting lemma only. -/
namespace BalancedFrequency
open Set

lemma discrepancy_difference_ne_int (f : ℕ → ℤ) (alpha : ℝ) (hi : Irrational alpha)
    (m n : ℕ) (hmn : m ≠ n) (k : ℤ) :
    ((f m : ℝ) - (m : ℝ) * alpha) - ((f n : ℝ) - (n : ℝ) * alpha) ≠ k := by
  intro heq
  have hd : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
  have hir := hi.intCast_mul hd
  apply hir.ne_int (f m - f n - k)
  push_cast
  linarith

lemma eventual_floor_of_discrepancy_diameter (f : ℕ → ℤ) (alpha : ℝ)
    (hi : Irrational alpha)
    (hdiam : ∀ m n, |((f m : ℝ) - (m : ℝ) * alpha) -
      ((f n : ℝ) - (n : ℝ) * alpha)| ≤ 1) :
    ∃ beta : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      f n = ⌊(n : ℝ) * alpha + beta⌋ := by
  let b : ℕ → ℝ := fun n => (f n : ℝ) - (n : ℝ) * alpha
  have hle : ∀ m n, b m - b n ≤ 1 := fun m n => (abs_le.mp (hdiam m n)).2
  have hstrict : ∀ m n, b m - b n < 1 := by
    intro m n
    by_cases hmn : m = n
    · simp [hmn]
    have hne : b m - b n ≠ 1 := by
      simpa only [b, Int.cast_one] using discrepancy_difference_ne_int f alpha hi m n hmn 1
    have hh := hle m n
    by_contra hno
    exact hne (by linarith)
  have hbinj : Function.Injective b := by
    intro m n hbeq
    by_contra hmn
    have hne := discrepancy_difference_ne_int f alpha hi m n hmn 0
    apply hne
    have hz : b m - b n = 0 := sub_eq_zero.mpr hbeq
    simpa only [b, Int.cast_zero] using hz
  have hbd : BddAbove (Set.range b) := by
    refine ⟨b 0 + 1, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hh := hle n 0
    linarith
  let beta := sSup (Set.range b)
  have hbelow : ∀ n, b n ≤ beta := fun n => le_csSup hbd (Set.mem_range_self n)
  have habove : ∀ n, beta ≤ b n + 1 := by
    intro n
    apply csSup_le (Set.range_nonempty b)
    rintro _ ⟨m, rfl⟩
    have hh := hle m n
    linarith
  have htail : ∃ N : ℕ, ∀ n, N ≤ n → beta - b n < 1 := by
    by_cases hex : ∃ k, beta - b k = 1
    · obtain ⟨k, hk⟩ := hex
      refine ⟨k + 1, fun n hn => ?_⟩
      have hh := habove n
      have hneq : beta - b n ≠ 1 := by
        intro hbad
        have hbn : b n = b k := by linarith
        have hnk := hbinj hbn
        omega
      by_contra hno
      exact hneq (by linarith)
    · refine ⟨0, fun n _ => ?_⟩
      have hh := habove n
      have hneq : beta - b n ≠ 1 := fun hn => hex ⟨n, hn⟩
      by_contra hno
      exact hneq (by linarith)
  obtain ⟨N, hN⟩ := htail
  refine ⟨beta, N, fun n hn => ?_⟩
  symm
  apply Int.floor_eq_iff.mpr
  have h1 := hbelow n
  have h2 := hN n hn
  dsimp [b] at h1 h2
  constructor <;> linarith

end BalancedFrequency

namespace BalancedFrequency
open Filter Set
open scoped Topology
variable {A : Type*} [DecidableEq A]

lemma prefix_discrepancy_of_interval_bound (w : ℕ → A) (a : A) (alpha : ℝ)
    (hb : ∀ i n, |(count w a i n : ℝ) - (n : ℝ) * alpha| ≤ 1) (m n : ℕ) :
    |((count w a 0 m : ℝ) - (m : ℝ) * alpha) -
      ((count w a 0 n : ℝ) - (n : ℝ) * alpha)| ≤ 1 := by
  have aux : ∀ s t : ℕ, s ≤ t →
      |((count w a 0 t : ℝ) - (t : ℝ) * alpha) -
        ((count w a 0 s : ℝ) - (s : ℝ) * alpha)| ≤ 1 := by
    intro s t hst
    have hc : count w a 0 t = count w a 0 s + count w a s (t - s) := by
      have hh := count_add w a 0 s (t - s)
      simpa only [Nat.add_sub_cancel' hst, Nat.zero_add] using hh
    have he : ((count w a 0 t : ℝ) - (t : ℝ) * alpha) -
        ((count w a 0 s : ℝ) - (s : ℝ) * alpha) =
        (count w a s (t - s) : ℝ) - ((t - s : ℕ) : ℝ) * alpha := by
      rw [hc, Nat.cast_add, Nat.cast_sub hst]
      ring
    rw [he]
    exact hb s (t - s)
  rcases le_total m n with h | h
  · rw [abs_sub_comm]
    exact aux m n h
  · exact aux n m h

/-- An irrational-frequency balanced letter has a literal mechanical tail.
The at-most-one ambiguous prefix is skipped; no recurrence is assumed. -/
lemma balanced_irrational_letter_mechanical_tail (w : ℕ → A) (a : A)
    (alpha : ℝ) (hi : Irrational alpha)
    (hb : ∀ i n, |(count w a i n : ℝ) - (n : ℝ) * alpha| ≤ 1) :
    ∃ beta : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (if w n = a then (1 : ℤ) else 0) =
        ⌊((n + 1 : ℕ) : ℝ) * alpha + beta⌋ - ⌊(n : ℝ) * alpha + beta⌋ := by
  have hdiam : ∀ m n, |(((count w a 0 m : ℕ) : ℤ) : ℝ) - (m : ℝ) * alpha -
      ((((count w a 0 n : ℕ) : ℤ) : ℝ) - (n : ℝ) * alpha)| ≤ 1 := by
    intro m n
    simpa only [Int.cast_natCast] using prefix_discrepancy_of_interval_bound w a alpha hb m n
  obtain ⟨beta, N, hN⟩ := eventual_floor_of_discrepancy_diameter
    (fun n => (count w a 0 n : ℤ)) alpha hi hdiam
  refine ⟨beta, N, fun n hn => ?_⟩
  rw [← hN n hn, ← hN (n + 1) (by omega)]
  have hc := count_succ w a 0 n
  simp only [Nat.zero_add] at hc
  by_cases h : w n = a
  · simp only [h, ↓reduceIte] at hc ⊢
    have hcast : (count w a 0 (n + 1) : ℤ) = (count w a 0 n : ℤ) + 1 := by exact_mod_cast hc
    omega
  · simp only [h, ↓reduceIte] at hc ⊢
    rw [hc]
    simp

end BalancedFrequency

/-! Own rational-frequency periodic-tail ingredient, via an integer energy.
Supporting classification result only; not a root solution. -/
namespace BalancedFrequency
open Finset Set

lemma increment_eventually_eq_of_lower_bound (f : ℕ → ℤ) (p B : ℤ) (q : ℕ)
    (hq : 0 < q)
    (hbound : ∀ n, |(q : ℤ) * f n - p * (n : ℤ)| ≤ B)
    (hinc : ∀ n, p ≤ f (n + q) - f n) :
    ∃ N : ℕ, ∀ n, N ≤ n → f (n + q) - f n = p := by
  let F : ℕ → ℤ := fun n => (q : ℤ) * f n - p * (n : ℤ)
  let E : ℕ → ℤ := fun n => ∑ j ∈ Finset.range q, F (n + j)
  have hF : ∀ n, F n ≤ F (n + q) := by
    intro n
    have hh := mul_le_mul_of_nonneg_left (hinc n) (Int.natCast_nonneg q)
    dsimp [F]
    push_cast
    nlinarith
  have hE : ∀ n, E (n + 1) + F n = E n + F (n + q) := by
    intro n
    have hs := Finset.sum_range_succ (fun j => F (n + j)) q
    have ht := Finset.sum_range_succ' (fun j => F (n + j)) q
    have heq : (∑ j ∈ Finset.range q, F (n + (j + 1))) = E (n + 1) := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      omega
    rw [heq] at ht
    have ht' : (∑ j ∈ Finset.range (q + 1), F (n + j)) = E (n + 1) + F n := by
      simpa only [Nat.add_zero] using ht
    exact ht'.symm.trans hs
  have hmono : Monotone E := by
    apply monotone_nat_of_le_succ
    intro n
    have hh := hE n
    have hhn := hF n
    linarith
  have hbd : BddAbove (Set.range E) := by
    refine ⟨(q : ℤ) * B, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hh : E n ≤ ∑ _j ∈ Finset.range q, B := by
      apply Finset.sum_le_sum
      intro j _
      exact (le_abs_self (F (n + j))).trans (hbound (n + j))
    simpa [Finset.sum_const, nsmul_eq_mul] using hh
  obtain ⟨N, hN⟩ := Int.csSup_mem (Set.range_nonempty E) hbd
  have htail : ∀ n, N ≤ n → E n = sSup (Set.range E) := by
    intro n hn
    apply le_antisymm (le_csSup hbd (Set.mem_range_self n))
    rw [← hN]
    exact hmono hn
  refine ⟨N, fun n hn => ?_⟩
  have hsame : E (n + 1) = E n := (htail (n + 1) (by omega)).trans (htail n hn).symm
  have hFE : F (n + q) = F n := by have := hE n; linarith
  have hprod : (q : ℤ) * (f (n + q) - f n - p) = 0 := by
    dsimp [F] at hFE
    push_cast at hFE
    linear_combination hFE
  have hqne : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hz := (mul_eq_zero.mp hprod).resolve_left hqne
  omega

lemma increment_eventually_eq_of_balanced (f : ℕ → ℤ) (p B : ℤ) (q : ℕ)
    (hq : 0 < q)
    (hbound : ∀ n, |(q : ℤ) * f n - p * (n : ℤ)| ≤ B)
    (hbalanced : ∀ i j, f (i + q) - f i ≤ f (j + q) - f j + 1) :
    ∃ N : ℕ, ∀ n, N ≤ n → f (n + q) - f n = p := by
  by_cases hpos : ∀ n, p ≤ f (n + q) - f n
  · exact increment_eventually_eq_of_lower_bound f p B q hq hbound hpos
  have hneg : ∀ n, f (n + q) - f n ≤ p := by
    push_neg at hpos
    obtain ⟨i, hi⟩ := hpos
    intro n
    have hh := hbalanced n i
    omega
  have hb : ∀ n, |(q : ℤ) * (-f n) - (-p) * (n : ℤ)| ≤ B := by
    intro n
    convert hbound n using 1
    rw [show (q : ℤ) * (-f n) - (-p) * (n : ℤ) = -((q : ℤ) * f n - p * (n : ℤ)) by ring, abs_neg]
  obtain ⟨N, hN⟩ := increment_eventually_eq_of_lower_bound (fun n => -f n) (-p) B q hq hb
    (fun n => by have := hneg n; linarith)
  exact ⟨N, fun n hn => by have := hN n hn; linarith⟩

end BalancedFrequency

namespace BalancedFrequency
variable {A : Type*} [DecidableEq A]

lemma balanced_rational_letter_periodic_tail (w : ℕ → A) (hw : OneBalanced w) (a : A)
    (alpha : ℝ) (p : ℤ) (q : ℕ) (hq : 0 < q) (halpha : (q : ℝ) * alpha = p)
    (hb : ∀ i n, |(count w a i n : ℝ) - (n : ℝ) * alpha| ≤ 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (w (n + q) = a ↔ w n = a) := by
  let f : ℕ → ℤ := fun n => (count w a 0 n : ℤ)
  have hbound : ∀ n, |(q : ℤ) * f n - p * (n : ℤ)| ≤ (q : ℤ) := by
    intro n
    have he : (q : ℝ) * (count w a 0 n : ℝ) - (p : ℝ) * (n : ℝ) =
        (q : ℝ) * ((count w a 0 n : ℝ) - (n : ℝ) * alpha) := by
      linear_combination (n : ℝ) * halpha
    have hh : |(q : ℝ) * (count w a 0 n : ℝ) - (p : ℝ) * (n : ℝ)| ≤ q := by
      rw [he, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb 0 n) (Nat.cast_nonneg q)
    dsimp [f]
    exact_mod_cast hh
  have hinc : ∀ n, f (n + q) - f n = (count w a n q : ℤ) := by
    intro n
    have hc := count_add w a 0 n q
    simp only [Nat.zero_add] at hc
    have hcast : (count w a 0 (n + q) : ℤ) =
        (count w a 0 n : ℤ) + (count w a n q : ℤ) := by exact_mod_cast hc
    dsimp [f]
    omega
  have hbalanced : ∀ i j, f (i + q) - f i ≤ f (j + q) - f j + 1 := by
    intro i j
    rw [hinc i, hinc j]
    exact_mod_cast hw a i j q
  obtain ⟨N, hN⟩ := increment_eventually_eq_of_balanced f p q q hq hbound hbalanced
  have hstep : ∀ n, (if w n = a then (1 : ℤ) else 0) = f (n + 1) - f n := by
    intro n
    have hc := count_succ w a 0 n
    simp only [Nat.zero_add] at hc
    by_cases h : w n = a
    · simp only [h, ↓reduceIte] at hc ⊢
      have hh : (count w a 0 (n + 1) : ℤ) = (count w a 0 n : ℤ) + 1 := by exact_mod_cast hc
      dsimp [f]
      omega
    · simp only [h, ↓reduceIte] at hc ⊢
      dsimp [f]
      rw [hc]
      simp
  refine ⟨N, fun n hn => ?_⟩
  have hf : f (n + q) = f n + p := by have := hN n hn; omega
  have hf' : f (n + q + 1) = f (n + 1) + p := by
    have hh := hN (n + 1) (by omega)
    rw [show n + 1 + q = n + q + 1 by omega] at hh
    omega
  have hind : (if w (n + q) = a then (1 : ℤ) else 0) =
      (if w n = a then (1 : ℤ) else 0) := by
    rw [hstep (n + q), hstep n, hf, hf']
    ring
  by_cases h1 : w (n + q) = a <;> by_cases h2 : w n = a <;> simp [h1, h2] at *

end BalancedFrequency

/-!
LICENSE: Apache-2.0, from the open-math-agents repository.
Source credit: @paynebrowning, generic Fourier/Kronecker part of merged
proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R1.H1.lean.
Source blob c419333508854455a19289ad8ee854f09934741a on upstream/main.
Uses: #11430
https://github.com/lefttosolve2/open-math-agents/pull/11430
Merged2026-11-28T00:58:21Z, commit04984045195a2725147b6a8dac29909c772da087.
The source step proves a DIFFERENT real-to-integer Lonely Runner reduction;
none of that target proof or its integer-velocity construction is copied.
Only generic continuous Kronecker approximation is extracted below.
The source cites Bienia-Goddyn-Gvozdjak-Sebo-Tarsi1998 and
Bohman-Holzman-Kleitman2001, refereed papers; the generic Kronecker theorem
is classical. Full source provenance is retained in the accompanying JSON.
This is NOT our code, NOT an OMA root proof, and NOT submission-ready.
-/
namespace BalancedKronecker
noncomputable section

open scoped ComplexConjugate
open Set Submodule MeasureTheory UnitAddTorus

lemma exists_finset_of_mem_span_mFourier {d : ℕ}
    {P : C(UnitAddTorus (Fin d), ℂ)}
    (hP : P ∈ span ℂ (range (mFourier (d := Fin d)))) :
    ∃ (F : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
      0 ∈ F ∧ ∀ x : UnitAddTorus (Fin d), P x = ∑ n ∈ F, c n * mFourier n x := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨n₀, rfl⟩
    refine ⟨insert 0 {n₀}, fun n => if n = n₀ then 1 else 0, Finset.mem_insert_self 0 {n₀}, fun x => ?_⟩
    rcases eq_or_ne n₀ 0 with rfl | hn0
    · simp
    · rw [Finset.sum_insert (Finset.notMem_singleton.mpr hn0.symm), Finset.sum_singleton]
      simp [hn0.symm]
  · refine ⟨{0}, fun _ => 0, Finset.mem_singleton_self 0, fun x => ?_⟩
    simp
  · rintro P₁ P₂ _ _ ⟨F₁, c₁, h0₁, h₁⟩ ⟨F₂, c₂, _, h₂⟩
    refine ⟨F₁ ∪ F₂, fun n => (if n ∈ F₁ then c₁ n else 0) + (if n ∈ F₂ then c₂ n else 0),
      Finset.mem_union_left F₂ h0₁, fun x => ?_⟩
    change P₁ x + P₂ x = _
    rw [h₁ x, h₂ x]
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · have heq1 : (∑ n ∈ F₁, c₁ n * mFourier n x) =
          ∑ n ∈ F₁, (if n ∈ F₁ then c₁ n else 0) * mFourier n x := by
        refine Finset.sum_congr rfl fun n hn => by simp [hn]
      rw [heq1]
      exact Finset.sum_subset (Finset.subset_union_left : F₁ ⊆ F₁ ∪ F₂) fun n _ hn1 => by simp [hn1]
    · have heq2 : (∑ n ∈ F₂, c₂ n * mFourier n x) =
          ∑ n ∈ F₂, (if n ∈ F₂ then c₂ n else 0) * mFourier n x := by
        refine Finset.sum_congr rfl fun n hn => by simp [hn]
      rw [heq2]
      exact Finset.sum_subset (Finset.subset_union_right : F₂ ⊆ F₁ ∪ F₂) fun n _ hn2 => by simp [hn2]
  · rintro a P₁ _ ⟨F₁, c₁, h0₁, h₁⟩
    refine ⟨F₁, fun n => a * c₁ n, h0₁, fun x => ?_⟩
    change a * P₁ x = _
    rw [h₁ x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring

lemma exists_mFourier_approx {d : ℕ} (fC : C(UnitAddTorus (Fin d), ℂ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (P : C(UnitAddTorus (Fin d), ℂ)) (F : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
      0 ∈ F ∧ ‖P - fC‖ < δ ∧
      ∀ x : UnitAddTorus (Fin d), P x = ∑ n ∈ F, c n * mFourier n x := by
  have h_top : (span ℂ (range (mFourier (d := Fin d)))).topologicalClosure = ⊤ :=
    UnitAddTorus.span_mFourier_closure_eq_top
  have hfC_mem : fC ∈ (span ℂ (range (mFourier (d := Fin d)))).topologicalClosure := by
    rw [h_top]; trivial
  have hfC_cl : (fC : C(UnitAddTorus (Fin d), ℂ)) ∈
      closure ((span ℂ (range (mFourier (d := Fin d)))) : Set C(UnitAddTorus (Fin d), ℂ)) := by
    rwa [← Submodule.topologicalClosure_coe]
  rw [Metric.mem_closure_iff] at hfC_cl
  obtain ⟨P, hP_mem, hP_dist⟩ := hfC_cl δ hδ
  have hP_norm : ‖P - fC‖ < δ := by rwa [dist_comm, dist_eq_norm] at hP_dist
  obtain ⟨F, c, h0F, hP_eval⟩ := exists_finset_of_mem_span_mFourier hP_mem
  exact ⟨P, F, c, h0F, hP_norm, hP_eval⟩

lemma mFourier_eval_add {d : ℕ} (n : Fin d → ℤ) (x y : UnitAddTorus (Fin d)) :
    mFourier n (x + y) = mFourier n x * mFourier n y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, zsmul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

lemma mFourier_eval_nsmul {d : ℕ} (n : Fin d → ℤ) (m : ℕ) (x : UnitAddTorus (Fin d)) :
    mFourier n (m • x) = (mFourier n x) ^ m := by
  induction m with
  | zero =>
    simp [mFourier]
  | succ m ih =>
    rw [succ_nsmul, mFourier_eval_add, ih, pow_succ]

lemma mFourier_ray_ne_one {d : ℕ} (e : Fin d → ℝ) (n : Fin d → ℤ)
    (tau : ℝ) (hpos : 0 < |tau * ∑ j : Fin d, (n j : ℝ) * e j|)
    (hlt : |tau * ∑ j : Fin d, (n j : ℝ) * e j| < 1 / 2) :
    mFourier n (fun j : Fin d => ((tau * e j : ℝ) : UnitAddCircle)) ≠ 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum]
  set u : ℝ := tau * ∑ j : Fin d, (n j : ℝ) * e j
  have hsum : (∑ j : Fin d, 2 * ↑Real.pi * Complex.I * ↑(n j) * ↑(tau * e j)) =
      ↑u * (2 * ↑Real.pi * Complex.I) := by
    simp only [u, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_intCast]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨m, hm⟩ := heq
  have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hu_eq : (u : ℂ) = (m : ℂ) := mul_right_cancel₀ hpi hm
  have hu_real : u = (m : ℝ) := by exact_mod_cast hu_eq
  rw [hu_real] at hpos hlt
  rcases eq_or_ne m 0 with rfl | hm0
  · simp at hpos
  · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      exact_mod_cast Int.one_le_abs hm0
    linarith

section HaarTorus

lemma integral_mFourier_eq_zero {d : ℕ} {n : Fin d → ℤ} (hn : n ≠ 0) :
    (∫ x : UnitAddTorus (Fin d), mFourier n x) = 0 := by
  have hj : ∃ j : Fin d, n j ≠ 0 := by
    by_contra h
    exact hn (funext fun j => Decidable.byContradiction fun hnj => h ⟨j, hnj⟩)
  obtain ⟨j₀, hj₀⟩ := hj
  let a : UnitAddCircle := ↑((1 : ℝ) / 2 / (n j₀ : ℝ))
  let δ : UnitAddTorus (Fin d) := Function.update 0 j₀ a
  have hshift : ∀ x : UnitAddTorus (Fin d), mFourier n (x + δ) = -mFourier n x := by
    intro x
    simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j₀),
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ j₀)]
    have hrest : ∏ i ∈ Finset.univ.erase j₀, fourier (n i) (x i + δ i) =
        ∏ i ∈ Finset.univ.erase j₀, fourier (n i) (x i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hij : i ≠ j₀ := Finset.ne_of_mem_erase hi
      simp [δ, Function.update_of_ne hij]
    have hmain : fourier (n j₀) (x j₀ + δ j₀) = -fourier (n j₀) (x j₀) := by
      simp only [δ, Function.update_self, a]
      exact fourier_add_half_inv_index hj₀ zero_lt_one (x j₀)
    rw [hrest, hmain, mul_neg]
  have hint : (∫ x : UnitAddTorus (Fin d), mFourier n (x + δ)) =
      ∫ x : UnitAddTorus (Fin d), mFourier n x :=
    integral_add_right_eq_self (fun x => mFourier n x) δ
  simp_rw [hshift, integral_neg] at hint
  have h2 : (2 : ℂ) * (∫ x : UnitAddTorus (Fin d), mFourier n x) = 0 := by
    linear_combination -hint
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

lemma kronecker_pos {d : ℕ} (e : Fin d → ℝ) (he : LinearIndependent ℚ e)
    (θ : Fin d → UnitAddCircle) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ j : Fin d, dist ((t * e j : ℝ) : UnitAddCircle) (θ j) < ε := by
  by_contra h_no
  have h_far : ∀ t : ℝ, 0 ≤ t →
      ε ≤ dist (fun j : Fin d => ((t * e j : ℝ) : UnitAddCircle)) θ := by
    intro t ht
    by_contra hlt
    have hlt' := lt_of_not_ge hlt
    rw [dist_pi_lt_iff hε] at hlt'
    exact h_no ⟨t, ht, hlt'⟩
  let f_real : UnitAddTorus (Fin d) → ℝ := fun x => max 0 (ε - dist x θ)
  have hf_cont : Continuous f_real :=
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hf_int : Integrable f_real volume :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f_real)
  have hf_nonneg : 0 ≤ f_real := fun _ => le_max_left 0 _
  have hf_theta : f_real θ ≠ 0 := by
    simp only [f_real, dist_self, sub_zero, max_eq_right hε.le]
    exact ne_of_gt hε
  let I : ℝ := ∫ x : UnitAddTorus (Fin d), f_real x
  have hI : 0 < I :=
    integral_pos_of_integrable_nonneg_nonzero hf_cont hf_int hf_nonneg hf_theta
  let V : ℝ := (volume : Measure (UnitAddTorus (Fin d))).real univ
  have hV_pos : 0 < V := by
    dsimp [V, Measure.real]
    exact ENNReal.toReal_pos
      (IsOpen.measure_ne_zero volume isOpen_univ ⟨0, trivial⟩)
      (measure_ne_top volume univ)
  let δ : ℝ := I / (3 * V)
  have hδ_pos : 0 < δ := div_pos hI (by positivity)
  let fC : C(UnitAddTorus (Fin d), ℂ) :=
    ⟨fun x => (f_real x : ℂ), Complex.continuous_ofReal.comp hf_cont⟩
  obtain ⟨P, F, c, h0F, hP_norm, hP_eval⟩ := exists_mFourier_approx fC hδ_pos
  let S : Finset (Fin d → ℤ) := F.erase 0
  have hint_P : (∫ x : UnitAddTorus (Fin d), P x) = (V : ℂ) * c 0 := by
    have h_eq_fn : (fun x : UnitAddTorus (Fin d) => P x) =
        fun x => ∑ n ∈ F, c n * mFourier n x := funext hP_eval
    rw [h_eq_fn]
    rw [integral_finsetSum F (fun n _ => ((mFourier n).continuous.const_mul (c n)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    rw [← Finset.add_sum_erase F _ h0F]
    have h0 : (∫ x : UnitAddTorus (Fin d), c 0 * mFourier 0 x) = (V : ℂ) * c 0 := by
      have hm0 : (fun x : UnitAddTorus (Fin d) => c 0 * mFourier 0 x) = fun _ => c 0 := by
        ext x; simp [mFourier_zero]
      rw [hm0, integral_const]
      simp [V, Complex.real_smul]
    have hS : ∑ n ∈ S, (∫ x : UnitAddTorus (Fin d), c n * mFourier n x) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [integral_const_mul, integral_mFourier_eq_zero (Finset.ne_of_mem_erase hn), mul_zero]
    rw [h0, hS, add_zero]
  have hint_fC : (∫ x : UnitAddTorus (Fin d), fC x) = (I : ℂ) := integral_ofReal
  have hc0_diff : ‖(V : ℂ) * c 0 - (I : ℂ)‖ ≤ V * ‖P - fC‖ := by
    rw [← hint_P, ← hint_fC, ← integral_sub
      (P.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fC.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    calc ‖∫ x : UnitAddTorus (Fin d), (P x - fC x)‖
        ≤ ∫ x : UnitAddTorus (Fin d), ‖P x - fC x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : UnitAddTorus (Fin d), ‖P - fC‖ := by
          refine integral_mono
            (((P - fC).continuous.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const _) (fun x => ContinuousMap.norm_coe_le_norm (P - fC) x)
      _ = V * ‖P - fC‖ := by
          rw [integral_const, smul_eq_mul]
  have hc0_gt : 2 * δ < ‖c 0‖ := by
    have hI_norm : ‖(I : ℂ)‖ = I := Complex.norm_of_nonneg hI.le
    have hVc_norm : ‖(V : ℂ) * c 0‖ = V * ‖c 0‖ := by
      rw [norm_mul, Complex.norm_of_nonneg hV_pos.le]
    have htri : ‖(I : ℂ)‖ - ‖(V : ℂ) * c 0‖ ≤ ‖(V : ℂ) * c 0 - (I : ℂ)‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le (I : ℂ) ((V : ℂ) * c 0)
    have hVP : V * ‖P - fC‖ < I / 3 := by
      have := mul_lt_mul_of_pos_left hP_norm hV_pos
      have hVδ : V * δ = I / 3 := by dsimp [δ]; field_simp [ne_of_gt hV_pos]
      linarith
    have hVc_gt : 2 * I / 3 < V * ‖c 0‖ := by linarith
    have h2δ : 2 * δ = (2 * I / 3) / V := by dsimp [δ]; ring
    rw [h2δ, div_lt_iff₀ hV_pos]
    linarith
  let ω : (Fin d → ℤ) → ℝ := fun n => ∑ j : Fin d, (n j : ℝ) * e j
  have hω_pos : ∀ n ∈ S, 0 < |ω n| := by
    intro n hn
    have hn_ne : n ≠ 0 := Finset.ne_of_mem_erase hn
    rw [abs_pos]
    intro h0
    have hlin : ∑ j : Fin d, (n j : ℚ) • e j = 0 := by
      simpa [ω, Rat.smul_def] using h0
    have hall := Fintype.linearIndependent_iff.mp he (fun j => (n j : ℚ)) hlin
    apply hn_ne
    ext j
    exact_mod_cast hall j
  let Mω : ℝ := (∑ n ∈ S, |ω n|) + 1
  have hMω_pos : 0 < Mω := by
    refine add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_lt_one
  let tau : ℝ := 1 / (2 * Mω)
  have htau_pos : 0 < tau := by positivity
  let γ₁ : UnitAddTorus (Fin d) := fun j => ((tau * e j : ℝ) : UnitAddCircle)
  let z : (Fin d → ℤ) → ℂ := fun n => mFourier n γ₁
  have hz_ne : ∀ n ∈ S, z n ≠ 1 := by
    intro n hn
    apply mFourier_ray_ne_one e n tau
    · rw [abs_mul, abs_of_pos htau_pos]
      exact mul_pos htau_pos (hω_pos n hn)
    · rw [abs_mul, abs_of_pos htau_pos]
      have hle : |ω n| ≤ ∑ m ∈ S, |ω m| :=
        Finset.single_le_sum (f := fun m : Fin d → ℤ => |ω m|) (fun _ _ => abs_nonneg _) hn
      have hltM : |ω n| < Mω := by dsimp [Mω]; linarith
      dsimp [tau]
      rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
  have hz_norm : ∀ n : Fin d → ℤ, ‖z n‖ = 1 := by
    intro n
    simp only [z, mFourier, ContinuousMap.coe_mk, fourier_apply, norm_prod, Circle.norm_coe,
      Finset.prod_const_one]
  let B : ℝ := ∑ n ∈ S, ‖c n‖ * (2 / ‖z n - 1‖)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (B / δ)
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hBN : B / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos]
    have hlt' := (div_lt_iff₀ hδ_pos).mp hN₀
    have hN_ge : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ N₀
    nlinarith
  let A : ℂ := ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.range N, P (m • γ₁)
  have hγ_eq : ∀ m : ℕ, (m • γ₁ : UnitAddTorus (Fin d)) =
      fun j => ((((m : ℝ) * tau) * e j : ℝ) : UnitAddCircle) := by
    intro m
    ext j
    simp only [Pi.smul_apply, γ₁, mul_assoc, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  have hA_lt : ‖A‖ < δ := by
    dsimp [A]
    rw [norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
    calc (1 / (N : ℝ)) * ‖∑ m ∈ Finset.range N, P (m • γ₁)‖
        ≤ (1 / (N : ℝ)) * ∑ m ∈ Finset.range N, ‖P (m • γ₁)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / (N : ℝ)) * ∑ _ ∈ Finset.range N, ‖P - fC‖ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by positivity)
          have hf0 : fC (m • γ₁) = 0 := by
            simp only [fC, ContinuousMap.coe_mk, Complex.ofReal_eq_zero, f_real, max_eq_left_iff,
              sub_nonpos, hγ_eq m]
            exact h_far ((m : ℝ) * tau) (by positivity)
          have hsub : P (m • γ₁) = (P - fC) (m • γ₁) := by simp [hf0]
          rw [hsub]
          exact ContinuousMap.norm_coe_le_norm (P - fC) (m • γ₁)
      _ = ‖P - fC‖ := by
          simp [Finset.sum_const, Finset.card_range, ne_of_gt hN_pos]
      _ < δ := hP_norm
  have hA_decomp : A - c 0 = ((1 / (N : ℝ) : ℝ) : ℂ) *
      ∑ n ∈ S, c n * ∑ m ∈ Finset.range N, (z n) ^ m := by
    dsimp [A]
    have hsum1 : (∑ m ∈ Finset.range N, P (m • γ₁)) =
        (N : ℂ) * c 0 + ∑ n ∈ S, c n * ∑ m ∈ Finset.range N, (z n) ^ m := by
      simp_rw [hP_eval]
      rw [Finset.sum_comm]
      rw [← Finset.add_sum_erase _ _ h0F]
      congr 1
      · simp [mFourier_zero, Finset.sum_const, Finset.card_range]
      · refine Finset.sum_congr rfl fun n _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        exact mFourier_eval_nsmul n m γ₁
    rw [hsum1, mul_add]
    have hN_inv : ((1 / (N : ℝ) : ℝ) : ℂ) * (N : ℂ) = 1 := by
      exact_mod_cast one_div_mul_cancel (ne_of_gt hN_pos)
    linear_combination c 0 * hN_inv
  have hA_tail : ‖A - c 0‖ ≤ B / (N : ℝ) := by
    rw [hA_decomp, norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ)),
      one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    calc ‖∑ n ∈ S, c n * ∑ m ∈ Finset.range N, (z n) ^ m‖
        ≤ ∑ n ∈ S, ‖c n * ∑ m ∈ Finset.range N, (z n) ^ m‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ S, ‖c n‖ * (2 / ‖z n - 1‖) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [geom_sum_eq (hz_ne n hn), norm_div]
          refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
          calc ‖(z n) ^ N - 1‖ ≤ ‖(z n) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_pow, hz_norm n, one_pow, norm_one]; norm_num
  have hA_ge : ‖c 0‖ - ‖A‖ ≤ ‖A - c 0‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le (c 0) A
  linarith

end HaarTorus


end
end BalancedKronecker

namespace BalancedKronecker
open Set UnitAddTorus

lemma circle_dist_coe_le (x y : ℝ) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) ≤ |x - y| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
  simpa only [Int.cast_zero, sub_zero] using round_le (x - y) 0

/-- Own integer-time consequence of the credited continuous Kronecker
ingredient. The extra first coordinate forces time close to an integer. -/
lemma integer_kronecker_pos {d : ℕ} (e : Fin d → ℝ)
    (he : LinearIndependent ℚ (Fin.cons 1 e))
    (theta : Fin d → UnitAddCircle) (epsilon : ℝ) (heps : 0 < epsilon) :
    ∃ n : ℕ, ∀ j : Fin d,
      dist (((n : ℝ) * e j : ℝ) : UnitAddCircle) (theta j) < epsilon := by
  let M : ℝ := ∑ j : Fin d, |e j|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let delta := epsilon / (M + 1)
  have hdelta : 0 < delta := div_pos heps (by linarith)
  obtain ⟨t, ht, hclose⟩ := kronecker_pos (Fin.cons 1 e) he (Fin.cons 0 theta) hdelta
  have hround : |t - (round t : ℝ)| < delta := by
    have hh := hclose 0
    simpa only [Fin.cons_zero, mul_one, dist_zero_right, UnitAddCircle.norm_eq] using hh
  have hrnonneg : 0 ≤ round t := by
    rw [round_eq]
    exact Int.floor_nonneg.mpr (by linarith)
  let n := (round t).toNat
  have hncast : (n : ℝ) = (round t : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hrnonneg
  have hnt : |(n : ℝ) - t| < delta := by rw [hncast, abs_sub_comm]; exact hround
  refine ⟨n, fun j => ?_⟩
  have hj := hclose j.succ
  simp only [Fin.cons_succ] at hj
  have hej : |e j| ≤ M := Finset.single_le_sum (f := fun k : Fin d => |e k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hd : dist (((n : ℝ) * e j : ℝ) : UnitAddCircle)
      ((t * e j : ℝ) : UnitAddCircle) ≤ delta * M := by
    calc
      _ ≤ |(n : ℝ) * e j - t * e j| := circle_dist_coe_le _ _
      _ = |(n : ℝ) - t| * |e j| := by rw [← sub_mul, abs_mul]
      _ ≤ delta * M := mul_le_mul hnt.le hej (abs_nonneg _) hdelta.le
  calc
    _ ≤ dist (((n : ℝ) * e j : ℝ) : UnitAddCircle) ((t * e j : ℝ) : UnitAddCircle) +
        dist ((t * e j : ℝ) : UnitAddCircle) (theta j) := dist_triangle _ _ _
    _ < delta * M + delta := add_lt_add_of_le_of_lt hd hj
    _ = epsilon := by dsimp [delta]; field_simp <;> ring

end BalancedKronecker

namespace BalancedKronecker

lemma circle_dist_affine (t c u : ℝ) :
    dist ((t + c : ℝ) : UnitAddCircle) (u : UnitAddCircle) =
      dist (t : UnitAddCircle) ((u - c : ℝ) : UnitAddCircle) := by
  rw [dist_eq_norm, dist_eq_norm, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub]
  exact congrArg (fun z : ℝ => ‖(z : UnitAddCircle)‖) (by ring)

lemma floor_jump_one_of_circle_dist (alpha z : ℝ) (ha : 0 < alpha) (ha1 : alpha < 1)
    (hd : dist (z : UnitAddCircle) ((1 - alpha / 2 : ℝ) : UnitAddCircle) < alpha / 4) :
    ⌊z + alpha⌋ - ⌊z⌋ = 1 := by
  have hnorm : |(z - (1 - alpha / 2)) - (round (z - (1 - alpha / 2)) : ℝ)| < alpha / 4 := by
    simpa only [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq] using hd
  let k := round (z - (1 - alpha / 2))
  let t : ℝ := z - (k : ℝ)
  have ht : 1 - alpha < t ∧ t < 1 := by
    have hh := abs_lt.mp hnorm
    dsimp [t, k]
    constructor <;> linarith
  have ht0 : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, ht.2⟩
  have ht1 : ⌊t + alpha⌋ = 1 := Int.floor_eq_iff.mpr (by constructor <;> norm_num <;> linarith)
  have hz : z = t + (k : ℝ) := by dsimp [t]; ring
  have hza : z + alpha = (t + alpha) + (k : ℝ) := by dsimp [t]; ring
  rw [hza, hz, Int.floor_add_intCast, Int.floor_add_intCast, ht0, ht1]
  ring

/-- Own cofinal intersection lemma (Graham1973 Fact1) for two mechanical
letter indicators whose frequencies, together with1, are Q-independent. -/
lemma independent_mechanical_tails_intersect (alpha beta x y : ℝ)
    (ha : 0 < alpha) (ha1 : alpha < 1) (hb : 0 < beta) (hb1 : beta < 1)
    (hli : LinearIndependent ℚ (Fin.cons 1 ![alpha, beta])) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧
      ⌊((n + 1 : ℕ) : ℝ) * alpha + x⌋ - ⌊(n : ℝ) * alpha + x⌋ = 1 ∧
      ⌊((n + 1 : ℕ) : ℝ) * beta + y⌋ - ⌊(n : ℝ) * beta + y⌋ = 1 := by
  let epsilon := min (alpha / 4) (beta / 4)
  have heps : 0 < epsilon := lt_min (by linarith) (by linarith)
  let targets : Fin 2 → UnitAddCircle :=
    ![((1 - alpha / 2 - ((N : ℝ) * alpha + x) : ℝ) : UnitAddCircle),
      ((1 - beta / 2 - ((N : ℝ) * beta + y) : ℝ) : UnitAddCircle)]
  obtain ⟨m, hm⟩ := integer_kronecker_pos ![alpha, beta] hli targets epsilon heps
  let n := N + m
  have hd0 : dist (((n : ℝ) * alpha + x : ℝ) : UnitAddCircle)
      ((1 - alpha / 2 : ℝ) : UnitAddCircle) < alpha / 4 := by
    have hh := hm 0
    have heq : (n : ℝ) * alpha + x = (m : ℝ) * alpha + ((N : ℝ) * alpha + x) := by
      dsimp [n]; push_cast; ring
    rw [heq, circle_dist_affine]
    exact lt_of_lt_of_le (by simpa [targets] using hh)
      (show epsilon ≤ alpha / 4 from min_le_left _ _)
  have hd1 : dist (((n : ℝ) * beta + y : ℝ) : UnitAddCircle)
      ((1 - beta / 2 : ℝ) : UnitAddCircle) < beta / 4 := by
    have hh := hm 1
    have heq : (n : ℝ) * beta + y = (m : ℝ) * beta + ((N : ℝ) * beta + y) := by
      dsimp [n]; push_cast; ring
    rw [heq, circle_dist_affine]
    exact lt_of_lt_of_le (by simpa [targets] using hh)
      (show epsilon ≤ beta / 4 from min_le_right _ _)
  refine ⟨n, by dsimp [n]; omega, ?_, ?_⟩
  · rw [show ((n + 1 : ℕ) : ℝ) * alpha + x = ((n : ℝ) * alpha + x) + alpha by push_cast; ring]
    exact floor_jump_one_of_circle_dist alpha _ ha ha1 hd0
  · rw [show ((n + 1 : ℕ) : ℝ) * beta + y = ((n : ℝ) * beta + y) + beta by push_cast; ring]
    exact floor_jump_one_of_circle_dist beta _ hb hb1 hd1

end BalancedKronecker

namespace BalancedFrequency
variable {A : Type*} [DecidableEq A]

/-- Distinct irrational mechanical letter tails cannot have frequencies
which, together with1, are rationally independent. This is the first
necessary joint condition in the Graham/Hubert classification. -/
lemma distinct_irrational_letter_frequencies_dependent
    (w : ℕ → A) (a b : A) (hab : a ≠ b) (alpha beta : ℝ)
    (ha : 0 < alpha) (ha1 : alpha < 1) (hb : 0 < beta) (hb1 : beta < 1)
    (hia : Irrational alpha) (hib : Irrational beta)
    (hca : ∀ i n, |(count w a i n : ℝ) - (n : ℝ) * alpha| ≤ 1)
    (hcb : ∀ i n, |(count w b i n : ℝ) - (n : ℝ) * beta| ≤ 1) :
    ¬ LinearIndependent ℚ (Fin.cons 1 ![alpha, beta]) := by
  intro hli
  obtain ⟨x, Na, hA⟩ := balanced_irrational_letter_mechanical_tail w a alpha hia hca
  obtain ⟨y, Nb, hB⟩ := balanced_irrational_letter_mechanical_tail w b beta hib hcb
  obtain ⟨n, hn, hJA, hJB⟩ := BalancedKronecker.independent_mechanical_tails_intersect
    alpha beta x y ha ha1 hb hb1 hli (max Na Nb)
  have hIA := hA n ((le_max_left Na Nb).trans hn)
  have hIB := hB n ((le_max_right Na Nb).trans hn)
  rw [hJA] at hIA
  rw [hJB] at hIB
  have hwa : w n = a := by by_contra h; simp [h] at hIA
  have hwb : w n = b := by by_contra h; simp [h] at hIB
  exact hab (hwa.symm.trans hwb)

end BalancedFrequency
namespace BalancedRectangle

lemma nonnegative_coefficients_of_closed_horizontal_strip
    (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (l k : ℤ)
    (hx : 0 ≤ u * (l : ℝ) + (k : ℝ))
    (hy : |v * (l : ℝ) - (k : ℝ)| < v + 1) : 0 ≤ l ∧ 0 ≤ k := by
  have hylow := (abs_lt.mp hy).1
  have hyhigh := (abs_lt.mp hy).2
  have hl : 0 ≤ l := by
    by_contra hn
    have hlint : l ≤ -1 := by omega
    have hlreal : (l : ℝ) ≤ -1 := by exact_mod_cast hlint
    have hprod : u * (l : ℝ) < 0 := mul_neg_of_pos_of_neg hu (by linarith)
    have hkreal : 0 < (k : ℝ) := by linarith
    have hkpos : (0 : ℤ) < k := by exact_mod_cast hkreal
    have hkint : 1 ≤ k := by omega
    have hkreal1 : (1 : ℝ) ≤ k := by exact_mod_cast hkint
    have hvl := mul_le_mul_of_nonneg_left hlreal hv.le
    linarith
  have hk : 0 ≤ k := by
    by_contra hn
    have hkint : k ≤ -1 := by omega
    have hkreal : (k : ℝ) ≤ -1 := by exact_mod_cast hkint
    have hlpos : 0 < l := by
      by_contra hnp
      have hlzero : l = 0 := by omega
      simp only [hlzero, Int.cast_zero, mul_zero, zero_add] at hx
      linarith
    have hlint : 1 ≤ l := by omega
    have hlreal : (1 : ℝ) ≤ l := by exact_mod_cast hlint
    have hvl := mul_le_mul_of_nonneg_left hlreal hv.le
    linarith
  exact ⟨hl, hk⟩

lemma coefficients_zero_of_vertical_in_strip
    (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (l k : ℤ)
    (hx : u * (l : ℝ) + (k : ℝ) = 0)
    (hy : |v * (l : ℝ) - (k : ℝ)| < v + 1) : l = 0 ∧ k = 0 := by
  have hnonneg := nonnegative_coefficients_of_closed_horizontal_strip u v hu hv l k hx.ge hy
  have hlreal : (0 : ℝ) ≤ l := by exact_mod_cast hnonneg.1
  have hkreal : (0 : ℝ) ≤ k := by exact_mod_cast hnonneg.2
  have hprod : u * (l : ℝ) = 0 := by nlinarith
  have hl : l = 0 := by
    have hr : (l : ℝ) = 0 := (mul_eq_zero.mp hprod).resolve_left hu.ne'
    exact_mod_cast hr
  refine ⟨hl, ?_⟩
  rw [hl, Int.cast_zero, mul_zero, zero_add] at hx
  exact_mod_cast hx

lemma exists_positive_strip_point_of_no_vertical_in_strip
    (b : Module.Basis (Fin 2) ℝ Plane) (W epsilon : ℝ) (hW : 0 < W) (heps : 0 < epsilon)
    (hvertical : ∀ z ∈ Submodule.span ℤ (Set.range b), |z 1| < W → z 0 = 0 → z = 0) :
    ∃ z ∈ Submodule.span ℤ (Set.range b),
      0 < z 0 ∧ z 0 < |(Matrix.of b).det| / W + epsilon ∧ |z 1| < W := by
  let T := |(Matrix.of b).det| / W + epsilon
  have hT : 0 < T := add_pos_of_nonneg_of_pos (div_nonneg (abs_nonneg _) hW.le) heps
  have harea : |(Matrix.of b).det| < T * W := by
    dsimp [T]
    rw [add_mul, div_mul_cancel₀ _ hW.ne']
    have := mul_pos heps hW
    linarith
  obtain ⟨z, hz, hnz, hx, hy⟩ := exists_nonzero_rectangle_point b T W hT hW harea
  have hx0 : z 0 ≠ 0 := fun h => hnz (hvertical z hz hy h)
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · refine ⟨-z, Submodule.neg_mem _ hz, by simpa using neg_pos.mpr hneg, ?_, ?_⟩
    · change -z 0 < T
      rw [abs_of_neg hneg] at hx
      exact hx
    · simpa using hy
  · exact ⟨z, hz, hpos, (lt_of_le_of_lt (le_abs_self _) hx), hy⟩

end BalancedRectangle

namespace BalancedReturn
open scoped ENNReal

lemma asymptoticExponent_top_of_eventual_period {A : Type*} (w : ℕ → A)
    (i q : ℕ) (hq : 0 < q) (hp : ∀ j, w (i + j + q) = w (i + j)) :
    asymptoticExponent w = ⊤ := by
  have hq0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq.ne'
  have hqtop : (q : ℝ≥0∞) ≠ ⊤ := by simp
  have hm : ∀ n : ℕ, (n : ℝ≥0∞) ∈ exponents w 0 := by
    intro n
    refine ⟨i, n * q, q, Nat.zero_le _, ⟨hq, fun j _ => (hp j).symm⟩, ?_⟩
    rw [Nat.cast_mul, ENNReal.mul_div_cancel_right hq0 hqtop]
  have hs : sSup (exponents w 0) = ⊤ := by
    apply top_unique
    have hsup : (⨆ n : ℕ, (n : ℝ≥0∞)) ≤ sSup (exponents w 0) :=
      iSup_le fun n => le_sSup (hm n)
    rwa [ENNReal.iSup_natCast] at hsup
  simp only [asymptoticExponent, hs, ↓reduceIte]

/-- Taking a tail cannot increase the canonical exponent, including its
infinite-critical-exponent guard. This direction suffices for lower bounds. -/
lemma asymptoticExponent_shift_le {A : Type*} (w : ℕ → A) (s : ℕ) :
    asymptoticExponent (fun n => w (s + n)) ≤ asymptoticExponent w := by
  have hset : ∀ N, exponents (fun n => w (s + n)) N ⊆ exponents w N := by
    intro N r hr
    obtain ⟨i, L, p, hNp, hper, heq⟩ := hr
    refine ⟨s + i, L, p, hNp, ⟨hper.1, ?_⟩, heq⟩
    intro j hj
    simpa only [Nat.add_assoc] using hper.2 j hj
  have hsup : ∀ N, sSup (exponents (fun n => w (s + n)) N) ≤ sSup (exponents w N) :=
    fun N => sSup_le_sSup (hset N)
  unfold asymptoticExponent
  by_cases hw : sSup (exponents w 0) = ⊤
  · rw [if_pos hw]
    exact le_top
  have hg : sSup (exponents (fun n => w (s + n)) 0) ≠ ⊤ := by
    intro hh
    apply hw
    apply top_unique
    rw [← hh]
    exact hsup 0
  rw [if_neg hw, if_neg hg]
  exact iInf_mono hsup

end BalancedReturn

/-! Own Graham1973 Fact2 ingredient, using the credited generic
continuous Kronecker proof from @paynebrowning#11430. This proves no
site target by itself and does not assume a balanced-word classification. -/
namespace BalancedKronecker

lemma one_irrational_independent (theta : ℝ) (hi : Irrational theta) :
    LinearIndependent ℚ (Fin.cons 1 (fun _ : Fin 1 => theta)) := by
  apply linearIndependent_fin2.mpr
  constructor
  · change theta ≠ 0
    exact hi.ne_zero
  · intro a he
    have he' : (a : ℝ) * theta = 1 := by simpa [Rat.smul_def] using he
    have ha : a ≠ 0 := by
      intro hzero
      simp [hzero] at he'
    have har : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    apply hi.ne_rat (1 / a)
    rw [Rat.cast_div, Rat.cast_one]
    exact (eq_div_iff har).mpr (by simpa only [mul_comm] using he')

/-- A positive irrational mechanical indicator hits every progression
arbitrarily far out. Boundary values are avoided by a strict open arc. -/
lemma irrational_mechanical_hits_progression (alpha x : ℝ)
    (ha : 0 < alpha) (ha1 : alpha < 1) (hi : Irrational alpha)
    (r q N : ℕ) (hq : 0 < q) :
    ∃ k : ℕ, N ≤ k ∧
      ⌊((r + q * k + 1 : ℕ) : ℝ) * alpha + x⌋ -
        ⌊((r + q * k : ℕ) : ℝ) * alpha + x⌋ = 1 := by
  have hqi : Irrational ((q : ℝ) * alpha) := hi.natCast_mul (by omega)
  let c : ℝ := ((r + q * N : ℕ) : ℝ) * alpha + x
  let target : Fin 1 → UnitAddCircle :=
    fun _ => ((1 - alpha / 2 - c : ℝ) : UnitAddCircle)
  obtain ⟨m, hm⟩ := integer_kronecker_pos (fun _ : Fin 1 => (q : ℝ) * alpha)
    (one_irrational_independent _ hqi) target (alpha / 4) (by positivity)
  let k := N + m
  have heq : ((r + q * k : ℕ) : ℝ) * alpha + x =
      (m : ℝ) * ((q : ℝ) * alpha) + c := by
    dsimp [k, c]
    push_cast
    ring
  have hd : dist ((((r + q * k : ℕ) : ℝ) * alpha + x : ℝ) : UnitAddCircle)
      ((1 - alpha / 2 : ℝ) : UnitAddCircle) < alpha / 4 := by
    rw [heq, circle_dist_affine]
    exact hm 0
  refine ⟨k, by dsimp [k]; omega, ?_⟩
  rw [show ((r + q * k + 1 : ℕ) : ℝ) * alpha + x =
    (((r + q * k : ℕ) : ℝ) * alpha + x) + alpha by push_cast; ring]
  exact floor_jump_one_of_circle_dist alpha _ ha ha1 hd

end BalancedKronecker


namespace BalancedFrequency
variable {A : Type*} [DecidableEq A]

lemma positive_frequency_occurs_after (w : ℕ → A) (a : A) (alpha : ℝ)
    (ha : 0 < alpha)
    (hb : ∀ i n, |(count w a i n : ℝ) - (n : ℝ) * alpha| ≤ 1) (N : ℕ) :
    ∃ r : ℕ, N ≤ r ∧ w r = a := by
  obtain ⟨L, hL⟩ := exists_nat_gt (1 / alpha)
  have hlarge : 1 < (L : ℝ) * alpha := (div_lt_iff₀ ha).mp hL
  have hpos : 0 < count w a N L := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hh := (abs_le.mp (hb N L)).1
    rw [hz, Nat.cast_zero] at hh
    linarith
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
  have hka := (Finset.mem_filter.mp hk).2
  exact ⟨N + k, by omega, hka⟩

lemma periodic_indicator_incompatible_with_irrational_mechanical
    (w : ℕ → A) (a b : A) (hab : a ≠ b)
    (alpha x : ℝ) (ha : 0 < alpha) (ha1 : alpha < 1) (hi : Irrational alpha)
    (q P M r : ℕ) (hq : 0 < q)
    (hp : ∀ n, P ≤ n → (w (n + q) = a ↔ w n = a))
    (hm : ∀ n, M ≤ n → (if w n = b then (1 : ℤ) else 0) =
      ⌊((n + 1 : ℕ) : ℝ) * alpha + x⌋ - ⌊(n : ℝ) * alpha + x⌋)
    (hrP : P ≤ r) (hrM : M ≤ r) (hra : w r = a) : False := by
  have hpa (k : ℕ) : w (r + q * k) = a := by
    induction k with
    | zero => simpa only [Nat.mul_zero, Nat.add_zero] using hra
    | succ k ih =>
      have hh := (hp (r + q * k) (by omega)).mpr ih
      simpa only [Nat.mul_succ, Nat.add_assoc] using hh
  obtain ⟨k, _, hk⟩ := BalancedKronecker.irrational_mechanical_hits_progression
    alpha x ha ha1 hi r q 0 hq
  have hh := hm (r + q * k) (by omega)
  rw [hk] at hh
  have hwb : w (r + q * k) = b := by
    by_contra hn
    simp only [hn, ↓reduceIte] at hh
    omega
  exact hab ((hpa k).symm.trans hwb)

/-- Own formal version of Graham1973 Fact2 for balanced letter tails.
A positive rational-frequency letter cannot coexist with an irrational one. -/
lemma rational_irrational_letters_incompatible
    (w : ℕ → A) (hw : OneBalanced w) (a b : A) (hab : a ≠ b)
    (alpha beta : ℝ) (p : ℤ) (q : ℕ) (hq : 0 < q)
    (ha : 0 < alpha) (hbeta : 0 < beta) (hbeta1 : beta < 1)
    (hbI : Irrational beta) (hqa : (q : ℝ) * alpha = p)
    (hca : ∀ i n, |(count w a i n : ℝ) - (n : ℝ) * alpha| ≤ 1)
    (hcb : ∀ i n, |(count w b i n : ℝ) - (n : ℝ) * beta| ≤ 1) : False := by
  obtain ⟨P, hP⟩ := balanced_rational_letter_periodic_tail w hw a alpha p q hq hqa hca
  obtain ⟨x, M, hM⟩ := balanced_irrational_letter_mechanical_tail w b beta hbI hcb
  obtain ⟨r, hr, hra⟩ := positive_frequency_occurs_after w a alpha ha hca (max P M)
  exact periodic_indicator_incompatible_with_irrational_mechanical w a b hab
    beta x hbeta hbeta1 hbI q P M r hq hP hM
    ((le_max_left P M).trans hr) ((le_max_right P M).trans hr) hra

end BalancedFrequency


namespace BalancedFrequency
variable {A : Type*} [DecidableEq A]

lemma balanced_nonirrational_letter_periodic_tail (w : ℕ → A)
    (hw : OneBalanced w) (a : A) (alpha : ℝ) (hRat : ¬ Irrational alpha)
    (hb : ∀ i n, |(count w a i n : ℝ) - (n : ℝ) * alpha| ≤ 1) :
    ∃ q P : ℕ, 0 < q ∧ ∀ n, P ≤ n → (w (n + q) = a ↔ w n = a) := by
  obtain ⟨z, hz⟩ := exists_rat_of_not_irrational hRat
  have hqa : (z.den : ℝ) * alpha = z.num := by
    rw [hz, Rat.cast_def]
    have hden : (z.den : ℝ) ≠ 0 := by exact_mod_cast z.den_pos.ne'
    field_simp
  obtain ⟨P, hP⟩ := balanced_rational_letter_periodic_tail
    w hw a alpha z.num z.den z.den_pos hqa hb
  exact ⟨z.den, P, z.den_pos, hP⟩

lemma predicate_period_multiple_after (p : ℕ → Prop) (q P n : ℕ)
    (hp : ∀ j, P ≤ j → (p (j + q) ↔ p j)) (hn : P ≤ n) (k : ℕ) :
    p (n + q * k) ↔ p n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := hp (n + q * k) (by omega)
    simpa only [Nat.mul_succ, Nat.add_assoc] using hh.trans ih

lemma common_period_of_eventually_periodic_indicators [Fintype A] (w : ℕ → A)
    (hletters : ∀ a : A, ∃ q P : ℕ, 0 < q ∧
      ∀ n, P ≤ n → (w (n + q) = a ↔ w n = a)) :
    ∃ q P : ℕ, 0 < q ∧ ∀ n, P ≤ n → w (n + q) = w n := by
  classical
  choose q P hq hP using hletters
  let Q : ℕ := ∏ a : A, q a
  let R : ℕ := ∑ a : A, P a
  have hQ : 0 < Q := Finset.prod_pos fun a _ => hq a
  refine ⟨Q, R, hQ, fun n hn => ?_⟩
  let a := w n
  have hPa : P a ≤ R := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have hdiv : q a ∣ Q := Finset.dvd_prod_of_mem (fun b => q b) (Finset.mem_univ a)
  obtain ⟨k, hk⟩ := hdiv
  have he := predicate_period_multiple_after (fun j => w j = a) (q a) (P a) n
    (hP a) (hPa.trans hn) k
  rw [← hk] at he
  exact he.mpr rfl

/-- If every letter frequency is rational, the whole balanced word has
one common periodic tail. This includes zero-frequency letters. -/
lemma balanced_all_rational_eventually_periodic [Fintype A] (w : ℕ → A)
    (hw : OneBalanced w) (alpha : A → ℝ)
    (hRat : ∀ a, ¬ Irrational (alpha a))
    (hb : ∀ a i n, |(count w a i n : ℝ) - (n : ℝ) * alpha a| ≤ 1) :
    ∃ q P : ℕ, 0 < q ∧ ∀ n, P ≤ n → w (n + q) = w n := by
  apply common_period_of_eventually_periodic_indicators
  intro a
  exact balanced_nonirrational_letter_periodic_tail w hw a (alpha a) (hRat a) (hb a)

end BalancedFrequency


/-! Own one-dimensional approximation form of the corrected Skolem
argument. Generic Kronecker provenance stays with the copied ingredient. -/
namespace BalancedKronecker

lemma irrational_mod_approx_after (alpha theta epsilon : ℝ)
    (hi : Irrational alpha) (heps : 0 < epsilon) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ ∃ h : ℤ,
      |(k : ℝ) * alpha - theta - (h : ℝ)| < epsilon := by
  let target : Fin 1 → UnitAddCircle :=
    fun _ => ((theta - (N : ℝ) * alpha : ℝ) : UnitAddCircle)
  obtain ⟨m, hm⟩ := integer_kronecker_pos (fun _ : Fin 1 => alpha)
    (one_irrational_independent alpha hi) target epsilon heps
  let h := round ((m : ℝ) * alpha - (theta - (N : ℝ) * alpha))
  have hh : |(m : ℝ) * alpha - (theta - (N : ℝ) * alpha) - (h : ℝ)| < epsilon := by
    simpa only [target, dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq] using hm 0
  refine ⟨N + m, by omega, h, ?_⟩
  convert hh using 1 <;> push_cast <;> ring

/-- Density on an affine rational-relation component, with its integer
component exhibited explicitly. No primitive-triple condition is assumed. -/
lemma affine_relation_approx_after
    (alpha beta x y u v epsilon : ℝ) (A B C r l m : ℤ)
    (hi : Irrational alpha) (hB : 0 < B) (heps : 0 < epsilon)
    (hline : (A : ℝ) * alpha + (B : ℝ) * beta = C)
    (hlift : (A : ℝ) * (u - x) + (B : ℝ) * (v - y) =
      (C : ℝ) * r - (A : ℝ) * l - (B : ℝ) * m) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∃ l' m' : ℤ,
      |(n : ℝ) * alpha + x - u - (l' : ℝ)| < epsilon ∧
      |(n : ℝ) * beta + y - v - (m' : ℝ)| < epsilon := by
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hB0 : (B : ℝ) ≠ 0 := hBR.ne'
  let theta : ℝ := (u - x + (l : ℝ) - (r : ℝ) * alpha) / B
  have htheta : (B : ℝ) * theta = u - x + (l : ℝ) - (r : ℝ) * alpha := by
    dsimp [theta]
    exact mul_div_cancel₀ _ hB0
  let L : ℝ := |(A : ℝ)| + (B : ℝ) + 1
  have hL : 0 < L := by dsimp [L]; positivity
  let delta := epsilon / L
  have hdelta : 0 < delta := div_pos heps hL
  obtain ⟨K, hK⟩ := exists_nat_gt ((N : ℤ) - r)
  obtain ⟨k, hk, h, hh⟩ := irrational_mod_approx_after alpha theta delta hi hdelta K
  have hkZ : (K : ℤ) ≤ k := by exact_mod_cast hk
  have hBk : (k : ℤ) ≤ B * k := by
    have hb1 : 1 ≤ B := by omega
    have hkn : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    nlinarith
  have htime : (N : ℤ) ≤ r + B * k := by omega
  have htime0 : 0 ≤ r + B * k := le_trans (Int.natCast_nonneg N) htime
  let n := (r + B * k).toNat
  have hnZ : (n : ℤ) = r + B * k := Int.toNat_of_nonneg htime0
  have hnN : N ≤ n := by omega
  have hnR : (n : ℝ) = (r : ℝ) + (B : ℝ) * (k : ℝ) := by exact_mod_cast hnZ
  let d : ℝ := (k : ℝ) * alpha - theta - (h : ℝ)
  have hd : |d| < delta := hh
  have hfirst : (n : ℝ) * alpha + x - u - ((l + B * h : ℤ) : ℝ) = (B : ℝ) * d := by
    rw [hnR]
    dsimp [d]
    push_cast
    linear_combination htheta
  have hsecond : (n : ℝ) * beta + y - v - ((m + (k : ℤ) * C - A * h : ℤ) : ℝ) =
      -(A : ℝ) * d := by
    have heq : (B : ℝ) * ((n : ℝ) * beta + y - v -
        ((m + (k : ℤ) * C - A * h : ℤ) : ℝ) + (A : ℝ) * d) = 0 := by
      rw [hnR]
      dsimp [d]
      push_cast
      linear_combination ((r : ℝ) + (B : ℝ) * (k : ℝ)) * hline - hlift - (A : ℝ) * htheta
    have hz := (mul_eq_zero.mp heq).resolve_left hB0
    linarith
  have hbound (a : ℝ) (ha : |a| ≤ L) : |a * d| < epsilon := by
    calc
      _ = |a| * |d| := abs_mul _ _
      _ ≤ L * |d| := mul_le_mul_of_nonneg_right ha (abs_nonneg d)
      _ < L * delta := mul_lt_mul_of_pos_left hd hL
      _ = epsilon := by dsimp [delta]; exact mul_div_cancel₀ epsilon hL.ne'
  refine ⟨n, hnN, l + B * h, m + (k : ℤ) * C - A * h, ?_, ?_⟩
  · rw [hfirst]
    apply hbound
    dsimp [L]
    rw [abs_of_pos hBR]
    have := abs_nonneg (A : ℝ)
    linarith
  · rw [hsecond]
    apply hbound
    rw [abs_neg]
    dsimp [L]
    linarith

end BalancedKronecker


namespace BalancedKronecker

lemma floor_jump_of_integer_open_arc (alpha z : ℝ) (k : ℤ)
    (ha : 0 < alpha) (ha1 : alpha < 1)
    (hlo : 1 - alpha < z - (k : ℝ)) (hhi : z - (k : ℝ) < 1) :
    ⌊z + alpha⌋ - ⌊z⌋ = 1 := by
  let t := z - (k : ℝ)
  have ht0 : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by dsimp [t]; linarith, hhi⟩
  have ht1 : ⌊t + alpha⌋ = 1 := Int.floor_eq_iff.mpr (by
    constructor <;> norm_num <;> dsimp [t] <;> linarith)
  have hz : z = t + (k : ℝ) := by dsimp [t]; ring
  have hza : z + alpha = (t + alpha) + (k : ℝ) := by dsimp [t]; ring
  rw [hza, hz, Int.floor_add_intCast, Int.floor_add_intCast, ht0, ht1]
  ring

lemma simultaneous_mechanical_hit_of_lift
    (alpha beta x y u v : ℝ) (A B C r l m : ℤ)
    (ha : 0 < alpha) (ha1 : alpha < 1) (hb : 0 < beta) (hb1 : beta < 1)
    (hi : Irrational alpha) (hB : 0 < B)
    (hu : 1 - alpha < u ∧ u < 1) (hv : 1 - beta < v ∧ v < 1)
    (hline : (A : ℝ) * alpha + (B : ℝ) * beta = C)
    (hlift : (A : ℝ) * (u - x) + (B : ℝ) * (v - y) =
      (C : ℝ) * r - (A : ℝ) * l - (B : ℝ) * m) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧
      ⌊((n + 1 : ℕ) : ℝ) * alpha + x⌋ - ⌊(n : ℝ) * alpha + x⌋ = 1 ∧
      ⌊((n + 1 : ℕ) : ℝ) * beta + y⌋ - ⌊(n : ℝ) * beta + y⌋ = 1 := by
  let e1 := min (u - (1 - alpha)) (1 - u)
  let e2 := min (v - (1 - beta)) (1 - v)
  let epsilon := min e1 e2
  have he1 : 0 < e1 := lt_min (by linarith [hu.1]) (by linarith [hu.2])
  have he2 : 0 < e2 := lt_min (by linarith [hv.1]) (by linarith [hv.2])
  have heps : 0 < epsilon := lt_min he1 he2
  have h1 : epsilon ≤ u - (1 - alpha) := (min_le_left e1 e2).trans (min_le_left _ _)
  have h2 : epsilon ≤ 1 - u := (min_le_left e1 e2).trans (min_le_right _ _)
  have h3 : epsilon ≤ v - (1 - beta) := (min_le_right e1 e2).trans (min_le_left _ _)
  have h4 : epsilon ≤ 1 - v := (min_le_right e1 e2).trans (min_le_right _ _)
  obtain ⟨n, hn, l', m', hA, hBB⟩ := affine_relation_approx_after
    alpha beta x y u v epsilon A B C r l m hi hB heps hline hlift N
  have hAA := abs_lt.mp hA
  have hBBB := abs_lt.mp hBB
  refine ⟨n, hn, ?_, ?_⟩
  · rw [show ((n + 1 : ℕ) : ℝ) * alpha + x = ((n : ℝ) * alpha + x) + alpha by push_cast; ring]
    exact floor_jump_of_integer_open_arc alpha _ l' ha ha1 (by linarith) (by linarith)
  · rw [show ((n + 1 : ℕ) : ℝ) * beta + y = ((n : ℝ) * beta + y) + beta by push_cast; ring]
    exact floor_jump_of_integer_open_arc beta _ m' hb hb1 (by linarith) (by linarith)

/-- Exact image of the open jump rectangle under an integer normal.
The second coefficient is positive; the first may have either sign. -/
lemma open_rectangle_normal_point (alpha beta A B T : ℝ)
    (ha : 0 < alpha) (hb : 0 < beta) (hB : 0 < B)
    (hT : |T - (A * (1 - alpha / 2) + B * (1 - beta / 2))| <
      (|A| * alpha + B * beta) / 2) :
    ∃ u v : ℝ, (1 - alpha < u ∧ u < 1) ∧
      (1 - beta < v ∧ v < 1) ∧ A * u + B * v = T := by
  let M := A * (1 - alpha / 2) + B * (1 - beta / 2)
  let W := (|A| * alpha + B * beta) / 2
  have hW : 0 < W := by dsimp [W]; positivity
  let t := (T - M) / W
  have ht : -1 < t ∧ t < 1 := by
    have he : |t| < 1 := by
      dsimp [t]
      rw [abs_div, abs_of_pos hW, div_lt_one hW]
      exact hT
    exact abs_lt.mp he
  have hWt : W * t = T - M := by dsimp [t]; exact mul_div_cancel₀ _ hW.ne'
  have htal : -alpha < alpha * t := by nlinarith [mul_pos ha (by linarith : 0 < t + 1)]
  have htah : alpha * t < alpha := by nlinarith [mul_pos ha (by linarith : 0 < 1 - t)]
  have htbl : -beta < beta * t := by nlinarith [mul_pos hb (by linarith : 0 < t + 1)]
  have htbh : beta * t < beta := by nlinarith [mul_pos hb (by linarith : 0 < 1 - t)]
  by_cases hA : 0 ≤ A
  · refine ⟨1 - alpha / 2 + alpha * t / 2, 1 - beta / 2 + beta * t / 2,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
    calc
      _ = M + W * t := by dsimp [M, W]; rw [abs_of_nonneg hA]; ring
      _ = T := by linarith
  · have hAn : A < 0 := lt_of_not_ge hA
    refine ⟨1 - alpha / 2 - alpha * t / 2, 1 - beta / 2 + beta * t / 2,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
    calc
      _ = M + W * t := by dsimp [M, W]; rw [abs_of_neg hAn]; ring
      _ = T := by linarith

lemma integer_translate_between (lo c d : ℝ) (hd : 0 < d) :
    ∃ k : ℤ, lo < c + d * k ∧ c + d * k ≤ lo + d := by
  let k := ⌊(lo - c) / d⌋ + 1
  have hlow := Int.lt_floor_add_one ((lo - c) / d)
  have hhigh := Int.floor_le ((lo - c) / d)
  have hlt : lo - c < d * (k : ℝ) := by
    have hh := (div_lt_iff₀ hd).mp hlow
    dsimp [k]
    push_cast
    nlinarith
  have hle : d * (k : ℝ) ≤ lo - c + d := by
    have hh := (le_div_iff₀ hd).mp hhigh
    dsimp [k]
    push_cast
    nlinarith
  exact ⟨k, by linarith, by linarith⟩

end BalancedKronecker


namespace BalancedKronecker

/-- Eventual disjointness is essential: isolated boundary coincidences
are allowed in the corrected Skolem/Graham classification. -/
def TailDisjoint (alpha beta x y : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ⌊((n + 1 : ℕ) : ℝ) * alpha + x⌋ - ⌊(n : ℝ) * alpha + x⌋ = 1 →
    ⌊((n + 1 : ℕ) : ℝ) * beta + y⌋ - ⌊(n : ℝ) * beta + y⌋ ≠ 1

lemma disjoint_normal_width_bound
    (alpha beta x y : ℝ) (A B C D a b c : ℤ)
    (ha : 0 < alpha) (ha1 : alpha < 1) (hb : 0 < beta) (hb1 : beta < 1)
    (hi : Irrational alpha) (hB : 0 < B) (hD : 0 < D)
    (hline : (A : ℝ) * alpha + (B : ℝ) * beta = C)
    (hcombo : A * a + B * b + C * c = D)
    (hdisj : TailDisjoint alpha beta x y) :
    |(A : ℝ)| * alpha + (B : ℝ) * beta ≤ D := by
  by_contra hnot
  have hwide : (D : ℝ) < |(A : ℝ)| * alpha + (B : ℝ) * beta := lt_of_not_ge hnot
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  let M := (A : ℝ) * (1 - alpha / 2) + (B : ℝ) * (1 - beta / 2)
  let W := |(A : ℝ)| * alpha + (B : ℝ) * beta
  let phase := (A : ℝ) * x + (B : ℝ) * y
  obtain ⟨k, hklo, hkhi⟩ := integer_translate_between (M - W / 2) phase D hDR
  have hT : |phase + (D : ℝ) * k - M| < W / 2 := by
    rw [abs_lt]
    dsimp [W] at hkhi hklo ⊢
    constructor <;> linarith
  obtain ⟨u, v, hu, hv, heq⟩ := open_rectangle_normal_point
    alpha beta (A : ℝ) (B : ℝ) (phase + (D : ℝ) * k) ha hb hBR hT
  have hcomboR : (A : ℝ) * a + (B : ℝ) * b + (C : ℝ) * c = D := by exact_mod_cast hcombo
  have hlift : (A : ℝ) * (u - x) + (B : ℝ) * (v - y) =
      (C : ℝ) * ((c * k : ℤ) : ℝ) -
        (A : ℝ) * ((-a * k : ℤ) : ℝ) - (B : ℝ) * ((-b * k : ℤ) : ℝ) := by
    dsimp [phase] at heq
    push_cast
    linear_combination heq - (k : ℝ) * hcomboR
  obtain ⟨N, hN⟩ := hdisj
  obtain ⟨n, hn, hA, hBB⟩ := simultaneous_mechanical_hit_of_lift
    alpha beta x y u v A B C (c * k) (-a * k) (-b * k)
    ha ha1 hb hb1 hi hB hu hv hline hlift N
  exact hN n hn hA hBB

def relationGcd (A B C : ℤ) : ℕ := Int.gcd (Int.gcd A B : ℤ) C

lemma relationGcd_combination (A B C : ℤ) :
    ∃ a b c : ℤ, A * a + B * b + C * c = (relationGcd A B C : ℤ) := by
  let g : ℤ := Int.gcd A B
  let a := Int.gcdA A B
  let b := Int.gcdB A B
  let u := Int.gcdA g C
  let v := Int.gcdB g C
  have hg : g = A * a + B * b := Int.gcd_eq_gcd_ab A B
  have hd : (relationGcd A B C : ℤ) = g * u + C * v := Int.gcd_eq_gcd_ab g C
  refine ⟨a * u, b * u, v, ?_⟩
  calc
    _ = (A * a + B * b) * u + C * v := by ring
    _ = _ := by rw [← hg, ← hd]

lemma relationGcd_dvd (A B C : ℤ) :
    ((relationGcd A B C : ℕ) : ℤ) ∣ A ∧
    ((relationGcd A B C : ℕ) : ℤ) ∣ B ∧
    ((relationGcd A B C : ℕ) : ℤ) ∣ C := by
  exact ⟨(Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left A B),
    (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right A B), Int.gcd_dvd_right _ _⟩

lemma relationGcd_pos (A B C : ℤ) (hB : 0 < B) : 0 < relationGcd A B C := by
  have hg : 0 < Int.gcd A B := Int.gcd_pos_of_ne_zero_right A hB.ne'
  exact Int.gcd_pos_of_ne_zero_left C (by exact_mod_cast hg.ne')

end BalancedKronecker


namespace BalancedKronecker

lemma dependent_pair_affine (alpha beta : ℝ) (hi : Irrational alpha)
    (hdep : ¬ LinearIndependent ℚ (Fin.cons 1 ![alpha, beta])) :
    ∃ r s : ℚ, beta = (r : ℝ) + (s : ℝ) * alpha := by
  obtain ⟨v, hv, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hlinear : (v 0 : ℝ) + (v 1 : ℝ) * alpha + (v 2 : ℝ) * beta = 0 := by
    simpa [Fin.sum_univ_succ, Rat.smul_def, add_assoc] using hv
  have hv2 : v 2 ≠ 0 := by
    intro hzero
    have hv1 : v 1 = 0 := by
      by_contra hne
      have hneR : (v 1 : ℝ) ≠ 0 := by exact_mod_cast hne
      apply hi.ne_rat (-v 0 / v 1)
      rw [Rat.cast_div, Rat.cast_neg]
      apply (eq_div_iff hneR).mpr
      simp only [hzero, Rat.cast_zero, zero_mul, add_zero] at hlinear
      nlinarith
    have hv0 : v 0 = 0 := by
      have h0 : (v 0 : ℝ) = 0 := by simpa [hzero, hv1] using hlinear
      exact_mod_cast h0
    fin_cases j <;> simp_all
  have hv2R : (v 2 : ℝ) ≠ 0 := by exact_mod_cast hv2
  refine ⟨-v 0 / v 2, -v 1 / v 2, ?_⟩
  push_cast
  field_simp [hv2R]
  nlinarith

lemma integral_relation_positive_second (alpha beta : ℝ) (hi : Irrational alpha)
    (hdep : ¬ LinearIndependent ℚ (Fin.cons 1 ![alpha, beta])) :
    ∃ A B C : ℤ, 0 < B ∧ (A : ℝ) * alpha + (B : ℝ) * beta = C := by
  obtain ⟨r, s, heq⟩ := dependent_pair_affine alpha beta hi hdep
  let A : ℤ := -s.num * r.den
  let B : ℤ := (s.den : ℤ) * r.den
  let C : ℤ := r.num * s.den
  have hB : 0 < B := mul_pos (by exact_mod_cast s.den_pos) (by exact_mod_cast r.den_pos)
  refine ⟨A, B, C, hB, ?_⟩
  dsimp [A, B, C]
  push_cast
  rw [heq, Rat.cast_def r, Rat.cast_def s]
  have hr0 : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
  have hs0 : (s.den : ℝ) ≠ 0 := by exact_mod_cast s.den_pos.ne'
  field_simp [hr0, hs0] <;> ring

lemma relation_constant_ne_zero_of_irrational_ratio (alpha beta : ℝ) (A B C : ℤ)
    (hb : 0 < beta) (hB : 0 < B) (hratio : Irrational (alpha / beta))
    (hline : (A : ℝ) * alpha + (B : ℝ) * beta = C) : C ≠ 0 := by
  intro hC
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hA : A ≠ 0 := by
    intro hz
    simp only [hz, hC, Int.cast_zero, zero_mul, zero_add] at hline
    have := mul_pos hBR hb
    linarith
  have hAR : (A : ℝ) ≠ 0 := by exact_mod_cast hA
  apply hratio.ne_rat (((-B : ℤ) : ℚ) / (A : ℚ))
  push_cast
  rw [hC, Int.cast_zero] at hline
  field_simp [hb.ne', hAR]
  nlinarith

/-- The gcd is used only after its actual Bezout combination is checked;
no unsupported primitive-relation assumption enters the argument. -/
lemma disjoint_relation_coefficients (alpha beta x y : ℝ) (A B C : ℤ)
    (ha : 0 < alpha) (ha1 : alpha < 1) (hb : 0 < beta) (hb1 : beta < 1)
    (hi : Irrational alpha) (hbi : Irrational beta) (hB : 0 < B) (hC : C ≠ 0)
    (hline : (A : ℝ) * alpha + (B : ℝ) * beta = C)
    (hdisj : TailDisjoint alpha beta x y) :
    0 < A ∧ C = (relationGcd A B C : ℤ) := by
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hA0 : A ≠ 0 := by
    intro hz
    apply hbi.ne_rat ((C : ℚ) / (B : ℚ))
    push_cast
    apply (eq_div_iff hBR.ne').mpr
    simp only [hz, Int.cast_zero, zero_mul, zero_add] at hline
    simpa only [mul_comm] using hline
  have hA : 0 < A := by
    by_contra hnot
    have hAn : A < 0 := by omega
    have hAR : (A : ℝ) < 0 := by exact_mod_cast hAn
    have hwidep : (C : ℝ) < -(A : ℝ) * alpha + (B : ℝ) * beta := by
      nlinarith [mul_pos (neg_pos.mpr hAR) ha]
    have hwiden : -(C : ℝ) < -(A : ℝ) * alpha + (B : ℝ) * beta := by
      nlinarith [mul_pos hBR hb]
    rcases lt_or_gt_of_ne hC with hCn | hCp
    · have hbound := disjoint_normal_width_bound alpha beta x y A B C (-C) 0 0 (-1)
        ha ha1 hb hb1 hi hB (by omega) hline (by ring) hdisj
      rw [abs_of_neg hAR, Int.cast_neg] at hbound
      linarith
    · have hbound := disjoint_normal_width_bound alpha beta x y A B C C 0 0 1
        ha ha1 hb hb1 hi hB hCp hline (by ring) hdisj
      rw [abs_of_neg hAR] at hbound
      linarith
  let D := relationGcd A B C
  have hD : 0 < D := relationGcd_pos A B C hB
  obtain ⟨a, b, c, hcombo⟩ := relationGcd_combination A B C
  have hbound := disjoint_normal_width_bound alpha beta x y A B C D a b c
    ha ha1 hb hb1 hi hB (by exact_mod_cast hD) hline hcombo hdisj
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  rw [abs_of_pos hAR] at hbound
  push_cast at hbound
  have hCp : 0 < C := by
    have hCR : (0 : ℝ) < C := by nlinarith [mul_pos hAR ha, mul_pos hBR hb]
    exact_mod_cast hCR
  have hC_le_D : C ≤ (D : ℤ) := by
    have hh : (C : ℝ) ≤ D := by linarith
    exact_mod_cast hh
  have hD_le_C : (D : ℤ) ≤ C := Int.le_of_dvd hCp (relationGcd_dvd A B C).2.2
  exact ⟨hA, le_antisymm hC_le_D hD_le_C⟩

lemma disjoint_irrational_ratio_slope_relation
    (alpha beta x y : ℝ)
    (ha : 0 < alpha) (ha1 : alpha < 1) (hb : 0 < beta) (hb1 : beta < 1)
    (hi : Irrational alpha) (hbi : Irrational beta) (hratio : Irrational (alpha / beta))
    (hdep : ¬ LinearIndependent ℚ (Fin.cons 1 ![alpha, beta]))
    (hdisj : TailDisjoint alpha beta x y) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (a : ℝ) * alpha + (b : ℝ) * beta = 1 := by
  obtain ⟨A, B, C, hB, hline⟩ := integral_relation_positive_second alpha beta hi hdep
  have hC := relation_constant_ne_zero_of_irrational_ratio alpha beta A B C hb hB hratio hline
  obtain ⟨hA, hCD⟩ := disjoint_relation_coefficients
    alpha beta x y A B C ha ha1 hb hb1 hi hbi hB hC hline hdisj
  let D := relationGcd A B C
  have hD : 0 < D := relationGcd_pos A B C hB
  obtain ⟨a, hAa⟩ := (relationGcd_dvd A B C).1
  obtain ⟨b, hBb⟩ := (relationGcd_dvd A B C).2.1
  have hAp : 0 < a := by
    have hDZ : (0 : ℤ) < D := by exact_mod_cast hD
    nlinarith
  have hBp : 0 < b := by
    have hDZ : (0 : ℤ) < D := by exact_mod_cast hD
    nlinarith
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hAaR : (A : ℝ) = (D : ℝ) * (a : ℝ) := by exact_mod_cast hAa
  have hBbR : (B : ℝ) = (D : ℝ) * (b : ℝ) := by exact_mod_cast hBb
  have hCDR : (C : ℝ) = (D : ℝ) := by exact_mod_cast hCD
  have heq : (a : ℝ) * alpha + (b : ℝ) * beta = 1 := by
    apply mul_left_cancel₀ hDR
    calc
      _ = (A : ℝ) * alpha + (B : ℝ) * beta := by
        linear_combination -alpha * hAaR - beta * hBbR
      _ = _ := by simpa only [mul_one] using hline.trans hCDR
  refine ⟨a.toNat, b.toNat, by omega, by omega, ?_⟩
  have haR : (a.toNat : ℝ) = a := by exact_mod_cast Int.toNat_of_nonneg hAp.le
  have hbR : (b.toNat : ℝ) = b := by exact_mod_cast Int.toNat_of_nonneg hBp.le
  simpa only [haR, hbR] using heq

end BalancedKronecker


namespace BalancedKronecker

lemma tail_disjoint_frequencies_dependent (alpha beta x y : ℝ)
    (ha : 0 < alpha) (ha1 : alpha < 1) (hb : 0 < beta) (hb1 : beta < 1)
    (hdisj : TailDisjoint alpha beta x y) :
    ¬ LinearIndependent ℚ (Fin.cons 1 ![alpha, beta]) := by
  intro hli
  obtain ⟨N, hN⟩ := hdisj
  obtain ⟨n, hn, hA, hB⟩ := independent_mechanical_tails_intersect
    alpha beta x y ha ha1 hb hb1 hli N
  exact hN n hn hA hB

lemma disjoint_unit_slope_intercept (alpha beta x y : ℝ) (a b : ℕ)
    (ha : 0 < alpha) (ha1 : alpha < 1) (hb : 0 < beta) (hb1 : beta < 1)
    (hi : Irrational alpha) (haN : 0 < a) (hbN : 0 < b)
    (hline : (a : ℝ) * alpha + (b : ℝ) * beta = 1)
    (hdisj : TailDisjoint alpha beta x y) :
    ∃ k : ℤ, (a : ℝ) * x + (b : ℝ) * y = k := by
  by_contra hnot
  let phase := (a : ℝ) * x + (b : ℝ) * y
  let lo : ℝ := (a : ℝ) + (b : ℝ) - 1
  obtain ⟨k, hklo, hkhi⟩ := integer_translate_between lo phase 1 (by norm_num)
  have hhi : phase + (k : ℝ) < (a : ℝ) + (b : ℝ) := by
    have hle : phase + (k : ℝ) ≤ (a : ℝ) + (b : ℝ) := by
      dsimp [lo] at hkhi
      linarith
    apply lt_of_le_of_ne hle
    intro heq
    apply hnot
    refine ⟨(a : ℤ) + (b : ℤ) - k, ?_⟩
    push_cast
    dsimp [phase] at heq
    linarith
  have hBR : (0 : ℝ) < b := by exact_mod_cast hbN
  have hcenter : (a : ℝ) * (1 - alpha / 2) + (b : ℝ) * (1 - beta / 2) =
      (a : ℝ) + (b : ℝ) - 1 / 2 := by
    linear_combination -(1 / 2 : ℝ) * hline
  have hT : |phase + k - ((a : ℝ) * (1 - alpha / 2) + (b : ℝ) * (1 - beta / 2))| <
      (|(a : ℝ)| * alpha + (b : ℝ) * beta) / 2 := by
    rw [abs_of_nonneg (show (0 : ℝ) ≤ (a : ℝ) from Nat.cast_nonneg a), hline, hcenter, abs_lt]
    dsimp [lo] at hklo
    constructor <;> linarith
  obtain ⟨u, v, hu, hv, heq⟩ := open_rectangle_normal_point
    alpha beta (a : ℝ) (b : ℝ) (phase + k) ha hb hBR hT
  have hlift : ((a : ℤ) : ℝ) * (u - x) + ((b : ℤ) : ℝ) * (v - y) =
      (1 : ℝ) * k - ((a : ℤ) : ℝ) * (0 : ℤ) - ((b : ℤ) : ℝ) * (0 : ℤ) := by
    push_cast
    dsimp [phase] at heq
    linear_combination heq
  obtain ⟨N, hN⟩ := hdisj
  obtain ⟨n, hn, hA, hB⟩ := simultaneous_mechanical_hit_of_lift
    alpha beta x y u v (a : ℤ) (b : ℤ) 1 k 0 0
    ha ha1 hb hb1 hi (by exact_mod_cast hbN) hu hv
    (by simpa only [Int.cast_natCast, Int.cast_one] using hline)
    (by simpa only [Int.cast_one] using hlift) N
  exact hN n hn hA hB

/-- Own kernel proof of the corrected Skolem necessary criterion, in
mechanical-frequency coordinates, used by Graham1973 Fact3. This is
an ingredient for our different asymptotic balanced-word root target. -/
lemma corrected_skolem_necessary (alpha beta x y : ℝ)
    (ha : 0 < alpha) (ha1 : alpha < 1) (hb : 0 < beta) (hb1 : beta < 1)
    (hi : Irrational alpha) (hbi : Irrational beta)
    (hdisj : TailDisjoint alpha beta x y) :
    (¬ Irrational (alpha / beta)) ∨
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
        (a : ℝ) * alpha + (b : ℝ) * beta = 1 ∧
        ∃ k : ℤ, (a : ℝ) * x + (b : ℝ) * y = k := by
  by_cases hratio : Irrational (alpha / beta)
  · obtain ⟨a, b, haN, hbN, hline⟩ := disjoint_irrational_ratio_slope_relation
      alpha beta x y ha ha1 hb hb1 hi hbi hratio
      (tail_disjoint_frequencies_dependent alpha beta x y ha ha1 hb hb1 hdisj) hdisj
    exact Or.inr ⟨a, b, haN, hbN, hline,
      disjoint_unit_slope_intercept alpha beta x y a b ha ha1 hb hb1 hi haN hbN hline hdisj⟩
  · exact Or.inl hratio

end BalancedKronecker


/-! Own algebraic part of Graham1973's two-class argument. The source
is refereed; these are ingredient lemmas for the different root2211.11877. -/
namespace BalancedKronecker

lemma three_positive_relations_impossible (alpha beta gamma : ℝ)
    (hi : Irrational alpha) (a b c d e f : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (h1 : (a : ℝ) * alpha + (b : ℝ) * beta = 1)
    (h2 : (c : ℝ) * alpha + (d : ℝ) * gamma = 1)
    (h3 : (e : ℝ) * beta + (f : ℝ) * gamma = 1) : False := by
  let D : ℕ := a * d * e + b * c * f
  let R : ℤ := (e : ℤ) * d + (f : ℤ) * b - (b : ℤ) * d
  have hD : 0 < D := by dsimp [D]; positivity
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hlin : (D : ℝ) * alpha = (R : ℝ) := by
    dsimp [D, R]
    push_cast
    linear_combination (e : ℝ) * d * h1 + (f : ℝ) * b * h2 - (b : ℝ) * d * h3
  apply hi.ne_rat ((R : ℚ) / (D : ℚ))
  push_cast
  apply (eq_div_iff hDR).mpr
  simpa only [mul_comm] using hlin

lemma irrational_frequency_has_irrational_ratio {A : Type*} [Fintype A]
    (alpha : A → ℝ) (a : A) (hi : Irrational (alpha a))
    (hsum : ∑ b : A, alpha b = 1) :
    ∃ b : A, Irrational (alpha b / alpha a) := by
  classical
  by_contra hnot
  have hrat : ∀ b : A, ∃ q : ℚ, alpha b = (q : ℝ) * alpha a := by
    intro b
    have hh : ¬ Irrational (alpha b / alpha a) := fun hb => hnot ⟨b, hb⟩
    obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hh
    exact ⟨q, (div_eq_iff hi.ne_zero).mp hq⟩
  choose q hq using hrat
  let S : ℚ := ∑ b : A, q b
  have hprod : (S : ℝ) * alpha a = 1 := by
    rw [← hsum]
    simp only [S, Rat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun b _ => (hq b).symm)
  have hS : S ≠ 0 := by intro hz; simp [hz] at hprod
  have hSR : (S : ℝ) ≠ 0 := by exact_mod_cast hS
  apply hi.ne_rat (1 / S)
  rw [Rat.cast_div, Rat.cast_one]
  exact (eq_div_iff hSR).mpr (by simpa only [mul_comm] using hprod)

/-- If every pair from different rational-ratio classes has the positive
integer relation supplied by Skolem, an exact cover has just two classes. -/
lemma two_rational_ratio_classes {A : Type*} [Fintype A]
    (alpha : A → ℝ) (hsum : ∑ b : A, alpha b = 1)
    (hi : ∃ a : A, Irrational (alpha a))
    (hpair : ∀ a b : A, Irrational (alpha a / alpha b) →
      ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ (p : ℝ) * alpha a + (q : ℝ) * alpha b = 1) :
    ∃ a b : A, Irrational (alpha a / alpha b) ∧
      ∀ c : A, (¬ Irrational (alpha c / alpha a)) ∨ (¬ Irrational (alpha c / alpha b)) := by
  obtain ⟨a, hia⟩ := hi
  obtain ⟨b, hba⟩ := irrational_frequency_has_irrational_ratio alpha a hia hsum
  have hab : Irrational (alpha a / alpha b) := by simpa only [inv_div] using hba.inv
  obtain ⟨p, q, hp, hq, h1⟩ := hpair a b hab
  refine ⟨a, b, hab, fun c => ?_⟩
  by_cases hca : Irrational (alpha c / alpha a)
  · by_cases hcb : Irrational (alpha c / alpha b)
    · have hac : Irrational (alpha a / alpha c) := by simpa only [inv_div] using hca.inv
      have hbc : Irrational (alpha b / alpha c) := by simpa only [inv_div] using hcb.inv
      obtain ⟨r, s, hr, hs, h2⟩ := hpair a c hac
      obtain ⟨t, u, ht, hu, h3⟩ := hpair b c hbc
      exact False.elim (three_positive_relations_impossible
        (alpha a) (alpha b) (alpha c) hia p q r s t u hp hq hr hs ht hu h1 h2 h3)
    · exact Or.inr hcb
  · exact Or.inl hca

end BalancedKronecker


namespace BalancedFrequency
open Filter Set
open scoped Topology
variable {A : Type*} [DecidableEq A]

lemma counts_sum [Fintype A] (w : ℕ → A) (n : ℕ) :
    ∑ a : A, count w a 0 n = n := by
  classical
  calc
    _ = ∑ k ∈ Finset.range n, ∑ a : A, if w k = a then (1 : ℕ) else 0 := by
      simp only [count, Nat.zero_add, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    _ = n := by simp

lemma letter_frequency_sum_one [Fintype A] (w : ℕ → A) (alpha : A → ℝ)
    (hlim : ∀ a, Tendsto (fun n : ℕ => (count w a 0 n : ℝ) / n) atTop (𝓝 (alpha a))) :
    ∑ a : A, alpha a = 1 := by
  have hsum : Tendsto (fun n : ℕ => ∑ a : A, (count w a 0 n : ℝ) / n)
      atTop (𝓝 (∑ a : A, alpha a)) := tendsto_finsetSum _ (fun a _ => hlim a)
  have hevent : ∀ᶠ n : ℕ in atTop, (∑ a : A, (count w a 0 n : ℝ) / n) = 1 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← Finset.sum_div]
    have hc : (∑ a : A, (count w a 0 n : ℝ)) = (n : ℝ) := by exact_mod_cast counts_sum w n
    rw [hc, div_self (by exact_mod_cast hn.ne')]
  exact tendsto_nhds_unique hsum (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hevent))

lemma balanced_frequency_data [Fintype A] (w : ℕ → A) (hw : OneBalanced w) :
    ∃ alpha : A → ℝ, (∀ a, alpha a ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ a, Tendsto (fun n : ℕ => (count w a 0 n : ℝ) / n) atTop (𝓝 (alpha a))) ∧
      (∀ a i n, |(count w a i n : ℝ) - (n : ℝ) * alpha a| ≤ 1) ∧
      (∑ a : A, alpha a) = 1 := by
  classical
  choose alpha ha hlim hb using fun a => balanced_letter_frequency w hw a
  exact ⟨alpha, ha, hlim, hb, letter_frequency_sum_one w alpha hlim⟩

lemma distinct_mechanical_letter_tails_disjoint
    (w : ℕ → A) (a b : A) (hab : a ≠ b) (alpha beta x y : ℝ) (Na Nb : ℕ)
    (hA : ∀ n, Na ≤ n → (if w n = a then (1 : ℤ) else 0) =
      ⌊((n + 1 : ℕ) : ℝ) * alpha + x⌋ - ⌊(n : ℝ) * alpha + x⌋)
    (hB : ∀ n, Nb ≤ n → (if w n = b then (1 : ℤ) else 0) =
      ⌊((n + 1 : ℕ) : ℝ) * beta + y⌋ - ⌊(n : ℝ) * beta + y⌋) :
    BalancedKronecker.TailDisjoint alpha beta x y := by
  refine ⟨max Na Nb, fun n hn hJA hJB => ?_⟩
  have hIA := hA n ((le_max_left Na Nb).trans hn)
  have hIB := hB n ((le_max_right Na Nb).trans hn)
  rw [hJA] at hIA
  rw [hJB] at hIB
  have hwa : w n = a := by by_contra h; simp [h] at hIA
  have hwb : w n = b := by by_contra h; simp [h] at hIB
  exact hab (hwa.symm.trans hwb)

lemma irrational_letter_pair_slope_relation
    (w : ℕ → A) (a b : A) (hab : a ≠ b) (alpha beta : ℝ)
    (ha : 0 < alpha) (ha1 : alpha < 1) (hb : 0 < beta) (hb1 : beta < 1)
    (hi : Irrational alpha) (hbi : Irrational beta) (hratio : Irrational (alpha / beta))
    (hca : ∀ i n, |(count w a i n : ℝ) - (n : ℝ) * alpha| ≤ 1)
    (hcb : ∀ i n, |(count w b i n : ℝ) - (n : ℝ) * beta| ≤ 1) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ (p : ℝ) * alpha + (q : ℝ) * beta = 1 := by
  obtain ⟨x, Na, hA⟩ := balanced_irrational_letter_mechanical_tail w a alpha hi hca
  obtain ⟨y, Nb, hB⟩ := balanced_irrational_letter_mechanical_tail w b beta hbi hcb
  have hd := distinct_mechanical_letter_tails_disjoint w a b hab alpha beta x y Na Nb hA hB
  exact BalancedKronecker.disjoint_irrational_ratio_slope_relation alpha beta x y
    ha ha1 hb hb1 hi hbi hratio
    (BalancedKronecker.tail_disjoint_frequencies_dependent alpha beta x y ha ha1 hb hb1 hd) hd

lemma word_two_frequency_classes [Fintype A]
    (w : ℕ → A) (alpha : A → ℝ)
    (hIcc : ∀ a, alpha a ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ a i n, |(count w a i n : ℝ) - (n : ℝ) * alpha a| ≤ 1)
    (hsum : ∑ a : A, alpha a = 1) (hi : ∃ a, Irrational (alpha a))
    (hposI : ∀ a, 0 < alpha a → Irrational (alpha a)) :
    ∃ a b : A, Irrational (alpha a / alpha b) ∧
      ∀ c : A, (¬ Irrational (alpha c / alpha a)) ∨ (¬ Irrational (alpha c / alpha b)) := by
  apply BalancedKronecker.two_rational_ratio_classes alpha hsum hi
  intro a b hratio
  have ha0 : alpha a ≠ 0 := by intro hz; simp [hz] at hratio
  have hb0 : alpha b ≠ 0 := by intro hz; simp [hz] at hratio
  have hap : 0 < alpha a := lt_of_le_of_ne (hIcc a).1 ha0.symm
  have hbp : 0 < alpha b := lt_of_le_of_ne (hIcc b).1 hb0.symm
  have hia := hposI a hap
  have hib := hposI b hbp
  have ha1 : alpha a < 1 := lt_of_le_of_ne (hIcc a).2 hia.ne_one
  have hb1 : alpha b < 1 := lt_of_le_of_ne (hIcc b).2 hib.ne_one
  have hab : a ≠ b := by intro heq; subst b; simpa [ha0] using hratio
  exact irrational_letter_pair_slope_relation w a b hab (alpha a) (alpha b)
    hap ha1 hbp hb1 hia hib hratio (hb a) (hb b)

end BalancedFrequency


namespace BalancedFrequency
variable {A : Type*} [DecidableEq A]

lemma zero_frequency_eventually_absent (w : ℕ → A) (hw : OneBalanced w) (a : A)
    (hb : ∀ i n, |(count w a i n : ℝ) - (n : ℝ) * 0| ≤ 1) :
    ∃ P : ℕ, ∀ n : ℕ, P ≤ n → w n ≠ a := by
  obtain ⟨P, hP⟩ := balanced_rational_letter_periodic_tail
    w hw a 0 0 1 (by decide) (by norm_num) hb
  refine ⟨P, fun n hn hra => ?_⟩
  have hnext : w (n + 1) = a := (hP n hn).mpr hra
  have htwo : count w a n 2 = 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, count_succ, count_succ]
    simp [count, hra, hnext]
  have hh := hb n 2
  rw [htwo] at hh
  norm_num at hh

lemma eventually_positive_letter_frequencies [Fintype A]
    (w : ℕ → A) (hw : OneBalanced w) (alpha : A → ℝ)
    (hIcc : ∀ a, alpha a ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ a i n, |(count w a i n : ℝ) - (n : ℝ) * alpha a| ≤ 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < alpha (w n) := by
  classical
  have hzero (a : A) : ∃ P : ℕ, alpha a = 0 → ∀ n, P ≤ n → w n ≠ a := by
    by_cases hz : alpha a = 0
    · obtain ⟨P, hP⟩ := zero_frequency_eventually_absent w hw a (by simpa only [hz] using hb a)
      exact ⟨P, fun _ => hP⟩
    · exact ⟨0, fun hh => False.elim (hz hh)⟩
  choose P hP using hzero
  let N : ℕ := ∑ a : A, P a
  refine ⟨N, fun n hn => ?_⟩
  have hne : alpha (w n) ≠ 0 := by
    intro hz
    have hsmall : P (w n) ≤ N := Finset.single_le_sum
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (w n))
    exact hP (w n) hz n (hsmall.trans hn) rfl
  exact lt_of_le_of_ne (hIcc (w n)).1 hne.symm

end BalancedFrequency

namespace BalancedReturn
variable {A : Type*} [Fintype A] [DecidableEq A]

lemma exponent_top_of_all_rational_frequencies (w : ℕ → A)
    (hw : BalancedFrequency.OneBalanced w) (alpha : A → ℝ)
    (hRat : ∀ a, ¬ Irrational (alpha a))
    (hb : ∀ a i n, |(BalancedFrequency.count w a i n : ℝ) - (n : ℝ) * alpha a| ≤ 1) :
    asymptoticExponent w = ⊤ := by
  obtain ⟨q, P, hq, hP⟩ := BalancedFrequency.balanced_all_rational_eventually_periodic w hw alpha hRat hb
  exact asymptoticExponent_top_of_eventual_period w P q hq (fun j => hP (P + j) (by omega))

lemma finite_exponent_frequency_irrationality (w : ℕ → A)
    (hw : BalancedFrequency.OneBalanced w) (alpha : A → ℝ)
    (hIcc : ∀ a, alpha a ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ a i n, |(BalancedFrequency.count w a i n : ℝ) - (n : ℝ) * alpha a| ≤ 1)
    (hfin : asymptoticExponent w ≠ ⊤) :
    (∃ a, Irrational (alpha a)) ∧ (∀ a, 0 < alpha a → Irrational (alpha a)) := by
  have hi : ∃ a, Irrational (alpha a) := by
    by_contra hnot
    apply hfin
    exact exponent_top_of_all_rational_frequencies w hw alpha (not_exists.mp hnot) hb
  obtain ⟨b, hbi⟩ := hi
  have hbp : 0 < alpha b := lt_of_le_of_ne (hIcc b).1 hbi.ne_zero.symm
  have hb1 : alpha b < 1 := lt_of_le_of_ne (hIcc b).2 hbi.ne_one
  refine ⟨⟨b, hbi⟩, fun a hap => ?_⟩
  by_contra hnot
  have hab : a ≠ b := by intro hEq; subst b; exact hnot hbi
  obtain ⟨q, P, hq, hP⟩ := BalancedFrequency.balanced_nonirrational_letter_periodic_tail
    w hw a (alpha a) hnot (hb a)
  obtain ⟨y, M, hM⟩ := BalancedFrequency.balanced_irrational_letter_mechanical_tail w b (alpha b) hbi (hb b)
  obtain ⟨r, hr, hra⟩ := BalancedFrequency.positive_frequency_occurs_after w a (alpha a) hap (hb a) (max P M)
  exact BalancedFrequency.periodic_indicator_incompatible_with_irrational_mechanical
    w a b hab (alpha b) y hbp hb1 hbi q P M r hq hP hM
    ((le_max_left P M).trans hr) ((le_max_right P M).trans hr) hra

/-- Unconditional two-frequency-class consequence for ANY finite-exponent
balanced word. No Hubert or recurrent-representability hypothesis remains
in this statement; the finer coset construction is still a separate task. -/
lemma finite_exponent_two_frequency_classes (w : ℕ → A)
    (hw : BalancedFrequency.OneBalanced w) (hfin : asymptoticExponent w ≠ ⊤) :
    ∃ alpha : A → ℝ, (∀ a, alpha a ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ a i n, |(BalancedFrequency.count w a i n : ℝ) - (n : ℝ) * alpha a| ≤ 1) ∧
      (∑ a : A, alpha a) = 1 ∧
      (∃ N : ℕ, ∀ n, N ≤ n → 0 < alpha (w n)) ∧
      ∃ a b : A, Irrational (alpha a / alpha b) ∧
        ∀ c : A, (¬ Irrational (alpha c / alpha a)) ∨ (¬ Irrational (alpha c / alpha b)) := by
  obtain ⟨alpha, hIcc, _, hb, hsum⟩ := BalancedFrequency.balanced_frequency_data w hw
  obtain ⟨hi, hposI⟩ := finite_exponent_frequency_irrationality w hw alpha hIcc hb hfin
  refine ⟨alpha, hIcc, hb, hsum,
    BalancedFrequency.eventually_positive_letter_frequencies w hw alpha hIcc hb, ?_⟩
  exact BalancedFrequency.word_two_frequency_classes w alpha hIcc hb hsum hi hposI

end BalancedReturn


namespace BalancedKronecker

lemma irrational_ratio_coefficients_zero (alpha beta : ℝ) (hb0 : beta ≠ 0)
    (hi : Irrational (alpha / beta)) (r s : ℚ)
    (heq : (r : ℝ) * alpha + (s : ℝ) * beta = 0) : r = 0 ∧ s = 0 := by
  have hli : LinearIndependent ℚ (Fin.cons alpha (fun _ : Fin 1 => beta)) := by
    apply linearIndependent_fin2.mpr
    constructor
    · change beta ≠ 0
      exact hb0
    · intro q hq
      apply hi.ne_rat q
      apply (div_eq_iff hb0).mpr
      simpa [Rat.smul_def] using hq.symm
  have hz : ∑ i : Fin 2, (![r, s] i) • ((Fin.cons alpha (fun _ : Fin 1 => beta) : Fin 2 → ℝ) i) = 0 := by
    simpa [Fin.sum_univ_two, Rat.smul_def] using heq
  have hh := Fintype.linearIndependent_iff.mp hli ![r, s] hz
  exact ⟨by simpa using hh 0, by simpa using hh 1⟩

lemma irrational_cross_ratio (z alpha beta : ℝ) (hz : z ≠ 0)
    (ha : alpha ≠ 0) (hb : beta ≠ 0) (hi : Irrational (alpha / beta))
    (hrat : ¬ Irrational (z / alpha)) : Irrational (z / beta) := by
  by_contra hnot
  obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hrat
  obtain ⟨s, hs⟩ := exists_rat_of_not_irrational hnot
  have hzA : z = (r : ℝ) * alpha := (div_eq_iff ha).mp hr
  have hzB : z = (s : ℝ) * beta := (div_eq_iff hb).mp hs
  have hr0 : r ≠ 0 := by intro h; apply hz; simpa [h] using hzA
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr0
  apply hi.ne_rat (s / r)
  rw [Rat.cast_div]
  apply (div_eq_div_iff hb hrR).mpr
  nlinarith

/-- Finite-mechanical-cover parameters, reconstructed from the ACTUAL
pairwise Skolem conclusion. No word-classification theorem is assumed. -/
lemma two_base_parameters_of_pair_constraints {A : Type*}
    (freq phase : A → ℝ) (a b : A)
    (ha : 0 < freq a) (hb : 0 < freq b) (hi : Irrational (freq a))
    (hab : Irrational (freq a / freq b))
    (hcover : ∀ i : A, 0 < freq i →
      (¬ Irrational (freq i / freq a)) ∨ (¬ Irrational (freq i / freq b)))
    (hpair : ∀ i j : A, Irrational (freq i / freq j) →
      ∃ p q : ℕ, 0 < p ∧ 0 < q ∧
        (p : ℝ) * freq i + (q : ℝ) * freq j = 1 ∧
        ∃ k : ℤ, (p : ℝ) * phase i + (q : ℝ) * phase j = k) :
    ∃ theta c0 c1 : ℝ, 0 < theta ∧ theta < 1 ∧ Irrational theta ∧
      (∃ k : ℤ, c0 + c1 = k) ∧
      ∀ i : A, 0 < freq i →
        (∃ g : ℕ, 0 < g ∧ (g : ℝ) * freq i = theta ∧
          ∃ r : ℤ, (g : ℝ) * phase i = c0 + r) ∨
        (∃ g : ℕ, 0 < g ∧ (g : ℝ) * freq i = 1 - theta ∧
          ∃ r : ℤ, (g : ℝ) * phase i = c1 + r) := by
  obtain ⟨p0, q0, hp0, hq0, hline0, k0, hphase0⟩ := hpair a b hab
  let theta := (p0 : ℝ) * freq a
  let c0 := (p0 : ℝ) * phase a
  let c1 := (q0 : ℝ) * phase b
  have htheta : 0 < theta := mul_pos (by exact_mod_cast hp0) ha
  have hphi : 0 < (q0 : ℝ) * freq b := mul_pos (by exact_mod_cast hq0) hb
  have ht1 : theta < 1 := by dsimp [theta]; linarith
  have hti : Irrational theta := hi.natCast_mul hp0.ne'
  refine ⟨theta, c0, c1, htheta, ht1, hti, ⟨k0, hphase0⟩, fun i hfi => ?_⟩
  rcases hcover i hfi with hiA | hiB
  · have hiB' : Irrational (freq i / freq b) :=
      irrational_cross_ratio (freq i) (freq a) (freq b) hfi.ne' ha.ne' hb.ne' hab hiA
    obtain ⟨p, q, hp, hq, hline, k, hphase⟩ := hpair i b hiB'
    obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hiA
    have hfreq : freq i = (r : ℝ) * freq a := (div_eq_iff ha.ne').mp hr
    have hlin : (((p : ℚ) * r - p0 : ℚ) : ℝ) * freq a +
        (((q : ℚ) - q0 : ℚ) : ℝ) * freq b = 0 := by
      push_cast
      rw [hfreq] at hline
      linear_combination hline - hline0
    have hz := irrational_ratio_coefficients_zero (freq a) (freq b) hb.ne' hab
      ((p : ℚ) * r - p0) ((q : ℚ) - q0) hlin
    have hqq : q = q0 := by exact_mod_cast sub_eq_zero.mp hz.2
    rw [hqq] at hline hphase
    refine Or.inl ⟨p, hp, ?_, k - k0, ?_⟩
    · dsimp [theta]
      linarith
    · dsimp [c0]
      push_cast
      linear_combination hphase - hphase0
  · have hba : Irrational (freq b / freq a) := by simpa only [inv_div] using hab.inv
    have hiA' : Irrational (freq i / freq a) :=
      irrational_cross_ratio (freq i) (freq b) (freq a) hfi.ne' hb.ne' ha.ne' hba hiB
    have haI : Irrational (freq a / freq i) := by simpa only [inv_div] using hiA'.inv
    obtain ⟨p, q, hp, hq, hline, k, hphase⟩ := hpair a i haI
    obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hiB
    have hfreq : freq i = (r : ℝ) * freq b := (div_eq_iff hb.ne').mp hr
    have hlin : (((p : ℚ) - p0 : ℚ) : ℝ) * freq a +
        (((q : ℚ) * r - q0 : ℚ) : ℝ) * freq b = 0 := by
      push_cast
      rw [hfreq] at hline
      linear_combination hline - hline0
    have hz := irrational_ratio_coefficients_zero (freq a) (freq b) hb.ne' hab
      ((p : ℚ) - p0) ((q : ℚ) * r - q0) hlin
    have hpp : p = p0 := by exact_mod_cast sub_eq_zero.mp hz.1
    rw [hpp] at hline hphase
    refine Or.inr ⟨q, hq, ?_, k - k0, ?_⟩
    · dsimp [theta]
      linarith
    · dsimp [c1]
      push_cast
      linear_combination hphase - hphase0

end BalancedKronecker


namespace BalancedFrequency
variable {A : Type*} [DecidableEq A]

lemma positive_letter_phase_data (w : ℕ → A) (freq : A → ℝ)
    (hposI : ∀ a, 0 < freq a → Irrational (freq a))
    (hb : ∀ a i n, |(count w a i n : ℝ) - (n : ℝ) * freq a| ≤ 1) :
    ∃ phase : A → ℝ, ∀ a, 0 < freq a → ∃ N : ℕ, ∀ n, N ≤ n →
      (if w n = a then (1 : ℤ) else 0) =
        ⌊((n + 1 : ℕ) : ℝ) * freq a + phase a⌋ - ⌊(n : ℝ) * freq a + phase a⌋ := by
  classical
  have hex (a : A) : ∃ x : ℝ, 0 < freq a → ∃ N : ℕ, ∀ n, N ≤ n →
      (if w n = a then (1 : ℤ) else 0) =
        ⌊((n + 1 : ℕ) : ℝ) * freq a + x⌋ - ⌊(n : ℝ) * freq a + x⌋ := by
    by_cases hp : 0 < freq a
    · obtain ⟨x, N, hN⟩ := balanced_irrational_letter_mechanical_tail w a (freq a) (hposI a hp) (hb a)
      exact ⟨x, fun _ => ⟨N, hN⟩⟩
    · exact ⟨0, fun hh => False.elim (hp hh)⟩
  choose phase hphase using hex
  exact ⟨phase, hphase⟩

lemma mechanical_pair_full_constraint (w : ℕ → A) (freq phase : A → ℝ)
    (hIcc : ∀ a, freq a ∈ Set.Icc (0 : ℝ) 1)
    (hposI : ∀ a, 0 < freq a → Irrational (freq a))
    (hphase : ∀ a, 0 < freq a → ∃ N : ℕ, ∀ n, N ≤ n →
      (if w n = a then (1 : ℤ) else 0) =
        ⌊((n + 1 : ℕ) : ℝ) * freq a + phase a⌋ - ⌊(n : ℝ) * freq a + phase a⌋)
    (a b : A) (hratio : Irrational (freq a / freq b)) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧
      (p : ℝ) * freq a + (q : ℝ) * freq b = 1 ∧
      ∃ k : ℤ, (p : ℝ) * phase a + (q : ℝ) * phase b = k := by
  have ha0 : freq a ≠ 0 := by intro hz; simp [hz] at hratio
  have hb0 : freq b ≠ 0 := by intro hz; simp [hz] at hratio
  have hap : 0 < freq a := lt_of_le_of_ne (hIcc a).1 ha0.symm
  have hbp : 0 < freq b := lt_of_le_of_ne (hIcc b).1 hb0.symm
  have hia := hposI a hap
  have hib := hposI b hbp
  have ha1 : freq a < 1 := lt_of_le_of_ne (hIcc a).2 hia.ne_one
  have hb1 : freq b < 1 := lt_of_le_of_ne (hIcc b).2 hib.ne_one
  have hab : a ≠ b := by
    intro hh
    subst b
    apply hratio.ne_one
    exact div_self ha0
  obtain ⟨Na, hA⟩ := hphase a hap
  obtain ⟨Nb, hB⟩ := hphase b hbp
  have hd := distinct_mechanical_letter_tails_disjoint w a b hab
    (freq a) (freq b) (phase a) (phase b) Na Nb hA hB
  rcases BalancedKronecker.corrected_skolem_necessary (freq a) (freq b) (phase a) (phase b)
      hap ha1 hbp hb1 hia hib hd with hrat | hgood
  · exact False.elim (hrat hratio)
  · exact hgood
end BalancedFrequency

namespace BalancedReturn
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Concrete scaled-frequency and intercept parameters for every positive
letter of any finite-exponent balanced word. The eventual coset-word
reconstruction is still needed before the existing repetition bounds apply. -/
lemma finite_exponent_mechanical_period_phase_data (w : ℕ → A)
    (hw : BalancedFrequency.OneBalanced w) (hfin : asymptoticExponent w ≠ ⊤) :
    ∃ freq phase : A → ℝ, ∃ theta c0 c1 : ℝ,
      (∀ a, freq a ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ a i n, |(BalancedFrequency.count w a i n : ℝ) - (n : ℝ) * freq a| ≤ 1) ∧
      (∑ a : A, freq a) = 1 ∧
      0 < theta ∧ theta < 1 ∧ Irrational theta ∧ (∃ k : ℤ, c0 + c1 = k) ∧
      (∃ N : ℕ, ∀ n, N ≤ n → 0 < freq (w n)) ∧
      (∀ a, 0 < freq a → ∃ N : ℕ, ∀ n, N ≤ n →
        (if w n = a then (1 : ℤ) else 0) =
          ⌊((n + 1 : ℕ) : ℝ) * freq a + phase a⌋ - ⌊(n : ℝ) * freq a + phase a⌋) ∧
      ∀ a, 0 < freq a →
        (∃ g : ℕ, 0 < g ∧ (g : ℝ) * freq a = theta ∧
          ∃ r : ℤ, (g : ℝ) * phase a = c0 + r) ∨
        (∃ g : ℕ, 0 < g ∧ (g : ℝ) * freq a = 1 - theta ∧
          ∃ r : ℤ, (g : ℝ) * phase a = c1 + r) := by
  obtain ⟨freq, hIcc, hb, hsum, htail, a, b, hab, hcover⟩ := finite_exponent_two_frequency_classes w hw hfin
  obtain ⟨_, hposI⟩ := finite_exponent_frequency_irrationality w hw freq hIcc hb hfin
  obtain ⟨phase, hphase⟩ := BalancedFrequency.positive_letter_phase_data w freq hposI hb
  have ha0 : freq a ≠ 0 := by intro hz; simp [hz] at hab
  have hb0 : freq b ≠ 0 := by intro hz; simp [hz] at hab
  have hap : 0 < freq a := lt_of_le_of_ne (hIcc a).1 ha0.symm
  have hbp : 0 < freq b := lt_of_le_of_ne (hIcc b).1 hb0.symm
  obtain ⟨theta, c0, c1, ht0, ht1, hti, hc, hparams⟩ :=
    BalancedKronecker.two_base_parameters_of_pair_constraints freq phase a b hap hbp (hposI a hap) hab
      (fun i _ => hcover i) (BalancedFrequency.mechanical_pair_full_constraint w freq phase hIcc hposI hphase)
  exact ⟨freq, phase, theta, c0, c1, hIcc, hb, hsum, ht0, ht1, hti, hc, htail, hphase, hparams⟩

end BalancedReturn

namespace BalancedMechanical

lemma scaled_floor (g : ℕ) (u v : ℝ) (r : ℤ) (hg : 0 < g)
    (h : (g : ℝ) * u = v + r) :
    ⌊u⌋ = (⌊v⌋ + r) / (g : ℤ) := by
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hu : u = (v + r) / (g : ℝ) := (eq_div_iff hgR).mpr (by nlinarith [h])
  rw [hu, Int.floor_div_natCast, Int.floor_add_intCast]

lemma quotient_increment (a : ℤ) (g : ℕ) (hg : 0 < g) :
    (a + 1) / (g : ℤ) - a / (g : ℤ) = if (g : ℤ) ∣ a + 1 then 1 else 0 := by
  by_cases hg1 : g = 1
  · simp [hg1]
  have hgZ : (1 : ℤ) < g := by exact_mod_cast (show 1 < g by omega)
  have hp : (0 : ℤ) < g := by omega
  have hr0 := Int.emod_nonneg a (ne_of_gt hp)
  have hr1 := Int.emod_lt_of_pos a hp
  have hmod : (a + 1) % (g : ℤ) = (a % (g : ℤ) + 1) % (g : ℤ) := by
    rw [Int.add_emod, Int.add_emod]
    simp
  have hc : (g : ℤ) ≤ a % (g : ℤ) + 1 ↔ (g : ℤ) ∣ a + 1 := by
    rw [Int.dvd_iff_emod_eq_zero, hmod]
    by_cases he : a % (g : ℤ) + 1 = g
    · simp [he]
    · have ht : a % (g : ℤ) + 1 < g := by omega
      rw [Int.emod_eq_of_lt (by omega) ht]
      omega
  have hd : (1 : ℤ) / (g : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) hgZ
  have hm : (1 : ℤ) % (g : ℤ) = 1 := Int.emod_eq_of_lt (by omega) hgZ
  rw [Int.add_ediv_of_pos hp, hd, hm]
  by_cases hh : (g : ℤ) ∣ a + 1
  · simp [hh, hc.mpr hh]
  · have hcnot : ¬ (g : ℤ) ≤ a % (g : ℤ) + 1 := fun h => hh (hc.mp h)
    simp [hh, hcnot]

lemma floor_step_zero_or_one (theta z : ℝ) (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) :
    ⌊z + theta⌋ - ⌊z⌋ = 0 ∨ ⌊z + theta⌋ - ⌊z⌋ = 1 := by
  have hlo : ⌊z⌋ ≤ ⌊z + theta⌋ := Int.floor_mono (by linarith)
  have hhi : ⌊z + theta⌋ < ⌊z⌋ + 2 := by
    apply Int.floor_lt.mpr
    push_cast
    have := Int.lt_floor_add_one z
    linarith
  omega

lemma scaled_jump_iff (g : ℕ) (u0 u1 v0 v1 : ℝ) (r : ℤ) (hg : 0 < g)
    (h0 : (g : ℝ) * u0 = v0 + r) (h1 : (g : ℝ) * u1 = v1 + r)
    (hstep : ⌊v1⌋ - ⌊v0⌋ = 0 ∨ ⌊v1⌋ - ⌊v0⌋ = 1) :
    ⌊u1⌋ - ⌊u0⌋ = 1 ↔
      ⌊v1⌋ - ⌊v0⌋ = 1 ∧ (g : ℤ) ∣ ⌊v0⌋ + r + 1 := by
  rw [scaled_floor g u0 v0 r hg h0, scaled_floor g u1 v1 r hg h1]
  rcases hstep with hs | hs
  · have he : ⌊v1⌋ = ⌊v0⌋ := by omega
    simp [he]
  · have he : ⌊v1⌋ + r = (⌊v0⌋ + r) + 1 := by omega
    rw [he, quotient_increment (⌊v0⌋ + r) g hg]
    simp only [hs, true_and]
    split_ifs <;> simp_all

lemma floor_complement (u v : ℝ) (k : ℤ) (h : u + v = k)
    (hne : u ∉ Set.range (Int.cast : ℤ → ℝ)) :
    ⌊u⌋ + ⌊v⌋ = k - 1 := by
  have hlow : (⌊u⌋ : ℝ) < u := by
    apply lt_of_le_of_ne (Int.floor_le u)
    intro he
    exact hne ⟨⌊u⌋, he⟩
  have hv : ⌊v⌋ = k - ⌊u⌋ - 1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    have := Int.lt_floor_add_one u
    constructor <;> linarith
  omega

lemma irrational_affine_eventually_nonintegral (theta c : ℝ) (hi : Irrational theta) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n : ℝ) * theta + c ∉ Set.range (Int.cast : ℤ → ℝ) := by
  by_cases hex : ∃ n : ℕ, (n : ℝ) * theta + c ∈ Set.range (Int.cast : ℤ → ℝ)
  · obtain ⟨m, k, hk⟩ := hex
    refine ⟨m + 1, fun n hn ⟨l, hl⟩ => ?_⟩
    have hnm : (n : ℚ) - m ≠ 0 := by
      have : m < n := by omega
      exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
    apply hi
    refine ⟨((l - k : ℤ) : ℚ) / ((n : ℚ) - m), ?_⟩
    push_cast
    apply (div_eq_iff (by exact_mod_cast hnm : (n : ℝ) - m ≠ 0)).mpr
    push_cast at hl hk
    nlinarith
  · exact ⟨0, fun n _ hn => hex ⟨n, hn⟩⟩

lemma complementary_jumps_eventually (theta c0 c1 : ℝ) (k : ℤ)
    (hi : Irrational theta) (hc : c0 + c1 = k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (⌊((n + 1 : ℕ) : ℝ) * theta + c0⌋ - ⌊(n : ℝ) * theta + c0⌋) +
      (⌊((n + 1 : ℕ) : ℝ) * (1 - theta) + c1⌋ -
        ⌊(n : ℝ) * (1 - theta) + c1⌋) = 1 := by
  obtain ⟨N, hN⟩ := irrational_affine_eventually_nonintegral theta c0 hi
  refine ⟨N, fun n hn => ?_⟩
  have h0 := floor_complement ((n : ℝ) * theta + c0)
    ((n : ℝ) * (1 - theta) + c1) ((n : ℤ) + k)
    (by push_cast; nlinarith [hc]) (hN n hn)
  have h1 := floor_complement (((n + 1 : ℕ) : ℝ) * theta + c0)
    (((n + 1 : ℕ) : ℝ) * (1 - theta) + c1) ((n + 1 : ℕ) + k)
    (by push_cast; nlinarith [hc]) (hN (n + 1) (by omega))
  push_cast at h0 h1 ⊢
  omega

end BalancedMechanical

namespace BalancedMechanical

/-- A positive mechanical slope below one crosses every sufficiently
large integer level after any prescribed prefix. No irrationality needed. -/
lemma mechanical_crosses_level_after (theta c : ℝ) (ht0 : 0 < theta) (ht1 : theta < 1)
    (N : ℕ) (k : ℤ) (hlarge : (N : ℝ) * theta + c < (k : ℝ) + 1) :
    ∃ n : ℕ, N ≤ n ∧ ⌊(n : ℝ) * theta + c⌋ = k ∧
      ⌊((n + 1 : ℕ) : ℝ) * theta + c⌋ = k + 1 := by
  let P : ℕ → Prop := fun n => (k : ℝ) + 1 ≤ (n : ℝ) * theta + c
  have hex : ∃ n, P n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (((k : ℝ) + 1 - c) / theta)
    refine ⟨n, ?_⟩
    dsimp [P]
    have hh := (div_lt_iff₀ ht0).mp hn
    linarith
  let n := Nat.find hex
  have hn : P n := Nat.find_spec hex
  have hNn : N < n := by
    by_contra hnot
    have hsmall : (n : ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
    have := mul_le_mul_of_nonneg_right hsmall ht0.le
    dsimp [P] at hn
    linarith
  have hn0 : 0 < n := by omega
  have hprev : ¬ P (n - 1) := Nat.find_min hex (by omega)
  have hncast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast (show n - 1 + 1 = n by omega)
  dsimp [P] at hn hprev
  push_neg at hprev
  refine ⟨n - 1, by omega, ?_, ?_⟩
  · apply Int.floor_eq_iff.mpr
    constructor
    · push_cast
      nlinarith
    · push_cast
      exact hprev
  · rw [show n - 1 + 1 = n by omega]
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor
    · exact hn
    · nlinarith

lemma residues_translate_above (g : ℕ) (hg : 0 < g) (k : ℤ) (T : ℝ) :
    ∃ l : ℤ, T < (k + (g : ℤ) * l : ℤ) := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  obtain ⟨l, hl⟩ := exists_int_gt ((T - k) / (g : ℝ))
  refine ⟨l, ?_⟩
  have hh := (div_lt_iff₀ hgR).mp hl
  push_cast
  linarith

end BalancedMechanical

namespace BalancedMechanical

noncomputable def level (theta c : ℝ) (n : ℕ) : ℤ := ⌊(n : ℝ) * theta + c⌋
noncomputable def jump (theta c : ℝ) (n : ℕ) : ℤ := level theta c (n + 1) - level theta c n

def TailCode {A : Type*} (w : ℕ → A) (side : A → Bool)
    (gap : A → ℕ) (residue : A → ℤ) (theta c0 c1 : ℝ) (P : ℕ) : Prop :=
  ∀ a n, P ≤ n → (w n = a ↔
    if side a then jump theta c0 n = 1 ∧ (gap a : ℤ) ∣ level theta c0 n + residue a + 1
    else jump (1 - theta) c1 n = 1 ∧ (gap a : ℤ) ∣ level (1 - theta) c1 n + residue a + 1)

/-- The actual mechanical tail forces every residue class to have
exactly one letter, including negative parent indices. -/
lemma one_side_coset_partition {A : Type*} [Fintype A]
    (w : ℕ → A) (side : A → Bool) (gap : A → ℕ) (residue : A → ℤ)
    (theta c0 c1 : ℝ) (P C : ℕ) (ht0 : 0 < theta) (ht1 : theta < 1)
    (hg : ∀ a, 0 < gap a) (hcode : TailCode w side gap residue theta c0 c1 P)
    (hcomp : ∀ n, C ≤ n → jump theta c0 n + jump (1 - theta) c1 n = 1) :
    ∀ k : ℤ, ∃! a : A, side a = true ∧ (gap a : ℤ) ∣ k + residue a + 1 := by
  classical
  intro k
  let Q : ℕ := ∏ a : A, gap a
  have hQ : 0 < Q := Finset.prod_pos fun a _ => hg a
  let N := max P C
  obtain ⟨l, hl⟩ := residues_translate_above Q hQ k ((N : ℝ) * theta + c0)
  let k' : ℤ := k + (Q : ℤ) * l
  obtain ⟨n, hn, hlevel, hnext⟩ := mechanical_crosses_level_after theta c0 ht0 ht1 N k'
    (by dsimp [k']; linarith)
  have hPn : P ≤ n := (le_max_left P C).trans hn
  have hCn : C ≤ n := (le_max_right P C).trans hn
  have hstep : jump theta c0 n = 1 := by
    change ⌊((n + 1 : ℕ) : ℝ) * theta + c0⌋ - ⌊(n : ℝ) * theta + c0⌋ = 1
    rw [hlevel, hnext]
    ring
  have hother : jump (1 - theta) c1 n = 0 := by have := hcomp n hCn; omega
  have hshift (a : A) : (gap a : ℤ) ∣ (Q : ℤ) * l := by
    have hh : gap a ∣ Q := Finset.dvd_prod_of_mem (fun b => gap b) (Finset.mem_univ a)
    have hhZ : (gap a : ℤ) ∣ (Q : ℤ) := by exact_mod_cast hh
    exact dvd_mul_of_dvd_left hhZ l
  have htransport (a : A) :
      (gap a : ℤ) ∣ k' + residue a + 1 ↔ (gap a : ℤ) ∣ k + residue a + 1 := by
    constructor
    · intro hh
      have he : k' + residue a + 1 - (Q : ℤ) * l = k + residue a + 1 := by dsimp [k']; ring
      rw [← he]
      exact dvd_sub hh (hshift a)
    · intro hh
      have he : k + residue a + 1 + (Q : ℤ) * l = k' + residue a + 1 := by dsimp [k']; ring
      rw [← he]
      exact dvd_add hh (hshift a)
  have hactual := (hcode (w n) n hPn).mp rfl
  have hside : side (w n) = true := by
    cases hh : side (w n) with
    | false => simp [hh, hother] at hactual
    | true => rfl
  have hres : (gap (w n) : ℤ) ∣ k + residue (w n) + 1 := by
    have hh : (gap (w n) : ℤ) ∣ k' + residue (w n) + 1 := by
      have hhactual : jump theta c0 n = 1 ∧
          (gap (w n) : ℤ) ∣ level theta c0 n + residue (w n) + 1 := by
        simpa only [hside, ↓reduceIte] using hactual
      simpa only [level, hlevel] using hhactual.2
    exact (htransport _).mp hh
  refine ⟨w n, ⟨hside, hres⟩, fun b hb => ?_⟩
  have hb' : w n = b := (hcode b n hPn).mpr (by
    simp only [hb.1, Bool.true_eq, ↓reduceIte]
    exact ⟨hstep, by simpa only [level, hlevel] using (htransport b).mpr hb.2⟩)
  exact hb'.symm

lemma tailCode_complement {A : Type*} (w : ℕ → A) (side : A → Bool)
    (gap : A → ℕ) (residue : A → ℤ) (theta c0 c1 : ℝ) (P : ℕ)
    (hcode : TailCode w side gap residue theta c0 c1 P) :
    TailCode w (fun a => !(side a)) gap residue (1 - theta) c1 c0 P := by
  intro a n hn
  have hh := hcode a n hn
  cases he : side a <;> simpa [he, sub_sub_cancel] using hh

lemma zero_side_coset_partition {A : Type*} [Fintype A]
    (w : ℕ → A) (side : A → Bool) (gap : A → ℕ) (residue : A → ℤ)
    (theta c0 c1 : ℝ) (P C : ℕ) (ht0 : 0 < theta) (ht1 : theta < 1)
    (hg : ∀ a, 0 < gap a) (hcode : TailCode w side gap residue theta c0 c1 P)
    (hcomp : ∀ n, C ≤ n → jump theta c0 n + jump (1 - theta) c1 n = 1) :
    ∀ k : ℤ, ∃! a : A, side a = false ∧ (gap a : ℤ) ∣ k + residue a + 1 := by
  have hh := one_side_coset_partition w (fun a => !(side a)) gap residue
    (1 - theta) c1 c0 P C (by linarith) (by linarith) hg
    (tailCode_complement w side gap residue theta c0 c1 P hcode)
    (fun n hn => by simpa [sub_sub_cancel, add_comm] using hcomp n hn)
  simpa using hh

end BalancedMechanical

namespace BalancedMechanical

lemma letter_scaled_tail {A : Type*} [DecidableEq A]
    (w : ℕ → A) (a : A) (alpha x theta c : ℝ) (g : ℕ) (r : ℤ) (N : ℕ)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) (hg : 0 < g)
    (hfreq : (g : ℝ) * alpha = theta) (hphase : (g : ℝ) * x = c + r)
    (hind : ∀ n, N ≤ n → (if w n = a then (1 : ℤ) else 0) =
      ⌊((n + 1 : ℕ) : ℝ) * alpha + x⌋ - ⌊(n : ℝ) * alpha + x⌋) :
    ∀ n, N ≤ n → (w n = a ↔
      jump theta c n = 1 ∧ (g : ℤ) ∣ level theta c n + r + 1) := by
  have hscale (t : ℝ) : (g : ℝ) * (t * alpha + x) = t * theta + c + r := by
    calc
      _ = t * ((g : ℝ) * alpha) + (g : ℝ) * x := by ring
      _ = _ := by rw [hfreq, hphase]; ring
  intro n hn
  have hiff : w n = a ↔
      ⌊((n + 1 : ℕ) : ℝ) * alpha + x⌋ - ⌊(n : ℝ) * alpha + x⌋ = 1 := by
    rw [← hind n hn]
    split_ifs <;> simp_all
  have hstep := floor_step_zero_or_one theta ((n : ℝ) * theta + c) ht0 ht1
  have hnext : (n : ℝ) * theta + c + theta = ((n + 1 : ℕ) : ℝ) * theta + c := by push_cast; ring
  rw [hnext] at hstep
  exact hiff.trans (scaled_jump_iff g ((n : ℝ) * alpha + x)
    (((n + 1 : ℕ) : ℝ) * alpha + x) ((n : ℝ) * theta + c)
    (((n + 1 : ℕ) : ℝ) * theta + c) r hg (hscale _) (hscale _) hstep)

lemma tailCode_of_scaled_parameters {A : Type*} [Fintype A] [DecidableEq A]
    (w : ℕ → A) (freq phase : A → ℝ) (theta c0 c1 : ℝ)
    (ht0 : 0 < theta) (ht1 : theta < 1)
    (hphase : ∀ a, ∃ N : ℕ, ∀ n, N ≤ n →
      (if w n = a then (1 : ℤ) else 0) =
        ⌊((n + 1 : ℕ) : ℝ) * freq a + phase a⌋ - ⌊(n : ℝ) * freq a + phase a⌋)
    (hparams : ∀ a,
      (∃ g : ℕ, 0 < g ∧ (g : ℝ) * freq a = theta ∧ ∃ r : ℤ, (g : ℝ) * phase a = c0 + r) ∨
      (∃ g : ℕ, 0 < g ∧ (g : ℝ) * freq a = 1 - theta ∧ ∃ r : ℤ, (g : ℝ) * phase a = c1 + r)) :
    ∃ side : A → Bool, ∃ gap : A → ℕ, ∃ residue : A → ℤ, ∃ P : ℕ,
      (∀ a, 0 < gap a) ∧ TailCode w side gap residue theta c0 c1 P := by
  classical
  have hex (a : A) : ∃ s : Bool, ∃ g : ℕ, ∃ r : ℤ, ∃ N : ℕ, 0 < g ∧
      ∀ n, N ≤ n → (w n = a ↔ if s then
        jump theta c0 n = 1 ∧ (g : ℤ) ∣ level theta c0 n + r + 1
        else jump (1 - theta) c1 n = 1 ∧ (g : ℤ) ∣ level (1 - theta) c1 n + r + 1) := by
    obtain ⟨N, hN⟩ := hphase a
    rcases hparams a with ⟨g, hg, hf, r, hr⟩ | ⟨g, hg, hf, r, hr⟩
    · exact ⟨true, g, r, N, hg, letter_scaled_tail w a (freq a) (phase a) theta c0 g r N
        ht0.le ht1.le hg hf hr hN⟩
    · exact ⟨false, g, r, N, hg, letter_scaled_tail w a (freq a) (phase a) (1 - theta) c1 g r N
        (by linarith) (by linarith) hg hf hr hN⟩
  choose side gap residue N hg hN using hex
  let P := ∑ a : A, N a
  refine ⟨side, gap, residue, P, hg, fun a n hn => ?_⟩
  have hsmall : N a ≤ P := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  exact hN a n (hsmall.trans hn)

end BalancedMechanical

namespace BalancedMechanical

lemma codes_of_coset_partitions {A : Type*} (side : A → Bool)
    (gap : A → ℕ) (residue : A → ℤ)
    (h1 : ∀ k : ℤ, ∃! a : A, side a = true ∧ (gap a : ℤ) ∣ k + residue a + 1)
    (h0 : ∀ k : ℤ, ∃! a : A, side a = false ∧ (gap a : ℤ) ∣ k + residue a + 1) :
    ∃ one zero : ℤ → A,
      (∀ a k, one k = a ↔ side a = true ∧ (gap a : ℤ) ∣ k + residue a + 1) ∧
      (∀ a k, zero k = a ↔ side a = false ∧ (gap a : ℤ) ∣ k + residue a + 1) := by
  classical
  choose one hone huniq1 using h1
  choose zero hzero huniq0 using h0
  refine ⟨one, zero, fun a k => ?_, fun a k => ?_⟩
  · constructor
    · intro h; simpa only [h] using hone k
    · intro h; exact (huniq1 k a h).symm
  · constructor
    · intro h; simpa only [h] using hzero k
    · intro h; exact (huniq0 k a h).symm

lemma word_of_tailCode {A : Type*} (w : ℕ → A) (side : A → Bool)
    (gap : A → ℕ) (residue : A → ℤ) (theta c0 c1 : ℝ) (P C : ℕ)
    (ht0 : 0 < theta) (ht1 : theta < 1)
    (hcode : TailCode w side gap residue theta c0 c1 P)
    (hcomp : ∀ n, C ≤ n → jump theta c0 n + jump (1 - theta) c1 n = 1)
    (one zero : ℤ → A)
    (h1 : ∀ a k, one k = a ↔ side a = true ∧ (gap a : ℤ) ∣ k + residue a + 1)
    (h0 : ∀ a k, zero k = a ↔ side a = false ∧ (gap a : ℤ) ∣ k + residue a + 1) :
    ∀ n, max P C ≤ n →
      w n = if jump theta c0 n = 1 then one (level theta c0 n) else zero (level (1 - theta) c1 n) := by
  intro n hn
  have hPn : P ≤ n := (le_max_left P C).trans hn
  have hCn : C ≤ n := (le_max_right P C).trans hn
  have hactual := (hcode (w n) n hPn).mp rfl
  have hsteps : jump theta c0 n = 0 ∨ jump theta c0 n = 1 := by
    change ⌊((n + 1 : ℕ) : ℝ) * theta + c0⌋ - ⌊(n : ℝ) * theta + c0⌋ = 0 ∨
      ⌊((n + 1 : ℕ) : ℝ) * theta + c0⌋ - ⌊(n : ℝ) * theta + c0⌋ = 1
    rw [show ((n + 1 : ℕ) : ℝ) * theta + c0 = (n : ℝ) * theta + c0 + theta by push_cast; ring]
    exact floor_step_zero_or_one theta ((n : ℝ) * theta + c0) ht0.le ht1.le
  by_cases hJ : jump theta c0 n = 1
  · rw [if_pos hJ]
    apply Eq.symm
    apply (h1 _ _).mpr
    have hother : jump (1 - theta) c1 n = 0 := by have := hcomp n hCn; omega
    cases hs : side (w n) with
    | false => simp [hs, hother] at hactual
    | true =>
      have ha : jump theta c0 n = 1 ∧ (gap (w n) : ℤ) ∣ level theta c0 n + residue (w n) + 1 := by
        simpa [hs] using hactual
      exact ⟨rfl, ha.2⟩
  · rw [if_neg hJ]
    apply Eq.symm
    apply (h0 _ _).mpr
    have hother : jump (1 - theta) c1 n = 1 := by have := hcomp n hCn; omega
    cases hs : side (w n) with
    | false =>
      have ha : jump (1 - theta) c1 n = 1 ∧ (gap (w n) : ℤ) ∣ level (1 - theta) c1 n + residue (w n) + 1 := by
        simpa [hs] using hactual
      exact ⟨rfl, ha.2⟩
    | true => simp [hs, hJ] at hactual

lemma exact_coset_coloring_of_tailCode {A : Type*} [Fintype A]
    (w : ℕ → A) (side : A → Bool) (gap : A → ℕ) (residue : A → ℤ)
    (theta c0 c1 : ℝ) (P : ℕ) (ht0 : 0 < theta) (ht1 : theta < 1)
    (hi : Irrational theta) (k : ℤ) (hc : c0 + c1 = k)
    (hg : ∀ a, 0 < gap a) (hcode : TailCode w side gap residue theta c0 c1 P) :
    ∃ one zero : ℤ → A, ∃ N : ℕ,
      (∀ a j, one j = a ↔ side a = true ∧ (gap a : ℤ) ∣ j + residue a + 1) ∧
      (∀ a j, zero j = a ↔ side a = false ∧ (gap a : ℤ) ∣ j + residue a + 1) ∧
      ∀ n, N ≤ n → w n =
        if jump theta c0 n = 1 then one (level theta c0 n)
        else zero (level (1 - theta) c1 n) := by
  obtain ⟨C, hC⟩ := complementary_jumps_eventually theta c0 c1 k hi hc
  change ∀ n, C ≤ n → jump theta c0 n + jump (1 - theta) c1 n = 1 at hC
  obtain ⟨one, zero, h1, h0⟩ := codes_of_coset_partitions side gap residue
    (one_side_coset_partition w side gap residue theta c0 c1 P C ht0 ht1 hg hcode hC)
    (zero_side_coset_partition w side gap residue theta c0 c1 P C ht0 ht1 hg hcode hC)
  exact ⟨one, zero, max P C, h1, h0,
    word_of_tailCode w side gap residue theta c0 c1 P C ht0 ht1 hcode hC one zero h1 h0⟩

end BalancedMechanical

namespace BalancedMechanical

lemma side_code_period_alternative {A : Type*} [Fintype A]
    (side : A → Bool) (gap : A → ℕ) (residue : A → ℤ) (which : Bool)
    (code : ℤ → A) (hg : ∀ a, 0 < gap a)
    (hspec : ∀ a j, code j = a ↔ side a = which ∧ (gap a : ℤ) ∣ j + residue a + 1) :
    ∃ d P : ℕ, d = Fintype.card {a : A // side a = which} ∧
      1 ≤ d ∧ 0 < P ∧ Function.Periodic code (P : ℤ) ∧
      (P = 2 ^ (d - 1) ∨ 4 * P ≤ 3 * 2 ^ (d - 1)) := by
  classical
  let B := {a : A // side a = which}
  let codeB : ℤ → B := fun j => ⟨code j, ((hspec (code j) j).mp rfl).1⟩
  let d := Fintype.card B
  let e : B ≃ Fin d := Fintype.equivFin B
  let codeF : ℤ → Fin d := fun j => e (codeB j)
  let g : Fin d → ℕ := fun i => gap (e.symm i)
  let r : Fin d → ℤ := fun i => -residue (e.symm i) - 1
  have hB (a : B) (j : ℤ) : codeB j = a ↔ j ≡ -residue a - 1 [ZMOD gap a] := by
    rw [Subtype.ext_iff]
    change code j = a.val ↔ _
    rw [hspec]
    simp only [a.property, true_and, Int.modEq_iff_dvd]
    rw [show -residue a - 1 - j = -(j + residue a + 1) by ring, Int.dvd_neg]
  have hF : BalancedCoset.CosetCode codeF g r := by
    intro i j
    change e (codeB j) = i ↔ j ≡ -residue (e.symm i) - 1 [ZMOD gap (e.symm i)]
    rw [e.apply_eq_iff_eq_symm_apply]
    exact hB (e.symm i) j
  have hd : 1 ≤ d := by
    have : Nonempty B := ⟨codeB 0⟩
    exact Fintype.card_pos_iff.mpr this
  have hgF : ∀ i, 0 < g i := fun i => hg (e.symm i)
  let P := Finset.univ.lcm g
  have hP : 0 < P := Nat.pos_of_ne_zero ((Finset.lcm_ne_zero_iff (s := Finset.univ) (f := g)).mpr (fun i _ => (hgF i).ne'))
  have hperF : Function.Periodic codeF (P : ℤ) := BalancedCoset.code_periodic codeF g r hgF hF
  have hper : Function.Periodic code (P : ℤ) := by
    intro j
    have hh : codeB (j + (P : ℤ)) = codeB j := e.injective (hperF j)
    exact congrArg Subtype.val hh
  exact ⟨d, P, rfl, hd, hP, hper,
    BalancedCoset.period_maximum_or_gap_nonempty codeF g r hd hgF hF⟩

lemma side_card_sum {A : Type*} [Fintype A] (side : A → Bool) :
    Fintype.card {a : A // side a = false} + Fintype.card {a : A // side a = true} =
      Fintype.card A := by
  classical
  have he : Fintype.card {a : A // side a = false} = Fintype.card {a : A // ¬ side a = true} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun a => by cases side a <;> simp))
  rw [he, Fintype.card_subtype_compl]
  have hh := Fintype.card_subtype_le (fun a : A => side a = true)
  omega

end BalancedMechanical

namespace BalancedMechanical

lemma supported_tailCode_of_scaled_parameters {A : Type*} [Fintype A] [DecidableEq A]
    (w : ℕ → A) (freq phase : A → ℝ) (theta c0 c1 : ℝ) (s : ℕ)
    (wS : ℕ → {a : A // 0 < freq a})
    (hval : ∀ n, (wS n).val = w (s + n))
    (ht0 : 0 < theta) (ht1 : theta < 1)
    (hphase : ∀ a, 0 < freq a → ∃ N : ℕ, ∀ n, N ≤ n →
      (if w n = a then (1 : ℤ) else 0) =
        ⌊((n + 1 : ℕ) : ℝ) * freq a + phase a⌋ - ⌊(n : ℝ) * freq a + phase a⌋)
    (hparams : ∀ a, 0 < freq a →
      (∃ g : ℕ, 0 < g ∧ (g : ℝ) * freq a = theta ∧ ∃ r : ℤ, (g : ℝ) * phase a = c0 + r) ∨
      (∃ g : ℕ, 0 < g ∧ (g : ℝ) * freq a = 1 - theta ∧ ∃ r : ℤ, (g : ℝ) * phase a = c1 + r)) :
    ∃ side : {a : A // 0 < freq a} → Bool,
    ∃ gap : {a : A // 0 < freq a} → ℕ,
    ∃ residue : {a : A // 0 < freq a} → ℤ, ∃ P : ℕ,
      (∀ a, 0 < gap a) ∧ TailCode wS side gap residue theta
        ((s : ℝ) * theta + c0) ((s : ℝ) * (1 - theta) + c1) P := by
  classical
  let f : {a : A // 0 < freq a} → ℝ := fun a => freq a
  let ph : {a : A // 0 < freq a} → ℝ := fun a => (s : ℝ) * freq a + phase a
  apply tailCode_of_scaled_parameters wS f ph theta
    ((s : ℝ) * theta + c0) ((s : ℝ) * (1 - theta) + c1) ht0 ht1
  · intro a
    obtain ⟨N, hN⟩ := hphase a a.property
    refine ⟨N, fun n hn => ?_⟩
    have hh := hN (s + n) (by omega)
    have he : wS n = a ↔ w (s + n) = a.val := by rw [Subtype.ext_iff, hval]
    simp only [he]
    have he0 : (n : ℝ) * f a + ph a = ((s + n : ℕ) : ℝ) * freq a + phase a := by
      dsimp [f, ph]; push_cast; ring
    have he1 : ((n + 1 : ℕ) : ℝ) * f a + ph a = ((s + n + 1 : ℕ) : ℝ) * freq a + phase a := by
      dsimp [f, ph]; push_cast; ring
    rw [he0, he1]
    exact hh
  · intro a
    rcases hparams a a.property with ⟨g, hg, hf, r, hr⟩ | ⟨g, hg, hf, r, hr⟩
    · refine Or.inl ⟨g, hg, hf, r, ?_⟩
      dsimp [ph]
      calc
        _ = (s : ℝ) * ((g : ℝ) * freq a) + (g : ℝ) * phase a := by ring
        _ = _ := by rw [hf, hr]; ring
    · refine Or.inr ⟨g, hg, hf, r, ?_⟩
      dsimp [ph]
      calc
        _ = (s : ℝ) * ((g : ℝ) * freq a) + (g : ℝ) * phase a := by ring
        _ = _ := by rw [hf, hr]; ring

end BalancedMechanical

namespace BalancedReturn

lemma color_shift {A : Type*} (theta x : ℝ) (zero one : ℤ → A) (s n : ℕ) :
    color theta x zero one (s + n) =
      color theta (x + (s : ℝ) * theta) (fun j => zero (j + s)) one n := by
  have hprefix (m : ℕ) : prefixOnes theta x (s + m) =
      prefixOnes theta (x + (s : ℝ) * theta) m := by
    unfold prefixOnes
    congr 1
    push_cast
    ring
  have hstep : step theta x (s + n) = step theta (x + (s : ℝ) * theta) n := by
    unfold step
    rw [Nat.add_assoc, hprefix, hprefix]
  unfold color
  rw [hstep, hprefix]
  split_ifs
  · rfl
  · congr 1
    push_cast
    ring

lemma color_of_complementary_parent_code {A : Type*} (w : ℕ → A)
    (theta c0 c1 : ℝ) (one zero : ℤ → A) (N : ℕ) (k : ℤ)
    (hi : Irrational theta) (hc : c0 + c1 = k)
    (hword : ∀ n, N ≤ n → w n =
      if BalancedMechanical.jump theta c0 n = 1 then one (BalancedMechanical.level theta c0 n)
      else zero (BalancedMechanical.level (1 - theta) c1 n)) :
    ∃ M : ℕ, ∀ n, M ≤ n →
      w n = color theta c0 (fun j => zero (j + k - 1)) one n := by
  obtain ⟨B, hB⟩ := BalancedMechanical.irrational_affine_eventually_nonintegral theta c0 hi
  refine ⟨max N B, fun n hn => ?_⟩
  have hN : N ≤ n := (le_max_left N B).trans hn
  have hBn : B ≤ n := (le_max_right N B).trans hn
  have hlevel := BalancedMechanical.floor_complement ((n : ℝ) * theta + c0)
    ((n : ℝ) * (1 - theta) + c1) ((n : ℤ) + k)
    (by push_cast; nlinarith [hc]) (hB n hBn)
  change BalancedMechanical.level theta c0 n + BalancedMechanical.level (1 - theta) c1 n = (n : ℤ) + k - 1 at hlevel
  have hprefix (m : ℕ) : prefixOnes theta c0 m = BalancedMechanical.level theta c0 m := by
    simp only [prefixOnes, BalancedMechanical.level, add_comm]
  have hstep : step theta c0 n = BalancedMechanical.jump theta c0 n := by
    unfold step BalancedMechanical.jump
    rw [hprefix, hprefix]
  rw [hword n hN]
  unfold color
  rw [hstep, hprefix]
  split_ifs
  · rfl
  · congr 1
    omega

end BalancedReturn

namespace BalancedReturn

lemma color_map {A B : Type*} (f : A → B) (theta x : ℝ) (zero one : ℤ → A) (n : ℕ) :
    f (color theta x zero one n) = color theta x (fun j => f (zero j)) (fun j => f (one j)) n := by
  unfold color
  split_ifs <;> rfl

/-- Unconditional reconstruction, with both ACTUAL code periods bounded
by the number of letters in their disjoint classes. This is supporting
infrastructure, not the sharp asymptotic root. -/
lemma finite_exponent_periodic_color_tail {A : Type*} [Fintype A] [DecidableEq A]
    (w : ℕ → A) (hw : BalancedFrequency.OneBalanced w)
    (hfin : asymptoticExponent w ≠ ⊤) :
    ∃ s : ℕ, ∃ theta x : ℝ, ∃ zero one : ℤ → A, ∃ d0 d1 P Q : ℕ,
      0 < theta ∧ theta < 1 ∧ Irrational theta ∧
      1 ≤ d0 ∧ 1 ≤ d1 ∧ d0 + d1 ≤ Fintype.card A ∧
      0 < P ∧ 0 < Q ∧ Function.Periodic zero (P : ℤ) ∧ Function.Periodic one (Q : ℤ) ∧
      (P = 2 ^ (d0 - 1) ∨ 4 * P ≤ 3 * 2 ^ (d0 - 1)) ∧
      (Q = 2 ^ (d1 - 1) ∨ 4 * Q ≤ 3 * 2 ^ (d1 - 1)) ∧
      ∀ n : ℕ, w (s + n) = color theta x zero one n := by
  classical
  obtain ⟨freq, phase, theta, c0, c1, hIcc, hb, hsum, ht0, ht1, hi, ⟨k, hk⟩,
    ⟨s, hs⟩, hphase, hparams⟩ := finite_exponent_mechanical_period_phase_data w hw hfin
  let S := {a : A // 0 < freq a}
  let wS : ℕ → S := fun n => ⟨w (s + n), hs (s + n) (by omega)⟩
  obtain ⟨side, gap, residue, R, hg, hcode⟩ :=
    BalancedMechanical.supported_tailCode_of_scaled_parameters w freq phase theta c0 c1 s wS
      (fun _ => rfl) ht0 ht1 hphase hparams
  let x0 := (s : ℝ) * theta + c0
  let x1 := (s : ℝ) * (1 - theta) + c1
  have hx : x0 + x1 = ((s : ℤ) + k : ℤ) := by dsimp [x0, x1]; push_cast; nlinarith [hk]
  obtain ⟨one, zero, N, h1, h0, hword⟩ := BalancedMechanical.exact_coset_coloring_of_tailCode
    wS side gap residue theta x0 x1 R ht0 ht1 hi ((s : ℤ) + k) hx hg hcode
  obtain ⟨d1, Q, hd1eq, hd1, hQ, hper1, hgap1⟩ :=
    BalancedMechanical.side_code_period_alternative side gap residue true one hg h1
  obtain ⟨d0, P, hd0eq, hd0, hP, hper0, hgap0⟩ :=
    BalancedMechanical.side_code_period_alternative side gap residue false zero hg h0
  obtain ⟨M, hM⟩ := color_of_complementary_parent_code wS theta x0 x1 one zero N
    ((s : ℤ) + k) hi hx hword
  let zero0 : ℤ → S := fun j => zero (j + ((s : ℤ) + k) - 1)
  let zeroA : ℤ → A := fun j => (zero0 (j + (M : ℤ))).val
  let oneA : ℤ → A := fun j => (one j).val
  have hperZ : Function.Periodic zeroA (P : ℤ) := by
    intro j
    apply congrArg Subtype.val
    change zero (j + (P : ℤ) + M + ((s : ℤ) + k) - 1) =
      zero (j + M + ((s : ℤ) + k) - 1)
    rw [show j + (P : ℤ) + M + ((s : ℤ) + k) - 1 =
      (j + M + ((s : ℤ) + k) - 1) + P by ring]
    exact hper0 _
  have hperO : Function.Periodic oneA (Q : ℤ) := fun j => congrArg Subtype.val (hper1 j)
  have hcards : d0 + d1 ≤ Fintype.card A := by
    have hh := BalancedMechanical.side_card_sum side
    rw [← hd0eq, ← hd1eq] at hh
    rw [hh]
    exact Fintype.card_subtype_le (fun a : A => 0 < freq a)
  refine ⟨s + M, theta, x0 + (M : ℝ) * theta, zeroA, oneA,
    d0, d1, P, Q, ht0, ht1, hi, hd0, hd1, hcards, hP, hQ, hperZ, hperO, hgap0, hgap1, ?_⟩
  intro n
  have hh := congrArg Subtype.val (hM (M + n) (by omega))
  change (wS (M + n)).val = (color theta x0 zero0 one (M + n)).val at hh
  rw [color_shift] at hh
  have hmap := color_map (fun a : S => a.val) theta (x0 + (M : ℝ) * theta)
    (fun j => zero0 (j + (M : ℤ))) one n
  rw [hmap] at hh
  simpa only [wS, zeroA, oneA, Nat.add_assoc] using hh

end BalancedReturn

/-! Own finite orbit-gap argument. No external gap theorem or continued
fraction classification is assumed here. Exact rational controls in
../gap_bridge/finite_controls.json are discovery evidence only. -/
namespace BalancedSharpGap

lemma unimodular_decomposition (u v p q h m : ℤ) (hdet : u * q - p * v = 1) :
    ∃ A B : ℤ, h = A * u + B * v ∧ m = A * p + B * q := by
  refine ⟨q * h - v * m, u * m - p * h, ?_, ?_⟩
  · calc
      h = h * (u * q - p * v) := by rw [hdet]; ring
      _ = _ := by ring
  · calc
      m = m * (u * q - p * v) := by rw [hdet]; ring
      _ = _ := by ring

lemma no_point_in_gap_strip (alpha : ℝ) (u v p q h m : ℤ)
    (hu : 0 < u) (hv : 0 < v) (hdet : u * q - p * v = 1)
    (he : 0 < (u : ℝ) * alpha - p) (hf : 0 < (q : ℝ) - (v : ℝ) * alpha)
    (hlo : -u < h) (hhi : h < v)
    (helo : -((u : ℝ) * alpha - p + ((q : ℝ) - (v : ℝ) * alpha)) < (h : ℝ) * alpha - m)
    (hehi : (h : ℝ) * alpha - m < 0) : False := by
  obtain ⟨A, B, hH, hM⟩ := unimodular_decomposition u v p q h m hdet
  let e := (u : ℝ) * alpha - p
  let f := (q : ℝ) - (v : ℝ) * alpha
  have hHR : (h : ℝ) = (A : ℝ) * u + (B : ℝ) * v := by exact_mod_cast hH
  have hMR : (m : ℝ) = (A : ℝ) * p + (B : ℝ) * q := by exact_mod_cast hM
  have herr : (h : ℝ) * alpha - m = (A : ℝ) * e - (B : ℝ) * f := by
    dsimp [e, f]
    rw [hHR, hMR]
    ring
  change 0 < e at he
  change 0 < f at hf
  change -(e + f) < (h : ℝ) * alpha - m at helo
  by_cases hA : 0 ≤ A
  · by_cases hB : 1 ≤ B
    · have hAu : 0 ≤ A * u := mul_nonneg hA hu.le
      have hBv : v ≤ B * v := by nlinarith [mul_nonneg (show 0 ≤ B - 1 by omega) hv.le]
      omega
    · have hAR : (0 : ℝ) ≤ A := by exact_mod_cast hA
      have hBR : (B : ℝ) ≤ 0 := by exact_mod_cast (show B ≤ 0 by omega)
      have hAe := mul_nonneg hAR he.le
      have hBf := mul_nonpos_of_nonpos_of_nonneg hBR hf.le
      linarith
  · have hAm : A ≤ -1 := by omega
    by_cases hB : 1 ≤ B
    · have hAR : (A : ℝ) ≤ -1 := by exact_mod_cast hAm
      have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB
      have hAe := mul_le_mul_of_nonneg_right hAR he.le
      have hBf := mul_le_mul_of_nonneg_right hBR hf.le
      linarith
    · have hB0 : B ≤ 0 := by omega
      have hAu : A * u ≤ -u := by nlinarith [mul_nonpos_of_nonpos_of_nonneg (show A + 1 ≤ 0 by omega) hu.le]
      have hBv : B * v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB0 hv.le
      omega

/-- For the orbit segment indexed from0 through u+v-2, an oriented
unimodular pair leaves a gap of width e+f. The endpoint indexing matters. -/
lemma finite_orbit_gap (alpha : ℝ) (u v p q : ℤ)
    (hu : 0 < u) (hv : 0 < v) (hdet : u * q - p * v = 1)
    (he : 0 < (u : ℝ) * alpha - p) (hf : 0 < (q : ℝ) - (v : ℝ) * alpha)
    (h : ℤ) (hlo : -u < h) (hhi : h < v) :
    Int.fract ((h : ℝ) * alpha) ≤
      1 - ((u : ℝ) * alpha - p + ((q : ℝ) - (v : ℝ) * alpha)) := by
  by_contra hnot
  have hh : 1 - ((u : ℝ) * alpha - p + ((q : ℝ) - (v : ℝ) * alpha)) <
      Int.fract ((h : ℝ) * alpha) := lt_of_not_ge hnot
  let m := ⌊(h : ℝ) * alpha⌋ + 1
  have herror : (h : ℝ) * alpha - (m : ℝ) = Int.fract ((h : ℝ) * alpha) - 1 := by
    change (h : ℝ) * alpha - ((⌊(h : ℝ) * alpha⌋ + 1 : ℤ) : ℝ) =
      ((h : ℝ) * alpha - (⌊(h : ℝ) * alpha⌋ : ℝ)) - 1
    push_cast
    ring
  exact no_point_in_gap_strip alpha u v p q h m hu hv hdet he hf hlo hhi
    (by rw [herror]; linarith) (by rw [herror]; linarith [Int.fract_lt_one ((h : ℝ) * alpha)])

end BalancedSharpGap

namespace BalancedSharpGap

lemma floor_stable_of_gap_bounds (z eta delta W : ℝ)
    (hfract : Int.fract z ≤ 1 - W)
    (he0 : 0 < eta) (he1 : eta < W)
    (hed0 : 0 < eta + delta) (hed1 : eta + delta < W) :
    ⌊z + eta + delta⌋ = ⌊z + eta⌋ := by
  have h0 : ⌊Int.fract z + eta⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨by linarith [Int.fract_nonneg z], by linarith⟩
  have h1 : ⌊Int.fract z + eta + delta⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨by linarith [Int.fract_nonneg z], by linarith⟩
  have hz := Int.fract_add_floor z
  rw [show z + eta + delta = (Int.fract z + eta + delta) + (⌊z⌋ : ℝ) by linarith,
    show z + eta = (Int.fract z + eta) + (⌊z⌋ : ℝ) by linarith,
    Int.floor_add_intCast, Int.floor_add_intCast, h0, h1]

lemma gap_overlap_interval (W delta : ℝ) (hW : 0 < W) (hd : |delta| < W) :
    max 0 (-delta) < min W (W - delta) := by
  have hh := abs_lt.mp hd
  apply max_lt
  · exact lt_min hW (by linarith)
  · exact lt_min (by linarith) (by linarith)

/-- A strict shift smaller than the unimodular orbit gap leaves a
NONEMPTY OPEN interval of intercepts stable at every required floor. -/
lemma open_interval_floor_stable (alpha : ℝ) (U V : ℕ) (p q : ℤ)
    (hu : 0 < U) (hv : 0 < V) (hdet : (U : ℤ) * q - p * (V : ℤ) = 1)
    (he : 0 < (U : ℝ) * alpha - p) (hf : 0 < (q : ℝ) - (V : ℝ) * alpha)
    (delta : ℝ)
    (hd : |delta| < (U : ℝ) * alpha - p + ((q : ℝ) - (V : ℝ) * alpha)) :
    ∃ a b : ℝ, a < b ∧ ∀ z : ℝ, z ∈ Set.Ioo a b → ∀ j : ℕ, j ≤ U + V - 2 →
      ⌊z + (j : ℝ) * alpha + delta⌋ = ⌊z + (j : ℝ) * alpha⌋ := by
  let W := (U : ℝ) * alpha - p + ((q : ℝ) - (V : ℝ) * alpha)
  let lo := max 0 (-delta)
  let hi := min W (W - delta)
  let base := -((U : ℝ) - 1) * alpha
  have hW : 0 < W := by dsimp [W]; linarith
  have hlohi : lo < hi := gap_overlap_interval W delta hW hd
  refine ⟨base + lo, base + hi, by linarith, fun z hz j hj => ?_⟩
  let eta := z - base
  have heta0 : 0 < eta := by have := le_max_left (0 : ℝ) (-delta); dsimp [eta] at *; linarith [hz.1]
  have heta1 : eta < W := by have := min_le_left W (W - delta); dsimp [eta] at *; linarith [hz.2]
  have hetad0 : 0 < eta + delta := by have := le_max_right (0 : ℝ) (-delta); dsimp [eta] at *; linarith [hz.1]
  have hetad1 : eta + delta < W := by have := min_le_right W (W - delta); dsimp [eta] at *; linarith [hz.2]
  let h : ℤ := (j : ℤ) - U + 1
  have hlow : -(U : ℤ) < h := by dsimp [h]; omega
  have hhigh : h < V := by dsimp [h]; omega
  have hfrac := finite_orbit_gap alpha U V p q (by exact_mod_cast hu) (by exact_mod_cast hv)
    hdet he hf h hlow hhigh
  have hh := floor_stable_of_gap_bounds ((h : ℝ) * alpha) eta delta W
    hfrac heta0 heta1 hetad0 hetad1
  have heq : (h : ℝ) * alpha + eta = z + (j : ℝ) * alpha := by
    dsimp [h, eta, base]
    push_cast
    ring
  simpa only [heq] using hh

end BalancedSharpGap

namespace BalancedReturn

/-- Sharp finite return bridge from a unimodular orbit gap. The factor
length uses exactly U+V-2 stable comparisons; no return-word theorem is
assumed. Returns can be placed beyond any specified prefix. -/
lemma exists_period_of_basis_gap {A : Type*} (theta x : ℝ) (hi : Irrational theta)
    (zero one : ℤ → A) (q0 : ℕ) (p0 : ℤ) (hq0 : 0 < q0)
    (hzero : Function.Periodic zero ((q0 : ℤ) - p0)) (hone : Function.Periodic one p0)
    (U V : ℕ) (p q : ℤ) (hu : 0 < U) (hv : 0 < V)
    (hdet : (U : ℤ) * q - p * (V : ℤ) = 1)
    (he : 0 < (U : ℝ) * theta - p) (hf : 0 < (q : ℝ) - (V : ℝ) * theta)
    (hsmall : |(q0 : ℝ) * theta - p0| <
      (U : ℝ) * theta - p + ((q : ℝ) - (V : ℝ) * theta)) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ PeriodOn (color theta x zero one) n (q0 + (U + V - 2)) q0 := by
  let delta := (q0 : ℝ) * theta - p0
  obtain ⟨a, b, hab, hstable⟩ := BalancedSharpGap.open_interval_floor_stable theta U V p q
    hu hv hdet he hf delta hsmall
  let epsilon := (b - a) / 2
  have heps : 0 < epsilon := by dsimp [epsilon]; linarith
  obtain ⟨n, hn, k, hk⟩ := BalancedKronecker.irrational_mod_approx_after
    theta ((a + b) / 2 - x) epsilon hi heps N
  let z := x + (n : ℝ) * theta - k
  have hz : z ∈ Set.Ioo a b := by
    have hh := abs_lt.mp hk
    dsimp [z, epsilon] at *
    constructor <;> linarith
  have hfloor (j : ℕ) (hj : j ≤ U + V - 2) :
      ⌊x + ((n + j : ℕ) : ℝ) * theta + delta⌋ = ⌊x + ((n + j : ℕ) : ℝ) * theta⌋ := by
    have hh := hstable z hz j hj
    rw [show x + ((n + j : ℕ) : ℝ) * theta + delta =
        (z + (j : ℝ) * theta + delta) + (k : ℝ) by dsimp [z]; push_cast; ring,
      show x + ((n + j : ℕ) : ℝ) * theta =
        (z + (j : ℝ) * theta) + (k : ℝ) by dsimp [z]; push_cast; ring,
      Int.floor_add_intCast, Int.floor_add_intCast, hh]
  refine ⟨n, hn, hq0, fun j hj => ?_⟩
  have hjL : j < U + V - 2 := by omega
  have hh := color_shift_of_two_floor_stable theta x zero one q0 (n + j) p0 hzero hone
    (hfloor j (by omega)) (by simpa only [Nat.add_assoc] using hfloor (j + 1) (by omega))
  simpa only [show q0 + (n + j) = n + j + q0 by omega] using hh.symm

end BalancedReturn

namespace BalancedReturn

lemma exists_period_of_opposite_basis {A : Type*} (theta x : ℝ) (hi : Irrational theta)
    (zero one : ℤ → A) (q0 : ℕ) (p0 : ℤ) (hq0 : 0 < q0)
    (hzero : Function.Periodic zero ((q0 : ℤ) - p0)) (hone : Function.Periodic one p0)
    (U V : ℕ) (p q : ℤ) (hu : 0 < U) (hv : 0 < V)
    (hdet : (U : ℤ) * q - p * (V : ℤ) = 1 ∨ (U : ℤ) * q - p * (V : ℤ) = -1)
    (hopp : ((U : ℝ) * theta - p) * ((V : ℝ) * theta - q) < 0)
    (hsmall : |(q0 : ℝ) * theta - p0| <
      |(U : ℝ) * theta - p| + |(V : ℝ) * theta - q|) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ PeriodOn (color theta x zero one) n (q0 + (U + V - 2)) q0 := by
  have huR : (0 : ℝ) < U := by exact_mod_cast hu
  have hvR : (0 : ℝ) < V := by exact_mod_cast hv
  have hdR : (U : ℝ) * q - (p : ℝ) * V = 1 ∨ (U : ℝ) * q - (p : ℝ) * V = -1 := by exact_mod_cast hdet
  by_cases he : 0 < (U : ℝ) * theta - p
  · have hf : (V : ℝ) * theta - q < 0 := by
      rcases mul_neg_iff.mp hopp with hh | hh
      · exact hh.2
      · linarith [hh.1]
    have hD : (U : ℝ) * q - (p : ℝ) * V = 1 := by
      rcases hdR with hh | hh
      · exact hh
      · have h1 := mul_pos hvR he
        have h2 := mul_neg_of_pos_of_neg huR hf
        nlinarith
    have hDZ : (U : ℤ) * q - p * (V : ℤ) = 1 := by exact_mod_cast hD
    apply exists_period_of_basis_gap theta x hi zero one q0 p0 hq0 hzero hone U V p q hu hv hDZ he
      (by linarith) (by rw [abs_of_pos he, abs_of_neg hf] at hsmall; linarith) N
  · have hf : 0 < (V : ℝ) * theta - q := by
      rcases mul_neg_iff.mp hopp with hh | hh
      · linarith [hh.1]
      · exact hh.2
    have he' : (U : ℝ) * theta - p < 0 := by
      rcases mul_neg_iff.mp hopp with hh | hh
      · linarith [hh.1]
      · exact hh.1
    have hD : (U : ℝ) * q - (p : ℝ) * V = -1 := by
      rcases hdR with hh | hh
      · have h1 := mul_neg_of_pos_of_neg hvR he'
        have h2 := mul_pos huR hf
        nlinarith
      · exact hh
    have hDZ : (V : ℤ) * p - q * (U : ℤ) = 1 := by
      have hh : (U : ℤ) * q - p * (V : ℤ) = -1 := by exact_mod_cast hD
      nlinarith
    have hh := exists_period_of_basis_gap theta x hi zero one q0 p0 hq0 hzero hone
      V U q p hv hu hDZ hf (by linarith)
      (by rw [abs_of_neg he', abs_of_pos hf] at hsmall; linarith) N
    simpa only [Nat.add_comm V U] using hh

end BalancedReturn

namespace BalancedReturn

/-- Own sharp lower-return formula at an ACTUAL continued-fraction
phase, derived from the finite orbit gap rather than a word theorem. -/
lemma exists_period_of_cf_gap {A : Type*} (theta x : ℝ) (hi : Irrational theta)
    (zero one : ℤ → A) (q0 : ℕ) (p0 : ℤ) (hq0 : 0 < q0)
    (hzero : Function.Periodic zero ((q0 : ℤ) - p0)) (hone : Function.Periodic one p0)
    (n m : ℕ) (hn : 1 ≤ n) (hm : m ≤ BalancedCF.digit theta n)
    (hsmall : |(q0 : ℝ) * theta - p0| <
      (BalancedCF.tail theta (n + 1) - (m : ℝ) + 1) *
        |((BalancedCF.conv theta n).q : ℝ) * theta - (BalancedCF.conv theta n).p|) (N : ℕ) :
    ∃ j : ℕ, N ≤ j ∧ PeriodOn (color theta x zero one) j
      (q0 + ((BalancedCF.conv theta n).qp + (m + 1) * (BalancedCF.conv theta n).q - 2)) q0 := by
  let c := BalancedCF.conv theta n
  let U : ℕ := c.q
  let V : ℕ := c.qp + m * c.q
  let p : ℤ := c.p
  let q : ℤ := c.pp + (m : ℤ) * c.p
  let E : ℝ := (U : ℝ) * theta - p
  let T : ℝ := BalancedCF.tail theta (n + 1) - m
  have hU : 0 < U := BalancedCF.conv_q_pos theta hi n
  have hprev : 0 < c.qp := by
    cases n with
    | zero => omega
    | succ n => exact BalancedCF.conv_q_pos theta hi n
  have hV : 0 < V := by dsimp [V]; omega
  have hT : 0 < T := by
    have hh := BalancedCF.digit_lt_tail theta hi n
    have hmR : (m : ℝ) ≤ BalancedCF.digit theta n := by exact_mod_cast hm
    dsimp [T]
    linarith
  have hEnz : E ≠ 0 := by
    have hh := BalancedCF.conv_error_times_denominator theta hi n
    intro hz
    change E * _ = (-1 : ℝ) ^ n at hh
    rw [hz, zero_mul] at hh
    exact (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0)) hh.symm
  have hF : (V : ℝ) * theta - q = -T * E := by
    have hh := BalancedCF.conv_value_identity theta hi n
    dsimp [V, q, T, E, U, p, c]
    push_cast
    nlinarith [hh]
  have hdet : (U : ℤ) * q - p * (V : ℤ) = 1 ∨ (U : ℤ) * q - p * (V : ℤ) = -1 := by
    have hh := BalancedCF.conv_determinant theta n
    have heq : (U : ℤ) * q - p * (V : ℤ) = -((-1 : ℤ) ^ (n + 1)) := by
      dsimp [U, V, p, q, c]
      push_cast
      linear_combination -hh
    rw [heq]
    rcases neg_one_pow_eq_or ℤ (n + 1) with hp | hp
    · right; norm_num [hp]
    · left; norm_num [hp]
  have hopp : ((U : ℝ) * theta - p) * ((V : ℝ) * theta - q) < 0 := by
    rw [hF]
    change E * (-T * E) < 0
    have hh := mul_pos hT (sq_pos_of_ne_zero hEnz)
    nlinarith
  have hwidth : |(U : ℝ) * theta - p| + |(V : ℝ) * theta - q| =
      (BalancedCF.tail theta (n + 1) - (m : ℝ) + 1) *
        |((BalancedCF.conv theta n).q : ℝ) * theta - (BalancedCF.conv theta n).p| := by
    rw [hF, abs_mul, abs_neg, abs_of_pos hT]
    change |E| + T * |E| = (T + 1) * |E|
    ring
  obtain ⟨j, hj, hper⟩ := exists_period_of_opposite_basis theta x hi zero one q0 p0 hq0 hzero hone
    U V p q hU hV hdet hopp (by rw [hwidth]; exact hsmall) N
  refine ⟨j, hj, ?_⟩
  have hlen : U + V = c.qp + (m + 1) * c.q := by dsimp [U, V]; ring
  simpa only [hlen] using hper

end BalancedReturn

namespace BalancedReturn

/-- The existing lattice obstruction now applies to ACTUAL arbitrary
balanced competitors. This is a necessary condition, not root equality. -/
lemma small_balanced_word_forces_maximal_golden_tail {A : Type*} [Fintype A] [DecidableEq A]
    (delta : ℕ) (hdelta : 1 ≤ delta) (hcard : Fintype.card A ≤ 2 * delta)
    (w : ℕ → A) (hw : BalancedFrequency.OneBalanced w)
    (hE : asymptoticExponent w <
      ENNReal.ofReal (1 + ((8 : ℝ) / 3) / ((2 : ℝ) ^ (delta - 1)) ^ 2)) :
    ∃ s : ℕ, ∃ theta x : ℝ, ∃ zero one : ℤ → A, ∃ d e : ℕ,
      0 < theta ∧ theta < 1 ∧ Irrational theta ∧ 1 ≤ d ∧ 1 ≤ e ∧ d + e = 2 * delta ∧
      Function.Periodic zero ((2 : ℕ) ^ (d - 1) : ℤ) ∧
      Function.Periodic one ((2 : ℕ) ^ (e - 1) : ℤ) ∧
      BalancedCF.GoldenEquivalent (transformedSlope ((2 : ℕ) ^ (d - 1)) ((2 : ℕ) ^ (e - 1)) theta) ∧
      (∀ n : ℕ, w (s + n) = color theta x zero one n) ∧
      asymptoticExponent (color theta x zero one) ≤ asymptoticExponent w := by
  have hfin : asymptoticExponent w ≠ ⊤ := ne_of_lt (hE.trans_le le_top)
  obtain ⟨s, theta, x, zero, one, d, e, P, Q, ht0, ht1, hi, hd, he, hde,
    hP, hQ, hperP, hperQ, hgapP, hgapQ, hword⟩ := finite_exponent_periodic_color_tail w hw hfin
  have htail : (fun n => w (s + n)) = color theta x zero one := funext hword
  have hle := asymptoticExponent_shift_le w s
  rw [htail] at hle
  have hmax := small_colored_forces_maximal_periods P Q d e delta hP hQ hd he hdelta
    (hde.trans hcard) hgapP hgapQ theta x hi ht1 zero one hperP hperQ (hle.trans_lt hE)
  rw [hmax.1] at hperP
  rw [hmax.2.1] at hperQ
  refine ⟨s, theta, x, zero, one, d, e, ht0, ht1, hi, hd, he, hmax.2.2.1,
    hperP, hperQ, ?_, hword, hle⟩
  simpa only [hmax.1, hmax.2.1, Nat.cast_pow, Nat.cast_ofNat] using hmax.2.2.2

end BalancedReturn

/-! Own Lean implementation of classical tail-equivalence ingredients.
Framework reference: Paloma Bengoechea, arXiv1301.5944v2(2015),
https://arxiv.org/html/1301.5944v2 ; primary PREPRINT, refereed publication
not verified. No proof text/code from that paper copied. The target is
the different root2211.11877, not Serret's theorem itself. -/
namespace BalancedCF

lemma tail_add (beta : ℝ) (n m : ℕ) : tail beta (n + m) = tail (tail beta n) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (Int.fract (tail beta (n + m)))⁻¹ = (Int.fract (tail (tail beta n) m))⁻¹
    rw [ih]

def TailEquivalent (x y : ℝ) : Prop := ∃ n m : ℕ, tail x n = tail y m

lemma TailEquivalent.refl (x : ℝ) : TailEquivalent x x := ⟨0, 0, rfl⟩
lemma TailEquivalent.symm {x y : ℝ} (h : TailEquivalent x y) : TailEquivalent y x := by
  obtain ⟨n, m, hh⟩ := h
  exact ⟨m, n, hh.symm⟩

lemma TailEquivalent.trans {x y z : ℝ} (hxy : TailEquivalent x y) (hyz : TailEquivalent y z) :
    TailEquivalent x z := by
  obtain ⟨n, m, hnm⟩ := hxy
  obtain ⟨k, l, hkl⟩ := hyz
  refine ⟨n + k, l + m, ?_⟩
  calc
    tail x (n + k) = tail (tail x n) k := tail_add x n k
    _ = tail y (m + k) := by rw [hnm, tail_add]
    _ = tail y (k + m) := by rw [Nat.add_comm m k]
    _ = tail (tail y k) m := tail_add y k m
    _ = tail z (l + m) := by rw [hkl, tail_add]

lemma tailEquivalent_tail (x : ℝ) (n : ℕ) : TailEquivalent x (tail x n) := ⟨n, 0, rfl⟩

lemma tailEquivalent_add_int (x : ℝ) (z : ℤ) : TailEquivalent x (x + z) := by
  refine ⟨1, 1, ?_⟩
  simp only [tail, Int.fract_add_intCast]

lemma tailEquivalent_inv_of_pos (x : ℝ) (hx : 0 < x) : TailEquivalent x x⁻¹ := by
  by_cases hx1 : x = 1
  · simp only [hx1, inv_one]
    exact TailEquivalent.refl 1
  by_cases hgt : 1 < x
  · have h0 : 0 < x⁻¹ := inv_pos.mpr hx
    have h1 : x⁻¹ < 1 := (inv_lt_one₀ hx).mpr hgt
    have hf : Int.fract x⁻¹ = x⁻¹ := Int.fract_eq_self.mpr ⟨h0.le, h1⟩
    refine ⟨0, 1, ?_⟩
    simp only [tail, hf, inv_inv]
  · have hlt : x < 1 := lt_of_le_of_ne (le_of_not_gt hgt) hx1
    have hf : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx.le, hlt⟩
    refine ⟨1, 0, ?_⟩
    simp only [tail, hf]

lemma tailEquivalent_one_sub {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1) :
    TailEquivalent f (1 - f) := by
  let t := f⁻¹
  have ht : 1 < t := (one_lt_inv₀ hf0).mpr hf1
  have ht0 : 0 < t - 1 := by linarith
  have hft : TailEquivalent f t := tailEquivalent_inv_of_pos f hf0
  have htminus : TailEquivalent t (t - 1) := by
    simpa only [Int.cast_neg, Int.cast_one, sub_eq_add_neg] using tailEquivalent_add_int t (-1)
  have hminv : TailEquivalent (t - 1) (t - 1)⁻¹ := tailEquivalent_inv_of_pos (t - 1) ht0
  have hplus : TailEquivalent (t - 1)⁻¹ ((t - 1)⁻¹ + 1) := by
    simpa only [Int.cast_one] using tailEquivalent_add_int (t - 1)⁻¹ 1
  have hlast : (t - 1)⁻¹ + 1 = (1 - f)⁻¹ := by
    dsimp [t]
    have hf : f ≠ 0 := hf0.ne'
    have hfm : 1 - f ≠ 0 := by linarith
    field_simp
    <;> ring
  rw [hlast] at hplus
  exact (((hft.trans htminus).trans hminv).trans hplus).trans
    (tailEquivalent_inv_of_pos (1 - f) (by linarith)).symm

lemma tailEquivalent_neg (x : ℝ) (hi : Irrational x) : TailEquivalent x (-x) := by
  have hf0 : 0 < Int.fract x := Int.fract_pos.mpr (hi.ne_int _)
  have hf1 : Int.fract x < 1 := Int.fract_lt_one x
  have hx : TailEquivalent x (Int.fract x) := by
    change TailEquivalent x (x - (⌊x⌋ : ℝ))
    simpa only [Int.cast_neg, sub_eq_add_neg] using tailEquivalent_add_int x (-⌊x⌋)
  have hneg : TailEquivalent (-x) (1 - Int.fract x) := by
    have hh := tailEquivalent_add_int (-x) (-⌊-x⌋)
    have hfneg := Int.fract_neg hf0.ne'
    have he : -x + ((-⌊-x⌋ : ℤ) : ℝ) = Int.fract (-x) := by
      change -x + ((-⌊-x⌋ : ℤ) : ℝ) = -x - (⌊-x⌋ : ℝ)
      push_cast; ring
    rw [he] at hh
    simpa only [hfneg] using hh
  exact (hx.trans (tailEquivalent_one_sub hf0 hf1)).trans hneg.symm

lemma tailEquivalent_inv (x : ℝ) (hi : Irrational x) : TailEquivalent x x⁻¹ := by
  rcases lt_or_gt_of_ne hi.ne_zero with hx | hx
  · have hneg := tailEquivalent_neg x hi
    have hpos := tailEquivalent_inv_of_pos (-x) (by linarith)
    have hend := tailEquivalent_neg ((-x)⁻¹) hi.neg.inv
    have hh := (hneg.trans hpos).trans hend
    simpa only [inv_neg, neg_neg] using hh
  · exact tailEquivalent_inv_of_pos x hx

end BalancedCF

namespace BalancedCF

lemma irrational_linear_ne_zero (x : ℝ) (hi : Irrational x) (a b : ℤ)
    (hab : a ≠ 0 ∨ b ≠ 0) : (a : ℝ) * x + b ≠ 0 := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
    simpa only [ha, Int.cast_zero, zero_mul, zero_add, Int.cast_ne_zero] using hb
  · exact ((hi.intCast_mul ha).add_intCast b).ne_zero

lemma mobius_denominator_ne_zero (x : ℝ) (hi : Irrational x) (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) : (c : ℝ) * x + d ≠ 0 := by
  apply irrational_linear_ne_zero x hi c d
  by_contra hnot
  push_neg at hnot
  rcases hnot with ⟨hc, hd⟩
  rcases hdet with hh | hh <;> simp [hc, hd] at hh

lemma mobius_irrational (x : ℝ) (hi : Irrational x) (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    Irrational (((a : ℝ) * x + b) / ((c : ℝ) * x + d)) := by
  have hden := mobius_denominator_ne_zero x hi a b c d hdet
  rintro ⟨r, hr⟩
  have hline : (((a : ℚ) - r * c : ℚ) : ℝ) * x + (((b : ℚ) - r * d : ℚ) : ℝ) = 0 := by
    have hh := (div_eq_iff hden).mp hr.symm
    push_cast
    nlinarith
  have hcoef : (a : ℚ) - r * c = 0 := by
    by_contra hh
    exact ((hi.ratCast_mul hh).add_ratCast ((b : ℚ) - r * d)).ne_zero hline
  have hconst : (b : ℚ) - r * d = 0 := by
    rw [hcoef, Rat.cast_zero, zero_mul, zero_add] at hline
    exact_mod_cast hline
  have hzero : (a : ℚ) * d - b * c = 0 := by
    linear_combination (d : ℚ) * hcoef - (c : ℚ) * hconst
  have hzeroZ : a * d - b * c = 0 := by exact_mod_cast hzero
  rcases hdet with hh | hh <;> omega

lemma mobius_tailEquivalent (x : ℝ) (hi : Irrational x) (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    TailEquivalent x (((a : ℝ) * x + b) / ((c : ℝ) * x + d)) := by
  have hmain : ∀ N : ℕ, ∀ a b c d : ℤ, c.natAbs = N →
      (a * d - b * c = 1 ∨ a * d - b * c = -1) →
      TailEquivalent x (((a : ℝ) * x + b) / ((c : ℝ) * x + d)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro a b c d hcN hd
      by_cases hc : c = 0
      · have hprod : IsUnit (a * d) := Int.isUnit_iff.mpr (by simpa only [hc, mul_zero, sub_zero] using hd)
        have haU : IsUnit a := (IsUnit.mul_iff.mp hprod).1
        have hdU : IsUnit d := (IsUnit.mul_iff.mp hprod).2
        rcases Int.isUnit_iff.mp haU with ha | ha <;> rcases Int.isUnit_iff.mp hdU with hdd | hdd
        · subst a; subst d
          simpa [hc] using tailEquivalent_add_int x b
        · subst a; subst d
          have hh := (tailEquivalent_neg x hi).trans (tailEquivalent_add_int (-x) (-b))
          convert hh using 1 <;> simp only [hc, Int.cast_zero, zero_mul, zero_add, Int.cast_neg, Int.cast_one, one_mul, div_neg, div_one] <;> ring
        · subst a; subst d
          simpa [hc] using (tailEquivalent_neg x hi).trans (tailEquivalent_add_int (-x) b)
        · subst a; subst d
          have hh := tailEquivalent_add_int x (-b)
          convert hh using 1 <;> simp only [hc, Int.cast_zero, zero_mul, zero_add, Int.cast_neg, Int.cast_one, neg_mul, one_mul, div_neg, div_one] <;> ring
      · let t : ℤ := a / c
        let r : ℤ := a % c
        let s : ℤ := b - t * d
        have hsplit : a = r + c * t := Int.emod_add_mul_ediv a c |>.symm
        have hr0 : 0 ≤ r := Int.emod_nonneg a hc
        have hrsmall : r.natAbs < N := by
          have hh := Int.emod_lt a hc
          have hhZ : (r.natAbs : ℤ) < (N : ℤ) := by
            rw [Int.natAbs_of_nonneg hr0, ← hcN]
            exact hh
          exact_mod_cast hhZ
        have hnewdet : c * s - d * r = 1 ∨ c * s - d * r = -1 := by
          have he : c * s - d * r = -(a * d - b * c) := by dsimp [s]; linear_combination d * hsplit
          rw [he]
          rcases hd with hd | hd <;> simp [hd]
        have hrec := ih r.natAbs hrsmall c d r s rfl hnewdet
        let y : ℝ := ((c : ℝ) * x + d) / ((r : ℝ) * x + s)
        have hy : Irrational y := mobius_irrational x hi c d r s hnewdet
        have hinv := tailEquivalent_inv y hy
        have hadd := tailEquivalent_add_int y⁻¹ t
        have heq : y⁻¹ + (t : ℝ) = ((a : ℝ) * x + b) / ((c : ℝ) * x + d) := by
          have hden := mobius_denominator_ne_zero x hi a b c d hd
          have hden2 := mobius_denominator_ne_zero x hi c d r s hnewdet
          dsimp [y, s]
          have hsplitR : (a : ℝ) = (r : ℝ) + (c : ℝ) * t := by exact_mod_cast hsplit
          push_cast
          rw [inv_div]
          apply (eq_div_iff hden).mpr
          rw [add_mul, div_mul_cancel₀ _ hden]
          linear_combination -x * hsplitR
        rw [← heq]
        exact (hrec.trans hinv).trans hadd
  exact hmain c.natAbs a b c d rfl hdet

end BalancedCF

namespace BalancedCF

lemma integer_affine_coefficients (x : ℝ) (hi : Irrational x) (a b k : ℤ)
    (h : (a : ℝ) + (b : ℝ) * x = k) : a = k ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hnot
    have hh := ((hi.intCast_mul hnot).add_intCast (a - k)).ne_zero
    apply hh
    push_cast
    linarith
  refine ⟨?_, hb⟩
  rw [hb, Int.cast_zero, zero_mul, add_zero] at h
  exact_mod_cast h
end BalancedCF

namespace BalancedFib

/-- A homothety between ACTUAL full rank-two integer lattices forces a
unimodular relation, not merely two one-way generator inclusions. -/
lemma frequency_homothety_mobius (theta alpha S : ℝ) (hi : Irrational alpha) (hS0 : S ≠ 0)
    (hsets : ∀ z : ℝ, z ∈ frequencyLattice theta ↔ S * z ∈ frequencyLattice alpha) :
    ∃ a b c d : ℤ, (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
      (c : ℝ) * alpha + d ≠ 0 ∧
      theta = ((a : ℝ) * alpha + b) / ((c : ℝ) * alpha + d) := by
  have h1 : (1 : ℝ) ∈ frequencyLattice theta := ⟨1, 0, by simp⟩
  have ht : theta ∈ frequencyLattice theta := ⟨0, 1, by simp⟩
  obtain ⟨a, b, hS⟩ := (hsets 1).mp h1
  obtain ⟨c, d, hSt⟩ := (hsets theta).mp ht
  simp only [mul_one] at hS
  have hr1 : (1 / S : ℝ) ∈ frequencyLattice theta := by
    apply (hsets (1 / S)).mpr
    rw [mul_one_div_cancel hS0]
    exact ⟨1, 0, by simp⟩
  have hra : alpha / S ∈ frequencyLattice theta := by
    apply (hsets (alpha / S)).mpr
    rw [mul_div_cancel₀ alpha hS0]
    exact ⟨0, 1, by simp⟩
  obtain ⟨e, f, hef⟩ := hr1
  obtain ⟨g, h, hgh⟩ := hra
  have hecol : (e : ℝ) * S + (f : ℝ) * (S * theta) = 1 := by
    calc
      _ = S * ((e : ℝ) + (f : ℝ) * theta) := by ring
      _ = S * (1 / S) := by rw [← hef]
      _ = 1 := mul_one_div_cancel hS0
  have hgcol : (g : ℝ) * S + (h : ℝ) * (S * theta) = alpha := by
    calc
      _ = S * ((g : ℝ) + (h : ℝ) * theta) := by ring
      _ = S * (alpha / S) := by rw [← hgh]
      _ = alpha := mul_div_cancel₀ alpha hS0
  have hfirst : (((e * a + f * c : ℤ) : ℝ)) +
      (((e * b + f * d : ℤ) : ℝ)) * alpha = 1 := by
    push_cast
    linear_combination hecol - (e : ℝ) * hS - (f : ℝ) * hSt
  have hsecond : (((g * a + h * c : ℤ) : ℝ)) +
      (((g * b + h * d - 1 : ℤ) : ℝ)) * alpha = 0 := by
    push_cast
    linear_combination hgcol - (g : ℝ) * hS - (h : ℝ) * hSt
  have hc1 := BalancedCF.integer_affine_coefficients alpha hi (e * a + f * c) (e * b + f * d) 1 (by simpa only [Int.cast_one] using hfirst)
  have hc2 := BalancedCF.integer_affine_coefficients alpha hi (g * a + h * c) (g * b + h * d - 1) 0 (by simpa only [Int.cast_zero] using hsecond)
  have h22 : g * b + h * d = 1 := by omega
  have hdet1 : (a * d - b * c) * (e * h - f * g) = 1 := by
    calc
      _ = (e * a + f * c) * (g * b + h * d) - (e * b + f * d) * (g * a + h * c) := by ring
      _ = 1 := by rw [hc1.1, hc1.2, hc2.1, h22]; ring
  have hdet := Int.eq_one_or_neg_one_of_mul_eq_one hdet1
  refine ⟨d, c, b, a, ?_, ?_, ?_⟩
  · simpa only [mul_comm d a, mul_comm c b] using hdet
  · have hh : (b : ℝ) * alpha + a = S := by linarith [hS]
    rwa [hh]
  · have hden : (b : ℝ) * alpha + a ≠ 0 := by
      have hh : (b : ℝ) * alpha + a = S := by linarith [hS]
      rwa [hh]
    apply (eq_div_iff hden).mpr
    linear_combination hSt - theta * hS

lemma frequency_homothety_tailEquivalent (theta alpha S : ℝ) (hi : Irrational alpha) (hS0 : S ≠ 0)
    (hsets : ∀ z : ℝ, z ∈ frequencyLattice theta ↔ S * z ∈ frequencyLattice alpha) :
    BalancedCF.TailEquivalent theta alpha := by
  obtain ⟨a, b, c, d, hdet, _, htheta⟩ := frequency_homothety_mobius theta alpha S hi hS0 hsets
  rw [htheta]
  exact (BalancedCF.mobius_tailEquivalent alpha hi a b c d hdet).symm

end BalancedFib

/-! Classical reduced-quadratic ingredient, independently implemented.
Mathematical framework: Frits Beukers, Elementary Number Theory, Fall2013
lecture notes, Theorems8.2.2–8.2.3,
https://webspace.science.uu.nl/~beuke106/getaltheorie/getalscript.pdf .
Author's lecture notes, NOT a refereed paper. No external Lean copied;
this is not the balanced-word root and is not a submitted target. -/
namespace BalancedCF

structure ReducedSurd (S : ℝ) (D : ℤ) where
  P : ℤ
  Q : ℤ
  Q_pos : 0 < Q
  divides : Q ∣ D - P ^ 2
  one_lt : 1 < (S + (P : ℝ)) / Q
  conj_low : -1 < ((P : ℝ) - S) / Q
  conj_high : ((P : ℝ) - S) / Q < 0

namespace ReducedSurd
variable {S : ℝ} {D : ℤ}

noncomputable def value (v : ReducedSurd S D) : ℝ := (S + (v.P : ℝ)) / v.Q
noncomputable def conjugate (v : ReducedSurd S D) : ℝ := ((v.P : ℝ) - S) / v.Q

lemma ext {a b : ReducedSurd S D} (hP : a.P = b.P) (hQ : a.Q = b.Q) : a = b := by
  cases a
  cases b
  cases hP
  cases hQ
  rfl

lemma bounds (v : ReducedSurd S D) :
    0 < (v.P : ℝ) ∧ (v.P : ℝ) < S ∧ (v.Q : ℝ) < 2 * S := by
  have hQ : (0 : ℝ) < v.Q := by exact_mod_cast v.Q_pos
  have h1 := (one_lt_div hQ).mp v.one_lt
  have h2 := (lt_div_iff₀ hQ).mp v.conj_low
  have h3 := (div_lt_iff₀ hQ).mp v.conj_high
  constructor
  · linarith
  constructor <;> linarith

lemma value_irrational (v : ReducedSurd S D) (hi : Irrational S) : Irrational v.value := by
  exact (hi.add_intCast v.P).div_intCast v.Q_pos.ne'

lemma value_injective (hi : Irrational S) : Function.Injective (value (S := S) (D := D)) := by
  intro a b hab
  have haQ : (a.Q : ℝ) ≠ 0 := by exact_mod_cast a.Q_pos.ne'
  have hbQ : (b.Q : ℝ) ≠ 0 := by exact_mod_cast b.Q_pos.ne'
  have hc := (div_eq_div_iff haQ hbQ).mp hab
  have hlinear : (((b.Q - a.Q : ℤ) : ℝ)) * S + (((a.P * b.Q - b.P * a.Q : ℤ) : ℝ)) = 0 := by
    push_cast
    nlinarith
  have hQ : b.Q = a.Q := by
    by_contra hh
    have hn : b.Q - a.Q ≠ 0 := sub_ne_zero.mpr hh
    exact irrational_linear_ne_zero S hi (b.Q - a.Q) (a.P * b.Q - b.P * a.Q) (Or.inl hn) hlinear
  have hP : a.P = b.P := by
    have hprod : (a.P : ℝ) * a.Q = (b.P : ℝ) * a.Q := by
      have hQR : (b.Q : ℝ) = a.Q := by exact_mod_cast hQ
      rw [hQR] at hc
      nlinarith
    have hh : (a.P : ℝ) = b.P := (mul_left_inj' haQ).mp hprod
    exact_mod_cast hh
  exact ext hP hQ.symm

instance finite : Finite (ReducedSurd S D) := by
  let enc : ReducedSurd S D → Set.Icc (0 : ℤ) ⌈S⌉ × Set.Icc (1 : ℤ) ⌈2 * S⌉ := fun v =>
    (⟨v.P, ⟨by exact_mod_cast (bounds v).1.le,
      (by exact_mod_cast ((bounds v).2.1.le.trans (Int.le_ceil S)))⟩⟩,
     ⟨v.Q, ⟨(by have := v.Q_pos; omega), (by exact_mod_cast ((bounds v).2.2.le.trans (Int.le_ceil (2 * S))))⟩⟩)
  apply Finite.of_injective enc
  intro a b hab
  apply ext
  · exact congrArg (fun z => z.1.val) hab
  · exact congrArg (fun z => z.2.val) hab

end ReducedSurd
end BalancedCF

namespace BalancedCF.ReducedSurd
variable {S : ℝ} {D : ℤ}

lemma exists_successor (v : ReducedSurd S D) (hS : 0 < S) (hi : Irrational S)
    (hSQ : S ^ 2 = (D : ℝ)) :
    ∃ w : ReducedSurd S D,
      w.value = (Int.fract v.value)⁻¹ ∧
      w.conjugate = (v.conjugate - (⌊v.value⌋ : ℝ))⁻¹ := by
  let a : ℤ := ⌊v.value⌋
  let P : ℤ := a * v.Q - v.P
  have hQ : (0 : ℝ) < v.Q := by exact_mod_cast v.Q_pos
  have ha : 1 ≤ a := Int.le_floor.mpr (by simpa only [Int.cast_one, value] using v.one_lt.le)
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hax : (a : ℝ) < v.value :=
    lt_of_le_of_ne (Int.floor_le _) ((value_irrational v hi).ne_int a).symm
  have hPP : (P : ℝ) = (a : ℝ) * v.Q - v.P := by simp only [P, Int.cast_sub, Int.cast_mul]
  have hPlo : -S < (P : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right haR hQ.le
    have hh := (bounds v).2.1
    linarith
  have hPhi : (P : ℝ) < S := by
    have hh := (lt_div_iff₀ hQ).mp hax
    linarith
  have hdiv : v.Q ∣ D - P ^ 2 := by
    have heq : D - P ^ 2 = (D - v.P ^ 2) + v.Q * (2 * a * v.P - a ^ 2 * v.Q) := by dsimp [P]; ring
    rw [heq]
    exact dvd_add v.divides (dvd_mul_right _ _)
  obtain ⟨Q, hQQ⟩ := hdiv
  have hQQR : (D : ℝ) - (P : ℝ) ^ 2 = (v.Q : ℝ) * Q := by exact_mod_cast hQQ
  have hnum : 0 < D - P ^ 2 := by
    have hh : (0 : ℝ) < (D : ℝ) - (P : ℝ) ^ 2 := by
      nlinarith [mul_pos (by linarith : 0 < S - (P : ℝ)) (by linarith : 0 < S + (P : ℝ))]
    exact_mod_cast hh
  have hQpos : 0 < Q := by nlinarith [v.Q_pos]
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hxfrac : v.value - (a : ℝ) = (S - P) / v.Q := by
    dsimp [value]
    apply (eq_div_iff hQ.ne').mpr
    rw [sub_mul, div_mul_cancel₀ _ hQ.ne']
    linarith
  have hy : (S + (P : ℝ)) / Q = (Int.fract v.value)⁻¹ := by
    change (S + (P : ℝ)) / Q = (v.value - (a : ℝ))⁻¹
    rw [hxfrac, inv_div]
    apply (div_eq_div_iff hQR.ne' (by linarith : S - (P : ℝ) ≠ 0)).mpr
    nlinarith
  have hcfrac : v.conjugate - (a : ℝ) = -((S + (P : ℝ)) / v.Q) := by
    dsimp [conjugate]
    apply (eq_neg_iff_add_eq_zero).mpr
    field_simp [hQ.ne']
    nlinarith
  have hyc : ((P : ℝ) - S) / Q = (v.conjugate - (a : ℝ))⁻¹ := by
    rw [hcfrac, inv_neg, inv_div, ← neg_div]
    apply (div_eq_div_iff hQR.ne' (by linarith : S + (P : ℝ) ≠ 0)).mpr
    nlinarith
  have hf0 : 0 < Int.fract v.value := Int.fract_pos.mpr ((value_irrational v hi).ne_int _)
  have hy1 : 1 < (S + (P : ℝ)) / Q := by
    rw [hy]
    exact (one_lt_inv₀ hf0).mpr (Int.fract_lt_one _)
  have hcneg : v.conjugate - (a : ℝ) < 0 := by have := v.conj_high; change v.conjugate < 0 at this; linarith
  have hclt : v.conjugate - (a : ℝ) < -1 := by have := v.conj_high; change v.conjugate < 0 at this; linarith
  have hyc0 : ((P : ℝ) - S) / Q < 0 := by rw [hyc]; exact inv_lt_zero'.mpr hcneg
  have hyc1 : -1 < ((P : ℝ) - S) / Q := by
    rw [hyc]
    have hh := (lt_one_div_of_neg (by norm_num : (-1 : ℝ) < 0) hcneg).mpr (by simpa using hclt)
    simpa only [one_div] using hh
  have hnewdiv : Q ∣ D - P ^ 2 := by refine ⟨v.Q, ?_⟩; nlinarith [hQQ]
  let w : ReducedSurd S D := ⟨P, Q, hQpos, hnewdiv, hy1, hyc1, hyc0⟩
  exact ⟨w, hy, hyc⟩

noncomputable def successor (v : ReducedSurd S D) (hS : 0 < S) (hi : Irrational S)
    (hSQ : S ^ 2 = (D : ℝ)) : ReducedSurd S D := Classical.choose (exists_successor v hS hi hSQ)

lemma successor_value (v : ReducedSurd S D) (hS : 0 < S) (hi : Irrational S)
    (hSQ : S ^ 2 = (D : ℝ)) : (successor v hS hi hSQ).value = (Int.fract v.value)⁻¹ :=
  (Classical.choose_spec (exists_successor v hS hi hSQ)).1

lemma successor_conjugate (v : ReducedSurd S D) (hS : 0 < S) (hi : Irrational S)
    (hSQ : S ^ 2 = (D : ℝ)) :
    (successor v hS hi hSQ).conjugate = (v.conjugate - (⌊v.value⌋ : ℝ))⁻¹ :=
  (Classical.choose_spec (exists_successor v hS hi hSQ)).2

end BalancedCF.ReducedSurd

namespace BalancedCF.ReducedSurd
variable {S : ℝ} {D : ℤ}

lemma predecessor_digit (v : ReducedSurd S D) (hS : 0 < S) (hi : Irrational S)
    (hSQ : S ^ 2 = (D : ℝ)) :
    ⌊-((successor v hS hi hSQ).conjugate)⁻¹⌋ = ⌊v.value⌋ := by
  rw [successor_conjugate, inv_inv]
  apply Int.floor_eq_iff.mpr
  have hlo : -1 < v.conjugate := v.conj_low
  have hhi : v.conjugate < 0 := v.conj_high
  constructor <;> push_cast <;> linarith

lemma successor_injective (hS : 0 < S) (hi : Irrational S) (hSQ : S ^ 2 = (D : ℝ)) :
    Function.Injective (fun v : ReducedSurd S D => successor v hS hi hSQ) := by
  intro a b hab
  change successor a hS hi hSQ = successor b hS hi hSQ at hab
  have hfloor : ⌊a.value⌋ = ⌊b.value⌋ := by
    rw [← predecessor_digit a hS hi hSQ, ← predecessor_digit b hS hi hSQ, hab]
  have hfrac := congrArg value hab
  rw [successor_value, successor_value] at hfrac
  have hf : Int.fract a.value = Int.fract b.value := inv_injective hfrac
  apply value_injective hi
  have ha := Int.floor_add_fract a.value
  have hb := Int.floor_add_fract b.value
  rw [hfloor, hf] at ha
  linarith

lemma iterate_value (v : ReducedSurd S D) (hS : 0 < S) (hi : Irrational S)
    (hSQ : S ^ 2 = (D : ℝ)) (n : ℕ) :
    ((fun v : ReducedSurd S D => successor v hS hi hSQ)^[n] v).value = tail v.value n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', successor_value, ih]
    rfl

lemma purely_periodic (v : ReducedSurd S D) (hS : 0 < S) (hi : Irrational S)
    (hSQ : S ^ 2 = (D : ℝ)) :
    ∃ n : ℕ, 0 < n ∧ tail v.value n = v.value := by
  obtain ⟨n, hn, hp⟩ := (successor_injective hS hi hSQ).mem_periodicPts v
  have hh := iterate_value v hS hi hSQ n
  change (fun v : ReducedSurd S D => successor v hS hi hSQ)^[n] v = v at hp
  rw [hp] at hh
  exact ⟨n, hn, hh.symm⟩

end BalancedCF.ReducedSurd

namespace BalancedCF

lemma cofinal_periodic_tail (x : ℝ) (hperiod : ∃ t : ℕ, 0 < t ∧ tail x t = x) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ tail x n = x := by
  obtain ⟨t, ht, htx⟩ := hperiod
  have hh : ∀ k : ℕ, tail x (t * k) = x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ, tail_add, ih, htx]
  intro N
  refine ⟨t * N, by nlinarith, hh N⟩

lemma TailEquivalent.cofinal_hit {x y : ℝ} (h : TailEquivalent x y)
    (hy : ∃ t : ℕ, 0 < t ∧ tail y t = y) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ tail x n = y := by
  obtain ⟨a, b, hab⟩ := h
  intro N
  obtain ⟨k, hk, hky⟩ := cofinal_periodic_tail y hy (N + b)
  refine ⟨a + (k - b), by omega, ?_⟩
  rw [tail_add, hab, ← tail_add, show b + (k - b) = k by omega, hky]

lemma TailEquivalent.cofinal_digit_ge {x y : ℝ} (h : TailEquivalent x y)
    (hy : ∃ t : ℕ, 0 < t ∧ tail y t = y) (K : ℕ) (hK : (K : ℝ) ≤ y) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ K ≤ digit x n := by
  intro N
  obtain ⟨k, hk, hky⟩ := h.cofinal_hit hy (N + 1)
  refine ⟨k - 1, by omega, ?_⟩
  unfold digit
  rw [show k - 1 + 1 = k by omega, hky]
  exact Nat.le_floor hK

end BalancedCF

namespace BalancedCF.ReducedSurd

lemma symmetric_initial (S : ℝ) (D q : ℤ) (hi : Irrational S) (hq : 0 < q)
    (hdiv : q ∣ D) (hlarge : 1 < S / (q : ℝ)) :
    ∃ v : ReducedSurd S D, v.value = (⌊S / (q : ℝ)⌋ : ℝ) + S / (q : ℝ) := by
  let M := ⌊S / (q : ℝ)⌋
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hMr : (M : ℝ) ≤ S / (q : ℝ) := Int.floor_le _
  have hMlt : (M : ℝ) < S / (q : ℝ) :=
    lt_of_le_of_ne hMr ((hi.div_intCast hq.ne').ne_int M).symm
  have hM0 : 0 ≤ M := Int.floor_nonneg.mpr (by linarith)
  have hM0R : (0 : ℝ) ≤ M := by exact_mod_cast hM0
  have heval : (S + ((q * M : ℤ) : ℝ)) / (q : ℝ) = (M : ℝ) + S / (q : ℝ) := by
    push_cast
    field_simp <;> ring
  have hconj : (((q * M : ℤ) : ℝ) - S) / (q : ℝ) = (M : ℝ) - S / (q : ℝ) := by
    push_cast
    field_simp <;> ring
  have hlow : -1 < (((q * M : ℤ) : ℝ) - S) / (q : ℝ) := by
    rw [hconj]
    have hh := Int.lt_floor_add_one (S / (q : ℝ))
    change S / (q : ℝ) < (M : ℝ) + 1 at hh
    linarith
  have hhigh : (((q * M : ℤ) : ℝ) - S) / (q : ℝ) < 0 := by rw [hconj]; linarith
  have hone : 1 < (S + ((q * M : ℤ) : ℝ)) / (q : ℝ) := by rw [heval]; linarith
  have hpower : q ∣ (q * M) ^ 2 := by refine ⟨q * M ^ 2, ?_⟩; ring
  let v : ReducedSurd S D := ⟨q * M, q, hq, dvd_sub hdiv hpower, hone, hlow, hhigh⟩
  exact ⟨v, heval⟩

lemma symmetric_cofinal_digits (x S : ℝ) (D q : ℤ) (hS : 0 < S) (hi : Irrational S)
    (hSQ : S ^ 2 = (D : ℝ)) (hq : 0 < q) (hdiv : q ∣ D) (hlarge : 1 < S / (q : ℝ))
    (hx : TailEquivalent x ((⌊S / (q : ℝ)⌋ : ℝ) + S / (q : ℝ)))
    (K : ℕ) (hK : (K : ℝ) ≤ (⌊S / (q : ℝ)⌋ : ℝ) + S / (q : ℝ)) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ K ≤ digit x n := by
  obtain ⟨v, hv⟩ := symmetric_initial S D q hi hq hdiv hlarge
  have hp : ∃ t : ℕ, 0 < t ∧ tail ((⌊S / (q : ℝ)⌋ : ℝ) + S / (q : ℝ)) t =
      ((⌊S / (q : ℝ)⌋ : ℝ) + S / (q : ℝ)) := by
    rw [← hv]
    exact purely_periodic v hS hi hSQ
  exact hx.cofinal_digit_ge hp K hK

end BalancedCF.ReducedSurd

namespace BalancedFib

lemma even_sqrt_five_data (K : ℕ) (hK : 0 < K) :
    let S : ℝ := 2 * (K : ℝ) * Real.sqrt 5
    0 < S ∧ Irrational S ∧ S ^ 2 = ((20 * (K : ℤ) ^ 2 : ℤ) : ℝ) := by
  dsimp
  have hsqrt : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hi5 : Irrational (Real.sqrt 5) := by
    simpa using Nat.Prime.irrational_sqrt (show Nat.Prime 5 by norm_num)
  refine ⟨by positivity, ?_, ?_⟩
  · have hh := hi5.natCast_mul (show 2 * K ≠ 0 by omega)
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hh
  · rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    push_cast
    ring

lemma sqrt_five_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg (5 : ℝ)]

lemma even_golden_zero_cofinal_digits (theta : ℝ) (K : ℕ) (hK : 2 ≤ K)
    (hx : BalancedCF.TailEquivalent theta ((2 * (K : ℝ)) * Real.goldenRatio)) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 8 ≤ BalancedCF.digit theta n := by
  let S : ℝ := 2 * (K : ℝ) * Real.sqrt 5
  let D : ℤ := 20 * (K : ℤ) ^ 2
  let C := S / 2
  let M : ℤ := ⌊C⌋
  obtain ⟨hS, hi, hSQ⟩ := even_sqrt_five_data K (by omega)
  have hdiv : (2 : ℤ) ∣ D := by refine ⟨10 * (K : ℤ) ^ 2, ?_⟩; dsimp [D]; ring
  have hC4 : (4 : ℝ) < C := by
    have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have hh := mul_le_mul_of_nonneg_right hKR (Real.sqrt_nonneg (5 : ℝ))
    have hce : C = (K : ℝ) * Real.sqrt 5 := by dsimp [C, S]; ring
    rw [hce]
    nlinarith [sqrt_five_gt_two]
  have hM4 : (4 : ℤ) ≤ M := Int.le_floor.mpr (by norm_num; linarith)
  have hshift : (2 * (K : ℝ)) * Real.goldenRatio + ((M - (K : ℤ) : ℤ) : ℝ) =
      (M : ℝ) + C := by
    change (2 * (K : ℝ)) * ((1 + Real.sqrt 5) / 2) + ((M - (K : ℤ) : ℤ) : ℝ) = (M : ℝ) + C
    dsimp [C, S]
    push_cast
    ring
  have htail : BalancedCF.TailEquivalent theta ((M : ℝ) + C) := by
    have hh := BalancedCF.tailEquivalent_add_int ((2 * (K : ℝ)) * Real.goldenRatio) (M - (K : ℤ))
    rw [hshift] at hh
    exact hx.trans hh
  apply BalancedCF.ReducedSurd.symmetric_cofinal_digits theta S D 2 hS hi hSQ (by decide) hdiv
    (by change 1 < C; linarith) htail 8
  have hMr : (4 : ℝ) ≤ M := by exact_mod_cast hM4
  change (8 : ℝ) ≤ (M : ℝ) + C
  linarith

lemma goldenRatio_add_two_inv : (Real.goldenRatio + 2)⁻¹ = (3 - Real.goldenRatio) / 5 := by
  have hd : Real.goldenRatio + 2 ≠ 0 := by linarith [Real.goldenRatio_pos]
  rw [inv_eq_one_div]
  apply (div_eq_div_iff hd (by norm_num : (5 : ℝ) ≠ 0)).mpr
  have hh := Real.goldenRatio_sq
  nlinarith

lemma even_golden_one_cofinal_digits (theta : ℝ) (K : ℕ) (hK : 8 ≤ K)
    (hx : BalancedCF.TailEquivalent theta ((Real.goldenRatio + 2) / (2 * (K : ℝ)))) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 6 ≤ BalancedCF.digit theta n := by
  let S : ℝ := 2 * (K : ℝ) * Real.sqrt 5
  let D : ℤ := 20 * (K : ℤ) ^ 2
  let C := S / 10
  let M : ℤ := ⌊C⌋
  let alpha := (Real.goldenRatio + 2) / (2 * (K : ℝ))
  obtain ⟨hS, hi, hSQ⟩ := even_sqrt_five_data K (by omega)
  have hdiv : (10 : ℤ) ∣ D := by refine ⟨2 * (K : ℤ) ^ 2, ?_⟩; dsimp [D]; ring
  have hC3 : (3 : ℝ) < C := by
    have hKR : (8 : ℝ) ≤ K := by exact_mod_cast hK
    have hh := mul_le_mul_of_nonneg_right hKR (Real.sqrt_nonneg (5 : ℝ))
    have hce : 10 * C = 2 * (K : ℝ) * Real.sqrt 5 := by dsimp [C, S]; ring
    nlinarith [sqrt_five_gt_two]
  have hM3 : (3 : ℤ) ≤ M := Int.le_floor.mpr (by norm_num; linarith)
  have hKi : (2 * (K : ℝ)) ≠ 0 := by positivity
  have hai : Irrational alpha := by
    have hh := (Real.goldenRatio_irrational.add_intCast 2).div_natCast (show 2 * K ≠ 0 by omega)
    simpa only [Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat] using hh
  have hshift : -alpha⁻¹ + ((M + (K : ℤ) : ℤ) : ℝ) = (M : ℝ) + C := by
    dsimp [alpha]
    rw [inv_div, div_eq_mul_inv, goldenRatio_add_two_inv]
    change -(2 * (K : ℝ) * ((3 - ((1 + Real.sqrt 5) / 2)) / 5)) +
      ((M + (K : ℤ) : ℤ) : ℝ) = (M : ℝ) + C
    dsimp [C, S]
    push_cast
    ring
  have htail : BalancedCF.TailEquivalent theta ((M : ℝ) + C) := by
    have hinv := BalancedCF.tailEquivalent_inv alpha hai
    have hneg := BalancedCF.tailEquivalent_neg alpha⁻¹ hai.inv
    have hadd := BalancedCF.tailEquivalent_add_int (-alpha⁻¹) (M + (K : ℤ))
    rw [hshift] at hadd
    exact ((hx.trans hinv).trans hneg).trans hadd
  apply BalancedCF.ReducedSurd.symmetric_cofinal_digits theta S D 10 hS hi hSQ (by decide) hdiv
    (by change 1 < C; linarith) htail 6
  have hMr : (3 : ℝ) ≤ M := by exact_mod_cast hM3
  change (6 : ℝ) ≤ (M : ℝ) + C
  linarith

end BalancedFib

namespace BalancedFib

lemma latticeZero_eq_frequency (J : ℤ) :
    latticeZero J = frequencyLattice ((J : ℝ) * Real.goldenRatio) := by
  ext z
  constructor <;> rintro ⟨a, b, hz⟩ <;> refine ⟨a, b, ?_⟩ <;> rw [hz] <;> ring

lemma latticeOne_div_frequency (J : ℤ) (hJ : J ≠ 0) (z : ℝ) :
    z ∈ latticeOne J ↔ z / (J : ℝ) ∈ frequencyLattice ((Real.goldenRatio + 2) / (J : ℝ)) := by
  have hJR : (J : ℝ) ≠ 0 := by exact_mod_cast hJ
  constructor
  · rintro ⟨a, b, hz⟩
    refine ⟨a, b, ?_⟩
    rw [hz]
    field_simp <;> ring
  · rintro ⟨a, b, hz⟩
    refine ⟨a, b, ?_⟩
    have hh := (div_eq_iff hJR).mp hz
    calc
      z = ((a : ℝ) + (b : ℝ) * ((Real.goldenRatio + 2) / (J : ℝ))) * (J : ℝ) := hh
      _ = _ := by field_simp <;> ring

lemma representative_frequency_forces_large_digits (theta S : ℝ) (hS0 : S ≠ 0)
    (r : ℕ) (v : Bool) (hallow : r = 0 → v = false)
    (hsets : ∀ z : ℝ, z ∈ frequencyLattice theta ↔ S * z ∈ representativeLattice ((4 : ℤ) ^ (r + 1)) v) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 6 ≤ BalancedCF.digit theta n := by
  let K : ℕ := 2 * 4 ^ r
  have hK : 2 ≤ K := by have hh : 0 < 4 ^ r := pow_pos (by decide) r; dsimp [K]; omega
  have hJ : (4 : ℤ) ^ (r + 1) = 2 * (K : ℤ) := by dsimp [K]; push_cast; rw [pow_succ]; ring
  have hJR : (↑((4 : ℤ) ^ (r + 1)) : ℝ) = 2 * (K : ℝ) := by exact_mod_cast hJ
  have hJ0 : (4 : ℤ) ^ (r + 1) ≠ 0 := by positivity
  cases hv : v with
  | false =>
    have hα : Irrational ((2 * (K : ℝ)) * Real.goldenRatio) := by
      have hh := Real.goldenRatio_irrational.natCast_mul (show 2 * K ≠ 0 by omega)
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hh
    have hfreq : ∀ z : ℝ, z ∈ frequencyLattice theta ↔
        S * z ∈ frequencyLattice ((2 * (K : ℝ)) * Real.goldenRatio) := by
      intro z
      simpa [hv, representativeLattice, latticeZero_eq_frequency, hJR] using hsets z
    have ht := frequency_homothety_tailEquivalent theta ((2 * (K : ℝ)) * Real.goldenRatio) S hα hS0 hfreq
    intro N
    obtain ⟨n, hn, hd⟩ := even_golden_zero_cofinal_digits theta K hK ht N
    exact ⟨n, hn, by omega⟩
  | true =>
    have hr : 1 ≤ r := by by_contra hh; have := hallow (by omega); simp [hv] at this
    have hK8 : 8 ≤ K := by
      have hh : 4 ≤ 4 ^ r := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 4) hr
      dsimp [K]
      omega
    have hα : Irrational ((Real.goldenRatio + 2) / (2 * (K : ℝ))) := by
      have hh := (Real.goldenRatio_irrational.add_intCast 2).div_natCast (show 2 * K ≠ 0 by omega)
      simpa only [Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat] using hh
    have hscale : S / (2 * (K : ℝ)) ≠ 0 := div_ne_zero hS0 (by positivity)
    have hfreq : ∀ z : ℝ, z ∈ frequencyLattice theta ↔
        (S / (2 * (K : ℝ))) * z ∈ frequencyLattice ((Real.goldenRatio + 2) / (2 * (K : ℝ))) := by
      intro z
      have hz : z ∈ frequencyLattice theta ↔ S * z ∈ latticeOne ((4 : ℤ) ^ (r + 1)) := by
        simpa only [hv, representativeLattice, ↓reduceIte] using hsets z
      have hh := hz.trans (latticeOne_div_frequency ((4 : ℤ) ^ (r + 1)) hJ0 (S * z))
      simpa only [hJR, div_mul_eq_mul_div] using hh
    have ht := frequency_homothety_tailEquivalent theta ((Real.goldenRatio + 2) / (2 * (K : ℝ)))
      (S / (2 * (K : ℝ))) hα hscale hfreq
    exact even_golden_one_cofinal_digits theta K hK8 ht

end BalancedFib

namespace BalancedFib

/-- The two previously classified dyadic lattice forms now force actual
cofinal large continued-fraction digits of the original base slope. -/
lemma golden_dyadic_ratio_cofinal_large_digits (theta : ℝ) (ht : theta ≠ 1)
    (e : ℕ) (he : 0 < e)
    (hgold : BalancedCF.GoldenEquivalent
        (theta / ((↑((4 : ℤ) ^ e) : ℝ) * (1 - theta))) ∨
      BalancedCF.GoldenEquivalent
        ((↑((4 : ℤ) ^ e) : ℝ) * theta / (1 - theta))) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 6 ≤ BalancedCF.digit theta n := by
  obtain ⟨S, hS, v, n, hallow, hsets⟩ := golden_dyadic_ratio_lattice_forms theta ht e he hgold
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  let C := Real.goldenRatio ^ n * S
  have hC : C ≠ 0 := mul_ne_zero (pow_ne_zero _ Real.goldenRatio_ne_zero) hS
  apply representative_frequency_forces_large_digits theta C hC r v
  · intro hr0
    apply hallow
    omega
  · intro z
    simpa only [hr, C, mul_assoc] using hsets z

end BalancedFib

namespace BalancedRectangle

noncomputable def returnEquiv (theta P Q : ℝ) (hP : P ≠ 0) (hQ : Q ≠ 0) : Plane ≃ₗ[ℝ] Plane where
  toFun z := ![P * z 0 + Q * z 1, P * theta * z 0 + Q * (theta - 1) * z 1]
  invFun z := ![((1 - theta) * z 0 + z 1) / P, (theta * z 0 - z 1) / Q]
  left_inv z := by ext i; fin_cases i <;> simp <;> field_simp <;> ring
  right_inv z := by ext i; fin_cases i <;> simp <;> field_simp <;> ring
  map_add' z t := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a z := by ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring

noncomputable def returnBasis (theta P Q : ℝ) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    Module.Basis (Fin 2) ℝ Plane := (Pi.basisFun ℝ (Fin 2)).map (returnEquiv theta P Q hP hQ)

lemma returnBasis_zero (theta P Q : ℝ) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    returnBasis theta P Q hP hQ 0 = ![P, P * theta] := by
  ext i; fin_cases i <;> simp [returnBasis, returnEquiv, Pi.basisFun_apply]

lemma returnBasis_one (theta P Q : ℝ) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    returnBasis theta P Q hP hQ 1 = ![Q, Q * (theta - 1)] := by
  ext i; fin_cases i <;> simp [returnBasis, returnEquiv, Pi.basisFun_apply]

lemma returnBasis_det (theta P Q : ℝ) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (Matrix.of (returnBasis theta P Q hP hQ)).det = -(P * Q) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, returnBasis_zero, returnBasis_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma return_lattice_coordinates (theta : ℝ) (P Q : ℕ) (hP : 0 < P) (hQ : 0 < Q)
    (z : Plane) (hz : z ∈ Submodule.span ℤ (Set.range
      (returnBasis theta P Q (by exact_mod_cast hP.ne') (by exact_mod_cast hQ.ne')))) :
    ∃ q p : ℤ, z 0 = (q : ℝ) ∧ z 1 = (q : ℝ) * theta - p ∧
      (Q : ℤ) ∣ p ∧ (P : ℤ) ∣ q - p := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hz
  rw [Fin.sum_univ_two, returnBasis_zero, returnBasis_one] at hc
  refine ⟨(P : ℤ) * c 0 + (Q : ℤ) * c 1, (Q : ℤ) * c 1, ?_, ?_, dvd_mul_right _ _, ?_⟩
  · rw [← hc]
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero]
    simp only [zsmul_eq_mul]
    push_cast
    ring
  · rw [← hc]
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_one]
    simp only [zsmul_eq_mul]
    push_cast
    ring
  · refine ⟨c 0, ?_⟩
    ring

/-- Direct congruence-return Minkowski bound in physical return/error
coordinates. Width<=1 excludes every nonzero vertical integer point. -/
lemma direct_period_return (theta W epsilon : ℝ) (P Q : ℕ) (hP : 0 < P) (hQ : 0 < Q)
    (hW : 0 < W) (hW1 : W ≤ 1) (heps : 0 < epsilon) :
    ∃ q p : ℤ, 0 < q ∧ (q : ℝ) < ((P : ℝ) * Q) / W + epsilon ∧
      |(q : ℝ) * theta - p| < W ∧ (Q : ℤ) ∣ p ∧ (P : ℤ) ∣ q - p := by
  let b := returnBasis theta P Q (by exact_mod_cast hP.ne') (by exact_mod_cast hQ.ne')
  have hcoord (z : Plane) (hz : z ∈ Submodule.span ℤ (Set.range b)) :=
    return_lattice_coordinates theta P Q hP hQ z hz
  have hvertical : ∀ z ∈ Submodule.span ℤ (Set.range b), |z 1| < W → z 0 = 0 → z = 0 := by
    intro z hz hy hx
    obtain ⟨q, p, hq, hp, _, _⟩ := hcoord z hz
    have hq0 : q = 0 := by rw [hx] at hq; exact_mod_cast hq.symm
    have hpabs : |(p : ℝ)| < 1 := by simpa [hp, hq0] using hy.trans_le hW1
    have hpI : |p| < (1 : ℤ) := by exact_mod_cast hpabs
    have hp0 : p = 0 := by have hh := abs_lt.mp hpI; omega
    ext i
    fin_cases i
    · simpa [hq0] using hq
    · simpa [hq0, hp0] using hp
  obtain ⟨z, hz, hz0, hzbound, hz1⟩ := exists_positive_strip_point_of_no_vertical_in_strip
    b W epsilon hW heps hvertical
  obtain ⟨q, p, hq, hp, hQp, hPqp⟩ := hcoord z hz
  have hd : |(Matrix.of b).det| = (P : ℝ) * Q := by
    rw [returnBasis_det, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (P : ℝ) * Q)]
  rw [hd, hq] at hzbound
  refine ⟨q, p, ?_, hzbound, ?_, hQp, hPqp⟩
  · rw [hq] at hz0
    exact_mod_cast hz0
  · rwa [hp] at hz1

end BalancedRectangle

namespace BalancedRectangle

lemma direct_period_return_bounded (theta T W : ℝ) (P Q : ℕ) (hP : 0 < P) (hQ : 0 < Q)
    (hW : 0 < W) (hW1 : W ≤ 1) (harea : (P : ℝ) * Q < T * W) :
    ∃ q p : ℤ, 0 < q ∧ (q : ℝ) < T ∧
      |(q : ℝ) * theta - p| < W ∧ (Q : ℤ) ∣ p ∧ (P : ℤ) ∣ q - p := by
  have heps : 0 < T - ((P : ℝ) * Q) / W := by
    have hh := (div_lt_iff₀ hW).mpr harea
    linarith
  obtain ⟨q, p, hq, hqb, herr, hp, hqp⟩ := direct_period_return theta W
    (T - ((P : ℝ) * Q) / W) P Q hP hQ hW hW1 heps
  exact ⟨q, p, hq, by linarith, herr, hp, hqp⟩

end BalancedRectangle

namespace BalancedReturn

lemma fraction_distance_lower_bound (z : ℝ) (p : ℤ) :
    min (Int.fract z) (1 - Int.fract z) ≤ |z - (p : ℝ)| := by
  by_cases hp : p ≤ ⌊z⌋
  · have hpR : (p : ℝ) ≤ ⌊z⌋ := by exact_mod_cast hp
    rw [abs_of_nonneg (by linarith [Int.floor_le z])]
    have hh := min_le_left (Int.fract z) (1 - Int.fract z)
    change min (Int.fract z) (1 - Int.fract z) ≤ z - (p : ℝ)
    have hf : Int.fract z = z - (⌊z⌋ : ℝ) := rfl
    linarith
  · have hpI : ⌊z⌋ + 1 ≤ p := by omega
    have hpR : (⌊z⌋ : ℝ) + 1 ≤ p := by exact_mod_cast hpI
    rw [abs_of_neg (by linarith [Int.lt_floor_add_one z])]
    have hh := min_le_right (Int.fract z) (1 - Int.fract z)
    have hf : Int.fract z = z - (⌊z⌋ : ℝ) := rfl
    linarith

/-- Irrationality gives a positive error floor on any finite set of
positive return lengths, uniformly over ALL integer numerators. -/
lemma finite_denominator_error_floor (theta : ℝ) (hi : Irrational theta) (N : ℕ) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ q : ℕ, 0 < q → q ≤ N → ∀ p : ℤ,
      eta ≤ |(q : ℝ) * theta - p| := by
  induction N with
  | zero => exact ⟨1, by norm_num, fun q hq hN _ => False.elim (by omega)⟩
  | succ N ih =>
    obtain ⟨eta, heta, hbound⟩ := ih
    let z : ℝ := ((N + 1 : ℕ) : ℝ) * theta
    let d := min (Int.fract z) (1 - Int.fract z)
    have hiz : Irrational z := hi.natCast_mul (Nat.succ_ne_zero N)
    have hd0 : 0 < d := lt_min (Int.fract_pos.mpr (hiz.ne_int _)) (by linarith [Int.fract_lt_one z])
    refine ⟨min eta d, lt_min heta hd0, fun q hq hN p => ?_⟩
    by_cases hqN : q ≤ N
    · exact (min_le_left eta d).trans (hbound q hq hqN p)
    · have hqeq : q = N + 1 := by omega
      subst q
      exact (min_le_right eta d).trans (fraction_distance_lower_bound z p)

lemma sufficiently_small_error_forces_large_denominator (theta : ℝ) (hi : Irrational theta) (N : ℕ) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ q p : ℤ, 0 < q → |(q : ℝ) * theta - p| < eta → N < q.toNat := by
  obtain ⟨eta, heta, hbound⟩ := finite_denominator_error_floor theta hi N
  refine ⟨eta, heta, fun q p hq herr => ?_⟩
  have hqcast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq.le
  have hqN : 0 < q.toNat := by omega
  by_contra hnot
  have hh := hbound q.toNat hqN (by omega) p
  have hqR : (q.toNat : ℝ) = q := by exact_mod_cast hqcast
  rw [hqR] at hh
  linarith

end BalancedReturn

namespace BalancedReturn

/-- Exact physical width/length inequality at every actual CF digit>=6.
The two-position endpoint loss is retained explicitly. -/
lemma cf_large_digit_area (theta : ℝ) (hi : Irrational theta) (n : ℕ) (hn : 1 ≤ n)
    (ha : 6 ≤ BalancedCF.digit theta n) :
    let c := BalancedCF.conv theta n
    let W := (BalancedCF.tail theta (n + 1) - 2) * |(c.q : ℝ) * theta - c.p|
    let L := c.qp + 4 * c.q - 2
    0 < W ∧ W ≤ 1 / (c.q : ℝ) ∧ (8 : ℝ) / 3 - 2 * W < (L : ℝ) * W := by
  let c := BalancedCF.conv theta n
  let t := BalancedCF.tail theta (n + 1)
  let x := BalancedCF.ratio theta n
  let y := 1 / BalancedCF.tail theta (n + 2)
  let e := |(c.q : ℝ) * theta - c.p|
  let W := (t - 2) * e
  let L := c.qp + 4 * c.q - 2
  change 0 < W ∧ W ≤ 1 / (c.q : ℝ) ∧ (8 : ℝ) / 3 - 2 * W < (L : ℝ) * W
  have hq : 0 < c.q := BalancedCF.conv_q_pos theta hi n
  have hqR : (0 : ℝ) < c.q := by exact_mod_cast hq
  have hx : 0 < x := by
    cases n with
    | zero => omega
    | succ n => exact BalancedCF.ratio_succ_pos theta hi n
  have hy : 0 < y := one_div_pos.mpr (by linarith [BalancedCF.tail_succ_gt_one theta hi (n + 1)])
  have haR : (6 : ℝ) ≤ BalancedCF.digit theta n := by exact_mod_cast ha
  have ht : 6 < t := lt_of_le_of_lt haR (BalancedCF.digit_lt_tail theta hi n)
  have he : 0 < e := abs_pos.mpr
    ((hi.natCast_mul hq.ne').sub_intCast c.p).ne_zero
  have hW : 0 < W := mul_pos (by linarith) he
  have hden : 0 < t + x := by linarith
  have hperron : (c.q : ℝ) * e = 1 / (t + x) := BalancedCF.conv_perron_identity theta hi n
  have hqW : (c.q : ℝ) * W = (t - 2) / (t + x) := by
    calc
      _ = (t - 2) * ((c.q : ℝ) * e) := by dsimp [W]; ring
      _ = _ := by rw [hperron]; ring
  have hqW1 : (c.q : ℝ) * W < 1 := by rw [hqW]; exact (div_lt_one hden).mpr (by linarith)
  have hWupper : W ≤ 1 / (c.q : ℝ) := (le_div_iff₀ hqR).mpr (by nlinarith)
  have hrec : t = (BalancedCF.digit theta n : ℝ) + y := BalancedCF.positive_tail_recurrence theta hi n
  have harea := base_area_gt_eight_thirds haR hx hy
  have hnum : (BalancedCF.digit theta n : ℝ) - 2 + y = t - 2 := by linarith
  have hdeneq : (BalancedCF.digit theta n : ℝ) + x + y = t + x := by linarith
  rw [hnum, hdeneq] at harea
  have hLNat : 2 ≤ c.qp + 4 * c.q := by omega
  have hLR : (L : ℝ) = (c.qp : ℝ) + 4 * c.q - 2 := by
    dsimp [L]
    rw [Nat.cast_sub hLNat]
    push_cast
    ring
  have hxq : x * (c.q : ℝ) = c.qp := by dsimp [x, BalancedCF.ratio]; exact div_mul_cancel₀ _ hqR.ne'
  have hLq : (L : ℝ) + 2 = (4 + x) * (c.q : ℝ) := by nlinarith
  have hLW : (L : ℝ) * W + 2 * W = (4 + x) * (t - 2) / (t + x) := by
    rw [mul_div_assoc, ← hqW]
    linear_combination W * hLq
  exact ⟨hW, hWupper, by linarith⟩

end BalancedReturn

namespace BalancedReturn

lemma periodic_of_int_dvd {A : Type*} (w : ℤ → A) (c d : ℤ)
    (hw : Function.Periodic w c) (hd : c ∣ d) : Function.Periodic w d := by
  obtain ⟨k, rfl⟩ := hd
  simpa only [Int.cast_id, mul_comm c k] using hw.int_mul k

/-- Cofinal large CF digits give the quantitative coloured lower bound
via the physical return lattice. No asymptotic word formula assumed. -/
lemma large_digits_colored_lower_bound {A : Type*} (theta x : ℝ) (hi : Irrational theta)
    (zero one : ℤ → A) (P Q : ℕ) (hP : 0 < P) (hQ : 0 < Q)
    (hzero : Function.Periodic zero (P : ℤ)) (hone : Function.Periodic one (Q : ℤ))
    (hlarge : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 6 ≤ BalancedCF.digit theta n) :
    ENNReal.ofReal (1 + ((8 : ℝ) / 3) / ((P : ℝ) * Q)) ≤
      asymptoticExponent (color theta x zero one) := by
  have hPQ : (0 : ℝ) < (P : ℝ) * Q := by positivity
  apply ofReal_one_add_le_of_forall_lt (((8 : ℝ) / 3) / ((P : ℝ) * Q)) (by positivity)
  intro R hR hRB
  apply le_asymptoticExponent_of_unbounded_periods
  intro N
  obtain ⟨eta, heta, hdenom⟩ := sufficiently_small_error_forces_large_denominator theta hi N
  let gap := (8 : ℝ) / 3 - R * ((P : ℝ) * Q)
  have hgap : 0 < gap := by
    have hh := (lt_div_iff₀ hPQ).mp hRB
    dsimp [gap]
    linarith
  let small := min 1 (min eta (gap / 4))
  have hsmall : 0 < small := lt_min (by norm_num) (lt_min heta (by positivity))
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / small)
  obtain ⟨n, hn, ha⟩ := hlarge (max M 1)
  have hn1 : 1 ≤ n := (le_max_right M 1).trans hn
  let c := BalancedCF.conv theta n
  let W := (BalancedCF.tail theta (n + 1) - 2) * |(c.q : ℝ) * theta - c.p|
  let L := c.qp + 4 * c.q - 2
  obtain ⟨hW, hWupper, harea⟩ := cf_large_digit_area theta hi n hn1 ha
  change 0 < W at hW
  change W ≤ 1 / (c.q : ℝ) at hWupper
  change (8 : ℝ) / 3 - 2 * W < (L : ℝ) * W at harea
  have hqC : 0 < c.q := BalancedCF.conv_q_pos theta hi n
  have hqCR : (0 : ℝ) < c.q := by exact_mod_cast hqC
  have hMq : M ≤ c.q := (le_max_left M 1).trans (hn.trans (BalancedCF.conv_q_ge_index theta hi n))
  have hqbig : 1 / small < (c.q : ℝ) := hM.trans_le (by exact_mod_cast hMq)
  have hInv : 1 / (c.q : ℝ) < small := by
    apply (div_lt_iff₀ hqCR).mpr
    have hh := (div_lt_iff₀ hsmall).mp hqbig
    nlinarith
  have hWs : W < small := hWupper.trans_lt hInv
  have hW1 : W ≤ 1 := hWs.le.trans (min_le_left _ _)
  have hWeta : W < eta := hWs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hWgap : W < gap / 4 := hWs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hLW : R * ((P : ℝ) * Q) < (L : ℝ) * W := by dsimp [gap] at hWgap; linarith
  have hRect : (P : ℝ) * Q < ((L : ℝ) / R) * W := by
    rw [div_mul_eq_mul_div]
    exact (lt_div_iff₀ hR).mpr (by nlinarith)
  obtain ⟨q, p, hq, hqbound, herr, hQp, hPqp⟩ := BalancedRectangle.direct_period_return_bounded
    theta ((L : ℝ) / R) W P Q hP hQ hW hW1 hRect
  have hqLarge := hdenom q p hq (herr.trans hWeta)
  have hqcast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq.le
  have hqRcast : (q.toNat : ℝ) = q := by exact_mod_cast hqcast
  have hqNat : 0 < q.toNat := by omega
  have hzero' : Function.Periodic zero ((q.toNat : ℤ) - p) := by
    rw [hqcast]
    exact periodic_of_int_dvd zero P (q - p) hzero hPqp
  have hone' : Function.Periodic one p := periodic_of_int_dvd one Q p hone hQp
  have hsmallCF : |(q.toNat : ℝ) * theta - p| <
      (BalancedCF.tail theta (n + 1) - ((3 : ℕ) : ℝ) + 1) *
        |((BalancedCF.conv theta n).q : ℝ) * theta - (BalancedCF.conv theta n).p| := by
    have hwidth : (BalancedCF.tail theta (n + 1) - ((3 : ℕ) : ℝ) + 1) *
        |((BalancedCF.conv theta n).q : ℝ) * theta - (BalancedCF.conv theta n).p| = W := by
      dsimp [W, c]
      norm_num only [Nat.cast_ofNat]
      ring
    rw [hwidth, hqRcast]
    exact herr
  obtain ⟨j, _, hper⟩ := exists_period_of_cf_gap theta x hi zero one q.toNat p hqNat hzero' hone'
    n 3 hn1 (by omega) hsmallCF 0
  have hper' : PeriodOn (color theta x zero one) j (q.toNat + L) q.toNat := by
    simpa only [L, Nat.reduceAdd] using hper
  refine ⟨j, q.toNat + L, q.toNat, by omega, hper', ?_⟩
  have hqRpos : (0 : ℝ) < q.toNat := by exact_mod_cast hqNat
  have hLratio : R * (q.toNat : ℝ) < L := by
    rw [hqRcast]
    have hh := (lt_div_iff₀ hR).mp hqbound
    nlinarith
  have hratio : 1 + R ≤ ((q.toNat + L : ℕ) : ℝ) / q.toNat := by
    apply (le_div_iff₀ hqRpos).mpr
    push_cast
    nlinarith
  have hh := ENNReal.ofReal_le_ofReal hratio
  rw [ENNReal.ofReal_div_of_pos hqRpos] at hh
  simpa only [ENNReal.ofReal_natCast] using hh

end BalancedReturn

namespace BalancedCF

lemma goldenRatio_floor : ⌊Real.goldenRatio⌋ = 1 := by
  apply Int.floor_eq_iff.mpr
  norm_num
  exact ⟨Real.one_lt_goldenRatio.le, Real.goldenRatio_lt_two⟩

lemma goldenRatio_tail (n : ℕ) : tail Real.goldenRatio n = Real.goldenRatio := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Int.fract (tail Real.goldenRatio n))⁻¹ = Real.goldenRatio
    rw [ih]
    change (Real.goldenRatio - (⌊Real.goldenRatio⌋ : ℝ))⁻¹ = Real.goldenRatio
    rw [goldenRatio_floor, Int.cast_one]
    have hh : Real.goldenRatio - 1 = Real.goldenRatio⁻¹ := by
      rw [Real.inv_goldenRatio]
      dsimp [Real.goldenRatio, Real.goldenConj]
      ring
    rw [hh, inv_inv]

lemma GoldenEquivalent.tailEquivalent {theta : ℝ} (h : GoldenEquivalent theta) :
    TailEquivalent theta Real.goldenRatio := by
  obtain ⟨a, b, c, d, hdet, _, htheta⟩ := h
  rw [htheta]
  exact (mobius_tailEquivalent Real.goldenRatio Real.goldenRatio_irrational a b c d hdet).symm

lemma TailEquivalent.eventual_golden_tail {theta : ℝ} (h : TailEquivalent theta Real.goldenRatio) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n → tail theta n = Real.goldenRatio := by
  obtain ⟨a, b, hab⟩ := h
  rw [goldenRatio_tail] at hab
  refine ⟨a, fun n hn => ?_⟩
  rw [show n = a + (n - a) by omega, tail_add, hab, goldenRatio_tail]

lemma golden_transformed_tail {theta : ℝ} (ht : theta ≠ 1)
    (hg : GoldenEquivalent (theta / (1 - theta))) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n → tail theta n = Real.goldenRatio := by
  let beta := theta / (1 - theta)
  have hbi : Irrational beta := by
    obtain ⟨a, b, c, d, hdet, _, heq⟩ := hg
    dsimp only [beta]
    rw [heq]
    exact mobius_irrational Real.goldenRatio Real.goldenRatio_irrational a b c d hdet
  have heq : theta = beta / (beta + 1) := by
    dsimp [beta]
    have ht' : 1 - theta ≠ 0 := sub_ne_zero.mpr ht.symm
    field_simp
    <;> ring
  have hh := mobius_tailEquivalent beta hbi 1 0 1 1 (by norm_num)
  have htb : TailEquivalent theta beta := by
    rw [heq]
    simpa only [Int.cast_one, Int.cast_zero, one_mul, add_zero] using hh.symm
  exact (htb.trans hg.tailEquivalent).eventual_golden_tail

lemma digits_one_of_golden_tail (theta : ℝ) (K : ℕ)
    (hK : ∀ n, K ≤ n → tail theta n = Real.goldenRatio) :
    ∀ n, K ≤ n → digit theta n = 1 := by
  intro n hn
  unfold digit
  rw [hK (n + 1) (by omega)]
  have hh : (Nat.floor Real.goldenRatio : ℤ) = ⌊Real.goldenRatio⌋ :=
    Int.natCast_floor_eq_floor Real.goldenRatio_pos.le
  rw [goldenRatio_floor] at hh
  exact_mod_cast hh

lemma golden_error_succ (theta : ℝ) (hi : Irrational theta) (K n : ℕ)
    (hK : ∀ j, K ≤ j → tail theta j = Real.goldenRatio) (hn : K ≤ n) :
    |((conv theta (n + 1)).q : ℝ) * theta - (conv theta (n + 1)).p| =
      |((conv theta n).q : ℝ) * theta - (conv theta n).p| / Real.goldenRatio := by
  have hh := conv_value_identity theta hi (n + 1)
  rw [hK (n + 2) (by omega)] at hh
  have hprevq : (conv theta (n + 1)).qp = (conv theta n).q := rfl
  have hprevp : (conv theta (n + 1)).pp = (conv theta n).p := rfl
  rw [hprevq, hprevp] at hh
  have heq : ((conv theta n).q : ℝ) * theta - (conv theta n).p =
      -Real.goldenRatio * (((conv theta (n + 1)).q : ℝ) * theta - (conv theta (n + 1)).p) := by
    nlinarith
  have habs := congrArg abs heq
  rw [abs_mul, abs_neg, abs_of_pos Real.goldenRatio_pos] at habs
  apply (eq_div_iff Real.goldenRatio_ne_zero).mpr
  nlinarith

lemma golden_error_shift (theta : ℝ) (hi : Irrational theta) (K n r : ℕ)
    (hK : ∀ j, K ≤ j → tail theta j = Real.goldenRatio) (hn : K ≤ n) :
    |((conv theta (n + r)).q : ℝ) * theta - (conv theta (n + r)).p| =
      |((conv theta n).q : ℝ) * theta - (conv theta n).p| / Real.goldenRatio ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show n + (r + 1) = n + r + 1 by omega, golden_error_succ theta hi K (n + r) hK (by omega), ih]
    rw [div_div, pow_succ]

end BalancedCF

namespace BalancedCF
open Filter
open scoped Topology

lemma inverse_one_plus_contraction (x z : ℝ) (hx : 0 ≤ x) (hz : 0 < z)
    (hfix : z * (1 + z) = 1) :
    |1 / (1 + x) - z| ≤ z * |x - z| := by
  have hden : 0 < 1 + x := by linarith
  have heq : 1 / (1 + x) - z = -z * (x - z) / (1 + x) := by
    apply (eq_div_iff hden.ne').mpr
    rw [sub_mul, div_mul_cancel₀ _ hden.ne']
    nlinarith
  rw [heq, abs_div, abs_mul, abs_neg, abs_of_pos hz, abs_of_pos hden]
  exact div_le_self (mul_nonneg hz.le (abs_nonneg _)) (by linarith)

lemma ratio_tendsto_golden_of_ones (theta : ℝ) (hi : Irrational theta) (N : ℕ)
    (hones : ∀ n : ℕ, N ≤ n → digit theta n = 1) :
    Tendsto (ratio theta) atTop (𝓝 (Real.goldenRatio - 1)) := by
  let z := Real.goldenRatio - 1
  have hz : 0 < z := by dsimp [z]; linarith [Real.one_lt_goldenRatio]
  have hz1 : z < 1 := by dsimp [z]; linarith [Real.goldenRatio_lt_two]
  have hfix : z * (1 + z) = 1 := by dsimp [z]; nlinarith [Real.goldenRatio_sq]
  have hbound : ∀ k : ℕ, |ratio theta (N + k) - z| ≤ z ^ k * |ratio theta N - z| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hrec := ratio_recurrence theta hi (N + k)
      rw [hones _ (by omega), Nat.cast_one] at hrec
      calc
        |ratio theta (N + (k + 1)) - z| = |1 / (1 + ratio theta (N + k)) - z| := by rw [← Nat.add_assoc, hrec]
        _ ≤ z * |ratio theta (N + k) - z| := inverse_one_plus_contraction _ z (ratio_nonneg theta _) hz hfix
        _ ≤ z * (z ^ k * |ratio theta N - z|) := mul_le_mul_of_nonneg_left ih hz.le
        _ = z ^ (k + 1) * |ratio theta N - z| := by rw [pow_succ]; ring
  have hpow : Tendsto (fun k : ℕ => z ^ k * |ratio theta N - z|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hz.le hz1).mul_const |ratio theta N - z|
  have habs : Tendsto (fun k : ℕ => |ratio theta (N + k) - z|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _) hbound hpow
  have htail : Tendsto (fun k : ℕ => ratio theta (N + k)) atTop (𝓝 z) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.norm_eq_abs] using habs
  apply (tendsto_add_atTop_iff_nat N).mp
  simpa only [Nat.add_comm N] using htail

lemma q_succ_ratio_tendsto_golden_of_ones (theta : ℝ) (hi : Irrational theta) (N : ℕ)
    (hones : ∀ n : ℕ, N ≤ n → digit theta n = 1) :
    Tendsto (fun n : ℕ => ((conv theta (n + 1)).q : ℝ) / (conv theta n).q)
      atTop (𝓝 Real.goldenRatio) := by
  have hr := ratio_tendsto_golden_of_ones theta hi N hones
  have hlim : Tendsto (fun n => 1 + ratio theta n) atTop (𝓝 Real.goldenRatio) := by
    convert (tendsto_const_nhds.add hr) using 1
    ring
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  symm
  change (((digit theta n * (conv theta n).q + (conv theta n).qp : ℕ) : ℝ) / (conv theta n).q) = 1 + ratio theta n
  rw [hones n hn]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, one_mul, ratio]
  have hq : ((conv theta n).q : ℝ) ≠ 0 := by exact_mod_cast (conv_q_pos theta hi n).ne'
  field_simp [hq] <;> ring

lemma q_shift_ratio_tendsto_golden_of_ones (theta : ℝ) (hi : Irrational theta) (N r : ℕ)
    (hones : ∀ n : ℕ, N ≤ n → digit theta n = 1) :
    Tendsto (fun n : ℕ => ((conv theta (n + r)).q : ℝ) / (conv theta n).q)
      atTop (𝓝 (Real.goldenRatio ^ r)) := by
  induction r with
  | zero =>
    have heq : (fun n : ℕ => ((conv theta (n + 0)).q : ℝ) / (conv theta n).q) = fun _ => 1 := by
      funext n
      simp only [Nat.add_zero, div_self (by exact_mod_cast (conv_q_pos theta hi n).ne' : ((conv theta n).q : ℝ) ≠ 0)]
    rw [heq, pow_zero]
    exact tendsto_const_nhds
  | succ r ih =>
    have hstep := (q_succ_ratio_tendsto_golden_of_ones theta hi N hones).comp (tendsto_add_atTop_nat r)
    have hprod := hstep.mul ih
    have heq (n : ℕ) :
        ((conv theta (n + (r + 1))).q : ℝ) / (conv theta n).q =
        (((conv theta (n + r + 1)).q : ℝ) / (conv theta (n + r)).q) *
          (((conv theta (n + r)).q : ℝ) / (conv theta n).q) := by
      have hq : ((conv theta (n + r)).q : ℝ) ≠ 0 := by exact_mod_cast (conv_q_pos theta hi (n + r)).ne'
      rw [← Nat.add_assoc]
      field_simp [hq]
    have hh := hprod.congr' (Filter.Eventually.of_forall (fun n => (heq n).symm))
    convert hh using 1
    rw [pow_succ]
    ring

end BalancedCF

namespace BalancedCF
open Filter
open scoped Topology

lemma golden_factor_ratio_limit (theta : ℝ) (hi : Irrational theta) (N r h : ℕ) (hh : 0 < h)
    (hones : ∀ n : ℕ, N ≤ n → digit theta n = 1) :
    Tendsto (fun n : ℕ => (( (conv theta n).qp + (conv theta n).q - 2 : ℕ) : ℝ) /
      ((h * (conv theta (n + r)).q : ℕ) : ℝ)) atTop
      (𝓝 (Real.goldenRatio / ((h : ℝ) * Real.goldenRatio ^ r))) := by
  have hr := ratio_tendsto_golden_of_ones theta hi N hones
  have hshift := q_shift_ratio_tendsto_golden_of_ones theta hi N r hones
  have hinv : Tendsto (fun n => 1 / ((conv theta n).q : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (conv_q_tendsto_atTop theta hi)
  have htwo : Tendsto (fun n => 2 / ((conv theta n).q : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, one_div, mul_zero, one_mul] using hinv.const_mul (2 : ℝ)
  have hnum : Tendsto (fun n => 1 + ratio theta n - 2 / ((conv theta n).q : ℝ))
      atTop (𝓝 Real.goldenRatio) := by
    convert (tendsto_const_nhds.add hr).sub htwo using 1
    ring
  have hden := hshift.const_mul (h : ℝ)
  have hNZ : (h : ℝ) * Real.goldenRatio ^ r ≠ 0 := by positivity
  have hlim := hnum.div hden hNZ
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hq : ((conv theta n).q : ℝ) ≠ 0 := by exact_mod_cast (conv_q_pos theta hi n).ne'
  have hqr : ((conv theta (n + r)).q : ℝ) ≠ 0 := by exact_mod_cast (conv_q_pos theta hi (n + r)).ne'
  have hsub : 2 ≤ (conv theta n).qp + (conv theta n).q := by have := conv_q_ge_index theta hi n; omega
  change (1 + ratio theta n - 2 / ((conv theta n).q : ℝ)) /
      ((h : ℝ) * (((conv theta (n + r)).q : ℝ) / (conv theta n).q)) =
    (((conv theta n).qp + (conv theta n).q - 2 : ℕ) : ℝ) / ((h * (conv theta (n + r)).q : ℕ) : ℝ)
  rw [Nat.cast_mul, Nat.cast_sub hsub, Nat.cast_add]
  simp only [ratio]
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have hqr' : ((conv theta (r + n)).q : ℝ) ≠ 0 := by simpa only [Nat.add_comm r n] using hqr
  field_simp [hq, hqr, hqr', hhR] <;> ring

end BalancedCF

namespace BalancedReturn
open Filter
open scoped Topology

lemma lower_bound_of_factor_ratio_limit {A : Type*} (w : ℕ → A) (B : ℝ) (hB : 0 < B)
    (q L : ℕ → ℕ) (K : ℕ)
    (hq : ∀ n : ℕ, K ≤ n → n ≤ q n)
    (hper : ∀ n : ℕ, K ≤ n → ∃ i : ℕ, PeriodOn w i (q n + L n) (q n))
    (hlim : Tendsto (fun n => (L n : ℝ) / q n) atTop (𝓝 B)) :
    ENNReal.ofReal (1 + B) ≤ asymptoticExponent w := by
  apply ofReal_one_add_le_of_forall_lt B hB
  intro R hR hRB
  have hevent : ∀ᶠ n : ℕ in atTop, R < (L n : ℝ) / q n := (tendsto_order.mp hlim).1 R hRB
  obtain ⟨M, hM⟩ := eventually_atTop.mp hevent
  apply le_asymptoticExponent_of_unbounded_periods
  intro N
  let n := max K (max M N)
  have hnK : K ≤ n := le_max_left _ _
  have hnM : M ≤ n := (le_max_left M N).trans (le_max_right K (max M N))
  have hnN : N ≤ n := (le_max_right M N).trans (le_max_right K (max M N))
  obtain ⟨i, hi⟩ := hper n hnK
  have hqR : (0 : ℝ) < q n := by exact_mod_cast hi.1
  refine ⟨i, q n + L n, q n, hnN.trans (hq n hnK), hi, ?_⟩
  have hratio : 1 + R ≤ (((q n + L n : ℕ) : ℝ) / q n) := by
    apply (le_div_iff₀ hqR).mpr
    have hh := (lt_div_iff₀ hqR).mp (hM n hnM)
    push_cast
    nlinarith
  have hh := ENNReal.ofReal_le_ofReal hratio
  rw [ENNReal.ofReal_div_of_pos hqR] at hh
  simpa only [ENNReal.ofReal_natCast] using hh

end BalancedReturn

namespace BalancedReturn

/-- Equal-period lower construction from scaled convergents and an earlier
golden orbit gap. No exact repetition formula is imported. -/
lemma equal_period_golden_lower_bound {A : Type*} (theta x : ℝ) (hi : Irrational theta)
    (ht : theta ≠ 1) (zero one : ℤ → A) (h r : ℕ) (hh : 0 < h)
    (hzero : Function.Periodic zero (h : ℤ)) (hone : Function.Periodic one (h : ℤ))
    (hgold : BalancedCF.GoldenEquivalent (theta / (1 - theta)))
    (hupper : (h : ℝ) < Real.goldenRatio ^ (r + 2)) :
    ENNReal.ofReal (1 + Real.goldenRatio / ((h : ℝ) * Real.goldenRatio ^ r)) ≤
      asymptoticExponent (color theta x zero one) := by
  obtain ⟨K, hK⟩ := BalancedCF.golden_transformed_tail ht hgold
  have hones := BalancedCF.digits_one_of_golden_tail theta K hK
  let qfun : ℕ → ℕ := fun n => h * (BalancedCF.conv theta (n + r)).q
  let Lfun : ℕ → ℕ := fun n => (BalancedCF.conv theta n).qp + (BalancedCF.conv theta n).q - 2
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hphiR : (0 : ℝ) < Real.goldenRatio ^ r := pow_pos Real.goldenRatio_pos _
  apply lower_bound_of_factor_ratio_limit (color theta x zero one)
    (Real.goldenRatio / ((h : ℝ) * Real.goldenRatio ^ r)) (by positivity) qfun Lfun (max K 1)
  · intro n hn
    have hge := BalancedCF.conv_q_ge_index theta hi (n + r)
    have hh1 : 1 ≤ h := hh
    dsimp [qfun]
    nlinarith
  · intro n hn
    have hnK : K ≤ n := (le_max_left K 1).trans hn
    have hn1 : 1 ≤ n := (le_max_right K 1).trans hn
    let p : ℤ := (h : ℤ) * (BalancedCF.conv theta (n + r)).p
    have hqpos : 0 < qfun n := Nat.mul_pos hh (BalancedCF.conv_q_pos theta hi _)
    have hqcast : (qfun n : ℤ) = (h : ℤ) * ((BalancedCF.conv theta (n + r)).q : ℤ) := by simp only [qfun, Nat.cast_mul]
    have hd0 : (h : ℤ) ∣ (qfun n : ℤ) - p := by
      refine ⟨((BalancedCF.conv theta (n + r)).q : ℤ) - (BalancedCF.conv theta (n + r)).p, ?_⟩
      rw [hqcast]
      dsimp [p]
      ring
    have hd1 : (h : ℤ) ∣ p := dvd_mul_right _ _
    have hz := periodic_of_int_dvd zero h ((qfun n : ℤ) - p) hzero hd0
    have ho := periodic_of_int_dvd one h p hone hd1
    have hepos : 0 < |((BalancedCF.conv theta n).q : ℝ) * theta - (BalancedCF.conv theta n).p| :=
      abs_pos.mpr ((hi.natCast_mul (BalancedCF.conv_q_pos theta hi n).ne').sub_intCast _).ne_zero
    have hscale : (h : ℝ) / Real.goldenRatio ^ r < Real.goldenRatio ^ 2 := by
      apply (div_lt_iff₀ hphiR).mpr
      rw [pow_add] at hupper
      nlinarith
    have hgap : (h : ℝ) *
        (|((BalancedCF.conv theta n).q : ℝ) * theta - (BalancedCF.conv theta n).p| / Real.goldenRatio ^ r) <
        (Real.goldenRatio + 1) * |((BalancedCF.conv theta n).q : ℝ) * theta - (BalancedCF.conv theta n).p| := by
      calc
        _ = ((h : ℝ) / Real.goldenRatio ^ r) *
            |((BalancedCF.conv theta n).q : ℝ) * theta - (BalancedCF.conv theta n).p| := by ring
        _ < (Real.goldenRatio ^ 2) *
            |((BalancedCF.conv theta n).q : ℝ) * theta - (BalancedCF.conv theta n).p| := mul_lt_mul_of_pos_right hscale hepos
        _ = _ := by rw [Real.goldenRatio_sq]
    have herr : |(qfun n : ℝ) * theta - p| = (h : ℝ) *
        (|((BalancedCF.conv theta n).q : ℝ) * theta - (BalancedCF.conv theta n).p| / Real.goldenRatio ^ r) := by
      have heq : (qfun n : ℝ) * theta - p = (h : ℝ) *
          (((BalancedCF.conv theta (n + r)).q : ℝ) * theta - (BalancedCF.conv theta (n + r)).p) := by
        dsimp [qfun, p]
        push_cast
        ring
      rw [heq, abs_mul, abs_of_pos hhR, BalancedCF.golden_error_shift theta hi K n r hK hnK]
    have hsmall : |(qfun n : ℝ) * theta - p| <
        (BalancedCF.tail theta (n + 1) - ((0 : ℕ) : ℝ) + 1) *
          |((BalancedCF.conv theta n).q : ℝ) * theta - (BalancedCF.conv theta n).p| := by
      rw [herr, hK (n + 1) (by omega)]
      simpa only [Nat.cast_zero, sub_zero] using hgap
    obtain ⟨j, _, hj⟩ := exists_period_of_cf_gap theta x hi zero one (qfun n) p hqpos hz ho
      n 0 hn1 (Nat.zero_le _) hsmall 0
    refine ⟨j, ?_⟩
    simpa only [Lfun, Nat.zero_add, Nat.one_mul] using hj
  · exact BalancedCF.golden_factor_ratio_limit theta hi K r h hh hones

end BalancedReturn

namespace BalancedReturn

lemma unequal_golden_cover_large_digits (theta : ℝ) (ht : theta ≠ 1)
    (P Q d e delta : ℕ) (hP : 0 < P) (hQ : 0 < Q)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hde : d + e = 2 * delta)
    (hPeq : P = 2 ^ (d - 1)) (hQeq : Q = 2 ^ (e - 1)) (hne : P ≠ Q)
    (hgold : BalancedCF.GoldenEquivalent (transformedSlope P Q theta)) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 6 ≤ BalancedCF.digit theta n := by
  rcases BalancedPeriodGap.maximal_alphabet_period_ratio P Q d e delta hd he hde hPeq hQeq with hEq | ⟨s, hs, hratio⟩
  · exact False.elim (hne hEq)
  apply BalancedFib.golden_dyadic_ratio_cofinal_large_digits theta ht s hs
  have hPR : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have htR : 1 - theta ≠ 0 := sub_ne_zero.mpr ht.symm
  rcases hratio with hratio | hratio
  · left
    have hEq : transformedSlope P Q theta = theta / ((↑((4 : ℤ) ^ s) : ℝ) * (1 - theta)) := by
      rw [hratio]
      unfold transformedSlope
      push_cast
      field_simp <;> ring
    rwa [hEq] at hgold
  · right
    have hEq : transformedSlope P Q theta = ((↑((4 : ℤ) ^ s) : ℝ) * theta / (1 - theta)) := by
      rw [hratio]
      unfold transformedSlope
      push_cast
      field_simp <;> ring
    rwa [hEq] at hgold

/-- Every sufficiently small balanced competitor has equal maximal
periods. The unequal branch is now EXCLUDED by actual cofinal repetitions. -/
lemma small_balanced_word_forces_equal_periods {A : Type*} [Fintype A] [DecidableEq A]
    (delta : ℕ) (hdelta : 1 ≤ delta) (hcard : Fintype.card A ≤ 2 * delta)
    (w : ℕ → A) (hw : BalancedFrequency.OneBalanced w)
    (hE : asymptoticExponent w <
      ENNReal.ofReal (1 + ((8 : ℝ) / 3) / ((2 : ℝ) ^ (delta - 1)) ^ 2)) :
    ∃ s : ℕ, ∃ theta x : ℝ, ∃ zero one : ℤ → A,
      0 < theta ∧ theta < 1 ∧ Irrational theta ∧
      Function.Periodic zero ((2 : ℕ) ^ (delta - 1) : ℤ) ∧
      Function.Periodic one ((2 : ℕ) ^ (delta - 1) : ℤ) ∧
      BalancedCF.GoldenEquivalent (theta / (1 - theta)) ∧
      (∀ n : ℕ, w (s + n) = color theta x zero one n) ∧
      asymptoticExponent (color theta x zero one) ≤ asymptoticExponent w := by
  obtain ⟨s, theta, x, zero, one, d, e, ht0, ht1, hi, hd, he, hde, hper0, hper1, hg, hword, hle⟩ :=
    small_balanced_word_forces_maximal_golden_tail delta hdelta hcard w hw hE
  let P := 2 ^ (d - 1)
  let Q := 2 ^ (e - 1)
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hgPQ : BalancedCF.GoldenEquivalent (transformedSlope P Q theta) := by
    simpa only [P, Q, Nat.cast_pow, Nat.cast_ofNat] using hg
  have hperP : Function.Periodic zero (P : ℤ) := by
    simpa only [P, Nat.cast_pow, Nat.cast_ofNat] using hper0
  have hperQ : Function.Periodic one (Q : ℤ) := by
    simpa only [Q, Nat.cast_pow, Nat.cast_ofNat] using hper1
  have hPQ : P = Q := by
    by_contra hne
    have hlarge := unequal_golden_cover_large_digits theta (by linarith) P Q d e delta hP hQ hd he hde rfl rfl hne hgPQ
    have hLB := large_digits_colored_lower_bound theta x hi zero one P Q hP hQ hperP hperQ hlarge
    have hprod : (P : ℝ) * Q = ((2 : ℝ) ^ (delta - 1)) ^ 2 := by
      dsimp [P, Q]
      push_cast
      rw [← pow_add, ← pow_mul]
      congr 1
      omega
    rw [hprod] at hLB
    exact (not_lt_of_ge (hLB.trans hle)) hE
  have hdeq : d = e := by
    have hh : 2 ^ (d - 1) = 2 ^ (e - 1) := hPQ
    have hh' := (Nat.pow_right_injective (by decide : 2 ≤ 2)) hh
    omega
  have hdD : d = delta := by omega
  have heD : e = delta := by omega
  have hgold : BalancedCF.GoldenEquivalent (theta / (1 - theta)) := by
    have hEq : transformedSlope P Q theta = theta / (1 - theta) := by
      rw [hPQ]
      unfold transformedSlope
      have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
      field_simp <;> ring
    rwa [hEq] at hgPQ
  rw [hdD] at hper0
  rw [heD] at hper1
  exact ⟨s, theta, x, zero, one, ht0, ht1, hi, hper0, hper1, hgold, hword, hle⟩

end BalancedReturn

namespace BalancedReturn

/-- The full all-balanced-word LOWER half of the proposed root at the
selected dyadic/golden parameters. An upper witness is still required. -/
lemma balanced_root_lower_at_good_parameters {A : Type*} [Fintype A] [DecidableEq A]
    (delta r : ℕ) (hdelta : 1 ≤ delta) (hcard : Fintype.card A ≤ 2 * delta)
    (hupper : ((2 : ℕ) ^ (delta - 1) : ℝ) < Real.goldenRatio ^ (r + 2))
    (hgap : Real.goldenRatio / (((2 : ℕ) ^ (delta - 1) : ℝ) * Real.goldenRatio ^ r) <
      ((8 : ℝ) / 3) / (((2 : ℕ) ^ (delta - 1) : ℝ)) ^ 2)
    (w : ℕ → A) (hw : BalancedFrequency.OneBalanced w) :
    ENNReal.ofReal (1 + Real.goldenRatio / (((2 : ℕ) ^ (delta - 1) : ℝ) * Real.goldenRatio ^ r)) ≤
      asymptoticExponent w := by
  by_cases hE : asymptoticExponent w <
      ENNReal.ofReal (1 + ((8 : ℝ) / 3) / ((2 : ℝ) ^ (delta - 1)) ^ 2)
  · obtain ⟨s, theta, x, zero, one, ht0, ht1, hi, hper0, hper1, hg, _, hle⟩ :=
      small_balanced_word_forces_equal_periods delta hdelta hcard w hw hE
    let h : ℕ := 2 ^ (delta - 1)
    have hh : 0 < h := by dsimp [h]; positivity
    have hz : Function.Periodic zero (h : ℤ) := by
      simpa only [h, Nat.cast_pow, Nat.cast_ofNat] using hper0
    have ho : Function.Periodic one (h : ℤ) := by
      simpa only [h, Nat.cast_pow, Nat.cast_ofNat] using hper1
    have hU : (h : ℝ) < Real.goldenRatio ^ (r + 2) := by
      simpa only [h, Nat.cast_pow, Nat.cast_ofNat] using hupper
    have hLB := equal_period_golden_lower_bound theta x hi (by linarith) zero one h r hh hz ho hg hU
    have hLB' : ENNReal.ofReal (1 + Real.goldenRatio /
        (((2 : ℕ) ^ (delta - 1) : ℝ) * Real.goldenRatio ^ r)) ≤
        asymptoticExponent (color theta x zero one) := by
      simpa only [h, Nat.cast_pow, Nat.cast_ofNat] using hLB
    exact hLB'.trans hle
  · have hh : ENNReal.ofReal (1 + ((8 : ℝ) / 3) / ((2 : ℝ) ^ (delta - 1)) ^ 2) ≤ asymptoticExponent w :=
      le_of_not_gt hE
    have hreal : 1 + Real.goldenRatio / (((2 : ℕ) ^ (delta - 1) : ℝ) * Real.goldenRatio ^ r) ≤
        1 + ((8 : ℝ) / 3) / ((2 : ℝ) ^ (delta - 1)) ^ 2 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat, add_comm] using add_le_add_left hgap.le 1
    exact (ENNReal.ofReal_le_ofReal hreal).trans hh

end BalancedReturn


namespace BalancedDyadic

/-- Own recursive dyadic constant-gap code, on exactly r+1 letters. -/
def code : (r : ℕ) → ℕ → Fin (r + 1)
  | 0, _ => 0
  | r + 1, n => if n % 2 = 0 then 0 else (code r (n / 2)).succ

lemma constant_gap (r : ℕ) : ∀ c : Fin (r + 1), ∃ g t : ℕ,
    0 < g ∧ t < g ∧ ∀ n : ℕ, code r n = c ↔ n % g = t := by
  induction r with
  | zero =>
    intro c
    have hc : c = 0 := Fin.ext (by omega)
    refine ⟨1, 0, by decide, by decide, ?_⟩
    intro n
    simp [code, hc, Nat.mod_one]
  | succ r ih =>
    intro c
    refine Fin.cases ?_ (fun a => ?_) c
    · refine ⟨2, 0, by decide, by decide, fun n => ?_⟩
      by_cases hn : n % 2 = 0 <;> simp [code, hn]
    · obtain ⟨g, t, hg, ht, hs⟩ := ih a
      refine ⟨2 * g, 2 * t + 1, by omega, by omega, fun n => ?_⟩
      have hmod : n % (2 * g) = n % 2 + 2 * (n / 2 % g) := Nat.mod_mul
      have hn2 : n % 2 < 2 := Nat.mod_lt n (by decide)
      by_cases hn : n % 2 = 0
      · simp only [code, hn, ↓reduceIte, Ne.symm (Fin.succ_ne_zero _), false_iff]
        omega
      · have hn1 : n % 2 = 1 := by omega
        simp only [code, hn, ↓reduceIte, Fin.succ_inj]
        rw [hs]
        omega

lemma surjective (r : ℕ) : Function.Surjective (code r) := by
  intro c
  obtain ⟨g, t, hg, ht, hs⟩ := constant_gap r c
  exact ⟨t, (hs t).mpr (Nat.mod_eq_of_lt ht)⟩

/-- The rarest letter is a single residue class modulo the full dyadic
period. This will force reset counts in long coloured matching runs. -/
lemma rare_last (r n : ℕ) : code r n = Fin.last r ↔ n % 2 ^ r = 2 ^ r - 1 := by
  induction r generalizing n with
  | zero => simp [code, Nat.mod_one]
  | succ r ih =>
    have hpow : 0 < 2 ^ r := pow_pos (by decide) r
    have hlast : Fin.last (r + 1) = (Fin.last r).succ := rfl
    have hmod : n % (2 * 2 ^ r) = n % 2 + 2 * (n / 2 % 2 ^ r) := Nat.mod_mul
    have hn2 : n % 2 < 2 := Nat.mod_lt n (by decide)
    rw [pow_succ']
    rw [hlast]
    by_cases hn : n % 2 = 0
    · simp only [code, hn, ↓reduceIte, Ne.symm (Fin.succ_ne_zero _), false_iff]
      omega
    · have hn1 : n % 2 = 1 := by omega
      simp only [code, hn, ↓reduceIte, Fin.succ_inj]
      rw [ih]
      omega

end BalancedDyadic

namespace BalancedUpper
open BalancedCF
open Filter
open scoped Topology

lemma adjacent_decomposition (u v a b q p : ℤ)
    (hd : u * b - a * v = 1 ∨ u * b - a * v = -1) :
    ∃ A B : ℤ, q = A * u + B * v ∧ p = A * a + B * b := by
  rcases hd with hd | hd
  · exact BalancedSharpGap.unimodular_decomposition u v a b q p hd
  · obtain ⟨B, A, hq, hp⟩ := BalancedSharpGap.unimodular_decomposition v u b a q p (by linarith)
    exact ⟨A, B, by linarith, by linarith⟩

/-- Own elementary best-approximation strip argument in an adjacent
integer basis; no external continued-fraction optimality theorem. -/
lemma best_approximation (alpha s : ℝ) (u v a b q p : ℤ)
    (hs : s = 1 ∨ s = -1) (hu : 0 < u) (hv : 0 < v) (hq : 0 < q)
    (hd : u * b - a * v = 1 ∨ u * b - a * v = -1)
    (he : 0 < s * ((u : ℝ) * alpha - a))
    (hf : 0 < -s * ((v : ℝ) * alpha - b))
    (hsmall : |(q : ℝ) * alpha - p| < -s * ((v : ℝ) * alpha - b)) : u ≤ q := by
  obtain ⟨A, B, hQ, hP⟩ := adjacent_decomposition u v a b q p hd
  let e := s * ((u : ℝ) * alpha - a)
  let f := -s * ((v : ℝ) * alpha - b)
  have he0 : 0 < e := he
  have hf0 : 0 < f := hf
  have hQr : (q : ℝ) = (A : ℝ) * u + (B : ℝ) * v := by exact_mod_cast hQ
  have hPr : (p : ℝ) = (A : ℝ) * a + (B : ℝ) * b := by exact_mod_cast hP
  have herr : s * ((q : ℝ) * alpha - p) = (A : ℝ) * e - (B : ℝ) * f := by
    rw [hQr, hPr]
    dsimp [e, f]
    ring
  have habs : |s * ((q : ℝ) * alpha - p)| < f := by
    have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [abs_mul, hsabs, one_mul]
    exact hsmall
  have hbds := abs_lt.mp habs
  have hA : 1 ≤ A := by
    by_contra hn
    have hA0 : A ≤ 0 := by omega
    have hB : 1 ≤ B := by
      by_contra hnB
      have := mul_nonpos_of_nonpos_of_nonneg hA0 hu.le
      have := mul_nonpos_of_nonpos_of_nonneg (show B ≤ 0 by omega) hv.le
      omega
    have hAr : (A : ℝ) ≤ 0 := by exact_mod_cast hA0
    have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB
    have := mul_nonpos_of_nonpos_of_nonneg hAr he0.le
    have := mul_le_mul_of_nonneg_right hBr hf0.le
    linarith
  have hB : 0 ≤ B := by
    by_contra hn
    have hBm : B ≤ -1 := by omega
    have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA
    have hBr : (B : ℝ) ≤ -1 := by exact_mod_cast hBm
    have := mul_le_mul_of_nonneg_right hAr he0.le
    have := mul_le_mul_of_nonneg_right hBr hf0.le
    linarith
  have := mul_le_mul_of_nonneg_right hA hu.le
  have := mul_nonneg hB hv.le
  omega

noncomputable def alpha : ℝ := 2 - Real.goldenRatio

lemma alpha_bounds : 1 / 3 < alpha ∧ alpha < 1 / 2 := by
  dsimp [alpha]
  have h1 := Real.one_lt_goldenRatio
  have h2 := Real.goldenRatio_lt_two
  have hs := Real.goldenRatio_sq
  constructor <;> nlinarith

lemma alpha_irrational : Irrational alpha := by
  have hh := Real.goldenRatio_irrational.neg.add_intCast 2
  convert hh using 1 <;> simp only [alpha, Int.cast_ofNat] <;> ring

lemma alpha_floor : ⌊alpha⌋ = 0 := by
  apply Int.floor_eq_iff.mpr
  norm_num
  have := alpha_bounds
  constructor <;> linarith

lemma alpha_inv : alpha⁻¹ = Real.goldenRatio + 1 := by
  apply inv_eq_of_mul_eq_one_left
  dsimp [alpha]
  nlinarith [Real.goldenRatio_sq]

lemma alpha_tail (n : ℕ) : tail alpha (n + 2) = Real.goldenRatio := by
  induction n with
  | zero =>
    have hfirst : tail alpha 1 = Real.goldenRatio + 1 := by
      change (alpha - (⌊alpha⌋ : ℝ))⁻¹ = _
      rw [alpha_floor, Int.cast_zero, sub_zero, alpha_inv]
    change (tail alpha 1 - (⌊tail alpha 1⌋ : ℝ))⁻¹ = _
    rw [hfirst]
    have hf : ⌊Real.goldenRatio + 1⌋ = 2 := by
      apply Int.floor_eq_iff.mpr
      norm_num
      constructor <;> linarith [Real.one_lt_goldenRatio, Real.goldenRatio_lt_two]
    rw [hf, Int.cast_ofNat]
    have hi : Real.goldenRatio + 1 - 2 = Real.goldenRatio⁻¹ := by
      rw [Real.inv_goldenRatio]
      dsimp [Real.goldenRatio, Real.goldenConj]
      ring
    rw [hi, inv_inv]
  | succ n ih =>
    change (Int.fract (tail alpha (n + 2)))⁻¹ = _
    rw [ih]
    have hf : ⌊Real.goldenRatio⌋ = 1 := by
      apply Int.floor_eq_iff.mpr
      norm_num
      exact ⟨Real.one_lt_goldenRatio.le, Real.goldenRatio_lt_two⟩
    change (Real.goldenRatio - (⌊Real.goldenRatio⌋ : ℝ))⁻¹ = _
    rw [hf, Int.cast_one]
    have hi : Real.goldenRatio - 1 = Real.goldenRatio⁻¹ := by
      rw [Real.inv_goldenRatio]
      dsimp [Real.goldenRatio, Real.goldenConj]
      ring
    rw [hi, inv_inv]

lemma alpha_digits (n : ℕ) (hn : 1 ≤ n) : digit alpha n = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  change Nat.floor (tail alpha (1 + k + 1)) = 1
  rw [show 1 + k + 1 = k + 2 by omega, alpha_tail]
  apply Nat.floor_eq_iff (by linarith [Real.goldenRatio_pos]) |>.mpr
  norm_num
  exact ⟨Real.one_lt_goldenRatio.le, Real.goldenRatio_lt_two⟩

noncomputable def err (n : ℕ) : ℝ :=
  ((conv alpha n).q : ℝ) * alpha - (conv alpha n).p
noncomputable def abserr (n : ℕ) : ℝ := |err n|

lemma err_succ (n : ℕ) : err n = -Real.goldenRatio * err (n + 1) := by
  have hv := conv_value_identity alpha alpha_irrational (n + 1)
  rw [alpha_tail] at hv
  change alpha * ((conv alpha (n + 1)).q * Real.goldenRatio + (conv alpha n).q) =
    (conv alpha (n + 1)).p * Real.goldenRatio + (conv alpha n).p at hv
  dsimp [err]
  nlinarith

lemma abserr_succ (n : ℕ) : abserr (n + 1) = abserr n / Real.goldenRatio := by
  have h := congrArg abs (err_succ n)
  rw [abs_mul, abs_neg, abs_of_pos Real.goldenRatio_pos] at h
  apply (eq_div_iff Real.goldenRatio_ne_zero).mpr
  dsimp [abserr]
  nlinarith

lemma abserr_pos (n : ℕ) : 0 < abserr n := by
  apply abs_pos.mpr
  exact ((alpha_irrational.natCast_mul (conv_q_pos alpha alpha_irrational n).ne').sub_intCast _).ne_zero

lemma abserr_shift (n r : ℕ) : abserr (n + r) = abserr n / Real.goldenRatio ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [← Nat.add_assoc, abserr_succ, ih, div_div, pow_succ]

lemma abserr_zero : abserr 0 = alpha := by
  simp only [abserr, err, conv, alpha_floor, Nat.cast_one, Int.cast_zero, one_mul, sub_zero]
  exact abs_of_pos (by linarith [alpha_bounds.1])

lemma abserr_strictAnti : StrictAnti abserr := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [abserr_succ]
  exact div_lt_self (abserr_pos n) Real.one_lt_goldenRatio

lemma abserr_tendsto_zero : Tendsto abserr atTop (𝓝 0) := by
  have h := conv_error_tendsto_zero alpha alpha_irrational
  change Tendsto (fun n => |((conv alpha n).q : ℝ) * alpha - (conv alpha n).p|) atTop (𝓝 0)
  simpa only [abs_zero] using h.abs

end BalancedUpper

namespace BalancedUpper
open BalancedCF
open Filter
open scoped Topology

lemma adjacent_det_cases (n : ℕ) :
    ((conv alpha (n + 1)).q : ℤ) * (conv alpha n).p -
      (conv alpha (n + 1)).p * (conv alpha n).q = 1 ∨
    ((conv alpha (n + 1)).q : ℤ) * (conv alpha n).p -
      (conv alpha (n + 1)).p * (conv alpha n).q = -1 := by
  have hh := conv_determinant alpha (n + 1)
  change (conv alpha (n + 1)).p * ((conv alpha n).q : ℤ) -
    (conv alpha n).p * ((conv alpha (n + 1)).q : ℤ) = (-1 : ℤ) ^ (n + 1 + 1) at hh
  have hs : (-1 : ℤ) ^ (n + 1 + 1) = 1 ∨ (-1 : ℤ) ^ (n + 1 + 1) = -1 := by
    rw [neg_one_pow_eq_ite]
    split_ifs <;> simp
  rcases hs with hs | hs
  · exact Or.inr (by rw [hs] at hh; linarith)
  · exact Or.inl (by rw [hs] at hh; linarith)

lemma cf_best_approximation (n q : ℕ) (p : ℤ) (hq : 0 < q)
    (hsmall : |(q : ℝ) * alpha - p| < abserr n) :
    (conv alpha (n + 1)).q ≤ q := by
  have hu := conv_q_pos alpha alpha_irrational (n + 1)
  have hv := conv_q_pos alpha alpha_irrational n
  have hE := err_succ n
  have hphi := Real.goldenRatio_pos
  by_cases hsign : 0 < err (n + 1)
  · have hprev : err n < 0 := by nlinarith
    have hbound : |(q : ℝ) * alpha - p| < -err n := by
      simpa only [abserr, abs_of_neg hprev] using hsmall
    have hh := best_approximation alpha 1 ((conv alpha (n + 1)).q : ℤ) ((conv alpha n).q : ℤ)
      (conv alpha (n + 1)).p (conv alpha n).p (q : ℤ) p (Or.inl rfl)
      (by exact_mod_cast hu) (by exact_mod_cast hv) (by exact_mod_cast hq) (adjacent_det_cases n)
      (by simpa only [one_mul, Int.cast_natCast, err] using hsign)
      (by change 0 < -1 * err n; linarith)
      (by simpa only [Int.cast_natCast, neg_mul, one_mul, err] using hbound)
    exact_mod_cast hh
  · have hnext : err (n + 1) < 0 := by
      have hnz : err (n + 1) ≠ 0 := (abs_pos.mp (abserr_pos (n + 1)))
      exact lt_of_le_of_ne (not_lt.mp hsign) hnz
    have hprev : 0 < err n := by nlinarith
    have hbound : |(q : ℝ) * alpha - p| < err n := by
      simpa only [abserr, abs_of_pos hprev] using hsmall
    have hh := best_approximation alpha (-1) ((conv alpha (n + 1)).q : ℤ) ((conv alpha n).q : ℤ)
      (conv alpha (n + 1)).p (conv alpha n).p (q : ℤ) p (Or.inr rfl)
      (by exact_mod_cast hu) (by exact_mod_cast hv) (by exact_mod_cast hq) (adjacent_det_cases n)
      (by change 0 < -1 * err (n + 1); linarith)
      (by change 0 < -(-1) * err n; linarith)
      (by simpa only [Int.cast_natCast, neg_neg, one_mul, err] using hbound)
    exact_mod_cast hh

lemma conv_not_both_divisible (h n : ℕ) (hh : 2 ≤ h)
    (hp : (h : ℤ) ∣ (conv alpha n).p) (hq : h ∣ (conv alpha n).q) : False := by
  have hqZ : (h : ℤ) ∣ ((conv alpha n).q : ℤ) := by exact_mod_cast hq
  have hd : (h : ℤ) ∣ (-1 : ℤ) ^ (n + 1) := by
    rw [← conv_determinant]
    exact dvd_sub (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hqZ _)
  have hs : (-1 : ℤ) ^ (n + 1) = 1 ∨ (-1 : ℤ) ^ (n + 1) = -1 := by
    rw [neg_one_pow_eq_ite]
    split_ifs <;> simp
  have h1 : (h : ℤ) ∣ 1 := by
    rcases hs with hs | hs
    · rwa [hs] at hd
    · have := dvd_neg.mp (by simpa only [hs] using hd : (h : ℤ) ∣ -(1 : ℤ))
      exact this
  have hnat : h ∣ 1 := by exact_mod_cast h1
  have := Nat.le_of_dvd (by decide : 0 < 1) hnat
  omega

lemma irrational_same_error {q : ℕ} {p : ℤ} {n : ℕ}
    (heq : (q : ℝ) * alpha - p = err n) :
    q = (conv alpha n).q ∧ p = (conv alpha n).p := by
  have hlin : (((q : ℤ) - (conv alpha n).q : ℤ) : ℝ) * alpha =
      ((p - (conv alpha n).p : ℤ) : ℝ) := by
    push_cast
    dsimp [err] at heq
    linarith
  have hcoeff : (q : ℤ) - (conv alpha n).q = 0 := by
    by_contra hn
    exact ((alpha_irrational.intCast_mul hn).ne_int _) hlin
  have hq : q = (conv alpha n).q := by omega
  have hp : p = (conv alpha n).p := by
    rw [hq] at heq
    dsimp [err] at heq
    have hpR : (p : ℝ) = (conv alpha n).p := by linarith
    exact_mod_cast hpR
  exact ⟨hq, hp⟩

lemma reset_error_ne_level (h q n : ℕ) (p : ℤ) (hh : 2 ≤ h) (hq : 0 < q)
    (hdq : h ∣ q) (hdp : (h : ℤ) ∣ p) : |(q : ℝ) * alpha - p| ≠ abserr n := by
  intro heq
  have hsign := abs_eq_abs.mp heq
  rcases hsign with hsign | hsign
  · obtain ⟨hq', hp'⟩ := irrational_same_error hsign
    exact conv_not_both_divisible h n hh (by rwa [hp'] at hdp) (by rwa [hq'] at hdq)
  · have hsum : (((q : ℤ) + (conv alpha n).q : ℤ) : ℝ) * alpha =
        ((p + (conv alpha n).p : ℤ) : ℝ) := by
      dsimp [err] at hsign
      push_cast
      linarith
    have hn : (q : ℤ) + (conv alpha n).q ≠ 0 := by
      have := conv_q_pos alpha alpha_irrational n
      omega
    exact ((alpha_irrational.intCast_mul hn).ne_int _) hsum

lemma error_level (delta : ℝ) (hd0 : 0 < delta) (hda : delta < alpha)
    (hne : ∀ n : ℕ, delta ≠ abserr n) :
    ∃ n : ℕ, 1 ≤ n ∧ abserr n < delta ∧ delta < abserr (n - 1) := by
  have hev : ∀ᶠ n : ℕ in atTop, abserr n < delta :=
    (tendsto_order.mp abserr_tendsto_zero).2 delta hd0
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  have hex : ∃ n : ℕ, abserr n < delta := ⟨M, hM M le_rfl⟩
  let n := Nat.find hex
  have hn : abserr n < delta := Nat.find_spec hex
  have hn0 : 1 ≤ n := by
    by_contra hh
    have hz : n = 0 := by omega
    rw [hz, abserr_zero] at hn
    linarith
  have hprev : delta ≤ abserr (n - 1) := by
    have hh := Nat.find_min hex (show n - 1 < n by omega)
    exact le_of_not_gt hh
  exact ⟨n, hn0, hn, lt_of_le_of_ne hprev (hne _)⟩

end BalancedUpper

namespace BalancedReturn
open scoped ENNReal

lemma exponent_ratio_eq_ofReal (len p : ℕ) (hp : 0 < p) :
    (len : ℝ≥0∞) / p = ENNReal.ofReal ((len : ℝ) / p) := by
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hp)]
  simp

/-- Upper bounds must explicitly rule out the canonical infinite-total
critical-exponent branch, not merely control the large-period tail. -/
lemma asymptotic_upper_of_uniform_and_eventual {A : Type*} (w : ℕ → A)
    (C R : ℝ) (hR : 0 ≤ R)
    (hunif : ∀ i len p : ℕ, PeriodOn w i len p → (len : ℝ) / p ≤ C)
    (hevent : ∀ eps : ℝ, 0 < eps → ∃ N : ℕ, ∀ i len p : ℕ,
      N ≤ p → PeriodOn w i len p → (len : ℝ) / p ≤ R + eps) :
    asymptoticExponent w ≤ ENNReal.ofReal R := by
  classical
  have hsup : sSup (exponents w 0) ≤ ENNReal.ofReal C := by
    apply sSup_le
    rintro x ⟨i, len, p, _, hper, rfl⟩
    rw [exponent_ratio_eq_ofReal _ _ hper.1]
    exact ENNReal.ofReal_le_ofReal (hunif i len p hper)
  have hnot : sSup (exponents w 0) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsup
  have htail : ∀ eps : ℝ, 0 < eps → asymptoticExponent w ≤ ENNReal.ofReal (R + eps) := by
    intro eps heps
    obtain ⟨N, hN⟩ := hevent eps heps
    unfold asymptoticExponent
    rw [if_neg hnot]
    apply (iInf_le (fun M : ℕ => sSup (exponents w M)) N).trans
    apply sSup_le
    rintro x ⟨i, len, p, hpN, hper, rfl⟩
    rw [exponent_ratio_eq_ofReal _ _ hper.1]
    exact ENNReal.ofReal_le_ofReal (hN i len p hpN hper)
  have hfinite : asymptoticExponent w ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (htail 1 (by norm_num))
  apply (ENNReal.le_ofReal_iff_toReal_le hfinite hR).mpr
  apply le_of_forall_pos_le_add
  intro eps heps
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) (htail eps heps)

end BalancedReturn

namespace BalancedDyadic
open BalancedRepetitionThreshold

def left (r n : ℕ) : Fin ((r + 1) + (r + 1)) := (code r n).castAdd (r + 1)
def right (r n : ℕ) : Fin ((r + 1) + (r + 1)) := Fin.natAdd (r + 1) (code r n)
noncomputable def word (r : ℕ) (alpha : ℝ) : ℕ → Fin ((r + 1) + (r + 1)) :=
  colour (sturmian alpha) (left r) (right r)

lemma disjoint (r a b : ℕ) : left r a ≠ right r b := by
  intro h
  have hh := congrArg Fin.val h
  have hc := (code r a).isLt
  simp only [left, right, Fin.val_castAdd, Fin.val_natAdd] at hh
  omega

lemma balanced (r : ℕ) {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha < 1) :
    IsBalanced (word r alpha) := by
  apply colour_isBalanced_of_constantGap ha0 ha1
  intro c
  refine Fin.addCases (fun a => ?_) (fun a => ?_) c
  · obtain ⟨g, t, hg, ht, hs⟩ := constant_gap r a
    refine Or.inl ⟨?_, g, t, hg, ht, ?_⟩
    · intro m heq
      have hh := congrArg Fin.val heq
      have hlt := a.isLt
      simp only [right, Fin.val_natAdd, Fin.val_castAdd] at hh
      omega
    · intro n
      simpa only [left, Fin.castAdd_inj] using hs n
  · obtain ⟨g, t, hg, ht, hs⟩ := constant_gap r a
    refine Or.inr ⟨?_, g, t, hg, ht, ?_⟩
    · intro m heq
      have hh := congrArg Fin.val heq
      have hlt := (code r m).isLt
      simp only [left, Fin.val_natAdd, Fin.val_castAdd] at hh
      omega
    · intro n
      simpa only [right, Fin.natAdd_inj] using hs n

lemma word_surjective (r : ℕ) {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha < 1) :
    Function.Surjective (word r alpha) := by
  apply colour_usesAllLetters ha0 ha1
  intro c
  refine Fin.addCases (fun a => ?_) (fun a => ?_) c
  · obtain ⟨n, hn⟩ := surjective r a
    exact Or.inl ⟨n, by simp only [left, hn]⟩
  · obtain ⟨n, hn⟩ := surjective r a
    exact Or.inr ⟨n, by simp only [right, hn]⟩

lemma rare_match_reset (r a b : ℕ) (ha : code r a = Fin.last r)
    (heq : code r a = code r b) : (2 ^ r : ℤ) ∣ (b : ℤ) - a := by
  have hb := (rare_last r b).mp (heq.symm.trans ha)
  have ha' := (rare_last r a).mp ha
  exact Nat.ModEq.dvd (show Nat.ModEq (2 ^ r) a b from ha'.trans hb.symm)

end BalancedDyadic

namespace BalancedUpper
open BalancedRepetitionThreshold

lemma true_index_in_interval (u : ℕ → Bool) (i L t : ℕ)
    (hlo : countTrue u i ≤ t) (hhi : t < countTrue u (i + L)) :
    ∃ k < L, u (i + k) = true ∧ countTrue u (i + k) = t := by
  have hex : ∃ m : ℕ, t < countTrue u (i + m) := ⟨L, hhi⟩
  let m := Nat.find hex
  have hm : t < countTrue u (i + m) := Nat.find_spec hex
  have hmL : m ≤ L := Nat.find_min' hex hhi
  have hm0 : 0 < m := by
    by_contra hn
    have hz : m = 0 := by omega
    rw [hz, add_zero] at hm
    omega
  let k := m - 1
  have hkm : k < m := by omega
  have hk : countTrue u (i + k) ≤ t := by
    have := Nat.find_min hex hkm
    omega
  have hs : countTrue u (i + m) = countTrue u (i + k) + (if u (i + k) = true then 1 else 0) := by
    rw [show i + m = i + k + 1 by omega, countTrue_succ]
  have ht : u (i + k) = true := by
    by_contra hn
    simp [hn] at hs
    omega
  refine ⟨k, by omega, ht, ?_⟩
  simp only [ht, ↓reduceIte] at hs
  omega

lemma false_index_in_interval (u : ℕ → Bool) (i L t : ℕ)
    (hlo : countFalse u i ≤ t) (hhi : t < countFalse u (i + L)) :
    ∃ k < L, u (i + k) = false ∧ countFalse u (i + k) = t := by
  have hex : ∃ m : ℕ, t < countFalse u (i + m) := ⟨L, hhi⟩
  let m := Nat.find hex
  have hm : t < countFalse u (i + m) := Nat.find_spec hex
  have hmL : m ≤ L := Nat.find_min' hex hhi
  have hm0 : 0 < m := by
    by_contra hn
    have hz : m = 0 := by omega
    rw [hz, add_zero] at hm
    omega
  let k := m - 1
  have hkm : k < m := by omega
  have hk : countFalse u (i + k) ≤ t := by
    have := Nat.find_min hex hkm
    omega
  have hs : countFalse u (i + m) = countFalse u (i + k) + (if u (i + k) = false then 1 else 0) := by
    rw [show i + m = i + k + 1 by omega, countFalse_succ]
  have ht : u (i + k) = false := by
    by_contra hn
    simp [hn] at hs
    omega
  refine ⟨k, by omega, ht, ?_⟩
  simp only [ht, ↓reduceIte] at hs
  omega

lemma residue_in_interval (h s : ℕ) (hh : 0 < h) :
    ∃ t : ℕ, s ≤ t ∧ t < s + h ∧ t % h = h - 1 := by
  refine ⟨s + (h - 1 - s % h), by omega, ?_, ?_⟩
  · have := Nat.mod_lt s hh
    omega
  · have hs := Nat.mod_lt s hh
    rw [Nat.add_mod]
    have heq : s % h + (h - 1 - s % h) % h = h - 1 := by
      rw [Nat.mod_eq_of_lt (show h - 1 - s % h < h by omega)]
      omega
    rw [heq, Nat.mod_eq_of_lt (by omega)]

lemma many_counts {alpha : ℝ} (ha3 : 1 / 3 < alpha) (ha2 : alpha < 1 / 2)
    (h i L : ℕ) (hL : 3 * (h + 1) ≤ L) :
    countTrue (sturmian alpha) i + h ≤ countTrue (sturmian alpha) (i + L) ∧
    countFalse (sturmian alpha) i + h ≤ countFalse (sturmian alpha) (i + L) := by
  have ha0 : 0 < alpha := by linarith
  have ha1 : alpha < 1 := by linarith
  have hLR : 3 * ((h : ℝ) + 1) ≤ L := by exact_mod_cast hL
  have hLR0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hfloorT : (h : ℤ) ≤ ⌊(L : ℝ) * alpha⌋ := by
    apply Int.le_floor.mpr
    change (h : ℝ) ≤ (L : ℝ) * alpha
    have := mul_le_mul_of_nonneg_left ha3.le hLR0
    nlinarith
  have hfloorF : (h : ℤ) ≤ (L : ℤ) - ⌊(L : ℝ) * alpha⌋ - 1 := by
    have hf := Int.floor_le ((L : ℝ) * alpha)
    have hm := mul_le_mul_of_nonneg_left ha2.le hLR0
    have hR : (h : ℝ) ≤ (L : ℝ) - (⌊(L : ℝ) * alpha⌋ : ℝ) - 1 := by nlinarith
    exact_mod_cast hR
  have hT := (sturmian_interval_countTrue_bounds ha0 ha1 i L).1
  have hF := (sturmian_interval_countFalse_bounds ha0 ha1 i L).1
  have hcT := countTrue_interval (sturmian alpha) i L
  have hcF := countFalse_interval (sturmian alpha) i L
  omega

lemma long_match_resets (r : ℕ) {alpha : ℝ} (ha3 : 1 / 3 < alpha) (ha2 : alpha < 1 / 2)
    (p i L : ℕ) (hL : 3 * (2 ^ r + 1) ≤ L) (m : ℤ)
    (hsmall : |(p : ℝ) * alpha - m| < alpha)
    (hrun : ∀ k < L, BalancedDyadic.word r alpha (i + k) = BalancedDyadic.word r alpha (i + k + p)) :
    (2 ^ r : ℤ) ∣ m ∧ (2 ^ r : ℤ) ∣ (p : ℤ) - m := by
  have ha0 : 0 < alpha := by linarith
  have hh : 0 < 2 ^ r := pow_pos (by decide) r
  have hcounts := many_counts ha3 ha2 (2 ^ r) i L hL
  obtain ⟨t, ht0, ht1, ht2⟩ := residue_in_interval (2 ^ r) (countTrue (sturmian alpha) i) hh
  obtain ⟨kt, hkt, hut, hct⟩ := true_index_in_interval (sturmian alpha) i L t ht0 (by omega)
  have hmt := colour_match_implies (BalancedDyadic.disjoint r) (hrun kt hkt)
  obtain ⟨_, htm, _⟩ := sturmian_match_counts_of_small_dist ha0 ha2 hsmall hmt.1
  have hcodeT : BalancedDyadic.code r (countTrue (sturmian alpha) (i + kt)) =
      BalancedDyadic.code r (countTrue (sturmian alpha) (i + kt + p)) := by
    exact Fin.castAdd_injective _ _ (hmt.2.1 hut)
  have hdT := BalancedDyadic.rare_match_reset r _ _ ((BalancedDyadic.rare_last _ _).mpr (by rw [hct]; exact ht2)) hcodeT
  obtain ⟨f, hf0, hf1, hf2⟩ := residue_in_interval (2 ^ r) (countFalse (sturmian alpha) i) hh
  obtain ⟨kf, hkf, huf, hcf⟩ := false_index_in_interval (sturmian alpha) i L f hf0 (by omega)
  have hmf := colour_match_implies (BalancedDyadic.disjoint r) (hrun kf hkf)
  obtain ⟨_, _, hfm⟩ := sturmian_match_counts_of_small_dist ha0 ha2 hsmall hmf.1
  have hcodeF : BalancedDyadic.code r (countFalse (sturmian alpha) (i + kf)) =
      BalancedDyadic.code r (countFalse (sturmian alpha) (i + kf + p)) := by
    exact Fin.natAdd_injective _ _ (hmf.2.2 huf)
  have hdF := BalancedDyadic.rare_match_reset r _ _ ((BalancedDyadic.rare_last _ _).mpr (by rw [hcf]; exact hf2)) hcodeF
  exact ⟨by rwa [htm] at hdT, by rwa [hfm] at hdF⟩

end BalancedUpper

namespace BalancedUpper
open BalancedCF BalancedRepetitionThreshold
open Filter
open scoped Topology

lemma cf_run_bound (p i L k : ℕ) (m : ℤ) (hL : 1 ≤ L)
    (hlo : abserr k < |(p : ℝ) * alpha - m|)
    (hsmall : |(p : ℝ) * alpha - m| < alpha)
    (hrun : ∀ j < L, sturmian alpha (i + j) = sturmian alpha (i + j + p)) :
    L + 2 ≤ (conv alpha k).q + (conv alpha (k + 1)).q := by
  have ha0 : 0 < alpha := by linarith [alpha_bounds.1]
  have hdelta : 0 < |(p : ℝ) * alpha - m| := (abserr_pos k).trans hlo
  have hnext : abserr (k + 1) < |(p : ℝ) * alpha - m| :=
    (abserr_strictAnti (Nat.lt_succ_self k)).trans hlo
  have hrec := err_succ k
  by_cases he : 0 < err k
  · have hn : err (k + 1) < 0 := by nlinarith [Real.goldenRatio_pos]
    apply sturmian_three_gap_run_bound_sym ha0 alpha_bounds.2 (sgn := 1) (Or.inl rfl) hL hdelta hsmall
      (conv_q_pos alpha alpha_irrational k) (conv_q_pos alpha alpha_irrational (k + 1))
      (pa := (conv alpha k).p) (pb := (conv alpha (k + 1)).p)
    · constructor
      · simpa only [one_mul, err] using he
      · simpa only [one_mul, err] using (lt_of_le_of_lt (le_abs_self (err k)) hlo)
    · constructor
      · change 0 < -1 * err (k + 1)
        linarith
      · simpa only [neg_mul, one_mul, err] using (lt_of_le_of_lt (neg_le_abs (err (k + 1))) hnext)
    · exact hrun
  · have he' : err k < 0 := lt_of_le_of_ne (not_lt.mp he) (abs_pos.mp (abserr_pos k))
    have hn : 0 < err (k + 1) := by nlinarith [Real.goldenRatio_pos]
    apply sturmian_three_gap_run_bound_sym ha0 alpha_bounds.2 (sgn := -1) (Or.inr rfl) hL hdelta hsmall
      (conv_q_pos alpha alpha_irrational k) (conv_q_pos alpha alpha_irrational (k + 1))
      (pa := (conv alpha k).p) (pb := (conv alpha (k + 1)).p)
    · constructor
      · change 0 < -1 * err k
        linarith
      · simpa only [neg_one_mul, err] using (lt_of_le_of_lt (neg_le_abs (err k)) hlo)
    · constructor
      · simpa only [neg_neg, one_mul, err] using hn
      · simpa only [neg_neg, one_mul, err] using (lt_of_le_of_lt (le_abs_self (err (k + 1))) hnext)
    · exact hrun

lemma long_match_level (r s p i L : ℕ) (hr : 1 ≤ r) (hp : 0 < p)
    (hL : 3 * (2 ^ r + 1) ≤ L)
    (hlower : Real.goldenRatio ^ (s + 1) ≤ ((2 ^ r : ℕ) : ℝ))
    (hrun : ∀ k < L, BalancedDyadic.word r alpha (i + k) = BalancedDyadic.word r alpha (i + k + p)) :
    ∃ k : ℕ, 1 ≤ k ∧ L + 2 ≤ (conv alpha k).q + (conv alpha (k + 1)).q ∧
      2 ^ r * (conv alpha (k + s + 1)).q ≤ p := by
  have hpow0 : 0 < 2 ^ r := pow_pos (by decide) r
  have hbinary : ∀ k < L, sturmian alpha (i + k) = sturmian alpha (i + k + p) := by
    intro k hk
    exact (colour_match_implies (BalancedDyadic.disjoint r) (hrun k hk)).1
  obtain ⟨m, hm⟩ := exists_nearest_int ((p : ℝ) * alpha)
  have hsmall : |(p : ℝ) * alpha - m| < alpha := by
    by_contra hn
    have hshort := sturmian_run_lt_of_large_dist (by linarith [alpha_bounds.1]) alpha_bounds.2
      (p := p) (i := i) (r := L) (K := 3) (m := m)
      (by norm_num only [Nat.cast_ofNat]; nlinarith [alpha_bounds.1]) (le_of_not_gt hn) hm hbinary
    omega
  have hdelta : 0 < |(p : ℝ) * alpha - m| := by
    apply abs_pos.mpr
    exact ((alpha_irrational.natCast_mul hp.ne').sub_intCast m).ne_zero
  obtain ⟨hdm, hdf⟩ := long_match_resets r alpha_bounds.1 alpha_bounds.2 p i L hL m hsmall hrun
  have hdpZ : (2 ^ r : ℤ) ∣ (p : ℤ) := by
    have hh := dvd_add hdm hdf
    simpa only [add_sub_cancel] using hh
  have hdp : 2 ^ r ∣ p := by exact_mod_cast hdpZ
  have hh : 2 ≤ 2 ^ r := by
    have hh := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr
    simpa only [pow_one] using hh
  obtain ⟨k, hk, hek, heprev⟩ := error_level _ hdelta hsmall
    (fun n => reset_error_ne_level (2 ^ r) p n m hh hp hdp hdm)
  have hrunbound := cf_run_bound p i L k m (by omega) hek hsmall hbinary
  obtain ⟨q, hpq⟩ := hdp
  obtain ⟨a, hma⟩ := hdm
  have hq : 0 < q := by nlinarith [pow_pos (by decide : 0 < 2) r]
  have hhR : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
  have herrscale : |(p : ℝ) * alpha - m| = ((2 ^ r : ℕ) : ℝ) * |(q : ℝ) * alpha - a| := by
    rw [hpq, hma]
    push_cast
    rw [show (2 : ℝ) ^ r * (q : ℝ) * alpha - (2 : ℝ) ^ r * (a : ℝ) =
      (2 : ℝ) ^ r * ((q : ℝ) * alpha - a) by ring, abs_mul, abs_of_pos (pow_pos (by norm_num) r)]
  have hquot : |(q : ℝ) * alpha - a| = |(p : ℝ) * alpha - m| / ((2 ^ r : ℕ) : ℝ) := by
    apply (eq_div_iff hhR.ne').mpr
    rw [herrscale]
    ring
  have hnext : |(q : ℝ) * alpha - a| < abserr (k + s) := by
    rw [hquot]
    calc
      _ < abserr (k - 1) / ((2 ^ r : ℕ) : ℝ) := div_lt_div_of_pos_right heprev hhR
      _ ≤ abserr (k - 1) / Real.goldenRatio ^ (s + 1) :=
        div_le_div_of_nonneg_left (abserr_pos _).le (pow_pos Real.goldenRatio_pos _) hlower
      _ = abserr (k + s) := by
        rw [← abserr_shift]
        congr 1
        omega
  have hbest := cf_best_approximation (k + s) q a hq hnext
  refine ⟨k, hk, hrunbound, ?_⟩
  rw [hpq]
  exact Nat.mul_le_mul_left _ hbest

lemma q_mono : Monotone (fun k : ℕ => (conv alpha k).q) :=
  monotone_nat_of_le_succ (conv_q_succ_le alpha alpha_irrational)

lemma q_next_le_twice (k : ℕ) (hk : 1 ≤ k) :
    (conv alpha (k + 1)).q ≤ 2 * (conv alpha k).q := by
  change digit alpha k * (conv alpha k).q + (conv alpha k).qp ≤ _
  rw [alpha_digits k hk, one_mul]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 j]
  change (conv alpha (j + 1)).q + (conv alpha j).q ≤ _
  have hh : (conv alpha j).q ≤ (conv alpha (j + 1)).q := q_mono (show j ≤ j + 1 by omega)
  omega

end BalancedUpper

namespace BalancedUpper
open BalancedCF
open Filter
open scoped Topology

lemma run_ratio_limit (h s : ℕ) (hh : 0 < h) :
    Tendsto (fun k : ℕ => (((conv alpha k).q + (conv alpha (k + 1)).q : ℕ) : ℝ) /
      ((h * (conv alpha (k + s + 1)).q : ℕ) : ℝ)) atTop
      (𝓝 (Real.goldenRatio / ((h : ℝ) * Real.goldenRatio ^ s))) := by
  have hones : ∀ n : ℕ, 1 ≤ n → digit alpha n = 1 := alpha_digits
  have hr := (ratio_tendsto_golden_of_ones alpha alpha_irrational 1 hones).comp (tendsto_add_atTop_nat 1)
  have hnum : Tendsto (fun k : ℕ => 1 + ratio alpha (k + 1)) atTop (𝓝 Real.goldenRatio) := by
    have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add hr
    have heq : (1 : ℝ) + (Real.goldenRatio - 1) = Real.goldenRatio := by ring
    simpa only [heq, Function.comp_def] using hh
  have hshift := (q_shift_ratio_tendsto_golden_of_ones alpha alpha_irrational 1 s hones).comp (tendsto_add_atTop_nat 1)
  have hden := hshift.const_mul (h : ℝ)
  have hNZ : (h : ℝ) * Real.goldenRatio ^ s ≠ 0 := by positivity
  have hlim := hnum.div hden hNZ
  apply hlim.congr'
  apply Filter.Eventually.of_forall
  intro k
  change (1 + ratio alpha (k + 1)) /
      ((h : ℝ) * (((conv alpha (k + 1 + s)).q : ℝ) / (conv alpha (k + 1)).q)) = _
  simp only [ratio, Nat.cast_mul, Nat.cast_add]
  change (1 + ((conv alpha k).q : ℝ) / (conv alpha (k + 1)).q) /
      ((h : ℝ) * (((conv alpha (k + 1 + s)).q : ℝ) / (conv alpha (k + 1)).q)) = _
  rw [show k + s + 1 = k + 1 + s by omega]
  have hq : ((conv alpha (k + 1)).q : ℝ) ≠ 0 := by exact_mod_cast (conv_q_pos alpha alpha_irrational (k + 1)).ne'
  have hq' : ((conv alpha (k + 1 + s)).q : ℝ) ≠ 0 := by exact_mod_cast (conv_q_pos alpha alpha_irrational (k + 1 + s)).ne'
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp [hq, hq', hh']
  <;> ring

end BalancedUpper

namespace BalancedUpper
open BalancedCF
open Filter
open scoped Topology

lemma long_run_le_three_period (r s p i L : ℕ) (hr : 1 ≤ r) (hp : 0 < p)
    (hL : 3 * (2 ^ r + 1) ≤ L)
    (hlower : Real.goldenRatio ^ (s + 1) ≤ ((2 ^ r : ℕ) : ℝ))
    (hrun : ∀ j < L, BalancedDyadic.word r alpha (i + j) = BalancedDyadic.word r alpha (i + j + p)) :
    L ≤ 3 * p := by
  obtain ⟨k, hk, hlen, hper⟩ := long_match_level r s p i L hr hp hL hlower hrun
  have hq1 := q_next_le_twice k hk
  have hqmono : (conv alpha k).q ≤ (conv alpha (k + s + 1)).q := q_mono (show k ≤ k + s + 1 by omega)
  have hh : 1 ≤ 2 ^ r := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  have hqmul : (conv alpha (k + s + 1)).q ≤ 2 ^ r * (conv alpha (k + s + 1)).q := by
    nlinarith
  omega

lemma period_ratio_split (len p L : ℕ) (hp : 0 < p) (heq : len = p + L) :
    (len : ℝ) / p = 1 + (L : ℝ) / p := by
  rw [heq, Nat.cast_add, add_div, div_self (Nat.cast_ne_zero.mpr hp.ne')]

lemma uniform_exponent_bound (r s : ℕ) (hr : 1 ≤ r)
    (hlower : Real.goldenRatio ^ (s + 1) ≤ ((2 ^ r : ℕ) : ℝ)) :
    ∀ i len p : ℕ, BalancedReturn.PeriodOn (BalancedDyadic.word r alpha) i len p →
      (len : ℝ) / p ≤ 4 + (3 * (2 ^ r + 1) : ℕ) := by
  intro i len p hper
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hper.1
  by_cases hlen : p ≤ len
  · let L := len - p
    have heq : len = p + L := by dsimp [L]; omega
    have hrun : ∀ j < L, BalancedDyadic.word r alpha (i + j) = BalancedDyadic.word r alpha (i + j + p) := by
      intro j hj
      apply hper.2
      dsimp [L] at hj
      omega
    rw [period_ratio_split len p L hper.1 heq]
    by_cases hL : 3 * (2 ^ r + 1) ≤ L
    · have hthree := long_run_le_three_period r s p i L hr hper.1 hL hlower hrun
      have hR : (L : ℝ) / p ≤ 3 := (div_le_iff₀ hpR).mpr (by exact_mod_cast hthree)
      have hC : (0 : ℝ) ≤ ((3 * (2 ^ r + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hper.1
      have hLC : (L : ℝ) ≤ ((3 * (2 ^ r + 1) : ℕ) : ℝ) := by exact_mod_cast (show L ≤ 3 * (2 ^ r + 1) by omega)
      have hC : (0 : ℝ) ≤ ((3 * (2 ^ r + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hR : (L : ℝ) / p ≤ ((3 * (2 ^ r + 1) : ℕ) : ℝ) := by
        apply (div_le_iff₀ hpR).mpr
        nlinarith
      linarith
  · have hR : (len : ℝ) / p ≤ 1 := (div_le_one hpR).mpr (by exact_mod_cast (show len ≤ p by omega))
    have hC : (0 : ℝ) ≤ ((3 * (2 ^ r + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith

lemma eventual_exponent_bound (r s : ℕ) (hr : 1 ≤ r)
    (hlower : Real.goldenRatio ^ (s + 1) ≤ ((2 ^ r : ℕ) : ℝ)) :
    ∀ eps : ℝ, 0 < eps → ∃ N : ℕ, ∀ i len p : ℕ, N ≤ p →
      BalancedReturn.PeriodOn (BalancedDyadic.word r alpha) i len p →
      (len : ℝ) / p ≤ 1 + Real.goldenRatio / (((2 ^ r : ℕ) : ℝ) * Real.goldenRatio ^ s) + eps := by
  intro eps heps
  let B := Real.goldenRatio / (((2 ^ r : ℕ) : ℝ) * Real.goldenRatio ^ s)
  have hB : 0 < B := by dsimp [B]; positivity
  have hratio := run_ratio_limit (2 ^ r) s (pow_pos (by decide) r)
  have hev : ∀ᶠ k : ℕ in atTop,
      (((conv alpha k).q + (conv alpha (k + 1)).q : ℕ) : ℝ) /
        ((2 ^ r * (conv alpha (k + s + 1)).q : ℕ) : ℝ) < B + eps :=
    (tendsto_order.mp hratio).2 (B + eps) (by linarith)
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  let M := 3 * (2 ^ r + 1) + (conv alpha K).q + (conv alpha (K + 1)).q
  obtain ⟨N, hN⟩ := exists_nat_gt ((M : ℝ) / eps)
  have hNp : 0 < N := by
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have := div_nonneg hM0 heps.le
    have hN0 : (0 : ℝ) < N := lt_of_le_of_lt this hN
    exact_mod_cast hN0
  refine ⟨N, ?_⟩
  intro i len p hpN hper
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hper.1
  have hsmallM : (M : ℝ) / p < eps := by
    apply (div_lt_iff₀ hpR).mpr
    have hNM : (M : ℝ) < (N : ℝ) * eps := (div_lt_iff₀ heps).mp hN
    have hNP : (N : ℝ) ≤ p := by exact_mod_cast hpN
    nlinarith
  by_cases hlen : p ≤ len
  · let L := len - p
    have heq : len = p + L := by dsimp [L]; omega
    have hrun : ∀ j < L, BalancedDyadic.word r alpha (i + j) = BalancedDyadic.word r alpha (i + j + p) := by
      intro j hj
      apply hper.2
      dsimp [L] at hj
      omega
    rw [period_ratio_split len p L hper.1 heq]
    by_cases hL : 3 * (2 ^ r + 1) ≤ L
    · obtain ⟨k, hk, hmatch, hreset⟩ := long_match_level r s p i L hr hper.1 hL hlower hrun
      by_cases hkK : K ≤ k
      · have hlenR : (L : ℝ) ≤ (((conv alpha k).q + (conv alpha (k + 1)).q : ℕ) : ℝ) := by
          exact_mod_cast (show L ≤ (conv alpha k).q + (conv alpha (k + 1)).q by omega)
        have hresetR : ((2 ^ r * (conv alpha (k + s + 1)).q : ℕ) : ℝ) ≤ p := by exact_mod_cast hreset
        have hdpos : (0 : ℝ) < ((2 ^ r * (conv alpha (k + s + 1)).q : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos (pow_pos (by decide : 0 < 2) r) (conv_q_pos alpha alpha_irrational _)
        have hfrac : (L : ℝ) / p ≤
            (((conv alpha k).q + (conv alpha (k + 1)).q : ℕ) : ℝ) /
              ((2 ^ r * (conv alpha (k + s + 1)).q : ℕ) : ℝ) :=
          (div_le_div_of_nonneg_right hlenR hpR.le).trans
            (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hdpos hresetR)
        have hbound := hK k hkK
        dsimp [B] at hB hbound
        linarith
      · have hq : (conv alpha k).q ≤ (conv alpha K).q := q_mono (show k ≤ K by omega)
        have hq' : (conv alpha (k + 1)).q ≤ (conv alpha (K + 1)).q := q_mono (show k + 1 ≤ K + 1 by omega)
        have hLM : L ≤ M := by dsimp [M]; omega
        have hfrac : (L : ℝ) / p ≤ (M : ℝ) / p :=
          div_le_div_of_nonneg_right (by exact_mod_cast hLM) hpR.le
        dsimp [B] at hB
        linarith
    · have hLM : L ≤ M := by dsimp [M]; omega
      have hfrac : (L : ℝ) / p ≤ (M : ℝ) / p :=
        div_le_div_of_nonneg_right (by exact_mod_cast hLM) hpR.le
      dsimp [B] at hB
      linarith
  · have hfrac : (len : ℝ) / p ≤ 1 := (div_le_one hpR).mpr (by exact_mod_cast (show len ≤ p by omega))
    dsimp [B] at hB
    linarith

lemma dyadic_fibonacci_asymptotic_upper (r s : ℕ) (hr : 1 ≤ r)
    (hlower : Real.goldenRatio ^ (s + 1) ≤ ((2 ^ r : ℕ) : ℝ)) :
    BalancedReturn.asymptoticExponent (BalancedDyadic.word r alpha) ≤
      ENNReal.ofReal (1 + Real.goldenRatio / (((2 ^ r : ℕ) : ℝ) * Real.goldenRatio ^ s)) := by
  apply BalancedReturn.asymptotic_upper_of_uniform_and_eventual _ (4 + (3 * (2 ^ r + 1) : ℕ)) _
    (by positivity)
  · exact uniform_exponent_bound r s hr hlower
  · exact eventual_exponent_bound r s hr hlower

end BalancedUpper

namespace BalancedRoot
open scoped ENNReal
open OMA.S_arxiv_2211_11877

lemma balanced_of_generic {d : ℕ} {w : ℕ → Fin d}
    (hw : BalancedRepetitionThreshold.IsBalanced w) : Balanced w := by
  intro i j L a
  have hh := (abs_le.mp (hw a L i j)).2
  rw [BalancedRepetitionThreshold.count_factor_eq_card_filter,
    BalancedRepetitionThreshold.count_factor_eq_card_filter] at hh
  change ((Finset.range L).filter (fun k => w (i + k) = a)).card ≤
    ((Finset.range L).filter (fun k => w (j + k) = a)).card + 1
  omega

lemma oneBalanced_of_canonical {d : ℕ} {w : ℕ → Fin d} (hw : Balanced w) :
    BalancedFrequency.OneBalanced w := by
  intro a i j L
  exact hw i j L a

lemma threshold_eq_at_good_parameters (r s : ℕ) (hr : 1 ≤ r)
    (hlower : Real.goldenRatio ^ (s + 1) ≤ ((2 ^ r : ℕ) : ℝ))
    (hupper : ((2 ^ r : ℕ) : ℝ) < Real.goldenRatio ^ (s + 2))
    (hgap : Real.goldenRatio / (((2 ^ r : ℕ) : ℝ) * Real.goldenRatio ^ s) <
      ((8 : ℝ) / 3) / (((2 ^ r : ℕ) : ℝ)) ^ 2) :
    threshold (2 * (r + 1)) =
      ENNReal.ofReal (1 + Real.goldenRatio / (((2 ^ r : ℕ) : ℝ) * Real.goldenRatio ^ s)) := by
  rw [two_mul]
  apply le_antisymm
  · let w := BalancedDyadic.word r BalancedUpper.alpha
    have ha0 : 0 < BalancedUpper.alpha := by linarith [BalancedUpper.alpha_bounds.1]
    have ha1 : BalancedUpper.alpha < 1 := by linarith [BalancedUpper.alpha_bounds.2]
    have hm : asymptoticExponent w ∈ {x : ℝ≥0∞ | ∃ v : ℕ → Fin ((r + 1) + (r + 1)),
        Function.Surjective v ∧ Balanced v ∧ x = asymptoticExponent v} :=
      ⟨w, BalancedDyadic.word_surjective r ha0 ha1,
        balanced_of_generic (BalancedDyadic.balanced r ha0 ha1), rfl⟩
    have hInf : threshold ((r + 1) + (r + 1)) ≤ asymptoticExponent w := sInf_le hm
    apply hInf.trans
    change BalancedReturn.asymptoticExponent (BalancedDyadic.word r BalancedUpper.alpha) ≤ _
    exact BalancedUpper.dyadic_fibonacci_asymptotic_upper r s hr hlower
  · apply le_sInf
    rintro x ⟨w, _, hw, rfl⟩
    change _ ≤ BalancedReturn.asymptoticExponent w
    have hcard : Fintype.card (Fin ((r + 1) + (r + 1))) ≤ 2 * (r + 1) := by
      simp only [Fintype.card_fin]
      omega
    have hup : ((2 : ℕ) : ℝ) ^ ((r + 1) - 1) < Real.goldenRatio ^ (s + 2) := by
      simpa only [Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat] using hupper
    have hgap' : Real.goldenRatio / (((2 : ℕ) ^ ((r + 1) - 1) : ℝ) * Real.goldenRatio ^ s) <
        ((8 : ℝ) / 3) / (((2 : ℕ) ^ ((r + 1) - 1) : ℝ)) ^ 2 := by
      simpa only [Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat] using hgap
    have hl := BalancedReturn.balanced_root_lower_at_good_parameters (r + 1) s (by omega)
      hcard hup hgap' w (oneBalanced_of_canonical hw)
    simpa only [Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat] using hl

lemma target_coefficient (s : ℕ) (N : ℤ) (hs : (s : ℤ) = N) (h : ℝ) (hh : h ≠ 0) :
    Real.goldenRatio / (h * Real.goldenRatio ^ s) =
      1 / (h * Real.goldenRatio ^ (N - 1)) := by
  rw [← hs, zpow_sub₀ Real.goldenRatio_ne_zero, zpow_natCast, zpow_one]
  field_simp [hh, Real.goldenRatio_ne_zero, pow_ne_zero s Real.goldenRatio_ne_zero]

/-- Whole-root sharpness, using the new lower argument and explicit
Fibonacci-colouring upper construction. The canonical theorem follows. -/
lemma sharpness :
    ∀ D : ℕ, ∃ delta : ℕ, D ≤ delta ∧ 1 ≤ delta ∧
      ∃ N : ℤ, phi ^ (N + 1) ≤ (2 : ℝ) ^ (delta - 1) ∧
        (2 : ℝ) ^ (delta - 1) < phi ^ (N + 2) ∧
        threshold (2 * delta) =
          ENNReal.ofReal (1 + 1 / ((2 : ℝ) ^ (delta - 1) * phi ^ (N - 1))) := by
  intro D
  obtain ⟨delta, hD, hd1, N, hN, hlo, hhi, hgap⟩ :=
    BalancedReturn.root_parameters_with_gap (max D 3)
  have hd3 : 3 ≤ delta := (le_max_right D 3).trans hD
  let s := N.toNat
  have hs : (s : ℤ) = N := Int.toNat_of_nonneg hN
  have hlow : Real.goldenRatio ^ (s + 1) ≤ (2 : ℝ) ^ (delta - 1) := by
    have he : N + 1 = ((s + 1 : ℕ) : ℤ) := by omega
    simpa only [he, zpow_natCast] using hlo
  have hupp : (2 : ℝ) ^ (delta - 1) < Real.goldenRatio ^ (s + 2) := by
    have he : N + 2 = ((s + 2 : ℕ) : ℤ) := by omega
    simpa only [he, zpow_natCast] using hhi
  have hpow : (2 : ℝ) ^ (delta - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hcoef := target_coefficient s N hs ((2 : ℝ) ^ (delta - 1)) hpow
  have hG : Real.goldenRatio / ((2 : ℝ) ^ (delta - 1) * Real.goldenRatio ^ s) <
      ((8 : ℝ) / 3) / ((2 : ℝ) ^ (delta - 1)) ^ 2 := by
    apply (lt_div_iff₀ (sq_pos_of_ne_zero hpow)).mpr
    rw [hcoef]
    simpa only [mul_comm] using hgap
  have hEq := threshold_eq_at_good_parameters (delta - 1) s (by omega)
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hlow)
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hupp)
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hG)
  have hdelta : delta - 1 + 1 = delta := by omega
  rw [hdelta] at hEq
  refine ⟨delta, (le_max_left D 3).trans hD, hd1, N, hlo, hhi, ?_⟩
  change threshold (2 * delta) = ENNReal.ofReal (1 + 1 / ((2 : ℝ) ^ (delta - 1) * Real.goldenRatio ^ (N - 1)))
  rw [hEq]
  congr 1
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using congrArg (fun x : ℝ => 1 + x) hcoef

end BalancedRoot

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_11877.main := by
  exact BalancedRoot.sharpness
