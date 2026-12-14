/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @retiredrats (upstream commit 6a666368891404143f4bc90bc4189c3a91aef35e).
Proof from @apullin (PR #195793, commit f14a64edc174533587c6937c1a047ae879247de1).
Source: https://github.com/apullin/open-math-agents/blob/f14a64edc174533587c6937c1a047ae879247de1/proofs/arxiv-2507.05417.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_2507_05417

-- Problem: Invertibility for non-Hermitian and symmetric random band matrices with sublinear bandwidth and discrete entries
-- Upstream: OMA.S_arxiv_2507_05417.main, the independent entries case of Yi Han, arXiv:2507.05417v2, Remark 1.7
-- Credit: @apullin

open scoped BigOperators Pointwise
open Finset Function

namespace BandInvertibility

noncomputable section
open Classical

private def prob {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ :=
  𝔼 x : Ω, if P x then (1 : ℝ) else 0

private lemma prob_nonneg {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : 0 ≤ prob P := by
  apply Finset.expect_nonneg
  intro x _
  split <;> norm_num

private lemma prob_mono {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop}
    (h : ∀ x, P x → Q x) : prob P ≤ prob Q := by
  apply Finset.expect_le_expect
  intro x _
  by_cases hx : P x
  · simp [hx, h _ hx]
  · by_cases hq : Q x <;> simp [hx, hq]

private lemma prob_union {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (P : ι → Ω → Prop) :
    prob (fun x => ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, prob (P i) := by
  unfold prob
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro x _
  split_ifs with hx
  · obtain ⟨i, hi, hix⟩ := hx
    exact le_trans (by simp [hix]) (Finset.single_le_sum (fun j _ => by split <;> norm_num) hi)
  · exact Finset.sum_nonneg fun j _ => by split <;> norm_num

private lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (e : Ω ≃ Ω') (P : Ω' → Prop) : prob (fun x => P (e x)) = prob P := by
  exact Fintype.expect_equiv e _ _ fun _ => rfl

private lemma prob_product {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (P : Ω → Ω' → Prop) :
    prob (fun x : Ω × Ω' => P x.1 x.2) = 𝔼 x : Ω, prob (P x) := by
  unfold prob
  rw [← Finset.expect_product', Finset.univ_product_univ]

private lemma prob_eq_card {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    prob P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by
  rw [prob, Fintype.expect_eq_sum_div_card, ← Finset.sum_filter]
  simp

private lemma expect_pi_prod {ι C K : Type*} [Fintype ι] [DecidableEq ι] [Fintype C] [Field K]
    [CharZero K] (f : ι → C → K) :
    (𝔼 x : ι → C, ∏ i, f i (x i)) = ∏ i, (𝔼 a : C, f i a) := by
  classical
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Nat.cast_pow, div_eq_mul_inv,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, inv_pow, Fintype.prod_sum]

private lemma prob_forall {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] (P : ι → Ω → Prop) :
    prob (fun x : ι → Ω => ∀ i, P i (x i)) = ∏ i, prob (P i) := by
  simp only [prob]
  rw [← expect_pi_prod]
  apply Finset.expect_congr rfl
  intro x _
  by_cases hx : ∀ i, P i (x i)
  · simp [hx]
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    rw [if_neg (fun h => hi (h i))]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private lemma norm_expect {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    ‖𝔼 i, f i‖ ≤ 𝔼 i, ‖f i‖ := by
  simp only [Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

private def bit {K : Type*} [Zero K] [One K] (b : Bool) : K := if b then 1 else 0

private lemma expect_bool {K : Type*} [Field K] [CharZero K] (f : Bool → K) :
    (𝔼 b, f b) = (f false + f true) / 2 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat, add_comm]

private def fill {ι A : Type*} [DecidableEq ι] (i : ι) (g : {j // j ≠ i} → A) (a : A) : ι → A :=
  (Equiv.funSplitAt i A).symm (a, g)

@[simp] private lemma fill_self {ι A : Type*} [DecidableEq ι] (i : ι)
    (g : {j // j ≠ i} → A) (a : A) : fill i g a i = a := by
  simp [fill]

private lemma fill_ne {ι A : Type*} [DecidableEq ι] {i j : ι} (h : j ≠ i)
    (g : {j // j ≠ i} → A) (a : A) : fill i g a j = g ⟨j, h⟩ := by
  simp [fill, h]

private lemma prob_split {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] (i : ι)
    (P : (ι → A) → Prop) :
    prob P = 𝔼 g : {j // j ≠ i} → A, prob (fun a => P (fill i g a)) := by
  let e := (Equiv.prodComm ({j // j ≠ i} → A) A).trans (Equiv.funSplitAt i A).symm
  rw [← prob_equiv e P]
  exact prob_product (fun g a => P (fill i g a))

section Fourier
variable {p : ℕ} [Fact p.Prime]

private def ch (a : ZMod p) : ℂ := ZMod.stdAddChar a
private def cost (a : ZMod p) : ℝ := 1 - (ch a).re
private def weight (a : ZMod p) : ℝ := 1 - cost a / 4

@[simp] private lemma ch_zero : ch (0 : ZMod p) = 1 := AddChar.map_zero_eq_one _
private lemma ch_add (a b : ZMod p) : ch (a + b) = ch a * ch b := AddChar.map_add_eq_mul _ _ _
@[simp] private lemma ch_norm (a : ZMod p) : ‖ch a‖ = 1 := Circle.norm_coe _
@[simp] private lemma ch_normSq (a : ZMod p) : Complex.normSq (ch a) = 1 := Circle.normSq_coe _

private lemma ch_conj (a : ZMod p) : (starRingEnd ℂ) (ch a) = ch (-a) := by
  have hne : ch a ≠ 0 := by intro h; simpa [h] using ch_norm a
  apply mul_left_cancel₀ hne
  rw [← ch_add, add_neg_cancel, ch_zero, Complex.mul_conj, ch_normSq, Complex.ofReal_one]

private lemma ch_sum (a : ZMod p) : (∑ t : ZMod p, ch (t * a)) = if a = 0 then (p : ℂ) else 0 := by
  simpa only [ch, ZMod.card, Nat.cast_ite, Nat.cast_zero] using
    AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar p)

@[simp] private lemma cost_zero : cost (0 : ZMod p) = 0 := by simp [cost]

private lemma cost_bounds (a : ZMod p) : 0 ≤ cost a ∧ cost a ≤ 2 := by
  have h := Complex.abs_re_le_norm (ch a)
  rw [ch_norm, abs_le] at h
  unfold cost
  constructor <;> linarith [h.1, h.2]

private lemma weight_bounds (a : ZMod p) : 1 / 2 ≤ weight a ∧ weight a ≤ 1 := by
  unfold weight
  constructor <;> linarith [(cost_bounds a).1, (cost_bounds a).2]

private lemma cost_sq (a : ZMod p) : ‖ch a - 1‖ ^ 2 = 2 * cost a := by
  rw [Complex.sq_norm, Complex.normSq_sub]
  simp [cost, ch_normSq]
  ring

private lemma cost_add (a b : ZMod p) : cost (a + b) ≤ 2 * (cost a + cost b) := by
  have ht : ‖ch (a + b) - 1‖ ≤ ‖ch a - 1‖ + ‖ch b - 1‖ := by
    rw [ch_add, show ch a * ch b - 1 = (ch a - 1) + ch a * (ch b - 1) by ring]
    simpa only [norm_mul, ch_norm, one_mul] using norm_add_le (ch a - 1) (ch a * (ch b - 1))
  have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
  rw [cost_sq] at hs
  nlinarith [cost_sq a, cost_sq b, sq_nonneg (‖ch a - 1‖ - ‖ch b - 1‖)]

private lemma norm_bit (a : ZMod p) : ‖(1 + ch a) / 2‖ ≤ weight a := by
  have hn : ‖(1 + ch a) / 2‖ ^ 2 = (1 + (ch a).re) / 2 := by
    rw [norm_div, div_pow, Complex.sq_norm, Complex.normSq_add]
    simp [ch_normSq]
    ring
  unfold weight cost
  nlinarith [sq_nonneg (‖(1 + ch a) / 2‖ - 1)]

private def bitSum {ι : Type*} [Fintype ι] (v : ι → ZMod p) (b : ι → Bool) : ZMod p :=
  ∑ i, bit (b i) * v i

private def spectral {ι : Type*} [Fintype ι] (v : ι → ZMod p) : ℝ :=
  𝔼 t : ZMod p, ∏ i, weight (t * v i)

private lemma ch_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod p) :
    ch (∑ i ∈ s, f i) = ∏ i ∈ s, ch (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ch_add, ih]

private lemma ch_expect (a : ZMod p) :
    (𝔼 t : ZMod p, ch (t * a)) = if a = 0 then 1 else 0 := by
  rw [Fintype.expect_eq_sum_div_card, ch_sum, ZMod.card]
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  split <;> simp [hp]

private lemma atom_spectral {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ZMod p) (x : ZMod p) :
    prob (fun b => bitSum v b = x) ≤ spectral v := by
  have hF : (prob (fun b => bitSum v b = x) : ℂ) =
      𝔼 t : ZMod p, 𝔼 b : ι → Bool, ch (t * (bitSum v b - x)) := by
    rw [Finset.expect_comm]
    simp_rw [ch_expect, sub_eq_zero]
    unfold prob
    simp only [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    split <;> simp_all
  have hpoint (t : ZMod p) :
      (𝔼 b : ι → Bool, ch (t * (bitSum v b - x))) =
        ch (-(t * x)) * ∏ i, (1 + ch (t * v i)) / 2 := by
    have hlocal (i : ι) : (𝔼 b : Bool, ch (t * (bit b * v i))) = (1 + ch (t * v i)) / 2 := by
      rw [expect_bool]
      simp [bit]
    simp_rw [← hlocal]
    rw [← expect_pi_prod, Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro b _
    rw [bitSum, mul_sub, sub_eq_neg_add, ch_add, Finset.mul_sum, ch_finset_sum]
  calc
    prob (fun b => bitSum v b = x) = ‖(prob (fun b => bitSum v b = x) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (prob_nonneg _)]
    _ ≤ spectral v := by
      rw [hF]
      refine (norm_expect _).trans (Finset.expect_le_expect fun t _ => ?_)
      rw [hpoint, norm_mul, ch_norm, one_mul, norm_prod]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => norm_bit (t * v i))

private lemma atom_half {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ZMod p) (hv : v ≠ 0) (x : ZMod p) :
    prob (fun b => bitSum v b = x) ≤ 1 / 2 := by
  have hex : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hex
  rw [prob_split i]
  apply Finset.expect_le Finset.univ_nonempty
  intro g _
  have he : bitSum v (fill i g true) ≠ bitSum v (fill i g false) := by
    intro h
    have hterm : (∑ j ∈ (Finset.univ.erase i), bit (fill i g true j) * v j) =
        ∑ j ∈ (Finset.univ.erase i), bit (fill i g false j) * v j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [fill_ne (Finset.mem_erase.mp hj).1, fill_ne (Finset.mem_erase.mp hj).1]
    unfold bitSum at h
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i), hterm] at h
    simp [bit] at h
    exact hi h
  rw [prob, expect_bool]
  split_ifs with h₁ h₂ <;> try norm_num
  exact (he (h₂.trans h₁.symm)).elim

private def transform (w : ZMod p → ℝ) (x : ZMod p) : ℂ :=
  ∑ t, (w t : ℂ) * ch (t * x)

private lemma transform_parseval (w : ZMod p → ℝ) :
    (∑ x, ‖transform w x‖ ^ 2) = (p : ℝ) * ∑ t, (w t) ^ 2 := by
  have hconj (x : ZMod p) : (starRingEnd ℂ) (transform w x) =
      ∑ t, (w t : ℂ) * ch (-(t * x)) := by
    simp only [transform, map_sum, map_mul, Complex.conj_ofReal, ch_conj]
  have h : ((∑ x, ‖transform w x‖ ^ 2 : ℝ) : ℂ) =
      (p : ℂ) * ∑ t, (w t : ℂ) ^ 2 := calc
    _ = ∑ x, (starRingEnd ℂ) (transform w x) * transform w x := by
      simp only [Complex.ofReal_sum, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    _ = ∑ x : ZMod p, ∑ t : ZMod p, ∑ u : ZMod p,
          ((w t : ℂ) * (w u : ℂ)) * ch (x * (u - t)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hconj, transform, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [show x * (u - t) = -(t * x) + u * x by ring, ch_add]
      ring
    _ = ∑ t : ZMod p, ∑ u : ZMod p,
          ((w t : ℂ) * (w u : ℂ)) * (if u = t then (p : ℂ) else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.mul_sum, ch_sum]
      simp only [sub_eq_zero]
    _ = _ := by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
  exact_mod_cast h

private def mass (w : ZMod p → ℝ) : ℝ := 𝔼 t, w t

private def moment (w : ZMod p → ℝ) (x : ZMod p) : ℝ :=
  𝔼 t, w t * cost (t * x)

private def neighborhood (w : ZMod p → ℝ) (q : ℝ) : Finset (ZMod p) :=
  Finset.univ.filter fun x => moment w x ≤ q * mass w

private lemma mem_neighborhood {w : ZMod p → ℝ} {q : ℝ} {x : ZMod p} :
    x ∈ neighborhood w q ↔ moment w x ≤ q * mass w := by
  simp [neighborhood]

private lemma zero_mem_neighborhood (w : ZMod p → ℝ) (hw : 0 ≤ mass w) {q : ℝ} (hq : 0 ≤ q) :
    0 ∈ neighborhood w q := by
  rw [mem_neighborhood]
  simpa [moment] using mul_nonneg hq hw

private lemma moment_add (w : ZMod p → ℝ) (hw : ∀ t, 0 ≤ w t) (x y : ZMod p) :
    moment w (x + y) ≤ 2 * (moment w x + moment w y) := by
  unfold moment
  rw [← Finset.expect_add_distrib, Finset.mul_expect]
  refine Finset.expect_le_expect (fun t _ => ?_)
  rw [mul_add]
  calc
    w t * cost (t * x + t * y) ≤ w t * (2 * (cost (t * x) + cost (t * y))) :=
      mul_le_mul_of_nonneg_left (cost_add _ _) (hw t)
    _ = _ := by ring

private lemma large_neighborhood (w : ZMod p → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hM : 0 < mass w) {q : ℝ} (hq : q ≤ 1 / 4) :
    ((neighborhood w q).card : ℝ) * mass w ≤ 2 := by
  let S : ℝ := ∑ t, w t
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hmass : mass w = S / (p : ℝ) := by
    rw [mass, Fintype.expect_eq_sum_div_card, ZMod.card]
  have hS : 0 < S := by
    rw [hmass, div_pos_iff_of_pos_right hp] at hM
    exact hM
  have hsq (x : ZMod p) (hx : x ∈ neighborhood w q) :
      (3 / 4 * S) ^ 2 ≤ ‖transform w x‖ ^ 2 := by
    have hx' := mem_neighborhood.mp hx
    unfold moment at hx'
    rw [Fintype.expect_eq_sum_div_card, ZMod.card, hmass, ← mul_div_assoc,
      div_le_div_iff_of_pos_right hp] at hx'
    have he : (∑ t, w t * cost (t * x)) = S - (transform w x).re := by
      simp only [cost, mul_sub, mul_one, Finset.sum_sub_distrib, transform, Complex.re_sum,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, S]
    rw [he] at hx'
    have hRe : 3 / 4 * S ≤ (transform w x).re := by nlinarith
    have hReNorm := (le_abs_self (transform w x).re).trans (Complex.abs_re_le_norm _)
    exact pow_le_pow_left₀ (by positivity) (hRe.trans hReNorm) 2
  have hc : ((neighborhood w q).card : ℝ) * (3 / 4 * S) ^ 2 ≤ (p : ℝ) * S := calc
    _ = ∑ _x ∈ neighborhood w q, (3 / 4 * S) ^ 2 := by simp
    _ ≤ ∑ x ∈ neighborhood w q, ‖transform w x‖ ^ 2 := Finset.sum_le_sum hsq
    _ ≤ ∑ x, ‖transform w x‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = (p : ℝ) * ∑ t, (w t) ^ 2 := transform_parseval w
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      exact Finset.sum_le_sum (fun i _ => by nlinarith [mul_nonneg (hw i).1 (sub_nonneg.mpr (hw i).2)])
  have hc' : (((neighborhood w q).card : ℝ) * S) * S ≤ (2 * (p : ℝ)) * S := calc
    _ = (16 / 9 : ℝ) * (((neighborhood w q).card : ℝ) * (3 / 4 * S) ^ 2) := by ring
    _ ≤ (16 / 9 : ℝ) * ((p : ℝ) * S) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg hp.le hS.le]
  rw [hmass, ← mul_div_assoc, div_le_iff₀ hp]
  exact (mul_le_mul_iff_left₀ hS).mp hc'

-- Four sumset doublings transfer the Parseval bound to the smaller neighborhood.
private lemma small_neighborhood (w : ZMod p → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hM : 0 < mass w) (hpM : 2 < (p : ℝ) * mass w) :
    ((neighborhood w (1 / 1024)).card : ℝ) * min (1 / 2) (mass w) ≤ 5 / 8 := by
  let B (j : ℕ) := neighborhood w ((4 : ℝ) ^ j / 1024)
  have hzero (j : ℕ) : (0 : ZMod p) ∈ B j := zero_mem_neighborhood w hM.le (by positivity)
  have hstep (j : ℕ) (hj : j < 4) : (B j).card + (B j).card - 1 ≤ (B (j + 1)).card := by
    have hinc : B j + B j ⊆ B (j + 1) := by
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
      have hx' := mem_neighborhood.mp hx
      have hy' := mem_neighborhood.mp hy
      show x + y ∈ neighborhood w ((4 : ℝ) ^ (j + 1) / 1024)
      rw [mem_neighborhood, pow_succ]
      linarith [moment_add w (fun t => (hw t).1) x y]
    have hlarge : (((B (j + 1)).card : ℕ) : ℝ) * mass w ≤ 2 := by
      apply large_neighborhood w hw hM
      have ha : (4 : ℝ) ^ (j + 1) ≤ 4 ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at ha
      linarith
    have hlt : (B (j + 1)).card < p := by
      by_contra! hn
      have hc : (p : ℝ) ≤ ((B (j + 1)).card : ℝ) := by exact_mod_cast hn
      exact (not_le_of_gt hpM) ((mul_le_mul_of_nonneg_right hc hM.le).trans hlarge)
    have hcd := (ZMod.cauchy_davenport (Fact.out : p.Prime) ⟨0, hzero j⟩ ⟨0, hzero j⟩).trans
      (Finset.card_le_card hinc)
    exact (min_le_iff.mp hcd).resolve_left (not_le_of_gt hlt)
  have h1 := hstep 0 (by decide)
  have h2 := hstep 1 (by decide)
  have h3 := hstep 2 (by decide)
  have h4 := hstep 3 (by decide)
  norm_num at h1 h2 h3 h4
  have hcb : 16 * (B 0).card ≤ (B 4).card + 15 := by omega
  have hcr : (16 : ℝ) * ((B 0).card : ℝ) ≤ ((B 4).card : ℝ) + 15 := by exact_mod_cast hcb
  have hlarge : ((B 4).card : ℝ) * mass w ≤ 2 :=
    large_neighborhood w hw hM (by norm_num)
  have hne : (1 : ℝ) ≤ ((B 0).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, hzero 0⟩
  have hk : (((B 0).card : ℝ) - 1) * mass w ≤ 1 / 8 := by
    nlinarith [mul_le_mul_of_nonneg_right hcr hM.le]
  have hmin := mul_le_mul_of_nonneg_left (min_le_right (1 / 2 : ℝ) (mass w)) (sub_nonneg.mpr hne)
  have he : ((B 0).card : ℝ) * min (1 / 2) (mass w) ≤ 5 / 8 := by
    have ht := min_le_left (1 / 2 : ℝ) (mass w)
    nlinarith
  simpa [B] using he

private def decode {C : Type*} {L : ℕ} (a : Fin L → Option C) : Finset C :=
  Finset.univ.biUnion fun i => (a i).elim ∅ fun c => {c}

private lemma decode_has {C : Type*} {L : ℕ} {a : Fin L → Option C} {c : C} :
    c ∈ decode a ↔ ∃ i, a i = some c := by
  simp only [decode, Finset.mem_biUnion, Finset.mem_univ, true_and]
  apply exists_congr
  intro i
  cases a i <;> simp [eq_comm]

private lemma exists_code {C : Type*} {L : ℕ} (s : Finset C) (hs : s.card ≤ L) :
    ∃ a : Fin L → Option C, decode a = s := by
  let e := s.equivFin
  let a (i : Fin L) : Option C :=
    if h : i.val < s.card then some (e.symm ⟨i.val, h⟩).val else none
  refine ⟨a, ?_⟩
  ext c
  rw [decode_has]
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : i.val < s.card
    · have he : (e.symm ⟨i.val, h⟩).val = c := by simpa [a, h] using hi
      rw [← he]
      exact (e.symm ⟨i.val, h⟩).property
    · simp [a, h] at hi
  · intro hc
    let j := e ⟨c, hc⟩
    refine ⟨⟨j.val, j.isLt.trans_le hs⟩, ?_⟩
    simp only [a, dif_pos j.isLt]
    change some (e.symm (e ⟨c, hc⟩)).val = some c
    rw [Equiv.symm_apply_apply]

private def codeWeight {ι : Type*} (s : Finset (ι × ZMod p)) (t : ZMod p) : ℝ :=
  ∏ i ∈ s, weight (t * i.2)

private def partWeight {ι : Type*} (v : ι → ZMod p) (s : Finset ι) (t : ZMod p) : ℝ :=
  ∏ i ∈ s, weight (t * v i)

private lemma codeWeight_bounds {ι : Type*} (s : Finset (ι × ZMod p)) (t : ZMod p) :
    0 ≤ codeWeight s t ∧ codeWeight s t ≤ 1 := by
  unfold codeWeight
  have h (i : ι × ZMod p) : 0 ≤ weight (t * i.2) := (by linarith [(weight_bounds (t * i.2)).1])
  exact ⟨Finset.prod_nonneg (fun i _ => h i),
    Finset.prod_le_one (fun i _ => h i) (fun i _ => (weight_bounds (t * i.2)).2)⟩

private def fits {ι : Type*} [Fintype ι] (s : Finset (ι × ZMod p)) (v : ι → ZMod p) : Prop :=
  v ≠ 0 ∧ spectral v ≤ mass (codeWeight s) ∧
    (∀ a ∈ s, v a.1 = a.2) ∧
    ∀ i, (¬ ∃ a, (i, a) ∈ s) → v i ∈ neighborhood (codeWeight s) (1 / 1024)

private lemma exp_neg_le_half_pow (k : ℕ) : Real.exp (-(k : ℝ)) ≤ (1 / 2 : ℝ) ^ k := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by
    convert Real.one_sub_le_exp_neg (-1 : ℝ) using 1 <;> norm_num
  calc
    Real.exp (-(k : ℝ)) = Real.exp (-1) ^ k := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ _ := by
      apply pow_le_pow_left₀ (Real.exp_pos _).le
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h

-- Keep a maximal collection of coordinates whose weights still give geometric decay.
-- The other coordinates must lie in the small neighborhood of its weight function.
private lemma encode_vector {ι : Type*} [Fintype ι] (v : ι → ZMod p) (hv : v ≠ 0) (k : ℕ)
    (hk : (1 / 2 : ℝ) ^ k ≤ spectral v) :
    ∃ s : Finset (ι × ZMod p), s.card ≤ 4096 * k ∧ (1 / 2 : ℝ) ^ k ≤ mass (codeWeight s) ∧ fits s v := by
  have hn (a : ZMod p) : 0 ≤ weight a := by linarith [(weight_bounds a).1]
  have hsub (s : Finset ι) : spectral v ≤ mass (partWeight v s) := by
    apply Finset.expect_le_expect
    intro t _
    exact Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ s)
      (fun i _ => hn _) (fun i _ _ => (weight_bounds (t * v i)).2)
  let good : Finset (Finset ι) := (Finset.univ.powerset).filter fun s =>
    mass (partWeight v s) ≤ (1 - 1 / 4096 : ℝ) ^ s.card
  have hempty : (∅ : Finset ι) ∈ good := by
    have he : mass (partWeight v ∅) = 1 := by
      simp only [mass, partWeight, Finset.prod_empty, Fintype.expect_const]
    simp [good, he]
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image good Finset.card ⟨∅, hempty⟩
  have hbound := (Finset.mem_filter.mp hs).2
  have hdecay : (1 - 1 / 4096 : ℝ) ^ s.card ≤ Real.exp (-(s.card : ℝ) / 4096) := by
    rw [show -(s.card : ℝ) / 4096 = (s.card : ℝ) * (-(1 / 4096 : ℝ)) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (Real.one_sub_le_exp_neg _) _
  have hsl : s.card ≤ 4096 * k := by
    have h := (exp_neg_le_half_pow k).trans (hk.trans ((hsub s).trans (hbound.trans hdecay)))
    rw [Real.exp_le_exp] at h
    have hr : (s.card : ℝ) ≤ (4096 : ℝ) * k := by linarith
    exact_mod_cast hr
  have hstop (i : ι) (hi : i ∉ s) :
      moment (partWeight v s) (v i) ≤ (1 / 1024 : ℝ) * mass (partWeight v s) := by
    by_contra! h
    have he : mass (partWeight v (insert i s)) =
        mass (partWeight v s) - moment (partWeight v s) (v i) / 4 := by
      unfold mass moment
      rw [Finset.expect_div, ← Finset.expect_sub_distrib]
      apply Finset.expect_congr rfl
      intro t _
      simp only [partWeight, Finset.prod_insert hi, weight]
      ring
    have hh : mass (partWeight v (insert i s)) ≤ (1 - 1 / 4096 : ℝ) ^ (insert i s).card := by
      rw [he, Finset.card_insert_of_notMem hi, pow_succ]
      have ht := mul_le_mul_of_nonneg_right hbound (by norm_num : (0 : ℝ) ≤ 1 - 1 / 4096)
      linarith
    have hm : insert i s ∈ good := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hh⟩
    have hc := hmax _ hm
    rw [Finset.card_insert_of_notMem hi] at hc
    omega
  let c := s.image fun i => (i, v i)
  have hinj : Function.Injective (fun i : ι => (i, v i)) := fun _ _ h => congrArg Prod.fst h
  have he : codeWeight c = partWeight v s := by
    funext t
    exact Finset.prod_image hinj.injOn
  refine ⟨c, ?_, ?_, hv, ?_, ?_, ?_⟩
  · rwa [Finset.card_image_of_injective _ hinj]
  · exact hk.trans (he ▸ hsub s)
  · rw [he]
    exact hsub s
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    rfl
  · intro i hi
    rw [mem_neighborhood, he]
    exact hstop i fun hs => hi ⟨v i, Finset.mem_image_of_mem _ hs⟩

private lemma fits_count {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset (ι × ZMod p))
    (hM : 0 ≤ mass (codeWeight s)) :
    (Finset.univ.filter (fits s)).card ≤
      (neighborhood (codeWeight s) (1 / 1024)).card ^ Fintype.card ι := by
  let B := neighborhood (codeWeight s) (1 / 1024)
  let f (v : ι → ZMod p) (i : ι) : ZMod p := if ∃ a, (i, a) ∈ s then 0 else v i
  have hC : (Fintype.piFinset (fun _ : ι => B)).card = B.card ^ Fintype.card ι := by simp
  rw [← hC]
  apply Finset.card_le_card_of_injOn f
  · intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi : ∃ a, (i, a) ∈ s
    · simp only [f, if_pos hi]
      exact zero_mem_neighborhood _ hM (by norm_num)
    · simpa only [f, if_neg hi] using hv'.2.2.2 i hi
  · intro v hv u hu he
    have hv' := (Finset.mem_filter.mp hv).2
    have hu' := (Finset.mem_filter.mp hu).2
    funext i
    by_cases hi : ∃ a, (i, a) ∈ s
    · obtain ⟨a, ha⟩ := hi
      exact (hv'.2.2.1 (i, a) ha).trans (hu'.2.2.1 (i, a) ha).symm
    · simpa only [f, if_neg hi] using congrFun he i

private lemma prob_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) : prob P ≤ 1 := by
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  split <;> norm_num

private def dense {ι : Type*} (A : Matrix ι ι (ZMod p)) (b : ι → ι → Bool) :
    Matrix ι ι (ZMod p) := fun i j => A i j + bit (b i j)

private def rowHit {ι : Type*} [Fintype ι] (a : ι → ZMod p) (b : ι → Bool) (v : ι → ZMod p) : Prop :=
  bitSum v b = -(a ⬝ᵥ v)

private lemma dense_mulVec_eq {ι : Type*} [Fintype ι]
    (A : Matrix ι ι (ZMod p)) (b : ι → ι → Bool) (v : ι → ZMod p) (i : ι) :
    (dense A b).mulVec v i = 0 ↔ rowHit (A i) (b i) v := by
  change (A i + fun j => bit (b i j)) ⬝ᵥ v = 0 ↔ _
  rw [add_dotProduct, add_comm, add_eq_zero_iff_eq_neg]
  rfl

private def restHit {ι : Type*} [Fintype ι] (A : Matrix ι ι (ZMod p)) (i : ι)
    (g : {j // j ≠ i} → ι → Bool) (v : ι → ZMod p) : Prop :=
  ∀ j, rowHit (A j.val) (g j) v

private def depRow {ι : Type*} [Fintype ι] (A : Matrix ι ι (ZMod p)) (b : ι → ι → Bool) (i : ι) : Prop :=
  ∀ v, v ≠ 0 → restHit A i (fun j => b j.val) v → rowHit (A i) (b i) v

private lemma card_other {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by
  rw [Fintype.card_subtype_compl (fun j : ι => j = i), Fintype.card_subtype_eq]

private lemma det_eq_implies_depRow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (ZMod p)) (b : ι → ι → Bool) (h : (dense A b).det = 0) :
    ∃ i, depRow A b i := by
  obtain ⟨u, hu, huA⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  have hi : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  obtain ⟨i, hi⟩ := hi
  refine ⟨i, fun v _ hrest => (dense_mulVec_eq A b v i).mp ?_⟩
  have hdot : u ⬝ᵥ (dense A b).mulVec v = 0 := by
    rw [Matrix.dotProduct_mulVec, huA, zero_dotProduct]
  have hsingle : u ⬝ᵥ (dense A b).mulVec v = u i * (dense A b).mulVec v i := by
    unfold dotProduct
    apply Finset.sum_eq_single i
    · intro j _ hj
      rw [(dense_mulVec_eq A b v j).mpr (hrest ⟨j, hj⟩), mul_zero]
    · simp
  exact (mul_eq_zero.mp (hsingle.symm.trans hdot)).resolve_left hi

private lemma exists_restHit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (ZMod p)) (i : ι) (g : {j // j ≠ i} → ι → Bool) :
    ∃ v ≠ 0, restHit A i g v := by
  let b := fill i g (fun _ => false)
  let B : Matrix ι ι (ZMod p) := fun j k => if j = i then 0 else dense A b j k
  have hB : B.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i (fun k => by simp [B])
  obtain ⟨v, hv, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hB
  refine ⟨v, hv, fun j => ?_⟩
  have hrow : B j.val = dense A b j.val := by funext k; simp [B, j.property]
  have he : (dense A b).mulVec v j.val = 0 := by
    have h := congrFun hmul j.val
    simpa only [Matrix.mulVec, hrow, Pi.zero_apply] using h
  simpa only [b, fill_ne j.property] using (dense_mulVec_eq A b v j.val).mp he

private lemma fit_kernel_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (ZMod p)) (i : ι) (s : Finset (ι × ZMod p))
    (hM : 0 < mass (codeWeight s)) (hpM : 2 < (p : ℝ) * mass (codeWeight s)) :
    prob (fun g => ∃ v, fits s v ∧ restHit A i g v) ≤ (p : ℝ) * (5 / 8) ^ (Fintype.card ι - 1) := by
  let B := neighborhood (codeWeight s) (1 / 1024)
  let q := min (1 / 2 : ℝ) (mass (codeWeight s))
  let V := Finset.univ.filter (fits s)
  have hq : 0 ≤ q := le_min (by norm_num) hM.le
  have hsize : (B.card : ℝ) * q ≤ 5 / 8 := small_neighborhood _ (codeWeight_bounds s) hM hpM
  have hcard : (B.card : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Finset.card_le_univ B).trans_eq (ZMod.card p)
  have hrow (v : ι → ZMod p) (hv : v ∈ V) :
      prob (fun g => restHit A i g v) ≤ q ^ (Fintype.card ι - 1) := by
    have hf := (Finset.mem_filter.mp hv).2
    unfold restHit
    rw [prob_forall (fun j : {j // j ≠ i} => fun b => rowHit (A j.val) b v), ← card_other i]
    calc
      _ ≤ ∏ _j : {j // j ≠ i}, q := by
        apply Finset.prod_le_prod (fun _ _ => prob_nonneg _)
        intro j _
        exact le_min (atom_half _ hf.1 _) ((atom_spectral _ _).trans hf.2.1)
      _ = _ := by simp
  have hcount : (V.card : ℝ) ≤ (B.card : ℝ) ^ Fintype.card ι := by
    have h : V.card ≤ B.card ^ Fintype.card ι := fits_count s hM.le
    exact_mod_cast h
  have hcard' : (B.card : ℝ) ^ Fintype.card ι =
      (B.card : ℝ) ^ (Fintype.card ι - 1) * B.card := by
    have : Nonempty ι := ⟨i⟩
    rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
  calc
    _ = prob (fun g => ∃ v ∈ V, restHit A i g v) := by simp [V]
    _ ≤ ∑ v ∈ V, prob (fun g => restHit A i g v) := prob_union _ _
    _ ≤ ∑ _v ∈ V, q ^ (Fintype.card ι - 1) := Finset.sum_le_sum hrow
    _ = (V.card : ℝ) * q ^ (Fintype.card ι - 1) := by simp
    _ ≤ (B.card : ℝ) ^ Fintype.card ι * q ^ (Fintype.card ι - 1) :=
      mul_le_mul_of_nonneg_right hcount (pow_nonneg hq _)
    _ = (B.card : ℝ) * ((B.card : ℝ) * q) ^ (Fintype.card ι - 1) := by
      rw [hcard', mul_pow]
      ring
    _ ≤ _ := by
      apply mul_le_mul hcard (pow_le_pow_left₀ (by positivity) hsize _) (by positivity)
      positivity

private def badRest {ι : Type*} [Fintype ι] (A : Matrix ι ι (ZMod p)) (i : ι) (k : ℕ)
    (g : {j // j ≠ i} → ι → Bool) : Prop :=
  ∃ v, v ≠ 0 ∧ (1 / 2 : ℝ) ^ k ≤ spectral v ∧ restHit A i g v

private lemma badRest_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (ZMod p)) (i : ι) (k : ℕ) (hp : 2 < (p : ℝ) * (1 / 2) ^ k) :
    prob (badRest A i k) ≤ ((Fintype.card ι : ℝ) * p + 1) ^ (4096 * k) *
      (p * (5 / 8 : ℝ) ^ (Fintype.card ι - 1)) := by
  let T := Fin (4096 * k) → Option (ι × ZMod p)
  let P (a : T) (g : {j // j ≠ i} → ι → Bool) : Prop :=
    (1 / 2 : ℝ) ^ k ≤ mass (codeWeight (decode a)) ∧ ∃ v, fits (decode a) v ∧ restHit A i g v
  have hcode (g) (hg : badRest A i k g) : ∃ a ∈ (Finset.univ : Finset T), P a g := by
    obtain ⟨v, hv, hspec, hker⟩ := hg
    obtain ⟨s, hcard, hmass, hv'⟩ := encode_vector v hv k hspec
    obtain ⟨a, ha⟩ := exists_code s hcard
    exact ⟨a, Finset.mem_univ a, by simpa only [P, ha] using And.intro hmass ⟨v, hv', hker⟩⟩
  have hfixed (a : T) : prob (P a) ≤ (p : ℝ) * (5 / 8) ^ (Fintype.card ι - 1) := by
    by_cases hs : (1 / 2 : ℝ) ^ k ≤ mass (codeWeight (decode a))
    · refine (prob_mono (fun g h => h.2)).trans ?_
      exact fit_kernel_bound A i (decode a) (lt_of_lt_of_le (by positivity) hs)
        (hp.trans_le (mul_le_mul_of_nonneg_left hs (by positivity)))
    · have he : prob (P a) = 0 := by
        apply Finset.expect_eq_zero
        intro g _
        exact if_neg (fun h => hs h.1)
      rw [he]
      positivity
  calc
    _ ≤ prob (fun g => ∃ a ∈ (Finset.univ : Finset T), P a g) := prob_mono hcode
    _ ≤ ∑ a : T, prob (P a) := prob_union _ _
    _ ≤ ∑ _a : T, (p : ℝ) * (5 / 8) ^ (Fintype.card ι - 1) :=
      Finset.sum_le_sum (fun a _ => hfixed a)
    _ = _ := by simp [T, Fintype.card_option, Fintype.card_prod, ZMod.card, nsmul_eq_mul]

-- Reveal all but one row. If their kernel contains no vector with large spectral
-- mass, any nonzero kernel vector bounds the chance that the last row is redundant.
private lemma depRow_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (ZMod p)) (i : ι) (k : ℕ) :
    prob (fun b => depRow A b i) ≤ (1 / 2 : ℝ) ^ k + prob (badRest A i k) := by
  rw [prob_split i]
  have h (g : {j // j ≠ i} → ι → Bool) :
      prob (fun b => depRow A (fill i g b) i) ≤
        (1 / 2 : ℝ) ^ k + if badRest A i k g then 1 else 0 := by
    by_cases hg : badRest A i k g
    · rw [if_pos hg]
      exact (prob_le_one _).trans (le_add_of_nonneg_left (by positivity))
    · rw [if_neg hg, add_zero]
      obtain ⟨v, hv, hrest⟩ := exists_restHit A i g
      have hspec : spectral v < (1 / 2 : ℝ) ^ k := lt_of_not_ge (fun h => hg ⟨v, hv, h, hrest⟩)
      refine (prob_mono (Q := fun b => rowHit (A i) b v) (fun b hb => ?_)).trans
        ((atom_spectral v _).trans hspec.le)
      have he : restHit A i (fun j => fill i g b j.val) v := by
        intro j
        simpa only [fill_ne j.property] using hrest j
      simpa only [fill_self] using hb v hv he
  calc
    _ ≤ (𝔼 g : {j // j ≠ i} → ι → Bool, ((1 / 2 : ℝ) ^ k + (if badRest A i k g then 1 else 0))) :=
      Finset.expect_le_expect (fun g _ => h g)
    _ = _ := by rw [Finset.expect_add_distrib, Fintype.expect_const]; rfl

private lemma dense_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (ZMod p)) (k : ℕ) (hp : 2 < (p : ℝ) * (1 / 2) ^ k) :
    prob (fun b => (dense A b).det = 0) ≤ (Fintype.card ι : ℝ) *
      ((1 / 2 : ℝ) ^ k + ((Fintype.card ι : ℝ) * p + 1) ^ (4096 * k) *
        (p * (5 / 8 : ℝ) ^ (Fintype.card ι - 1))) := by
  calc
    _ ≤ prob (fun b => ∃ i ∈ (Finset.univ : Finset ι), depRow A b i) :=
      prob_mono (fun b hb => by simpa only [Finset.mem_univ, true_and] using det_eq_implies_depRow A b hb)
    _ ≤ ∑ i, prob (fun b => depRow A b i) := prob_union _ _
    _ ≤ ∑ _i : ι, ((1 / 2 : ℝ) ^ k + ((Fintype.card ι : ℝ) * p + 1) ^ (4096 * k) *
        (p * (5 / 8 : ℝ) ^ (Fintype.card ι - 1))) :=
      Finset.sum_le_sum (fun i _ => (depRow_bound A i k).trans (add_le_add_right (badRest_bound A i k hp) _))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Fourier

private abbrev BlockBits (a b : ℕ) :=
  ((Fin a → Fin a → Bool) × (Fin a → Fin b → Bool) × (Fin b → Fin a → Bool)) ×
    (Fin b → Fin b → Bool)

private def joinBits (a b : ℕ) : BlockBits a b ≃
    (Fin a ⊕ Fin b → Fin a ⊕ Fin b → Bool) where
  toFun x := Matrix.fromBlocks x.1.1 x.1.2.1 x.1.2.2 x.2
  invFun f := let M := Matrix.of f
    ((M.toBlocks₁₁, M.toBlocks₁₂, M.toBlocks₂₁), M.toBlocks₂₂)
  left_inv _ := rfl
  right_inv f := Matrix.fromBlocks_toBlocks (Matrix.of f)

private def splitBits (a b : ℕ) : BlockBits a b ≃ (Fin (a + b) → Fin (a + b) → Bool) :=
  (joinBits a b).trans <|
    Equiv.arrowCongr finSumFinEquiv (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool))

private lemma splitBits_apply {a b : ℕ} (x : BlockBits a b) (i j : Fin a ⊕ Fin b) :
    splitBits a b x (finSumFinEquiv i) (finSumFinEquiv j) =
      Matrix.fromBlocks x.1.1 x.1.2.1 x.1.2.2 x.2 i j := by
  change joinBits a b x (finSumFinEquiv.symm (finSumFinEquiv i))
    (finSumFinEquiv.symm (finSumFinEquiv j)) = _
  simp only [Equiv.symm_apply_apply]
  rfl

private def onBand {n : ℕ} (d : ℕ) (i j : Fin n) : Prop :=
  ((i.val : ℤ) - (j.val : ℤ)).natAbs ≤ d

private lemma onBand_all {n d : ℕ} (h : n ≤ d) (i j : Fin n) : onBand d i j := by
  unfold onBand
  have hi := i.isLt
  have hj := j.isLt
  rw [← Int.ofNat_le]
  by_cases h' : 0 ≤ (i.val : ℤ) - (j.val : ℤ)
  · rw [Int.natAbs_of_nonneg h']
    omega
  · rw [Int.ofNat_natAbs_of_nonpos (le_of_lt (lt_of_not_ge h'))]
    omega

private lemma onBand_right {a b d : ℕ} (i j : Fin b) :
    onBand d (Fin.natAdd a i) (Fin.natAdd a j) ↔ onBand d i j := by
  have h : ((Fin.natAdd a i).val : ℤ) - ((Fin.natAdd a j).val : ℤ) =
      (i.val : ℤ) - (j.val : ℤ) := by
    simp only [Fin.val_natAdd, Nat.cast_add]
    ring
  simp only [onBand, h]

private def bandBits {n p : ℕ} (d : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod p))
    (s : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) (ZMod p) :=
  fun i j => A i j + if onBand d i j then bit (s i j) else 0

private lemma bandBits_dense {n p d : ℕ} [Fact p.Prime] (h : n ≤ d)
    (A : Matrix (Fin n) (Fin n) (ZMod p)) (s : Fin n → Fin n → Bool) :
    bandBits d A s = dense A s := by
  ext i j
  exact congrArg (A i j + ·) (if_pos (onBand_all h i j))

private lemma prob_first {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [Nonempty Ω'] (P : Ω → Prop) :
    prob (fun x : Ω × Ω' => P x.1) = prob P := by
  rw [prob_product (fun x (_ : Ω') => P x)]
  apply Finset.expect_congr rfl
  intro x _
  exact Fintype.expect_const _

-- Given an invertible leading block, the Schur correction is a fixed shift of
-- the independent dense block. The dense estimate is uniform over these shifts.
private lemma schur_bound {a b p : ℕ} [Fact p.Prime]
    (q : ℝ) (hq : 0 ≤ q)
    (hdense : ∀ A : Matrix (Fin b) (Fin b) (ZMod p), prob (fun s => (dense A s).det = 0) ≤ q)
    (P : Matrix (Fin a) (Fin a) (ZMod p)) (Q : Matrix (Fin a) (Fin b) (ZMod p))
    (R : Matrix (Fin b) (Fin a) (ZMod p)) (D : Matrix (Fin b) (Fin b) (ZMod p)) :
    prob (fun s => (Matrix.fromBlocks P Q R (dense D s)).det = 0) ≤
      (if P.det = 0 then 1 else 0) + q := by
  by_cases h : P.det = 0
  · rw [if_pos h]
    exact (prob_le_one _).trans (le_add_of_nonneg_right hq)
  · rw [if_neg h, zero_add]
    let _ : Invertible P := P.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr h)
    have he (s : Fin b → Fin b → Bool) :
        dense D s - R * ⅟P * Q = dense (D - R * ⅟P * Q) s := by
      ext i j
      change D i j + bit (s i j) - (R * ⅟P * Q) i j =
        D i j - (R * ⅟P * Q) i j + bit (s i j)
      abel
    simpa only [Matrix.det_fromBlocks₁₁, he, mul_eq_zero, h, false_or] using
      hdense (D - R * ⅟P * Q)

private lemma band_split {a b d p : ℕ} [Fact p.Prime] (hbd : b ≤ d)
    (A : Matrix (Fin (a + b)) (Fin (a + b)) (ZMod p)) (q : ℝ) (hq : 0 ≤ q)
    (hdense : ∀ A : Matrix (Fin b) (Fin b) (ZMod p), prob (fun s => (dense A s).det = 0) ≤ q) :
    prob (fun s => (bandBits d A s).det = 0) ≤
      prob (fun s => (bandBits d (A.submatrix (Fin.castAdd b) (Fin.castAdd b)) s).det = 0) + q := by
  let e := finSumFinEquiv (m := a) (n := b)
  let X := (Fin a → Fin a → Bool) × (Fin a → Fin b → Bool) × (Fin b → Fin a → Bool)
  let Y := Fin b → Fin b → Bool
  let P (x : X) := bandBits d (A.submatrix (Fin.castAdd b) (Fin.castAdd b)) x.1
  let Q (x : X) : Matrix (Fin a) (Fin b) (ZMod p) := fun i j =>
    A (Fin.castAdd b i) (Fin.natAdd a j) +
      if onBand d (Fin.castAdd b i) (Fin.natAdd a j) then bit (x.2.1 i j) else 0
  let R (x : X) : Matrix (Fin b) (Fin a) (ZMod p) := fun i j =>
    A (Fin.natAdd a i) (Fin.castAdd b j) +
      if onBand d (Fin.natAdd a i) (Fin.castAdd b j) then bit (x.2.2 i j) else 0
  let D := A.submatrix (Fin.natAdd a) (Fin.natAdd a)
  have hmat (x : X) (y : Y) :
      (bandBits d A (splitBits a b (x, y))).submatrix e e =
        Matrix.fromBlocks (P x) (Q x) (R x) (dense D y) := by
    ext i j
    change A (e i) (e j) + (if onBand d (e i) (e j) then
      bit (splitBits a b (x, y) (e i) (e j)) else 0) = _
    rw [splitBits_apply (x, y) i j]
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j => rfl
      | inr j =>
        simp only [e, finSumFinEquiv_apply_right, onBand_right, onBand_all hbd,
          if_true, Matrix.fromBlocks_apply₂₂, dense, D, Matrix.submatrix_apply]
        rfl
  have hdet (x : X) (y : Y) : (bandBits d A (splitBits a b (x, y))).det =
      (Matrix.fromBlocks (P x) (Q x) (R x) (dense D y)).det := by
    rw [← hmat, Matrix.det_submatrix_equiv_self]
  rw [← prob_equiv (splitBits a b), prob_product
    (fun x : X => fun y : Y => (bandBits d A (splitBits a b (x, y))).det = 0)]
  simp_rw [hdet]
  calc
    _ ≤ (𝔼 x : X, ((if (P x).det = 0 then (1 : ℝ) else 0) + q)) :=
      Finset.expect_le_expect (fun x _ => schur_bound q hq hdense (P x) (Q x) (R x) D)
    _ = _ := by
      rw [Finset.expect_add_distrib, Fintype.expect_const]
      congr 1
      calc
        _ = prob (fun x : X => (P x).det = 0) := by
          apply Finset.expect_congr rfl
          intro x _
          by_cases h : (P x).det = 0 <;> simp [h]
        _ = _ := prob_first (Ω' := (Fin a → Fin b → Bool) × (Fin b → Fin a → Bool))
          (fun s => (bandBits d (A.submatrix (Fin.castAdd b) (Fin.castAdd b)) s).det = 0)

private lemma band_iter {p : ℕ} [Fact p.Prime] (b d : ℕ) (q : ℝ) (hq : 0 ≤ q)
    (hb : 0 < b) (hbd : 2 * b ≤ d)
    (hdense : ∀ m, b ≤ m → m < 2 * b → ∀ A : Matrix (Fin m) (Fin m) (ZMod p),
      prob (fun s => (dense A s).det = 0) ≤ q)
    (n : ℕ) (hn : b ≤ n) (A : Matrix (Fin n) (Fin n) (ZMod p)) :
    prob (fun s => (bandBits d A s).det = 0) ≤ (n : ℝ) * q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn' : n < 2 * b
    · have hnd : n ≤ d := by omega
      simp_rw [bandBits_dense hnd]
      have hn1 : 1 ≤ n := by omega
      exact (hdense n hn hn' A).trans (le_mul_of_one_le_left hq (by exact_mod_cast hn1))
    · obtain ⟨a, rfl⟩ : ∃ a, n = a + b := ⟨n - b, (Nat.sub_add_cancel hn).symm⟩
      have hab : a < a + b := by omega
      have ha : b ≤ a := by omega
      calc
        _ ≤ prob (fun s => (bandBits d (A.submatrix (Fin.castAdd b) (Fin.castAdd b)) s).det = 0) + q :=
          band_split (by omega) A q hq (hdense b le_rfl (by omega))
        _ ≤ (a : ℝ) * q + q := add_le_add_left (ih a hab ha _) q
        _ ≤ _ := by
          push_cast
          have hbr : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
          rw [add_mul]
          exact add_le_add_right (le_mul_of_one_le_left hq hbr) _

private lemma half_cancel (k : ℕ) : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
  rw [← mul_pow]
  norm_num

private lemma choose_prime (k : ℕ) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 2 ^ (k + 3) ∧ 2 < (p : ℝ) * (1 / 2 : ℝ) ^ k := by
  obtain ⟨p, hp, hp₁, hp₂⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (k + 2)) (by positivity)
  have hlo : 2 ≤ (2 : ℕ) ^ (k + 2) := by
    simpa using (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (by omega : 1 ≤ k + 2))
  have hhi : p ≤ 2 ^ (k + 3) := by
    rw [show k + 3 = k + 2 + 1 by omega, pow_succ, mul_comm]
    exact hp₂
  refine ⟨p, hp, hlo.trans_lt hp₁, hhi, ?_⟩
  have h₁ : (2 : ℝ) ^ (k + 2) < p := by exact_mod_cast hp₁
  have he : (2 : ℝ) ^ (k + 2) * (1 / 2 : ℝ) ^ k = 4 := by
    rw [pow_add, mul_right_comm, half_cancel]
    norm_num
  have h₂ := mul_lt_mul_of_pos_right h₁ (by positivity : 0 < (1 / 2 : ℝ) ^ k)
  rw [he] at h₂
  linarith

private lemma numeric_dense {m n k p : ℕ} (hk : 1 ≤ k) (hm : 100000 * k ^ 2 ≤ m)
    (hmn : m ≤ n) (hnk : n ≤ 2 ^ k) (hp : p ≤ 2 ^ (k + 3)) :
    ((m : ℝ) * p + 1) ^ (4096 * k) * ((p : ℝ) * (5 / 8 : ℝ) ^ (m - 1)) ≤ (1 / 2 : ℝ) ^ k := by
  have hpk : (p : ℝ) ≤ (2 : ℝ) ^ (4 * k) := by
    have hp' : (p : ℝ) ≤ (2 : ℝ) ^ (k + 3) := by exact_mod_cast hp
    exact hp'.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hmk : (m : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hmn.trans hnk
  have hbase : (m : ℝ) * p + 1 ≤ (2 : ℝ) ^ (6 * k) := calc
    _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (4 * k) + 1 := by gcongr
    _ = (2 : ℝ) ^ (5 * k) + 1 := by rw [← pow_add, show k + 4 * k = 5 * k by omega]
    _ ≤ (2 : ℝ) ^ (5 * k) + (2 : ℝ) ^ (5 * k) := by
      have hh : (1 : ℝ) ≤ (2 : ℝ) ^ (5 * k) := one_le_pow₀ (by norm_num)
      linarith
    _ = (2 : ℝ) ^ (5 * k + 1) := by rw [pow_succ]; ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hcode : ((m : ℝ) * p + 1) ^ (4096 * k) ≤ (2 : ℝ) ^ (24576 * k ^ 2) := calc
    _ ≤ ((2 : ℝ) ^ (6 * k)) ^ (4096 * k) := pow_le_pow_left₀ (by positivity) hbase _
    _ = _ := by rw [← pow_mul]; congr 1; ring
  let t := 24576 * k ^ 2 + 5 * k
  have hk₂ : k ≤ k ^ 2 := by
    simpa only [mul_one, pow_two] using Nat.mul_le_mul_left k hk
  have hexp : 2 * t ≤ m - 1 := by dsimp [t]; omega
  have htail : (5 / 8 : ℝ) ^ (m - 1) ≤ (1 / 2 : ℝ) ^ t := calc
    _ ≤ (5 / 8 : ℝ) ^ (2 * t) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
    _ = ((5 / 8 : ℝ) ^ 2) ^ t := pow_mul _ _ _
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num) _
  calc
    _ ≤ (2 : ℝ) ^ (24576 * k ^ 2) * ((2 : ℝ) ^ (4 * k) * (1 / 2 : ℝ) ^ t) := by gcongr
    _ = (1 / 2 : ℝ) ^ k := by
      rw [← mul_assoc, ← pow_add, show t = (24576 * k ^ 2 + 4 * k) + k by dsimp [t]; omega,
        pow_add (1 / 2 : ℝ), ← mul_assoc, half_cancel, one_mul]

private lemma uniform_dense {m n k p : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hm : 100000 * k ^ 2 ≤ m)
    (hmn : m ≤ n) (hnk : n ≤ 2 ^ k) (hp : p ≤ 2 ^ (k + 3)) (hp' : 2 < (p : ℝ) * (1 / 2 : ℝ) ^ k)
    (A : Matrix (Fin m) (Fin m) (ZMod p)) :
    prob (fun s => (dense A s).det = 0) ≤ 2 * (n : ℝ) * (1 / 2 : ℝ) ^ k := by
  have h := dense_bound A k hp'
  simp only [Fintype.card_fin] at h
  have hn : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have htail := numeric_dense hk hm hmn hnk hp
  calc
    _ ≤ _ := h
    _ ≤ (n : ℝ) * ((1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k) := by gcongr
    _ = _ := by ring

private lemma squeeze_error {n h : ℕ} (hh : 0 < h) (hn : n ≤ 2 ^ h) :
    (n : ℝ) * (2 * (n : ℝ) * (1 / 2 : ℝ) ^ (4 * h)) ≤ (1 / 2 : ℝ) ^ h := by
  have hn' : (n : ℝ) ≤ (2 : ℝ) ^ h := by exact_mod_cast hn
  have hc : (1 / 2 : ℝ) ^ h ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) hh.ne'
  calc
    _ ≤ (2 : ℝ) ^ h * (2 * (2 : ℝ) ^ h * (1 / 2 : ℝ) ^ (4 * h)) := by gcongr
    _ = 2 * ((1 / 2 : ℝ) ^ h) ^ 2 := by
      rw [mul_comm 4 h, pow_mul]
      calc
        _ = 2 * ((2 : ℝ) ^ h * (1 / 2 : ℝ) ^ h) ^ 2 * ((1 / 2 : ℝ) ^ h) ^ 2 := by ring
        _ = _ := by rw [half_cancel]; ring
    _ ≤ _ := by
      nlinarith [mul_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ h) (sub_nonneg.mpr hc)]

private lemma half_pow_exp (h : ℕ) : (1 / 2 : ℝ) ^ h = Real.exp (-(h : ℝ) * Real.log 2) := by
  rw [neg_mul, ← mul_neg, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]

open Filter

private lemma eventual_scales : ∃ N : ℕ, ∀ n ≥ N, (1 : ℝ) ≤ n ∧ ∃ h : ℕ,
    0 < h ∧ n ≤ 2 ^ h ∧ ((2 * (100000 * (4 * h) ^ 2) : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ^ h ≤ Real.exp (-(Real.log 2 / 2) * (n : ℝ) ^ (1 / 16 : ℝ)) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).bound
    (by linarith : 0 < Real.log 2 / 2)
  have he : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 2 ≤ x ^ (1 / 16 : ℝ) ∧
      (3200000 : ℝ) ≤ x ^ (3 / 8 : ℝ) ∧ Real.log x ≤ Real.log 2 / 2 * x ^ (1 / 16 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).eventually_ge_atTop 2,
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).eventually_ge_atTop 3200000,
      hlog] with x hx hsmall hlarge hlog'
    have hn : 0 ≤ x ^ (1 / 16 : ℝ) := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg hn] at hlog'
    exact ⟨hx, hsmall, hlarge, (le_abs_self _).trans hlog'⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually he)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn1, hsmall, hlarge, hlog'⟩ := hN n hn
  have hn0 : 0 < (n : ℝ) := by linarith
  let x : ℝ := (n : ℝ) ^ (1 / 16 : ℝ)
  let h := ⌊x⌋₊
  have hsmall' : 2 ≤ x := hsmall
  have hx : 0 ≤ x := by linarith
  have hfloor : (h : ℝ) ≤ x := Nat.floor_le hx
  have hhalf : x / 2 ≤ (h : ℝ) := by
    have hh : x < (h : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith
  have hpos : 0 < h := by
    have hr : 0 < (h : ℝ) := by linarith
    exact_mod_cast hr
  have hn2 : n ≤ 2 ^ h := by
    have h₁ : Real.log (n : ℝ) ≤ (h : ℝ) * Real.log 2 := by
      have hh := mul_le_mul_of_nonneg_right hhalf hl.le
      change Real.log (n : ℝ) ≤ Real.log 2 / 2 * x at hlog'
      nlinarith
    have h₂ : (n : ℝ) ≤ (2 : ℝ) ^ h := calc
      _ = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn0).symm
      _ ≤ Real.exp ((h : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h₁
      _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast h₂
  refine ⟨hn1, h, hpos, hn2, ?_, ?_⟩
  · have hpow : x ^ 2 = (n : ℝ) ^ (1 / 8 : ℝ) := by
      unfold x
      rw [← Real.rpow_mul_natCast hn0.le]
      norm_num
    calc
      _ = (3200000 : ℝ) * (h : ℝ) ^ 2 := by push_cast; ring
      _ ≤ (3200000 : ℝ) * x ^ 2 := by gcongr
      _ ≤ ((n : ℝ) ^ (3 / 8 : ℝ)) * x ^ 2 := by gcongr
      _ = _ := by rw [hpow, ← Real.rpow_add hn0]; norm_num
  · rw [half_pow_exp, Real.exp_le_exp]
    have hh := mul_le_mul_of_nonneg_right hhalf hl.le
    change -(h : ℝ) * Real.log 2 ≤ -(Real.log 2 / 2) * x
    nlinarith

open OMA.S_arxiv_2507_05417

private lemma singular_is_prob {n : ℕ} (d : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    singularProbability d A = prob (fun s => (shiftedBand d A s).det = 0) := by
  let S : Set (Fin n → Fin n → Bool) := {s | (shiftedBand d A s).det = 0}
  have hf : S.Finite := Set.toFinite _
  have he : hf.toFinset = Finset.univ.filter (fun s => (shiftedBand d A s).det = 0) := by
    ext s
    simp [S]
  change (S.ncard : ℝ) / (2 : ℝ) ^ (n * n) = _
  rw [prob_eq_card, Set.ncard_eq_toFinset_card S hf, he]
  simp [← pow_mul]
  congr 1
  ext s
  simp

private def modOffset {n p : ℕ} [Fact p.Prime] (d : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) (ZMod p) :=
  fun i j => ((A i j : ZMod p) - (if onBand d i j then 1 else 0)) / (2 : ZMod p)

private lemma cast_shifted {p n : ℕ} [Fact p.Prime] (hp : (2 : ZMod p) ≠ 0)
    (d : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (s : Fin n → Fin n → Bool) :
    (shiftedBand d A s).map (fun z : ℤ => (z : ZMod p)) =
      (2 : ZMod p) • bandBits d (modOffset d A) s := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, shiftedBand, bandBits, modOffset]
  have hcancel (z : ZMod p) : 2 * (z / 2) = z := by rw [mul_comm, div_mul_cancel₀ _ hp]
  rw [mul_add, hcancel]
  by_cases hd : ((i.val : ℤ) - (j.val : ℤ)).natAbs ≤ d
  · cases s i j <;> simp [onBand, hd, bit] <;> ring
  · simp [onBand, hd]

private lemma singular_le_mod {p n : ℕ} [Fact p.Prime] (hp : 2 < p)
    (d : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    singularProbability d A ≤ prob (fun s => (bandBits d (modOffset (p := p) d A) s).det = 0) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hd)
  rw [singular_is_prob]
  apply prob_mono
  intro s hs
  have hz := congrArg (Int.castRingHom (ZMod p)) hs
  rw [RingHom.map_det, map_zero] at hz
  change ((shiftedBand d A s).map (fun z : ℤ => (z : ZMod p))).det = 0 at hz
  rw [cast_shifted h2, Matrix.det_smul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ h2)

end
end BandInvertibility

open BandInvertibility

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_05417.main := by
  intro α hα _ β _
  obtain ⟨N, hN⟩ := eventual_scales
  have hc : 0 < Real.log 2 / 2 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  refine ⟨Real.log 2 / 2, 1 / 16, hc, by norm_num, N, ?_⟩
  intro n d hn hd _ A
  obtain ⟨hn1, h, hh, hnh, hblock, hexp⟩ := hN n hn
  let k := 4 * h
  let b := 100000 * k ^ 2
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hb : 0 < b := by dsimp [b]; positivity
  have hbr : ((2 * b : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := hblock
  have hbd : 2 * b ≤ d := by
    have hr := hbr.trans ((Real.rpow_le_rpow_of_exponent_le hn1 hα.le).trans hd)
    exact_mod_cast hr
  have hbn : 2 * b ≤ n := by
    have hr : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
    exact_mod_cast hbr.trans hr
  have hnk : n ≤ 2 ^ k :=
    hnh.trans (pow_le_pow_right₀ (by decide) (by dsimp [k]; omega))
  obtain ⟨p, hp, hp₂, hpU, hpM⟩ := choose_prime k
  let _ : Fact p.Prime := ⟨hp⟩
  let q := 2 * (n : ℝ) * (1 / 2 : ℝ) ^ k
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hDense (m : ℕ) (hm : b ≤ m) (hm' : m < 2 * b)
      (M : Matrix (Fin m) (Fin m) (ZMod p)) : prob (fun s => (dense M s).det = 0) ≤ q :=
    uniform_dense hk hm (hm'.le.trans hbn) hnk hpU hpM M
  calc
    _ ≤ _ := singular_le_mod (p := p) hp₂ d A
    _ ≤ (n : ℝ) * q := band_iter b d q hq hb hbd hDense n (by omega) (modOffset d A)
    _ ≤ (1 / 2 : ℝ) ^ h := squeeze_error hh hnh
    _ ≤ _ := hexp
