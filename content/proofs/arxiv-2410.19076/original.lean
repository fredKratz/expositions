import OMAStatements.S_arxiv_2410_19076
import Mathlib

-- Problem: Minimizing Monochromatic Subgraphs of $K_{n,n}$
-- Upstream: formal-conjectures statements/arxiv-2410.19076.lean:0 (declaration OMA.S_arxiv_2410_19076.main)
-- Credit: @draonbioetl (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof outline.

Upper bound: partition the colors into blocks of size t and t + 1. Rows use the blocks,
columns use transversals indexed by Fin t × Fin (t + 1), with uniform weight.

Lower bound: suppose m < M. Put z(R) = M * |R| - 1, which is positive on both supports, and
X = ∑ a(R) / z(R), Y = ∑ b(S) / z(S). Cauchy-Schwarz together with cross-intersection gives
X * Y ≤ 1. With x = ∑ a(R) z(R) and y = ∑ b(S) z(S), we have 1 ≤ X * x, 1 ≤ Y * y, the chord bound
for the integer grid z = M * n - 1 (between n = t and n = t + 1), and x + y < M ^ 2 * r - 2.
An elementary argument then forces X * Y > 1, a contradiction.
-/

namespace OMA.Arxiv241019076

open Finset
open scoped BigOperators
open OMA.S_arxiv_2410_19076 (Feasible ColorDistribution colorFraction)

/-! ### Sums of color fractions -/

lemma sum_col_mul {r : ℕ} (w : ColorDistribution r) (f : Fin r → ℝ) :
    ∑ i, colorFraction w i * f i = ∑ R, w R * ∑ i ∈ R, f i := by
  unfold colorFraction
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => i ∈ R)]
  have h1 : ∑ i ∈ univ.filter (fun i => ¬ i ∈ R), (if i ∈ R then w R else 0) * f i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [if_neg (Finset.mem_filter.1 hi).2, zero_mul]
  rw [h1, add_zero]
  have h2 : univ.filter (fun i => i ∈ R) = R := by ext i; simp
  rw [h2]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [if_pos hi]

lemma sum_col {r : ℕ} (w : ColorDistribution r) (T : Finset (Fin r)) :
    ∑ i ∈ T, colorFraction w i = ∑ S, w S * ((T ∩ S).card : ℝ) := by
  have h := sum_col_mul w (fun i => if i ∈ T then (1 : ℝ) else 0)
  have h1 : ∑ i, colorFraction w i * (if i ∈ T then (1 : ℝ) else 0) = ∑ i ∈ T, colorFraction w i := by
    simp
  rw [← h1, h]
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  rw [Finset.sum_boole, Finset.inter_comm, Finset.filter_mem_eq_inter]

/-! ### The elementary contradiction -/

lemma elementary {E O x y X Y : ℝ} (hE : 0 < E) (hO : 0 < O) (hx : 0 < x) (hy : 0 < y)
    (hX : 0 < X) (hY : 0 < Y) (hs : x + y < 2 * E + O - E ^ 2 * O) (h1 : 1 ≤ X * x) (h2 : 1 ≤ Y * y)
    (h3 : E + O - x ≤ E * O * X) (h4 : E + O - y ≤ E * O * Y) : 1 < X * Y := by
  have hEO : 0 < E * O := mul_pos hE hO
  by_cases c1 : 0 ≤ (E * O - 1) * (E - y)
  · have : E * O * y < E * O * X := by nlinarith
    have : y < X := lt_of_mul_lt_mul_left this hEO.le
    nlinarith [mul_lt_mul_of_pos_right this hY]
  by_cases c2 : 0 ≤ (E * O - 1) * (E - x)
  · have : E * O * x < E * O * Y := by nlinarith
    have : x < Y := lt_of_mul_lt_mul_left this hEO.le
    nlinarith [mul_lt_mul_of_pos_left this hX]
  push Not at c1 c2
  have h5 : 0 < (E * O - 1) ^ 2 * ((x - E) * (y - E)) := by
    have := mul_pos_of_neg_of_neg c1 c2
    nlinarith
  have h6 : 0 < (x - E) * (y - E) := by
    by_contra hc
    push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (E * O - 1)) hc
    linarith
  obtain ⟨p, hp⟩ : ∃ p, p = E + O - x := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = E + O - y := ⟨_, rfl⟩
  rw [← hp] at h3
  rw [← hq] at h4
  have hE2 : 0 < E ^ 2 * O := by positivity
  have h7 : O + E ^ 2 * O < p + q := by rw [hp, hq]; linarith
  have h8 : 0 < (O - p) * (O - q) := by
    have : (O - p) * (O - q) = (x - E) * (y - E) := by rw [hp, hq]; ring
    rw [this]; exact h6
  have h9 : (E * O) ^ 2 < p * q := by
    have := mul_lt_mul_of_pos_left h7 hO
    nlinarith
  have hpq : 0 < p * q := lt_trans (by positivity) h9
  have hp0 : 0 < p := by
    by_contra hc
    push Not at hc
    have hq0 : 0 < q := by linarith
    have := mul_nonpos_of_nonpos_of_nonneg hc hq0.le
    linarith
  have hq0 : 0 < q := by
    by_contra hc
    push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos hp0.le hc
    linarith
  have h10 : p * q ≤ (E * O * X) * (E * O * Y) := mul_le_mul h3 h4 hq0.le (by positivity)
  have h11 : (E * O) ^ 2 * 1 < (E * O) ^ 2 * (X * Y) := by nlinarith
  exact lt_of_mul_lt_mul_left h11 (by positivity)

/-! ### One-sided estimates -/

section side

variable {r : ℕ} {M : ℝ} {a : ColorDistribution r}

lemma wt_nonneg (ha : ∀ R, 0 ≤ a R) (hz : ∀ R, a R ≠ 0 → 0 < M * (R.card : ℝ) - 1)
    (R : Finset (Fin r)) : 0 ≤ a R * (M * (R.card : ℝ) - 1)⁻¹ := by
  by_cases h : a R = 0
  · simp [h]
  · exact mul_nonneg (ha R) (inv_nonneg.2 (hz R h).le)

lemma wt_nonneg' (ha : ∀ R, 0 ≤ a R) (hz : ∀ R, a R ≠ 0 → 0 < M * (R.card : ℝ) - 1)
    (R : Finset (Fin r)) : 0 ≤ a R * (M * (R.card : ℝ) - 1) := by
  by_cases h : a R = 0
  · simp [h]
  · exact mul_nonneg (ha R) (hz R h).le

lemma one_le_mul (ha : ∀ R, 0 ≤ a R) (hz : ∀ R, a R ≠ 0 → 0 < M * (R.card : ℝ) - 1)
    (hs : ∑ R, a R = 1) :
    1 ≤ (∑ R, a R * (M * (R.card : ℝ) - 1)⁻¹) * ∑ R, a R * (M * (R.card : ℝ) - 1) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := a)
    (f := fun R => a R * (M * (R.card : ℝ) - 1)⁻¹) (g := fun R => a R * (M * (R.card : ℝ) - 1))
    (fun R _ => wt_nonneg ha hz R) (fun R _ => wt_nonneg' ha hz R) (fun R _ => by
      refine le_of_eq ?_
      by_cases h : a R = 0
      · simp [h]
      · have := (hz R h).ne'
        field_simp)
  rw [hs] at h
  simpa using h

lemma chord (ha : ∀ R, 0 ≤ a R) (hz : ∀ R, a R ≠ 0 → 0 < M * (R.card : ℝ) - 1)
    (hs : ∑ R, a R = 1) (t : ℕ) :
    (M * t - 1) + (M * (t + 1) - 1) - ∑ R, a R * (M * (R.card : ℝ) - 1) ≤
      (M * t - 1) * (M * (t + 1) - 1) * ∑ R, a R * (M * (R.card : ℝ) - 1)⁻¹ := by
  have h1 : (M * t - 1) + (M * (t + 1) - 1) - ∑ R, a R * (M * (R.card : ℝ) - 1) =
      ∑ R, a R * ((M * t - 1) + (M * (t + 1) - 1) - (M * (R.card : ℝ) - 1)) := by
    simp_rw [mul_sub (a _) ((M * t - 1) + (M * (t + 1) - 1))]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun R _ => ?_
  by_cases h : a R = 0
  · simp [h]
  have hzR := hz R h
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (ha R)
  rw [← div_eq_mul_inv, le_div_iff₀ hzR]
  have hn : 0 ≤ ((R.card : ℝ) - t) * ((R.card : ℝ) - (t + 1)) := by
    rcases Nat.lt_or_ge t R.card with h' | h'
    · have : ((t : ℝ) + 1) ≤ R.card := by exact_mod_cast h'
      exact mul_nonneg (by linarith) (by linarith)
    · have : (R.card : ℝ) ≤ t := by exact_mod_cast h'
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have := mul_nonneg (sq_nonneg M) hn
  nlinarith

lemma sum_sq_le (ha : ∀ R, 0 ≤ a R) (hz : ∀ R, a R ≠ 0 → 0 < M * (R.card : ℝ) - 1)
    (hp : ∀ R, a R ≠ 0 → ∑ i ∈ R, colorFraction a i ≤ M * (R.card : ℝ) - 1) :
    ∑ i, colorFraction (fun R => a R * (M * (R.card : ℝ) - 1)⁻¹) i ^ 2 ≤
      ∑ R, a R * (M * (R.card : ℝ) - 1)⁻¹ := by
  have h1 : ∀ i, colorFraction (fun R => a R * (M * (R.card : ℝ) - 1)⁻¹) i ^ 2 ≤
      colorFraction (fun R => a R * (M * (R.card : ℝ) - 1)⁻¹ ^ 2) i * colorFraction a i := by
    intro i
    unfold colorFraction
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun R _ => ?_) (fun R _ => ?_)
      (fun R _ => ?_)
    · split_ifs
      · exact mul_nonneg (ha R) (sq_nonneg _)
      · exact le_rfl
    · split_ifs
      · exact ha R
      · exact le_rfl
    · refine le_of_eq ?_
      split_ifs
      · ring
      · ring
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [sum_col_mul]
  refine Finset.sum_le_sum fun R _ => ?_
  by_cases h : a R = 0
  · simp [h]
  have hzR := hz R h
  refine (mul_le_mul_of_nonneg_left (hp R h) (mul_nonneg (ha R) (sq_nonneg _))).trans (le_of_eq ?_)
  field_simp

end side

lemma sum_wt {r : ℕ} (M : ℝ) (a : ColorDistribution r) (hs : ∑ R, a R = 1) :
    ∑ R, a R * (M * (R.card : ℝ) - 1) = M * ∑ i, colorFraction a i - 1 := by
  have h := sum_col_mul a (fun _ => (1 : ℝ))
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
  rw [h, Finset.mul_sum]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  simp only [mul_one]
  rw [hs]
  congr 1
  exact Finset.sum_congr rfl fun R _ => by ring

/-! ### Positivity on the support -/

lemma support_pos {r : ℕ} {m M : ℝ} {a b : ColorDistribution r} (hm : m ≤ M)
    (ha : ∀ R, 0 ≤ a R) (hb : ∀ S, 0 ≤ b S) (hbs : ∑ S, b S = 1)
    (hd : ∀ R S, Disjoint R S → a R = 0 ∨ b S = 0)
    (hc : ∀ i, colorFraction a i + colorFraction b i ≤ m) (R : Finset (Fin r)) (hR : a R ≠ 0) :
    ∑ i ∈ R, colorFraction a i ≤ M * (R.card : ℝ) - 1 ∧ 0 < M * (R.card : ℝ) - 1 := by
  have hq : 1 ≤ ∑ i ∈ R, colorFraction b i := by
    rw [sum_col, ← hbs]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases h : b S = 0
    · simp [h]
    have hnd : ¬ Disjoint R S := fun hh => (hd R S hh).elim hR h
    have hne : (R ∩ S).Nonempty := Finset.not_disjoint_iff_nonempty_inter.1 hnd
    have : (1 : ℝ) ≤ ((R ∩ S).card : ℝ) := by exact_mod_cast hne.card_pos
    exact le_mul_of_one_le_right (hb S) this
  have hsum : ∑ i ∈ R, colorFraction a i + ∑ i ∈ R, colorFraction b i ≤ M * (R.card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun i _ => (hc i).trans hm).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hRne : R.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hq
    linarith
  have hpos : 0 < ∑ i ∈ R, colorFraction a i := by
    rw [sum_col]
    have haR : 0 < a R := lt_of_le_of_ne (ha R) (Ne.symm hR)
    refine lt_of_lt_of_le (b := a R * ((R ∩ R).card : ℝ)) ?_
      (Finset.single_le_sum (f := fun S => a S * ((R ∩ S).card : ℝ))
        (fun S _ => mul_nonneg (ha S) (Nat.cast_nonneg _)) (Finset.mem_univ R))
    rw [Finset.inter_self]
    exact mul_pos haR (by exact_mod_cast hRne.card_pos)
  exact ⟨by linarith, by linarith⟩

/-! ### The lower bound -/

set_option maxHeartbeats 1000000 in
lemma lower {r t : ℕ} {m M E O : ℝ} (hM : 0 < M) (hr : 0 < r) (hE : 0 < E) (hO : 0 < O)
    (hEO : (E = M * t - 1 ∧ O = M * (t + 1) - 1) ∨ (E = M * (t + 1) - 1 ∧ O = M * t - 1))
    (hid : M ^ 2 * r - 2 = 2 * E + O - E ^ 2 * O) (hf : Feasible r m) : M ≤ m := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, b, hab, has, hbs, hd, hc⟩ := hf
  have ha : ∀ R, 0 ≤ a R := fun R => (hab R).1.1
  have hb : ∀ R, 0 ≤ b R := fun R => (hab R).2.1
  have hA := support_pos hlt.le ha hb hbs hd hc
  have hB := support_pos (a := b) (b := a) hlt.le hb ha has
    (fun R S h => (hd S R h.symm).symm) (fun i => by rw [add_comm]; exact hc i)
  have hAz := fun R h => (hA R h).2
  have hBz := fun R h => (hB R h).2
  have sA := sum_sq_le ha hAz (fun R h => (hA R h).1)
  have sB := sum_sq_le hb hBz (fun R h => (hB R h).1)
  have oA := one_le_mul ha hAz has
  have oB := one_le_mul hb hBz hbs
  have cA := chord ha hAz has t
  have cB := chord hb hBz hbs t
  have wA := sum_wt M a has
  have wB := sum_wt M b hbs
  have nX := Finset.sum_nonneg fun R (_ : R ∈ (univ : Finset (Finset (Fin r)))) => wt_nonneg ha hAz R
  have nY := Finset.sum_nonneg fun R (_ : R ∈ (univ : Finset (Finset (Fin r)))) => wt_nonneg hb hBz R
  have nx := Finset.sum_nonneg fun R (_ : R ∈ (univ : Finset (Finset (Fin r)))) => wt_nonneg' ha hAz R
  have ny := Finset.sum_nonneg fun R (_ : R ∈ (univ : Finset (Finset (Fin r)))) => wt_nonneg' hb hBz R
  have nV : 0 ≤ ∑ i, colorFraction (fun S => b S * (M * (S.card : ℝ) - 1)⁻¹) i ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  -- cross-intersection
  have hcross : (∑ R, a R * (M * (R.card : ℝ) - 1)⁻¹) * (∑ S, b S * (M * (S.card : ℝ) - 1)⁻¹) ≤
      ∑ i, colorFraction (fun R => a R * (M * (R.card : ℝ) - 1)⁻¹) i *
        colorFraction (fun S => b S * (M * (S.card : ℝ) - 1)⁻¹) i := by
    rw [sum_col_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun R _ => ?_
    by_cases h : a R = 0
    · simp [h]
    refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg ha hAz R)
    rw [sum_col]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases h' : b S = 0
    · simp [h']
    have hne : (R ∩ S).Nonempty :=
      Finset.not_disjoint_iff_nonempty_inter.1 fun hh => (hd R S hh).elim h h'
    have : (1 : ℝ) ≤ ((R ∩ S).card : ℝ) := by exact_mod_cast hne.card_pos
    exact le_mul_of_one_le_right (wt_nonneg hb hBz S) this
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ
    (colorFraction (fun R => a R * (M * (R.card : ℝ) - 1)⁻¹))
    (colorFraction (fun S => b S * (M * (S.card : ℝ) - 1)⁻¹))
  have hsum : ∑ i, colorFraction a i + ∑ i, colorFraction b i ≤ r * m := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun i _ => hc i).trans (le_of_eq ?_)
    simp
  generalize (∑ i, colorFraction (fun R => a R * (M * (R.card : ℝ) - 1)⁻¹) i *
        colorFraction (fun S => b S * (M * (S.card : ℝ) - 1)⁻¹) i) = W at *
  generalize (∑ i, colorFraction (fun R => a R * (M * (R.card : ℝ) - 1)⁻¹) i ^ 2) = U at *
  generalize (∑ i, colorFraction (fun S => b S * (M * (S.card : ℝ) - 1)⁻¹) i ^ 2) = V at *
  generalize (∑ R, a R * (M * (R.card : ℝ) - 1)⁻¹) = X at *
  generalize (∑ R, b R * (M * (R.card : ℝ) - 1)⁻¹) = Y at *
  generalize (∑ R, a R * (M * (R.card : ℝ) - 1)) = x at *
  generalize (∑ R, b R * (M * (R.card : ℝ) - 1)) = y at *
  have hX : 0 < X := lt_of_le_of_ne nX (by rintro rfl; linarith)
  have hY : 0 < Y := lt_of_le_of_ne nY (by rintro rfl; linarith)
  have hx : 0 < x := lt_of_le_of_ne nx (by rintro rfl; linarith)
  have hy : 0 < y := lt_of_le_of_ne ny (by rintro rfl; linarith)
  have hXY : 0 < X * Y := mul_pos hX hY
  have hle : X * Y ≤ 1 := by
    have h1 : (X * Y) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ hXY.le hcross 2
    have h2 : U * V ≤ X * Y := mul_le_mul sA sB nV nX
    have h3 : (X * Y) * (X * Y) ≤ (X * Y) * 1 := by
      rw [mul_one, ← sq]
      exact h1.trans (hcs.trans h2)
    exact le_of_mul_le_mul_left h3 hXY
  have hxy : x + y < 2 * E + O - E ^ 2 * O := by
    rw [← hid, wA, wB]
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have h1 := mul_le_mul_of_nonneg_left hsum hM.le
    have h2 : M * (r * m) < M * (r * M) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt hr') hM
    have h3 : M * (r * M) = M ^ 2 * r := by ring
    rw [h3] at h2
    rw [mul_add] at h1
    linarith
  have hgt : 1 < X * Y := by
    refine elementary hE hO hx hy hX hY hxy oA oB ?_ ?_
    · rcases hEO with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact cA
      · rw [h1, h2, add_comm (M * ((t : ℝ) + 1) - 1), mul_comm (M * ((t : ℝ) + 1) - 1)]; exact cA
    · rcases hEO with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact cB
      · rw [h1, h2, add_comm (M * ((t : ℝ) + 1) - 1), mul_comm (M * ((t : ℝ) + 1) - 1)]; exact cB
  exact absurd hle (not_le.2 hgt)

/-! ### Membership -/

lemma feasible_of_indexed {r : ℕ} {M : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (α : ι → ℝ) (β : κ → ℝ) (R : ι → Finset (Fin r)) (S : κ → Finset (Fin r))
    (hα : ∀ k, 0 ≤ α k) (hβ : ∀ l, 0 ≤ β l) (hαs : ∑ k, α k = 1) (hβs : ∑ l, β l = 1)
    (hX : ∀ k l, ¬ Disjoint (R k) (S l))
    (hM : ∀ i, (∑ k, if i ∈ R k then α k else 0) + (∑ l, if i ∈ S l then β l else 0) ≤ M) :
    Feasible r M := by
  have key : ∀ {τ : Type} [Fintype τ] (γ : τ → ℝ) (T : τ → Finset (Fin r)),
      ∑ A : Finset (Fin r), (∑ k, if T k = A then γ k else 0) = ∑ k, γ k := by
    intro τ _ γ T
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  have keyc : ∀ {τ : Type} [Fintype τ] (γ : τ → ℝ) (T : τ → Finset (Fin r)) (i : Fin r),
      colorFraction (fun A => ∑ k, if T k = A then γ k else 0) i =
        ∑ k, if i ∈ T k then γ k else 0 := by
    intro τ _ γ T i
    unfold colorFraction
    have : ∀ A : Finset (Fin r), (if i ∈ A then (∑ k, if T k = A then γ k else 0) else 0) =
        ∑ k, if T k = A then (if i ∈ T k then γ k else 0) else 0 := by
      intro A
      by_cases h : i ∈ A
      · rw [if_pos h]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h' : T k = A
        · rw [if_pos h', if_pos h', if_pos (h' ▸ h)]
        · rw [if_neg h', if_neg h']
      · rw [if_neg h]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases h' : T k = A
        · rw [if_pos h', if_neg (h' ▸ h)]
        · rw [if_neg h']
    simp_rw [this]
    exact key _ _
  have nn : ∀ {τ : Type} [Fintype τ] (γ : τ → ℝ) (T : τ → Finset (Fin r)), (∀ k, 0 ≤ γ k) →
      ∀ A, 0 ≤ ∑ k, if T k = A then γ k else 0 := by
    intro τ _ γ T h A
    refine Finset.sum_nonneg fun k _ => ?_
    split_ifs
    · exact h k
    · exact le_rfl
  have le1 : ∀ {τ : Type} [Fintype τ] (γ : τ → ℝ) (T : τ → Finset (Fin r)), (∀ k, 0 ≤ γ k) →
      ∑ k, γ k = 1 → ∀ A, (∑ k, if T k = A then γ k else 0) ≤ 1 := by
    intro τ _ γ T h hs A
    rw [← hs]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs
    · exact le_rfl
    · exact h k
  refine ⟨fun A => ∑ k, if R k = A then α k else 0, fun A => ∑ l, if S l = A then β l else 0,
    fun A => ⟨⟨nn α R hα A, le1 α R hα hαs A⟩, ⟨nn β S hβ A, le1 β S hβ hβs A⟩⟩,
    (key α R).trans hαs, (key β S).trans hβs, ?_, ?_⟩
  · intro A B hAB
    by_contra hc
    rw [not_or] at hc
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc.1
    obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc.2
    have h1 : R k = A := by by_contra h; exact hk (if_neg h)
    have h2 : S l = B := by by_contra h; exact hl (if_neg h)
    exact hX k l (h1 ▸ h2 ▸ hAB)
  · intro i
    rw [keyc, keyc]
    exact hM i

lemma mem {r t n₁ n₂ : ℕ} {M : ℝ} (ht : 0 < t) (hn : n₁ * t + n₂ * (t + 1) = r)
    (h1 : 1 / (t : ℝ) ≤ M) (hs : n₁ * (M - 1 / t) + n₂ * (M - 1 / ((t : ℝ) + 1)) = 1) :
    Feasible r M := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have h2 : 1 / ((t : ℝ) + 1) ≤ M := le_trans (one_div_le_one_div_of_le ht' (by linarith)) h1
  have e : Fin r ≃ (Fin n₁ × Fin t) ⊕ (Fin n₂ × Fin (t + 1)) :=
    Fintype.equivOfCardEq (by simp [hn])
  obtain ⟨R, hR⟩ : ∃ R : Fin n₁ ⊕ Fin n₂ → Finset (Fin r), ∀ k i, i ∈ R k ↔
      Sum.elim (fun u => k = Sum.inl u.1) (fun u => k = Sum.inr u.1) (e i) := by
    classical
    exact ⟨fun k => univ.filter fun i =>
      Sum.elim (fun u => k = Sum.inl u.1) (fun u => k = Sum.inr u.1) (e i),
      fun k i => by rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ i)⟩
  obtain ⟨S, hS⟩ : ∃ S : Fin t × Fin (t + 1) → Finset (Fin r), ∀ l i, i ∈ S l ↔
      Sum.elim (fun u => l.1 = u.2) (fun u => l.2 = u.2) (e i) := by
    classical
    exact ⟨fun l => univ.filter fun i =>
      Sum.elim (fun u => l.1 = u.2) (fun u => l.2 = u.2) (e i),
      fun l i => by rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ i)⟩
  have s1 : ∀ y : Fin t, (∑ l : Fin t × Fin (t + 1),
      if l.1 = y then 1 / ((t : ℝ) * (t + 1)) else 0) = 1 / (t : ℝ) := by
    intro y
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have s2 : ∀ z : Fin (t + 1), (∑ l : Fin t × Fin (t + 1),
      if l.2 = z then 1 / ((t : ℝ) * (t + 1)) else 0) = 1 / ((t : ℝ) + 1) := by
    intro z
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine feasible_of_indexed (ι := Fin n₁ ⊕ Fin n₂) (κ := Fin t × Fin (t + 1))
    (Sum.elim (fun _ => M - 1 / (t : ℝ)) (fun _ => M - 1 / ((t : ℝ) + 1)))
    (fun _ => 1 / ((t : ℝ) * (t + 1))) R S ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (k | k)
    · exact sub_nonneg.2 h1
    · exact sub_nonneg.2 h2
  · intro _; positivity
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact hs
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp
  · rintro (k | k) ⟨y, z⟩
    · rw [Finset.not_disjoint_iff]
      refine ⟨e.symm (Sum.inl (k, y)), ?_, ?_⟩
      · rw [hR, Equiv.apply_symm_apply, Sum.elim_inl]
      · rw [hS, Equiv.apply_symm_apply, Sum.elim_inl]
    · rw [Finset.not_disjoint_iff]
      refine ⟨e.symm (Sum.inr (k, z)), ?_, ?_⟩
      · rw [hR, Equiv.apply_symm_apply, Sum.elim_inr]
      · rw [hS, Equiv.apply_symm_apply, Sum.elim_inr]
  · intro i
    rcases hi : e i with ⟨j, y⟩ | ⟨j, z⟩
    · have a1 : (∑ k, if i ∈ R k then (Sum.elim (fun _ => M - 1 / (t : ℝ))
          (fun _ => M - 1 / ((t : ℝ) + 1)) k : ℝ) else 0) = M - 1 / (t : ℝ) := by
        rw [Finset.sum_eq_single (Sum.inl j)]
        · rw [if_pos ((hR _ _).2 (by rw [hi, Sum.elim_inl])), Sum.elim_inl]
        · intro k _ hk
          refine if_neg fun h => hk ?_
          rw [hR, hi, Sum.elim_inl] at h
          exact h
        · intro h; exact absurd (Finset.mem_univ _) h
      have b1 : (∑ l, if i ∈ S l then 1 / ((t : ℝ) * (t + 1)) else 0) = 1 / (t : ℝ) := by
        rw [← s1 y]
        refine Finset.sum_congr rfl fun l _ => if_congr ?_ rfl rfl
        rw [hS, hi, Sum.elim_inl]
      exact (add_le_add a1.le b1.le).trans (by linarith)
    · have a1 : (∑ k, if i ∈ R k then (Sum.elim (fun _ => M - 1 / (t : ℝ))
          (fun _ => M - 1 / ((t : ℝ) + 1)) k : ℝ) else 0) = M - 1 / ((t : ℝ) + 1) := by
        rw [Finset.sum_eq_single (Sum.inr j)]
        · rw [if_pos ((hR _ _).2 (by rw [hi, Sum.elim_inr])), Sum.elim_inr]
        · intro k _ hk
          refine if_neg fun h => hk ?_
          rw [hR, hi, Sum.elim_inr] at h
          exact h
        · intro h; exact absurd (Finset.mem_univ _) h
      have b1 : (∑ l, if i ∈ S l then 1 / ((t : ℝ) * (t + 1)) else 0) = 1 / ((t : ℝ) + 1) := by
        rw [← s2 z]
        refine Finset.sum_congr rfl fun l _ => if_congr ?_ rfl rfl
        rw [hS, hi, Sum.elim_inr]
      exact (add_le_add a1.le b1.le).trans (by linarith)

/-! ### The two cases -/

lemma caseI {r t : ℕ} (hr : 0 < r) (ht : 0 < t) (h1 : t ^ 2 ≤ r) (h2 : r ≤ t * (t + 1)) :
    IsLeast {m | Feasible r m}
      (2 / (t : ℝ) + 1 / ((t : ℝ) + 1) + (r : ℝ) / ((t : ℝ) * (t + 1)) - (r : ℝ) / (t : ℝ) ^ 2) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h2' : (r : ℝ) ≤ t * (t + 1) := by exact_mod_cast h2
  obtain ⟨M, hM⟩ : ∃ M, M = 2 / (t : ℝ) + 1 / ((t : ℝ) + 1) + (r : ℝ) / ((t : ℝ) * (t + 1)) -
    (r : ℝ) / (t : ℝ) ^ 2 := ⟨_, rfl⟩
  rw [← hM]
  have hEq : M * t - 1 = 1 + (t ^ 2 - r) / (t * (t + 1)) := by
    rw [hM]; field_simp; ring
  have hE : 0 < M * t - 1 := by
    have : M * t - 1 = (t * (t + 1) - r + t ^ 2) / (t * (t + 1)) := by
      rw [hEq]; field_simp; ring
    rw [this]
    have : 0 < (t : ℝ) ^ 2 := by positivity
    exact div_pos (by linarith) (by positivity)
  have hM0 : 0 < M := by
    by_contra hc
    push Not at hc
    have := mul_nonpos_of_nonpos_of_nonneg hc ht'.le
    linarith
  constructor
  · refine mem (t := t) (n₁ := t * (t + 1) - r) (n₂ := r - t ^ 2) ht ?_ ?_ ?_
    · zify [h1, h2]; ring
    · rw [div_le_iff₀ ht']; linarith
    · push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
      rw [hM]; field_simp; ring
  · intro m hm
    refine lower (t := t) hM0 hr hE (O := M * (t + 1) - 1) (by linarith) (Or.inl ⟨rfl, rfl⟩) ?_ hm
    rw [hM]; field_simp; ring

lemma caseII {r t : ℕ} (hr : 0 < r) (ht : 0 < t) (h1 : t * (t + 1) ≤ r) (h2 : r ≤ (t + 1) ^ 2) :
    IsLeast {m | Feasible r m}
      (2 / ((t : ℝ) + 1) + 1 / (t : ℝ) + (r : ℝ) / ((t : ℝ) + 1) ^ 2 -
        (r : ℝ) / ((t : ℝ) * (t + 1))) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  rcases Nat.eq_or_lt_of_le h2 with heq | hlt
  · have h := caseI (t := t + 1) hr (Nat.succ_pos t) heq.ge (by rw [heq]; nlinarith)
    convert h using 1
    rw [heq]
    push_cast
    field_simp
    ring
  have hlt' : (r : ℝ) < (t + 1) ^ 2 := by exact_mod_cast hlt
  obtain ⟨M, hM⟩ : ∃ M, M = 2 / ((t : ℝ) + 1) + 1 / (t : ℝ) + (r : ℝ) / ((t : ℝ) + 1) ^ 2 -
        (r : ℝ) / ((t : ℝ) * (t + 1)) := ⟨_, rfl⟩
  rw [← hM]
  have hO : 0 < M * t - 1 := by
    have : M * t - 1 = (((t + 1) ^ 2 - r) + t ^ 2 - 1) / (t + 1) ^ 2 := by
      rw [hM]; field_simp; ring
    rw [this]
    exact div_pos (by nlinarith) (by positivity)
  have hM0 : 0 < M := by
    by_contra hc
    push Not at hc
    have := mul_nonpos_of_nonpos_of_nonneg hc ht'.le
    linarith
  constructor
  · refine mem (t := t) (n₁ := (t + 1) ^ 2 - r) (n₂ := r - t * (t + 1)) ht ?_ ?_ ?_
    · zify [h1, h2]; ring
    · rw [div_le_iff₀ ht']; linarith
    · push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
      rw [hM]; field_simp; ring
  · intro m hm
    refine lower (t := t) hM0 hr (E := M * (t + 1) - 1) (by linarith) hO (Or.inr ⟨rfl, rfl⟩) ?_ hm
    rw [hM]; field_simp; ring

end OMA.Arxiv241019076

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_19076.main := by
  intro r t hr ht x y
  exact ⟨fun h1 h2 => OMA.Arxiv241019076.caseI hr ht h1 h2,
    fun h1 h2 => OMA.Arxiv241019076.caseII hr ht h1 h2⟩
