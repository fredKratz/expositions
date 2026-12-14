import OMAStatements.S_arxiv_2502_17142
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Sublists
import Mathlib.Logic.Relation

/-!
# Disproof of the sparse multi-graph partial-alignment threshold conjecture

We refute Conjecture 1 of Vassaux and Massoulié (`arXiv:2502.17142`) for `q = 2`
(three correlated Erdős–Rényi graphs), `intensity = 293 / 32`, and `s = 1 / 4`, where
`intensity * s * (1 - (1 - s) ^ 2) = 2051 / 2048 > 1`.

The mechanism is a two-stage posterior symmetry showing that for any `ε > 0` and any
estimator, the success probability is eventually bounded strictly below `1`:
1. The exact posterior probability of an alignment `π = (π₀, π₁)` given an observation `G`
   is proportional to `γ_n ^ W(pull G π)`, where `γ_n = Θ(n)` and `W` sums `(#active - 1)`
   over all edges.
2. In the first stage, we perturb `π₀` (fixing `π₁`) by swapping every isolated `(0, 1, 1)`
   edge of `H₁ = G₁ ∩ (G₀ ∪ G₂)` with a vertex-disjoint `(1, 0, 0)` edge whose endpoints are
   isolated in `H₁`. Every such swap satisfies `W(z') ≥ W(z)`, loses only an `exp(O(n))`
   out-degree/in-degree factor (since the available matching exceeds the isolated `(0, 1, 1)`
   edges by a strict linear margin), and deletes all isolated `(0, 1, 1)` edges from
   `H₂ = G₂ ∩ (G₀ ∪ G₁)` while adding only `O(1)` accidental edges on average.
3. Deleting the isolated `(0, 1, 1)` edges of `H₁` drops the exact 3-state transfer-matrix
   spectral radius of simple paths in `H₂` from `c = 2051 / 2048 > 1` down to `< 0.993 < 1`,
   making the resulting graph `H₂` strictly subcritical so almost all vertices lie in bounded
   connected components of size `≤ T(ε)`.
4. In the second stage, we permute isomorphic ordered bounded components of `H₂` via `π₁`,
   again satisfying `W(z'') ≥ W(z')` and gaining an `exp(Ω_ε(n log n))` factor against any
   fixed target `estimate G`, which overwhelms the `exp(O(n))` factor from the first stage.
-/

namespace Arxiv250217142Disproof

open Filter OMA.S_arxiv_2502_17142
open scoped BigOperators Topology Classical

noncomputable section

/-! ## Parameters and basic edge combinatorics -/

def lam : ℝ := 293 / 32
def sParam : ℝ := 1 / 4
def cParam : ℝ := 2051 / 2048
def aParam : ℝ := 879 / 2048
def bParam : ℝ := 293 / 2048
def r100Param : ℝ := 2637 / 2048
def psParam : ℝ := 293 / 128

lemma params_valid :
    (1 : ℕ) ≤ 2 ∧ 0 < lam ∧ 0 < sParam ∧ sParam < 1 ∧
      1 < lam * sParam * (1 - (1 - sParam) ^ 2) := by
  simp only [lam, sParam]
  norm_num

abbrev Pat := Fin 3 → Bool

def pm (n : ℕ) (x : Pat) : ℝ := patternMass n lam sParam x

def law (n : ℕ) (z : EdgePatterns n 2) : ℝ := ∏ e : Edge n, pm n (z e)

def patCount (x : Pat) : ℕ :=
  (if x 0 then 1 else 0) + (if x 1 then 1 else 0) + (if x 2 then 1 else 0)

def weightW {n : ℕ} (z : EdgePatterns n 2) : ℕ :=
  ∑ e : Edge n, (patCount (z e) - 1)

def mkPat (b0 b1 b2 : Bool) : Pat := ![b0, b1, b2]

lemma lam_div_lt_one {n : ℕ} (hn : 10 ≤ n) : lam / (n : ℝ) < 1 := by
  have hn' : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [div_lt_one (by linarith)]
  simp only [lam]; linarith

lemma pm_eq {n : ℕ} (hn : 10 ≤ n) (x : Pat) :
    pm n x = (if patCount x = 0 then 1 - lam / (n : ℝ) else 0) +
      (lam / (n : ℝ)) * (sParam ^ patCount x * (1 - sParam) ^ (3 - patCount x)) := by
  have hmin : min 1 (lam / (n : ℝ)) = lam / (n : ℝ) := min_eq_right (le_of_lt (lam_div_lt_one hn))
  have hall : (∀ j : Fin 3, x j = false) ↔ (x 0 = false ∧ x 1 = false ∧ x 2 = false) :=
    ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ j => by fin_cases j <;> assumption⟩
  have hprod : (∏ j : Fin 3, if x j = true then sParam else 1 - sParam) =
      (if x 0 = true then sParam else 1 - sParam) *
      (if x 1 = true then sParam else 1 - sParam) *
      (if x 2 = true then sParam else 1 - sParam) := by
    rw [Fin.prod_univ_three]
  have hpc : patCount x =
      (if x 0 = true then 1 else 0) + (if x 1 = true then 1 else 0) +
        (if x 2 = true then 1 else 0) := rfl
  rw [pm, patternMass, hmin, hprod, hpc]
  rcases Bool.dichotomy (x 0) with h0 | h0 <;> rcases Bool.dichotomy (x 1) with h1 | h1 <;>
    rcases Bool.dichotomy (x 2) with h2 | h2 <;>
    (rw [if_congr hall rfl rfl, h0, h1, h2]; norm_num [sParam])

lemma pm_pos {n : ℕ} (hn : 10 ≤ n) (x : Pat) : 0 < pm n x := by
  rw [pm_eq hn]
  have hlt : lam / (n : ℝ) < 1 := lam_div_lt_one hn
  have hpos : 0 < lam / (n : ℝ) := div_pos (by simp [lam]) (by positivity)
  have hs : 0 < sParam := by simp [sParam]
  have hs1 : 0 < 1 - sParam := by simp [sParam]; norm_num
  have hterm : 0 < (lam / (n : ℝ)) * (sParam ^ patCount x * (1 - sParam) ^ (3 - patCount x)) := by
    positivity
  split_ifs
  · linarith
  · linarith

lemma law_nonneg {n : ℕ} (hn : 10 ≤ n) (z : EdgePatterns n 2) : 0 ≤ law n z :=
  Finset.prod_nonneg fun e _ => le_of_lt (pm_pos hn (z e))

lemma sum_pat_eq (f : Pat → ℝ) :
    (∑ x : Pat, f x) = ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, f (mkPat b0 b1 b2) := by
  let eqv : (Bool × Bool × Bool) ≃ Pat :=
    { toFun := fun t => mkPat t.1 t.2.1 t.2.2
      invFun := fun x => (x 0, x 1, x 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun x => by ext j; fin_cases j <;> rfl }
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _

lemma sum_pm {n : ℕ} (hn : 10 ≤ n) : ∑ x : Pat, pm n x = 1 := by
  rw [sum_pat_eq]
  simp only [Fintype.sum_bool, pm_eq hn, mkPat, patCount, sParam,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num; ring

lemma sum_pat_filter (p : Pat → Prop) [∀ x, Decidable (p x)] (f : Pat → ℝ) :
    (∑ x : Pat, if p x then f x else 0) =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        if p (mkPat b0 b1 b2) then f (mkPat b0 b1 b2) else 0 :=
  sum_pat_eq (fun x => if p x then f x else 0)

lemma sum_law {n : ℕ} (hn : 10 ≤ n) : ∑ z : EdgePatterns n 2, law n z = 1 := by
  simp only [law, ← Fintype.prod_sum, sum_pm hn, Finset.prod_const_one]

/-- Expectation of a product of edge factors over a subset `S` of edges. -/
lemma expect_prod_edges {n : ℕ} (hn : 10 ≤ n) (S : Finset (Edge n))
    (g : Edge n → Pat → ℝ) :
    (∑ z : EdgePatterns n 2, (∏ e ∈ S, g e (z e)) * law n z) =
      ∏ e ∈ S, ∑ x : Pat, g e x * pm n x := by
  have hrewrite : ∀ z : EdgePatterns n 2,
      (∏ e ∈ S, g e (z e)) * law n z =
        ∏ e : Edge n, (if e ∈ S then g e (z e) * pm n (z e) else pm n (z e)) := by
    intro z
    simp only [law]
    have hsplit : ∀ f1 f2 : Edge n → ℝ,
        (∏ e ∈ S, f1 e) * (∏ e : Edge n, f2 e) =
          ∏ e : Edge n, (if e ∈ S then f1 e * f2 e else f2 e) := by
      intro f1 f2
      rw [← Finset.prod_mul_prod_compl S f2, ← mul_assoc, ← Finset.prod_mul_distrib]
      have h1 : ∏ e ∈ S, f1 e * f2 e =
          ∏ e ∈ S, (if e ∈ S then f1 e * f2 e else f2 e) :=
        Finset.prod_congr rfl fun e he => (if_pos he).symm
      have h2 : ∏ e ∈ Sᶜ, f2 e =
          ∏ e ∈ Sᶜ, (if e ∈ S then f1 e * f2 e else f2 e) :=
        Finset.prod_congr rfl fun e he => (if_neg (Finset.mem_compl.mp he)).symm
      rw [h1, h2, Finset.prod_mul_prod_compl]
    exact hsplit (fun e => g e (z e)) (fun e => pm n (z e))
  simp_rw [hrewrite]
  rw [(Fintype.prod_sum (fun e x => if e ∈ S then g e x * pm n x else pm n x)).symm]
  rw [← Finset.prod_mul_prod_compl S]
  have h1 : (∏ e ∈ S, ∑ x : Pat, if e ∈ S then g e x * pm n x else pm n x) =
      ∏ e ∈ S, ∑ x : Pat, g e x * pm n x :=
    Finset.prod_congr rfl fun e he => Finset.sum_congr rfl fun x _ => if_pos he
  have h2 : (∏ e ∈ Sᶜ, ∑ x : Pat, if e ∈ S then g e x * pm n x else pm n x) = 1 := by
    refine Finset.prod_eq_one fun e he => ?_
    have hne : e ∉ S := Finset.mem_compl.mp he
    simp_rw [if_neg hne]
    exact sum_pm hn
  rw [h1, h2, mul_one]

/-- Probability of independent per-edge predicates over a subset `S`. -/
lemma prob_iff {n : ℕ} {P Q : EdgePatterns n 2 → Prop}
    [∀ z, Decidable (P z)] [∀ z, Decidable (Q z)] (h : ∀ z, P z ↔ Q z) :
    (∑ z : EdgePatterns n 2, if P z then law n z else 0) =
      ∑ z : EdgePatterns n 2, if Q z then law n z else 0 :=
  Finset.sum_congr rfl fun z _ => by
    by_cases hp : P z
    · rw [if_pos hp, if_pos ((h z).mp hp)]
    · rw [if_neg hp, if_neg (fun hq => hp ((h z).mpr hq))]

lemma prob_edges {n : ℕ} (hn : 10 ≤ n) (S : Finset (Edge n)) (P : Edge n → Pat → Prop)
    [∀ e x, Decidable (P e x)] :
    (∑ z : EdgePatterns n 2, if ∀ e ∈ S, P e (z e) then law n z else 0) =
      ∏ e ∈ S, ∑ x : Pat, if P e x then pm n x else 0 := by
  have h1 : ∀ z : EdgePatterns n 2,
      (if ∀ e ∈ S, P e (z e) then law n z else 0) =
        (∏ e ∈ S, if P e (z e) then (1 : ℝ) else 0) * law n z := by
    intro z
    by_cases h : ∀ e ∈ S, P e (z e)
    · rw [if_pos h, Finset.prod_eq_one (fun e he => if_pos (h e he)), one_mul]
    · rw [if_neg h]; push Not at h; rcases h with ⟨e, he, hne⟩
      rw [Finset.prod_eq_zero he (if_neg hne), zero_mul]
  simp_rw [h1]
  rw [expect_prod_edges hn S (fun e x => if P e x then (1 : ℝ) else 0)]
  refine Finset.prod_congr rfl fun e _ => Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

lemma prob_two_disjoint {n : ℕ} (hn : 10 ≤ n) {S1 S2 : Finset (Edge n)} (hd : Disjoint S1 S2)
    (P1 P2 : Edge n → Pat → Prop) [∀ e x, Decidable (P1 e x)] [∀ e x, Decidable (P2 e x)] :
    (∑ z : EdgePatterns n 2,
      if (∀ e ∈ S1, P1 e (z e)) ∧ (∀ e ∈ S2, P2 e (z e)) then law n z else 0) =
      (∏ e ∈ S1, ∑ x : Pat, if P1 e x then pm n x else 0) *
      (∏ e ∈ S2, ∑ x : Pat, if P2 e x then pm n x else 0) := by
  let P : Edge n → Pat → Prop := fun e x => if e ∈ S1 then P1 e x else P2 e x
  have heq : ∀ z : EdgePatterns n 2,
      ((∀ e ∈ S1, P1 e (z e)) ∧ (∀ e ∈ S2, P2 e (z e))) ↔
        (∀ e ∈ S1 ∪ S2, P e (z e)) := by
    intro z; constructor
    · rintro ⟨h1, h2⟩ e he
      simp only [P]
      by_cases hm : e ∈ S1
      · rw [if_pos hm]; exact h1 e hm
      · rw [if_neg hm]; exact h2 e ((Finset.mem_union.mp he).resolve_left hm)
    · intro h; refine ⟨fun e he => ?_, fun e he => ?_⟩
      · have h' := h e (Finset.mem_union_left S2 he); simp only [P, if_pos he] at h'; exact h'
      · have hne : e ∉ S1 := Finset.disjoint_right.mp hd he
        have h' := h e (Finset.mem_union_right S1 he); simp only [P, if_neg hne] at h'; exact h'
  rw [prob_iff heq, prob_edges hn _ P, Finset.prod_union hd]
  congr 1
  · refine Finset.prod_congr rfl fun e he => Finset.sum_congr rfl fun x _ => by simp only [P, if_pos he]
  · refine Finset.prod_congr rfl fun e he => Finset.sum_congr rfl fun x _ => by
      have hne : e ∉ S1 := Finset.disjoint_right.mp hd he; simp only [P, if_neg hne]

lemma prob_of_imp {n : ℕ} (hn : 10 ≤ n) {P Q : EdgePatterns n 2 → Prop}
    [∀ z, Decidable (P z)] [∀ z, Decidable (Q z)] (h : ∀ z, P z → Q z) :
    (∑ z : EdgePatterns n 2, if P z then law n z else 0) ≤
      ∑ z : EdgePatterns n 2, if Q z then law n z else 0 := by
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hp : P z
  · rw [if_pos hp, if_pos (h z hp)]
  · rw [if_neg hp]; split_ifs; exact law_nonneg hn z; exact le_rfl

lemma prob_or_le {n : ℕ} (hn : 10 ≤ n) (P Q : EdgePatterns n 2 → Prop)
    [∀ z, Decidable (P z)] [∀ z, Decidable (Q z)] :
    (∑ z : EdgePatterns n 2, if P z ∨ Q z then law n z else 0) ≤
      (∑ z : EdgePatterns n 2, if P z then law n z else 0) +
      (∑ z : EdgePatterns n 2, if Q z then law n z else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  have hz := law_nonneg hn z
  by_cases hp : P z <;> by_cases hq : Q z <;> simp [hp, hq, hz]

lemma prob_exists_le {n : ℕ} (hn : 10 ≤ n) {α : Type*} (S : Finset α)
    (P : α → EdgePatterns n 2 → Prop) [∀ a z, Decidable (P a z)] :
    (∑ z : EdgePatterns n 2, if ∃ a ∈ S, P a z then law n z else 0) ≤
      ∑ a ∈ S, ∑ z : EdgePatterns n 2, if P a z then law n z else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases h : ∃ a ∈ S, P a z
  · rw [if_pos h]; rcases h with ⟨a0, ha0, hpa⟩
    refine le_trans ?_ (Finset.single_le_sum (fun a _ => by
      split_ifs; exact law_nonneg hn z; exact le_rfl) ha0)
    rw [if_pos hpa]
  · rw [if_neg h]
    exact Finset.sum_nonneg fun a _ => by split_ifs; exact law_nonneg hn z; exact le_rfl

lemma markov_ineq {n : ℕ} (hn : 10 ≤ n) (X : EdgePatterns n 2 → ℝ)
    (hX : ∀ z, 0 ≤ X z) {t : ℝ} (ht : 0 < t) [∀ z, Decidable (t ≤ X z)] :
    (∑ z : EdgePatterns n 2, if t ≤ X z then law n z else 0) ≤
      (∑ z : EdgePatterns n 2, X z * law n z) / t := by
  rw [le_div_iff₀ ht, Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  have hz := law_nonneg hn z
  by_cases h : t ≤ X z
  · rw [if_pos h, mul_comm]; exact mul_le_mul_of_nonneg_right h hz
  · rw [if_neg h, zero_mul]; exact mul_nonneg (hX z) hz

lemma chebyshev_ineq {n : ℕ} (hn : 10 ≤ n) {α : Type*} (S : Finset α)
    (P : α → EdgePatterns n 2 → Prop) [∀ a z, Decidable (P a z)] {t : ℝ} (ht : 0 < t) :
    let X : EdgePatterns n 2 → ℝ := fun z => ((S.filter fun a => P a z).card : ℝ)
    let μ : ℝ := ∑ a ∈ S, ∑ z : EdgePatterns n 2, if P a z then law n z else 0
    let M2 : ℝ := ∑ a ∈ S, ∑ b ∈ S,
      ∑ z : EdgePatterns n 2, if P a z ∧ P b z then law n z else 0
    (∑ z : EdgePatterns n 2, if t ≤ |X z - μ| then law n z else 0) ≤ (M2 - μ ^ 2) / t ^ 2 := by
  intro X μ M2
  have h1 : ∀ z, (t ≤ |X z - μ|) → (t ^ 2 ≤ (X z - μ) ^ 2) := by
    intro z h
    have : t ^ 2 ≤ |X z - μ| ^ 2 := pow_le_pow_left₀ (le_of_lt ht) h 2
    rwa [sq_abs] at this
  refine le_trans (prob_of_imp hn h1) ?_
  refine le_trans (markov_ineq hn (fun z => (X z - μ) ^ 2) (fun _ => sq_nonneg _) (sq_pos_of_pos ht)) ?_
  refine div_le_div_of_nonneg_right (le_of_eq ?_) (le_of_lt (sq_pos_of_pos ht))
  have hexpX : (∑ z : EdgePatterns n 2, X z * law n z) = μ := by
    simp only [X, μ, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  have hexpX2 : (∑ z : EdgePatterns n 2, X z ^ 2 * law n z) = M2 := by
    simp only [X, M2, sq, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ => ?_
    by_cases ha : P a z <;> by_cases hb : P b z <;> simp [ha, hb]
  have hlin : (∑ z : EdgePatterns n 2, (X z - μ) ^ 2 * law n z) =
      (∑ z : EdgePatterns n 2, X z ^ 2 * law n z) -
      2 * μ * (∑ z : EdgePatterns n 2, X z * law n z) +
      μ ^ 2 * (∑ z : EdgePatterns n 2, law n z) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hlin, hexpX2, hexpX, sum_law hn]; ring

/-! ## Specific single-edge pattern probabilities -/

def isH1Pat (x : Pat) : Prop := x 1 = true ∧ (x 0 = true ∨ x 2 = true)
def isH2Pat (x : Pat) : Prop := x 2 = true ∧ (x 0 = true ∨ x 1 = true)
def is011Pat (x : Pat) : Prop := x 0 = false ∧ x 1 = true ∧ x 2 = true
def is101Pat (x : Pat) : Prop := x 0 = true ∧ x 1 = false ∧ x 2 = true
def is111Pat (x : Pat) : Prop := x 0 = true ∧ x 1 = true ∧ x 2 = true
def is100Pat (x : Pat) : Prop := x 0 = true ∧ x 1 = false ∧ x 2 = false

lemma prob_isH1 {n : ℕ} (hn : 10 ≤ n) [∀ x, Decidable (isH1Pat x)] :
    (∑ x : Pat, if isH1Pat x then pm n x else 0) = cParam / (n : ℝ) := by
  rw [sum_pat_filter]
  simp only [Fintype.sum_bool, isH1Pat, pm_eq hn, mkPat, patCount,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    lam, sParam, cParam]
  norm_num; ring

lemma prob_not_isH1 {n : ℕ} (hn : 10 ≤ n) [∀ x, Decidable (¬ isH1Pat x)] :
    (∑ x : Pat, if ¬ isH1Pat x then pm n x else 0) = 1 - cParam / (n : ℝ) := by
  have h : (∑ x : Pat, if isH1Pat x then pm n x else 0) +
      (∑ x : Pat, if ¬ isH1Pat x then pm n x else 0) = ∑ x : Pat, pm n x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by by_cases hx : isH1Pat x <;> simp [hx]
  rw [sum_pm hn, prob_isH1 hn] at h; linarith

lemma prob_is011 {n : ℕ} (hn : 10 ≤ n) [∀ x, Decidable (is011Pat x)] :
    (∑ x : Pat, if is011Pat x then pm n x else 0) = aParam / (n : ℝ) := by
  rw [sum_pat_filter]
  simp only [Fintype.sum_bool, is011Pat, pm_eq hn, mkPat, patCount,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    lam, sParam, aParam]
  norm_num; ring

lemma prob_is101 {n : ℕ} (hn : 10 ≤ n) [∀ x, Decidable (is101Pat x)] :
    (∑ x : Pat, if is101Pat x then pm n x else 0) = aParam / (n : ℝ) := by
  rw [sum_pat_filter]
  simp only [Fintype.sum_bool, is101Pat, pm_eq hn, mkPat, patCount,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    lam, sParam, aParam]
  norm_num; ring

lemma prob_is111 {n : ℕ} (hn : 10 ≤ n) [∀ x, Decidable (is111Pat x)] :
    (∑ x : Pat, if is111Pat x then pm n x else 0) = bParam / (n : ℝ) := by
  rw [sum_pat_filter]
  simp only [Fintype.sum_bool, is111Pat, pm_eq hn, mkPat, patCount,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    lam, sParam, bParam]
  norm_num; ring

lemma prob_is100 {n : ℕ} (hn : 10 ≤ n) [∀ x, Decidable (is100Pat x)] :
    (∑ x : Pat, if is100Pat x then pm n x else 0) = r100Param / (n : ℝ) := by
  rw [sum_pat_filter]
  simp only [Fintype.sum_bool, is100Pat, pm_eq hn, mkPat, patCount,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    lam, sParam, r100Param]
  norm_num; ring

lemma prob_coord {n : ℕ} (hn : 10 ≤ n) (j : Fin 3) [∀ x : Pat, Decidable (x j = true)] :
    (∑ x : Pat, if x j = true then pm n x else 0) = psParam / (n : ℝ) := by
  rw [sum_pat_filter (fun x : Pat => x j = true)]
  fin_cases j <;>
  · simp only [Fintype.sum_bool, pm_eq hn, mkPat, patCount, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      lam, sParam, psParam]
    norm_num; ring

lemma prob_coord12 {n : ℕ} (hn : 10 ≤ n) [∀ x : Pat, Decidable (x 1 = true ∧ x 2 = true)] :
    (∑ x : Pat, if x 1 = true ∧ x 2 = true then pm n x else 0) = (aParam + bParam) / (n : ℝ) := by
  rw [sum_pat_filter (fun x : Pat => x 1 = true ∧ x 2 = true)]
  simp only [Fintype.sum_bool, pm_eq hn, mkPat, patCount,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    lam, sParam, aParam, bParam]
  norm_num; ring

/-! ## Exact Bayes factorization -/

def gammaN (n : ℕ) : ℝ :=
  (1 - (10841 / 2048 : ℝ) / (n : ℝ)) / ((7911 / 2048 : ℝ) / (n : ℝ))

lemma gammaN_ge {n : ℕ} (hn : 400 ≤ n) : (n : ℝ) / 4 ≤ gammaN n := by
  have hn' : (400 : ℝ) ≤ (n : ℝ) := by simpa using (Nat.cast_le (α := ℝ)).mpr hn
  have hpos : (0 : ℝ) < (n : ℝ) := by linarith
  simp only [gammaN]
  have hd : (0 : ℝ) < (7911 / 2048 : ℝ) / (n : ℝ) := by positivity
  rw [le_div_iff₀ hd]
  have : ((n : ℝ) / 4) * ((7911 / 2048 : ℝ) / (n : ℝ)) = 7911 / 8192 := by field_simp; try ring
  rw [this]
  have : (10841 / 2048 : ℝ) / (n : ℝ) ≤ (10841 / 2048 : ℝ) / 400 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn'
  linarith

lemma gammaN_pos {n : ℕ} (hn : 400 ≤ n) : 0 < gammaN n := by
  have hn' : (400 : ℝ) ≤ (n : ℝ) := by simpa using (Nat.cast_le (α := ℝ)).mpr hn
  linarith [gammaN_ge hn]

lemma pm_bayes_factor {n : ℕ} (hn : 400 ≤ n) (x : Pat) :
    let m0 : ℝ := 1 - (10841 / 2048 : ℝ) / (n : ℝ)
    let α : ℝ := (1 / 3 : ℝ) / gammaN n
    pm n x = m0 * α ^ patCount x * (gammaN n) ^ (patCount x - 1) := by
  intro m0 α
  have hn10 : 10 ≤ n := by omega
  have hgn : gammaN n ≠ 0 := ne_of_gt (gammaN_pos hn)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hbd : patCount x ≤ 3 := by
    unfold patCount; cases x 0 <;> cases x 1 <;> cases x 2 <;> simp
  rw [pm_eq hn10]
  have hm0 : m0 = (1 - lam / (n : ℝ)) + (lam / (n : ℝ)) * (1 - sParam) ^ 3 := by
    simp only [m0, lam, sParam]; ring
  have hm0_div : m0 / gammaN n = (7911 / 2048 : ℝ) / (n : ℝ) := by
    have hm0_ne : m0 ≠ 0 := by
      have hn' : (400 : ℝ) ≤ (n : ℝ) := by simpa using (Nat.cast_le (α := ℝ)).mpr hn
      have : (10841 / 2048 : ℝ) / (n : ℝ) ≤ (10841 / 2048 : ℝ) / 400 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn'
      linarith
    exact div_div_cancel₀ hm0_ne
  rcases h : patCount x with _ | _ | _ | _ | k
  · simp only [Nat.zero_sub, pow_zero, mul_one, ↓reduceIte, Nat.sub_zero, one_mul, hm0]
  · have hrhs : m0 * α ^ 1 * gammaN n ^ 0 = lam / (n : ℝ) * (sParam ^ 1 * (1 - sParam) ^ 2) := by
      calc m0 * α ^ 1 * gammaN n ^ 0 = (m0 / gammaN n) * (1 / 3) := by simp only [α]; ring
        _ = ((7911 / 2048 : ℝ) / (n : ℝ)) * (1 / 3) := by rw [hm0_div]
        _ = lam / (n : ℝ) * (sParam ^ 1 * (1 - sParam) ^ 2) := by simp only [lam, sParam]; ring
    simpa using hrhs.symm
  · have hrhs : m0 * α ^ 2 * gammaN n ^ 1 = lam / (n : ℝ) * (sParam ^ 2 * (1 - sParam) ^ 1) := by
      calc m0 * α ^ 2 * gammaN n ^ 1 = (m0 / gammaN n) * (1 / 9) := by
            simp only [α]; field_simp; ring
        _ = ((7911 / 2048 : ℝ) / (n : ℝ)) * (1 / 9) := by rw [hm0_div]
        _ = lam / (n : ℝ) * (sParam ^ 2 * (1 - sParam) ^ 1) := by simp only [lam, sParam]; ring
    simpa using hrhs.symm
  · have hrhs : m0 * α ^ 3 * gammaN n ^ 2 = lam / (n : ℝ) * (sParam ^ 3 * (1 - sParam) ^ 0) := by
      calc m0 * α ^ 3 * gammaN n ^ 2 = (m0 / gammaN n) * (1 / 27) := by
            simp only [α]; field_simp; ring
        _ = ((7911 / 2048 : ℝ) / (n : ℝ)) * (1 / 27) := by rw [hm0_div]
        _ = lam / (n : ℝ) * (sParam ^ 3 * (1 - sParam) ^ 0) := by simp only [lam, sParam]; ring
    simpa using hrhs.symm
  · omega

lemma edgeImage_one {n : ℕ} (e : Edge n) : edgeImage (1 : Equiv.Perm (Fin n)) e = e := by
  apply Subtype.ext
  simp [edgeImage, min_eq_left_of_lt e.2, max_eq_right_of_lt e.2]

lemma edgeImage_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (e : Edge n) :
    edgeImage (σ * τ) e = edgeImage σ (edgeImage τ e) := by
  apply Subtype.ext
  simp only [edgeImage, Equiv.Perm.coe_mul, Function.comp_apply, Prod.mk.injEq]
  rcases le_total (τ e.1.1) (τ e.1.2) with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, min_comm, max_comm]

def edgeImageEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : Edge n ≃ Edge n where
  toFun := edgeImage σ
  invFun := edgeImage σ⁻¹
  left_inv e := by rw [← edgeImage_mul, inv_mul_cancel, edgeImage_one]
  right_inv e := by rw [← edgeImage_mul, mul_inv_cancel, edgeImage_one]

def pull {n : ℕ} (G : Observation n 2) (π : Alignment n 2) : EdgePatterns n 2 :=
  fun e => Fin.cases (G 0 e) (fun j => G j.succ (edgeImage (π j) e))

lemma observed_eq_iff {n : ℕ} (π : Alignment n 2) (z : EdgePatterns n 2)
    (G : Observation n 2) : observed π z = G ↔ z = pull G π := by
  constructor
  · intro h; subst h; ext e j
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro i
      simp only [pull, Fin.cases_succ, observed, ← Equiv.Perm.inv_def, ← edgeImage_mul,
        inv_mul_cancel, edgeImage_one]
  · intro h; subst h; ext j e
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro i
      simp only [observed, Fin.cases_succ, pull, ← Equiv.Perm.inv_def, ← edgeImage_mul,
        mul_inv_cancel, edgeImage_one]

def obsEdgeTotal {n : ℕ} (G : Observation n 2) : ℕ :=
  ∑ j : Fin 3, (Finset.univ.filter fun e : Edge n => G j e = true).card

lemma sum_patCount_pull {n : ℕ} (G : Observation n 2) (π : Alignment n 2) :
    (∑ e : Edge n, patCount (pull G π e)) = obsEdgeTotal G := by
  simp only [patCount, obsEdgeTotal, Fin.sum_univ_three, Fin.isValue, Finset.card_filter,
    Finset.sum_add_distrib]
  congr 1
  · congr 1
    exact Equiv.sum_comp (edgeImageEquiv (π 0)) (fun e => if G 1 e = true then 1 else 0)
  · exact Equiv.sum_comp (edgeImageEquiv (π 1)) (fun e => if G 2 e = true then 1 else 0)

def baseWeight {n : ℕ} (G : Observation n 2) : ℝ :=
  (1 - (10841 / 2048 : ℝ) / (n : ℝ)) ^ Fintype.card (Edge n) *
    ((1 / 3 : ℝ) / gammaN n) ^ obsEdgeTotal G

lemma baseWeight_pos {n : ℕ} (hn : 400 ≤ n) (G : Observation n 2) : 0 < baseWeight G := by
  have hn' : (400 : ℝ) ≤ (n : ℝ) := by simpa using (Nat.cast_le (α := ℝ)).mpr hn
  have hm0 : 0 < 1 - (10841 / 2048 : ℝ) / (n : ℝ) := by
    have : (10841 / 2048 : ℝ) / (n : ℝ) ≤ (10841 / 2048 : ℝ) / 400 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn'
    linarith
  have hgn := gammaN_pos hn
  unfold baseWeight; positivity

lemma law_pull {n : ℕ} (hn : 400 ≤ n) (G : Observation n 2) (π : Alignment n 2) :
    law n (pull G π) = baseWeight G * (gammaN n) ^ weightW (pull G π) := by
  simp only [law, pm_bayes_factor hn, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Finset.prod_pow_eq_pow_sum, sum_patCount_pull, baseWeight, weightW]

lemma success_le_bad_add_posterior {n : ℕ} (hn : 400 ≤ n) {ε ε0 δ : ℝ} (hε : ε0 ≤ ε)
    (_hδ : 0 ≤ δ) (Good : EdgePatterns n 2 → Prop)
    (est : Observation n 2 → Alignment n 2)
    (hpost : ∀ G : Observation n 2,
      (∑ π : Alignment n 2,
        if ε0 < overlap (est G) π ∧ Good (pull G π) then (gammaN n) ^ weightW (pull G π) else 0) ≤
        δ * ∑ ρ : Alignment n 2, (gammaN n) ^ weightW (pull G ρ)) :
    success lam sParam ε est ≤
      (∑ z : EdgePatterns n 2, if ¬ Good z then law n z else 0) + δ := by
  have hn10 : 10 ≤ n := by omega
  have hcard : (0 : ℝ) < (Fintype.card (Alignment n 2) : ℝ) := by positivity
  simp only [success]
  have hsplit : (∑ π : Alignment n 2, ∑ z : EdgePatterns n 2,
      if ε < overlap (est (observed π z)) π then law n z else 0) ≤
      (∑ π : Alignment n 2, ∑ z : EdgePatterns n 2, if ¬ Good z then law n z else 0) +
      (∑ π : Alignment n 2, ∑ z : EdgePatterns n 2,
        if ε0 < overlap (est (observed π z)) π ∧ Good z then law n z else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun π _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    have hz := law_nonneg hn10 z
    by_cases hg : Good z <;> by_cases ho : ε < overlap (est (observed π z)) π
    · have ho0 : ε0 < overlap (est (observed π z)) π := lt_of_le_of_lt hε ho
      simp [hg, ho, ho0]
    · simp [hg, ho]; split_ifs <;> linarith
    · simp [hg, ho]
    · simp [hg, ho, hz]
  change (∑ π : Alignment n 2, ∑ z : EdgePatterns n 2,
      if ε < overlap (est (observed π z)) π then law n z else 0) /
      (Fintype.card (Alignment n 2) : ℝ) ≤ _
  refine le_trans (div_le_div_of_nonneg_right hsplit (le_of_lt hcard)) ?_
  rw [add_div]
  have hfirst : (∑ π : Alignment n 2, ∑ z : EdgePatterns n 2, if ¬ Good z then law n z else 0) /
      (Fintype.card (Alignment n 2) : ℝ) =
      ∑ z : EdgePatterns n 2, if ¬ Good z then law n z else 0 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ (ne_of_gt hcard)]
  rw [hfirst]
  refine add_le_add_right ?_ _
  rw [div_le_iff₀ hcard]
  have hgroup : ∀ (f : Alignment n 2 → EdgePatterns n 2 → ℝ),
      (∑ π : Alignment n 2, ∑ z : EdgePatterns n 2, f π z) =
        ∑ G : Observation n 2, ∑ π : Alignment n 2, f π (pull G π) := by
    intro f
    have hinner : ∀ π : Alignment n 2,
        (∑ z : EdgePatterns n 2, f π z) = ∑ G : Observation n 2, f π (pull G π) := fun π =>
      Fintype.sum_equiv
        { toFun := observed π
          invFun := fun G => pull G π
          left_inv := fun z => ((observed_eq_iff π z (observed π z)).mp rfl).symm
          right_inv := fun G => (observed_eq_iff π (pull G π) G).mpr rfl }
        (fun z => f π z) (fun G => f π (pull G π))
        (fun z => congr_arg (f π) ((observed_eq_iff π z (observed π z)).mp rfl))
    simp_rw [hinner]
    exact Finset.sum_comm
  rw [hgroup]
  have htot : (∑ G : Observation n 2, ∑ ρ : Alignment n 2, law n (pull G ρ)) =
      (Fintype.card (Alignment n 2) : ℝ) := by
    rw [← hgroup (fun _ z => law n z)]
    simp [sum_law hn10]
  rw [← htot, Finset.mul_sum]
  refine Finset.sum_le_sum fun G _ => ?_
  have hobs : ∀ π : Alignment n 2, observed π (pull G π) = G :=
    fun π => (observed_eq_iff π (pull G π) G).mpr rfl
  simp_rw [hobs, law_pull hn G]
  have hlhs : (∑ π : Alignment n 2,
      if ε0 < overlap (est G) π ∧ Good (pull G π) then
        baseWeight G * gammaN n ^ weightW (pull G π) else 0) =
      baseWeight G * ∑ π : Alignment n 2,
        if ε0 < overlap (est G) π ∧ Good (pull G π) then
          gammaN n ^ weightW (pull G π) else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun π _ => by split_ifs <;> ring
  have hrhs : δ * (∑ ρ : Alignment n 2, baseWeight G * gammaN n ^ weightW (pull G ρ)) =
      baseWeight G * (δ * ∑ ρ : Alignment n 2, gammaN n ^ weightW (pull G ρ)) := by
    rw [← Finset.mul_sum]; ring
  rw [hlhs, hrhs]
  exact mul_le_mul_of_nonneg_left (hpost G) (le_of_lt (baseWeight_pos hn G))

/-! ## Graph subsets and the high-probability `Good` event -/

def mkEdge {n : ℕ} (u v : Fin n) (h : u ≠ v) : Edge n :=
  ⟨(min u v, max u v), min_lt_max.mpr h⟩

lemma mkEdge_comm {n : ℕ} (u v : Fin n) (h : u ≠ v) :
    mkEdge u v h = mkEdge v u h.symm := by
  apply Subtype.ext; simp [mkEdge, min_comm, max_comm]

def inc {n : ℕ} (e : Edge n) (v : Fin n) : Prop := e.1.1 = v ∨ e.1.2 = v

lemma inc_mkEdge {n : ℕ} {u v w : Fin n} (h : u ≠ v) :
    inc (mkEdge u v h) w ↔ u = w ∨ v = w := by
  simp only [inc, mkEdge]
  rcases le_total u v with huv | huv
  · simp [min_eq_left huv, max_eq_right huv]
  · simp [min_eq_right huv, max_eq_left huv, or_comm]

lemma mkEdge_eq_iff {n : ℕ} {u v x y : Fin n} (h1 : u ≠ v) (h2 : x ≠ y) :
    mkEdge u v h1 = mkEdge x y h2 ↔ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  constructor
  · intro h
    have hx : inc (mkEdge u v h1) x := by rw [h, inc_mkEdge]; left; rfl
    have hy : inc (mkEdge u v h1) y := by rw [h, inc_mkEdge]; right; rfl
    rw [inc_mkEdge] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl h2
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl h2
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact mkEdge_comm u v h1

lemma eq_mkEdge_of_inc {n : ℕ} {e : Edge n} {u v : Fin n} (h : u ≠ v)
    (hu : inc e u) (hv : inc e v) : e = mkEdge u v h := by
  have he : e = mkEdge e.1.1 e.1.2 e.2.ne := by
    apply Subtype.ext; simp [mkEdge, min_eq_left_of_lt e.2, max_eq_right_of_lt e.2]
  rw [he, mkEdge_eq_iff]
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl h
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl h

def edgesDisjoint {n : ℕ} (e f : Edge n) : Prop :=
  ∀ v : Fin n, ¬ (inc e v ∧ inc f v)

def graphCoord {n : ℕ} (z : EdgePatterns n 2) (j : Fin 3) : Finset (Edge n) :=
  Finset.univ.filter fun e => z e j = true

def degCoord {n : ℕ} (z : EdgePatterns n 2) (j : Fin 3) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun e : Edge n => z e j = true ∧ inc e v).card

def graphH1 {n : ℕ} (z : EdgePatterns n 2) : Finset (Edge n) :=
  Finset.univ.filter fun e => isH1Pat (z e)

def graphH2 {n : ℕ} (z : EdgePatterns n 2) : Finset (Edge n) :=
  Finset.univ.filter fun e => isH2Pat (z e)

def isoEdges {n : ℕ} (H : Finset (Edge n)) : Finset (Edge n) :=
  H.filter fun e => ∀ f ∈ H, (inc f e.1.1 ∨ inc f e.1.2) → f = e

def edges011Iso {n : ℕ} (z : EdgePatterns n 2) : Finset (Edge n) :=
  Finset.univ.filter fun e =>
    is011Pat (z e) ∧ ∀ f ∈ graphH1 z, (inc f e.1.1 ∨ inc f e.1.2) → f = e

def verts1Iso {n : ℕ} (z : EdgePatterns n 2) : Finset (Fin n) :=
  Finset.univ.filter fun v => ∀ f ∈ graphH1 z, ¬ inc f v

def edges100Cand {n : ℕ} (z : EdgePatterns n 2) : Finset (Edge n) :=
  Finset.univ.filter fun e =>
    is100Pat (z e) ∧ e.1.1 ∈ verts1Iso z ∧ e.1.2 ∈ verts1Iso z

/-- Unordered pairs of distinct edges sharing a vertex, indexed canonically by
`(v, u1, u2)` with `u1 < u2`, `u1 ≠ v`, `u2 ≠ v`. -/
abbrev Wedge (n : ℕ) :=
  {w : Fin n × Fin n × Fin n // w.2.1 < w.2.2 ∧ w.2.1 ≠ w.1 ∧ w.2.2 ≠ w.1}

def wedgeE1 {n : ℕ} (w : Wedge n) : Edge n := mkEdge w.1.1 w.1.2.1 w.2.2.1.symm
def wedgeE2 {n : ℕ} (w : Wedge n) : Edge n := mkEdge w.1.1 w.1.2.2 w.2.2.2.symm

def wedges100 {n : ℕ} (z : EdgePatterns n 2) : Finset (Wedge n) :=
  Finset.univ.filter fun w => wedgeE1 w ∈ edges100Cand z ∧ wedgeE2 w ∈ edges100Cand z

def graphH2Base {n : ℕ} (z : EdgePatterns n 2) : Finset (Edge n) :=
  graphH2 z \ edges011Iso z

def hAdj {n : ℕ} (H : Finset (Edge n)) (u v : Fin n) : Prop :=
  ∃ h : u ≠ v, mkEdge u v h ∈ H

lemma hAdj_symm {n : ℕ} (H : Finset (Edge n)) {u v : Fin n} (h : hAdj H u v) : hAdj H v u := by
  rcases h with ⟨huv, hm⟩
  exact ⟨huv.symm, by rwa [mkEdge_comm]⟩

def compOf {n : ℕ} (H : Finset (Edge n)) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun w => Relation.ReflTransGen (hAdj H) v w

def IsSmallComp {n : ℕ} (H : Finset (Edge n)) (T : ℕ) (v : Fin n) : Prop :=
  (compOf H v).card ≤ T

/-- Parametrized `Good` event with explicit small-component slack `ε0`. -/
def GoodEps {n : ℕ} (ε0 : ℝ) (T : ℕ) (z : EdgePatterns n 2) : Prop :=
  (graphCoord z 1).card ≤ 100 * n ∧
  (graphCoord z 2).card ≤ 100 * n ∧
  (∑ v : Fin n, degCoord z 1 v * degCoord z 2 v) ≤ 1000 * n ∧
  (edges011Iso z).card ≤ (31 * n) / 1000 ∧
  (85 * n) / 1000 ≤ (edges100Cand z).card ∧
  (wedges100 z).card ≤ (43 * n) / 1000 ∧
  ((Finset.univ.filter fun v : Fin n => ¬ IsSmallComp (graphH2Base z) T v).card : ℝ) ≤
    (ε0 / 4) * (n : ℝ)

/-! ## Elementary exponential bounds for `(1 - c / n) ^ m` -/

lemma exp_neg_two_le : Real.exp (-2) ≤ (1355 : ℝ) / 10000 := by
  rw [Real.exp_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  have h1 : (2.71828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (2.71828 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := by nlinarith
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  linarith

lemma exp_neg_three_le : Real.exp (-3) ≤ (499 : ℝ) / 10000 := by
  rw [Real.exp_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  have h1 : (2.71828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (2.71828 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (le_of_lt h1) 3
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  linarith

lemma exp_neg_two_c_ge : (1345 : ℝ) / 10000 ≤ Real.exp (-2 * cParam) := by
  have hsplit : -2 * cParam = -2 + (-(6 / 2048 : ℝ)) := by simp only [cParam]; norm_num
  rw [hsplit, Real.exp_add]
  have h1 : Real.exp 1 < (2.718282 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h2 : (1 / (2.718282 : ℝ) ^ 2) ≤ Real.exp (-2) := by
    rw [Real.exp_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (le_of_lt h1) 2)
  have h3 : (1 - 6 / 2048 : ℝ) ≤ Real.exp (-(6 / 2048 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(6 / 2048 : ℝ))]
  have hprod : (1 / (2.718282 : ℝ) ^ 2) * (1 - 6 / 2048 : ℝ) ≤
      Real.exp (-2) * Real.exp (-(6 / 2048 : ℝ)) :=
    mul_le_mul h2 h3 (by norm_num) (by positivity)
  linarith

lemma one_sub_pow_le_exp {x : ℝ} (_ : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m ≤ Real.exp (-(m : ℝ) * x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  calc (1 - x) ^ m ≤ (Real.exp (-x)) ^ m := pow_le_pow_left₀ (by linarith) h1 m
    _ = Real.exp (-(m : ℝ) * x) := by rw [← Real.exp_nat_mul]; ring_nf

lemma one_sub_ge_exp {x : ℝ} (_ : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-x - 2 * x ^ 2) ≤ 1 - x := by
  have hpos : 0 < 1 - x := by linarith
  have h1 : 1 + x / (1 - x) ≤ Real.exp (x / (1 - x)) := by
    linarith [Real.add_one_le_exp (x / (1 - x))]
  have h2 : 1 + x / (1 - x) = (1 - x)⁻¹ := by field_simp; try ring
  rw [h2] at h1
  have h3 : x / (1 - x) ≤ x + 2 * x ^ 2 := by
    rw [div_le_iff₀ hpos]; nlinarith
  have h4 : (1 - x)⁻¹ ≤ Real.exp (x + 2 * x ^ 2) :=
    le_trans h1 (Real.exp_le_exp.mpr h3)
  have h5 : Real.exp (-(x + 2 * x ^ 2)) ≤ 1 - x := by
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (by positivity) hpos).mpr h4
  convert h5 using 2; ring

lemma one_sub_pow_ge_exp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (m : ℕ) :
    Real.exp (-(m : ℝ) * x - 2 * (m : ℝ) * x ^ 2) ≤ (1 - x) ^ m := by
  calc Real.exp (-(m : ℝ) * x - 2 * (m : ℝ) * x ^ 2)
      = (Real.exp (-x - 2 * x ^ 2)) ^ m := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ (1 - x) ^ m := pow_le_pow_left₀ (by positivity) (one_sub_ge_exp hx0 hx1) m

lemma card_edge (n : ℕ) : 2 * Fintype.card (Edge n) = n * (n - 1) := by
  have h1 : Fintype.card {p : Fin n × Fin n // p.1 ≠ p.2} = n * (n - 1) := by
    have : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).card +
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2).card = n * n := by
      simpa [Fintype.card_prod, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (fun p : Fin n × Fin n => p.1 ≠ p.2) (s := Finset.univ)
    have hdiag : (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2).card = n := by
      have : (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2) =
          (Finset.univ : Finset (Fin n)).image (fun i => (i, i)) := by
        ext ⟨a, b⟩; simp [eq_comm]
      rw [this, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    rw [Fintype.card_subtype]
    rcases n with _ | k
    · simp at this ⊢
    · simp only [Nat.add_sub_cancel] at *; nlinarith
  rw [← h1]
  have heq : (Bool × Edge n) ≃ {p : Fin n × Fin n // p.1 ≠ p.2} :=
    { toFun := fun ⟨b, e⟩ => if b then ⟨(e.1.2, e.1.1), e.2.ne'⟩ else ⟨e.1, e.2.ne⟩
      invFun := fun ⟨p, hp⟩ => ⟨if p.2 < p.1 then true else false, mkEdge p.1 p.2 hp⟩
      left_inv := fun ⟨b, e⟩ => by
        cases b
        · simp [mkEdge, not_lt.mpr (le_of_lt e.2), min_eq_left_of_lt e.2, max_eq_right_of_lt e.2]
        · simp [mkEdge, e.2, min_eq_right_of_lt e.2, max_eq_left_of_lt e.2]
      right_inv := fun ⟨⟨u, v⟩, hp⟩ => by
        rcases lt_or_gt_of_ne hp with h | h
        · simp [mkEdge, not_lt.mpr (le_of_lt h), min_eq_left_of_lt h, max_eq_right_of_lt h]
        · simp [mkEdge, h, min_eq_right_of_lt h, max_eq_left_of_lt h] }
  simpa [Fintype.card_prod, Fintype.card_bool] using Fintype.card_congr heq

lemma card_inc_vertex {n : ℕ} (v : Fin n) :
    (Finset.univ.filter fun e : Edge n => inc e v).card = n - 1 := by
  have heq : (Finset.univ.filter fun e : Edge n => inc e v) =
      ((Finset.univ.erase v).attach).image (fun u => mkEdge v u.1 (Finset.ne_of_mem_erase u.2).symm) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨⟨e.1.2, Finset.mem_erase.mpr ⟨e.2.ne', Finset.mem_univ _⟩⟩,
          (eq_mkEdge_of_inc e.2.ne (Or.inl rfl) (Or.inr rfl)).symm⟩
      · exact ⟨⟨e.1.1, Finset.mem_erase.mpr ⟨e.2.ne, Finset.mem_univ _⟩⟩,
          (eq_mkEdge_of_inc e.2.ne' (Or.inr rfl) (Or.inl rfl)).symm⟩
    · rintro ⟨⟨u, hu⟩, rfl⟩
      rw [inc_mkEdge]; exact Or.inl rfl
  rw [heq, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]
  · intro ⟨u1, hu1⟩ ⟨u2, hu2⟩ h
    apply Subtype.ext
    rw [mkEdge_eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd h1.symm (Finset.ne_of_mem_erase hu2)

lemma card_inc_edge_other {n : ℕ} (hn : 2 ≤ n) (e : Edge n) :
    (Finset.univ.filter fun f : Edge n => (inc f e.1.1 ∨ inc f e.1.2) ∧ f ≠ e).card =
      2 * (n - 2) := by
  let S1 := Finset.univ.filter fun f : Edge n => inc f e.1.1 ∧ f ≠ e
  let S2 := Finset.univ.filter fun f : Edge n => inc f e.1.2 ∧ f ≠ e
  have hunion : (Finset.univ.filter fun f : Edge n => (inc f e.1.1 ∨ inc f e.1.2) ∧ f ≠ e) =
      S1 ∪ S2 := by ext f; simp [S1, S2, or_and_right]
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro f hf1 hf2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
    have hfe := eq_mkEdge_of_inc e.2.ne hf1.1 hf2.1
    have hee : e = mkEdge e.1.1 e.1.2 e.2.ne :=
      eq_mkEdge_of_inc e.2.ne (Or.inl rfl) (Or.inr rfl)
    exact hf1.2 (hfe.trans hee.symm)
  have hc1 : S1.card = n - 2 := by
    have : S1 = (Finset.univ.filter fun f : Edge n => inc f e.1.1).erase e := by
      ext f; simp [S1, and_comm]
    rw [this, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [inc]⟩), card_inc_vertex]; omega
  have hc2 : S2.card = n - 2 := by
    have : S2 = (Finset.univ.filter fun f : Edge n => inc f e.1.2).erase e := by
      ext f; simp [S2, and_comm]
    rw [this, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [inc]⟩), card_inc_vertex]; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, hc1, hc2]; omega

lemma card_inc_triple_other {n : ℕ} (hn : 3 ≤ n) (w : Wedge n) :
    (Finset.univ.filter fun f : Edge n =>
      (inc f w.1.1 ∨ inc f w.1.2.1 ∨ inc f w.1.2.2) ∧
        f ≠ wedgeE1 w ∧ f ≠ wedgeE2 w).card = 3 * n - 8 := by
  set v := w.1.1; set u1 := w.1.2.1; set u2 := w.1.2.2
  have hu12 : u1 ≠ u2 := w.2.1.ne
  have hu1v : u1 ≠ v := w.2.2.1
  have hu2v : u2 ≠ v := w.2.2.2
  let e12 : Edge n := mkEdge u1 u2 hu12
  have he12_ne1 : e12 ≠ wedgeE1 w := by
    intro h; simp only [e12, wedgeE1, mkEdge_eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hu1v h1
    · exact hu2v h2
  have he12_ne2 : e12 ≠ wedgeE2 w := by
    intro h; simp only [e12, wedgeE2, mkEdge_eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hu1v h1
    · exact hu2v h2
  let A := Finset.univ.filter fun f : Edge n =>
    (inc f v ∨ inc f u1 ∨ inc f u2) ∧ f ≠ wedgeE1 w ∧ f ≠ wedgeE2 w ∧ f ≠ e12
  have hA_ins : (Finset.univ.filter fun f : Edge n =>
      (inc f v ∨ inc f u1 ∨ inc f u2) ∧ f ≠ wedgeE1 w ∧ f ≠ wedgeE2 w) = insert e12 A := by
    ext f; simp only [A, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hf : f = e12
    · subst hf; simp [e12, inc_mkEdge, he12_ne1, he12_ne2]
    · simp [hf]
  have hnotA : e12 ∉ A := by simp [A]
  let Sv := ((Finset.univ.filter fun f : Edge n => inc f v).erase (wedgeE1 w)).erase (wedgeE2 w)
  let Su1 := ((Finset.univ.filter fun f : Edge n => inc f u1).erase (wedgeE1 w)).erase e12
  let Su2 := ((Finset.univ.filter fun f : Edge n => inc f u2).erase (wedgeE2 w)).erase e12
  have hA_eq : A = (Sv ∪ Su1) ∪ Su2 := by
    ext f
    simp only [A, Sv, Su1, Su2, Finset.mem_union, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hv | h1 | h2, hn1, hn2, hn12⟩
      · exact Or.inl (Or.inl ⟨hn2, hn1, hv⟩)
      · exact Or.inl (Or.inr ⟨hn12, hn1, h1⟩)
      · exact Or.inr ⟨hn12, hn2, h2⟩
    · rintro ((⟨hn2, hn1, hv⟩ | ⟨hn12, hn1, h1⟩) | ⟨hn12, hn2, h2⟩)
      · refine ⟨Or.inl hv, hn1, hn2, fun h => ?_⟩
        subst h; simp [e12, inc_mkEdge, hu1v, hu2v] at hv
      · refine ⟨Or.inr (Or.inl h1), hn1, fun h => ?_, hn12⟩
        rw [h, wedgeE2, inc_mkEdge] at h1
        rcases h1 with h1 | h1; exact hu1v h1.symm; exact hu12 h1.symm
      · refine ⟨Or.inr (Or.inr h2), fun h => ?_, hn2, hn12⟩
        rw [h, wedgeE1, inc_mkEdge] at h2
        rcases h2 with h2 | h2; exact hu2v h2.symm; exact hu12 h2
  have hd1 : Disjoint Sv Su1 := by
    rw [Finset.disjoint_left]; intro f hfv hf1
    simp only [Sv, Su1, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hfv hf1
    exact hfv.2.1 (eq_mkEdge_of_inc hu1v.symm hfv.2.2 hf1.2.2)
  have hd2 : Disjoint (Sv ∪ Su1) Su2 := by
    rw [Finset.disjoint_left]; intro f hf hf2
    simp only [Sv, Su1, Su2, Finset.mem_union, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and] at hf hf2
    rcases hf with hfv | hf1
    · exact hfv.1 (eq_mkEdge_of_inc hu2v.symm hfv.2.2 hf2.2.2)
    · exact hf1.1 (eq_mkEdge_of_inc hu12 hf1.2.2 hf2.2.2)
  have he12_ne : wedgeE2 w ≠ wedgeE1 w := by
    intro h; simp only [wedgeE1, wedgeE2, mkEdge_eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hu12 h2.symm
    · exact hu1v.symm h1
  have hcv : Sv.card = n - 3 := by
    have hm1 : wedgeE1 w ∈ Finset.univ.filter (fun f : Edge n => inc f v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (inc_mkEdge _).mpr (Or.inl rfl)⟩
    have hm2 : wedgeE2 w ∈ (Finset.univ.filter (fun f : Edge n => inc f v)).erase (wedgeE1 w) :=
      Finset.mem_erase.mpr ⟨he12_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (inc_mkEdge _).mpr (Or.inl rfl)⟩⟩
    rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1, card_inc_vertex]; omega
  have hc1 : Su1.card = n - 3 := by
    have hm1 : wedgeE1 w ∈ Finset.univ.filter (fun f : Edge n => inc f u1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (inc_mkEdge _).mpr (Or.inr rfl)⟩
    have hm2 : e12 ∈ (Finset.univ.filter (fun f : Edge n => inc f u1)).erase (wedgeE1 w) :=
      Finset.mem_erase.mpr ⟨he12_ne1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (inc_mkEdge _).mpr (Or.inl rfl)⟩⟩
    rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1, card_inc_vertex]; omega
  have hc2 : Su2.card = n - 3 := by
    have hm1 : wedgeE2 w ∈ Finset.univ.filter (fun f : Edge n => inc f u2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (inc_mkEdge _).mpr (Or.inr rfl)⟩
    have hm2 : e12 ∈ (Finset.univ.filter (fun f : Edge n => inc f u2)).erase (wedgeE2 w) :=
      Finset.mem_erase.mpr ⟨he12_ne2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (inc_mkEdge _).mpr (Or.inr rfl)⟩⟩
    rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1, card_inc_vertex]; omega
  rw [hA_ins, Finset.card_insert_of_notMem hnotA, hA_eq,
    Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hcv, hc1, hc2]
  omega

lemma card_wedge (n : ℕ) : 2 * Fintype.card (Wedge n) = n * (n - 1) * (n - 2) := by
  -- A wedge is `(v, e)` where `e : Edge (n-1)` via vertices `≠ v`:
  -- equivalently `Bool × Wedge n` bijects with distinct triples `(v, u1, u2)`.
  have htrip : Fintype.card
      {t : Fin n × Fin n × Fin n // t.2.1 ≠ t.2.2 ∧ t.2.1 ≠ t.1 ∧ t.2.2 ≠ t.1} =
      n * (n - 1) * (n - 2) := by
    rw [Fintype.card_subtype]
    have hpart : (Finset.univ.filter fun t : Fin n × Fin n × Fin n =>
        t.2.1 ≠ t.2.2 ∧ t.2.1 ≠ t.1 ∧ t.2.2 ≠ t.1) =
        (Finset.univ : Finset (Fin n)).biUnion fun v =>
          ((Finset.univ.erase v).biUnion fun u1 =>
            ((Finset.univ.erase v).erase u1).image fun u2 => (v, u1, u2)) := by
      ext ⟨v, u1, u2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_erase, Finset.mem_image, and_true]
      constructor
      · rintro ⟨h12, h1v, h2v⟩
        exact ⟨v, u1, h1v, u2, ⟨h12.symm, h2v⟩, rfl⟩
      · rintro ⟨a, b, hbv, c, ⟨hcb, hcv⟩, h⟩
        rcases Prod.mk.inj h with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨hcb.symm, hbv, hcv⟩
    rw [hpart, Finset.card_biUnion]
    · have hinner : ∀ v : Fin n,
          ((Finset.univ.erase v).biUnion fun u1 =>
            ((Finset.univ.erase v).erase u1).image fun u2 => (v, u1, u2)).card =
            (n - 1) * (n - 2) := by
        intro v
        rw [Finset.card_biUnion]
        · have : ∀ u1 ∈ (Finset.univ : Finset (Fin n)).erase v,
              (((Finset.univ.erase v).erase u1).image fun u2 => (v, u1, u2)).card = n - 2 := by
            intro u1 hu1
            rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj (Prod.mk.inj h).2).2),
              Finset.card_erase_of_mem hu1, Finset.card_erase_of_mem (Finset.mem_univ v),
              Finset.card_univ, Fintype.card_fin]; omega
          rw [Finset.sum_congr rfl this, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
        · intro a _ b _ hab
          refine Finset.disjoint_left.mpr ?_; intro x hxa hxb
          simp only [Finset.mem_image] at hxa hxb
          rcases hxa with ⟨_, _, rfl⟩; rcases hxb with ⟨_, _, h⟩
          exact hab (Prod.mk.inj (Prod.mk.inj h).2).1.symm
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
    · intro a _ b _ hab
      refine Finset.disjoint_left.mpr ?_; intro x hxa hxb
      simp only [Finset.mem_biUnion, Finset.mem_image] at hxa hxb
      rcases hxa with ⟨_, _, _, _, rfl⟩; rcases hxb with ⟨_, _, _, _, h⟩
      exact hab (Prod.mk.inj h).1.symm
  rw [← htrip]
  have heq : (Bool × Wedge n) ≃
      {t : Fin n × Fin n × Fin n // t.2.1 ≠ t.2.2 ∧ t.2.1 ≠ t.1 ∧ t.2.2 ≠ t.1} :=
    { toFun := fun ⟨b, w⟩ =>
        if b then ⟨(w.1.1, w.1.2.2, w.1.2.1), w.2.1.ne', w.2.2.2, w.2.2.1⟩
        else ⟨w.1, w.2.1.ne, w.2.2.1, w.2.2.2⟩
      invFun := fun ⟨⟨v, u1, u2⟩, h12, h1v, h2v⟩ =>
        ⟨if u2 < u1 then true else false, ⟨(v, min u1 u2, max u1 u2), min_lt_max.mpr h12,
          by rcases le_total u1 u2 with h | h; (rw [min_eq_left h]; exact h1v); (rw [min_eq_right h]; exact h2v),
          by rcases le_total u1 u2 with h | h; (rw [max_eq_right h]; exact h2v); (rw [max_eq_left h]; exact h1v)⟩⟩
      left_inv := fun ⟨b, ⟨⟨v, u1, u2⟩, hlt, h1v, h2v⟩⟩ => by
        cases b
        · simp [not_lt.mpr (le_of_lt hlt), min_eq_left_of_lt hlt, max_eq_right_of_lt hlt]
        · simp [hlt, min_eq_right_of_lt hlt, max_eq_left_of_lt hlt]
      right_inv := fun ⟨⟨v, u1, u2⟩, h12, h1v, h2v⟩ => by
        rcases lt_or_gt_of_ne h12 with h | h
        · simp [not_lt.mpr (le_of_lt h), min_eq_left_of_lt h, max_eq_right_of_lt h]
        · simp [h, min_eq_right_of_lt h, max_eq_left_of_lt h] }
  simpa [Fintype.card_prod, Fintype.card_bool] using Fintype.card_congr heq

/-! ## Bounds on the first six bad events of `GoodEps` -/

lemma prob_bad_coord {n : ℕ} (hn : 400 ≤ n) (j : Fin 3) :
    (∑ z : EdgePatterns n 2, if 100 * n < (graphCoord z j).card then law n z else 0) ≤ 1 / 40 := by
  have hn10 : 10 ≤ n := by omega
  have hn' : (400 : ℝ) ≤ (n : ℝ) := by simpa using (Nat.cast_le (α := ℝ)).mpr hn
  have himp : ∀ z : EdgePatterns n 2, 100 * n < (graphCoord z j).card →
      (100 * (n : ℝ)) ≤ ((graphCoord z j).card : ℝ) := fun z h => by
    have : ((100 * n : ℕ) : ℝ) ≤ ((graphCoord z j).card : ℝ) := Nat.cast_le.mpr (le_of_lt h)
    simpa using this
  refine le_trans (prob_of_imp hn10 himp) ?_
  refine le_trans (markov_ineq hn10 (fun z => ((graphCoord z j).card : ℝ))
    (fun _ => Nat.cast_nonneg _) (by linarith)) ?_
  have hexp : (∑ z : EdgePatterns n 2, ((graphCoord z j).card : ℝ) * law n z) =
      (Fintype.card (Edge n) : ℝ) * (psParam / (n : ℝ)) := by
    simp only [graphCoord, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∀ e : Edge n,
        (∑ z : EdgePatterns n 2, (if z e j = true then (1 : ℝ) else 0) * law n z) =
          psParam / (n : ℝ) := by
      intro e
      have := prob_edges hn10 {e} (fun _ x => x j = true)
      simp only [Finset.mem_singleton, forall_eq, Finset.prod_singleton, prob_coord hn10] at this
      rw [← this]; refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hexp]
  have hce : (Fintype.card (Edge n) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have h2 : (2 : ℝ) * (Fintype.card (Edge n) : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast card_edge n
    have hsub : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    nlinarith
  rw [div_le_iff₀ (by linarith)]
  have : (Fintype.card (Edge n) : ℝ) * (psParam / (n : ℝ)) ≤
      ((n : ℝ) ^ 2 / 2) * (psParam / (n : ℝ)) :=
    mul_le_mul_of_nonneg_right hce (by simp only [psParam]; positivity)
  have hsimp : ((n : ℝ) ^ 2 / 2) * (psParam / (n : ℝ)) = (psParam / 2) * (n : ℝ) := by
    field_simp
  rw [hsimp] at this
  have hps : (psParam / 2) * (n : ℝ) ≤ (1 / 40 : ℝ) * (100 * (n : ℝ)) := by simp only [psParam]; linarith
  linarith

lemma prob_bad_degprod {n : ℕ} (hn : 400 ≤ n) :
    (∑ z : EdgePatterns n 2,
      if 1000 * n < ∑ v : Fin n, degCoord z 1 v * degCoord z 2 v then law n z else 0) ≤
      1 / 100 := by
  have hn10 : 10 ≤ n := by omega
  have hn' : (400 : ℝ) ≤ (n : ℝ) := by simpa using (Nat.cast_le (α := ℝ)).mpr hn
  let X : EdgePatterns n 2 → ℝ := fun z => ((∑ v : Fin n, degCoord z 1 v * degCoord z 2 v : ℕ) : ℝ)
  have himp : ∀ z : EdgePatterns n 2,
      1000 * n < ∑ v : Fin n, degCoord z 1 v * degCoord z 2 v → 1000 * (n : ℝ) ≤ X z := fun z h => by
    have : ((1000 * n : ℕ) : ℝ) ≤ X z := Nat.cast_le.mpr (le_of_lt h)
    simpa using this
  refine le_trans (prob_of_imp hn10 himp) ?_
  refine le_trans (markov_ineq hn10 X (fun _ => Nat.cast_nonneg _) (by linarith)) ?_
  have hexp_v : ∀ v : Fin n,
      (∑ z : EdgePatterns n 2, ((degCoord z 1 v * degCoord z 2 v : ℕ) : ℝ) * law n z) ≤ 10 := by
    intro v
    let Iv := Finset.univ.filter fun e : Edge n => inc e v
    have hcardIv : (Iv.card : ℝ) ≤ (n : ℝ) := by
      have : Iv.card = n - 1 := card_inc_vertex v
      exact_mod_cast (this ▸ Nat.sub_le n 1 : Iv.card ≤ n)
    have hrew : ∀ z : EdgePatterns n 2,
        ((degCoord z 1 v * degCoord z 2 v : ℕ) : ℝ) =
          ∑ e1 ∈ Iv, ∑ e2 ∈ Iv, if z e1 1 = true ∧ z e2 2 = true then (1 : ℝ) else 0 := by
      intro z
      have hd : ∀ j : Fin 3, (degCoord z j v : ℝ) =
          ∑ e ∈ Iv, if z e j = true then (1 : ℝ) else 0 := by
        intro j
        have : (Finset.univ.filter fun e : Edge n => z e j = true ∧ inc e v) =
            Iv.filter (fun e => z e j = true) := by ext e; simp [Iv, and_comm]
        unfold degCoord; rw [this, Finset.card_filter]; simp
      rw [Nat.cast_mul, hd 1, hd 2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e2 _ => by
        by_cases h1 : z e1 1 = true <;> by_cases h2 : z e2 2 = true <;> simp [h1, h2]
    simp_rw [hrew, Finset.sum_mul]
    rw [Finset.sum_comm]
    have he1 : ∀ e1 ∈ Iv,
        (∑ z : EdgePatterns n 2,
          (∑ e2 ∈ Iv, if z e1 1 = true ∧ z e2 2 = true then (1 : ℝ) else 0) * law n z) ≤
          (aParam + bParam) / (n : ℝ) + (Iv.card : ℝ) * (psParam / (n : ℝ)) ^ 2 := by
      intro e1 he1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ he1]
      have hsame : (∑ z : EdgePatterns n 2,
          (if z e1 1 = true ∧ z e1 2 = true then (1 : ℝ) else 0) * law n z) =
          (aParam + bParam) / (n : ℝ) := by
        have := prob_edges hn10 {e1} (fun _ x => x 1 = true ∧ x 2 = true)
        simp only [Finset.mem_singleton, forall_eq, Finset.prod_singleton, prob_coord12 hn10] at this
        simpa [ite_mul, one_mul, zero_mul] using this
      have hdiff : ∀ e2 ∈ Iv.erase e1,
          (∑ z : EdgePatterns n 2,
            (if z e1 1 = true ∧ z e2 2 = true then (1 : ℝ) else 0) * law n z) =
            (psParam / (n : ℝ)) ^ 2 := by
        intro e2 he2
        have hne : e1 ≠ e2 := (Finset.mem_erase.mp he2).1.symm
        have hd : Disjoint ({e1} : Finset (Edge n)) {e2} := by simp [hne]
        have := prob_two_disjoint hn10 hd (fun _ x => x 1 = true) (fun _ x => x 2 = true)
        simp only [Finset.mem_singleton, forall_eq, Finset.prod_singleton, prob_coord hn10,
          ← sq] at this
        simpa [ite_mul, one_mul, zero_mul] using this
      rw [hsame, Finset.sum_congr rfl hdiff, Finset.sum_const, nsmul_eq_mul]
      have hle : ((Iv.erase e1).card : ℝ) ≤ (Iv.card : ℝ) := by
        exact Nat.cast_le.mpr Finset.card_erase_le
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
    simp_rw [← Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum he1) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : (Iv.card : ℝ) * ((aParam + bParam) / (n : ℝ)) ≤ aParam + bParam := by
      calc (Iv.card : ℝ) * ((aParam + bParam) / (n : ℝ))
          ≤ (n : ℝ) * ((aParam + bParam) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hcardIv (by simp only [aParam, bParam]; positivity)
        _ = aParam + bParam := mul_div_cancel₀ _ (by positivity)
    have h2 : (Iv.card : ℝ) * ((Iv.card : ℝ) * (psParam / (n : ℝ)) ^ 2) ≤ psParam ^ 2 := by
      have : (Iv.card : ℝ) * (Iv.card : ℝ) ≤ (n : ℝ) ^ 2 := by
        have := Nat.cast_nonneg (α := ℝ) Iv.card; nlinarith
      calc (Iv.card : ℝ) * ((Iv.card : ℝ) * (psParam / (n : ℝ)) ^ 2)
          = ((Iv.card : ℝ) * (Iv.card : ℝ)) * (psParam ^ 2 / (n : ℝ) ^ 2) := by ring
        _ ≤ (n : ℝ) ^ 2 * (psParam ^ 2 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = psParam ^ 2 := mul_div_cancel₀ _ (by positivity)
    have hdist : (Iv.card : ℝ) * ((aParam + bParam) / (n : ℝ) +
        (Iv.card : ℝ) * (psParam / (n : ℝ)) ^ 2) ≤ aParam + bParam + psParam ^ 2 := by linarith
    refine le_trans hdist ?_
    simp only [aParam, bParam, psParam]; norm_num
  rw [div_le_iff₀ (by linarith)]
  have hsum : (∑ z : EdgePatterns n 2, X z * law n z) ≤ 10 * (n : ℝ) := by
    simp only [X, Nat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun v _ => hexp_v v) ?_
    simp [mul_comm]
  linarith

/-- Concentration of `|edges011Iso z| ≤ (31 * n) / 1000`. -/
lemma prob_bad_011 {n : ℕ} (hn : 10000000 ≤ n) :
    (∑ z : EdgePatterns n 2, if (31 * n) / 1000 < (edges011Iso z).card then law n z else 0) ≤
      1 / 40 := by
  have hn10 : 10 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn' : (10000000 : ℝ) ≤ (n : ℝ) := by simpa using (Nat.cast_le (α := ℝ)).mpr hn
  let P : Edge n → EdgePatterns n 2 → Prop := fun e z => e ∈ edges011Iso z
  have hmem : ∀ (e : Edge n) (z : EdgePatterns n 2),
      P e z ↔ is011Pat (z e) ∧
        ∀ f ∈ (Finset.univ.filter fun f : Edge n => (inc f e.1.1 ∨ inc f e.1.2) ∧ f ≠ e),
          ¬ isH1Pat (z f) := by
    intro e z
    simp only [P, edges011Iso, graphH1, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun f ⟨hinc, hne⟩ hf => hne (h2 f hf hinc)⟩
    · rintro ⟨h1, h2⟩; refine ⟨h1, fun f hf hinc => ?_⟩
      by_contra hne; exact h2 f ⟨hinc, hne⟩ hf
  let p1 : ℝ := (aParam / (n : ℝ)) * (1 - cParam / (n : ℝ)) ^ (2 * (n - 2))
  have hprob1 : ∀ e : Edge n,
      (∑ z : EdgePatterns n 2, if P e z then law n z else 0) = p1 := by
    intro e
    let Se := Finset.univ.filter fun f : Edge n => (inc f e.1.1 ∨ inc f e.1.2) ∧ f ≠ e
    have hd : Disjoint ({e} : Finset (Edge n)) Se := by simp [Se]
    have hiff : ∀ z, P e z ↔
        (∀ e' ∈ ({e} : Finset (Edge n)), is011Pat (z e')) ∧ (∀ f ∈ Se, ¬ isH1Pat (z f)) :=
      fun z => (hmem e z).trans (by simp only [Finset.mem_singleton, forall_eq]; rfl)
    rw [prob_iff hiff, prob_two_disjoint hn10 hd (fun _ x => is011Pat x) (fun _ x => ¬ isH1Pat x),
      Finset.prod_singleton, prob_is011 hn10]
    simp only [prob_not_isH1 hn10, Finset.prod_const, card_inc_edge_other hn2 e, Se, p1]
  have hc_pos : 0 ≤ cParam / (n : ℝ) := by simp [cParam]; positivity
  have hc_lt : cParam / (n : ℝ) ≤ 1 / 2 := by
    have : cParam / (n : ℝ) ≤ cParam / 10000000 :=
      div_le_div_of_nonneg_left (by simp only [cParam]; norm_num) (by norm_num) hn'
    exact le_trans this (by norm_num [cParam])
  have hp1_nonneg : 0 ≤ p1 := by
    refine mul_nonneg (by simp only [aParam]; positivity) (pow_nonneg (by linarith) _)
  let μ : ℝ := (Fintype.card (Edge n) : ℝ) * p1
  have hμ_le : μ ≤ (295 : ℝ) / 10000 * (n : ℝ) := by
    have hpow : (1 - cParam / (n : ℝ)) ^ (2 * (n - 2)) ≤ Real.exp (-2) := by
      refine le_trans (one_sub_pow_le_exp hc_pos (by linarith) _) ?_
      apply Real.exp_le_exp.mpr
      have hcast : ((2 * (n - 2) : ℕ) : ℝ) = 2 * (n : ℝ) - 4 := by
        rw [Nat.cast_mul, Nat.cast_sub hn2]; push_cast; ring
      rw [hcast]
      have : (2 * (n : ℝ) - 4) * (cParam / (n : ℝ)) = 2 * cParam - 4 * cParam / (n : ℝ) := by
        field_simp
      have h4 : 4 * cParam / (n : ℝ) ≤ 4 * cParam / 10000000 :=
        div_le_div_of_nonneg_left (by simp only [cParam]; norm_num) (by norm_num) hn'
      simp only [cParam] at this h4 ⊢; linarith
    have hce : (Fintype.card (Edge n) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
      have h2 : (2 : ℝ) * (Fintype.card (Edge n) : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast card_edge n
      have hsub : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      nlinarith
    calc μ ≤ ((n : ℝ) ^ 2 / 2) * ((aParam / (n : ℝ)) * ((1355 : ℝ) / 10000)) := by
          refine mul_le_mul hce (mul_le_mul_of_nonneg_left
            (le_trans hpow exp_neg_two_le) (by simp only [aParam]; positivity)) hp1_nonneg (by positivity)
      _ = (aParam * 1355 / 20000) * (n : ℝ) := by field_simp; try ring
      _ ≤ (295 / 10000) * (n : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          simp only [aParam]; norm_num
  have hprob2 : ∀ e1 e2 : Edge n, e1 ≠ e2 →
      (∑ z : EdgePatterns n 2, if P e1 z ∧ P e2 z then law n z else 0) ≤
        p1 ^ 2 * (1 - cParam / (n : ℝ))⁻¹ ^ 4 := by
    intro e1 e2 hne
    by_cases hdisj : edgesDisjoint e1 e2
    · let S12 := Finset.univ.filter fun f : Edge n =>
        (inc f e1.1.1 ∨ inc f e1.1.2 ∨ inc f e2.1.1 ∨ inc f e2.1.2) ∧ f ≠ e1 ∧ f ≠ e2
      have himp : ∀ z, P e1 z ∧ P e2 z →
          (∀ e ∈ ({e1, e2} : Finset (Edge n)), is011Pat (z e)) ∧
          (∀ f ∈ S12, ¬ isH1Pat (z f)) := by
        intro z ⟨h1, h2⟩
        rw [hmem] at h1 h2
        refine ⟨fun e he => ?_, fun f hf => ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl; exact h1.1; exact h2.1
        · simp only [S12, Finset.mem_filter, Finset.mem_univ, true_and] at hf
          rcases hf.1 with ha | hb | hc | hd
          · exact h1.2 f (by simp [ha, hf.2.1])
          · exact h1.2 f (by simp [hb, hf.2.1])
          · exact h2.2 f (by simp [hc, hf.2.2])
          · exact h2.2 f (by simp [hd, hf.2.2])
      refine le_trans (prob_of_imp hn10 himp) ?_
      have hd : Disjoint ({e1, e2} : Finset (Edge n)) S12 := by
        rw [Finset.disjoint_left]; intro f hf1 hf2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf1
        simp only [S12, Finset.mem_filter] at hf2
        rcases hf1 with rfl | rfl; exact hf2.2.2.1 rfl; exact hf2.2.2.2 rfl
      rw [prob_two_disjoint hn10 hd (fun _ x => is011Pat x) (fun _ x => ¬ isH1Pat x)]
      simp only [Finset.prod_pair hne, prob_is011 hn10, prob_not_isH1 hn10, Finset.prod_const]
      -- `S12.card ≥ 4 * (n - 2) - 4` since at most 4 cross-edges lie in both `Se1` and `Se2`
      let Se1 := Finset.univ.filter fun f : Edge n => (inc f e1.1.1 ∨ inc f e1.1.2) ∧ f ≠ e1
      let Se2 := Finset.univ.filter fun f : Edge n => (inc f e2.1.1 ∨ inc f e2.1.2) ∧ f ≠ e2
      have hsub : Se1 ∪ Se2 = S12 := by
        ext f; simp only [Se1, Se2, S12, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro (⟨h1, hn1⟩ | ⟨h2, hn2⟩)
          · refine ⟨by tauto, hn1, fun h => ?_⟩; subst h
            rcases h1 with h | h
            · exact hdisj e1.1.1 ⟨Or.inl rfl, h⟩
            · exact hdisj e1.1.2 ⟨Or.inr rfl, h⟩
          · refine ⟨by tauto, fun h => ?_, hn2⟩; subst h
            rcases h2 with h | h
            · exact hdisj e2.1.1 ⟨h, Or.inl rfl⟩
            · exact hdisj e2.1.2 ⟨h, Or.inr rfl⟩
        · rintro ⟨h, hn1, hn2⟩; tauto
      have hinter : (Se1 ∩ Se2).card ≤ 4 := by
        let C : Finset (Edge n) :=
          {mkEdge e1.1.1 e2.1.1 (fun h => hdisj _ ⟨Or.inl rfl, h ▸ Or.inl rfl⟩),
           mkEdge e1.1.1 e2.1.2 (fun h => hdisj _ ⟨Or.inl rfl, h ▸ Or.inr rfl⟩),
           mkEdge e1.1.2 e2.1.1 (fun h => hdisj _ ⟨Or.inr rfl, h ▸ Or.inl rfl⟩),
           mkEdge e1.1.2 e2.1.2 (fun h => hdisj _ ⟨Or.inr rfl, h ▸ Or.inr rfl⟩)}
        refine le_trans (Finset.card_le_card (t := C) fun f hf => ?_) ?_
        · simp only [Se1, Se2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
            true_and] at hf
          simp only [C, Finset.mem_insert, Finset.mem_singleton]
          rcases hf.1.1 with h1 | h1 <;> rcases hf.2.1 with h2 | h2
          · exact Or.inl (eq_mkEdge_of_inc _ h1 h2)
          · exact Or.inr (Or.inl (eq_mkEdge_of_inc _ h1 h2))
          · exact Or.inr (Or.inr (Or.inl (eq_mkEdge_of_inc _ h1 h2)))
          · exact Or.inr (Or.inr (Or.inr (eq_mkEdge_of_inc _ h1 h2)))
        · exact le_trans (Finset.card_insert_le _ _)
            (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _)
              (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) _)) _)
      have hcardS12 : 4 * (n - 2) - 4 ≤ S12.card := by
        have := Finset.card_union_add_card_inter Se1 Se2
        rw [hsub, card_inc_edge_other hn2 e1, card_inc_edge_other hn2 e2] at this
        omega
      have hqpos : 0 < 1 - cParam / (n : ℝ) := by linarith
      have hpow_le : (1 - cParam / (n : ℝ)) ^ S12.card ≤
          (1 - cParam / (n : ℝ)) ^ (4 * (n - 2)) * (1 - cParam / (n : ℝ))⁻¹ ^ 4 := by
        have h1 : (1 - cParam / (n : ℝ)) ^ S12.card ≤
            (1 - cParam / (n : ℝ)) ^ (4 * (n - 2) - 4) :=
          pow_le_pow_of_le_one (le_of_lt hqpos) (by linarith) hcardS12
        have h2 : 4 * (n - 2) = (4 * (n - 2) - 4) + 4 := by omega
        rw [h2, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hqpos), one_pow, mul_one]
        exact h1
      calc (aParam / (n : ℝ)) * (aParam / (n : ℝ)) * (1 - cParam / (n : ℝ)) ^ S12.card
          ≤ (aParam / (n : ℝ)) * (aParam / (n : ℝ)) *
              ((1 - cParam / (n : ℝ)) ^ (4 * (n - 2)) * (1 - cParam / (n : ℝ))⁻¹ ^ 4) :=
            mul_le_mul_of_nonneg_left hpow_le (by simp only [aParam]; positivity)
        _ = p1 ^ 2 * (1 - cParam / (n : ℝ))⁻¹ ^ 4 := by
            simp only [p1, show 4 * (n - 2) = 2 * (n - 2) + 2 * (n - 2) by omega, pow_add]; ring
    · have hempty : ∀ z, ¬ (P e1 z ∧ P e2 z) := by
        rintro z ⟨h1, h2⟩
        simp only [edgesDisjoint, not_forall, not_not] at hdisj
        rcases hdisj with ⟨v, hv1, hv2⟩
        simp only [P, edges011Iso, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have he2H : e2 ∈ graphH1 z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.1.2.1, Or.inr h2.1.2.2⟩
        rcases hv1 with rfl | rfl
        · exact hne (h1.2 e2 he2H (Or.inl hv2)).symm
        · exact hne (h1.2 e2 he2H (Or.inr hv2)).symm
      simp only [hempty, ↓reduceIte, Finset.sum_const_zero]
      exact mul_nonneg (sq_nonneg _) (pow_nonneg (inv_nonneg.mpr (by linarith [hc_lt])) _)
  -- Apply Chebyshev with `t = n / 1000`
  have ht_pos : (0 : ℝ) < (n : ℝ) / 1000 := by linarith
  have hcheb := chebyshev_ineq hn10 (Finset.univ : Finset (Edge n)) P ht_pos
  have hμ_eq : (∑ a : Edge n, ∑ z : EdgePatterns n 2, if P a z then law n z else 0) = μ := by
    simp [hprob1, μ]
  have himp : ∀ z : EdgePatterns n 2, (31 * n) / 1000 < (edges011Iso z).card →
      (n : ℝ) / 1000 ≤ |((Finset.univ.filter fun a => P a z).card : ℝ) - μ| := by
    intro z hz
    have hfilt : (Finset.univ.filter fun a => P a z) = edges011Iso z := by ext e; simp [P]
    rw [hfilt]
    have hgt : (31 * (n : ℝ)) / 1000 - 1 < ((edges011Iso z).card : ℝ) := by
      have h1 : (31 * n) / 1000 + 1 ≤ (edges011Iso z).card := hz
      have h2 : 31 * n < ((31 * n) / 1000 + 1) * 1000 := by omega
      have h2a : 31 * n < ((edges011Iso z).card + 1) * 1000 :=
        lt_of_lt_of_le h2 (Nat.mul_le_mul_right 1000 (Nat.le_succ_of_le h1))
      have h3 : 31 * (n : ℝ) < ((edges011Iso z).card : ℝ) * 1000 + 1000 := by
        have h0 : ((31 * n : ℕ) : ℝ) < ((((edges011Iso z).card + 1) * 1000 : ℕ) : ℝ) :=
          Nat.cast_lt.mpr h2a
        simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_mul, one_mul] using h0
      linarith
    exact le_trans (by linarith) (le_abs_self _)
  refine le_trans (prob_of_imp hn10 himp) ?_
  rw [← hμ_eq]
  refine le_trans hcheb ?_
  rw [hμ_eq]
  have hinv4 : (1 - cParam / (n : ℝ))⁻¹ ^ 4 - 1 ≤ 10 / (n : ℝ) := by
    set x := cParam / (n : ℝ)
    have hu : x ≤ 1 / 50000 := by
      refine le_trans (div_le_div_of_nonneg_left (by simp only [cParam]; norm_num) (by norm_num) hn') ?_
      simp only [cParam]; norm_num
    have h1x : 0 < 1 - x := by linarith
    have h1 : (1 - x)⁻¹ ≤ 1 + 2 * x := by rw [inv_le_iff_one_le_mul₀' h1x]; nlinarith
    have h4 : (1 - x)⁻¹ ^ 4 ≤ (1 + 2 * x) ^ 4 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt h1x)) h1 4
    have hsq : (1 + 2 * x) ^ 2 ≤ 1 + (41 / 10 : ℝ) * x := by nlinarith
    have h4' : (1 + 2 * x) ^ 4 ≤ 1 + 9 * x := by
      have : (1 + 2 * x) ^ 4 = ((1 + 2 * x) ^ 2) ^ 2 := by ring
      rw [this]
      have hsq2 : ((1 + 2 * x) ^ 2) ^ 2 ≤ (1 + (41 / 10 : ℝ) * x) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
      nlinarith
    have h9 : 9 * x ≤ 10 / (n : ℝ) := by
      rw [show 9 * x = (9 * cParam) / (n : ℝ) by simp only [x]; ring]
      exact div_le_div_of_nonneg_right (by simp only [cParam]; norm_num) (by positivity)
    linarith
  have hM2 : (∑ a : Edge n, ∑ b : Edge n,
      ∑ z : EdgePatterns n 2, if P a z ∧ P b z then law n z else 0) - μ ^ 2 ≤
      μ + μ ^ 2 * (10 / (n : ℝ)) := by
    have hrow : ∀ a : Edge n,
        (∑ b : Edge n, ∑ z : EdgePatterns n 2, if P a z ∧ P b z then law n z else 0) ≤
          p1 + (Fintype.card (Edge n) : ℝ) * (p1 ^ 2 * (1 - cParam / (n : ℝ))⁻¹ ^ 4) := by
      intro a
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        prob_iff (fun z => and_self_iff (a := P a z)), hprob1 a]
      refine add_le_add le_rfl ?_
      refine le_trans (Finset.sum_le_sum fun b hb => hprob2 a b (Finset.ne_of_mem_erase hb).symm) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (mul_nonneg (sq_nonneg _) (pow_nonneg (inv_nonneg.mpr (by linarith)) _))
    have htot := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hrow a
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htot
    have halg : (Fintype.card (Edge n) : ℝ) *
        (p1 + (Fintype.card (Edge n) : ℝ) * (p1 ^ 2 * (1 - cParam / (n : ℝ))⁻¹ ^ 4)) - μ ^ 2 =
        μ + μ ^ 2 * ((1 - cParam / (n : ℝ))⁻¹ ^ 4 - 1) := by simp only [μ]; ring
    have := mul_le_mul_of_nonneg_left hinv4 (sq_nonneg μ)
    linarith
  have hμ_nn : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg _) hp1_nonneg
  have hμ2 : μ ^ 2 ≤ ((n : ℝ) / 10) ^ 2 := by nlinarith
  have hμ2d : μ ^ 2 * (10 / (n : ℝ)) ≤ (n : ℝ) / 10 := by
    calc μ ^ 2 * (10 / (n : ℝ)) ≤ ((n : ℝ) / 10) ^ 2 * (10 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hμ2 (by positivity)
      _ = (n : ℝ) / 10 := by field_simp; try ring
  rw [div_le_iff₀ (sq_pos_of_pos ht_pos)]
  nlinarith

lemma inv_one_sub_pow_sub_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 1000) (k : ℕ) (hk : k ≤ 9) :
    (1 - x)⁻¹ ^ k - 1 ≤ 20 * x := by
  have h1x : 0 < 1 - x := by linarith
  have h1 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_iff_one_le_mul₀' h1x]; nlinarith
  have h2 : (1 - x)⁻¹ ^ k ≤ (1 + 2 * x) ^ 9 :=
    le_trans (pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt h1x)) h1 k) (pow_le_pow_right₀ (by linarith) hk)
  have h3 : (1 + 2 * x) ^ 9 - 1 ≤ 20 * x := by
    have hx2 : x ^ 2 ≤ x / 1000 := by nlinarith
    have hx3 : x ^ 3 ≤ x / 1000000 := by nlinarith
    have h12 : (1 + 2 * x) ^ 3 ≤ 1 + (61 / 10 : ℝ) * x := by nlinarith
    have h0 : 0 ≤ 1 + 2 * x := by linarith
    have h12_2 : (1 + (61 / 10 : ℝ) * x) ^ 3 ≤ 1 + 20 * x := by
      have hy : (61 / 10 : ℝ) * x ≤ 61 / 10000 := by linarith
      nlinarith
    have hpow : (1 + 2 * x) ^ 9 = ((1 + 2 * x) ^ 3) ^ 3 := by ring
    rw [hpow]
    linarith [pow_le_pow_left₀ (pow_nonneg h0 3) h12 3]
  linarith

/-- Concentration of `(85 * n) / 1000 ≤ |edges100Cand z|`. -/
lemma prob_bad_100cand {n : ℕ} (hn : 200000000 ≤ n) :
    (∑ z : EdgePatterns n 2, if (edges100Cand z).card < (85 * n) / 1000 then law n z else 0) ≤
      1 / 40 := by
  have hn10 : 10 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn' : (200000000 : ℝ) ≤ (n : ℝ) := by simpa using (Nat.cast_le (α := ℝ)).mpr hn
  let P : Edge n → EdgePatterns n 2 → Prop := fun e z => e ∈ edges100Cand z
  have hmem : ∀ (e : Edge n) (z : EdgePatterns n 2),
      P e z ↔ is100Pat (z e) ∧
        ∀ f ∈ (Finset.univ.filter fun f : Edge n => (inc f e.1.1 ∨ inc f e.1.2) ∧ f ≠ e),
          ¬ isH1Pat (z f) := by
    intro e z
    simp only [P, edges100Cand, verts1Iso, graphH1, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, fun f ⟨hinc, _⟩ hf => ?_⟩
      rcases hinc with ha | hb; exact h2 f hf ha; exact h3 f hf hb
    · rintro ⟨h1, h2⟩
      have hne1 : ¬ isH1Pat (z e) := fun hh => Bool.false_ne_true (h1.2.1.symm.trans hh.1)
      refine ⟨h1, fun f hf ha => ?_, fun f hf hb => ?_⟩
      · by_cases hfe : f = e; · subst hfe; exact hne1 hf
        · exact h2 f ⟨Or.inl ha, hfe⟩ hf
      · by_cases hfe : f = e; · subst hfe; exact hne1 hf
        · exact h2 f ⟨Or.inr hb, hfe⟩ hf
  let p1 : ℝ := (r100Param / (n : ℝ)) * (1 - cParam / (n : ℝ)) ^ (2 * (n - 2))
  have hc_pos : 0 ≤ cParam / (n : ℝ) := by simp [cParam]; positivity
  have hc_small : cParam / (n : ℝ) ≤ 1 / 1000 := by
    refine le_trans (div_le_div_of_nonneg_left (by simp only [cParam]; norm_num) (by norm_num) hn') ?_
    simp only [cParam]; norm_num
  have hp1_nn : 0 ≤ p1 := mul_nonneg (by simp only [r100Param]; positivity) (pow_nonneg (by linarith) _)
  have hprob1 : ∀ e : Edge n,
      (∑ z : EdgePatterns n 2, if P e z then law n z else 0) = p1 := by
    intro e
    let Se := Finset.univ.filter fun f : Edge n => (inc f e.1.1 ∨ inc f e.1.2) ∧ f ≠ e
    have hd : Disjoint ({e} : Finset (Edge n)) Se := by simp [Se]
    have hiff : ∀ z, P e z ↔
        (∀ e' ∈ ({e} : Finset (Edge n)), is100Pat (z e')) ∧ (∀ f ∈ Se, ¬ isH1Pat (z f)) :=
      fun z => (hmem e z).trans (by simp only [Finset.mem_singleton, forall_eq]; rfl)
    rw [prob_iff hiff, prob_two_disjoint hn10 hd (fun _ x => is100Pat x) (fun _ x => ¬ isH1Pat x),
      Finset.prod_singleton, prob_is100 hn10]
    simp only [prob_not_isH1 hn10, Finset.prod_const, card_inc_edge_other hn2 e, Se, p1]
  let μ : ℝ := (Fintype.card (Edge n) : ℝ) * p1
  have hμ_bounds : (862 : ℝ) / 10000 * (n : ℝ) ≤ μ ∧ μ ≤ (n : ℝ) / 10 := by
    have hm_le : ((2 * (n - 2) : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have : 2 * (n - 2) ≤ 2 * n := by omega
      exact_mod_cast this
    have hpow_ge : (1340 : ℝ) / 10000 ≤ (1 - cParam / (n : ℝ)) ^ (2 * (n - 2)) := by
      have h1 := one_sub_pow_ge_exp hc_pos (by linarith) (2 * (n - 2))
      have hexp : -2 * cParam - (1 / 1000 : ℝ) ≤
          -((2 * (n - 2) : ℕ) : ℝ) * (cParam / (n : ℝ)) -
            2 * ((2 * (n - 2) : ℕ) : ℝ) * (cParam / (n : ℝ)) ^ 2 := by
        have ht1 : ((2 * (n - 2) : ℕ) : ℝ) * (cParam / (n : ℝ)) ≤ 2 * cParam := by
          calc ((2 * (n - 2) : ℕ) : ℝ) * (cParam / (n : ℝ))
              ≤ (2 * (n : ℝ)) * (cParam / (n : ℝ)) := mul_le_mul_of_nonneg_right hm_le hc_pos
            _ = 2 * cParam := by field_simp
        have ht2 : 2 * ((2 * (n - 2) : ℕ) : ℝ) * (cParam / (n : ℝ)) ^ 2 ≤ 1 / 1000 := by
          calc 2 * ((2 * (n - 2) : ℕ) : ℝ) * (cParam / (n : ℝ)) ^ 2
              ≤ 2 * (2 * (n : ℝ)) * (cParam / (n : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le (by norm_num)) (sq_nonneg _)
            _ = 4 * cParam ^ 2 / (n : ℝ) := by field_simp; try ring
            _ ≤ 4 * cParam ^ 2 / 200000000 :=
                div_le_div_of_nonneg_left (by simp only [cParam]; norm_num) (by norm_num) hn'
            _ ≤ 1 / 1000 := by simp only [cParam]; norm_num
        linarith
      have h2 : Real.exp (-2 * cParam) * Real.exp (-(1 / 1000 : ℝ)) ≤
          (1 - cParam / (n : ℝ)) ^ (2 * (n - 2)) := by
        rw [← Real.exp_add]; exact le_trans (Real.exp_le_exp.mpr hexp) h1
      have h3 : (999 : ℝ) / 1000 ≤ Real.exp (-(1 / 1000 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 1000 : ℝ))]
      have h4 := mul_le_mul exp_neg_two_c_ge h3 (by norm_num) (by positivity)
      linarith
    have hce_eq : (2 : ℝ) * (Fintype.card (Edge n) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have h2 : (2 : ℝ) * (Fintype.card (Edge n) : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast card_edge n
      rw [h2, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hce_ge : (9999 : ℝ) / 20000 * (n : ℝ) ^ 2 ≤ (Fintype.card (Edge n) : ℝ) := by nlinarith
    have hce_le : (Fintype.card (Edge n) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by nlinarith
    constructor
    · calc (862 : ℝ) / 10000 * (n : ℝ)
          ≤ ((9999 : ℝ) / 20000 * r100Param * (1340 / 10000)) * (n : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              simp only [r100Param]; norm_num
        _ = ((9999 : ℝ) / 20000 * (n : ℝ) ^ 2) * ((r100Param / (n : ℝ)) * (1340 / 10000)) := by
              field_simp
        _ ≤ μ := mul_le_mul hce_ge
              (mul_le_mul_of_nonneg_left hpow_ge (by simp only [r100Param]; positivity))
              (by simp only [r100Param]; positivity) (by positivity)
    · have hpow_le : (1 - cParam / (n : ℝ)) ^ (2 * (n - 2)) ≤ (1355 : ℝ) / 10000 := by
        refine le_trans (one_sub_pow_le_exp hc_pos (by linarith) _) (le_trans ?_ exp_neg_two_le)
        apply Real.exp_le_exp.mpr
        have hcast : ((2 * (n - 2) : ℕ) : ℝ) = 2 * (n : ℝ) - 4 := by
          rw [Nat.cast_mul, Nat.cast_sub hn2]; push_cast; ring
        rw [hcast]
        have hdiv : (2 * (n : ℝ) - 4) * (cParam / (n : ℝ)) = 2 * cParam - 4 * cParam / (n : ℝ) := by
          field_simp
        have h4 : 4 * cParam / (n : ℝ) ≤ 4 * cParam / 200000000 :=
          div_le_div_of_nonneg_left (by simp only [cParam]; norm_num) (by norm_num) hn'
        simp only [cParam] at hdiv h4 ⊢; linarith
      calc μ ≤ ((n : ℝ) ^ 2 / 2) * ((r100Param / (n : ℝ)) * (1355 / 10000)) :=
            mul_le_mul hce_le (mul_le_mul_of_nonneg_left hpow_le (by simp only [r100Param]; positivity))
              hp1_nn (by positivity)
        _ = (r100Param * 1355 / 20000) * (n : ℝ) := by field_simp; try ring
        _ ≤ (n : ℝ) / 10 := by simp only [r100Param]; linarith
  have hprob2 : ∀ e1 e2 : Edge n, e1 ≠ e2 →
      (∑ z : EdgePatterns n 2, if P e1 z ∧ P e2 z then law n z else 0) ≤
        if edgesDisjoint e1 e2 then p1 ^ 2 * (1 - cParam / (n : ℝ))⁻¹ ^ 4
        else (r100Param / (n : ℝ)) ^ 2 := by
    intro e1 e2 hne
    by_cases hdisj : edgesDisjoint e1 e2
    · rw [if_pos hdisj]
      let Se1 := Finset.univ.filter fun f : Edge n => (inc f e1.1.1 ∨ inc f e1.1.2) ∧ f ≠ e1
      let Se2 := Finset.univ.filter fun f : Edge n => (inc f e2.1.1 ∨ inc f e2.1.2) ∧ f ≠ e2
      let S12 := Se1 ∪ Se2
      have himp : ∀ z, P e1 z ∧ P e2 z →
          (∀ e ∈ ({e1, e2} : Finset (Edge n)), is100Pat (z e)) ∧
          (∀ f ∈ S12, ¬ isH1Pat (z f)) := by
        intro z ⟨h1, h2⟩; rw [hmem] at h1 h2
        refine ⟨fun e he => ?_, fun f hf => ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl; exact h1.1; exact h2.1
        · rcases Finset.mem_union.mp hf with hf1 | hf2
          · exact h1.2 f hf1
          · exact h2.2 f hf2
      have hd : Disjoint ({e1, e2} : Finset (Edge n)) S12 := by
        rw [Finset.disjoint_left]; intro f hf1 hf2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf1
        rcases hf1 with rfl | rfl
        · rcases Finset.mem_union.mp hf2 with h | h
          · exact (Finset.mem_filter.mp h).2.2 rfl
          · rcases (Finset.mem_filter.mp h).2.1 with ha | hb
            · exact hdisj e2.1.1 ⟨ha, Or.inl rfl⟩
            · exact hdisj e2.1.2 ⟨hb, Or.inr rfl⟩
        · rcases Finset.mem_union.mp hf2 with h | h
          · rcases (Finset.mem_filter.mp h).2.1 with ha | hb
            · exact hdisj e1.1.1 ⟨Or.inl rfl, ha⟩
            · exact hdisj e1.1.2 ⟨Or.inr rfl, hb⟩
          · exact (Finset.mem_filter.mp h).2.2 rfl
      refine le_trans (prob_of_imp hn10 himp) ?_
      rw [prob_two_disjoint hn10 hd (fun _ x => is100Pat x) (fun _ x => ¬ isH1Pat x)]
      simp only [Finset.prod_pair hne, prob_is100 hn10, prob_not_isH1 hn10, Finset.prod_const]
      have hinter : (Se1 ∩ Se2).card ≤ 4 := by
        let C : Finset (Edge n) :=
          {mkEdge e1.1.1 e2.1.1 (fun h => hdisj _ ⟨Or.inl rfl, h ▸ Or.inl rfl⟩),
           mkEdge e1.1.1 e2.1.2 (fun h => hdisj _ ⟨Or.inl rfl, h ▸ Or.inr rfl⟩),
           mkEdge e1.1.2 e2.1.1 (fun h => hdisj _ ⟨Or.inr rfl, h ▸ Or.inl rfl⟩),
           mkEdge e1.1.2 e2.1.2 (fun h => hdisj _ ⟨Or.inr rfl, h ▸ Or.inr rfl⟩)}
        refine le_trans (Finset.card_le_card (t := C) fun f hf => ?_) ?_
        · simp only [Se1, Se2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
            true_and] at hf
          simp only [C, Finset.mem_insert, Finset.mem_singleton]
          rcases hf.1.1 with h1 | h1 <;> rcases hf.2.1 with h2 | h2
          · exact Or.inl (eq_mkEdge_of_inc _ h1 h2)
          · exact Or.inr (Or.inl (eq_mkEdge_of_inc _ h1 h2))
          · exact Or.inr (Or.inr (Or.inl (eq_mkEdge_of_inc _ h1 h2)))
          · exact Or.inr (Or.inr (Or.inr (eq_mkEdge_of_inc _ h1 h2)))
        · exact le_trans (Finset.card_insert_le _ _)
            (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _)
              (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) _)) _)
      have hcardS12 : 4 * (n - 2) - 4 ≤ S12.card := by
        have hu := Finset.card_union_add_card_inter Se1 Se2
        have hc1 : Se1.card = 2 * (n - 2) := card_inc_edge_other hn2 e1
        have hc2 : Se2.card = 2 * (n - 2) := card_inc_edge_other hn2 e2
        have hu' : S12.card + (Se1 ∩ Se2).card = Se1.card + Se2.card := hu; omega
      have hqpos : 0 < 1 - cParam / (n : ℝ) := by linarith
      have hpow_le : (1 - cParam / (n : ℝ)) ^ S12.card ≤
          (1 - cParam / (n : ℝ)) ^ (4 * (n - 2)) * (1 - cParam / (n : ℝ))⁻¹ ^ 4 := by
        have h1 := pow_le_pow_of_le_one (le_of_lt hqpos) (by linarith) hcardS12
        rw [show 4 * (n - 2) = (4 * (n - 2) - 4) + 4 by omega, pow_add, mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (ne_of_gt hqpos), one_pow, mul_one]
        exact h1
      calc (r100Param / (n : ℝ)) * (r100Param / (n : ℝ)) * (1 - cParam / (n : ℝ)) ^ S12.card
          ≤ (r100Param / (n : ℝ)) * (r100Param / (n : ℝ)) *
              ((1 - cParam / (n : ℝ)) ^ (4 * (n - 2)) * (1 - cParam / (n : ℝ))⁻¹ ^ 4) :=
            mul_le_mul_of_nonneg_left hpow_le (by simp only [r100Param]; positivity)
        _ = p1 ^ 2 * (1 - cParam / (n : ℝ))⁻¹ ^ 4 := by
            simp only [p1, show 4 * (n - 2) = 2 * (n - 2) + 2 * (n - 2) by omega, pow_add]; ring
    · rw [if_neg hdisj]
      have himp : ∀ z, P e1 z ∧ P e2 z →
          ∀ e ∈ ({e1, e2} : Finset (Edge n)), is100Pat (z e) := by
        intro z ⟨h1, h2⟩ e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl; exact ((hmem _ z).mp h1).1; exact ((hmem _ z).mp h2).1
      refine le_trans (prob_of_imp hn10 himp) ?_
      rw [prob_edges hn10 _ (fun _ x => is100Pat x), Finset.prod_pair hne, prob_is100 hn10, ← sq]
  have ht_pos : (0 : ℝ) < (n : ℝ) / 1000 := by linarith
  have hcheb := chebyshev_ineq hn10 (Finset.univ : Finset (Edge n)) P ht_pos
  have hμ_eq : (∑ a : Edge n, ∑ z : EdgePatterns n 2, if P a z then law n z else 0) = μ := by
    simp [hprob1, μ]
  have himp : ∀ z : EdgePatterns n 2, (edges100Cand z).card < (85 * n) / 1000 →
      (n : ℝ) / 1000 ≤ |((Finset.univ.filter fun a => P a z).card : ℝ) - μ| := by
    intro z hz
    have hfilt : (Finset.univ.filter fun a => P a z) = edges100Cand z := by ext e; simp [P]
    rw [hfilt]
    have hlt : ((edges100Cand z).card : ℝ) ≤ (85 * (n : ℝ)) / 1000 := by
      have : (edges100Cand z).card * 1000 ≤ 85 * n := by omega
      have h' : ((edges100Cand z).card : ℝ) * 1000 ≤ 85 * (n : ℝ) := by exact_mod_cast this
      linarith
    exact le_trans (by linarith [hμ_bounds.1]) (neg_le_abs _)
  refine le_trans (prob_of_imp hn10 himp) ?_
  rw [← hμ_eq]; refine le_trans hcheb ?_; rw [hμ_eq]
  have hrow : ∀ e1 : Edge n,
      (∑ e2 : Edge n, ∑ z : EdgePatterns n 2, if P e1 z ∧ P e2 z then law n z else 0) ≤
        p1 + (Fintype.card (Edge n) : ℝ) * (p1 ^ 2 * (1 - cParam / (n : ℝ))⁻¹ ^ 4) +
          (2 * (n : ℝ)) * (r100Param / (n : ℝ)) ^ 2 := by
    intro e1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e1),
      prob_iff (fun z => and_self_iff (a := P e1 z)), hprob1 e1]
    have hstep : ∀ e2 ∈ (Finset.univ : Finset (Edge n)).erase e1,
        (∑ z : EdgePatterns n 2, if P e1 z ∧ P e2 z then law n z else 0) ≤
          p1 ^ 2 * (1 - cParam / (n : ℝ))⁻¹ ^ 4 +
            if ¬ edgesDisjoint e1 e2 then (r100Param / (n : ℝ)) ^ 2 else 0 := by
      intro e2 he2
      refine le_trans (hprob2 e1 e2 (Finset.ne_of_mem_erase he2).symm) ?_
      have hc1n : 0 ≤ 1 - cParam / (n : ℝ) := by linarith [hc_small]
      by_cases hd : edgesDisjoint e1 e2
      · simp only [hd, ↓reduceIte, not_true_eq_false, add_zero]; exact le_rfl
      · simp only [hd, ↓reduceIte, not_false_eq_true]
        exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (pow_nonneg (inv_nonneg.mpr hc1n) _))
    rw [add_assoc]; refine add_le_add le_rfl ?_
    refine le_trans (Finset.sum_le_sum hstep) ?_
    rw [Finset.sum_add_distrib]; refine add_le_add ?_ ?_
    · rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (mul_nonneg (sq_nonneg _) (pow_nonneg (inv_nonneg.mpr (by linarith)) _))
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hnd : ((Finset.univ.erase e1).filter fun e2 => ¬ edgesDisjoint e1 e2).card ≤
          2 * (n - 2) := by
        rw [← card_inc_edge_other hn2 e1]
        refine Finset.card_le_card fun e2 he2 => ?_
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
          edgesDisjoint, not_forall, not_not] at he2 ⊢
        rcases he2.2 with ⟨v, rfl | rfl, hv⟩
        · exact ⟨Or.inl hv, he2.1⟩
        · exact ⟨Or.inr hv, he2.1⟩
      have hnd2 : ((Finset.univ.erase e1).filter fun e2 => ¬ edgesDisjoint e1 e2).card ≤ 2 * n :=
        le_trans hnd (by omega)
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hnd2
  have htot := Finset.sum_le_sum fun e1 (_ : e1 ∈ Finset.univ) => hrow e1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htot
  have hinv := inv_one_sub_pow_sub_one hc_pos hc_small 4 (by omega)
  have hce_le : (Fintype.card (Edge n) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have h2 : (2 : ℝ) * (Fintype.card (Edge n) : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast card_edge n
    have hsub : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    nlinarith
  have hcross : (Fintype.card (Edge n) : ℝ) * ((2 * (n : ℝ)) * (r100Param / (n : ℝ)) ^ 2) ≤
      2 * (n : ℝ) := by
    calc (Fintype.card (Edge n) : ℝ) * ((2 * (n : ℝ)) * (r100Param / (n : ℝ)) ^ 2)
        ≤ ((n : ℝ) ^ 2 / 2) * ((2 * (n : ℝ)) * (r100Param / (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hce_le (by positivity)
      _ = r100Param ^ 2 * (n : ℝ) := by field_simp; try ring
      _ ≤ 2 * (n : ℝ) := by simp only [r100Param]; linarith
  rw [div_le_iff₀ (sq_pos_of_pos ht_pos)]
  have hμ2' : μ ^ 2 * ((1 - cParam / (n : ℝ))⁻¹ ^ 4 - 1) ≤ (n : ℝ) := by
    calc μ ^ 2 * ((1 - cParam / (n : ℝ))⁻¹ ^ 4 - 1)
        ≤ μ ^ 2 * (20 * (cParam / (n : ℝ))) := mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
      _ ≤ ((n : ℝ) / 10) ^ 2 * (20 * (cParam / (n : ℝ))) :=
          mul_le_mul_of_nonneg_right (by nlinarith [hμ_bounds]) (by positivity)
      _ = (cParam / 5) * (n : ℝ) := by field_simp; try ring
      _ ≤ (n : ℝ) := by simp [cParam]; linarith
  have halg : (Fintype.card (Edge n) : ℝ) *
      (p1 + (Fintype.card (Edge n) : ℝ) * (p1 ^ 2 * (1 - cParam / (n : ℝ))⁻¹ ^ 4) +
        2 * (n : ℝ) * (r100Param / (n : ℝ)) ^ 2) - μ ^ 2 =
      μ + μ ^ 2 * ((1 - cParam / (n : ℝ))⁻¹ ^ 4 - 1) +
        (Fintype.card (Edge n) : ℝ) * (2 * (n : ℝ) * (r100Param / (n : ℝ)) ^ 2) := by
    simp only [μ]; ring
  have hscale : (n : ℝ) ≤ (1 / 40000000 : ℝ) * (n : ℝ) ^ 2 := by nlinarith
  have htot' : (∑ a : Edge n, ∑ b : Edge n,
      ∑ z : EdgePatterns n 2, if P a z ∧ P b z then law n z else 0) - μ ^ 2 ≤
      4 * (n : ℝ) := by linarith [hμ_bounds.2]
  have hn_large : 4 * (n : ℝ) ≤ (1 / 40 : ℝ) * ((n : ℝ) / 1000) ^ 2 := by
    -- valid for `n ≥ 160000000`, strengthen below
    nlinarith [hscale]
  exact le_trans htot' hn_large

/-- Concentration of `|wedges100 z| ≤ (43 * n) / 1000`. -/
def wedgeVerts {n : ℕ} (w : Wedge n) : Finset (Fin n) := {w.1.1, w.1.2.1, w.1.2.2}
def wedgeEdges {n : ℕ} (w : Wedge n) : Finset (Edge n) := {wedgeE1 w, wedgeE2 w}

lemma wedgeE1_ne_E2 {n : ℕ} (w : Wedge n) : wedgeE1 w ≠ wedgeE2 w := by
  intro h; simp only [wedgeE1, wedgeE2, mkEdge_eq_iff] at h
  rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact w.2.1.ne h2
  · exact w.2.2.2.symm h1

lemma card_wedgeEdges {n : ℕ} (w : Wedge n) : (wedgeEdges w).card = 2 :=
  Finset.card_pair (wedgeE1_ne_E2 w)

lemma wedge_eq_of_edges_eq {n : ℕ} {w1 w2 : Wedge n} (h : wedgeEdges w1 = wedgeEdges w2) :
    w1 = w2 := by
  have h1 : wedgeE1 w1 ∈ wedgeEdges w2 := by rw [← h]; simp [wedgeEdges]
  have h2 : wedgeE2 w1 ∈ wedgeEdges w2 := by rw [← h]; simp [wedgeEdges]
  simp only [wedgeEdges, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  apply Subtype.ext
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.trans h2.symm) (wedgeE1_ne_E2 w1)
  · simp only [wedgeE1, wedgeE2, mkEdge_eq_iff] at h1 h2
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h2 with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · exact Prod.ext ha (Prod.ext hb hd)
    · exact absurd (ha.symm.trans hc) w2.2.2.2.symm
    · exact absurd (hc.symm.trans ha) w2.2.2.1.symm
    · exact absurd (ha.symm.trans hc) w2.2.1.ne
  · simp only [wedgeE1, wedgeE2, mkEdge_eq_iff] at h1 h2
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h2 with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · exact absurd (lt_trans (hb ▸ w1.2.1) (hd ▸ w2.2.1)) (lt_irrefl _)
    · exact absurd (ha.symm.trans hc) w2.2.2.1.symm
    · exact absurd (hc.symm.trans ha) w2.2.2.2.symm
    · exact absurd (ha.symm.trans hc) w2.2.1.ne'
  · exact absurd (h1.trans h2.symm) (wedgeE1_ne_E2 w1)

def cfilter {α : Type*} (s : Finset α) (P : α → Prop) : Finset α :=
  @Finset.filter α P (fun a => Classical.propDecidable (P a)) s

lemma mem_cfilter {α : Type*} {s : Finset α} {P : α → Prop} {a : α} :
    a ∈ cfilter s P ↔ a ∈ s ∧ P a :=
  @Finset.mem_filter α P (fun a => Classical.propDecidable (P a)) s a

lemma card_filter_eq_dec {α : Type*} [Fintype α] (P Q : α → Prop)
    (d1 : DecidablePred P) (d2 : DecidablePred Q) (h : ∀ a, P a ↔ Q a) :
    (@Finset.filter α P d1 Finset.univ).card = (@Finset.filter α Q d2 Finset.univ).card := by
  simp only [Finset.card_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases d1 a with
  | isFalse h1 =>
      cases d2 a with
      | isFalse _ => rfl
      | isTrue h2 => exact absurd ((h a).mpr h2) h1
  | isTrue h1 =>
      cases d2 a with
      | isFalse h2 => exact absurd ((h a).mp h1) h2
      | isTrue _ => rfl

lemma card_filter_le_dec {α : Type*} [Fintype α] (P Q : α → Prop)
    (d1 : DecidablePred P) (d2 : DecidablePred Q) (h : ∀ a, P a → Q a) :
    (@Finset.filter α P d1 Finset.univ).card ≤ (@Finset.filter α Q d2 Finset.univ).card := by
  simp only [Finset.card_filter]
  refine Finset.sum_le_sum fun a _ => ?_
  cases d1 a with
  | isFalse _ => exact Nat.zero_le _
  | isTrue h1 =>
      cases d2 a with
      | isFalse h2 => exact absurd (h a h1) h2
      | isTrue _ => exact le_rfl

lemma sum_ite_mem_univ {α : Type*} [Fintype α] (S : Finset α)
    (d : ∀ a, Decidable (a ∈ S)) (c : ℝ) :
    (∑ a : α, @ite ℝ (a ∈ S) (d a) c 0) = (S.card : ℝ) * c := by
  have heq : (∑ a : α, @ite ℝ (a ∈ S) (d a) c 0) = ∑ a ∈ S, c := by
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun a _ ha => by
      cases d a with | isFalse _ => rfl | isTrue h => exact absurd h ha)]
    exact Finset.sum_congr rfl fun a ha => by
      cases d a with | isTrue _ => rfl | isFalse h => exact absurd ha h
  rw [heq, Finset.sum_const, nsmul_eq_mul]

lemma card_le_sum_of_forall {α β : Type*} (A : Finset α) (B : Finset β) (F : β → Finset α)
    (h : ∀ a ∈ A, ∃ b ∈ B, a ∈ F b) : A.card ≤ ∑ b ∈ B, (F b).card := by
  classical
  have hsub : A ⊆ B.biUnion F := fun a ha => Finset.mem_biUnion.mpr (h a ha)
  exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le

lemma card_le_sum_add_of_forall {α β : Type*} (A : Finset α) (B : Finset β)
    (F G : β → Finset α) (h : ∀ a ∈ A, ∃ b ∈ B, a ∈ F b ∨ a ∈ G b) :
    A.card ≤ ∑ b ∈ B, ((F b).card + (G b).card) := by
  classical
  refine le_trans (card_le_sum_of_forall A B (fun b => F b ∪ G b)
    fun a ha => ?_) (Finset.sum_le_sum fun b _ => Finset.card_union_le (F b) (G b))
  rcases h a ha with ⟨b, hb, hfg⟩
  exact ⟨b, hb, Finset.mem_union.mpr hfg⟩

lemma le_ite_of_prop {P : Prop} [inst : Decidable P] {x y : ℝ} (hP : P) (hxy : x ≤ y) :
    x ≤ @ite ℝ P inst y 0 := by
  cases inst with
  | isFalse hn => exact absurd hP hn
  | isTrue _ => exact hxy

lemma wedge_overlap_bounds {n : ℕ} (w1 : Wedge n) :
    ∃ (S3 S4 : Finset (Wedge n)),
      (∀ w2 : Wedge n, w2 ≠ w1 → ¬ Disjoint (wedgeVerts w1) (wedgeVerts w2) →
        (w2 ∈ S3 ∧ (wedgeEdges w1 ∪ wedgeEdges w2).card = 3) ∨
        (w2 ∈ S4 ∧ (wedgeEdges w1 ∪ wedgeEdges w2).card = 4)) ∧
      S3.card ≤ 12 * n ∧ S4.card ≤ 9 * n ^ 2 := by
  let S3 := cfilter (Finset.univ : Finset (Wedge n)) fun w2 =>
    w2 ≠ w1 ∧ ¬ Disjoint (wedgeVerts w1) (wedgeVerts w2) ∧
      (wedgeEdges w1 ∪ wedgeEdges w2).card = 3
  let S4 := cfilter (Finset.univ : Finset (Wedge n)) fun w2 =>
    w2 ≠ w1 ∧ ¬ Disjoint (wedgeVerts w1) (wedgeVerts w2) ∧
      (wedgeEdges w1 ∪ wedgeEdges w2).card = 4
  have hunion_cases : ∀ w2 : Wedge n, w2 ≠ w1 → ¬ Disjoint (wedgeVerts w1) (wedgeVerts w2) →
      w2 ∈ S3 ∨ w2 ∈ S4 := by
    intro w2 hne hnd
    have hle : (wedgeEdges w1 ∪ wedgeEdges w2).card ≤ 4 :=
      le_trans (Finset.card_union_le _ _) (by simp [card_wedgeEdges])
    have hge : 3 ≤ (wedgeEdges w1 ∪ wedgeEdges w2).card := by
      have h2 : 2 ≤ (wedgeEdges w1 ∪ wedgeEdges w2).card := by
        rw [← card_wedgeEdges w1]; exact Finset.card_le_card Finset.subset_union_left
      by_contra hlt
      have heq2 : (wedgeEdges w1 ∪ wedgeEdges w2).card = 2 := by omega
      have he1 := Finset.eq_of_subset_of_card_le Finset.subset_union_left
        (by rw [heq2, card_wedgeEdges])
      have he2 := Finset.eq_of_subset_of_card_le Finset.subset_union_right
        (by rw [heq2, card_wedgeEdges])
      exact hne (wedge_eq_of_edges_eq (he2.trans he1.symm))
    rcases (by omega : (wedgeEdges w1 ∪ wedgeEdges w2).card = 3 ∨
        (wedgeEdges w1 ∪ wedgeEdges w2).card = 4) with h3 | h4
    · exact Or.inl (mem_cfilter.mpr ⟨Finset.mem_univ _, hne, hnd, h3⟩)
    · exact Or.inr (mem_cfilter.mpr ⟨Finset.mem_univ _, hne, hnd, h4⟩)
  -- `S3.card ≤ 12 * n`: `w2` shares an edge `e ∈ wedgeEdges w1` (2 choices), center of `w2`
  -- is an endpoint of `e` (2 choices), third vertex of `w2` in `Fin n` (`n` choices),
  -- actually at most `4 * n`!
  have hcardS3 : S3.card ≤ 12 * n := by
    let f3 : (Bool × Bool × Fin n) → Finset (Wedge n) := fun ⟨b1, b2, x⟩ =>
      let e := if b1 then wedgeE1 w1 else wedgeE2 w1
      let c := if b2 then e.1.1 else e.1.2
      let u := if b2 then e.1.2 else e.1.1
      Finset.univ.filter fun w2 : Wedge n =>
        w2.1.1 = c ∧ ((w2.1.2.1 = u ∧ w2.1.2.2 = x) ∨ (w2.1.2.1 = x ∧ w2.1.2.2 = u))
    have hcov : S3 ⊆ (Finset.univ : Finset (Bool × Bool × Fin n)).biUnion f3 := by
      intro w2 hw2
      simp only [S3, mem_cfilter, Finset.mem_univ, true_and] at hw2
      have hne_inter : (wedgeEdges w1 ∩ wedgeEdges w2).Nonempty := by
        apply Finset.card_pos.mp
        have := Finset.card_union_add_card_inter (wedgeEdges w1) (wedgeEdges w2)
        rw [hw2.2.2, card_wedgeEdges, card_wedgeEdges] at this; omega
      rcases hne_inter with ⟨e, he⟩
      rcases Finset.mem_inter.mp he with ⟨he1, he2⟩
      obtain ⟨b1, hb1⟩ : ∃ b1 : Bool, (if b1 then wedgeE1 w1 else wedgeE2 w1) = e := by
        simp only [wedgeEdges, Finset.mem_insert, Finset.mem_singleton] at he1
        rcases he1 with rfl | rfl; exact ⟨true, rfl⟩; exact ⟨false, rfl⟩
      have hinc_c : inc e w2.1.1 := by
        simp only [wedgeEdges, Finset.mem_insert, Finset.mem_singleton] at he2
        rcases he2 with rfl | rfl <;> simp [wedgeE1, wedgeE2, inc_mkEdge]
      obtain ⟨b2, hc, hu⟩ : ∃ b2 : Bool,
          (if b2 then e.1.1 else e.1.2) = w2.1.1 ∧
          ((if b2 then e.1.2 else e.1.1) = w2.1.2.1 ∨
            (if b2 then e.1.2 else e.1.1) = w2.1.2.2) := by
        have he_other : ∀ y, y = (if e.1.1 = w2.1.1 then e.1.2 else e.1.1) →
            y = w2.1.2.1 ∨ y = w2.1.2.2 := by
          intro y hy
          have hincy : inc e y := by
            split_ifs at hy <;> simp [inc, hy]
          have hyne : y ≠ w2.1.1 := by
            rcases hinc_c with h | h
            · rw [hy, if_pos h, ← h]; exact e.2.ne'
            · have h' : e.1.1 ≠ w2.1.1 := fun hh => e.2.ne (hh.trans h.symm)
              simp [h', hy]
          simp only [wedgeEdges, Finset.mem_insert, Finset.mem_singleton] at he2
          rcases he2 with rfl | rfl
          · rw [wedgeE1, inc_mkEdge] at hincy; exact Or.inl (hincy.resolve_left hyne.symm).symm
          · rw [wedgeE2, inc_mkEdge] at hincy; exact Or.inr (hincy.resolve_left hyne.symm).symm
        rcases hinc_c with h | h
        · refine ⟨true, h, ?_⟩; simpa [h] using he_other e.1.2 (by simp [h])
        · have h' : e.1.1 ≠ w2.1.1 := fun hh => e.2.ne (hh.trans h.symm)
          refine ⟨false, h, ?_⟩; simpa [h'] using he_other e.1.1 (by simp [h'])
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      rcases hu with hu | hu
      · refine ⟨(b1, b2, w2.1.2.2), ?_⟩
        simp [f3, hb1, hc, hu]
      · refine ⟨(b1, b2, w2.1.2.1), ?_⟩
        simp [f3, hb1, hc, hu]
    have hf3_le : ∀ t : Bool × Bool × Fin n, (f3 t).card ≤ 1 := by
      intro ⟨b1, b2, x⟩
      refine Finset.card_le_one.mpr fun wa hwa wb hwb => ?_
      simp only [f3, Finset.mem_filter, Finset.mem_univ, true_and] at hwa hwb
      apply Subtype.ext
      rcases hwa.2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hwb.2 with ⟨b1', b2'⟩ | ⟨b1', b2'⟩
      · exact Prod.ext (hwa.1.trans hwb.1.symm) (Prod.ext (a1.trans b1'.symm) (a2.trans b2'.symm))
      · exfalso; have h1 := wa.2.1; have h2 := wb.2.1
        rw [a1, a2] at h1; rw [b1', b2'] at h2; exact lt_asymm h1 h2
      · exfalso; have h1 := wa.2.1; have h2 := wb.2.1
        rw [a1, a2] at h1; rw [b1', b2'] at h2; exact lt_asymm h1 h2
      · exact Prod.ext (hwa.1.trans hwb.1.symm) (Prod.ext (a1.trans b1'.symm) (a2.trans b2'.symm))
    refine le_trans (Finset.card_le_card hcov) (le_trans Finset.card_biUnion_le ?_)
    refine le_trans (Finset.sum_le_sum fun t _ => hf3_le t) ?_
    simp; omega
  -- `S4.card ≤ 9 * n ^ 2`: `w2` shares a vertex `v ∈ wedgeVerts w1` (≤ 3 choices) in one of
  -- 3 positions of `w2`, with the other 2 vertices arbitrary in `Fin n` (`n^2` choices).
  have hcardS4 : S4.card ≤ 9 * n ^ 2 := by
    let f4 : (Fin 3 × Fin 3 × Fin n × Fin n) → Finset (Wedge n) := fun ⟨i, pos, x, y⟩ =>
      let v := ![w1.1.1, w1.1.2.1, w1.1.2.2] i
      let t : Fin n × Fin n × Fin n :=
        match pos with
        | 0 => (v, x, y)
        | 1 => (x, v, y)
        | 2 => (x, y, v)
      Finset.univ.filter fun w2 : Wedge n => w2.1 = t
    have hcov : S4 ⊆ Finset.univ.biUnion f4 := by
      intro w2 hw2
      simp only [S4, mem_cfilter, Finset.mem_univ, true_and, Finset.not_disjoint_iff] at hw2
      rcases hw2.2.1 with ⟨v, hv1, hv2⟩
      obtain ⟨i, hi⟩ : ∃ i : Fin 3, ![w1.1.1, w1.1.2.1, w1.1.2.2] i = v := by
        simp only [wedgeVerts, Finset.mem_insert, Finset.mem_singleton] at hv1
        rcases hv1 with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      simp only [wedgeVerts, Finset.mem_insert, Finset.mem_singleton] at hv2
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      rcases hv2 with hv2 | hv2 | hv2
      · refine ⟨(i, 0, w2.1.2.1, w2.1.2.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        dsimp only [f4]; rw [hi, hv2]
      · refine ⟨(i, 1, w2.1.1, w2.1.2.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        dsimp only [f4]; rw [hi, hv2]
      · refine ⟨(i, 2, w2.1.1, w2.1.2.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        dsimp only [f4]; rw [hi, hv2]
    have hf4_le : ∀ q, (f4 q).card ≤ 1 := fun q =>
      Finset.card_le_one.mpr fun a ha b hb => Subtype.ext
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    refine le_trans (Finset.card_le_card hcov) (le_trans Finset.card_biUnion_le ?_)
    refine le_trans (Finset.sum_le_sum fun q _ => hf4_le q) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_one, sq]; ring_nf; exact le_rfl
  refine ⟨S3, S4, fun w2 heq hdv => ?_, hcardS3, hcardS4⟩
  rcases hunion_cases w2 heq hdv with h3 | h4
  · exact Or.inl ⟨h3, (mem_cfilter.mp h3).2.2.2⟩
  · exact Or.inr ⟨h4, (mem_cfilter.mp h4).2.2.2⟩

lemma wedge_cheb_tail_le {n : ℕ} (hn' : (1300000000 : ℝ) ≤ (n : ℝ))
    {cw p1 S : ℝ} (hp1_nn : 0 ≤ p1) (hcw_le : cw ≤ (n : ℝ) ^ 3 / 2)
    (hμ_le : cw * p1 ≤ 415 / 10000 * (n : ℝ))
    (hinv : (1 - cParam / (n : ℝ))⁻¹ ^ 9 - 1 ≤ 20 * (cParam / (n : ℝ)))
    (htot : S ≤ cw * (p1 + cw * (p1 ^ 2 * (1 - cParam / (n : ℝ))⁻¹ ^ 9) +
      12 * (n : ℝ) * (r100Param / (n : ℝ)) ^ 3 +
      9 * (n : ℝ) ^ 2 * (r100Param / (n : ℝ)) ^ 4))
    (hcw_nn : 0 ≤ cw) :
    (S - (cw * p1) ^ 2) / ((n : ℝ) / 1000) ^ 2 ≤ 1 / 40 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := le_of_lt hn_pos
  have hc_nn : 0 ≤ 20 * (cParam / (n : ℝ)) :=
    mul_nonneg (by norm_num) (div_nonneg (by simp only [cParam]; norm_num) hn_nn)
  have hr_nn : 0 ≤ r100Param / (n : ℝ) :=
    div_nonneg (by simp only [r100Param]; norm_num) hn_nn
  set μ : ℝ := cw * p1
  have hμ_nn : 0 ≤ μ := mul_nonneg hcw_nn hp1_nn
  have hμ2' : μ ^ 2 * ((1 - cParam / (n : ℝ))⁻¹ ^ 9 - 1) ≤ (n : ℝ) := by
    have hμ_ub : μ ≤ (n : ℝ) / 10 := by linarith
    calc μ ^ 2 * ((1 - cParam / (n : ℝ))⁻¹ ^ 9 - 1)
        ≤ μ ^ 2 * (20 * (cParam / (n : ℝ))) := mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
      _ ≤ ((n : ℝ) / 10) ^ 2 * (20 * (cParam / (n : ℝ))) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hμ_nn hμ_ub 2) hc_nn
      _ = (cParam / 5) * (n : ℝ) := by field_simp; ring
      _ ≤ (n : ℝ) := by simp only [cParam]; linarith
  have hc3 : cw * (12 * (n : ℝ) * (r100Param / (n : ℝ)) ^ 3) ≤ 15 * (n : ℝ) := by
    have hrhs_nn : 0 ≤ 12 * (n : ℝ) * (r100Param / (n : ℝ)) ^ 3 :=
      mul_nonneg (mul_nonneg (by norm_num) hn_nn) (pow_nonneg hr_nn 3)
    calc cw * (12 * (n : ℝ) * (r100Param / (n : ℝ)) ^ 3)
        ≤ ((n : ℝ) ^ 3 / 2) * (12 * (n : ℝ) * (r100Param / (n : ℝ)) ^ 3) :=
          mul_le_mul_of_nonneg_right hcw_le hrhs_nn
      _ = (6 * r100Param ^ 3) * (n : ℝ) := by field_simp; ring
      _ ≤ 15 * (n : ℝ) := by simp only [r100Param]; linarith
  have hc4 : cw * (9 * (n : ℝ) ^ 2 * (r100Param / (n : ℝ)) ^ 4) ≤ 15 * (n : ℝ) := by
    have hrhs_nn : 0 ≤ 9 * (n : ℝ) ^ 2 * (r100Param / (n : ℝ)) ^ 4 :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg hr_nn 4)
    calc cw * (9 * (n : ℝ) ^ 2 * (r100Param / (n : ℝ)) ^ 4)
        ≤ ((n : ℝ) ^ 3 / 2) * (9 * (n : ℝ) ^ 2 * (r100Param / (n : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_right hcw_le hrhs_nn
      _ = (9 / 2 * r100Param ^ 4) * (n : ℝ) := by field_simp
      _ ≤ 15 * (n : ℝ) := by simp only [r100Param]; linarith
  have halg : cw * (p1 + cw * (p1 ^ 2 * (1 - cParam / (n : ℝ))⁻¹ ^ 9) +
        12 * (n : ℝ) * (r100Param / (n : ℝ)) ^ 3 +
        9 * (n : ℝ) ^ 2 * (r100Param / (n : ℝ)) ^ 4) - μ ^ 2 =
      μ + μ ^ 2 * ((1 - cParam / (n : ℝ))⁻¹ ^ 9 - 1) +
        cw * (12 * (n : ℝ) * (r100Param / (n : ℝ)) ^ 3) +
        cw * (9 * (n : ℝ) ^ 2 * (r100Param / (n : ℝ)) ^ 4) := by
    simp only [μ]; ring
  have ht_pos : (0 : ℝ) < (n : ℝ) / 1000 := by linarith
  rw [div_le_iff₀ (sq_pos_of_pos ht_pos)]
  have hvar : S - μ ^ 2 ≤ 32 * (n : ℝ) := by linarith
  have hrhs : 32 * (n : ℝ) ≤ 1 / 40 * ((n : ℝ) / 1000) ^ 2 := by
    have hmul : (32 : ℝ) * (n : ℝ) ≤ (n : ℝ) / 40000000 * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hn_nn
    linarith [show (1 : ℝ) / 40 * ((n : ℝ) / 1000) ^ 2 = (n : ℝ) / 40000000 * (n : ℝ) by ring]
  exact le_trans hvar hrhs

lemma prob_bad_wedges {n : ℕ} (hn : 1300000000 ≤ n) :
    (∑ z : EdgePatterns n 2, if (43 * n) / 1000 < (wedges100 z).card then law n z else 0) ≤
      1 / 40 := by
  have hn10 : 10 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hn' : (1300000000 : ℝ) ≤ (n : ℝ) := by simpa using (Nat.cast_le (α := ℝ)).mpr hn
  let P : Wedge n → EdgePatterns n 2 → Prop := fun w z => w ∈ wedges100 z
  let avoidSet : Wedge n → Finset (Edge n) := fun w =>
    Finset.univ.filter fun f : Edge n =>
      (∃ v ∈ wedgeVerts w, inc f v) ∧ f ∉ wedgeEdges w
  have hcard_av : ∀ w : Wedge n, (avoidSet w).card = 3 * n - 8 := by
    intro w
    convert card_inc_triple_other hn3 w using 2
    ext f; simp [avoidSet, wedgeVerts, wedgeEdges, not_or]
  have hmem : ∀ (w : Wedge n) (z : EdgePatterns n 2),
      P w z ↔ (∀ e ∈ wedgeEdges w, is100Pat (z e)) ∧ (∀ f ∈ avoidSet w, ¬ isH1Pat (z f)) := by
    intro w z
    simp only [P, wedges100, edges100Cand, verts1Iso, graphH1, avoidSet, wedgeVerts, wedgeEdges,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq, not_or]
    have hinc1 : (wedgeE1 w).1.1 = w.1.1 ∧ (wedgeE1 w).1.2 = w.1.2.1 ∨
        (wedgeE1 w).1.1 = w.1.2.1 ∧ (wedgeE1 w).1.2 = w.1.1 := by
      simp only [wedgeE1, mkEdge]
      rcases le_total w.1.1 w.1.2.1 with h | h
      · exact Or.inl ⟨min_eq_left h, max_eq_right h⟩
      · exact Or.inr ⟨min_eq_right h, max_eq_left h⟩
    have hinc2 : (wedgeE2 w).1.1 = w.1.1 ∧ (wedgeE2 w).1.2 = w.1.2.2 ∨
        (wedgeE2 w).1.1 = w.1.2.2 ∧ (wedgeE2 w).1.2 = w.1.1 := by
      simp only [wedgeE2, mkEdge]
      rcases le_total w.1.1 w.1.2.2 with h | h
      · exact Or.inl ⟨min_eq_left h, max_eq_right h⟩
      · exact Or.inr ⟨min_eq_right h, max_eq_left h⟩
    have hnotH : ∀ x : Pat, is100Pat x → ¬ isH1Pat x :=
      fun _ hx hh => Bool.false_ne_true (hx.2.1.symm.trans hh.1)
    constructor
    · rintro ⟨⟨hp1, ha1, hb1⟩, ⟨hp2, ha2, hb2⟩⟩
      refine ⟨⟨hp1, hp2⟩, fun f ⟨⟨x, hx, hfx⟩, _, _⟩ hf => ?_⟩
      rcases hinc1 with ⟨e1a, e1b⟩ | ⟨e1a, e1b⟩ <;>
        rcases hinc2 with ⟨e2a, e2b⟩ | ⟨e2a, e2b⟩ <;>
        rcases hx with rfl | rfl | rfl <;>
        simp_all
    · rintro ⟨⟨hp1, hp2⟩, hav⟩
      have hv : ∀ u : Fin n, u = w.1.1 ∨ u = w.1.2.1 ∨ u = w.1.2.2 →
          ∀ f : Edge n, isH1Pat (z f) → ¬ inc f u := by
        intro u hu f hf hfu
        by_cases h1 : f = wedgeE1 w; · subst h1; exact hnotH _ hp1 hf
        by_cases h2 : f = wedgeE2 w; · subst h2; exact hnotH _ hp2 hf
        exact hav f ⟨⟨u, hu, hfu⟩, h1, h2⟩ hf
      refine ⟨⟨hp1, ?_, ?_⟩, ⟨hp2, ?_, ?_⟩⟩
      · rcases hinc1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> exact hv _ (by tauto)
      · rcases hinc1 with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> exact hv _ (by tauto)
      · rcases hinc2 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> exact hv _ (by tauto)
      · rcases hinc2 with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> exact hv _ (by tauto)
  have hc_pos : 0 ≤ cParam / (n : ℝ) := by simp [cParam]; positivity
  have hc_small : cParam / (n : ℝ) ≤ 1 / 1000 := by
    refine le_trans (div_le_div_of_nonneg_left (by simp only [cParam]; norm_num) (by norm_num) hn') ?_
    simp only [cParam]; norm_num
  let p1 : ℝ := (r100Param / (n : ℝ)) ^ 2 * (1 - cParam / (n : ℝ)) ^ (3 * n - 8)
  have hp1_nn : 0 ≤ p1 := mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) _)
  have hprob1 : ∀ w : Wedge n,
      (∑ z : EdgePatterns n 2, if P w z then law n z else 0) = p1 := by
    intro w
    have hd : Disjoint (wedgeEdges w) (avoidSet w) := by
      rw [Finset.disjoint_right]; intro f hf; exact (Finset.mem_filter.mp hf).2.2
    rw [prob_iff (hmem w), prob_two_disjoint hn10 hd (fun _ x => is100Pat x) (fun _ x => ¬ isH1Pat x)]
    simp only [prob_is100 hn10, prob_not_isH1 hn10, Finset.prod_const, card_wedgeEdges w, hcard_av w, p1]
  let μ : ℝ := (Fintype.card (Wedge n) : ℝ) * p1
  have hcw_le : (Fintype.card (Wedge n) : ℝ) ≤ (n : ℝ) ^ 3 / 2 := by
    have h2 : (2 : ℝ) * (Fintype.card (Wedge n) : ℝ) =
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) := by exact_mod_cast card_wedge n
    have hs1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hs2 : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 2
    have hprod : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 := by
      have : ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) * (n : ℝ) :=
        mul_le_mul hs1 hs2 (Nat.cast_nonneg _) (by positivity)
      calc (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)
          = (n : ℝ) * (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) := by ring
        _ ≤ (n : ℝ) * ((n : ℝ) * (n : ℝ)) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = (n : ℝ) ^ 3 := by ring
    linarith
  have hμ_le : μ ≤ (415 : ℝ) / 10000 * (n : ℝ) := by
    have hpow : (1 - cParam / (n : ℝ)) ^ (3 * n - 8) ≤ (499 : ℝ) / 10000 := by
      refine le_trans (one_sub_pow_le_exp hc_pos (by linarith) _) (le_trans ?_ exp_neg_three_le)
      apply Real.exp_le_exp.mpr
      rw [Nat.cast_sub (by omega : 8 ≤ 3 * n), Nat.cast_mul]
      have : (((3 : ℕ) : ℝ) * (n : ℝ) - ((8 : ℕ) : ℝ)) * (cParam / (n : ℝ)) =
          3 * cParam - 8 * cParam / (n : ℝ) := by push_cast; field_simp
      have h8 : 8 * cParam / (n : ℝ) ≤ 8 * cParam / 1300000000 :=
        div_le_div_of_nonneg_left (by simp only [cParam]; norm_num) (by norm_num) hn'
      simp only [cParam] at this h8 ⊢; push_cast at this ⊢; linarith
    calc μ ≤ ((n : ℝ) ^ 3 / 2) * ((r100Param / (n : ℝ)) ^ 2 * (499 / 10000)) :=
          mul_le_mul hcw_le (mul_le_mul_of_nonneg_left hpow (sq_nonneg _)) hp1_nn (by positivity)
      _ = (r100Param ^ 2 * 499 / 20000) * (n : ℝ) := by field_simp; try ring
      _ ≤ (415 / 10000) * (n : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          simp only [r100Param]; norm_num
  -- Joint probability of two wedges `w1 ≠ w2`
  have hprob2_disj : ∀ w1 w2 : Wedge n, Disjoint (wedgeVerts w1) (wedgeVerts w2) →
      (∑ z : EdgePatterns n 2, if P w1 z ∧ P w2 z then law n z else 0) ≤
        p1 ^ 2 * (1 - cParam / (n : ℝ))⁻¹ ^ 9 := by
    intro w1 w2 hdv
    have hde : Disjoint (wedgeEdges w1) (wedgeEdges w2) := by
      rw [Finset.disjoint_left]; intro e he1 he2
      have hv1 : ∃ v ∈ wedgeVerts w1, inc e v := by
        simp only [wedgeEdges, Finset.mem_insert, Finset.mem_singleton] at he1
        rcases he1 with rfl | rfl
        · exact ⟨w1.1.1, by simp [wedgeVerts], by simp [wedgeE1, inc_mkEdge]⟩
        · exact ⟨w1.1.1, by simp [wedgeVerts], by simp [wedgeE2, inc_mkEdge]⟩
      rcases hv1 with ⟨v, hvw1, hve⟩
      have hvw2 : v ∈ wedgeVerts w2 := by
        simp only [wedgeEdges, Finset.mem_insert, Finset.mem_singleton] at he2
        rcases he2 with rfl | rfl
        · rw [wedgeE1, inc_mkEdge] at hve; rcases hve with rfl | rfl <;> simp [wedgeVerts]
        · rw [wedgeE2, inc_mkEdge] at hve; rcases hve with rfl | rfl <;> simp [wedgeVerts]
      exact Finset.disjoint_left.mp hdv hvw1 hvw2
    let E12 := wedgeEdges w1 ∪ wedgeEdges w2
    let A12 := avoidSet w1 ∪ avoidSet w2
    have hdEA : Disjoint E12 A12 := by
      rw [Finset.disjoint_left]; intro f hfE hfA
      have hsub : ∀ w : Wedge n, ∀ e ∈ wedgeEdges w, ∀ v, inc e v → v ∈ wedgeVerts w := by
        intro w e he v hv
        simp only [wedgeEdges, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · rw [wedgeE1, inc_mkEdge] at hv; rcases hv with rfl | rfl <;> simp [wedgeVerts]
        · rw [wedgeE2, inc_mkEdge] at hv; rcases hv with rfl | rfl <;> simp [wedgeVerts]
      rcases Finset.mem_union.mp hfE with h1 | h2 <;>
        rcases Finset.mem_union.mp hfA with ha1 | ha2
      · exact (Finset.mem_filter.mp ha1).2.2 h1
      · rcases (Finset.mem_filter.mp ha2).2.1 with ⟨v, hv2, hfv⟩
        exact Finset.disjoint_left.mp hdv (hsub w1 f h1 v hfv) hv2
      · rcases (Finset.mem_filter.mp ha1).2.1 with ⟨v, hv1, hfv⟩
        exact Finset.disjoint_left.mp hdv hv1 (hsub w2 f h2 v hfv)
      · exact (Finset.mem_filter.mp ha2).2.2 h2
    have himp : ∀ z, P w1 z ∧ P w2 z →
        (∀ e ∈ E12, is100Pat (z e)) ∧ (∀ f ∈ A12, ¬ isH1Pat (z f)) := by
      intro z ⟨h1, h2⟩; rw [hmem] at h1 h2
      refine ⟨fun e he => ?_, fun f hf => ?_⟩
      · rcases Finset.mem_union.mp he with h | h; exact h1.1 e h; exact h2.1 e h
      · rcases Finset.mem_union.mp hf with h | h; exact h1.2 f h; exact h2.2 f h
    refine le_trans (prob_of_imp hn10 himp) ?_
    rw [prob_two_disjoint hn10 hdEA (fun _ x => is100Pat x) (fun _ x => ¬ isH1Pat x)]
    have hcE : E12.card = 4 := by
      rw [Finset.card_union_of_disjoint hde, card_wedgeEdges, card_wedgeEdges]
    simp only [prob_is100 hn10, prob_not_isH1 hn10, Finset.prod_const, hcE]
    have hinter : (avoidSet w1 ∩ avoidSet w2).card ≤ 9 := by
      have hinj : (avoidSet w1 ∩ avoidSet w2).card ≤
          (wedgeVerts w1 ×ˢ wedgeVerts w2).card := by
        let g : (wedgeVerts w1 ×ˢ wedgeVerts w2) → Edge n := fun p =>
          mkEdge p.1.1 p.1.2 (fun h =>
            Finset.disjoint_left.mp hdv (Finset.mem_product.mp p.2).1
              (h ▸ (Finset.mem_product.mp p.2).2))
        refine le_trans (Finset.card_le_card (s := avoidSet w1 ∩ avoidSet w2)
          (t := Finset.univ.image g) fun f hf => ?_)
          (le_trans Finset.card_image_le (by simp))
        simp only [avoidSet, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
          true_and] at hf
        rcases hf.1.1 with ⟨v1, hv1, hfv1⟩
        rcases hf.2.1 with ⟨v2, hv2, hfv2⟩
        refine Finset.mem_image.mpr ⟨⟨(v1, v2), Finset.mem_product.mpr ⟨hv1, hv2⟩⟩,
          Finset.mem_univ _, (eq_mkEdge_of_inc _ hfv1 hfv2).symm⟩
      refine le_trans hinj ?_
      rw [Finset.card_product]
      have h3 : ∀ w : Wedge n, (wedgeVerts w).card ≤ 3 := fun w =>
        le_trans (Finset.card_insert_le _ _)
          (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) _)
      exact Nat.mul_le_mul (h3 w1) (h3 w2)
    have hcardA : 2 * (3 * n - 8) - 9 ≤ A12.card := by
      have hu : A12.card + (avoidSet w1 ∩ avoidSet w2).card = (avoidSet w1).card + (avoidSet w2).card :=
        Finset.card_union_add_card_inter (avoidSet w1) (avoidSet w2)
      rw [hcard_av w1, hcard_av w2] at hu; omega
    have hqpos : 0 < 1 - cParam / (n : ℝ) := by linarith
    have hpow_le : (1 - cParam / (n : ℝ)) ^ A12.card ≤
        (1 - cParam / (n : ℝ)) ^ (2 * (3 * n - 8)) * (1 - cParam / (n : ℝ))⁻¹ ^ 9 := by
      have h1 := pow_le_pow_of_le_one (le_of_lt hqpos) (by linarith) hcardA
      rw [show 2 * (3 * n - 8) = (2 * (3 * n - 8) - 9) + 9 by omega, pow_add, mul_assoc,
        ← mul_pow, mul_inv_cancel₀ (ne_of_gt hqpos), one_pow, mul_one]
      exact h1
    calc (r100Param / (n : ℝ)) ^ 4 * (1 - cParam / (n : ℝ)) ^ A12.card
        ≤ (r100Param / (n : ℝ)) ^ 4 *
            ((1 - cParam / (n : ℝ)) ^ (2 * (3 * n - 8)) * (1 - cParam / (n : ℝ))⁻¹ ^ 9) :=
          mul_le_mul_of_nonneg_left hpow_le (pow_nonneg (by simp only [r100Param]; positivity) _)
      _ = p1 ^ 2 * (1 - cParam / (n : ℝ))⁻¹ ^ 9 := by
          simp only [p1, two_mul, pow_add]; ring
  have hprob2_gen : ∀ w1 w2 : Wedge n,
      (∑ z : EdgePatterns n 2, if P w1 z ∧ P w2 z then law n z else 0) ≤
        (r100Param / (n : ℝ)) ^ (wedgeEdges w1 ∪ wedgeEdges w2).card := by
    intro w1 w2
    have himp : ∀ z, P w1 z ∧ P w2 z →
        ∀ e ∈ wedgeEdges w1 ∪ wedgeEdges w2, is100Pat (z e) := by
      intro z ⟨h1, h2⟩ e he
      rcases Finset.mem_union.mp he with h | h
      · exact ((hmem w1 z).mp h1).1 e h
      · exact ((hmem w2 z).mp h2).1 e h
    refine le_trans (prob_of_imp hn10 himp) ?_
    rw [prob_edges hn10 _ (fun _ x => is100Pat x)]; simp only [prob_is100 hn10, Finset.prod_const]; exact le_rfl
  -- For fixed `w1`, sum over `w2` splitting into: `w2 = w1`, overlapping with 3 edges,
  -- overlapping with 4 edges, and vertex-disjoint!
  have hrow : ∀ w1 : Wedge n,
      (∑ w2 : Wedge n, ∑ z : EdgePatterns n 2, if P w1 z ∧ P w2 z then law n z else 0) ≤
        p1 + (Fintype.card (Wedge n) : ℝ) * (p1 ^ 2 * (1 - cParam / (n : ℝ))⁻¹ ^ 9) +
          (12 * (n : ℝ)) * (r100Param / (n : ℝ)) ^ 3 +
          (9 * (n : ℝ) ^ 2) * (r100Param / (n : ℝ)) ^ 4 := by
    intro w1
    obtain ⟨S3, S4, hunion_cases, hcardS3, hcardS4⟩ := wedge_overlap_bounds w1
    have hpt : ∀ w2 : Wedge n,
        (∑ z : EdgePatterns n 2, if P w1 z ∧ P w2 z then law n z else 0) ≤
          (if w2 = w1 then p1 else 0) +
          p1 ^ 2 * (1 - cParam / (n : ℝ))⁻¹ ^ 9 +
          (if w2 ∈ S3 then (r100Param / (n : ℝ)) ^ 3 else 0) +
          (if w2 ∈ S4 then (r100Param / (n : ℝ)) ^ 4 else 0) := by
      intro w2
      have hd_nn : 0 ≤ p1 ^ 2 * (1 - cParam / (n : ℝ))⁻¹ ^ 9 :=
        mul_nonneg (sq_nonneg _) (pow_nonneg (inv_nonneg.mpr (by linarith)) _)
      have hr_nn : 0 ≤ r100Param / (n : ℝ) := by simp only [r100Param]; positivity
      have h3_nn : 0 ≤ (if w2 ∈ S3 then (r100Param / (n : ℝ)) ^ 3 else 0) := by
        split_ifs; exact pow_nonneg hr_nn 3; exact le_rfl
      have h4_nn : 0 ≤ (if w2 ∈ S4 then (r100Param / (n : ℝ)) ^ 4 else 0) := by
        split_ifs; exact pow_nonneg hr_nn 4; exact le_rfl
      by_cases heq : w2 = w1
      · have he1 : (∑ z : EdgePatterns n 2, if P w1 z ∧ P w2 z then law n z else 0) = p1 := by
          rw [heq, prob_iff (fun z => and_self_iff (a := P w1 z)), hprob1 w1]
        have he2 : (if w2 = w1 then p1 else 0) = p1 := if_pos heq
        rw [he1, he2]
        exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_right hd_nn) h3_nn) h4_nn
      · rw [if_neg heq, zero_add]
        by_cases hdv : Disjoint (wedgeVerts w1) (wedgeVerts w2)
        · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (hprob2_disj w1 w2 hdv) h3_nn) h4_nn
        · rcases hunion_cases w2 heq hdv with ⟨h3, hc3⟩ | ⟨h4, hc4⟩
          ·
            have hg : (∑ z : EdgePatterns n 2, if P w1 z ∧ P w2 z then law n z else 0) ≤
                (r100Param / (n : ℝ)) ^ 3 := (hprob2_gen w1 w2).trans (by rw [hc3])
            have hg' : (∑ z : EdgePatterns n 2, if P w1 z ∧ P w2 z then law n z else 0) ≤
                (if w2 ∈ S3 then (r100Param / (n : ℝ)) ^ 3 else 0) :=
              le_ite_of_prop h3 hg
            exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le hd_nn hg') h4_nn
          · have hg : (∑ z : EdgePatterns n 2, if P w1 z ∧ P w2 z then law n z else 0) ≤
                (r100Param / (n : ℝ)) ^ 4 := (hprob2_gen w1 w2).trans (by rw [hc4])
            have hg' : (∑ z : EdgePatterns n 2, if P w1 z ∧ P w2 z then law n z else 0) ≤
                (if w2 ∈ S4 then (r100Param / (n : ℝ)) ^ 4 else 0) :=
              le_ite_of_prop h4 hg
            exact le_add_of_nonneg_of_le (add_nonneg hd_nn h3_nn) hg'
    refine le_trans (Finset.sum_le_sum fun w2 _ => hpt w2) ?_
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [sum_ite_mem_univ S3 _ _, sum_ite_mem_univ S4 _ _]
    refine add_le_add (add_le_add le_rfl ?_) ?_
    · have h3c : (S3.card : ℝ) ≤ 12 * (n : ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hcardS3
      exact mul_le_mul_of_nonneg_right h3c (by simp only [r100Param]; positivity)
    · have h4c : (S4.card : ℝ) ≤ 9 * (n : ℝ) ^ 2 := by
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hcardS4
      exact mul_le_mul_of_nonneg_right h4c (by simp only [r100Param]; positivity)
  have ht_pos : (0 : ℝ) < (n : ℝ) / 1000 := by linarith
  have hcheb := chebyshev_ineq hn10 (Finset.univ : Finset (Wedge n)) P ht_pos
  have hμ_eq : (∑ w : Wedge n, ∑ z : EdgePatterns n 2, if P w z then law n z else 0) = μ := by
    simp [hprob1, μ]
  have himp : ∀ z : EdgePatterns n 2, (43 * n) / 1000 < (wedges100 z).card →
      (n : ℝ) / 1000 ≤ |((Finset.univ.filter fun w => P w z).card : ℝ) - μ| := by
    intro z hz
    have hfilt : (Finset.univ.filter fun w => P w z) = wedges100 z := by ext w; simp [P]
    rw [hfilt]
    have hgt : (43 * (n : ℝ)) / 1000 - 1 < ((wedges100 z).card : ℝ) := by
      have h2a : 43 * n < ((wedges100 z).card + 1) * 1000 := by
        have h1 : (43 * n) / 1000 + 1 ≤ (wedges100 z).card := hz
        have h2 : 43 * n < ((43 * n) / 1000 + 1) * 1000 := by omega
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right 1000 (Nat.le_succ_of_le h1))
      have h0 : ((43 * n : ℕ) : ℝ) < ((((wedges100 z).card + 1) * 1000 : ℕ) : ℝ) := Nat.cast_lt.mpr h2a
      have h' : 43 * (n : ℝ) < (((wedges100 z).card : ℝ) + 1) * 1000 := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add] at h0; norm_num at h0; linarith
      linarith
    exact le_trans (by linarith) (le_abs_self _)
  refine le_trans (prob_of_imp hn10 himp) ?_
  rw [← hμ_eq]; refine le_trans hcheb ?_; rw [hμ_eq]
  have htot := Finset.sum_le_sum fun w1 (_ : w1 ∈ Finset.univ) => hrow w1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htot
  have hinv := inv_one_sub_pow_sub_one hc_pos hc_small 9 le_rfl
  exact wedge_cheb_tail_le hn' hp1_nn hcw_le hμ_le hinv htot (Nat.cast_nonneg _)

/-! ## Subcriticality of `graphH2Base` via the exact 3-state transfer matrix -/

def pUb : ℝ := 87 / 100
def rhoUb : ℝ := 993 / 1000

def transMat : Fin 3 → Fin 3 → ℝ
  | 0, 0 => aParam
  | 0, 1 => bParam
  | 0, 2 => aParam
  | 1, 0 => aParam
  | 1, 1 => aParam + bParam
  | 1, 2 => 0
  | 2, 0 => aParam * pUb
  | 2, 1 => aParam + bParam
  | 2, 2 => 0

def transVec : Fin 3 → ℝ
  | 0 => 1000
  | 1 => 1024
  | 2 => 968

lemma transMat_mul_vec_le (i : Fin 3) :
    (∑ j : Fin 3, transMat i j * transVec j) ≤ rhoUb * transVec i := by
  fin_cases i <;>
  · simp only [Fin.sum_univ_three, transMat, transVec,
      aParam, bParam, pUb, rhoUb]
    norm_num

def edgeTypeWt : Fin 3 → ℝ
  | 0 => aParam
  | 1 => bParam
  | 2 => aParam

def edgeTypePat : Fin 3 → Pat → Prop
  | 0 => is101Pat
  | 1 => is111Pat
  | 2 => is011Pat

lemma prob_edgeTypePat {n : ℕ} (hn : 10 ≤ n) (t : Fin 3) [∀ x, Decidable (edgeTypePat t x)] :
    (∑ x : Pat, if edgeTypePat t x then pm n x else 0) = edgeTypeWt t / (n : ℝ) := by
  have hiff : ∀ (Q : Pat → Prop) [∀ x, Decidable (Q x)],
      (∀ x, edgeTypePat t x ↔ Q x) →
      (∑ x : Pat, if edgeTypePat t x then pm n x else 0) = ∑ x : Pat, if Q x then pm n x else 0 :=
    fun Q _ h => Finset.sum_congr rfl fun x _ => by
      by_cases hx : edgeTypePat t x
      · rw [if_pos hx, if_pos ((h x).mp hx)]
      · rw [if_neg hx, if_neg (fun hq => hx ((h x).mpr hq))]
  fin_cases t
  · exact (hiff is101Pat fun _ => Iff.rfl).trans (prob_is101 hn)
  · exact (hiff is111Pat fun _ => Iff.rfl).trans (prob_is111 hn)
  · exact (hiff is011Pat fun _ => Iff.rfl).trans (prob_is011 hn)

lemma isH2Pat_iff_exists_type (x : Pat) :
    isH2Pat x ↔ ∃ t : Fin 3, edgeTypePat t x := by
  have hex : (∃ t : Fin 3, edgeTypePat t x) ↔
      (is101Pat x ∨ is111Pat x ∨ is011Pat x) :=
    ⟨fun ⟨t, ht⟩ => by fin_cases t; exact Or.inl ht; exact Or.inr (Or.inl ht); exact Or.inr (Or.inr ht),
     fun h => by rcases h with h | h | h; exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩⟩
  rw [hex]; simp only [isH2Pat, is101Pat, is111Pat, is011Pat]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> simp

/-- Number of isolated `C`-before-`A` steps in a type word `t : Fin k → Fin 3`,
with previous state `st ∈ {0 (A/start), 1 (justified B/C), 2 (unjustified C)}`. -/
def nextState : Fin 3 → Fin 3 → Fin 3
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 2
  | 1, 0 => 0
  | 1, 1 => 1
  | 1, 2 => 1
  | 2, 0 => 0
  | 2, 1 => 1
  | 2, 2 => 1

def stepFactor (st t0 : Fin 3) : ℝ :=
  if t0 = 0 then (if st = 2 then aParam * pUb else aParam)
  else if t0 = 1 then bParam else aParam

lemma sum_stepFactor_mul (st : Fin 3) (f : Fin 3 → ℝ) :
    (∑ t0 : Fin 3, stepFactor st t0 * f (nextState st t0)) =
      ∑ j : Fin 3, transMat st j * f j := by
  fin_cases st <;>
    (rw [Fin.sum_univ_three, Fin.sum_univ_three]
     dsimp only [stepFactor, nextState, transMat]
     norm_num [Fin.ext_iff, aParam, bParam, pUb]; try ring)

def isoCAIndices {k : ℕ} (t : Fin k → Fin 3) : Finset (Fin k) :=
  Finset.univ.filter fun i =>
    t i = 2 ∧
    (∀ h : 0 < i.1, t ⟨i.1 - 1, by omega⟩ = 0) ∧
    (∃ h : i.1 + 1 < k, t ⟨i.1 + 1, h⟩ = 0)

def pathWeightAux : (k : ℕ) → Fin 3 → (Fin k → Fin 3) → ℝ
  | 0, _, _ => 1
  | k + 1, st, t =>
      stepFactor st (t 0) * pathWeightAux k (nextState st (t 0)) (fun i => t i.succ)

lemma sum_pathWeightAux_le : ∀ (k : ℕ) (st : Fin 3),
    (∑ t : Fin k → Fin 3, pathWeightAux k st t) ≤
      (transVec st / 968) * rhoUb ^ k
  | 0, st => by
      simp only [pathWeightAux, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, pow_zero, nsmul_eq_mul, Nat.cast_one, mul_one]
      fin_cases st <;> simp [transVec] <;> norm_num
  | k + 1, st => by
      have heq : (∑ t : Fin (k + 1) → Fin 3, pathWeightAux (k + 1) st t) =
          ∑ t0 : Fin 3, stepFactor st t0 *
            ∑ tr : Fin k → Fin 3, pathWeightAux k (nextState st t0) tr := by
        let eqv : (Fin 3 × (Fin k → Fin 3)) ≃ (Fin (k + 1) → Fin 3) :=
          Fin.consEquiv (fun _ : Fin (k + 1) => Fin 3)
        rw [← eqv.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t0 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun tr _ => by simp [eqv, pathWeightAux]
      rw [heq]
      have hstep : ∀ t0 : Fin 3,
          stepFactor st t0 * (∑ tr : Fin k → Fin 3, pathWeightAux k (nextState st t0) tr) ≤
            stepFactor st t0 * ((transVec (nextState st t0) / 968) * rhoUb ^ k) := by
        intro t0
        refine mul_le_mul_of_nonneg_left (sum_pathWeightAux_le k _) ?_
        fin_cases st <;> fin_cases t0 <;> simp [stepFactor, aParam, bParam, pUb] <;> norm_num
      refine le_trans (Finset.sum_le_sum fun t0 _ => hstep t0) ?_
      have hpull : (∑ t0 : Fin 3,
          stepFactor st t0 * ((transVec (nextState st t0) / 968) * rhoUb ^ k)) =
          ((∑ j : Fin 3, transMat st j * transVec j) / 968) * rhoUb ^ k := by
        have := sum_stepFactor_mul st (fun j => (transVec j / 968) * rhoUb ^ k)
        rw [this, Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hpull]
      calc ((∑ j : Fin 3, transMat st j * transVec j) / 968) * rhoUb ^ k
          ≤ ((rhoUb * transVec st) / 968) * rhoUb ^ k := by
            refine mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (transMat_mul_vec_le st) (by norm_num))
              (by simp only [rhoUb]; positivity)
        _ = (transVec st / 968) * rhoUb ^ (k + 1) := by rw [pow_succ]; ring

lemma pathWeight_eq_aux {k : ℕ} (t : Fin k → Fin 3) :
    (∏ i : Fin k, edgeTypeWt (t i)) * pUb ^ (isoCAIndices t).card =
      pathWeightAux k 0 t := by
  have hgen : ∀ (m : ℕ) (st : Fin 3) (u : Fin m → Fin 3),
      let extra : ℕ := if st = 2 ∧ ∃ h : 0 < m, u ⟨0, h⟩ = 0 then 1 else 0
      let cnt : ℕ := (Finset.univ.filter fun i : Fin m =>
        u i = 2 ∧
        ((i.1 = 0 ∧ st = 0) ∨ ∃ h : 0 < i.1, u ⟨i.1 - 1, by omega⟩ = 0) ∧
        (∃ h : i.1 + 1 < m, u ⟨i.1 + 1, h⟩ = 0)).card
      (∏ i : Fin m, edgeTypeWt (u i)) * pUb ^ (extra + cnt) = pathWeightAux m st u := by
    intro m
    induction m with
    | zero => intro st u; simp [pathWeightAux]
    | succ m ih =>
        intro st u extra cnt
        simp only [pathWeightAux]
        have hprod : (∏ i : Fin (m + 1), edgeTypeWt (u i)) =
            edgeTypeWt (u 0) * ∏ i : Fin m, edgeTypeWt (u i.succ) := Fin.prod_univ_succ _
        let u' : Fin m → Fin 3 := fun i => u i.succ
        let st' : Fin 3 := nextState st (u 0)
        let extra' : ℕ := if st' = 2 ∧ ∃ h : 0 < m, u' ⟨0, h⟩ = 0 then 1 else 0
        let cnt' : ℕ := (Finset.univ.filter fun i : Fin m =>
          u' i = 2 ∧
          ((i.1 = 0 ∧ st' = 0) ∨ ∃ h : 0 < i.1, u' ⟨i.1 - 1, by omega⟩ = 0) ∧
          (∃ h : i.1 + 1 < m, u' ⟨i.1 + 1, h⟩ = 0)).card
        have hcnt : cnt = extra' + cnt' := by
          let F := Finset.univ.filter fun i : Fin (m + 1) =>
            u i = 2 ∧
            ((i.1 = 0 ∧ st = 0) ∨ ∃ h : 0 < i.1, u ⟨i.1 - 1, by omega⟩ = 0) ∧
            (∃ h : i.1 + 1 < m + 1, u ⟨i.1 + 1, h⟩ = 0)
          have h0 : (0 : Fin (m + 1)) ∈ F ↔ (st' = 2 ∧ ∃ h : 0 < m, u' ⟨0, h⟩ = 0) := by
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero,
              lt_self_iff_false, IsEmpty.exists_iff, or_false, zero_add, Nat.add_lt_add_iff_right,
              st', u']
            constructor
            · rintro ⟨hu0, hst0, hm, hu1⟩
              subst hst0; rw [hu0]; exact ⟨rfl, hm, hu1⟩
            · rintro ⟨hst', hm, hu1⟩
              have : st = 0 ∧ u 0 = 2 := by
                have ha : ∃ a : Fin 3, u 0 = a := ⟨u 0, rfl⟩
                rcases ha with ⟨a, ha⟩; rw [ha] at hst' ⊢
                fin_cases st <;> fin_cases a <;> simp [nextState] at hst' ⊢
              exact ⟨this.2, this.1, hm, hu1⟩
          have hsucc : ∀ i : Fin m, i.succ ∈ F ↔
              (u' i = 2 ∧
                ((i.1 = 0 ∧ st' = 0) ∨ ∃ h : 0 < i.1, u' ⟨i.1 - 1, by omega⟩ = 0) ∧
                (∃ h : i.1 + 1 < m, u' ⟨i.1 + 1, h⟩ = 0)) := by
            intro i
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
              Nat.succ_ne_zero, false_and, false_or, Nat.add_sub_cancel,
              Nat.add_lt_add_iff_right, u']
            refine and_congr_right fun _ => and_congr ?_ ?_
            · by_cases hi0 : i.1 = 0
              · simp only [hi0, true_and, lt_self_iff_false, IsEmpty.exists_iff, or_false, st']
                constructor
                · rintro ⟨_, hu0⟩
                  have hu0' : u 0 = 0 := hu0
                  rw [hu0']; fin_cases st <;> rfl
                · intro hst'
                  refine ⟨by omega, ?_⟩
                  change u 0 = 0
                  rcases (⟨u 0, rfl⟩ : ∃ a : Fin 3, u 0 = a) with ⟨a, ha⟩; rw [ha] at hst' ⊢
                  fin_cases st <;> fin_cases a <;> simp [nextState] at hst' ⊢
              · have hip : 0 < i.1 := Nat.pos_of_ne_zero hi0
                simp only [hi0, false_and, false_or]
                have hcast : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (m + 1)) =
                    (⟨i.1 - 1, by omega⟩ : Fin m).succ := Fin.ext (by simp; omega)
                exact ⟨fun ⟨_, hu⟩ => ⟨hip, by simpa only [u', ← hcast] using hu⟩,
                       fun ⟨_, hu⟩ => ⟨Nat.zero_lt_succ i.1, by simpa only [u', hcast] using hu⟩⟩
            · constructor
              · rintro ⟨h, hh⟩; exact ⟨h, hh⟩
              · rintro ⟨h, hh⟩; exact ⟨h, hh⟩
          have hsplit : F.card = (if (0 : Fin (m + 1)) ∈ F then 1 else 0) +
              (Finset.univ.filter fun i : Fin m => i.succ ∈ F).card := by
            have : F = (if (0 : Fin (m + 1)) ∈ F then {0} else ∅) ∪
                (Finset.univ.filter fun i : Fin m => i.succ ∈ F).image Fin.succ := by
              ext j; refine Fin.cases ?_ ?_ j
              · by_cases h : (0 : Fin (m + 1)) ∈ F <;> simp [h]
              · intro i; by_cases h : (0 : Fin (m + 1)) ∈ F <;> simp [h, Fin.succ_ne_zero]
            have hd : Disjoint (if (0 : Fin (m + 1)) ∈ F then ({0} : Finset (Fin (m + 1))) else ∅)
                ((Finset.univ.filter fun i : Fin m => i.succ ∈ F).image Fin.succ) := by
              split_ifs <;> simp [Fin.succ_ne_zero]
            conv_lhs => rw [this]
            rw [Finset.card_union_of_disjoint hd,
              Finset.card_image_of_injective _ (Fin.succ_injective m)]
            split_ifs <;> simp
          change F.card = _
          rw [hsplit]
          congr 1
          · simp [extra', h0]
          · congr 1; ext i; simp [hsucc]
        have hstep : edgeTypeWt (u 0) * pUb ^ extra = stepFactor st (u 0) := by
          simp only [extra, Nat.zero_lt_succ, exists_true_left]
          have : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 := rfl
          rw [this]
          rcases (⟨u 0, rfl⟩ : ∃ a : Fin 3, u 0 = a) with ⟨a, ha⟩; rw [ha]
          fin_cases st <;> fin_cases a <;> simp [edgeTypeWt, stepFactor]
        calc (∏ i : Fin (m + 1), edgeTypeWt (u i)) * pUb ^ (extra + cnt)
            = (edgeTypeWt (u 0) * pUb ^ extra) *
                ((∏ i : Fin m, edgeTypeWt (u' i)) * pUb ^ (extra' + cnt')) := by
              rw [hprod, hcnt]; simp only [pow_add, u']; ring
          _ = stepFactor st (u 0) * pathWeightAux m st' u' := by rw [hstep, ih st' u']
  have h0 := hgen k 0 t
  dsimp only at h0
  have hne02 : (0 : Fin 3) ≠ 2 := by intro h; have := congr_arg Fin.val h; norm_num at this
  simp only [hne02, false_and, ↓reduceIte, zero_add, and_true] at h0
  rw [← h0]; congr 2; congr 1; ext i
  simp only [isoCAIndices, Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun _ => and_congr ?_ Iff.rfl
  by_cases h : i.1 = 0
  · simp [h]
  · have hp : 0 < i.1 := Nat.pos_of_ne_zero h
    simp [h, hp]

/-- A simple path of length `k` in `Fin n` starting at `v`: `p : Fin (k + 1) → Fin n` injective
with `p 0 = v`. -/
abbrev SimplePath (n k : ℕ) (v : Fin n) :=
  {p : Fin (k + 1) → Fin n // Function.Injective p ∧ p 0 = v}

def pathEdge {n k : ℕ} {v : Fin n} (p : SimplePath n k v) (i : Fin k) : Edge n :=
  mkEdge (p.1 i.castSucc) (p.1 i.succ) (p.2.1.ne (by simp [Fin.ext_iff]))

lemma pathEdge_injective {n k : ℕ} {v : Fin n} (p : SimplePath n k v) :
    Function.Injective (pathEdge p) := by
  intro i j h
  simp only [pathEdge, mkEdge_eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext (by simpa [Fin.ext_iff] using p.2.1 h1)
  · have a := p.2.1 h1; have b := p.2.1 h2
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at a b; omega

lemma card_simplePath_le (n k : ℕ) (v : Fin n) :
    Fintype.card (SimplePath n k v) ≤ n ^ k := by
  let f : SimplePath n k v → (Fin k → Fin n) := fun p i => p.1 i.succ
  have hinj : Function.Injective f := by
    intro p1 p2 h; apply Subtype.ext; funext j
    refine Fin.cases ?_ ?_ j
    · exact p1.2.2.trans p2.2.2.symm
    · intro i; exact congr_fun h i
  simpa [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective f hinj

/-- Expected number of simple paths of length `k` from `v` in `graphH2Base z`. -/
lemma prob_path_and_chord {n k : ℕ} (hn10 : 10 ≤ n) (PE : Finset (Edge n))
    (hcPE : PE.card = k) (f : Edge n) (hf : f ∉ PE)
    (hprobH2 : (∑ x : Pat, if isH2Pat x then pm n x else 0) = cParam / (n : ℝ))
    (d : ∀ z : EdgePatterns n 2,
      Decidable ((∀ e ∈ PE, isH2Pat (z e)) ∧ ∀ e ∈ ({f} : Finset (Edge n)), isH1Pat (z e))) :
    (∑ z : EdgePatterns n 2,
      @ite ℝ ((∀ e ∈ PE, isH2Pat (z e)) ∧ ∀ e ∈ ({f} : Finset (Edge n)), isH1Pat (z e))
        (d z) (law n z) 0) = (cParam / (n : ℝ)) ^ (k + 1) := by
  have hd : Disjoint PE {f} := Finset.disjoint_singleton_right.mpr hf
  have h1 := prob_two_disjoint hn10 hd (fun _ x => isH2Pat x) (fun _ x => isH1Pat x)
  rw [Finset.prod_const, Finset.prod_const, hprobH2, prob_isH1 hn10, hcPE,
    Finset.card_singleton, pow_one, ← pow_succ] at h1
  refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) h1
  cases d z with
  | isFalse h => exact (if_neg h).symm
  | isTrue h => exact (if_pos h).symm

lemma prob_simplePath_goodA {n k : ℕ} (hn10 : 10 ≤ n)
    (hc_pos : 0 ≤ cParam / (n : ℝ)) (hc_lt1 : cParam / (n : ℝ) ≤ 1)
    (hext_ub : ∀ m : ℕ, m ≤ 2 * n → 1 - (1 - cParam / (n : ℝ)) ^ m ≤ pUb)
    {v : Fin n} (p : SimplePath n k v)
    (Ext : Fin k → Finset (Edge n))
    (hExt_disj_PE : ∀ i : Fin k, Disjoint (Ext i) (Finset.univ.image (pathEdge p)))
    (hExt_card : ∀ i : Fin k, (Ext i).card ≤ 2 * n)
    (hExt_pair_disj : ∀ i j : Fin k, i.1 + 2 ≤ j.1 → Disjoint (Ext i) (Ext j))
    (t : Fin k → Fin 3) :
    (∑ z : EdgePatterns n 2,
      if (∀ i : Fin k, edgeTypePat (t i) (z (pathEdge p i))) ∧
        (∀ i ∈ isoCAIndices t, ∃ f ∈ Ext i, isH1Pat (z f))
      then law n z else 0) ≤ pathWeightAux k 0 t / (n : ℝ) ^ k := by
  let GoodA : (Fin k → Fin 3) → EdgePatterns n 2 → Prop := fun t z =>
    (∀ i : Fin k, edgeTypePat (t i) (z (pathEdge p i))) ∧
    (∀ i ∈ isoCAIndices t, ∃ f ∈ Ext i, isH1Pat (z f))
  let PE : Finset (Edge n) := Finset.univ.image (pathEdge p)
  have hprobA : ∀ t : Fin k → Fin 3,
      (∑ z : EdgePatterns n 2, if GoodA t z then law n z else 0) ≤
        (pathWeightAux k 0 t) / (n : ℝ) ^ k := by
    intro t
    let I := isoCAIndices t
    have hI_sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Ext i) (Ext j) := by
      intro i hi j hj hne
      simp only [I, isoCAIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · rcases hi.2.2 with ⟨hlt', hnx⟩
        have : j.1 ≠ i.1 + 1 := by
          intro heq
          have hjeq : j = ⟨i.1 + 1, hlt'⟩ := Fin.ext heq
          have : t j = 0 := hjeq ▸ hnx
          rw [hj.1] at this; exact absurd (congr_arg Fin.val this) (by norm_num)
        exact hExt_pair_disj i j (by omega)
      · rcases hj.2.2 with ⟨hlt', hnx⟩
        have : i.1 ≠ j.1 + 1 := by
          intro heq
          have hieq : i = ⟨j.1 + 1, hlt'⟩ := Fin.ext heq
          have : t i = 0 := hieq ▸ hnx
          rw [hi.1] at this; exact absurd (congr_arg Fin.val this) (by norm_num)
        exact (hExt_pair_disj j i (by omega)).symm
    -- Inductive peel of disjoint sets `J ⊆ I`
    have hpeel : ∀ J : Finset (Fin k), J ⊆ I →
        (∑ z : EdgePatterns n 2,
          if (∀ i : Fin k, edgeTypePat (t i) (z (pathEdge p i))) ∧
             (∀ i ∈ J, ∃ f ∈ Ext i, isH1Pat (z f)) then law n z else 0) ≤
        (∏ i : Fin k, edgeTypeWt (t i) / (n : ℝ)) * pUb ^ J.card := by
      intro J
      induction J using Finset.induction_on with
      | empty =>
          intro _
          simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true,
            Finset.card_empty, pow_zero, mul_one]
          -- Rewrite as `prob_edges` over `PE`
          let Ppe : Edge n → Pat → Prop := fun e x =>
            ∀ i : Fin k, pathEdge p i = e → edgeTypePat (t i) x
          have heq : ∀ z : EdgePatterns n 2, (∀ i : Fin k, edgeTypePat (t i) (z (pathEdge p i))) ↔
              (∀ e ∈ PE, Ppe e (z e)) := by
            intro z; constructor
            · intro h e _ i hi; exact hi ▸ h i
            · intro h i; exact h (pathEdge p i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) i rfl
          rw [prob_iff heq, prob_edges hn10 PE Ppe,
            Finset.prod_image (fun i _ j _ h => pathEdge_injective p h)]
          refine le_of_eq (Finset.prod_congr rfl fun i _ => ?_)
          have : ∀ x : Pat, Ppe (pathEdge p i) x ↔ edgeTypePat (t i) x := fun x =>
            ⟨fun h => h i rfl, fun h j hj => (pathEdge_injective p hj) ▸ h⟩
          simp_rw [this, prob_edgeTypePat hn10]
      | @insert j J hj ih =>
          intro hJI
          have hjI : j ∈ I := hJI (Finset.mem_insert_self j J)
          have hJsub : J ⊆ I := Finset.Subset.trans (Finset.subset_insert j J) hJI
          let Rest : EdgePatterns n 2 → Prop := fun z =>
            (∀ i : Fin k, edgeTypePat (t i) (z (pathEdge p i))) ∧
            (∀ i ∈ J, ∃ f ∈ Ext i, isH1Pat (z f))
          have hadd : (∑ z : EdgePatterns n 2,
              if Rest z ∧ (∃ f ∈ Ext j, isH1Pat (z f)) then law n z else 0) +
            (∑ z : EdgePatterns n 2,
              if Rest z ∧ (∀ f ∈ Ext j, ¬ isH1Pat (z f)) then law n z else 0) =
            (∑ z : EdgePatterns n 2, if Rest z then law n z else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases hr : Rest z
            · by_cases he : ∃ f ∈ Ext j, isH1Pat (z f)
              · have hne : ¬ ∀ f ∈ Ext j, ¬ isH1Pat (z f) := fun h => by rcases he with ⟨f, hf, h1⟩; exact h f hf h1
                rw [if_pos ⟨hr, he⟩, if_neg (fun h => hne h.2), if_pos hr, add_zero]
              · have hall : ∀ f ∈ Ext j, ¬ isH1Pat (z f) := fun f hf h1 => he ⟨f, hf, h1⟩
                rw [if_neg (fun h => he h.2), if_pos ⟨hr, hall⟩, if_pos hr, zero_add]
            · simp [hr]
          -- Factor `Ext j` out of the second sum since `Ext j` is disjoint from `PE ∪ J.biUnion Ext`
          let U : Finset (Edge n) := PE ∪ J.biUnion Ext
          have hdU : Disjoint U (Ext j) := by
            rw [Finset.disjoint_union_left]
            refine ⟨(hExt_disj_PE j).symm, Finset.disjoint_left.mpr fun e he1 he2 => ?_⟩
            rcases Finset.mem_biUnion.mp he1 with ⟨i, hi, hei⟩
            exact Finset.disjoint_left.mp (hI_sep i (hJsub hi) j hjI (fun h => hj (h ▸ hi))) hei he2
          have hfactor : (∑ z : EdgePatterns n 2,
              if Rest z ∧ (∀ f ∈ Ext j, ¬ isH1Pat (z f)) then law n z else 0) =
              (∑ z : EdgePatterns n 2, if Rest z then law n z else 0) *
                (1 - cParam / (n : ℝ)) ^ (Ext j).card := by
            -- Decompose `EdgePatterns n 2` over `Ext j` and `(Ext j)ᶜ`
            let indR : EdgePatterns n 2 → ℝ := fun z => if Rest z then 1 else 0
            have hdep : ∀ z1 z2 : EdgePatterns n 2,
                (∀ e ∉ Ext j, z1 e = z2 e) → indR z1 = indR z2 := by
              intro z1 z2 heq
              have hU : ∀ e ∈ U, z1 e = z2 e := fun e he =>
                heq e (Finset.disjoint_left.mp hdU he)
              have hiff : Rest z1 ↔ Rest z2 := by
                refine and_congr (forall_congr' fun i => ?_)
                  (forall_congr' fun i => imp_congr_right fun hi =>
                    exists_congr fun f => and_congr_right fun hf => ?_)
                · rw [hU _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
                · rw [hU _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hf⟩))]
              simp only [indR, hiff]
            let E1 := {e : Edge n // e ∈ Ext j}
            let E2 := {e : Edge n // e ∉ Ext j}
            let eqv : EdgePatterns n 2 ≃ (E1 → Pat) × (E2 → Pat) :=
              { toFun := fun z => (fun e => z e.1, fun e => z e.1)
                invFun := fun ⟨w1, w2⟩ e =>
                  if h : e ∈ Ext j then w1 ⟨e, h⟩ else w2 ⟨e, h⟩
                left_inv := fun z => by ext e; by_cases h : e ∈ Ext j <;> simp [h]
                right_inv := fun ⟨w1, w2⟩ => Prod.ext (funext fun ⟨e, h⟩ => by simp [h])
                  (funext fun ⟨e, h⟩ => by simp [h]) }
            have hlaw_split : ∀ w1 : E1 → Pat, ∀ w2 : E2 → Pat,
                law n (eqv.symm (w1, w2)) =
                  (∏ e : E1, pm n (w1 e)) * (∏ e : E2, pm n (w2 e)) := by
              intro w1 w2
              simp only [law, ← Finset.prod_mul_prod_compl (Ext j)]
              congr 1
              · rw [← Finset.prod_attach (Ext j)]
                exact Finset.prod_congr rfl fun x _ => by simp [eqv, x.2]
              · have hc : (∏ e ∈ (Ext j)ᶜ, pm n (eqv.symm (w1, w2) e)) =
                    ∏ x : {e // e ∈ (Ext j)ᶜ}, pm n (w2 ⟨x.1, Finset.mem_compl.mp x.2⟩) := by
                  rw [← Finset.prod_attach (Ext j)ᶜ]
                  exact Finset.prod_congr rfl fun x _ => by
                    have hne : x.1 ∉ Ext j := Finset.mem_compl.mp x.2; simp [eqv, hne]
                rw [hc]
                exact Fintype.prod_equiv
                  { toFun := fun x => ⟨x.1, Finset.mem_compl.mp x.2⟩
                    invFun := fun y => ⟨y.1, Finset.mem_compl.mpr y.2⟩
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl } _ _ (fun _ => rfl)
            have hsum1 : (∑ w1 : E1 → Pat, ∏ e : E1, pm n (w1 e)) = 1 := by
              simp [← Fintype.prod_sum, sum_pm hn10]
            have hsum1_av : (∑ w1 : E1 → Pat,
                (if ∀ e : E1, ¬ isH1Pat (w1 e) then (1 : ℝ) else 0) *
                  ∏ e : E1, pm n (w1 e)) = (1 - cParam / (n : ℝ)) ^ (Ext j).card := by
              have hpr : ∀ w1 : E1 → Pat,
                  (if ∀ e : E1, ¬ isH1Pat (w1 e) then (1 : ℝ) else 0) *
                    (∏ e : E1, pm n (w1 e)) =
                    ∏ e : E1, (if ¬ isH1Pat (w1 e) then pm n (w1 e) else 0) := by
                intro w1
                by_cases h : ∀ e : E1, ¬ isH1Pat (w1 e)
                · simp [h]
                · rw [if_neg h, zero_mul]; push Not at h; rcases h with ⟨e, he⟩
                  exact (Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he])).symm
              simp_rw [hpr]
              rw [(Fintype.prod_sum (fun (_ : E1) x => if ¬ isH1Pat x then pm n x else 0)).symm]
              simp only [prob_not_isH1 hn10, Finset.prod_const]; rw [Finset.card_univ, Fintype.card_coe]
            have hlhs : (∑ z : EdgePatterns n 2,
                if Rest z ∧ (∀ f ∈ Ext j, ¬ isH1Pat (z f)) then law n z else 0) =
                (∑ w1 : E1 → Pat, (if ∀ e : E1, ¬ isH1Pat (w1 e) then (1 : ℝ) else 0) *
                  ∏ e : E1, pm n (w1 e)) *
                (∑ w2 : E2 → Pat, indR (eqv.symm (fun _ => mkPat false false false, w2)) *
                  ∏ e : E2, pm n (w2 e)) := by
              rw [← eqv.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
              refine Finset.sum_congr rfl fun w1 _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w2 _ => ?_
              have hd := hdep (eqv.symm (w1, w2))
                (eqv.symm (fun _ => mkPat false false false, w2))
                (fun e he => by simp [eqv, he])
              have hav : (∀ f ∈ Ext j, ¬ isH1Pat (eqv.symm (w1, w2) f)) ↔
                  (∀ e : E1, ¬ isH1Pat (w1 e)) :=
                ⟨fun h ⟨e, he⟩ => by simpa [eqv, he] using h e he,
                 fun h e he => by simpa [eqv, he] using h ⟨e, he⟩⟩
              rw [hlaw_split]
              by_cases hr : Rest (eqv.symm (w1, w2)) <;> by_cases ha : ∀ e : E1, ¬ isH1Pat (w1 e)
              · rw [if_pos ⟨hr, hav.mpr ha⟩, if_pos ha, ← hd]; simp [indR, hr]
              · rw [if_neg (fun h => ha (hav.mp h.2)), if_neg ha]; ring
              · rw [if_neg (fun h => hr h.1), ← hd]; simp [indR, hr]
              · rw [if_neg (fun h => hr h.1), if_neg ha]; ring
            have hrhs : (∑ z : EdgePatterns n 2, if Rest z then law n z else 0) =
                ∑ w2 : E2 → Pat, indR (eqv.symm (fun _ => mkPat false false false, w2)) *
                  ∏ e : E2, pm n (w2 e) := by
              rw [← one_mul (∑ w2 : E2 → Pat, _), ← hsum1, ← eqv.symm.sum_comp,
                Fintype.sum_prod_type, Finset.sum_mul]
              refine Finset.sum_congr rfl fun w1 _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w2 _ => ?_
              have hd := hdep (eqv.symm (w1, w2))
                (eqv.symm (fun _ => mkPat false false false, w2))
                (fun e he => by simp [eqv, he])
              rw [hlaw_split, ← hd]; simp only [indR]; split_ifs <;> ring
            rw [hlhs, hsum1_av, hrhs, mul_comm]
          have hconv : ∀ z : EdgePatterns n 2,
              ((∀ i : Fin k, edgeTypePat (t i) (z (pathEdge p i))) ∧
               (∀ i ∈ insert j J, ∃ f ∈ Ext i, isH1Pat (z f))) ↔
              (Rest z ∧ (∃ f ∈ Ext j, isH1Pat (z f))) := by
            intro z; simp only [Finset.forall_mem_insert, Rest]; tauto
          rw [prob_iff hconv]
          have hEq : (∑ z : EdgePatterns n 2,
              if Rest z ∧ (∃ f ∈ Ext j, isH1Pat (z f)) then law n z else 0) =
              (∑ z : EdgePatterns n 2, if Rest z then law n z else 0) *
                (1 - (1 - cParam / (n : ℝ)) ^ (Ext j).card) := by
            linarith [hadd, hfactor]
          rw [hEq, Finset.card_insert_of_notMem hj, pow_succ, ← mul_assoc]
          have hR_nn : 0 ≤ ∑ z : EdgePatterns n 2, if Rest z then law n z else 0 :=
            Finset.sum_nonneg fun z _ => by split_ifs; exact law_nonneg hn10 z; exact le_rfl
          have h1nn : 0 ≤ 1 - (1 - cParam / (n : ℝ)) ^ (Ext j).card := by
            have : (1 - cParam / (n : ℝ)) ^ (Ext j).card ≤ 1 :=
              pow_le_one₀ (by linarith) (by linarith)
            linarith
          exact mul_le_mul (ih hJsub) (hext_ub _ (hExt_card j)) h1nn
            (mul_nonneg (Finset.prod_nonneg fun i _ => by
              have hwt : ∀ a : Fin 3, 0 ≤ edgeTypeWt a := fun a => by
                match a with
                | ⟨0, _⟩ => norm_num [edgeTypeWt, aParam]
                | ⟨1, _⟩ => norm_num [edgeTypeWt, bParam]
                | ⟨2, _⟩ => norm_num [edgeTypeWt, aParam]
              exact div_nonneg (hwt (t i)) (Nat.cast_nonneg n))
              (by simp only [pUb]; positivity))
    refine le_trans (hpeel I Finset.Subset.rfl) (le_of_eq ?_)
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      div_mul_eq_mul_div, pathWeight_eq_aux]
  exact hprobA t

lemma expect_simplePath_le {n k : ℕ} (hk : 1 ≤ k) (hn1 : 10000 ≤ n)
    (hn2 : 1000 * (k + 1) ≤ n) (v : Fin n) :
    (∑ z : EdgePatterns n 2,
      ((Finset.univ.filter fun p : SimplePath n k v =>
        ∀ i : Fin k, pathEdge p i ∈ graphH2Base z).card : ℝ) * law n z) ≤
      (2 : ℝ) * rhoUb ^ k + ((k + 1 : ℝ) ^ 2 * cParam ^ (k + 1)) / (n : ℝ) := by
  have hn10 : 10 ≤ n := by omega
  have hn' : (10000 : ℝ) ≤ (n : ℝ) := by simpa using (Nat.cast_le (α := ℝ)).mpr hn1
  have hnk' : 1000 * ((k : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hc_pos : 0 ≤ cParam / (n : ℝ) := by simp [cParam]; positivity
  have hc_lt1 : cParam / (n : ℝ) ≤ 1 := by
    refine le_trans (div_le_div_of_nonneg_left (by simp only [cParam]; norm_num) (by norm_num) hn') ?_
    simp only [cParam]; norm_num
  -- Bound `1 - (1 - c/n)^{2*(n - k - 1)} ≤ pUb = 87/100`
  have hext_ub : ∀ m : ℕ, m ≤ 2 * n → 1 - (1 - cParam / (n : ℝ)) ^ m ≤ pUb := by
    intro m hm
    have h1 := one_sub_pow_ge_exp hc_pos (by
      refine le_trans (div_le_div_of_nonneg_left (by simp only [cParam]; norm_num) (by norm_num) hn') ?_
      simp only [cParam]; norm_num) m
    have hm' : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hm
    have hexp : -2 * cParam - (1 / 1000 : ℝ) ≤
        -(m : ℝ) * (cParam / (n : ℝ)) - 2 * (m : ℝ) * (cParam / (n : ℝ)) ^ 2 := by
      have ht1 : (m : ℝ) * (cParam / (n : ℝ)) ≤ 2 * cParam := by
        calc (m : ℝ) * (cParam / (n : ℝ))
            ≤ (2 * (n : ℝ)) * (cParam / (n : ℝ)) := mul_le_mul_of_nonneg_right hm' hc_pos
          _ = 2 * cParam := by field_simp
      have ht2 : 2 * (m : ℝ) * (cParam / (n : ℝ)) ^ 2 ≤ 1 / 1000 := by
        calc 2 * (m : ℝ) * (cParam / (n : ℝ)) ^ 2
            ≤ 2 * (2 * (n : ℝ)) * (cParam / (n : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' (by norm_num)) (sq_nonneg _)
          _ = 4 * cParam ^ 2 / (n : ℝ) := by field_simp; try ring
          _ ≤ 4 * cParam ^ 2 / 10000 :=
              div_le_div_of_nonneg_left (by simp only [cParam]; norm_num) (by norm_num) hn'
          _ ≤ 1 / 1000 := by simp only [cParam]; norm_num
      linarith
    have h2 : Real.exp (-2 * cParam) * Real.exp (-(1 / 1000 : ℝ)) ≤
        (1 - cParam / (n : ℝ)) ^ m := by
      rw [← Real.exp_add]; exact le_trans (Real.exp_le_exp.mpr hexp) h1
    have h3 : (999 : ℝ) / 1000 ≤ Real.exp (-(1 / 1000 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 1000 : ℝ))]
    have h4 := mul_le_mul exp_neg_two_c_ge h3 (by norm_num) (by positivity)
    simp only [pUb]; linarith
  -- Bound the probability for a single fixed simple path `p`
  have hsingle : ∀ p : SimplePath n k v,
      (∑ z : EdgePatterns n 2, if ∀ i : Fin k, pathEdge p i ∈ graphH2Base z then law n z else 0) ≤
        ((2 : ℝ) * rhoUb ^ k + ((k + 1 : ℝ) ^ 2 * cParam ^ (k + 1)) / (n : ℝ)) / (n : ℝ) ^ k := by
    intro p
    let PE : Finset (Edge n) := Finset.univ.image (pathEdge p)
    let PV : Finset (Fin n) := Finset.univ.image p.1
    let Chords : Finset (Edge n) :=
      (Finset.univ.filter fun f : Edge n => f.1.1 ∈ PV ∧ f.1.2 ∈ PV) \ PE
    have hChords_card : (Chords.card : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
      have hinj : Chords.card ≤ (PV ×ˢ PV).card := by
        refine le_trans (Finset.card_le_card (s := Chords)
          (t := (Finset.univ : Finset (Edge n)).filter fun f => (f.1.1, f.1.2) ∈ PV ×ˢ PV)
          fun f hf => ?_) ?_
        · have := (Finset.mem_sdiff.mp hf).1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at this ⊢
          exact this
        · have : ((Finset.univ : Finset (Edge n)).filter fun f => (f.1.1, f.1.2) ∈ PV ×ˢ PV).card =
              (((Finset.univ : Finset (Edge n)).filter fun f =>
                (f.1.1, f.1.2) ∈ PV ×ˢ PV).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
          rw [this]
          exact Finset.card_le_card fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨f, hf, rfl⟩
            exact (Finset.mem_filter.mp hf).2
      have hcPV : PV.card = k + 1 := by
        rw [Finset.card_image_of_injective _ p.2.1, Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_product, hcPV, ← sq] at hinj
      exact_mod_cast hinj
    -- For each `i : Fin k`, define external edges from `{p i, p (i+1)}` to `Fin n \ PV`
    let Ext : Fin k → Finset (Edge n) := fun i =>
      Finset.univ.filter fun f : Edge n =>
        (inc f (p.1 i.castSucc) ∨ inc f (p.1 i.succ)) ∧ ¬ (f.1.1 ∈ PV ∧ f.1.2 ∈ PV)
    have hExt_disj_PE : ∀ i : Fin k, Disjoint (Ext i) PE := by
      intro i; rw [Finset.disjoint_left]; intro f hf hpe
      rcases Finset.mem_image.mp hpe with ⟨j, _, rfl⟩
      apply (Finset.mem_filter.mp hf).2.2
      simp only [pathEdge, mkEdge, PV, Finset.mem_image, Finset.mem_univ, true_and]
      rcases le_total (p.1 j.castSucc) (p.1 j.succ) with h | h
      · simp only [min_eq_left h, max_eq_right h]; exact ⟨⟨j.castSucc, rfl⟩, ⟨j.succ, rfl⟩⟩
      · simp only [min_eq_right h, max_eq_left h]; exact ⟨⟨j.succ, rfl⟩, ⟨j.castSucc, rfl⟩⟩
    have hExt_card : ∀ i : Fin k, (Ext i).card ≤ 2 * n := by
      intro i
      refine le_trans (Finset.card_le_card (s := Ext i)
        (t := (Finset.univ.filter fun f => inc f (p.1 i.castSucc)) ∪
              (Finset.univ.filter fun f => inc f (p.1 i.succ)))
        fun f hf => by simp only [Ext, Finset.mem_filter, Finset.mem_union] at hf ⊢; tauto) ?_
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [card_inc_vertex, card_inc_vertex]; omega
    have hExt_pair_disj : ∀ i j : Fin k, i.1 + 2 ≤ j.1 → Disjoint (Ext i) (Ext j) := by
      intro i j hij; rw [Finset.disjoint_left]; intro f hfi hfj
      simp only [Ext, Finset.mem_filter, Finset.mem_univ, true_and] at hfi hfj
      apply hfi.2
      have hvi : ∃ u ∈ PV, inc f u ∧ (u = p.1 i.castSucc ∨ u = p.1 i.succ) := by
        rcases hfi.1 with h | h
        · exact ⟨p.1 i.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ _), h, Or.inl rfl⟩
        · exact ⟨p.1 i.succ, Finset.mem_image_of_mem _ (Finset.mem_univ _), h, Or.inr rfl⟩
      have hvj : ∃ w ∈ PV, inc f w ∧ (w = p.1 j.castSucc ∨ w = p.1 j.succ) := by
        rcases hfj.1 with h | h
        · exact ⟨p.1 j.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ _), h, Or.inl rfl⟩
        · exact ⟨p.1 j.succ, Finset.mem_image_of_mem _ (Finset.mem_univ _), h, Or.inr rfl⟩
      rcases hvi with ⟨u, huPV, hfu, hui⟩
      rcases hvj with ⟨w, hwPV, hfw, hwj⟩
      have hne : u ≠ w := by
        intro heq; rw [heq] at hui
        rcases hui with h1 | h1 <;> rcases hwj with h2 | h2 <;>
          have := p.2.1 (h1.symm.trans h2) <;> simp [Fin.ext_iff] at this <;> omega
      rcases hfu with rfl | rfl <;> rcases hfw with rfl | rfl
      · exact absurd rfl hne
      · exact ⟨huPV, hwPV⟩
      · exact ⟨hwPV, huPV⟩
      · exact absurd rfl hne
    -- Split path event into: (exists t, typed ∧ ∀ i ∈ isoCAIndices t, ∃ f ∈ Ext i, H1) OR (H2 path ∧ ∃ f ∈ Chords, H1)
    let GoodA (t : Fin k → Fin 3) (z : EdgePatterns n 2) : Prop :=
      (∀ i : Fin k, edgeTypePat (t i) (z (pathEdge p i))) ∧
      (∀ i ∈ isoCAIndices t, ∃ f ∈ Ext i, isH1Pat (z f))
    let ChordEv (z : EdgePatterns n 2) : Prop :=
      (∀ i : Fin k, isH2Pat (z (pathEdge p i))) ∧ (∃ f ∈ Chords, isH1Pat (z f))
    have hdecomp : ∀ z : EdgePatterns n 2,
        (∀ i : Fin k, pathEdge p i ∈ graphH2Base z) →
          (∃ t ∈ (Finset.univ : Finset (Fin k → Fin 3)), GoodA t z) ∨ ChordEv z := by
      intro z hz
      have hh2 : ∀ i : Fin k, isH2Pat (z (pathEdge p i)) := fun i =>
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hz i)).1).2
      by_cases hch : ∃ f ∈ Chords, isH1Pat (z f)
      · exact Or.inr ⟨hh2, hch⟩
      · left
        have hex : ∀ i : Fin k, ∃ ti : Fin 3, edgeTypePat ti (z (pathEdge p i)) :=
          fun i => (isH2Pat_iff_exists_type _).mp (hh2 i)
        choose t ht using hex
        refine ⟨t, Finset.mem_univ _, ht, fun i hi => ?_⟩
        simp only [isoCAIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases hi with ⟨hti, hprev, hnext_lt, hnext⟩
        have hnotiso : pathEdge p i ∉ edges011Iso z := (Finset.mem_sdiff.mp (hz i)).2
        have h011 : is011Pat (z (pathEdge p i)) := by have := ht i; rwa [hti] at this
        simp only [edges011Iso, Finset.mem_filter, Finset.mem_univ, true_and, h011,
          not_forall] at hnotiso
        rcases hnotiso with ⟨f, hfH1, hfinc, hfne⟩
        have hfH1' : isH1Pat (z f) := (Finset.mem_filter.mp hfH1).2
        have hfinc' : inc f (p.1 i.castSucc) ∨ inc f (p.1 i.succ) := by
          have : (pathEdge p i).1.1 = p.1 i.castSucc ∧ (pathEdge p i).1.2 = p.1 i.succ ∨
              (pathEdge p i).1.1 = p.1 i.succ ∧ (pathEdge p i).1.2 = p.1 i.castSucc := by
            simp only [pathEdge, mkEdge]
            rcases le_total (p.1 i.castSucc) (p.1 i.succ) with h | h
            · exact Or.inl ⟨min_eq_left h, max_eq_right h⟩
            · exact Or.inr ⟨min_eq_right h, max_eq_left h⟩
          rcases this with ⟨a, b⟩ | ⟨a, b⟩
          · rwa [a, b] at hfinc
          · rw [a, b, or_comm] at hfinc; exact hfinc
        refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfinc', fun hboth => ?_⟩, hfH1'⟩
        by_cases hfPE : f ∈ PE
        · rcases Finset.mem_image.mp hfPE with ⟨j, _, rfl⟩
          have hjne : j ≠ i := fun h => hfne (h ▸ rfl)
          -- `pathEdge p j` shares a vertex with `pathEdge p i`, so `j = i - 1` or `j = i + 1`
          have hshare : j.1 + 1 = i.1 ∨ j.1 = i.1 + 1 := by
            have hjv : j.1 ≠ i.1 := Fin.val_ne_of_ne hjne
            simp only [pathEdge, inc_mkEdge] at hfinc'
            rcases hfinc' with (h | h) | (h | h)
            · have := congr_arg Fin.val (p.2.1 h); dsimp at this; omega
            · have := congr_arg Fin.val (p.2.1 h); dsimp at this; omega
            · have := congr_arg Fin.val (p.2.1 h); dsimp at this; omega
            · have := congr_arg Fin.val (p.2.1 h); dsimp at this; omega
          have hnotH101 : ∀ x : Pat, is101Pat x → ¬ isH1Pat x :=
            fun _ hx hh => Bool.false_ne_true (hx.2.1.symm.trans hh.1)
          rcases hshare with hpr | hnx
          · have hpos : 0 < i.1 := by omega
            have hjeq : j = ⟨i.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have htj : t j = 0 := hjeq ▸ hprev hpos
            have h101 : is101Pat (z (pathEdge p j)) := by have := ht j; rwa [htj] at this
            exact hnotH101 _ h101 hfH1'
          · have hjeq : j = ⟨i.1 + 1, hnext_lt⟩ := Fin.ext hnx
            have htj : t j = 0 := hjeq ▸ hnext
            have h101 : is101Pat (z (pathEdge p j)) := by have := ht j; rwa [htj] at this
            exact hnotH101 _ h101 hfH1'
        · exact hch ⟨f, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth⟩,
            hfPE⟩, hfH1'⟩
    -- Bound probability of `GoodA t` by factoring disjoint `PE` and `{Ext i | i ∈ isoCAIndices t}`
    have hprobA : ∀ t : Fin k → Fin 3,
        (∑ z : EdgePatterns n 2, if GoodA t z then law n z else 0) ≤
          pathWeightAux k 0 t / (n : ℝ) ^ k :=
      fun t => prob_simplePath_goodA hn10 hc_pos hc_lt1 hext_ub p Ext
        hExt_disj_PE hExt_card hExt_pair_disj t
    -- Bound probability of `ChordEv`
    have hprobC : (∑ z : EdgePatterns n 2, if ChordEv z then law n z else 0) ≤
        ((k + 1 : ℝ) ^ 2 * cParam ^ (k + 1)) / (n : ℝ) ^ (k + 1) := by
      have himp : ∀ z, ChordEv z →
          ∃ f ∈ Chords, (∀ e ∈ PE, isH2Pat (z e)) ∧ (∀ e ∈ ({f} : Finset (Edge n)), isH1Pat (z e)) := by
        rintro z ⟨h1, f, hf, hfH⟩
        refine ⟨f, hf, fun e he => ?_, by simp [hfH]⟩
        rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩; exact h1 i
      refine le_trans (prob_of_imp hn10 himp) (le_trans (prob_exists_le hn10 Chords _) ?_)
      have hprobH2 : (∑ x : Pat, if isH2Pat x then pm n x else 0) = cParam / (n : ℝ) := by
        rw [sum_pat_filter]
        simp only [Fintype.sum_bool, isH2Pat, pm_eq hn10, mkPat, patCount, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, lam, sParam, cParam]
        norm_num; ring
      have hcPE : PE.card = k := by
        rw [Finset.card_image_of_injective _ (pathEdge_injective p), Finset.card_univ,
          Fintype.card_fin]
      refine le_trans (Finset.sum_le_sum fun f hf =>
        le_of_eq (prob_path_and_chord hn10 PE hcPE f (Finset.mem_sdiff.mp hf).2 hprobH2 _)) ?_
      rw [Finset.sum_const, nsmul_eq_mul, div_pow, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hChords_card
          (by simp only [cParam]; positivity)) (by positivity)
    -- Combine `GoodA` and `ChordEv`
    refine le_trans (prob_of_imp hn10 hdecomp) (le_trans (prob_or_le hn10 _ _) ?_)
    rw [add_div]
    refine add_le_add ?_ ?_
    · refine le_trans (prob_exists_le hn10 Finset.univ GoodA) ?_
      refine le_trans (Finset.sum_le_sum fun t _ => hprobA t) ?_
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine le_trans (sum_pathWeightAux_le k 0) ?_
      refine mul_le_mul_of_nonneg_right ?_ (by simp only [rhoUb]; positivity)
      simp [transVec]; norm_num
    · rwa [div_div, ← pow_succ']
  -- Sum `hsingle` over all `SimplePath n k v` (`≤ n ^ k`)
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  have hrew : ∀ p : SimplePath n k v,
      (∑ z : EdgePatterns n 2,
        (if ∀ i : Fin k, pathEdge p i ∈ graphH2Base z then (1 : ℝ) else 0) * law n z) =
      (∑ z : EdgePatterns n 2,
        if ∀ i : Fin k, pathEdge p i ∈ graphH2Base z then law n z else 0) :=
    fun p => Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
  simp_rw [hrew]
  refine le_trans (Finset.sum_le_sum fun p _ => hsingle p) ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcp : (Fintype.card (SimplePath n k v) : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast card_simplePath_le n k v
  calc (Fintype.card (SimplePath n k v) : ℝ) *
        (((2 : ℝ) * rhoUb ^ k + ((k + 1 : ℝ) ^ 2 * cParam ^ (k + 1)) / (n : ℝ)) / (n : ℝ) ^ k)
      ≤ (n : ℝ) ^ k *
        (((2 : ℝ) * rhoUb ^ k + ((k + 1 : ℝ) ^ 2 * cParam ^ (k + 1)) / (n : ℝ)) / (n : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_right hcp (by simp [rhoUb, cParam]; positivity)
    _ = (2 : ℝ) * rhoUb ^ k + ((k + 1 : ℝ) ^ 2 * cParam ^ (k + 1)) / (n : ℝ) :=
        mul_div_cancel₀ _ (by positivity)

/-- Every vertex reachable from `v` in `H` is reached by a simple path of some length `k`. -/
lemma exists_simplePath_of_reachable {n : ℕ} (H : Finset (Edge n)) (v w : Fin n)
    (h : Relation.ReflTransGen (hAdj H) v w) :
    ∃ (k : ℕ) (p : SimplePath n k v), p.1 (Fin.last k) = w ∧
      ∀ i : Fin k, pathEdge p i ∈ H := by
  -- Extract a nodup list of vertices from `v` to `w`
  have hlist : ∃ l : List (Fin n), l.Nodup ∧
      ∃ hne : l ≠ [], l.head hne = v ∧ l.getLast hne = w ∧
        l.IsChain (hAdj H) := by
    induction h with
    | refl =>
        exact ⟨[v], List.nodup_singleton v, List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton _⟩
    | @tail b c _ hbc ih =>
        rcases ih with ⟨l, hnd, hne, hhead, hlast, hch⟩
        by_cases hmem : c ∈ l
        · -- Truncate `l` at `c`
          rcases List.append_of_mem hmem with ⟨l1, l2, rfl⟩
          let l' := l1 ++ [c]
          have hsub : List.Sublist l' (l1 ++ c :: l2) := by
            simp only [l']; exact List.Sublist.append_left (List.Sublist.cons_cons c (List.nil_sublist l2)) l1
          have hne' : l' ≠ [] := List.append_ne_nil_of_right_ne_nil l1 (List.cons_ne_nil c [])
          refine ⟨l', hnd.sublist hsub, hne', ?_, List.getLast_concat, ?_⟩
          · rcases l1 with _ | ⟨x, xs⟩
            · simp [l'] at hhead ⊢; exact hhead
            · simp [l'] at hhead ⊢; exact hhead
          · have hch1 : (l1 ++ [c] ++ l2).IsChain (hAdj H) := by simpa using hch
            exact hch1.left_of_append
        · let l' := l ++ [c]
          have hne' : l' ≠ [] := List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil c [])
          refine ⟨l', ?_, hne', ?_, List.getLast_concat, ?_⟩
          · rw [List.nodup_append]
            exact ⟨hnd, List.nodup_singleton c, fun x hx y hy hxy =>
              hmem ((List.mem_singleton.mp hy ▸ hxy) ▸ hx)⟩
          · simpa [l', List.head_append_of_ne_nil hne] using hhead
          · apply List.IsChain.append hch (List.isChain_singleton c)
            intro x hx y hy
            have hx' : x = b := by
              rw [← hlast]; exact (Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hx)).symm
            have hy' : y = c := (Option.some.inj hy).symm
            rw [hx', hy']; exact hbc
  rcases hlist with ⟨l, hnd, hne, hhead, hlast, hch⟩
  have hlen : 1 ≤ l.length := List.length_pos_of_ne_nil hne
  let k := l.length - 1
  have hk : k + 1 = l.length := by omega
  let pfun : Fin (k + 1) → Fin n := fun i => l[i.1]'(by omega)
  have hinj : Function.Injective pfun := by
    intro i j hij
    have hget := List.nodup_iff_getElem?_ne_getElem?.mp hnd
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hi' : l[i.1]? = some (pfun i) := List.getElem?_eq_getElem (by omega)
      have hj' : l[j.1]? = some (pfun j) := List.getElem?_eq_getElem (by omega)
      exact hget i.1 j.1 hlt (by omega) (hi'.trans (hij ▸ hj'.symm))
    · have hi' : l[i.1]? = some (pfun i) := List.getElem?_eq_getElem (by omega)
      have hj' : l[j.1]? = some (pfun j) := List.getElem?_eq_getElem (by omega)
      exact hget j.1 i.1 hgt (by omega) (hj'.trans (hij.symm ▸ hi'.symm))
  have hp0 : pfun 0 = v := by
    rw [← hhead, List.head_eq_getElem_zero]; rfl
  refine ⟨k, ⟨pfun, hinj, hp0⟩, ?_, fun i => ?_⟩
  · rw [← hlast, List.getLast_eq_getElem]; simp [pfun, Fin.last, k]
  · have hadj : hAdj H (l[i.1]'(by omega)) (l[i.1 + 1]'(by omega)) :=
      List.IsChain.getElem hch i.1 (by omega)
    rcases hadj with ⟨_, hm⟩
    exact hm

lemma not_isSmallComp_indicator_le {n R T : ℕ} (_ : 1 ≤ R) (hT : 1 ≤ T)
    (H : Finset (Edge n)) (v : Fin n) :
    (if ¬ IsSmallComp H T v then (1 : ℝ) else 0) ≤
      ((Finset.univ.filter fun p : SimplePath n R v =>
          ∀ i : Fin R, pathEdge p i ∈ H).card : ℝ) +
      (1 / (T : ℝ)) * ∑ k ∈ Finset.Ico 1 R,
        ((Finset.univ.filter fun p : SimplePath n k v =>
            ∀ i : Fin k, pathEdge p i ∈ H).card : ℝ) := by
  by_cases hsm : IsSmallComp H T v
  · rw [if_neg (not_not.mpr hsm)]
    exact add_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
  · rw [if_pos hsm]
    simp only [IsSmallComp, not_le] at hsm
    by_cases hlong : ∃ p : SimplePath n R v, ∀ i : Fin R, pathEdge p i ∈ H
    · rcases hlong with ⟨p, hp⟩
      have h1 : 1 ≤ (Finset.univ.filter fun q : SimplePath n R v =>
          ∀ i : Fin R, pathEdge q i ∈ H).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
      have h1' : (1 : ℝ) ≤ ((Finset.univ.filter fun q : SimplePath n R v =>
          ∀ i : Fin R, pathEdge q i ∈ H).card : ℝ) := by exact_mod_cast h1
      have hnn : 0 ≤ (1 / (T : ℝ)) * ∑ k ∈ Finset.Ico 1 R,
          ((Finset.univ.filter fun q : SimplePath n k v =>
            ∀ i : Fin k, pathEdge q i ∈ H).card : ℝ) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      linarith
    · push Not at hlong
      -- Every `w ∈ (compOf H v).erase v` gives a simple path of length `k ∈ Ico 1 R` ending at `w`
      let S := (compOf H v).erase v
      have hScard : T ≤ S.card := by
        have hv : v ∈ compOf H v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
        rw [Finset.card_erase_of_mem hv]; omega
      let PathSet (k : ℕ) := Finset.univ.filter fun q : SimplePath n k v =>
        ∀ i : Fin k, pathEdge q i ∈ H
      let endMap : (Σ k : ℕ, SimplePath n k v) → Fin n := fun ⟨k, q⟩ => q.1 (Fin.last k)
      let AllPaths : Finset (Σ k : ℕ, SimplePath n k v) :=
        (Finset.Ico 1 R).sigma PathSet
      have hsub : S ⊆ AllPaths.image endMap := by
        intro w hw
        rcases Finset.mem_erase.mp hw with ⟨hwne, hwC⟩
        rcases exists_simplePath_of_reachable H v w (Finset.mem_filter.mp hwC).2 with
          ⟨k, p, hpend, hpH⟩
        have hkpos : 1 ≤ k := by
          rcases k with _ | k'
          · exfalso; apply hwne; rw [← hpend]; exact p.2.2
          · omega
        have hklt : k < R := by
          by_contra hge
          have hRk : R ≤ k := by omega
          let p' : SimplePath n R v :=
            ⟨fun i => p.1 ⟨i.1, by omega⟩,
             fun i j hij => Fin.ext (by simpa [Fin.ext_iff] using p.2.1 hij),
             p.2.2⟩
          obtain ⟨i, hi⟩ := hlong p'
          exact hi (hpH ⟨i.1, by omega⟩)
        refine Finset.mem_image.mpr ⟨⟨k, p⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_Ico.mpr ⟨hkpos, hklt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpH⟩⟩,
          hpend⟩
      have hcard_le : T ≤ ∑ k ∈ Finset.Ico 1 R, (PathSet k).card := by
        have := le_trans hScard (le_trans (Finset.card_le_card hsub) Finset.card_image_le)
        simpa [AllPaths, Finset.card_sigma] using this
      have hcard_le' : (T : ℝ) ≤ ∑ k ∈ Finset.Ico 1 R, ((PathSet k).card : ℝ) := by
        exact_mod_cast hcard_le
      have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
      have h1 : (1 : ℝ) ≤ (1 / (T : ℝ)) * ∑ k ∈ Finset.Ico 1 R, ((PathSet k).card : ℝ) := by
        rw [one_div, inv_mul_eq_div, one_le_div hTpos]; exact hcard_le'
      have h0 : (0 : ℝ) ≤ ((PathSet R).card : ℝ) := Nat.cast_nonneg _
      linarith

/-- Existence of `T ≥ 1` and `N0` such that `P(¬ GoodEps ε0 T z) ≤ 1 / 4` for all `n ≥ N0`. -/
lemma exists_T_prob_not_good_le {ε0 : ℝ} (hε0 : 0 < ε0) :
    ∃ T N0 : ℕ, 1 ≤ T ∧ 1000 ≤ N0 ∧
      ∀ n : ℕ, N0 ≤ n →
        (∑ z : EdgePatterns n 2, if ¬ GoodEps ε0 T z then law n z else 0) ≤ 1 / 4 := by
  -- Choose `R ≥ 1` with `2 * rhoUb ^ R ≤ ε0 / 256`
  have hrho0 : 0 ≤ rhoUb := by simp [rhoUb]; norm_num
  have hrho1 : rhoUb < 1 := by simp [rhoUb]; norm_num
  have htend : Tendsto (fun R : ℕ => (2 : ℝ) * rhoUb ^ R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrho0 hrho1).const_mul (2 : ℝ)
  obtain ⟨R0, hR0⟩ := (tendsto_atTop_nhds.mp htend) (Set.Iio (ε0 / 256))
    (by simp [hε0]) isOpen_Iio
  let R : ℕ := max 1 R0
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_small : (2 : ℝ) * rhoUb ^ R ≤ ε0 / 256 :=
    le_of_lt (hR0 R (le_max_right _ _))
  -- Geometric sum bound: `∑_{k ∈ Ico 1 R} 2 * rhoUb ^ k ≤ 2 / (1 - rhoUb) = 2000 / 7 ≤ 300`
  have hgeom : (∑ k ∈ Finset.Ico 1 R, (2 : ℝ) * rhoUb ^ k) ≤ 300 := by
    have hsub : (∑ k ∈ Finset.Ico 1 R, (2 : ℝ) * rhoUb ^ k) ≤
        2 * ∑ k ∈ Finset.range R, rhoUb ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
        (fun _ _ _ => by positivity)
    rw [geom_sum_eq hrho1.ne] at hsub
    have hpow_nn : 0 ≤ rhoUb ^ R := pow_nonneg hrho0 R
    have : (rhoUb ^ R - 1) / (rhoUb - 1) = (1 - rhoUb ^ R) / (1 - rhoUb) := by rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [this] at hsub
    have hle : (1 - rhoUb ^ R) / (1 - rhoUb) ≤ 1 / (1 - rhoUb) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hval : 2 * (1 / (1 - rhoUb)) ≤ 300 := by simp [rhoUb]; norm_num
    linarith
  -- Choose `T ≥ 1` with `300 / T ≤ ε0 / 256`
  let T : ℕ := ⌈(300 * 256 : ℝ) / ε0⌉₊ + 1
  have hT1 : 1 ≤ T := by omega
  have hT_small : (300 : ℝ) / (T : ℝ) ≤ ε0 / 256 := by
    have hTge : (300 * 256 : ℝ) / ε0 ≤ (T : ℝ) := by
      have := Nat.le_ceil ((300 * 256 : ℝ) / ε0)
      have h1 : (⌈(300 * 256 : ℝ) / ε0⌉₊ : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
      linarith
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hε0] at hTge
    linarith
  -- Choose `N0` so error terms `(R+1)^2 * cParam^(R+1) / n` are `≤ ε0 / 256` and Chebyshev applies
  let errConst : ℝ := ((R : ℝ) + 1) * (((R : ℝ) + 1) ^ 2 * cParam ^ (R + 1))
  let N0 : ℕ := max 1300000000 (max (1000 * (R + 1)) (⌈errConst * 256 / ε0⌉₊ + 1))
  refine ⟨T, N0, hT1, by omega, fun n hn => ?_⟩
  have hn1G : 1300000000 ≤ n := le_trans (le_max_left _ _) hn
  have hn10 : 10 ≤ n := by omega
  have hnR : 1000 * (R + 1) ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnErr : errConst * 256 / ε0 ≤ (n : ℝ) := by
    have h1 : ⌈errConst * 256 / ε0⌉₊ + 1 ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have h2 : (⌈errConst * 256 / ε0⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : ⌈_⌉₊ ≤ n)
    exact le_trans (Nat.le_ceil _) h2
  have herr_small : errConst / (n : ℝ) ≤ ε0 / 256 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hε0] at hnErr
    nlinarith
  -- Bound the 7th bad event by `1 / 16` via Markov
  have hbad7 : (∑ z : EdgePatterns n 2,
      if (ε0 / 4) * (n : ℝ) <
        ((Finset.univ.filter fun v : Fin n => ¬ IsSmallComp (graphH2Base z) T v).card : ℝ)
      then law n z else 0) ≤ 1 / 16 := by
    let Y : EdgePatterns n 2 → ℝ := fun z =>
      ((Finset.univ.filter fun v : Fin n => ¬ IsSmallComp (graphH2Base z) T v).card : ℝ)
    refine le_trans (prob_of_imp hn10 (fun z (h : _ < Y z) => le_of_lt h)) ?_
    have ht : 0 < (ε0 / 4) * (n : ℝ) := by positivity
    refine le_trans (markov_ineq hn10 Y (fun _ => Nat.cast_nonneg _) ht) ?_
    have hv_le : ∀ v : Fin n,
        (∑ z : EdgePatterns n 2,
          (if ¬ IsSmallComp (graphH2Base z) T v then (1 : ℝ) else 0) * law n z) ≤
          ε0 / 64 := by
      intro v
      have hpt : ∀ z : EdgePatterns n 2,
          (if ¬ IsSmallComp (graphH2Base z) T v then (1 : ℝ) else 0) * law n z ≤
            (((Finset.univ.filter fun p : SimplePath n R v =>
                ∀ i : Fin R, pathEdge p i ∈ graphH2Base z).card : ℝ) +
             (1 / (T : ℝ)) * ∑ k ∈ Finset.Ico 1 R,
                ((Finset.univ.filter fun p : SimplePath n k v =>
                  ∀ i : Fin k, pathEdge p i ∈ graphH2Base z).card : ℝ)) * law n z :=
        fun z => mul_le_mul_of_nonneg_right
          (not_isSmallComp_indicator_le hR1 hT1 (graphH2Base z) v) (law_nonneg hn10 z)
      refine le_trans (Finset.sum_le_sum fun z _ => hpt z) ?_
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.Ico 1 R)]
      have htermR := expect_simplePath_le hR1 (by omega) hnR v
      have htermK : ∀ k ∈ Finset.Ico 1 R,
          (∑ z : EdgePatterns n 2,
            ((Finset.univ.filter fun p : SimplePath n k v =>
              ∀ i : Fin k, pathEdge p i ∈ graphH2Base z).card : ℝ) * law n z) ≤
            (2 : ℝ) * rhoUb ^ k + (((R : ℝ) + 1) ^ 2 * cParam ^ (R + 1)) / (n : ℝ) := by
        intro k hk
        rcases Finset.mem_Ico.mp hk with ⟨hk1, hkR⟩
        refine le_trans (expect_simplePath_le hk1 (by omega) (by omega) v) (add_le_add le_rfl ?_)
        refine div_le_div_of_nonneg_right (mul_le_mul ?_ ?_ (by simp only [cParam]; positivity)
          (by positivity)) (by positivity)
        · have : (k : ℝ) + 1 ≤ (R : ℝ) + 1 := by exact_mod_cast (by omega : k + 1 ≤ R + 1)
          exact pow_le_pow_left₀ (by positivity) this 2
        · exact pow_le_pow_right₀ (by simp only [cParam]; norm_num) (by omega)
      have hsumK : (∑ k ∈ Finset.Ico 1 R,
          (∑ z : EdgePatterns n 2,
            ((Finset.univ.filter fun p : SimplePath n k v =>
              ∀ i : Fin k, pathEdge p i ∈ graphH2Base z).card : ℝ) * law n z)) ≤
          300 + (R : ℝ) * ((((R : ℝ) + 1) ^ 2 * cParam ^ (R + 1)) / (n : ℝ)) := by
        refine le_trans (Finset.sum_le_sum htermK) ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        refine add_le_add hgeom (mul_le_mul_of_nonneg_right ?_ (by simp only [cParam]; positivity))
        have : (Finset.Ico 1 R).card ≤ R := by simp
        exact_mod_cast this
      have h1T_le : (1 : ℝ) / (T : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast hT1
      have hpart2 : (1 / (T : ℝ)) * (300 +
          (R : ℝ) * ((((R : ℝ) + 1) ^ 2 * cParam ^ (R + 1)) / (n : ℝ))) ≤
          (300 : ℝ) / (T : ℝ) +
            (R : ℝ) * ((((R : ℝ) + 1) ^ 2 * cParam ^ (R + 1)) / (n : ℝ)) := by
        rw [mul_add, one_div_mul_eq_div]
        refine add_le_add le_rfl ?_
        exact mul_le_of_le_one_left (by simp only [cParam]; positivity) h1T_le
      have herr_tot : (((R : ℝ) + 1) ^ 2 * cParam ^ (R + 1)) / (n : ℝ) +
          (R : ℝ) * ((((R : ℝ) + 1) ^ 2 * cParam ^ (R + 1)) / (n : ℝ)) =
          errConst / (n : ℝ) := by simp only [errConst]; ring
      have h2' := mul_le_mul_of_nonneg_left hsumK (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))
      linarith
    have hYsum : (∑ z : EdgePatterns n 2, Y z * law n z) ≤ (ε0 / 64) * (n : ℝ) := by
      simp only [Y, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine le_trans (Finset.sum_le_sum fun v _ => hv_le v) ?_
      simp [mul_comm]
    rw [div_le_iff₀ ht]; linarith
  -- Union bound over the 7 clauses of `¬ GoodEps ε0 T z`
  have h1 := prob_bad_coord (by omega : 400 ≤ n) 1
  have h2 := prob_bad_coord (by omega : 400 ≤ n) 2
  have h3 := prob_bad_degprod (by omega : 400 ≤ n)
  have h4 := prob_bad_011 (by omega : 10000000 ≤ n)
  have h5 := prob_bad_100cand (by omega : 200000000 ≤ n)
  have h6 := prob_bad_wedges hn1G
  have hpt : (∑ z : EdgePatterns n 2, if ¬ GoodEps ε0 T z then law n z else 0) ≤
      (∑ z, if 100 * n < (graphCoord z 1).card then law n z else 0) +
      (∑ z, if 100 * n < (graphCoord z 2).card then law n z else 0) +
      (∑ z, if 1000 * n < ∑ v : Fin n, degCoord z 1 v * degCoord z 2 v then law n z else 0) +
      (∑ z, if (31 * n) / 1000 < (edges011Iso z).card then law n z else 0) +
      (∑ z, if (edges100Cand z).card < (85 * n) / 1000 then law n z else 0) +
      (∑ z, if (43 * n) / 1000 < (wedges100 z).card then law n z else 0) +
      (∑ z, if (ε0 / 4) * (n : ℝ) <
        ((Finset.univ.filter fun v : Fin n => ¬ IsSmallComp (graphH2Base z) T v).card : ℝ)
        then law n z else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    have hz := law_nonneg hn10 z
    by_cases hg : GoodEps ε0 T z
    · rw [if_neg (not_not.mpr hg)]
      rcases hg with ⟨a1, a2, a3, a4, a5, a6, a7⟩
      simp [not_lt.mpr a1, not_lt.mpr a2, not_lt.mpr a3, not_lt.mpr a4,
        not_lt.mpr a5, not_lt.mpr a6, not_lt.mpr a7]
    · rw [if_pos hg]
      simp only [GoodEps, not_and_or, not_le] at hg
      have hle : ∀ (P : Prop) [Decidable P], 0 ≤ (if P then law n z else 0) :=
        fun _ _ => by split_ifs; exact hz; exact le_rfl
      have h1' := hle (100 * n < (graphCoord z 1).card)
      have h2' := hle (100 * n < (graphCoord z 2).card)
      have h3' := hle (1000 * n < ∑ v, degCoord z 1 v * degCoord z 2 v)
      have h4' := hle ((31 * n) / 1000 < (edges011Iso z).card)
      have h5' := hle ((edges100Cand z).card < (85 * n) / 1000)
      have h6' := hle ((43 * n) / 1000 < (wedges100 z).card)
      have h7' := hle ((ε0 / 4) * (n : ℝ) <
        ((Finset.univ.filter fun v : Fin n => ¬ IsSmallComp (graphH2Base z) T v).card : ℝ))
      rcases hg with c1 | c2 | c3 | c4 | c5 | c6 | c7
      · have : (if 100 * n < (graphCoord z 1).card then law n z else 0) = law n z := if_pos c1; linarith
      · have : (if 100 * n < (graphCoord z 2).card then law n z else 0) = law n z := if_pos c2; linarith
      · have : (if 1000 * n < ∑ v, degCoord z 1 v * degCoord z 2 v then law n z else 0) = law n z := if_pos c3; linarith
      · have : (if (31 * n) / 1000 < (edges011Iso z).card then law n z else 0) = law n z := if_pos c4; linarith
      · have : (if (edges100Cand z).card < (85 * n) / 1000 then law n z else 0) = law n z := if_pos c5; linarith
      · have : (if (43 * n) / 1000 < (wedges100 z).card then law n z else 0) = law n z := if_pos c6; linarith
      · have : (if (ε0 / 4) * (n : ℝ) <
          ((Finset.univ.filter fun v : Fin n => ¬ IsSmallComp (graphH2Base z) T v).card : ℝ)
          then law n z else 0) = law n z := if_pos c7; linarith
  linarith

/-! ## Section 4: Two-stage posterior symmetry and disproof -/

/-- Boolean accounting identity: changing coordinate `j ∈ {1, 2}` changes `patCount - 1`
by exactly the change in `H_j` membership. -/
lemma patCount_change_1 (x y : Pat) (h0 : y 0 = x 0) (h2 : y 2 = x 2) :
    (patCount y - 1) + (if isH1Pat x then 1 else 0) =
      (patCount x - 1) + (if isH1Pat y then 1 else 0) := by
  simp only [patCount, isH1Pat, h0, h2]
  rcases Bool.dichotomy (x 0) with a | a <;> rcases Bool.dichotomy (x 1) with b | b <;>
    rcases Bool.dichotomy (x 2) with c | c <;> rcases Bool.dichotomy (y 1) with d | d <;>
    simp [a, b, c, d]

lemma patCount_change_2 (x y : Pat) (h0 : y 0 = x 0) (h1 : y 1 = x 1) :
    (patCount y - 1) + (if isH2Pat x then 1 else 0) =
      (patCount x - 1) + (if isH2Pat y then 1 else 0) := by
  simp only [patCount, isH2Pat, h0, h1]
  rcases Bool.dichotomy (x 0) with a | a <;> rcases Bool.dichotomy (x 1) with b | b <;>
    rcases Bool.dichotomy (x 2) with c | c <;> rcases Bool.dichotomy (y 2) with d | d <;>
    simp [a, b, c, d]

lemma weightW_change_1 {n : ℕ} (z z' : EdgePatterns n 2)
    (h0 : ∀ e, z' e 0 = z e 0) (h2 : ∀ e, z' e 2 = z e 2) :
    weightW z' + (graphH1 z).card = weightW z + (graphH1 z').card := by
  simp only [weightW, graphH1, Finset.card_filter, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => patCount_change_1 (z e) (z' e) (h0 e) (h2 e)

lemma weightW_change_2 {n : ℕ} (z z' : EdgePatterns n 2)
    (h0 : ∀ e, z' e 0 = z e 0) (h1 : ∀ e, z' e 1 = z e 1) :
    weightW z' + (graphH2 z).card = weightW z + (graphH2 z').card := by
  simp only [weightW, graphH2, Finset.card_filter, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => patCount_change_2 (z e) (z' e) (h0 e) (h1 e)

def IsEdgeMatching {n : ℕ} (S : Finset (Edge n)) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, e ≠ f → edgesDisjoint e f

lemma edges011Iso_isMatching {n : ℕ} (z : EdgePatterns n 2) :
    IsEdgeMatching (edges011Iso z) := by
  intro e he f hf hne v ⟨hev, hfv⟩
  have hfH : f ∈ graphH1 z := by
    have := (Finset.mem_filter.mp hf).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this.2.1, Or.inr this.2.2⟩
  have hinc : inc f e.1.1 ∨ inc f e.1.2 := by
    rcases hev with rfl | rfl; exact Or.inl hfv; exact Or.inr hfv
  exact hne ((Finset.mem_filter.mp he).2.2 f hfH hinc).symm

lemma isoEdges_card_le {n : ℕ} (H : Finset (Edge n)) : (isoEdges H).card ≤ n := by
  have hinj : Set.InjOn (fun e : Edge n => e.1.1) (isoEdges H) := by
    intro e he f hf h
    have heH := (Finset.mem_filter.mp he).1
    have hfiso := (Finset.mem_filter.mp hf).2
    exact hfiso e heH (Or.inl (by simp [inc, h]))
  calc (isoEdges H).card = ((isoEdges H).image fun e => e.1.1).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    _ = n := Fintype.card_fin n

/-- Every `z` has a matching `Lset ⊆ edges100Cand z` of size `≥ |edges100Cand z| - |wedges100 z|`,
automatically vertex-disjoint from `edges011Iso z`. -/
lemma exists_matching_100 {n : ℕ} (z : EdgePatterns n 2) :
    ∃ Lset : Finset (Edge n),
      Lset ⊆ edges100Cand z ∧
      IsEdgeMatching Lset ∧
      (∀ e ∈ edges011Iso z, ∀ f ∈ Lset, edgesDisjoint e f) ∧
      (edges100Cand z).card ≤ Lset.card + (wedges100 z).card := by
  let fam := (edges100Cand z).powerset.filter IsEdgeMatching
  have hne : fam.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by
    intro e he; exact absurd he (Finset.notMem_empty e)⟩⟩
  obtain ⟨Lset, hLmem, hLmax⟩ := Finset.exists_max_image fam Finset.card hne
  rcases Finset.mem_filter.mp hLmem with ⟨hLsub', hLmatch⟩
  have hLsub : Lset ⊆ edges100Cand z := Finset.mem_powerset.mp hLsub'
  refine ⟨Lset, hLsub, hLmatch, ?_, ?_⟩
  · intro e he f hf v ⟨hev, hfv⟩
    have heH : e ∈ graphH1 z := by
      have := (Finset.mem_filter.mp he).2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this.2.1, Or.inr this.2.2⟩
    rcases (Finset.mem_filter.mp (hLsub hf)).2 with ⟨_, h1, h2⟩
    rcases hfv with rfl | rfl
    · exact (Finset.mem_filter.mp h1).2 e heH hev
    · exact (Finset.mem_filter.mp h2).2 e heH hev
  · -- Inject `edges100Cand z \ Lset` into `wedges100 z`
    have hhit : ∀ e ∈ edges100Cand z \ Lset, ∃ w ∈ wedges100 z,
        ∃ f ∈ Lset, wedgeEdges w = {e, f} := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heC, henotL⟩
      have hnotm : ¬ IsEdgeMatching (insert e Lset) := by
        intro hm
        have hins : insert e Lset ∈ fam := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨heC, hLsub⟩), hm⟩
        have := hLmax (insert e Lset) hins
        rw [Finset.card_insert_of_notMem henotL] at this; omega
      have hex : ∃ f ∈ Lset, ¬ edgesDisjoint e f := by
        by_contra hall; push Not at hall; apply hnotm
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with ha1 | ha1 <;>
          rcases Finset.mem_insert.mp hb with hb1 | hb1
        · exact absurd (ha1.trans hb1.symm) hab
        · rw [ha1]; exact hall b hb1
        · rw [hb1]; exact fun v ⟨h1, h2⟩ => hall a ha1 v ⟨h2, h1⟩
        · exact hLmatch a ha1 b hb1 hab
      rcases hex with ⟨f, hfL, hnd⟩
      have hne_ef : e ≠ f := fun h => henotL (h ▸ hfL)
      simp only [edgesDisjoint, not_forall, not_not] at hnd
      rcases hnd with ⟨v, hev, hfv⟩
      let ue : Fin n := if e.1.1 = v then e.1.2 else e.1.1
      let uf : Fin n := if f.1.1 = v then f.1.2 else f.1.1
      have hue_v : ue ≠ v := by
        rcases hev with h | h
        · dsimp only [ue]; rw [if_pos h, ← h]; exact e.2.ne'
        · have h' : e.1.1 ≠ v := fun hh => e.2.ne (hh.trans h.symm)
          simp [ue, h']
      have huf_v : uf ≠ v := by
        rcases hfv with h | h
        · dsimp only [uf]; rw [if_pos h, ← h]; exact f.2.ne'
        · have h' : f.1.1 ≠ v := fun hh => f.2.ne (hh.trans h.symm)
          simp [uf, h']
      have he_eq : e = mkEdge v ue hue_v.symm := by
        refine eq_mkEdge_of_inc hue_v.symm hev ?_
        by_cases h : e.1.1 = v <;> simp [ue, h, inc]
      have hf_eq : f = mkEdge v uf huf_v.symm := by
        refine eq_mkEdge_of_inc huf_v.symm hfv ?_
        by_cases h : f.1.1 = v <;> simp [uf, h, inc]
      have huef : ue ≠ uf := by
        intro h; apply hne_ef; rw [he_eq, hf_eq]; simp [h]
      let w : Wedge n := ⟨(v, min ue uf, max ue uf), min_lt_max.mpr huef,
        by rcases le_total ue uf with h | h; (rw [min_eq_left h]; exact hue_v); (rw [min_eq_right h]; exact huf_v),
        by rcases le_total ue uf with h | h; (rw [max_eq_right h]; exact huf_v); (rw [max_eq_left h]; exact hue_v)⟩
      have hwedges : wedgeEdges w = {e, f} := by
        rcases lt_or_gt_of_ne huef with h | h
        · have h1 : wedgeE1 w = e := by rw [he_eq]; simp [wedgeE1, w, min_eq_left_of_lt h]
          have h2 : wedgeE2 w = f := by rw [hf_eq]; simp [wedgeE2, w, max_eq_right_of_lt h]
          simp [wedgeEdges, h1, h2]
        · have h1 : wedgeE1 w = f := by rw [hf_eq]; simp [wedgeE1, w, min_eq_right_of_lt h]
          have h2 : wedgeE2 w = e := by rw [he_eq]; simp [wedgeE2, w, max_eq_left_of_lt h]
          rw [Finset.pair_comm]; simp [wedgeEdges, h1, h2]
      have hwmem : w ∈ wedges100 z := by
        have h1 : wedgeE1 w ∈ ({e, f} : Finset (Edge n)) := by rw [← hwedges]; simp [wedgeEdges]
        have h2 : wedgeE2 w ∈ ({e, f} : Finset (Edge n)) := by rw [← hwedges]; simp [wedgeEdges]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rcases Finset.mem_insert.mp h1 with h1 | h1
          · exact h1.symm ▸ heC
          · exact (Finset.mem_singleton.mp h1).symm ▸ hLsub hfL
        · rcases Finset.mem_insert.mp h2 with h2 | h2
          · exact h2.symm ▸ heC
          · exact (Finset.mem_singleton.mp h2).symm ▸ hLsub hfL
      exact ⟨w, hwmem, f, hfL, hwedges⟩
    have hdiff : (edges100Cand z \ Lset).card ≤ (wedges100 z).card := by
      choose g hg1 f hfL hge using fun (e : {x // x ∈ edges100Cand z \ Lset}) => hhit e.1 e.2
      have hinj : Function.Injective g := by
        intro e1 e2 h
        apply Subtype.ext
        have heq : ({e1.1, f e1} : Finset (Edge n)) = {e2.1, f e2} := by
          rw [← hge e1, h, hge e2]
        have hm : e1.1 ∈ ({e2.1, f e2} : Finset (Edge n)) := by rw [← heq]; simp
        rcases Finset.mem_insert.mp hm with h1 | h2
        · exact h1
        · exfalso; exact (Finset.mem_sdiff.mp e1.2).2 (Finset.mem_singleton.mp h2 ▸ hfL e2)
      calc (edges100Cand z \ Lset).card
          = ((edges100Cand z \ Lset).attach.image g).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
        _ ≤ (wedges100 z).card := Finset.card_le_card fun w hw => by
            rcases Finset.mem_image.mp hw with ⟨e, _, rfl⟩; exact hg1 e
    have hcard := Finset.card_sdiff_add_card_eq_card hLsub
    omega

/-! ### Step 1: Isolated-edge swap family -/

abbrev SwapChoice {n : ℕ} (Mset Lset : Finset (Edge n)) :=
  (Mset ↪ Lset) × (Mset → Bool)

lemma card_swapChoice {n : ℕ} (Mset Lset : Finset (Edge n)) :
    Fintype.card (SwapChoice Mset Lset) =
      (Lset.card.descFactorial Mset.card) * 2 ^ Mset.card := by
  simp [SwapChoice, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_bool, Fintype.card_coe]

lemma descFactorial_ge_pow {L M : ℕ} (h : M ≤ L) :
    (L - M) ^ M ≤ L.descFactorial M := by
  rw [Nat.descFactorial_eq_prod_range]
  calc (L - M) ^ M = ∏ _i ∈ Finset.range M, (L - M) := by simp
    _ ≤ ∏ i ∈ Finset.range M, (L - i) := Finset.prod_le_prod' fun i hi => by
        have := Finset.mem_range.mp hi; omega

lemma card_filter_le_of_imp {α : Type*} [Fintype α] (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ a, P a → Q a) :
    (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card := by
  simp only [Finset.card_filter]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hp : P a
  · rw [if_pos hp, if_pos (h a hp)]
  · rw [if_neg hp]; exact Nat.zero_le _

lemma card_filter_eq_of_iff {α : Type*} [Fintype α] (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ a, P a ↔ Q a) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card :=
  le_antisymm (card_filter_le_of_imp P Q fun a => (h a).mp)
    (card_filter_le_of_imp Q P fun a => (h a).mpr)

lemma card_filter_le_add3 {α : Type*} [Fintype α] (P Q1 Q2 Q3 : α → Prop)
    [DecidablePred P] [DecidablePred Q1] [DecidablePred Q2] [DecidablePred Q3]
    (h : ∀ a, P a → Q1 a ∨ Q2 a ∨ Q3 a) :
    (Finset.univ.filter P).card ≤
      (Finset.univ.filter Q1).card + (Finset.univ.filter Q2).card +
        (Finset.univ.filter Q3).card := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hp : P a
  · rw [if_pos hp]
    rcases h a hp with h1 | h2 | h3
    · rw [if_pos h1]; omega
    · rw [if_pos h2]; omega
    · rw [if_pos h3]; omega
  · rw [if_neg hp]; exact Nat.zero_le _

lemma card_swapChoice_fix1_core {n : ℕ} {Mset Lset : Finset (Edge n)}
    (e : Mset) (f : Lset) :
    Lset.card * (Finset.univ.filter fun c : SwapChoice Mset Lset => c.1 e = f).card =
      Fintype.card (SwapChoice Mset Lset) := by
  -- By symmetry under transpositions `Equiv.swap f f'` on `Lset`
  have hsame : ∀ f' : Lset,
      (Finset.univ.filter fun c : SwapChoice Mset Lset => c.1 e = f').card =
      (Finset.univ.filter fun c : SwapChoice Mset Lset => c.1 e = f).card := by
    intro f'
    refine Finset.card_bij (fun c _ => (c.1.trans (Equiv.swap f f').toEmbedding, c.2))
      (fun c hc => ?_) (fun c1 _ c2 _ h => ?_) (fun c hc => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding] at hc ⊢
      rw [hc, Equiv.swap_apply_right]
    · apply Prod.ext
      · apply Function.Embedding.ext; intro x
        have hx : Equiv.swap f f' (c1.1 x) = Equiv.swap f f' (c2.1 x) :=
          congr_arg (fun p : SwapChoice Mset Lset => p.1 x) h
        exact (Equiv.swap f f').injective hx
      · exact (Prod.mk.inj h).2
    · refine ⟨(c.1.trans (Equiv.swap f f').toEmbedding, c.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding] at hc ⊢
        rw [hc, Equiv.swap_apply_left]
      · exact Prod.ext (Function.Embedding.ext fun x => by simp) rfl
  have hpart : Fintype.card (SwapChoice Mset Lset) =
      ∑ f' : Lset, (Finset.univ.filter fun c : SwapChoice Mset Lset => c.1 e = f').card := by
    rw [← Finset.card_univ, ← Finset.card_biUnion]
    · congr 1; ext c; simp
    · intro a _ b _ hab; refine Finset.disjoint_left.mpr ?_; intro c hca hcb
      exact hab ((Finset.mem_filter.mp hca).2.symm.trans (Finset.mem_filter.mp hcb).2)
  rw [hpart, Finset.sum_congr rfl fun f' _ => hsame f', Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, smul_eq_mul]

lemma card_swapChoice_fix1 {n : ℕ} {Mset Lset : Finset (Edge n)}
    (e : Mset) (f : Lset) [inst : DecidablePred (fun c : SwapChoice Mset Lset => c.1 e = f)] :
    Lset.card * (@Finset.filter _ _ inst Finset.univ).card =
      Fintype.card (SwapChoice Mset Lset) := by
  refine Eq.trans ?_ (card_swapChoice_fix1_core e f)
  exact congr_arg (Lset.card * ·) (card_filter_eq_dec _ _ inst _ (fun _ => Iff.rfl))

lemma card_swapChoice_fix2_core {n : ℕ} {Mset Lset : Finset (Edge n)}
    {e1 e2 : Mset} (he : e1 ≠ e2) {f1 f2 : Lset} (hf : f1 ≠ f2) :
    Lset.card * (Lset.card - 1) *
      (Finset.univ.filter fun c : SwapChoice Mset Lset => c.1 e1 = f1 ∧ c.1 e2 = f2).card =
      Fintype.card (SwapChoice Mset Lset) := by
  -- Transitive action of `Equiv.Perm Lset` on distinct pairs `(f1', f2')`
  let Pairs := Finset.univ.filter fun p : Lset × Lset => p.1 ≠ p.2
  have hsame : ∀ p ∈ Pairs,
      (Finset.univ.filter fun c : SwapChoice Mset Lset => c.1 e1 = p.1 ∧ c.1 e2 = p.2).card =
      (Finset.univ.filter fun c : SwapChoice Mset Lset => c.1 e1 = f1 ∧ c.1 e2 = f2).card := by
    intro ⟨a1, a2⟩ hp
    have ha : a1 ≠ a2 := (Finset.mem_filter.mp hp).2
    -- Build `σ : Equiv.Perm Lset` mapping `a1 ↦ f1` and `a2 ↦ f2`
    let σ1 := Equiv.swap a1 f1
    let σ : Equiv.Perm Lset := σ1.trans (Equiv.swap (σ1 a2) f2)
    have hσ1 : σ a1 = f1 := by
      simp only [σ, Equiv.trans_apply, σ1, Equiv.swap_apply_left]
      have hne : Equiv.swap a1 f1 a2 ≠ f1 := fun h =>
        ha ((Equiv.swap a1 f1).injective ((Equiv.swap_apply_left a1 f1).trans h.symm))
      exact Equiv.swap_apply_of_ne_of_ne hne.symm hf
    have hσ2 : σ a2 = f2 := by simp [σ]
    refine Finset.card_bij (fun c _ => (c.1.trans σ.toEmbedding, c.2))
      (fun c hc => ?_) (fun c1 _ c2 _ h => ?_) (fun c hc => ?_)
    · rcases (Finset.mem_filter.mp hc).2 with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h1, hσ1], by simp [h2, hσ2]⟩
    · exact Prod.ext (Function.Embedding.ext fun x => σ.injective (show σ (c1.1 x) = σ (c2.1 x) from congr_arg (fun q : SwapChoice _ _ => q.1 x) h))
        (Prod.mk.inj h).2
    · refine ⟨(c.1.trans σ.symm.toEmbedding, c.2), ?_, ?_⟩
      · rcases (Finset.mem_filter.mp hc).2 with ⟨h1, h2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · change σ.symm (c.1 e1) = a1; rw [h1, ← hσ1, σ.symm_apply_apply]
        · change σ.symm (c.1 e2) = a2; rw [h2, ← hσ2, σ.symm_apply_apply]
      · exact Prod.ext (Function.Embedding.ext fun x => by simp) rfl
  have hpart : Fintype.card (SwapChoice Mset Lset) =
      ∑ p ∈ Pairs,
        (Finset.univ.filter fun c : SwapChoice Mset Lset => c.1 e1 = p.1 ∧ c.1 e2 = p.2).card := by
    rw [← Finset.card_univ, ← Finset.card_biUnion]
    · congr 1; ext c; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      exact ⟨(c.1 e1, c.1 e2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.1.injective.ne he⟩, rfl, rfl⟩
    · intro p1 _ p2 _ hne; refine Finset.disjoint_left.mpr ?_; intro c hc1 hc2
      rcases (Finset.mem_filter.mp hc1).2 with ⟨a1, a2⟩
      rcases (Finset.mem_filter.mp hc2).2 with ⟨b1, b2⟩
      exact hne (Prod.ext (a1.symm.trans b1) (a2.symm.trans b2))
  have hcPairs : Pairs.card = Lset.card * (Lset.card - 1) := by
    have : Pairs.card + (Finset.univ.filter fun p : Lset × Lset => p.1 = p.2).card =
        Lset.card * Lset.card := by
      simpa [Pairs, Fintype.card_prod, Fintype.card_coe] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Lset × Lset))) (fun p : Lset × Lset => p.1 ≠ p.2)
    have hdiag : (Finset.univ.filter fun p : Lset × Lset => p.1 = p.2).card = Lset.card := by
      have heq : (Finset.univ.filter fun p : Lset × Lset => p.1 = p.2) =
          (Finset.univ : Finset Lset).image fun x => (x, x) := by ext ⟨a, b⟩; simp [eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_coe]
    rcases hk : Lset.card with _ | m
    · rw [hk, hdiag] at this; omega
    · rw [hk] at this hdiag; simp only [Nat.add_sub_cancel] at *; nlinarith
  rw [hpart, Finset.sum_congr rfl hsame, Finset.sum_const, hcPairs, smul_eq_mul]

lemma card_swapChoice_fix2 {n : ℕ} {Mset Lset : Finset (Edge n)}
    {e1 e2 : Mset} (he : e1 ≠ e2) {f1 f2 : Lset} (hf : f1 ≠ f2)
    [inst : DecidablePred (fun c : SwapChoice Mset Lset => c.1 e1 = f1 ∧ c.1 e2 = f2)] :
    Lset.card * (Lset.card - 1) *
      (@Finset.filter _ _ inst Finset.univ).card =
      Fintype.card (SwapChoice Mset Lset) := by
  refine Eq.trans ?_ (card_swapChoice_fix2_core he hf)
  exact congr_arg (Lset.card * (Lset.card - 1) * ·)
    (card_filter_eq_dec _ _ inst _ (fun _ => Iff.rfl))

/-- Transport vertex `x` of `e` to the corresponding vertex of `f` with orientation `b`. -/
def pairVertex {n : ℕ} (e f : Edge n) (b : Bool) (x : Fin n) : Fin n :=
  if x = e.1.1 then (if b then f.1.2 else f.1.1)
  else if x = e.1.2 then (if b then f.1.1 else f.1.2)
  else x

lemma pairVertex_inv {n : ℕ} (e f : Edge n) (b : Bool) {x : Fin n} (hx : inc e x) :
    pairVertex f e b (pairVertex e f b x) = x ∧ inc f (pairVertex e f b x) := by
  have he : e.1.1 ≠ e.1.2 := e.2.ne
  have hf : f.1.1 ≠ f.1.2 := f.2.ne
  rcases hx with rfl | rfl <;> cases b <;> simp [pairVertex, inc, he.symm, hf.symm]

/-- Pointwise involution swapping `e` and `c.1 e` (with orientation `c.2 e`) for each `e : Mset`. -/
def swapFun {n : ℕ} {Mset Lset : Finset (Edge n)} (c : SwapChoice Mset Lset) (x : Fin n) : Fin n :=
  if h1 : ∃ e : Mset, inc e.1 x then
    let e := Classical.choose h1
    pairVertex e.1 (c.1 e).1 (c.2 e) x
  else if h2 : ∃ e : Mset, inc (c.1 e).1 x then
    let e := Classical.choose h2
    pairVertex (c.1 e).1 e.1 (c.2 e) x
  else x

lemma swapFun_apply_M {n : ℕ} {Mset Lset : Finset (Edge n)}
    (hM : IsEdgeMatching Mset) (c : SwapChoice Mset Lset) (e : Mset) {x : Fin n}
    (hx : inc e.1 x) : swapFun c x = pairVertex e.1 (c.1 e).1 (c.2 e) x := by
  have h1 : ∃ e' : Mset, inc e'.1 x := ⟨e, hx⟩
  simp only [swapFun, dif_pos h1]
  have heq : Classical.choose h1 = e := by
    by_contra hne
    exact hM _ (Classical.choose h1).2 _ e.2 (Subtype.coe_ne_coe.mpr hne) x
      ⟨Classical.choose_spec h1, hx⟩
  rw [heq]

lemma swapFun_apply_L {n : ℕ} {Mset Lset : Finset (Edge n)}
    (hL : IsEdgeMatching Lset) (hML : ∀ e ∈ Mset, ∀ f ∈ Lset, edgesDisjoint e f)
    (c : SwapChoice Mset Lset) (e : Mset) {x : Fin n} (hx : inc (c.1 e).1 x) :
    swapFun c x = pairVertex (c.1 e).1 e.1 (c.2 e) x := by
  have h1 : ¬ ∃ e' : Mset, inc e'.1 x := fun ⟨e', he'⟩ => hML _ e'.2 _ (c.1 e).2 x ⟨he', hx⟩
  have h2 : ∃ e' : Mset, inc (c.1 e').1 x := ⟨e, hx⟩
  simp only [swapFun, dif_neg h1, dif_pos h2]
  have heq : Classical.choose h2 = e := by
    by_contra hne
    have hne' : (c.1 (Classical.choose h2)).1 ≠ (c.1 e).1 :=
      Subtype.coe_ne_coe.mpr (c.1.injective.ne hne)
    exact hL _ (c.1 _).2 _ (c.1 e).2 hne' x ⟨Classical.choose_spec h2, hx⟩
  rw [heq]

lemma swapFun_apply_fix {n : ℕ} {Mset Lset : Finset (Edge n)}
    (c : SwapChoice Mset Lset) {x : Fin n}
    (h1 : ¬ ∃ e : Mset, inc e.1 x) (h2 : ¬ ∃ e : Mset, inc (c.1 e).1 x) :
    swapFun c x = x := by unfold swapFun; rw [dif_neg h1, dif_neg h2]

lemma swapFun_invol {n : ℕ} {Mset Lset : Finset (Edge n)}
    (hM : IsEdgeMatching Mset) (hL : IsEdgeMatching Lset)
    (hML : ∀ e ∈ Mset, ∀ f ∈ Lset, edgesDisjoint e f)
    (c : SwapChoice Mset Lset) (x : Fin n) : swapFun c (swapFun c x) = x := by
  by_cases h1 : ∃ e : Mset, inc e.1 x
  · rcases h1 with ⟨e, hx⟩
    rw [swapFun_apply_M hM c e hx]
    rcases pairVertex_inv e.1 (c.1 e).1 (c.2 e) hx with ⟨hinv, hinc⟩
    rw [swapFun_apply_L hL hML c e hinc, hinv]
  · by_cases h2 : ∃ e : Mset, inc (c.1 e).1 x
    · rcases h2 with ⟨e, hx⟩
      rw [swapFun_apply_L hL hML c e hx]
      rcases pairVertex_inv (c.1 e).1 e.1 (c.2 e) hx with ⟨hinv, hinc⟩
      rw [swapFun_apply_M hM c e hinc, hinv]
    · rw [swapFun_apply_fix c h1 h2, swapFun_apply_fix c h1 h2]

def swapPerm {n : ℕ} {Mset Lset : Finset (Edge n)}
    (hM : IsEdgeMatching Mset) (hL : IsEdgeMatching Lset)
    (hML : ∀ e ∈ Mset, ∀ f ∈ Lset, edgesDisjoint e f)
    (c : SwapChoice Mset Lset) : Equiv.Perm (Fin n) where
  toFun := swapFun c
  invFun := swapFun c
  left_inv := swapFun_invol hM hL hML c
  right_inv := swapFun_invol hM hL hML c

lemma edgeImage_swapPerm_M {n : ℕ} {Mset Lset : Finset (Edge n)}
    (hM : IsEdgeMatching Mset) (hL : IsEdgeMatching Lset)
    (hML : ∀ e ∈ Mset, ∀ f ∈ Lset, edgesDisjoint e f)
    (c : SwapChoice Mset Lset) (e : Mset) :
    edgeImage (swapPerm hM hL hML c) e.1 = (c.1 e).1 := by
  have h1 : swapPerm hM hL hML c e.1.1.1 = pairVertex e.1 (c.1 e).1 (c.2 e) e.1.1.1 :=
    swapFun_apply_M hM c e (Or.inl rfl)
  have h2 : swapPerm hM hL hML c e.1.1.2 = pairVertex e.1 (c.1 e).1 (c.2 e) e.1.1.2 :=
    swapFun_apply_M hM c e (Or.inr rfl)
  apply Subtype.ext
  simp only [edgeImage, h1, h2, pairVertex, ↓reduceIte, e.1.2.ne']
  have hf := (c.1 e).1.2
  cases c.2 e <;> simp [min_eq_left_of_lt hf, max_eq_right_of_lt hf, min_comm, max_comm]

lemma edgeImage_swapPerm_L {n : ℕ} {Mset Lset : Finset (Edge n)}
    (hM : IsEdgeMatching Mset) (hL : IsEdgeMatching Lset)
    (hML : ∀ e ∈ Mset, ∀ f ∈ Lset, edgesDisjoint e f)
    (c : SwapChoice Mset Lset) (e : Mset) :
    edgeImage (swapPerm hM hL hML c) (c.1 e).1 = e.1 := by
  rw [← edgeImage_swapPerm_M hM hL hML c e, ← edgeImage_mul]
  have : swapPerm hM hL hML c * swapPerm hM hL hML c = 1 :=
    Equiv.ext (fun x => swapFun_invol hM hL hML c x)
  rw [this, edgeImage_one]

lemma edgeImage_swapPerm_fix {n : ℕ} {Mset Lset : Finset (Edge n)}
    (hM : IsEdgeMatching Mset) (hL : IsEdgeMatching Lset)
    (hML : ∀ e ∈ Mset, ∀ f ∈ Lset, edgesDisjoint e f)
    (c : SwapChoice Mset Lset) {g : Edge n}
    (h1 : swapFun c g.1.1 = g.1.1) (h2 : swapFun c g.1.2 = g.1.2) :
    edgeImage (swapPerm hM hL hML c) g = g := by
  apply Subtype.ext
  change (min (swapFun c g.1.1) (swapFun c g.1.2), max (swapFun c g.1.1) (swapFun c g.1.2)) = g.1
  rw [h1, h2, min_eq_left_of_lt g.2, max_eq_right_of_lt g.2]

lemma swapPerm_injective {n : ℕ} {Mset Lset : Finset (Edge n)}
    (hM : IsEdgeMatching Mset) (hL : IsEdgeMatching Lset)
    (hML : ∀ e ∈ Mset, ∀ f ∈ Lset, edgesDisjoint e f) :
    Function.Injective (swapPerm hM hL hML) := by
  intro c1 c2 h
  have hf : ∀ e : Mset, c1.1 e = c2.1 e := fun e => Subtype.ext <| by
    rw [← edgeImage_swapPerm_M hM hL hML c1 e, h, edgeImage_swapPerm_M hM hL hML c2 e]
  refine Prod.ext (Function.Embedding.ext fun e => hf e) ?_
  ext e
  have hv : swapPerm hM hL hML c1 e.1.1.1 = swapPerm hM hL hML c2 e.1.1.1 := by rw [h]
  change swapFun c1 e.1.1.1 = swapFun c2 e.1.1.1 at hv
  rw [swapFun_apply_M hM c1 e (Or.inl rfl), swapFun_apply_M hM c2 e (Or.inl rfl), hf e] at hv
  simp only [pairVertex, ↓reduceIte] at hv
  have hne := (c2.1 e).1.2.ne
  cases hb1 : c1.2 e <;> cases hb2 : c2.2 e <;> simp_all

def updAlign0 {n : ℕ} (π : Alignment n 2) (ρ0 : Equiv.Perm (Fin n)) : Alignment n 2 :=
  Fin.cases ρ0 (fun _ => π 1)

def updAlign1 {n : ℕ} (π : Alignment n 2) (ρ1 : Equiv.Perm (Fin n)) : Alignment n 2 :=
  Fin.cases (π 0) (fun _ => ρ1)

lemma pull_updAlign0 {n : ℕ} (G : Observation n 2) (π : Alignment n 2)
    (τ : Equiv.Perm (Fin n)) (e : Edge n) :
    pull G (updAlign0 π (π 0 * τ)) e 0 = pull G π e 0 ∧
    pull G (updAlign0 π (π 0 * τ)) e 1 = pull G π (edgeImage τ e) 1 ∧
    pull G (updAlign0 π (π 0 * τ)) e 2 = pull G π e 2 := by
  refine ⟨rfl, ?_, rfl⟩
  change G 1 (edgeImage (π 0 * τ) e) = G 1 (edgeImage (π 0) (edgeImage τ e))
  rw [edgeImage_mul]

lemma pull_updAlign1 {n : ℕ} (G : Observation n 2) (π : Alignment n 2)
    (τ : Equiv.Perm (Fin n)) (e : Edge n) :
    pull G (updAlign1 π (π 1 * τ)) e 0 = pull G π e 0 ∧
    pull G (updAlign1 π (π 1 * τ)) e 1 = pull G π e 1 ∧
    pull G (updAlign1 π (π 1 * τ)) e 2 = pull G π (edgeImage τ e) 2 := by
  refine ⟨rfl, rfl, ?_⟩
  change G 2 (edgeImage (π 1 * τ) e) = G 2 (edgeImage (π 1) (edgeImage τ e))
  rw [edgeImage_mul]

/-- Exact structural properties of a single Step-1 swap `c : SwapChoice (edges011Iso z) Lset`. -/
lemma step1_swap_props {n : ℕ} (G : Observation n 2) (π : Alignment n 2)
    {Lset : Finset (Edge n)} (hLsub : Lset ⊆ edges100Cand (pull G π))
    (hL : IsEdgeMatching Lset)
    (hML : ∀ e ∈ edges011Iso (pull G π), ∀ f ∈ Lset, edgesDisjoint e f)
    (c : SwapChoice (edges011Iso (pull G π)) Lset) :
    let z := pull G π
    let hM := edges011Iso_isMatching z
    let z' := pull G (updAlign0 π (π 0 * swapPerm hM hL hML c))
    let imF : Finset (Edge n) := Finset.univ.image fun e => (c.1 e).1
    let keep : Finset (Edge n) := (graphH1 z \ edges011Iso z) ∪ imF
    let A1 : Finset (Edge n) := graphH1 z' \ keep
    weightW z ≤ weightW z' ∧
    A1 ⊆ graphH1 z' ∧
    A1.card = weightW z' - weightW z ∧
    imF ⊆ isoEdges (graphH1 z' \ A1) ∧
    imF.card = (edges011Iso z).card ∧
    graphH2Base z ⊆ graphH2 z' := by
  intro z hM
  let τ := swapPerm hM hL hML c
  have hgen : ∀ z' : EdgePatterns n 2,
      (∀ e : Edge n, z' e 0 = z e 0 ∧ z' e 1 = z (edgeImage τ e) 1 ∧ z' e 2 = z e 2) →
      let imF : Finset (Edge n) := Finset.univ.image (fun e => (c.1 e).1)
      let keep : Finset (Edge n) := (graphH1 z \ edges011Iso z) ∪ imF
      let A1 : Finset (Edge n) := graphH1 z' \ keep
      weightW z ≤ weightW z' ∧ A1 ⊆ graphH1 z' ∧ A1.card = weightW z' - weightW z ∧
        imF ⊆ isoEdges (graphH1 z' \ A1) ∧ imF.card = (edges011Iso z).card ∧
        graphH2Base z ⊆ graphH2 z' := by
    intro z' hz' imF keep A1
    have hMsub : edges011Iso z ⊆ graphH1 z := fun e he => by
      have := (Finset.mem_filter.mp he).2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this.2.1, Or.inr this.2.2⟩
    have hkeep_fix : ∀ g ∈ graphH1 z \ edges011Iso z, edgeImage τ g = g := by
      intro g hg
      rcases Finset.mem_sdiff.mp hg with ⟨hgH, hgnot⟩
      have hvfix : ∀ v, inc g v → swapFun c v = v := by
        intro v hgv
        refine swapFun_apply_fix c ?_ ?_
        · rintro ⟨e, hev⟩
          have hinc : inc g e.1.1.1 ∨ inc g e.1.1.2 := by
            rcases hev with rfl | rfl; exact Or.inl hgv; exact Or.inr hgv
          exact hgnot ((Finset.mem_filter.mp e.2).2.2 g hgH hinc ▸ e.2)
        · rintro ⟨e, hfv⟩
          rcases (Finset.mem_filter.mp (hLsub (c.1 e).2)).2 with ⟨_, h1, h2⟩
          rcases hfv with rfl | rfl
          · exact (Finset.mem_filter.mp h1).2 g hgH hgv
          · exact (Finset.mem_filter.mp h2).2 g hgH hgv
      exact edgeImage_swapPerm_fix hM hL hML c (hvfix _ (Or.inl rfl)) (hvfix _ (Or.inr rfl))
    have himF_card : imF.card = (edges011Iso z).card := by
      rw [Finset.card_image_of_injective _ (fun a b h => c.1.injective (Subtype.ext h)),
        Finset.card_univ, Fintype.card_coe]
    have hd_keep : Disjoint (graphH1 z \ edges011Iso z) imF := by
      rw [Finset.disjoint_right]; intro f hf hmem
      rcases Finset.mem_image.mp hf with ⟨e, _, rfl⟩
      have h100 := (Finset.mem_filter.mp (hLsub (c.1 e).2)).2.1
      have hH1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hmem).1).2
      exact Bool.false_ne_true (h100.2.1.symm.trans hH1.1)
    have hkeep_card : keep.card = (graphH1 z).card := by
      rw [Finset.card_union_of_disjoint hd_keep, himF_card, Finset.card_sdiff_add_card_eq_card hMsub]
    have hkeep_sub : keep ⊆ graphH1 z' := by
      intro g hg
      rcases Finset.mem_union.mp hg with hg1 | hg2
      · have hfx := hkeep_fix g hg1
        have hH := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hg1).1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [isH1Pat]; rw [(hz' g).1, (hz' g).2.1, (hz' g).2.2, hfx]; exact hH
      · rcases Finset.mem_image.mp hg2 with ⟨e, _, rfl⟩
        have him := edgeImage_swapPerm_L hM hL hML c e
        have h100 := (Finset.mem_filter.mp (hLsub (c.1 e).2)).2.1
        have h011 := (Finset.mem_filter.mp e.2).2.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [isH1Pat]; rw [(hz' (c.1 e).1).1, (hz' (c.1 e).1).2.1, him]
        exact ⟨h011.2.1, Or.inl h100.1⟩
    have hw_eq := weightW_change_1 z z' (fun e => (hz' e).1) (fun e => (hz' e).2.2)
    have hH_le : (graphH1 z).card ≤ (graphH1 z').card :=
      hkeep_card ▸ Finset.card_le_card hkeep_sub
    have hw_le : weightW z ≤ weightW z' := by omega
    have hA1_card : A1.card = weightW z' - weightW z := by
      have hs : A1.card + keep.card = (graphH1 z').card := Finset.card_sdiff_add_card_eq_card hkeep_sub
      rw [hkeep_card] at hs; omega
    have hsdiff_eq : graphH1 z' \ A1 = keep := by
      ext g; simp only [A1, Finset.mem_sdiff]
      exact ⟨fun ⟨h1, h2⟩ => by_contra fun hk => h2 ⟨h1, hk⟩,
             fun hk => ⟨hkeep_sub hk, fun ⟨_, hnk⟩ => hnk hk⟩⟩
    have himF_iso : imF ⊆ isoEdges (graphH1 z' \ A1) := by
      rw [hsdiff_eq]
      intro f hf
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hf, fun g hg hinc => ?_⟩
      rcases Finset.mem_image.mp hf with ⟨e, _, rfl⟩
      rcases Finset.mem_union.mp hg with hg1 | hg2
      · exfalso
        have hgH := (Finset.mem_sdiff.mp hg1).1
        rcases (Finset.mem_filter.mp (hLsub (c.1 e).2)).2 with ⟨_, hv1, hv2⟩
        rcases hinc with h1 | h2
        · exact (Finset.mem_filter.mp hv1).2 g hgH h1
        · exact (Finset.mem_filter.mp hv2).2 g hgH h2
      · rcases Finset.mem_image.mp hg2 with ⟨e', _, rfl⟩
        by_contra hne
        rcases hinc with h1 | h2
        · exact hL _ (c.1 e').2 _ (c.1 e).2 hne _ ⟨h1, Or.inl rfl⟩
        · exact hL _ (c.1 e').2 _ (c.1 e).2 hne _ ⟨h2, Or.inr rfl⟩
    have hH2_sub : graphH2Base z ⊆ graphH2 z' := by
      intro g hg
      rcases Finset.mem_sdiff.mp hg with ⟨hgH2, hgnot⟩
      have hp := (Finset.mem_filter.mp hgH2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [isH2Pat]; rw [(hz' g).1, (hz' g).2.1, (hz' g).2.2]
      refine ⟨hp.1, ?_⟩
      rcases hp.2 with h0 | h1
      · exact Or.inl h0
      · have hgH1 : g ∈ graphH1 z \ edges011Iso z :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, Or.inr hp.1⟩, hgnot⟩
        rw [hkeep_fix g hgH1]; exact Or.inr h1
    exact ⟨hw_le, Finset.sdiff_subset, hA1_card, himF_iso, himF_card, hH2_sub⟩
  exact hgen _ (pull_updAlign0 G π τ)

/-- First-moment bound on accidental new `H₂` edges over uniform `c : SwapChoice Mset Lset`. -/
def accBound : ℕ := 37000000

/-- Helper for `step1_good_choices_card`: counting swaps sending `g = {x, y}` with fixed `y`
and moved `x` onto an edge of `graphCoord z 1`. -/
lemma edge_inc_other_swap {n : ℕ} {Mset Lset : Finset (Edge n)}
    (hM : IsEdgeMatching Mset) (hL : IsEdgeMatching Lset)
    (hML : ∀ e ∈ Mset, ∀ f ∈ Lset, edgesDisjoint e f)
    (c : SwapChoice Mset Lset) (g : Edge n) (x y : Fin n)
    (hxy : (g.1.1 = x ∧ g.1.2 = y) ∨ (g.1.1 = y ∧ g.1.2 = x))
    (hcy : swapFun c y = y) :
    let h := edgeImage (swapPerm hM hL hML c) g
    inc h y ∧ (if h.1.1 = y then h.1.2 else h.1.1) = swapFun c x := by
  intro h
  have hxy_ne : x ≠ y := by
    rcases hxy with ⟨a, b⟩ | ⟨a, b⟩
    · exact a ▸ b ▸ g.2.ne
    · exact a ▸ b ▸ g.2.ne.symm
  have hcx_ne_y : swapFun c x ≠ y := fun heq =>
    hxy_ne ((swapPerm hM hL hML c).injective (heq.trans hcy.symm))
  have hh_val : h.1 = (min (swapFun c x) y, max (swapFun c x) y) := by
    change (min (swapFun c g.1.1) (swapFun c g.1.2),
      max (swapFun c g.1.1) (swapFun c g.1.2)) = _
    rcases hxy with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b, hcy]
    · rw [a, b, hcy, min_comm, max_comm]
  have hh1 : h.1.1 = min (swapFun c x) y := congr_arg Prod.fst hh_val
  have hh2 : h.1.2 = max (swapFun c x) y := congr_arg Prod.snd hh_val
  rcases lt_or_gt_of_ne hcx_ne_y with hlt | hgt
  · have h1 : h.1.1 = swapFun c x := hh1.trans (min_eq_left (le_of_lt hlt))
    have h2 : h.1.2 = y := hh2.trans (max_eq_right (le_of_lt hlt))
    refine ⟨Or.inr h2, ?_⟩
    rw [if_neg (h1.symm ▸ hcx_ne_y), h1]
  · have h1 : h.1.1 = y := hh1.trans (min_eq_right (le_of_lt hgt))
    have h2 : h.1.2 = swapFun c x := hh2.trans (max_eq_left (le_of_lt hgt))
    refine ⟨Or.inl h1, ?_⟩
    rw [if_pos h1, h2]

lemma step1_bound1_inc1 {n : ℕ} {Mset Lset : Finset (Edge n)}
    (hL : IsEdgeMatching Lset) (e : Mset) (u : Fin n) :
    Lset.card * (cfilter (Finset.univ : Finset (SwapChoice Mset Lset)) fun c =>
      inc (c.1 e).1 u).card ≤ Fintype.card (SwapChoice Mset Lset) := by
  by_cases hu : ∃ f : Lset, inc f.1 u
  · rcases hu with ⟨f, hfu⟩
    have hcl : (cfilter (Finset.univ : Finset (SwapChoice Mset Lset)) fun c =>
        inc (c.1 e).1 u).card ≤
        (cfilter (Finset.univ : Finset (SwapChoice Mset Lset)) fun c => c.1 e = f).card :=
      card_filter_le_dec _ _ (fun _ => Classical.propDecidable _)
        (fun _ => Classical.propDecidable _) fun c hc => by
          by_contra hne
          exact hL (c.1 e).1 (c.1 e).2 f.1 f.2 (Subtype.coe_ne_coe.mpr hne) u ⟨hc, hfu⟩
    exact le_trans (Nat.mul_le_mul_left Lset.card hcl)
      (le_of_eq (@card_swapChoice_fix1 _ _ _ e f (fun _ => Classical.propDecidable _)))
  · have hem : (cfilter (Finset.univ : Finset (SwapChoice Mset Lset)) fun c =>
        inc (c.1 e).1 u) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun c hc => hu ⟨c.1 e, (mem_cfilter.mp hc).2⟩
    rw [hem, Finset.card_empty, mul_zero]; exact Nat.zero_le _

lemma step1_bound1_aux {n : ℕ} (z : EdgePatterns n 2)
    {Mset Lset : Finset (Edge n)} (hM : IsEdgeMatching Mset) (hL : IsEdgeMatching Lset)
    (hML : ∀ e ∈ Mset, ∀ f ∈ Lset, edgesDisjoint e f)
    (g : Edge n) (x y : Fin n)
    (hxy : (g.1.1 = x ∧ g.1.2 = y) ∨ (g.1.1 = y ∧ g.1.2 = x))
    (hMLx : (∃ e : Mset, inc e.1 x) ∨ (∃ f : Lset, inc f.1 x)) :
    Lset.card * (Finset.univ.filter fun c : SwapChoice Mset Lset =>
      swapFun c y = y ∧ swapFun c x ≠ x ∧
      z (edgeImage (swapPerm hM hL hML c) g) 1 = true).card ≤
      degCoord z 1 y * Fintype.card (SwapChoice Mset Lset) := by
  let L := Lset.card
  let total := Fintype.card (SwapChoice Mset Lset)
  have hL_uniq : ∀ v (f1 f2 : Lset), inc f1.1 v → inc f2.1 v → f1 = f2 := fun v f1 f2 a b => by
    by_contra hne; exact hL f1.1 f1.2 f2.1 f2.2 (Subtype.coe_ne_coe.mpr hne) v ⟨a, b⟩
  have hML_not : ∀ v, ¬ ((∃ e : Mset, inc e.1 v) ∧ (∃ f : Lset, inc f.1 v)) :=
    fun v ⟨⟨e, he⟩, ⟨f, hf⟩⟩ => hML e.1 e.2 f.1 f.2 v ⟨he, hf⟩
  let N1y := Finset.univ.filter fun h : Edge n => z h 1 = true ∧ inc h y
  have hinc_pair : ∀ c : SwapChoice Mset Lset, swapFun c y = y →
      ∃ h : Edge n, edgeImage (swapPerm hM hL hML c) g = h ∧
        inc h y ∧ (if h.1.1 = y then h.1.2 else h.1.1) = swapFun c x :=
    fun c hcy => ⟨_, rfl, edge_inc_other_swap hM hL hML c g x y hxy hcy⟩
  let LHS := cfilter (Finset.univ : Finset (SwapChoice Mset Lset)) fun c =>
    swapFun c y = y ∧ swapFun c x ≠ x ∧ z (edgeImage (swapPerm hM hL hML c) g) 1 = true
  have hLHS : (Finset.univ.filter fun c : SwapChoice Mset Lset =>
      swapFun c y = y ∧ swapFun c x ≠ x ∧
        z (edgeImage (swapPerm hM hL hML c) g) 1 = true).card = LHS.card :=
    card_filter_eq_dec _ _ _ (fun _ => Classical.propDecidable _) (fun _ => Iff.rfl)
  rw [hLHS]
  rcases hMLx with ⟨e, hex⟩ | ⟨f, hfx⟩
  · let F1 (h : Edge n) : Finset (SwapChoice Mset Lset) :=
      cfilter Finset.univ fun c => inc (c.1 e).1 (if h.1.1 = y then h.1.2 else h.1.1)
    have hcov : LHS.card ≤ ∑ h ∈ N1y, (F1 h).card :=
      card_le_sum_of_forall LHS N1y F1 fun c hc => by
        rcases (mem_cfilter.mp hc).2 with ⟨hcy, _, hz1⟩
        rcases hinc_pair c hcy with ⟨h, hhd, hhy, hhx⟩
        rw [hhd] at hz1
        refine ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1, hhy⟩,
          mem_cfilter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [hhx, swapFun_apply_M hM c e hex]
        exact (pairVertex_inv e.1 (c.1 e).1 (c.2 e) hex).2
    have h1 := Nat.mul_le_mul_left L hcov
    rw [Finset.mul_sum] at h1
    refine le_trans h1 (le_trans
      (Finset.sum_le_sum fun h _ => step1_bound1_inc1 hL e (if h.1.1 = y then h.1.2 else h.1.1)) ?_)
    rw [Finset.sum_const, smul_eq_mul]; rfl
  · let Q2 (h : Edge n) (c : SwapChoice Mset Lset) : Prop :=
      ∃ e : Mset, c.1 e = f ∧ inc e.1 (if h.1.1 = y then h.1.2 else h.1.1)
    let F2 (h : Edge n) : Finset (SwapChoice Mset Lset) := cfilter Finset.univ (Q2 h)
    have hcov : LHS.card ≤ ∑ h ∈ N1y, (F2 h).card :=
      card_le_sum_of_forall LHS N1y F2 fun c hc => by
      rcases (mem_cfilter.mp hc).2 with ⟨hcy, hcx_ne, hz1⟩
      obtain ⟨e, hef⟩ : ∃ e : Mset, c.1 e = f := by
        by_contra hno; push Not at hno; apply hcx_ne
        refine swapFun_apply_fix c (fun hm => hML_not x ⟨hm, ⟨f, hfx⟩⟩) ?_
        rintro ⟨e, hex'⟩; exact hno e (hL_uniq x (c.1 e) f hex' hfx)
      rcases hinc_pair c hcy with ⟨h, hhd, hhy, hhx⟩
      rw [hhd] at hz1
      have hfx' : inc (c.1 e).1 x := hef.symm ▸ hfx
      have hiu : inc e.1 (if h.1.1 = y then h.1.2 else h.1.1) := by
        rw [hhx, swapFun_apply_L hL hML c e hfx']
        exact (pairVertex_inv (c.1 e).1 e.1 (c.2 e) hfx').2
      have hhN : h ∈ N1y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1, hhy⟩
      have hcF : c ∈ F2 h := mem_cfilter.mpr ⟨Finset.mem_univ _, e, hef, hiu⟩
      exact ⟨h, hhN, hcF⟩
    have hterm : ∀ h ∈ N1y, L * (F2 h).card ≤ total := by
      intro h _
      set u := if h.1.1 = y then h.1.2 else h.1.1
      by_cases hu : ∃ e : Mset, inc e.1 u
      · rcases hu with ⟨e, heu⟩
        let Fix := @Finset.filter (SwapChoice Mset Lset) (fun c => c.1 e = f)
          (fun c => Classical.propDecidable (c.1 e = f)) Finset.univ
        have hcl : (F2 h).card ≤ Fix.card :=
          card_filter_le_dec (Q2 h) _ (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _)
            fun c ⟨e', he'f, he'u⟩ => by
              have hee : e' = e := by
                by_contra hne; exact hM e'.1 e'.2 e.1 e.2 (Subtype.coe_ne_coe.mpr hne) u ⟨he'u, heu⟩
              exact hee ▸ he'f
        exact le_trans (Nat.mul_le_mul_left L hcl)
          (le_of_eq (@card_swapChoice_fix1 _ _ _ e f (fun c => Classical.propDecidable _)))
      · have hem : F2 h = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun c hc => by
            rcases (mem_cfilter.mp hc).2 with ⟨e', _, he'u⟩; exact hu ⟨e', he'u⟩
        rw [hem, Finset.card_empty, mul_zero]; exact Nat.zero_le _
    have h1 := Nat.mul_le_mul_left L hcov
    rw [Finset.mul_sum] at h1
    have h2 : (∑ h ∈ N1y, L * (F2 h).card) ≤ N1y.card * total := by
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [Finset.sum_const, smul_eq_mul]
    exact le_trans h1 h2

lemma step1_bad_imp {n : ℕ} (z : EdgePatterns n 2) (hM : IsEdgeMatching (edges011Iso z))
    {Lset : Finset (Edge n)} (hL : IsEdgeMatching Lset)
    (hML : ∀ e ∈ edges011Iso z, ∀ f ∈ Lset, edgesDisjoint e f)
    (c : SwapChoice (edges011Iso z) Lset) (z' : EdgePatterns n 2)
    (hz' : ∀ e, z' e 0 = z e 0 ∧ z' e 1 = z (edgeImage (swapPerm hM hL hML c) e) 1 ∧ z' e 2 = z e 2)
    {g : Edge n} (hg : g ∈ graphH2 z' \ graphH2Base z) :
    z g 0 = false ∧ z g 2 = true ∧ z (edgeImage (swapPerm hM hL hML c) g) 1 = true ∧
      (swapFun c g.1.1 ≠ g.1.1 ∨ swapFun c g.1.2 ≠ g.1.2) := by
  rcases Finset.mem_sdiff.mp hg with ⟨hgH2', hgnot⟩
  have hp := (Finset.mem_filter.mp hgH2').2
  have hz2 : z g 2 = true := (hz' g).2.2.symm.trans hp.1
  have h0 : z g 0 = false := by
    rcases Bool.dichotomy (z g 0) with h | h
    · exact h
    · exfalso; apply hgnot
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2, Or.inl h⟩, ?_⟩
      intro hiso; exact Bool.false_ne_true ((Finset.mem_filter.mp hiso).2.1.1.symm.trans h)
  have h1 : z (edgeImage (swapPerm hM hL hML c) g) 1 = true := by
    rcases hp.2 with hh | hh
    · exact absurd (h0.symm.trans ((hz' g).1.symm.trans hh)) Bool.false_ne_true
    · exact (hz' g).2.1.symm.trans hh
  refine ⟨h0, hz2, h1, ?_⟩
  by_contra hboth; push Not at hboth
  have hfx : edgeImage (swapPerm hM hL hML c) g = g :=
    edgeImage_swapPerm_fix hM hL hML c hboth.1 hboth.2
  rw [hfx] at h1
  apply hgnot
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2, Or.inr h1⟩, ?_⟩
  intro hiso
  have hm := swapFun_apply_M hM c ⟨g, hiso⟩ (Or.inl rfl)
  have hinL := (pairVertex_inv g (c.1 ⟨g, hiso⟩).1 (c.2 ⟨g, hiso⟩) (Or.inl rfl)).2
  rw [hboth.1] at hm
  exact hML g hiso (c.1 ⟨g, hiso⟩).1 (c.1 ⟨g, hiso⟩).2 g.1.1 ⟨Or.inl rfl, hm ▸ hinL⟩

lemma card_swapChoice_inc2_le {n : ℕ} {Mset Lset : Finset (Edge n)}
    (hL : IsEdgeMatching Lset) {e1 e2 : Mset} (he : e1 ≠ e2) (x y : Fin n) :
    Lset.card * (Lset.card - 1) *
      (cfilter (Finset.univ : Finset (SwapChoice Mset Lset)) fun c =>
        inc (c.1 e1).1 x ∧ inc (c.1 e2).1 y).card ≤
      Fintype.card (SwapChoice Mset Lset) := by
  let FA := cfilter (Finset.univ : Finset (SwapChoice Mset Lset)) fun c =>
    inc (c.1 e1).1 x ∧ inc (c.1 e2).1 y
  have hLu : ∀ v (f1 f2 : Lset), inc f1.1 v → inc f2.1 v → f1 = f2 := fun v f1 f2 a b => by
    by_contra hne; exact hL f1.1 f1.2 f2.1 f2.2 (Subtype.coe_ne_coe.mpr hne) v ⟨a, b⟩
  by_cases hx : ∃ f : Lset, inc f.1 x
  · by_cases hy : ∃ f : Lset, inc f.1 y
    · rcases hx with ⟨f1, hf1⟩; rcases hy with ⟨f2, hf2⟩
      by_cases hff : f1 = f2
      · have hcl : FA.card ≤ (cfilter Finset.univ fun c : SwapChoice Mset Lset =>
            False).card := Finset.card_le_card fun c hc => by
          rcases (mem_cfilter.mp hc).2 with ⟨a, b⟩
          exact absurd (c.1.injective ((hLu x _ f1 a hf1).trans
            (hff.trans (hLu y _ f2 b hf2).symm))) he
        have hem : (cfilter Finset.univ fun _ : SwapChoice Mset Lset => False) = ∅ := by
          ext c; simp [mem_cfilter]
        rw [hem, Finset.card_empty, Nat.le_zero] at hcl
        rw [hcl, mul_zero]; exact Nat.zero_le _
      · let Fix2 := cfilter (Finset.univ : Finset (SwapChoice Mset Lset)) fun c =>
          c.1 e1 = f1 ∧ c.1 e2 = f2
        have hsub : FA ⊆ Fix2 := fun c hc => by
          rcases (mem_cfilter.mp hc).2 with ⟨a, b⟩
          exact mem_cfilter.mpr ⟨Finset.mem_univ _, hLu x _ f1 a hf1, hLu y _ f2 b hf2⟩
        exact le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))
          (le_of_eq (@card_swapChoice_fix2 _ _ _ _ _ he _ _ hff
            (fun _ => Classical.propDecidable _)))
    · have hem : FA = ∅ := by
        ext c; simp only [FA, mem_cfilter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; exact fun ⟨_, b⟩ => hy ⟨c.1 e2, b⟩
      change _ * _ * FA.card ≤ _
      rw [hem, Finset.card_empty, mul_zero]; exact Nat.zero_le _
  · have hem : FA = ∅ := by
      ext c; simp only [FA, mem_cfilter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; exact fun ⟨a, _⟩ => hx ⟨c.1 e1, a⟩
    change _ * _ * FA.card ≤ _
    rw [hem, Finset.card_empty, mul_zero]; exact Nat.zero_le _

lemma edgeImage_endpoints_or {n : ℕ} (τ : Equiv.Perm (Fin n)) (g : Edge n) :
    let h := edgeImage τ g
    (h.1.1 = τ g.1.1 ∧ h.1.2 = τ g.1.2) ∨ (h.1.1 = τ g.1.2 ∧ h.1.2 = τ g.1.1) := by
  rcases le_total (τ g.1.1) (τ g.1.2) with hl | hl
  · exact Or.inl ⟨min_eq_left hl, max_eq_right hl⟩
  · exact Or.inr ⟨min_eq_right hl, max_eq_left hl⟩

lemma card_swapChoice_ML_le {n : ℕ} {Mset Lset : Finset (Edge n)}
    (hM : IsEdgeMatching Mset) (hL : IsEdgeMatching Lset)
    (e1 : Mset) (f2 : Lset) (x y : Fin n) :
    Lset.card * (Lset.card - 1) *
      (cfilter (Finset.univ : Finset (SwapChoice Mset Lset)) fun c =>
        c.1 e1 ≠ f2 ∧ inc (c.1 e1).1 x ∧ ∃ e2 : Mset, c.1 e2 = f2 ∧ inc e2.1 y).card ≤
      Fintype.card (SwapChoice Mset Lset) := by
  let P12 := cfilter (Finset.univ : Finset (SwapChoice Mset Lset)) fun c =>
    c.1 e1 ≠ f2 ∧ inc (c.1 e1).1 x ∧ ∃ e2 : Mset, c.1 e2 = f2 ∧ inc e2.1 y
  change Lset.card * (Lset.card - 1) * P12.card ≤ _
  have hMu : ∀ v (a b : Mset), inc a.1 v → inc b.1 v → a = b := fun v a b ha hb => by
    by_contra hne; exact hM a.1 a.2 b.1 b.2 (Subtype.coe_ne_coe.mpr hne) v ⟨ha, hb⟩
  have hLu : ∀ v (a b : Lset), inc a.1 v → inc b.1 v → a = b := fun v a b ha hb => by
    by_contra hne; exact hL a.1 a.2 b.1 b.2 (Subtype.coe_ne_coe.mpr hne) v ⟨ha, hb⟩
  by_cases hx : ∃ f1 : Lset, inc f1.1 x
  · by_cases hy : ∃ e2 : Mset, inc e2.1 y
    · rcases hx with ⟨f1, hf1⟩; rcases hy with ⟨e2, he2⟩
      by_cases hff : f1 = f2
      · have hem : P12 = ∅ := by
          ext c; simp only [P12, mem_cfilter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]; rintro ⟨hne, h1, _⟩; exact hne (hff ▸ hLu x _ f1 h1 hf1)
        rw [hem, Finset.card_empty, mul_zero]; exact Nat.zero_le _
      · by_cases hee : e1 = e2
        · have hem : P12 = ∅ := by
            ext c; simp only [P12, mem_cfilter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]; rintro ⟨hne, _, e2', he2'f, he2'y⟩
            exact hne (hee ▸ (hMu y e2 e2' he2 he2'y) ▸ he2'f)
          rw [hem, Finset.card_empty, mul_zero]; exact Nat.zero_le _
        · let Fix2 := cfilter (Finset.univ : Finset (SwapChoice Mset Lset)) fun c =>
            c.1 e1 = f1 ∧ c.1 e2 = f2
          have hsub : P12 ⊆ Fix2 := fun c hc => by
            rcases (mem_cfilter.mp hc).2 with ⟨_, h1, e2', he2'f, he2'y⟩
            exact mem_cfilter.mpr ⟨Finset.mem_univ _, hLu x _ f1 h1 hf1,
              (hMu y e2 e2' he2 he2'y) ▸ he2'f⟩
          exact le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))
            (le_of_eq (@card_swapChoice_fix2 _ _ _ _ _ hee _ _ hff
              (fun _ => Classical.propDecidable _)))
    · have hem : P12 = ∅ := by
        ext c; simp only [P12, mem_cfilter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; rintro ⟨_, _, e2, _, h2⟩; exact hy ⟨e2, h2⟩
      rw [hem, Finset.card_empty, mul_zero]; exact Nat.zero_le _
  · have hem : P12 = ∅ := by
      ext c; simp only [P12, mem_cfilter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; rintro ⟨_, h1, _⟩; exact hx ⟨c.1 e1, h1⟩
    rw [hem, Finset.card_empty, mul_zero]; exact Nat.zero_le _

lemma card_swapChoice_LL_le {n : ℕ} {Mset Lset : Finset (Edge n)}
    (hM : IsEdgeMatching Mset) {f1 f2 : Lset} (hff : f1 ≠ f2) (x y : Fin n) :
    Lset.card * (Lset.card - 1) *
      (cfilter (Finset.univ : Finset (SwapChoice Mset Lset)) fun c =>
        (∃ e1 : Mset, c.1 e1 = f1 ∧ inc e1.1 x) ∧
        (∃ e2 : Mset, c.1 e2 = f2 ∧ inc e2.1 y)).card ≤
      Fintype.card (SwapChoice Mset Lset) := by
  let PLL := cfilter (Finset.univ : Finset (SwapChoice Mset Lset)) fun c =>
    (∃ e1 : Mset, c.1 e1 = f1 ∧ inc e1.1 x) ∧ (∃ e2 : Mset, c.1 e2 = f2 ∧ inc e2.1 y)
  change Lset.card * (Lset.card - 1) * PLL.card ≤ _
  have hMu : ∀ v (a b : Mset), inc a.1 v → inc b.1 v → a = b := fun v a b ha hb => by
    by_contra hne; exact hM a.1 a.2 b.1 b.2 (Subtype.coe_ne_coe.mpr hne) v ⟨ha, hb⟩
  by_cases hx : ∃ e1 : Mset, inc e1.1 x
  · by_cases hy : ∃ e2 : Mset, inc e2.1 y
    · rcases hx with ⟨e1, he1⟩; rcases hy with ⟨e2, he2⟩
      by_cases hee : e1 = e2
      · have hem : PLL = ∅ := by
          ext c; simp only [PLL, mem_cfilter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]; rintro ⟨⟨e1', h1f, h1x⟩, ⟨e2', h2f, h2y⟩⟩
          apply hff
          rw [← h1f, ← h2f, ← hMu x e1 e1' he1 h1x, ← hMu y e2 e2' he2 h2y, hee]
        rw [hem, Finset.card_empty, mul_zero]; exact Nat.zero_le _
      · let Fix2 := cfilter (Finset.univ : Finset (SwapChoice Mset Lset)) fun c =>
          c.1 e1 = f1 ∧ c.1 e2 = f2
        have hsub : PLL ⊆ Fix2 := fun c hc => by
          rcases (mem_cfilter.mp hc).2 with ⟨⟨e1', h1f, h1x⟩, ⟨e2', h2f, h2y⟩⟩
          exact mem_cfilter.mpr ⟨Finset.mem_univ _,
            (hMu x e1 e1' he1 h1x) ▸ h1f, (hMu y e2 e2' he2 h2y) ▸ h2f⟩
        exact le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))
          (le_of_eq (@card_swapChoice_fix2 _ _ _ _ _ hee _ _ hff
            (fun _ => Classical.propDecidable _)))
    · have hem : PLL = ∅ := by
        ext c; simp only [PLL, mem_cfilter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; rintro ⟨_, e2, _, h2⟩; exact hy ⟨e2, h2⟩
      rw [hem, Finset.card_empty, mul_zero]; exact Nat.zero_le _
  · have hem : PLL = ∅ := by
      ext c; simp only [PLL, mem_cfilter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; rintro ⟨⟨e1, _, h1⟩, _⟩; exact hx ⟨e1, h1⟩
    rw [hem, Finset.card_empty, mul_zero]; exact Nat.zero_le _

lemma sum_pair_card_bound {α β : Type*} (S : Finset α) (G1 : Finset β)
    (F1 F2 : β → Finset α) (k total : ℕ)
    (hcov : ∀ c ∈ S, ∃ h ∈ G1, c ∈ F1 h ∨ c ∈ F2 h)
    (hb1 : ∀ h ∈ G1, k * (F1 h).card ≤ total)
    (hb2 : ∀ h ∈ G1, k * (F2 h).card ≤ total) :
    k * S.card ≤ 2 * G1.card * total := by
  have hc := card_le_sum_add_of_forall S G1 F1 F2 hcov
  calc k * S.card
      ≤ k * ∑ h ∈ G1, ((F1 h).card + (F2 h).card) := Nat.mul_le_mul_left k hc
    _ = ∑ h ∈ G1, (k * (F1 h).card + k * (F2 h).card) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Nat.mul_add _ _ _
    _ ≤ ∑ _h ∈ G1, (total + total) := Finset.sum_le_sum fun h hh => add_le_add (hb1 h hh) (hb2 h hh)
    _ = 2 * G1.card * total := by simp only [Finset.sum_const, smul_eq_mul]; ring

lemma step1_bound2_ML {n : ℕ} {Mset Lset : Finset (Edge n)}
    (hM : IsEdgeMatching Mset) (hL : IsEdgeMatching Lset)
    (hML : ∀ e ∈ Mset, ∀ f ∈ Lset, edgesDisjoint e f)
    (G1 : Finset (Edge n)) (badP : SwapChoice Mset Lset → Prop)
    (g : Edge n) (hhz1 : ∀ c, badP c → edgeImage (swapPerm hM hL hML c) g ∈ G1)
    (u v : Fin n) (huv : (g.1.1 = u ∧ g.1.2 = v) ∨ (g.1.1 = v ∧ g.1.2 = u))
    (huM : ∃ e : Mset, inc e.1 u) (hvM : ¬ ∃ e : Mset, inc e.1 v) :
    Lset.card * (Lset.card - 1) *
      (cfilter (Finset.univ : Finset (SwapChoice Mset Lset)) fun c =>
        swapFun c g.1.1 ≠ g.1.1 ∧ swapFun c g.1.2 ≠ g.1.2 ∧ badP c).card ≤
      ((Lset.card - 1) + 2 * G1.card) * Fintype.card (SwapChoice Mset Lset) := by
  let L := Lset.card
  let total := Fintype.card (SwapChoice Mset Lset)
  let Both := cfilter (Finset.univ : Finset (SwapChoice Mset Lset)) fun c =>
    swapFun c g.1.1 ≠ g.1.1 ∧ swapFun c g.1.2 ≠ g.1.2 ∧ badP c
  change L * (L - 1) * Both.card ≤ ((L - 1) + 2 * G1.card) * total
  rcases huM with ⟨e1, he1⟩
  have hmv : ∀ c : SwapChoice Mset Lset, swapFun c v ≠ v → ∃ e : Mset, inc (c.1 e).1 v :=
    fun c hne => by by_contra hnl; exact hne (swapFun_apply_fix c hvM hnl)
  by_cases hvL : ∃ f : Lset, inc f.1 v
  · rcases hvL with ⟨f2, hf2⟩
    let Fix1 := cfilter (Finset.univ : Finset (SwapChoice Mset Lset)) fun c => c.1 e1 = f2
    let Rest := cfilter Both fun c => c.1 e1 ≠ f2
    have hsp : Both.card ≤ Fix1.card + Rest.card := by
      have hpart : (cfilter Both fun c => c.1 e1 = f2).card + Rest.card = Both.card :=
        @Finset.card_filter_add_card_filter_not _ Both (fun c => c.1 e1 = f2)
          (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _)
      have h1le : (cfilter Both fun c => c.1 e1 = f2).card ≤ Fix1.card :=
        Finset.card_le_card fun c hc =>
          mem_cfilter.mpr ⟨Finset.mem_univ _, (mem_cfilter.mp hc).2⟩
      omega
    have hp1 : L * (L - 1) * Fix1.card = (L - 1) * total := by
      rw [mul_comm L (L - 1), mul_assoc]
      exact congr_arg ((L - 1) * ·)
        (@card_swapChoice_fix1 _ _ _ e1 f2 (fun _ => Classical.propDecidable _))
    let Q12 (x y : Fin n) (c : SwapChoice Mset Lset) : Prop :=
      c.1 e1 ≠ f2 ∧ inc (c.1 e1).1 x ∧ ∃ e2 : Mset, c.1 e2 = f2 ∧ inc e2.1 y
    have hq : ∀ c : SwapChoice Mset Lset, c ∈ Rest →
        ∃ h ∈ G1, Q12 h.1.1 h.1.2 c ∨ Q12 h.1.2 h.1.1 c := fun c hc => by
      rcases mem_cfilter.mp hc with ⟨hcB, hnef⟩
      rcases (mem_cfilter.mp hcB).2 with ⟨hm1, hm2, hgb⟩
      have hmv_v : swapFun c v ≠ v := by
        rcases huv with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact hm2; exact hm1
      rcases hmv c hmv_v with ⟨e2, he2'⟩
      have he2f : c.1 e2 = f2 := by
        by_contra hne
        exact hL (c.1 e2).1 (c.1 e2).2 f2.1 f2.2 (Subtype.coe_ne_coe.mpr hne) v ⟨he2', hf2⟩
      have hu1 : inc (c.1 e1).1 (swapFun c u) := by
        rw [swapFun_apply_M hM c e1 he1]; exact (pairVertex_inv _ _ _ he1).2
      have hu2 : inc e2.1 (swapFun c v) := by
        rw [swapFun_apply_L hL hML c e2 (he2f.symm ▸ hf2)]
        exact (pairVertex_inv _ _ _ (he2f.symm ▸ hf2)).2
      refine ⟨_, hhz1 c hgb, ?_⟩
      rcases edgeImage_endpoints_or (swapPerm hM hL hML c) g with ⟨p, q⟩ | ⟨p, q⟩ <;>
        rcases huv with ⟨a, b⟩ | ⟨a, b⟩
      · rw [a] at p; rw [b] at q
        exact Or.inl ⟨hnef, p.symm ▸ hu1, e2, he2f, q.symm ▸ hu2⟩
      · rw [a] at p; rw [b] at q
        exact Or.inr ⟨hnef, q.symm ▸ hu1, e2, he2f, p.symm ▸ hu2⟩
      · rw [a] at q; rw [b] at p
        exact Or.inr ⟨hnef, q.symm ▸ hu1, e2, he2f, p.symm ▸ hu2⟩
      · rw [a] at q; rw [b] at p
        exact Or.inl ⟨hnef, p.symm ▸ hu1, e2, he2f, q.symm ▸ hu2⟩
    have hp2 : L * (L - 1) * Rest.card ≤ 2 * G1.card * total :=
      sum_pair_card_bound Rest G1
        (fun h => cfilter Finset.univ (Q12 h.1.1 h.1.2))
        (fun h => cfilter Finset.univ (Q12 h.1.2 h.1.1)) (L * (L - 1)) total
        (fun c hc => by
          rcases hq c hc with ⟨h, hh, h1 | h2⟩
          · exact ⟨h, hh, Or.inl (mem_cfilter.mpr ⟨Finset.mem_univ _, h1⟩)⟩
          · exact ⟨h, hh, Or.inr (mem_cfilter.mpr ⟨Finset.mem_univ _, h2⟩)⟩)
        (fun h _ => card_swapChoice_ML_le hM hL e1 f2 h.1.1 h.1.2)
        (fun h _ => card_swapChoice_ML_le hM hL e1 f2 h.1.2 h.1.1)
    have hm := Nat.mul_le_mul_left (L * (L - 1)) hsp
    rw [Nat.mul_add, hp1] at hm; rw [add_mul]
    exact le_trans hm (Nat.add_le_add_left hp2 _)
  · have hem : Both = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hc => by
      rcases (mem_cfilter.mp hc).2 with ⟨hm1, hm2, _⟩
      have hmv_v : swapFun c v ≠ v := by
        rcases huv with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact hm2; exact hm1
      rcases hmv c hmv_v with ⟨e, he⟩; exact hvL ⟨c.1 e, he⟩
    rw [hem, Finset.card_empty, mul_zero]; exact Nat.zero_le _

lemma step1_bound2_gen {n : ℕ} {Mset Lset : Finset (Edge n)}
    (hM : IsEdgeMatching Mset) (hL : IsEdgeMatching Lset)
    (hML : ∀ e ∈ Mset, ∀ f ∈ Lset, edgesDisjoint e f)
    (G1 : Finset (Edge n)) (badP : SwapChoice Mset Lset → Prop)
    (g : Edge n) (hhz1 : ∀ c, badP c → edgeImage (swapPerm hM hL hML c) g ∈ G1)
    (hnotL1 : ∀ f ∈ Lset, f ∉ G1) (hnotLg : g ∉ Lset) :
    Lset.card * (Lset.card - 1) *
      (cfilter (Finset.univ : Finset (SwapChoice Mset Lset)) fun c =>
        swapFun c g.1.1 ≠ g.1.1 ∧ swapFun c g.1.2 ≠ g.1.2 ∧ badP c).card ≤
      ((Lset.card - 1) + 2 * G1.card) * Fintype.card (SwapChoice Mset Lset) := by
  let L := Lset.card
  let total := Fintype.card (SwapChoice Mset Lset)
  let Both := cfilter (Finset.univ : Finset (SwapChoice Mset Lset)) fun c =>
    swapFun c g.1.1 ≠ g.1.1 ∧ swapFun c g.1.2 ≠ g.1.2 ∧ badP c
  change L * (L - 1) * Both.card ≤ ((L - 1) + 2 * G1.card) * total
  have hLu : ∀ v (f1 f2 : Lset), inc f1.1 v → inc f2.1 v → f1 = f2 := fun v f1 f2 a b => by
    by_contra hne; exact hL f1.1 f1.2 f2.1 f2.2 (Subtype.coe_ne_coe.mpr hne) v ⟨a, b⟩
  have hmv : ∀ (c : SwapChoice Mset Lset) (v : Fin n), swapFun c v ≠ v →
      ¬ (∃ e : Mset, inc e.1 v) → ∃ e : Mset, inc (c.1 e).1 v := fun c v hne hnm => by
    by_contra hnl; exact hne (swapFun_apply_fix c hnm hnl)
  by_cases h1M : ∃ e : Mset, inc e.1 g.1.1
  · by_cases h2M : ∃ e : Mset, inc e.1 g.1.2
    · rcases h1M with ⟨e1, he1⟩; rcases h2M with ⟨e2, he2⟩
      by_cases heq : e1 = e2
      · subst heq
        have hg_eq : g = e1.1 := (eq_mkEdge_of_inc g.2.ne (Or.inl rfl) (Or.inr rfl)).trans
          (eq_mkEdge_of_inc g.2.ne he1 he2).symm
        have hem : Both = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hc => by
          have hm := hhz1 c (mem_cfilter.mp hc).2.2.2
          rw [hg_eq, edgeImage_swapPerm_M hM hL hML c e1] at hm
          exact hnotL1 (c.1 e1).1 (c.1 e1).2 hm
        rw [hem, Finset.card_empty, mul_zero]; exact Nat.zero_le _
      · have hq : ∀ c ∈ Both, ∃ h ∈ G1,
            (inc (c.1 e1).1 h.1.1 ∧ inc (c.1 e2).1 h.1.2) ∨
            (inc (c.1 e1).1 h.1.2 ∧ inc (c.1 e2).1 h.1.1) := fun c hc => by
          have hgb := (mem_cfilter.mp hc).2.2.2
          have hu1 : inc (c.1 e1).1 (swapFun c g.1.1) := by
            rw [swapFun_apply_M hM c e1 he1]; exact (pairVertex_inv _ _ _ he1).2
          have hu2 : inc (c.1 e2).1 (swapFun c g.1.2) := by
            rw [swapFun_apply_M hM c e2 he2]; exact (pairVertex_inv _ _ _ he2).2
          refine ⟨_, hhz1 c hgb, ?_⟩
          rcases edgeImage_endpoints_or (swapPerm hM hL hML c) g with ⟨a, b⟩ | ⟨a, b⟩
          · exact Or.inl ⟨a.symm ▸ hu1, b.symm ▸ hu2⟩
          · exact Or.inr ⟨b.symm ▸ hu1, a.symm ▸ hu2⟩
        let FA (x y : Fin n) := cfilter (Finset.univ : Finset (SwapChoice Mset Lset)) fun c =>
          inc (c.1 e1).1 x ∧ inc (c.1 e2).1 y
        have h2le : L * (L - 1) * Both.card ≤ 2 * G1.card * total :=
          sum_pair_card_bound Both G1
            (fun h => FA h.1.1 h.1.2) (fun h => FA h.1.2 h.1.1) (L * (L - 1)) total
            (fun c hc => by
              rcases hq c hc with ⟨h, hh, h1 | h2⟩
              · exact ⟨h, hh, Or.inl (mem_cfilter.mpr ⟨Finset.mem_univ _, h1⟩)⟩
              · exact ⟨h, hh, Or.inr (mem_cfilter.mpr ⟨Finset.mem_univ _, h2⟩)⟩)
            (fun h _ => card_swapChoice_inc2_le hL heq h.1.1 h.1.2)
            (fun h _ => card_swapChoice_inc2_le hL heq h.1.2 h.1.1)
        rw [add_mul]; exact le_trans h2le (Nat.le_add_left _ _)
    · exact step1_bound2_ML hM hL hML G1 badP g hhz1 g.1.1 g.1.2 (Or.inl ⟨rfl, rfl⟩) h1M h2M
  · by_cases h2M : ∃ e : Mset, inc e.1 g.1.2
    · exact step1_bound2_ML hM hL hML G1 badP g hhz1 g.1.2 g.1.1 (Or.inr ⟨rfl, rfl⟩) h2M h1M
    · by_cases h1L : ∃ f : Lset, inc f.1 g.1.1
      · by_cases h2L : ∃ f : Lset, inc f.1 g.1.2
        · rcases h1L with ⟨f1, hf1⟩; rcases h2L with ⟨f2, hf2⟩
          by_cases hff : f1 = f2
          · subst hff
            have hg_eq : g = f1.1 := (eq_mkEdge_of_inc g.2.ne (Or.inl rfl) (Or.inr rfl)).trans
              (eq_mkEdge_of_inc g.2.ne hf1 hf2).symm
            exact absurd (hg_eq ▸ f1.2) hnotLg
          · let QLL (x y : Fin n) (c : SwapChoice Mset Lset) : Prop :=
              (∃ e1 : Mset, c.1 e1 = f1 ∧ inc e1.1 x) ∧ (∃ e2 : Mset, c.1 e2 = f2 ∧ inc e2.1 y)
            have hq : ∀ c ∈ Both, ∃ h ∈ G1, QLL h.1.1 h.1.2 c ∨ QLL h.1.2 h.1.1 c :=
              fun c hc => by
                rcases (mem_cfilter.mp hc).2 with ⟨hm1, hm2, hgb⟩
                rcases hmv c g.1.1 hm1 h1M with ⟨e1, he1'⟩
                rcases hmv c g.1.2 hm2 h2M with ⟨e2, he2'⟩
                have he1f : c.1 e1 = f1 := hLu g.1.1 _ f1 he1' hf1
                have he2f : c.1 e2 = f2 := hLu g.1.2 _ f2 he2' hf2
                have hu1 : inc e1.1 (swapFun c g.1.1) := by
                  rw [swapFun_apply_L hL hML c e1 (he1f.symm ▸ hf1)]
                  exact (pairVertex_inv _ _ _ (he1f.symm ▸ hf1)).2
                have hu2 : inc e2.1 (swapFun c g.1.2) := by
                  rw [swapFun_apply_L hL hML c e2 (he2f.symm ▸ hf2)]
                  exact (pairVertex_inv _ _ _ (he2f.symm ▸ hf2)).2
                refine ⟨_, hhz1 c hgb, ?_⟩
                rcases edgeImage_endpoints_or (swapPerm hM hL hML c) g with ⟨a, b⟩ | ⟨a, b⟩
                · exact Or.inl ⟨⟨e1, he1f, a.symm ▸ hu1⟩, ⟨e2, he2f, b.symm ▸ hu2⟩⟩
                · exact Or.inr ⟨⟨e1, he1f, b.symm ▸ hu1⟩, ⟨e2, he2f, a.symm ▸ hu2⟩⟩
            have h2le : L * (L - 1) * Both.card ≤ 2 * G1.card * total :=
              sum_pair_card_bound Both G1
                (fun h => cfilter Finset.univ (QLL h.1.1 h.1.2))
                (fun h => cfilter Finset.univ (QLL h.1.2 h.1.1)) (L * (L - 1)) total
                (fun c hc => by
                  rcases hq c hc with ⟨h, hh, h1 | h2⟩
                  · exact ⟨h, hh, Or.inl (mem_cfilter.mpr ⟨Finset.mem_univ _, h1⟩)⟩
                  · exact ⟨h, hh, Or.inr (mem_cfilter.mpr ⟨Finset.mem_univ _, h2⟩)⟩)
                (fun h _ => card_swapChoice_LL_le hM hff h.1.1 h.1.2)
                (fun h _ => card_swapChoice_LL_le hM hff h.1.2 h.1.1)
            rw [add_mul]; exact le_trans h2le (Nat.le_add_left _ _)
        · have hem : Both = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hc => by
            rcases (mem_cfilter.mp hc).2 with ⟨_, hm2, _⟩
            rcases hmv c g.1.2 hm2 h2M with ⟨e, he⟩; exact h2L ⟨c.1 e, he⟩
          rw [hem, Finset.card_empty, mul_zero]; exact Nat.zero_le _
      · have hem : Both = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hc => by
          rcases (mem_cfilter.mp hc).2 with ⟨hm1, _, _⟩
          rcases hmv c g.1.1 hm1 h1M with ⟨e, he⟩; exact h1L ⟨c.1 e, he⟩
        rw [hem, Finset.card_empty, mul_zero]; exact Nat.zero_le _

lemma step1_bound2_aux {n : ℕ} (G : Observation n 2) (π : Alignment n 2)
    {Lset : Finset (Edge n)} (hLsub : Lset ⊆ edges100Cand (pull G π))
    (hL : IsEdgeMatching Lset)
    (hML : ∀ e ∈ edges011Iso (pull G π), ∀ f ∈ Lset, edgesDisjoint e f)
    (g : Edge n) (hg : g ∈ graphCoord (pull G π) 2) :
    let z := pull G π
    let hM := edges011Iso_isMatching z
    let L := Lset.card
    L * (L - 1) * (Finset.univ.filter fun c : SwapChoice (edges011Iso z) Lset =>
      swapFun c g.1.1 ≠ g.1.1 ∧ swapFun c g.1.2 ≠ g.1.2 ∧
      g ∈ graphH2 (pull G (updAlign0 π (π 0 * swapPerm hM hL hML c))) \ graphH2Base z).card ≤
      ((L - 1) + 2 * (graphCoord z 1).card) *
        Fintype.card (SwapChoice (edges011Iso z) Lset) := by
  intro z hM L
  let badP (c : SwapChoice (edges011Iso z) Lset) : Prop :=
    g ∈ graphH2 (pull G (updAlign0 π (π 0 * swapPerm hM hL hML c))) \ graphH2Base z
  have hBoth_eq : (Finset.univ.filter fun c : SwapChoice (edges011Iso z) Lset =>
      swapFun c g.1.1 ≠ g.1.1 ∧ swapFun c g.1.2 ≠ g.1.2 ∧ badP c).card =
      (cfilter (Finset.univ : Finset (SwapChoice (edges011Iso z) Lset)) fun c =>
        swapFun c g.1.1 ≠ g.1.1 ∧ swapFun c g.1.2 ≠ g.1.2 ∧ badP c).card :=
    card_filter_eq_dec _ _ _ (fun _ => Classical.propDecidable _) (fun _ => Iff.rfl)
  rw [hBoth_eq]
  refine step1_bound2_gen hM hL hML (graphCoord z 1) badP g
    (fun c hgb => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (step1_bad_imp z hM hL hML c _ (pull_updAlign0 G π _) hgb).2.2.1⟩)
    (fun f hf h1 => Bool.false_ne_true
      ((Finset.mem_filter.mp (hLsub hf)).2.1.2.1.symm.trans (Finset.mem_filter.mp h1).2))
    (fun hL' => Bool.false_ne_true
      ((Finset.mem_filter.mp (hLsub hL')).2.1.2.2.symm.trans (Finset.mem_filter.mp hg).2))

lemma step1_good_choices_card {n : ℕ} (hn : 10000 ≤ n) (G : Observation n 2) (π : Alignment n 2)
    (hG1 : (graphCoord (pull G π) 1).card ≤ 100 * n)
    (hG2 : (graphCoord (pull G π) 2).card ≤ 100 * n)
    (hdeg : (∑ v : Fin n, degCoord (pull G π) 1 v * degCoord (pull G π) 2 v) ≤ 1000 * n)
    {Lset : Finset (Edge n)} (hLsub : Lset ⊆ edges100Cand (pull G π))
    (hL : IsEdgeMatching Lset)
    (hML : ∀ e ∈ edges011Iso (pull G π), ∀ f ∈ Lset, edgesDisjoint e f)
    (hLge : n / 25 ≤ Lset.card) :
    let z := pull G π
    let hM := edges011Iso_isMatching z
    let total := Fintype.card (SwapChoice (edges011Iso z) Lset)
    let Mid := Finset.univ.filter fun c : SwapChoice (edges011Iso z) Lset =>
      (graphH2 (pull G (updAlign0 π (π 0 * swapPerm hM hL hML c))) \ graphH2Base z).card ≤
        2 * accBound
    total ≤ 2 * Mid.card := by
  intro z hM total Mid
  let Mset := edges011Iso z
  let L := Lset.card
  have hL2 : 2 ≤ L := by omega
  let badEdges (c : SwapChoice Mset Lset) : Finset (Edge n) :=
    graphH2 (pull G (updAlign0 π (π 0 * swapPerm hM hL hML c))) \ graphH2Base z
  -- Bound `∑ c, (badEdges c).card ≤ accBound * total`
  suffices hsum : (∑ c : SwapChoice Mset Lset, (badEdges c).card) ≤ accBound * total by
    have hcompl : (2 * accBound + 1) * (Finset.univ \ Mid).card ≤
        ∑ c : SwapChoice Mset Lset, (badEdges c).card := by
      calc (2 * accBound + 1) * (Finset.univ \ Mid).card
          = ∑ _c ∈ Finset.univ \ Mid, (2 * accBound + 1) := by simp [mul_comm]
        _ ≤ ∑ c ∈ Finset.univ \ Mid, (badEdges c).card := Finset.sum_le_sum fun c hc => by
            have hnm : c ∉ Mid := (Finset.mem_sdiff.mp hc).2
            have hgt : ¬ (badEdges c).card ≤ 2 * accBound := fun hle =>
              hnm (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hle⟩)
            omega
        _ ≤ ∑ c : SwapChoice Mset Lset, (badEdges c).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have htot_eq : (Finset.univ \ Mid).card + Mid.card = total :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Mid)
    have h1 : (2 * accBound + 1) * (Finset.univ \ Mid).card ≤ accBound * total :=
      le_trans hcompl hsum
    simp only [accBound] at h1
    omega
  -- Swap sum order: `∑ g ∈ graphCoord z 2, #{c | g ∈ badEdges c}`
  have hsub_G2 : ∀ c, badEdges c ⊆ graphCoord z 2 := by
    intro c g hg
    have hH2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hg).1).2
    have hz' := pull_updAlign0 G π (swapPerm hM hL hML c) g
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'.2.2.symm.trans hH2.1⟩
  have hswap : (∑ c : SwapChoice Mset Lset, (badEdges c).card) =
      ∑ g ∈ graphCoord z 2, (Finset.univ.filter fun c => g ∈ badEdges c).card := by
    have : ∀ c, (badEdges c).card = ∑ g ∈ graphCoord z 2, if g ∈ badEdges c then 1 else 0 := by
      intro c; rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (hsub_G2 c)]
    simp_rw [this]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ => (Finset.card_filter _ _).symm
  rw [hswap]
  -- Classify vertices: in `V(Mset)`, in `V(Lset)`, or outside both (fixed by every `c`)
  let inM (v : Fin n) : Prop := ∃ e : Mset, inc e.1 v
  let inL (v : Fin n) : Prop := ∃ f : Lset, inc f.1 v
  have hM_uniq : ∀ v (e1 e2 : Mset), inc e1.1 v → inc e2.1 v → e1 = e2 := by
    intro v e1 e2 h1 h2; by_contra hne
    exact hM _ e1.2 _ e2.2 (Subtype.coe_ne_coe.mpr hne) v ⟨h1, h2⟩
  have hL_uniq : ∀ v (f1 f2 : Lset), inc f1.1 v → inc f2.1 v → f1 = f2 := by
    intro v f1 f2 h1 h2; by_contra hne
    exact hL _ f1.2 _ f2.2 (Subtype.coe_ne_coe.mpr hne) v ⟨h1, h2⟩
  have hML_not : ∀ v, ¬ (inM v ∧ inL v) := fun v ⟨⟨e, he⟩, ⟨f, hf⟩⟩ => hML _ e.2 _ f.2 v ⟨he, hf⟩
  have hbad_imp : ∀ c g, g ∈ badEdges c →
      z g 0 = false ∧ z g 2 = true ∧ z (edgeImage (swapPerm hM hL hML c) g) 1 = true ∧
        (swapFun c g.1.1 ≠ g.1.1 ∨ swapFun c g.1.2 ≠ g.1.2) :=
    fun c _ hg => step1_bad_imp z hM hL hML c _ (pull_updAlign0 G π _) hg
  have h1end : ∀ (g : Edge n) (x y : Fin n),
      ((g.1.1 = x ∧ g.1.2 = y) ∨ (g.1.1 = y ∧ g.1.2 = x)) →
      (inM x ∨ inL x) →
      L * (Finset.univ.filter fun c : SwapChoice Mset Lset =>
        swapFun c y = y ∧ g ∈ badEdges c).card ≤ degCoord z 1 y * total := by
    intro g x y hxy hMLx
    refine le_trans (Nat.mul_le_mul_left L (card_filter_le_of_imp _ _ fun c ⟨hcy, hgb⟩ => ?_))
      (step1_bound1_aux z hM hL hML g x y hxy hMLx)
    rcases hbad_imp c g hgb with ⟨_, _, hz1, hmv⟩
    have hcx : swapFun c x ≠ x := by
      rcases hxy with ⟨a, b⟩ | ⟨a, b⟩
      · rw [a, b] at hmv; exact hmv.resolve_right (fun h => h hcy)
      · rw [a, b] at hmv; exact hmv.resolve_left (fun h => h hcy)
    exact ⟨hcy, hcx, hz1⟩
  -- Bound both-ends-moved case: for any `g ∈ graphCoord z 2`,
  have h2end : ∀ g ∈ graphCoord z 2,
      L * (L - 1) * (Finset.univ.filter fun c : SwapChoice Mset Lset =>
        swapFun c g.1.1 ≠ g.1.1 ∧ swapFun c g.1.2 ≠ g.1.2 ∧ g ∈ badEdges c).card ≤
        ((L - 1) + 2 * (graphCoord z 1).card) * total :=
    fun g hg => step1_bound2_aux G π hLsub hL hML g hg
  have hper_g : ∀ g ∈ graphCoord z 2,
      L * (L - 1) * (Finset.univ.filter fun c : SwapChoice Mset Lset => g ∈ badEdges c).card ≤
        ((L - 1) * (degCoord z 1 g.1.1 + degCoord z 1 g.1.2) +
          ((L - 1) + 2 * (graphCoord z 1).card)) * total := by
    intro g hg
    let F1 := Finset.univ.filter fun c : SwapChoice Mset Lset =>
      swapFun c g.1.2 = g.1.2 ∧ g ∈ badEdges c
    let F2 := Finset.univ.filter fun c : SwapChoice Mset Lset =>
      swapFun c g.1.1 = g.1.1 ∧ g ∈ badEdges c
    let Fb := Finset.univ.filter fun c : SwapChoice Mset Lset =>
      swapFun c g.1.1 ≠ g.1.1 ∧ swapFun c g.1.2 ≠ g.1.2 ∧ g ∈ badEdges c
    have hcov_le : (Finset.univ.filter fun c => g ∈ badEdges c).card ≤
        F1.card + F2.card + Fb.card :=
      card_filter_le_add3 _ _ _ _ fun c hgb => by
        by_cases h1 : swapFun c g.1.1 = g.1.1
        · exact Or.inr (Or.inl ⟨h1, hgb⟩)
        · by_cases h2 : swapFun c g.1.2 = g.1.2
          · exact Or.inl ⟨h2, hgb⟩
          · exact Or.inr (Or.inr ⟨h1, h2, hgb⟩)
    have hb1 : L * F1.card ≤ degCoord z 1 g.1.2 * total := by
      by_cases hm : inM g.1.1 ∨ inL g.1.1
      · exact h1end g g.1.1 g.1.2 (Or.inl ⟨rfl, rfl⟩) hm
      · have hem : F1 = ∅ := by
          ext c; simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]; rintro ⟨hc2, hgb⟩
          have hc1 : swapFun c g.1.1 = g.1.1 := swapFun_apply_fix c
            (fun h => hm (Or.inl h)) (fun ⟨e, he⟩ => hm (Or.inr ⟨c.1 e, he⟩))
          rcases (hbad_imp c g hgb).2.2.2 with h | h; exact h hc1; exact h hc2
        rw [hem, Finset.card_empty, mul_zero]; exact Nat.zero_le _
    have hb2 : L * F2.card ≤ degCoord z 1 g.1.1 * total := by
      by_cases hm : inM g.1.2 ∨ inL g.1.2
      · exact h1end g g.1.2 g.1.1 (Or.inr ⟨rfl, rfl⟩) hm
      · have hem : F2 = ∅ := by
          ext c; simp only [F2, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]; rintro ⟨hc1, hgb⟩
          have hc2 : swapFun c g.1.2 = g.1.2 := swapFun_apply_fix c
            (fun h => hm (Or.inl h)) (fun ⟨e, he⟩ => hm (Or.inr ⟨c.1 e, he⟩))
          rcases (hbad_imp c g hgb).2.2.2 with h | h; exact h hc1; exact h hc2
        rw [hem, Finset.card_empty, mul_zero]; exact Nat.zero_le _
    have hbb := h2end g hg
    have hcl : (Finset.univ.filter fun c => g ∈ badEdges c).card ≤ F1.card + F2.card + Fb.card :=
      hcov_le
    have h1' : L * (L - 1) * F1.card ≤ (L - 1) * degCoord z 1 g.1.2 * total := by
      calc L * (L - 1) * F1.card = (L - 1) * (L * F1.card) := by ring
        _ ≤ (L - 1) * (degCoord z 1 g.1.2 * total) := Nat.mul_le_mul_left _ hb1
        _ = (L - 1) * degCoord z 1 g.1.2 * total := by ring
    have h2' : L * (L - 1) * F2.card ≤ (L - 1) * degCoord z 1 g.1.1 * total := by
      calc L * (L - 1) * F2.card = (L - 1) * (L * F2.card) := by ring
        _ ≤ (L - 1) * (degCoord z 1 g.1.1 * total) := Nat.mul_le_mul_left _ hb2
        _ = (L - 1) * degCoord z 1 g.1.1 * total := by ring
    calc L * (L - 1) * (Finset.univ.filter fun c => g ∈ badEdges c).card
        ≤ L * (L - 1) * (F1.card + F2.card + Fb.card) := Nat.mul_le_mul_left _ hcl
      _ = L * (L - 1) * F1.card + L * (L - 1) * F2.card + L * (L - 1) * Fb.card := by ring
      _ ≤ (L - 1) * degCoord z 1 g.1.2 * total + (L - 1) * degCoord z 1 g.1.1 * total +
          ((L - 1) + 2 * (graphCoord z 1).card) * total := add_le_add (add_le_add h1' h2') hbb
      _ = ((L - 1) * (degCoord z 1 g.1.1 + degCoord z 1 g.1.2) +
          ((L - 1) + 2 * (graphCoord z 1).card)) * total := by ring
  -- Sum `hper_g` over `g ∈ graphCoord z 2`: note `∑_{g ∈ G2} (d1(g.1) + d1(g.2)) = ∑_v d1(v) * d2(v)`!
  have hdeg_id : (∑ g ∈ graphCoord z 2, (degCoord z 1 g.1.1 + degCoord z 1 g.1.2)) =
      ∑ v : Fin n, degCoord z 1 v * degCoord z 2 v := by
    have hrhs : ∀ v : Fin n, degCoord z 1 v * degCoord z 2 v =
        ∑ g ∈ graphCoord z 2, if inc g v then degCoord z 1 v else 0 := by
      intro v
      have : (Finset.univ.filter fun g : Edge n => z g 2 = true ∧ inc g v) =
          (graphCoord z 2).filter (fun g => inc g v) := by ext g; simp [graphCoord]
      rw [show degCoord z 2 v = ((graphCoord z 2).filter fun g => inc g v).card from
        congr_arg Finset.card this, Finset.card_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by split_ifs <;> simp
    simp_rw [hrhs]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    have : ∀ v : Fin n, inc g v ↔ v = g.1.1 ∨ v = g.1.2 := fun v => by simp [inc, eq_comm]
    simp_rw [this]
    have hsplit : ∀ v : Fin n,
        (if v = g.1.1 ∨ v = g.1.2 then degCoord z 1 v else 0) =
          (if v = g.1.1 then degCoord z 1 v else 0) +
          (if v = g.1.2 then degCoord z 1 v else 0) := by
      intro v; by_cases h1 : v = g.1.1 <;> by_cases h2 : v = g.1.2
      · exact absurd (h1.symm.trans h2) g.2.ne
      · rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, add_zero]
      · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, zero_add]
      · rw [if_neg (not_or.mpr ⟨h1, h2⟩), if_neg h1, if_neg h2, add_zero]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hLpos : 0 < L * (L - 1) := Nat.mul_pos (by omega) (by omega)
  refine Nat.le_of_mul_le_mul_left ?_ hLpos
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum hper_g) ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  refine Nat.mul_le_mul_right total ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hdeg_id, Finset.sum_const, smul_eq_mul]
  -- Bound `(L - 1) * (1000 n) + (100 n) * ((L - 1) + 200 n) ≤ 37000000 * L * (L - 1)`
  have h1 : (L - 1) * (∑ v : Fin n, degCoord z 1 v * degCoord z 2 v) ≤ (L - 1) * (1000 * n) :=
    Nat.mul_le_mul_left _ hdeg
  have h2 : (graphCoord z 2).card * ((L - 1) + 2 * (graphCoord z 1).card) ≤
      (100 * n) * ((L - 1) + 200 * n) :=
    Nat.mul_le_mul hG2 (Nat.add_le_add_left
      (by have h1' : (graphCoord z 1).card ≤ 100 * n := hG1; omega) _)
  have hnL : n ≤ 26 * L := by omega
  have hnL1 : n ≤ 26 * (L - 1) := by omega
  have h3 : 1100 * n * (L - 1) ≤ 1100 * 26 * L * (L - 1) := by nlinarith
  have h4 : 20000 * n * n ≤ 20000 * 26 * 26 * L * (L - 1) := by nlinarith
  simp only [accBound]
  nlinarith

/-- Adding a set `D` of edges spoils `IsSmallComp _ T` for at most `2 * D.card * T` vertices. -/
lemma smallComp_add_edges {n T : ℕ} (H H' : Finset (Edge n)) (_ : H ⊆ H') :
    (Finset.univ.filter fun v : Fin n => ¬ IsSmallComp H' T v).card ≤
      (Finset.univ.filter fun v : Fin n => ¬ IsSmallComp H T v).card +
        2 * (H' \ H).card * T := by
  let Extra := Finset.univ.filter fun v : Fin n => IsSmallComp H T v ∧ ¬ IsSmallComp H' T v
  have hpart : (Finset.univ.filter fun v : Fin n => ¬ IsSmallComp H' T v) ⊆
      (Finset.univ.filter fun v : Fin n => ¬ IsSmallComp H T v) ∪ Extra := fun v hv => by
    by_cases h : IsSmallComp H T v
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h,
        (Finset.mem_filter.mp hv).2⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  refine le_trans (Finset.card_le_card hpart) (le_trans (Finset.card_union_le _ _)
    (Nat.add_le_add_left ?_ _))
  -- Every `v ∈ Extra` has `compOf H v` touching some `g ∈ H' \ H`, so `v ∈ compOf H g.1.1 ∪ compOf H g.1.2`
  let Touch : Edge n → Finset (Fin n) := fun g =>
    (if IsSmallComp H T g.1.1 then compOf H g.1.1 else ∅) ∪
    (if IsSmallComp H T g.1.2 then compOf H g.1.2 else ∅)
  have hcomp_eq : ∀ u w : Fin n, Relation.ReflTransGen (hAdj H) u w → compOf H u = compOf H w := by
    intro u w huw
    have hw_u : Relation.ReflTransGen (hAdj H) w u := by
      induction huw with
      | refl => exact .refl
      | @tail a b _ hab ih => exact Relation.ReflTransGen.head (hAdj_symm H hab) ih
    ext x; simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hw_u.trans h, fun h => huw.trans h⟩
  have hcov : Extra ⊆ (H' \ H).biUnion Touch := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨hsm, hnsm⟩
    have hnot_sub : ¬ compOf H' v ⊆ compOf H v := fun hs =>
      hnsm (le_trans (Finset.card_le_card hs) hsm)
    simp only [Finset.not_subset] at hnot_sub
    rcases hnot_sub with ⟨w, hw', hwn⟩
    have hreach : Relation.ReflTransGen (hAdj H') v w := (Finset.mem_filter.mp hw').2
    clear hw'
    -- Find first step leaving `compOf H v`
    have hex : ∃ g ∈ H' \ H, g.1.1 ∈ compOf H v ∨ g.1.2 ∈ compOf H v := by
      induction hreach with
      | refl => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩) hwn
      | @tail a b _ hab ih =>
          by_cases ha : a ∈ compOf H v
          · rcases hab with ⟨hne, hgH'⟩
            have hgnotH : mkEdge a b hne ∉ H := fun hgH => hwn (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.tail ⟨hne, hgH⟩⟩)
            refine ⟨mkEdge a b hne, Finset.mem_sdiff.mpr ⟨hgH', hgnotH⟩, ?_⟩
            rcases le_total a b with hl | hl
            · left; simpa [mkEdge, min_eq_left hl] using ha
            · right; simpa [mkEdge, max_eq_left hl] using ha
          · exact ih ha
    rcases hex with ⟨g, hg, hg1 | hg2⟩
    · refine Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_union_left _ ?_⟩
      have hce := hcomp_eq v g.1.1 (Finset.mem_filter.mp hg1).2
      have hsm1 : IsSmallComp H T g.1.1 := by simpa [IsSmallComp, ← hce] using hsm
      rw [if_pos hsm1, ← hce]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
    · refine Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_union_right _ ?_⟩
      have hce := hcomp_eq v g.1.2 (Finset.mem_filter.mp hg2).2
      have hsm2 : IsSmallComp H T g.1.2 := by simpa [IsSmallComp, ← hce] using hsm
      rw [if_pos hsm2, ← hce]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
  have hTcard : ∀ g : Edge n, (Touch g).card ≤ 2 * T := by
    intro g
    refine le_trans (Finset.card_union_le _ _) ?_
    have h1 : (if IsSmallComp H T g.1.1 then compOf H g.1.1 else ∅).card ≤ T := by
      split_ifs with h; exact h; simp
    have h2 : (if IsSmallComp H T g.1.2 then compOf H g.1.2 else ∅).card ≤ T := by
      split_ifs with h; exact h; simp
    omega
  calc Extra.card ≤ ∑ g ∈ H' \ H, (Touch g).card :=
        le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ H' \ H, (2 * T) := Finset.sum_le_sum fun g _ => hTcard g
    _ = 2 * (H' \ H).card * T := by simp [Finset.sum_const, smul_eq_mul]; ring

/-- Binomial penalty sum: `∑_{d=0}^K C(K, d) * γ^{-d} ≤ exp(400)` for `K ≤ 100 * n`, `γ ≥ n / 4`. -/
lemma sum_choose_gamma_inv_le {n K : ℕ} (hn : 400 ≤ n) (hK : K ≤ 100 * n) :
    (∑ d ∈ Finset.range (K + 1), ((K.choose d : ℕ) : ℝ) * (gammaN n)⁻¹ ^ d) ≤ Real.exp 400 := by
  have hgn := gammaN_ge hn
  have hpos := gammaN_pos hn
  have h1 : (∑ d ∈ Finset.range (K + 1), ((K.choose d : ℕ) : ℝ) * (gammaN n)⁻¹ ^ d) =
      ((gammaN n)⁻¹ + 1) ^ K := by
    simpa [one_pow, mul_comm] using (add_pow ((gammaN n)⁻¹) (1 : ℝ) K).symm
  rw [h1]
  have hinv : (gammaN n)⁻¹ ≤ 4 / (n : ℝ) := by
    have h4 : (0 : ℝ) < 4 / (n : ℝ) := by positivity
    rw [inv_le_comm₀ hpos h4, inv_div]; exact hgn
  calc ((gammaN n)⁻¹ + 1) ^ K
      ≤ (4 / (n : ℝ) + 1) ^ K := pow_le_pow_left₀ (by positivity) (by linarith) K
    _ ≤ (Real.exp (4 / (n : ℝ))) ^ K :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) K
    _ = Real.exp ((K : ℝ) * (4 / (n : ℝ))) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp 400 := Real.exp_le_exp.mpr <| by
        have hK' : (K : ℝ) ≤ 100 * (n : ℝ) := by exact_mod_cast hK
        calc (K : ℝ) * (4 / (n : ℝ)) ≤ (100 * (n : ℝ)) * (4 / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hK' (by positivity)
          _ = 400 := by field_simp; try ring

def IsMid {n : ℕ} (ε0 : ℝ) (T : ℕ) (G : Observation n 2) (π0 π' : Alignment n 2) : Prop :=
  ε0 * (n : ℝ) < ((Finset.univ.filter fun v : Fin n => π' 1 v = π0 1 v).card : ℝ) ∧
  ((Finset.univ.filter fun v : Fin n => ¬ IsSmallComp (graphH2 (pull G π')) T v).card : ℝ) ≤
    (ε0 / 2) * (n : ℝ)

/-- Step 1 weighted double-counting bound. -/
lemma step1_decode_inv {n M : ℕ} {Mset Lset : Finset (Edge n)}
    (hM : IsEdgeMatching Mset) (hL : IsEdgeMatching Lset)
    (hML : ∀ e ∈ Mset, ∀ f ∈ Lset, edgesDisjoint e f)
    (c : SwapChoice Mset Lset) (ι : Fin M → Edge n) (er : Fin M → Mset)
    (her : ∀ r, (c.1 (er r)).1 = ι r) (hsurj : Function.Surjective er)
    (π0 π'0 : Equiv.Perm (Fin n)) (h0 : π'0 = π0 * swapPerm hM hL hML c) (x : Fin n) :
    π0 x = π'0 (
      if hr : ∃ r : Fin M, inc (er r).1 x then
        let r := Classical.choose hr
        pairVertex (er r).1 (ι r) (c.2 (er r)) x
      else if hr2 : ∃ r : Fin M, inc (ι r) x then
        let r := Classical.choose hr2
        pairVertex (ι r) (er r).1 (c.2 (er r)) x
      else x) := by
  have hτ : swapFun c x = (
      if hr : ∃ r : Fin M, inc (er r).1 x then
        let r := Classical.choose hr
        pairVertex (er r).1 (ι r) (c.2 (er r)) x
      else if hr2 : ∃ r : Fin M, inc (ι r) x then
        let r := Classical.choose hr2
        pairVertex (ι r) (er r).1 (c.2 (er r)) x
      else x) := by
    by_cases hr : ∃ r : Fin M, inc (er r).1 x
    · rw [dif_pos hr]
      have hr0 : inc (er (Classical.choose hr)).1 x := Classical.choose_spec hr
      rw [swapFun_apply_M hM c _ hr0, her]
    · rw [dif_neg hr]
      by_cases hr2 : ∃ r : Fin M, inc (ι r) x
      · rw [dif_pos hr2]
        have hr0 : inc (c.1 (er (Classical.choose hr2))).1 x :=
          (her _).symm ▸ Classical.choose_spec hr2
        rw [swapFun_apply_L hL hML c _ hr0, her]
      · rw [dif_neg hr2]
        refine swapFun_apply_fix c (fun ⟨e, hex⟩ => ?_) (fun ⟨e, hex⟩ => ?_)
        · obtain ⟨r, rfl⟩ := hsurj e; exact hr ⟨r, hex⟩
        · obtain ⟨r, rfl⟩ := hsurj e; exact hr2 ⟨r, her r ▸ hex⟩
  rw [← hτ, h0]
  change π0 x = π0 (swapFun c (swapFun c x))
  rw [swapFun_invol hM hL hML c x]

lemma step1_in_card_aux {n M : ℕ} (G : Observation n 2)
    (hG2_all : ∀ π : Alignment n 2, (graphCoord (pull G π) 2).card ≤ 100 * n)
    (hH1_all : ∀ π : Alignment n 2, (graphH1 (pull G π)).card ≤ 100 * n)
    (BM : Finset (Alignment n 2))
    (hBM_card : ∀ π ∈ BM, (edges011Iso (pull G π)).card = M)
    (chosenL : {p // p ∈ BM} → Finset (Edge n))
    (hchL : ∀ π : {p // p ∈ BM},
      chosenL π ⊆ edges100Cand (pull G π.1) ∧ IsEdgeMatching (chosenL π) ∧
      (∀ e ∈ edges011Iso (pull G π.1), ∀ f ∈ chosenL π, edgesDisjoint e f))
    (outSet : {p // p ∈ BM} → Finset (Alignment n 2))
    (hout_mem : ∀ (π : {p // p ∈ BM}) (π' : Alignment n 2), π' ∈ outSet π →
      ∃ c : SwapChoice (edges011Iso (pull G π.1)) (chosenL π),
        updAlign0 π.1 (π.1 0 * swapPerm (edges011Iso_isMatching (pull G π.1))
          (hchL π).2.1 (hchL π).2.2 c) = π')
    (π'0 : Alignment n 2) (d0 : ℕ) :
    (BM.attach.filter fun π => π'0 ∈ outSet π ∧
      weightW (pull G π'0) - weightW (pull G π.1) = d0).card ≤
      ((100 * n).choose d0) * 2 ^ n * (200 * n) ^ M := by
  have hin_card : ∀ (π' : Alignment n 2) (d : ℕ),
      (BM.attach.filter fun π => π' ∈ outSet π ∧
        weightW (pull G π') - weightW (pull G π.1) = d).card ≤
        ((100 * n).choose d) * 2 ^ n * (200 * n) ^ M := by
    intro π' d
    let Pre := BM.attach.filter fun π => π' ∈ outSet π ∧
      weightW (pull G π') - weightW (pull G π.1) = d
    obtain ⟨z', hz'd⟩ : ∃ z' : EdgePatterns n 2, pull G π' = z' := ⟨_, rfl⟩
    let G2' := graphCoord z' 2
    -- Encode each `π ∈ Pre` as `(A1, imF, fun i : Fin M => (e_i ∈ G2', b_i))`
    -- Cleaner: fiber over `A1 ∈ (graphH1 z').powersetCard d`, then over `imF ∈ (isoEdges (graphH1 z' \ A1)).powersetCard M`,
    -- then inject into `Fin M → G2' × Bool`!
    obtain ⟨sUpd, hsUpd⟩ : ∃ sUpd : ∀ (π : {p // p ∈ BM}),
        SwapChoice (edges011Iso (pull G π.1)) (chosenL π) → Alignment n 2,
        ∀ π c, sUpd π c = updAlign0 π.1
          (π.1 0 * swapPerm (edges011Iso_isMatching (pull G π.1)) (hchL π).2.1 (hchL π).2.2 c) :=
      ⟨_, fun _ _ => rfl⟩
    let Pfib (A1 imF : Finset (Edge n)) (π : {p // p ∈ BM}) : Prop :=
      ∃ c : SwapChoice (edges011Iso (pull G π.1)) (chosenL π),
        π' = sUpd π c ∧
        A1 = graphH1 z' \ ((graphH1 (pull G π.1) \ edges011Iso (pull G π.1)) ∪
          Finset.univ.image (fun e => (c.1 e).1)) ∧
        imF = Finset.univ.image (fun e => (c.1 e).1)
    let fib (A1 imF : Finset (Edge n)) : Finset {p // p ∈ BM} :=
      cfilter Pre (Pfib A1 imF)
    have hcov : Pre.card ≤ ∑ A1 ∈ (graphH1 z').powersetCard d,
        ∑ imF ∈ (isoEdges (graphH1 z' \ A1)).powersetCard M, (fib A1 imF).card := by
      have h1 : ∀ π ∈ Pre, ∃ A1 ∈ (graphH1 z').powersetCard d,
          ∃ imF ∈ (isoEdges (graphH1 z' \ A1)).powersetCard M, π ∈ fib A1 imF := by
        intro π hπ
        rcases (Finset.mem_filter.mp hπ).2 with ⟨hout, hd⟩
        rcases hout_mem π π' hout with ⟨c, hπ'eq⟩
        have hπM : (edges011Iso (pull G π.1)).card = M := hBM_card π.1 π.2
        have sp := hchL π
        rcases step1_swap_props G π.1 sp.1 sp.2.1 sp.2.2 c with
          ⟨_, hA1_sub, hA1_card, himF_iso, himF_card, _⟩
        rw [hπ'eq, hz'd] at hA1_sub hA1_card himF_iso
        set imF := Finset.univ.image fun e => (c.1 e).1
        set A1 := graphH1 z' \ ((graphH1 (pull G π.1) \ edges011Iso (pull G π.1)) ∪ imF)
        exact ⟨A1,
          Finset.mem_powersetCard.mpr ⟨hA1_sub, (by rw [← hz'd] at hA1_card; exact hA1_card.trans hd)⟩,
          ⟨imF,
            Finset.mem_powersetCard.mpr ⟨himF_iso, himF_card.trans hπM⟩,
            mem_cfilter.mpr ⟨hπ, c, (hsUpd π c).symm ▸ hπ'eq.symm, rfl, rfl⟩⟩⟩
      choose A1Of hA1m imFOf himFm hfibm using fun (p : {x // x ∈ Pre}) => h1 p.1 p.2
      refine le_trans (card_le_sum_of_forall Pre ((graphH1 z').powersetCard d)
        (fun A1 => cfilter Pre fun π => ∃ imF ∈ (isoEdges (graphH1 z' \ A1)).powersetCard M,
          π ∈ fib A1 imF) fun π hπ =>
          ⟨A1Of ⟨π, hπ⟩, hA1m _, mem_cfilter.mpr ⟨hπ, imFOf ⟨π, hπ⟩, himFm _, hfibm _⟩⟩)
        (Finset.sum_le_sum fun A1 _ =>
          card_le_sum_of_forall _ _ (fib A1) fun _ h => (mem_cfilter.mp h).2)
    have hfib_le : ∀ A1 imF, imF.card = M → (fib A1 imF).card ≤ (2 * G2'.card) ^ M := by
      intro A1 imF himM
      let ιeq : Fin M ≃ imF :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, himM])).symm
      let ι : Fin M → Edge n := fun r => (ιeq r).1
      have hι_inj : Function.Injective ι := fun a b h => ιeq.injective (Subtype.ext h)
      -- For each `π ∈ fib A1 imF` and `r : Fin M`, `ι r ∈ imF`, pick `e_r` with `(c.1 e_r).1 = ι r`
      have henc : ∀ π ∈ fib A1 imF, ∃ code : Fin M → G2' × Bool,
          ∀ x : Fin n, π.1 0 x = π' 0 (
            if hr : ∃ r : Fin M, inc (code r).1.1 x then
              let r := Classical.choose hr
              pairVertex (code r).1.1 (ι r) (code r).2 x
            else if hr2 : ∃ r : Fin M, inc (ι r) x then
              let r := Classical.choose hr2
              pairVertex (ι r) (code r).1.1 (code r).2 x
            else x) := by
        intro π hπ
        rcases (mem_cfilter.mp hπ).2 with ⟨c, hπ'eq0, _, himFeq⟩
        have hπ'eq := hπ'eq0.trans (hsUpd π c)
        have sp := hchL π
        have hpre : ∀ r : Fin M, ∃ e : edges011Iso (pull G π.1), (c.1 e).1 = ι r := by
          intro r
          have : ι r ∈ imF := (ιeq r).2
          rw [himFeq] at this
          rcases Finset.mem_image.mp this with ⟨e, _, he⟩; exact ⟨e, he⟩
        choose er her using hpre
        have her_bij : Function.Bijective er := by
          refine ⟨fun r1 r2 h => hι_inj ((her r1).symm.trans (h ▸ her r2)), fun e => ?_⟩
          have hm : (c.1 e).1 ∈ imF := by
            rw [himFeq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ e)
          let r : Fin M := ιeq.symm ⟨(c.1 e).1, hm⟩
          have hr : ι r = (c.1 e).1 := congr_arg Subtype.val (ιeq.apply_symm_apply ⟨(c.1 e).1, hm⟩)
          exact ⟨r, c.1.injective (Subtype.ext ((her r).trans hr))⟩
        have her_G2' : ∀ r : Fin M, (er r).1 ∈ G2' := by
          intro r
          have h011 := (Finset.mem_filter.mp (er r).2).2.1
          have hz2 : z' (er r).1 2 = pull G π.1 (er r).1 2 := by
            rw [← hz'd, hπ'eq]; rfl
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2.trans h011.2.2⟩
        refine ⟨fun r => (⟨(er r).1, her_G2' r⟩, c.2 (er r)), fun x => ?_⟩
        exact step1_decode_inv (edges011Iso_isMatching _) sp.2.1 sp.2.2 c ι er her
          her_bij.2 (π.1 0) (π' 0) (congr_fun hπ'eq 0) x
      choose codeOf hcodeOf using fun (π : {p // p ∈ fib A1 imF}) => henc π.1 π.2
      have hinj : Function.Injective codeOf := by
        intro a b hab
        apply Subtype.ext; apply Subtype.ext
        funext j; apply Equiv.ext; intro x; fin_cases j
        · change a.1.1 0 x = b.1.1 0 x
          rw [hcodeOf a x, hcodeOf b x, hab]
        · have ha : π' 1 = a.1.1 1 := by
            rcases (mem_cfilter.mp a.2).2 with ⟨c, h, _, _⟩; exact congr_fun (h.trans (hsUpd a.1 c)) 1
          have hb : π' 1 = b.1.1 1 := by
            rcases (mem_cfilter.mp b.2).2 with ⟨c, h, _, _⟩; exact congr_fun (h.trans (hsUpd b.1 c)) 1
          change a.1.1 1 x = b.1.1 1 x
          rw [← ha, ← hb]
      calc (fib A1 imF).card = (fib A1 imF).attach.card := Finset.card_attach.symm
        _ ≤ Fintype.card (Fin M → G2' × Bool) := Fintype.card_le_of_injective codeOf hinj
        _ = (2 * G2'.card) ^ M := by
            simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin, mul_comm]
    have hG2' : 2 * G2'.card ≤ 200 * n := by
      have hg2 : G2'.card ≤ 100 * n := by dsimp only [G2']; rw [← hz'd]; exact hG2_all π'
      omega
    have hch_d : ((graphH1 z').powersetCard d).card ≤ (100 * n).choose d := by
      rw [Finset.card_powersetCard]; exact Nat.choose_le_choose d ((hz'd ▸ hH1_all π'))
    have hch_M : ∀ A1, ((isoEdges (graphH1 z' \ A1)).powersetCard M).card ≤ 2 ^ n := by
      intro A1
      refine le_trans (Finset.card_le_card (fun J hJ => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hJ).1)) ?_
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by omega) (isoEdges_card_le _)
    calc Pre.card
        ≤ ∑ A1 ∈ (graphH1 z').powersetCard d,
            ∑ imF ∈ (isoEdges (graphH1 z' \ A1)).powersetCard M, (fib A1 imF).card :=
          hcov
      _ ≤ ∑ A1 ∈ (graphH1 z').powersetCard d,
            ∑ _imF ∈ (isoEdges (graphH1 z' \ A1)).powersetCard M, (200 * n) ^ M :=
          Finset.sum_le_sum fun A1 _ => Finset.sum_le_sum fun imF himF =>
            le_trans (hfib_le A1 imF (Finset.mem_powersetCard.mp himF).2)
              (Nat.pow_le_pow_left hG2' M)
      _ ≤ ∑ _A1 ∈ (graphH1 z').powersetCard d, 2 ^ n * (200 * n) ^ M :=
          Finset.sum_le_sum fun A1 _ => by
            simp only [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right _ (hch_M A1)
      _ ≤ (100 * n).choose d * 2 ^ n * (200 * n) ^ M := by
          simp only [Finset.sum_const, smul_eq_mul, mul_assoc]
          exact Nat.mul_le_mul_right _ hch_d
  exact hin_card π'0 d0

lemma weighted_bipartite_bound {α β : Type*} [DecidableEq β]
    (A : Finset α) (B : Finset β) (out : {x // x ∈ A} → Finset β)
    (wA : α → ℕ) (wB : β → ℕ) (K : ℕ) (γ : ℝ) (hγ : 0 < γ)
    (Lout : ℝ) (hinB : ℕ → ℕ)
    (hout_card : ∀ a : {x // x ∈ A}, Lout ≤ 2 * ((out a).card : ℝ))
    (hout_props : ∀ (a : {x // x ∈ A}) (b : β), b ∈ out a →
      b ∈ B ∧ wA a.1 ≤ wB b ∧ wB b - wA a.1 ≤ K)
    (hin_card : ∀ (b : β) (d : ℕ),
      (A.attach.filter fun a => b ∈ out a ∧ wB b - wA a.1 = d).card ≤ hinB d) :
    Lout * (∑ a ∈ A, γ ^ wA a) ≤
      2 * ∑ b ∈ B, ∑ d ∈ Finset.range (K + 1),
        (hinB d : ℝ) * γ⁻¹ ^ d * γ ^ wB b := by
  rw [← Finset.sum_attach A, Finset.mul_sum]
  have h1 : ∀ a : {x // x ∈ A}, Lout * γ ^ wA a.1 ≤ 2 * ∑ _b ∈ out a, γ ^ wA a.1 := fun a => by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hout_card a) (pow_nonneg hγ.le _)
  refine le_trans (Finset.sum_le_sum fun a _ => h1 a) ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h2 : ∀ a : {x // x ∈ A}, (∑ _b ∈ out a, γ ^ wA a.1) =
      ∑ b ∈ B, ∑ d ∈ Finset.range (K + 1),
        if b ∈ out a ∧ wB b - wA a.1 = d then γ⁻¹ ^ d * γ ^ wB b else 0 := by
    intro a
    rw [← Finset.sum_subset (fun b hb => (hout_props a b hb).1) (fun b _ hn => by simp [hn])]
    refine Finset.sum_congr rfl fun b hb => ?_
    rcases hout_props a b hb with ⟨_, hle, hdle⟩
    simp only [hb, true_and]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le hdle))]
    set d0 := wB b - wA a.1
    have hsp : wB b = d0 + wA a.1 := by omega
    rw [hsp, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hγ.ne', one_pow, one_mul]
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hin_card b d)) (by positivity))
    (pow_nonneg hγ.le _)

lemma step1_double_count {n T : ℕ} {ε0 : ℝ} (hε0 : 0 < ε0) (hn : 100000 ≤ n)
    (hnT : (16 * (accBound : ℝ) * (T : ℝ)) / ε0 ≤ (n : ℝ))
    (G : Observation n 2) (π0 : Alignment n 2) :
    (∑ π : Alignment n 2,
      if ε0 < overlap π0 π ∧ GoodEps ε0 T (pull G π) then (gammaN n) ^ weightW (pull G π) else 0) ≤
      (n + 1 : ℝ) * Real.exp 400 * (8 : ℝ) ^ n *
        ∑ π' : Alignment n 2,
          if IsMid ε0 T G π0 π' then (gammaN n) ^ weightW (pull G π') else 0 := by
  let B := Finset.univ.filter fun π : Alignment n 2 => ε0 < overlap π0 π ∧ GoodEps ε0 T (pull G π)
  rw [← Finset.sum_filter]
  change (∑ π ∈ B, (gammaN n) ^ weightW (pull G π)) ≤ _
  by_cases hB : B.Nonempty
  · -- Global edge counts of `G 1` and `G 2` are `≤ 100 * n` since `B` is nonempty
    rcases hB with ⟨πstar, hπstar⟩
    rcases (Finset.mem_filter.mp hπstar).2.2 with ⟨hG1s, hG2s, _⟩
    have hcard_coord : ∀ (π : Alignment n 2) (j : Fin 2),
        (graphCoord (pull G π) j.succ).card =
          (Finset.univ.filter fun e : Edge n => G j.succ e = true).card := by
      intro π j
      rw [graphCoord, Finset.card_filter, Finset.card_filter]
      exact Equiv.sum_comp (edgeImageEquiv (π j)) (fun e => if G j.succ e = true then 1 else 0)
    have hG1_all : ∀ π : Alignment n 2, (graphCoord (pull G π) 1).card ≤ 100 * n := fun π => by
      have h1 : (graphCoord (pull G π) 1).card = (Finset.univ.filter fun e => G 1 e = true).card := hcard_coord π 0
      have h2 : (graphCoord (pull G πstar) 1).card = (Finset.univ.filter fun e => G 1 e = true).card := hcard_coord πstar 0
      omega
    have hG2_all : ∀ π : Alignment n 2, (graphCoord (pull G π) 2).card ≤ 100 * n := fun π => by
      have h1 : (graphCoord (pull G π) 2).card = (Finset.univ.filter fun e => G 2 e = true).card := hcard_coord π 1
      have h2 : (graphCoord (pull G πstar) 2).card = (Finset.univ.filter fun e => G 2 e = true).card := hcard_coord πstar 1
      omega
    have hH1_all : ∀ π : Alignment n 2, (graphH1 (pull G π)).card ≤ 100 * n := fun π =>
      le_trans (Finset.card_le_card fun e he =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩) (hG1_all π)
    -- For each `π ∈ B`, choose a matching `LsetOf π` and its `Mid` image set `outSet π`
    have hexL : ∀ π : Alignment n 2, π ∈ B →
        ∃ Lset : Finset (Edge n),
          Lset ⊆ edges100Cand (pull G π) ∧
          IsEdgeMatching Lset ∧
          (∀ e ∈ edges011Iso (pull G π), ∀ f ∈ Lset, edgesDisjoint e f) ∧
          (41 * n) / 1000 ≤ Lset.card := by
      intro π hπ
      rcases (Finset.mem_filter.mp hπ).2.2 with ⟨_, _, _, _, h100, hwed, _⟩
      obtain ⟨Lset, h1, h2, h3, h4⟩ := exists_matching_100 (pull G π)
      exact ⟨Lset, h1, h2, h3, by omega⟩
    let Bmid := Finset.univ.filter fun π' : Alignment n 2 => IsMid ε0 T G π0 π'
    rw [← Finset.sum_filter]
    -- Fix `M ≤ (31 * n) / 1000` and prove the per-`M` bound `≤ exp(400) * 8^n * ∑_{Bmid} γ^W`
    have hperM : ∀ M : ℕ,
        (∑ π ∈ B.filter (fun π => (edges011Iso (pull G π)).card = M),
          (gammaN n) ^ weightW (pull G π)) ≤
          Real.exp 400 * (8 : ℝ) ^ n * ∑ π' ∈ Bmid, (gammaN n) ^ weightW (pull G π') := by
      intro M
      let BM := B.filter fun π => (edges011Iso (pull G π)).card = M
      by_cases hBM : BM.Nonempty
      · have hM_le : M ≤ (31 * n) / 1000 := by
          rcases hBM with ⟨π, hπ⟩
          rcases Finset.mem_filter.mp hπ with ⟨hπB, rfl⟩
          exact (Finset.mem_filter.mp hπB).2.2.2.2.2.1
        -- Define explicit relation `Rel π π'` for `π ∈ BM`
        let chosenL (π : {p // p ∈ BM}) : Finset (Edge n) :=
          Classical.choose (hexL π.1 (Finset.mem_filter.mp π.2).1)
        have hchL : ∀ π : {p // p ∈ BM},
            chosenL π ⊆ edges100Cand (pull G π.1) ∧
            IsEdgeMatching (chosenL π) ∧
            (∀ e ∈ edges011Iso (pull G π.1), ∀ f ∈ chosenL π, edgesDisjoint e f) ∧
            (41 * n) / 1000 ≤ (chosenL π).card :=
          fun π => Classical.choose_spec (hexL π.1 (Finset.mem_filter.mp π.2).1)
        let outSet (π : {p // p ∈ BM}) : Finset (Alignment n 2) :=
          let z := pull G π.1
          let hM := edges011Iso_isMatching z
          let sp := hchL π
          (Finset.univ.filter fun c : SwapChoice (edges011Iso z) (chosenL π) =>
            (graphH2 (pull G (updAlign0 π.1 (π.1 0 * swapPerm hM sp.2.1 sp.2.2.1 c))) \
              graphH2Base z).card ≤ 2 * accBound).image
            (fun c => updAlign0 π.1 (π.1 0 * swapPerm hM sp.2.1 sp.2.2.1 c))
        -- Out-degree lower bound: `(n / 50 : ℝ) ^ M ≤ 2 * (outSet π).card`
        have hout_card : ∀ π : {p // p ∈ BM},
            ((n : ℝ) / 51) ^ M ≤ 2 * ((outSet π).card : ℝ) := by
          intro π
          have hπM : (edges011Iso (pull G π.1)).card = M := (Finset.mem_filter.mp π.2).2
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp π.2).1).2.2 with
            ⟨hg1, hg2, hdg, _, _, _, _⟩
          have sp := hchL π
          have hLge25 : n / 25 ≤ (chosenL π).card := by omega
          have hmid := step1_good_choices_card (by omega) G π.1 hg1 hg2 hdg
            sp.1 sp.2.1 sp.2.2.1 hLge25
          have hinj : Function.Injective
              (fun c : SwapChoice (edges011Iso (pull G π.1)) (chosenL π) =>
                updAlign0 π.1 (π.1 0 * swapPerm (edges011Iso_isMatching _) sp.2.1 sp.2.2.1 c)) := by
            intro c1 c2 h
            have h0 : π.1 0 * swapPerm (edges011Iso_isMatching (pull G π.1)) sp.2.1 sp.2.2.1 c1 =
                π.1 0 * swapPerm (edges011Iso_isMatching (pull G π.1)) sp.2.1 sp.2.2.1 c2 := congr_fun h 0
            exact swapPerm_injective (edges011Iso_isMatching (pull G π.1)) sp.2.1 sp.2.2.1 (mul_left_cancel h0)
          have hce : (outSet π).card = (Finset.univ.filter fun c =>
              (graphH2 (pull G (updAlign0 π.1 (π.1 0 * swapPerm (edges011Iso_isMatching (pull G π.1)) sp.2.1 sp.2.2.1 c))) \
                graphH2Base (pull G π.1)).card ≤ 2 * accBound).card :=
            Finset.card_image_of_injective _ hinj
          dsimp only at hmid; rw [← hce] at hmid
          have htot_ge : (2 * (n / 100)) ^ M ≤
              Fintype.card (SwapChoice (edges011Iso (pull G π.1)) (chosenL π)) := by
            rw [card_swapChoice, hπM, mul_pow, mul_comm (2 ^ M)]
            refine Nat.mul_le_mul_right _ (le_trans ?_ (descFactorial_ge_pow (by omega)))
            exact Nat.pow_le_pow_left (by omega) M
          have htot_ge' : ((2 * (n / 100) : ℕ) : ℝ) ^ M ≤ 2 * ((outSet π).card : ℝ) := by
            exact_mod_cast le_trans htot_ge hmid
          refine le_trans (pow_le_pow_left₀ (by positivity) ?_ M) htot_ge'
          have : n ≤ 100 * (n / 100) + 99 := by omega
          have h1 : (n : ℝ) ≤ 100 * ((n / 100 : ℕ) : ℝ) + 99 := by exact_mod_cast this
          have hn' : (100000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
        -- Every `π' ∈ outSet π` lies in `Bmid` and satisfies `weightW z ≤ weightW z'`
        have hout_mid : ∀ (π : {p // p ∈ BM}) (π' : Alignment n 2), π' ∈ outSet π →
            π' ∈ Bmid ∧ weightW (pull G π.1) ≤ weightW (pull G π') ∧
              weightW (pull G π') - weightW (pull G π.1) ≤ 100 * n := by
          intro π π' hπ'
          rcases Finset.mem_image.mp hπ' with ⟨c, hc, rfl⟩
          have sp := hchL π
          have hacc : (graphH2 (pull G (updAlign0 π.1 (π.1 0 * swapPerm (edges011Iso_isMatching (pull G π.1)) sp.2.1 sp.2.2.1 c))) \
              graphH2Base (pull G π.1)).card ≤ 2 * accBound := (Finset.mem_filter.mp hc).2
          rcases step1_swap_props G π.1 sp.1 sp.2.1 sp.2.2.1 c with
            ⟨hw_le, hA1_sub, hA1_card, _, _, hH2_sub⟩
          have hd_le : weightW (pull G (updAlign0 π.1 (π.1 0 * swapPerm (edges011Iso_isMatching (pull G π.1)) sp.2.1 sp.2.2.1 c))) -
              weightW (pull G π.1) ≤ 100 * n := by
            rw [← hA1_card]
            exact le_trans (Finset.card_le_card hA1_sub) (hH1_all _)
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp π.2).1).2 with ⟨hov, hgood⟩
          have hov1 : ε0 * (n : ℝ) < ((Finset.univ.filter fun v : Fin n =>
              (updAlign0 π.1 (π.1 0 * swapPerm (edges011Iso_isMatching (pull G π.1)) sp.2.1 sp.2.2.1 c)) 1 v = π0 1 v).card : ℝ) := by
            have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
            simp only [overlap] at hov
            rw [lt_div_iff₀ hn0] at hov
            refine lt_of_lt_of_le hov ?_
            have hsum_eq : (∑ i : Fin n, if ∀ j : Fin 2, π0 j i = π.1 j i then (1 : ℝ) else 0) =
                ((Finset.univ.filter fun i : Fin n => ∀ j : Fin 2, π0 j i = π.1 j i).card : ℝ) := by
              rw [Finset.card_filter, Nat.cast_sum]
              exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
            rw [hsum_eq]
            exact Nat.cast_le.mpr (Finset.card_le_card fun v hv =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hv).2 1).symm⟩)
          have hsm_le := smallComp_add_edges (T := T) _ _ hH2_sub
          have hsm_r : ((Finset.univ.filter fun v : Fin n =>
              ¬ IsSmallComp (graphH2 (pull G (updAlign0 π.1 (π.1 0 * swapPerm (edges011Iso_isMatching (pull G π.1)) sp.2.1 sp.2.2.1 c)))) T v).card : ℝ) ≤
              (ε0 / 2) * (n : ℝ) := by
            have h1 : ((Finset.univ.filter fun v : Fin n =>
                ¬ IsSmallComp (graphH2 (pull G (updAlign0 π.1 (π.1 0 * swapPerm (edges011Iso_isMatching (pull G π.1)) sp.2.1 sp.2.2.1 c)))) T v).card : ℝ) ≤
                ((Finset.univ.filter fun v : Fin n =>
                  ¬ IsSmallComp (graphH2Base (pull G π.1)) T v).card : ℝ) +
                4 * (accBound : ℝ) * (T : ℝ) := by
              have : 2 * (graphH2 (pull G (updAlign0 π.1 (π.1 0 * swapPerm (edges011Iso_isMatching (pull G π.1)) sp.2.1 sp.2.2.1 c))) \
                  graphH2Base (pull G π.1)).card * T ≤ 4 * accBound * T := by
                have := Nat.mul_le_mul_right T (Nat.mul_le_mul_left 2 hacc); linarith
              have hr : ((Finset.univ.filter fun v : Fin n =>
                  ¬ IsSmallComp (graphH2 (pull G (updAlign0 π.1 (π.1 0 * swapPerm (edges011Iso_isMatching (pull G π.1)) sp.2.1 sp.2.2.1 c)))) T v).card : ℝ) ≤
                  ((Finset.univ.filter fun v : Fin n =>
                    ¬ IsSmallComp (graphH2Base (pull G π.1)) T v).card : ℝ) +
                  ((4 * accBound * T : ℕ) : ℝ) := by exact_mod_cast le_trans hsm_le (by omega)
              push_cast at hr; exact hr
            have h2 : 4 * (accBound : ℝ) * (T : ℝ) ≤ (ε0 / 4) * (n : ℝ) := by
              rw [div_le_iff₀ hε0] at hnT; linarith
            linarith [hgood.2.2.2.2.2.2]
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hov1, hsm_r⟩, hw_le, hd_le⟩
        -- In-degree upper bound: for fixed `π' ∈ Bmid` and `d ≤ 100 * n`, count preimages `π ∈ BM`
        have hin_card : ∀ (π' : Alignment n 2) (d : ℕ),
            (BM.attach.filter fun π => π' ∈ outSet π ∧
              weightW (pull G π') - weightW (pull G π.1) = d).card ≤
              ((100 * n).choose d) * 2 ^ n * (200 * n) ^ M :=
          step1_in_card_aux G hG2_all hH1_all BM (fun _ h => (Finset.mem_filter.mp h).2)
            (fun π => chosenL π) (fun π => ⟨(hchL π).1, (hchL π).2.1, (hchL π).2.2.1⟩)
            outSet (fun π π' h => by
              rcases Finset.mem_image.mp h with ⟨c, _, heq⟩; exact ⟨c, heq⟩)
        -- Combine out-degree and in-degree!
        have hgn_pos := gammaN_pos (by omega : 400 ≤ n)
        have hstep : ((n : ℝ) / 51) ^ M * (∑ π ∈ BM, (gammaN n) ^ weightW (pull G π)) ≤
            2 * ∑ π' ∈ Bmid, ∑ d ∈ Finset.range (100 * n + 1),
              (((100 * n).choose d : ℕ) : ℝ) * (2 : ℝ) ^ n * (200 * (n : ℝ)) ^ M *
                (gammaN n)⁻¹ ^ d * (gammaN n) ^ weightW (pull G π') := by
          have hw := weighted_bipartite_bound BM Bmid outSet
            (fun π => weightW (pull G π)) (fun π' => weightW (pull G π'))
            (100 * n) (gammaN n) hgn_pos (((n : ℝ) / 51) ^ M)
            (fun d => (100 * n).choose d * 2 ^ n * (200 * n) ^ M)
            hout_card hout_mid hin_card
          refine le_trans hw (le_of_eq ?_)
          congr 1; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun d _ => ?_
          push_cast; ring
        have hd_pos : 0 < ((n : ℝ) / 51) ^ M := by positivity
        rw [← le_div_iff₀' hd_pos] at hstep
        refine le_trans hstep ?_
        -- Clean direct power bound: `10000 ≤ 2 ^ 14` and `14 * M ≤ n`, so `2 * 2^n * 2^n ≤ 8^n`!
        have hratio' : (2 : ℝ) * (2 : ℝ) ^ n * (200 * (n : ℝ)) ^ M ≤
            (8 : ℝ) ^ n * ((n : ℝ) / 51) ^ M := by
          have h1 : (200 * (n : ℝ)) ^ M = (10200 : ℝ) ^ M * ((n : ℝ) / 51) ^ M := by
            rw [← mul_pow]; congr 1; ring
          rw [h1, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hd_pos)
          have h14 : (10200 : ℝ) ^ M ≤ (2 : ℝ) ^ (14 * M) := by
            rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) M
          have h14n : (2 : ℝ) ^ (14 * M) ≤ (2 : ℝ) ^ n :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          calc (2 : ℝ) * (2 : ℝ) ^ n * (10200 : ℝ) ^ M
              ≤ (2 : ℝ) ^ 1 * (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
                rw [pow_one]; exact mul_le_mul_of_nonneg_left (le_trans h14 h14n) (by positivity)
            _ = (2 : ℝ) ^ (2 * n + 1) := by rw [← pow_add, ← pow_add]; ring_nf
            _ ≤ (2 : ℝ) ^ (3 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
            _ = (8 : ℝ) ^ n := by rw [pow_mul]; norm_num
        rw [div_le_iff₀' hd_pos]
        have hbin := sum_choose_gamma_inv_le (n := n) (K := 100 * n) (by omega) le_rfl
        have hpull_rhs : (2 : ℝ) * (∑ π' ∈ Bmid, ∑ d ∈ Finset.range (100 * n + 1),
            (((100 * n).choose d : ℕ) : ℝ) * (2 : ℝ) ^ n * (200 * (n : ℝ)) ^ M *
              (gammaN n)⁻¹ ^ d * (gammaN n) ^ weightW (pull G π')) =
            (∑ d ∈ Finset.range (100 * n + 1), (((100 * n).choose d : ℕ) : ℝ) * (gammaN n)⁻¹ ^ d) *
              ((2 : ℝ) * (2 : ℝ) ^ n * (200 * (n : ℝ)) ^ M) *
              (∑ π' ∈ Bmid, (gammaN n) ^ weightW (pull G π')) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun π' _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => by ring
        rw [hpull_rhs]
        calc (∑ d ∈ Finset.range (100 * n + 1), (((100 * n).choose d : ℕ) : ℝ) * (gammaN n)⁻¹ ^ d) *
              ((2 : ℝ) * (2 : ℝ) ^ n * (200 * (n : ℝ)) ^ M) *
              (∑ π' ∈ Bmid, (gammaN n) ^ weightW (pull G π'))
            ≤ Real.exp 400 * ((8 : ℝ) ^ n * ((n : ℝ) / 51) ^ M) *
              (∑ π' ∈ Bmid, (gammaN n) ^ weightW (pull G π')) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul hbin hratio' (by positivity) (by positivity))
                (Finset.sum_nonneg fun _ _ => by positivity)
          _ = ((n : ℝ) / 51) ^ M *
              (Real.exp 400 * (8 : ℝ) ^ n * ∑ π' ∈ Bmid, (gammaN n) ^ weightW (pull G π')) := by
              ring
      · change (∑ π ∈ BM, _) ≤ _
        rw [Finset.not_nonempty_iff_eq_empty.mp hBM, Finset.sum_empty]
        exact mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => pow_nonneg (le_of_lt (gammaN_pos (by omega))) _)
    -- Sum `hperM` over `M ∈ Finset.range (n + 1)`
    have hpartB : (∑ π ∈ B, (gammaN n) ^ weightW (pull G π)) =
        ∑ M ∈ Finset.range (n + 1),
          ∑ π ∈ B.filter (fun π => (edges011Iso (pull G π)).card = M),
            (gammaN n) ^ weightW (pull G π) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext π
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        refine ⟨fun h => ⟨_, ?_, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
        have := (Finset.mem_filter.mp h).2.2.2.2.2.1; omega
      · intro M1 _ M2 _ hne; refine Finset.disjoint_left.mpr ?_; intro π h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpartB]
    calc (∑ M ∈ Finset.range (n + 1),
          ∑ π ∈ B.filter (fun π => (edges011Iso (pull G π)).card = M),
            (gammaN n) ^ weightW (pull G π))
        ≤ ∑ _M ∈ Finset.range (n + 1),
            Real.exp 400 * (8 : ℝ) ^ n * ∑ π' ∈ Bmid, (gammaN n) ^ weightW (pull G π') :=
          Finset.sum_le_sum fun M _ => hperM M
      _ = ((n : ℝ) + 1) * Real.exp 400 * (8 : ℝ) ^ n *
            ∑ π' ∈ Bmid, (gammaN n) ^ weightW (pull G π') := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.sum_empty]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ?_)
    split_ifs; exact pow_nonneg (le_of_lt (gammaN_pos (by omega))) _; exact le_rfl

/-! ### Step 2: Bounded-component permutation symmetry -/

abbrev CompPat (T : ℕ) := Σ s : Fin T, Fin (s.1 + 1) → Fin (s.1 + 1) → Bool

def smallComps {n : ℕ} (H : Finset (Edge n)) (T : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ.filter fun v : Fin n => IsSmallComp H T v).image (compOf H)

lemma compOf_self {n : ℕ} (H : Finset (Edge n)) (v : Fin n) : v ∈ compOf H v :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩

lemma compOf_eq_of_mem {n : ℕ} (H : Finset (Edge n)) {u v : Fin n} (h : v ∈ compOf H u) :
    compOf H u = compOf H v := by
  have huv := (Finset.mem_filter.mp h).2
  clear h
  have hvu : Relation.ReflTransGen (hAdj H) v u := by
    induction huv with
    | refl => exact .refl
    | @tail a b _ hab ih => exact Relation.ReflTransGen.head (hAdj_symm H hab) ih
  ext x; simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hx => hvu.trans hx, fun hx => huv.trans hx⟩

lemma smallComps_card_bounds {n T : ℕ} {H : Finset (Edge n)} {C : Finset (Fin n)}
    (hC : C ∈ smallComps H T) : 1 ≤ C.card ∧ C.card ≤ T := by
  rcases Finset.mem_image.mp hC with ⟨v, hv, rfl⟩
  exact ⟨Finset.card_pos.mpr ⟨v, compOf_self H v⟩, (Finset.mem_filter.mp hv).2⟩

lemma smallComps_disjoint {n T : ℕ} (H : Finset (Edge n)) {C1 C2 : Finset (Fin n)}
    (h1 : C1 ∈ smallComps H T) (h2 : C2 ∈ smallComps H T) (hne : C1 ≠ C2) :
    Disjoint C1 C2 := by
  rw [Finset.disjoint_left]; intro x hx1 hx2
  rcases Finset.mem_image.mp h1 with ⟨v1, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨v2, _, rfl⟩
  exact hne ((compOf_eq_of_mem H hx1).trans (compOf_eq_of_mem H hx2).symm)

lemma smallComps_closed {n T : ℕ} (H : Finset (Edge n)) {C : Finset (Fin n)}
    (hC : C ∈ smallComps H T) {e : Edge n} (he : e ∈ H) :
    e.1.1 ∈ C ↔ e.1.2 ∈ C := by
  rcases Finset.mem_image.mp hC with ⟨v, _, rfl⟩
  have hadj : hAdj H e.1.1 e.1.2 :=
    ⟨e.2.ne, (eq_mkEdge_of_inc e.2.ne (Or.inl rfl) (Or.inr rfl)) ▸ he⟩
  simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.tail hadj, fun h => h.tail (hAdj_symm H hadj)⟩

def patOf {n T : ℕ} (H : Finset (Edge n)) (C : Finset (Fin n)) (h1 : 1 ≤ C.card)
    (h2 : C.card ≤ T) : CompPat T :=
  let s : Fin T := ⟨C.card - 1, by omega⟩
  have hs : C.card = s.1 + 1 := by dsimp only [s]; omega
  let ι : Fin (s.1 + 1) ↪o Fin n := C.orderEmbOfFin hs
  ⟨s, fun a b =>
    if h : a ≠ b then
      if mkEdge (ι a) (ι b) (ι.injective.ne h) ∈ H then true else false
    else false⟩

def compsWithPat {n T : ℕ} (H : Finset (Edge n)) (P : CompPat T) : Finset (Finset (Fin n)) :=
  (smallComps H T).filter fun C =>
    ∃ (h1 : 1 ≤ C.card) (h2 : C.card ≤ T), patOf H C h1 h2 = P

lemma compsWithPat_card {n T : ℕ} {H : Finset (Edge n)} {P : CompPat T} {C : Finset (Fin n)}
    (hC : C ∈ compsWithPat H P) : C.card = P.1.1 + 1 := by
  rcases (Finset.mem_filter.mp hC).2 with ⟨h1, h2, hp⟩
  have : (patOf H C h1 h2).1 = P.1 := congr_arg Sigma.fst hp
  simp only [patOf, Fin.ext_iff] at this; omega

def compEmb {n T : ℕ} {H : Finset (Edge n)} {P : CompPat T} (C : compsWithPat H P) :
    Fin (P.1.1 + 1) ↪o Fin n :=
  C.1.orderEmbOfFin (compsWithPat_card C.2)

lemma patOf_adj_iff {n T : ℕ} (H : Finset (Edge n)) (C : Finset (Fin n))
    (h1 : 1 ≤ C.card) (h2 : C.card ≤ T) (P : CompPat T) (hp : patOf H C h1 h2 = P)
    (hc : C.card = P.1.1 + 1) {a b : Fin (P.1.1 + 1)} (hab : a ≠ b) :
    mkEdge (C.orderEmbOfFin hc a) (C.orderEmbOfFin hc b)
      ((C.orderEmbOfFin hc).injective.ne hab) ∈ H ↔ P.2 a b = true := by
  subst hp
  have hfn : (patOf H C h1 h2).2 a b =
      (if h : a ≠ b then
        if mkEdge (C.orderEmbOfFin hc a) (C.orderEmbOfFin hc b)
          ((C.orderEmbOfFin hc).injective.ne h) ∈ H then true else false
       else false) := rfl
  rw [hfn, dif_pos hab]
  by_cases hh : mkEdge (C.orderEmbOfFin hc a) (C.orderEmbOfFin hc b)
      ((C.orderEmbOfFin hc).injective.ne hab) ∈ H
  · rw [if_pos hh]; exact ⟨fun _ => rfl, fun _ => hh⟩
  · rw [if_neg hh]; exact ⟨fun h => absurd h hh, fun h => absurd h Bool.false_ne_true⟩

lemma compEmb_adj_iff {n T : ℕ} {H : Finset (Edge n)} {P : CompPat T}
    (C : compsWithPat H P) {a b : Fin (P.1.1 + 1)} (hab : a ≠ b) :
    mkEdge (compEmb C a) (compEmb C b) ((compEmb C).injective.ne hab) ∈ H ↔
      P.2 a b = true := by
  rcases (Finset.mem_filter.mp C.2).2 with ⟨h1, h2, hp⟩
  exact patOf_adj_iff H C.1 h1 h2 P hp (compsWithPat_card C.2) hab

def compPermFun {n T : ℕ} {H : Finset (Edge n)} {P : CompPat T}
    (σ : Equiv.Perm (compsWithPat H P)) (x : Fin n) : Fin n :=
  if h : ∃ p : compsWithPat H P × Fin (P.1.1 + 1), compEmb p.1 p.2 = x then
    let p := Classical.choose h
    compEmb (σ p.1) p.2
  else x

lemma compEmb_pair_inj {n T : ℕ} {H : Finset (Edge n)} {P : CompPat T} :
    Function.Injective (fun p : compsWithPat H P × Fin (P.1.1 + 1) => compEmb p.1 p.2) := by
  intro ⟨C1, r1⟩ ⟨C2, r2⟩ h
  have hC : C1 = C2 := by
    by_contra hne
    have hd := smallComps_disjoint H (Finset.mem_filter.mp C1.2).1
      (Finset.mem_filter.mp C2.2).1 (Subtype.coe_ne_coe.mpr hne)
    have hm1 : compEmb C1 r1 ∈ C1.1 := Finset.orderEmbOfFin_mem _ _ r1
    have hm2 : compEmb C2 r2 ∈ C2.1 := Finset.orderEmbOfFin_mem _ _ r2
    dsimp only at h; rw [h] at hm1; exact Finset.disjoint_left.mp hd hm1 hm2
  subst hC
  exact Prod.ext rfl ((compEmb C1).injective h)

lemma exists_compEmb_eq {n T : ℕ} {H : Finset (Edge n)} {P : CompPat T}
    (C : compsWithPat H P) {v : Fin n} (hv : v ∈ C.1) : ∃ r, compEmb C r = v := by
  have hr : v ∈ Set.range (compEmb C) := by
    rw [compEmb, Finset.range_orderEmbOfFin]; exact hv
  exact hr

lemma compEmb_fst_eq {n T : ℕ} {H : Finset (Edge n)} {P : CompPat T}
    {D1 D2 : compsWithPat H P} {r : Fin (P.1.1 + 1)}
    (h : compEmb D1 r = compEmb D2 r) : D1 = D2 := by
  by_contra hne
  have hd := smallComps_disjoint H (Finset.mem_filter.mp D1.2).1
    (Finset.mem_filter.mp D2.2).1 (Subtype.coe_ne_coe.mpr hne)
  have hm1 : compEmb D1 r ∈ D1.1 := Finset.orderEmbOfFin_mem _ _ r
  have hm2 : compEmb D2 r ∈ D2.1 := Finset.orderEmbOfFin_mem _ _ r
  rw [h] at hm1; exact Finset.disjoint_left.mp hd hm1 hm2

lemma compPermFun_apply {n T : ℕ} {H : Finset (Edge n)} {P : CompPat T}
    (σ : Equiv.Perm (compsWithPat H P)) (C : compsWithPat H P) (r : Fin (P.1.1 + 1)) :
    compPermFun σ (compEmb C r) = compEmb (σ C) r := by
  have h : ∃ p : compsWithPat H P × Fin (P.1.1 + 1), compEmb p.1 p.2 = compEmb C r :=
    ⟨(C, r), rfl⟩
  simp only [compPermFun, dif_pos h]
  have heq : Classical.choose h = (C, r) := compEmb_pair_inj (Classical.choose_spec h)
  rw [heq]

lemma compPermFun_fix {n T : ℕ} {H : Finset (Edge n)} {P : CompPat T}
    (σ : Equiv.Perm (compsWithPat H P)) {x : Fin n}
    (hx : ∀ C : compsWithPat H P, x ∉ C.1) : compPermFun σ x = x := by
  have h : ¬ ∃ p : compsWithPat H P × Fin (P.1.1 + 1), compEmb p.1 p.2 = x := by
    rintro ⟨⟨C, r⟩, rfl⟩; exact hx C (Finset.orderEmbOfFin_mem _ _ r)
  unfold compPermFun; rw [dif_neg h]

def compPerm {n T : ℕ} {H : Finset (Edge n)} {P : CompPat T}
    (σ : Equiv.Perm (compsWithPat H P)) : Equiv.Perm (Fin n) where
  toFun := compPermFun σ
  invFun := compPermFun σ.symm
  left_inv x := by
    by_cases h : ∃ p : compsWithPat H P × Fin (P.1.1 + 1), compEmb p.1 p.2 = x
    · rcases h with ⟨⟨C, r⟩, rfl⟩
      rw [compPermFun_apply, compPermFun_apply, Equiv.symm_apply_apply]
    · have hx : ∀ C : compsWithPat H P, x ∉ C.1 := by
        intro C hm
        have : x ∈ Set.range (compEmb C) := by simpa [compEmb] using hm
        rcases this with ⟨r, hr⟩; exact h ⟨(C, r), hr⟩
      rw [compPermFun_fix σ hx, compPermFun_fix σ.symm hx]
  right_inv x := by
    by_cases h : ∃ p : compsWithPat H P × Fin (P.1.1 + 1), compEmb p.1 p.2 = x
    · rcases h with ⟨⟨C, r⟩, rfl⟩
      rw [compPermFun_apply, compPermFun_apply, Equiv.apply_symm_apply]
    · have hx : ∀ C : compsWithPat H P, x ∉ C.1 := by
        intro C hm
        have : x ∈ Set.range (compEmb C) := by simpa [compEmb] using hm
        rcases this with ⟨r, hr⟩; exact h ⟨(C, r), hr⟩
      rw [compPermFun_fix σ.symm hx, compPermFun_fix σ hx]

lemma compPerm_injective {n T : ℕ} {H : Finset (Edge n)} {P : CompPat T} :
    Function.Injective (compPerm (H := H) (P := P)) := by
  intro σ1 σ2 h; apply Equiv.ext; intro C
  have hv : compPermFun σ1 (compEmb C 0) = compPermFun σ2 (compEmb C 0) :=
    congr_arg (fun τ : Equiv.Perm (Fin n) => τ (compEmb C 0)) h
  rw [compPermFun_apply, compPermFun_apply] at hv
  exact (Prod.mk.inj (compEmb_pair_inj hv)).1

lemma step2_perm_props {n T : ℕ} (G : Observation n 2) (π' : Alignment n 2)
    (P : CompPat T) (σ : Equiv.Perm (compsWithPat (graphH2 (pull G π')) P)) :
    let z' := pull G π'
    let z'' := pull G (updAlign1 π' (π' 1 * compPerm σ))
    let A2 := graphH2 z'' \ graphH2 z'
    weightW z' ≤ weightW z'' ∧
    A2 ⊆ graphH2 z'' ∧
    A2.card = weightW z'' - weightW z' ∧
    graphH2 z' = graphH2 z'' \ A2 := by
  intro z' z'' A2
  have hz'' := pull_updAlign1 G π' (compPerm σ)
  have hsub : graphH2 z' ⊆ graphH2 z'' := by
    intro e he
    have hp := (Finset.mem_filter.mp he).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [isH2Pat, z'']; rw [(hz'' e).1, (hz'' e).2.1, (hz'' e).2.2]
    refine ⟨?_, hp.2⟩
    by_cases hC : ∃ C : compsWithPat (graphH2 z') P, e.1.1 ∈ C.1
    · rcases hC with ⟨C, he1⟩
      have he2 : e.1.2 ∈ C.1 :=
        (smallComps_closed (graphH2 z') (Finset.mem_filter.mp C.2).1 he).mp he1
      obtain ⟨r1, hr1⟩ := exists_compEmb_eq C he1
      obtain ⟨r2, hr2⟩ := exists_compEmb_eq C he2
      have hr_ne : r1 ≠ r2 := fun h => e.2.ne (hr1.symm.trans (h ▸ hr2))
      have he_mk : e = mkEdge (compEmb C r1) (compEmb C r2) ((compEmb C).injective.ne hr_ne) :=
        eq_mkEdge_of_inc _ (Or.inl hr1.symm) (Or.inr hr2.symm)
      have hP : P.2 r1 r2 = true := (compEmb_adj_iff C hr_ne).mp (he_mk ▸ he)
      have him_mem : mkEdge (compEmb (σ C) r1) (compEmb (σ C) r2)
          ((compEmb (σ C)).injective.ne hr_ne) ∈ graphH2 z' := (compEmb_adj_iff (σ C) hr_ne).mpr hP
      have him_eq : edgeImage (compPerm σ) e = mkEdge (compEmb (σ C) r1) (compEmb (σ C) r2)
          ((compEmb (σ C)).injective.ne hr_ne) := by
        apply Subtype.ext
        change (min (compPermFun σ e.1.1) (compPermFun σ e.1.2),
          max (compPermFun σ e.1.1) (compPermFun σ e.1.2)) = _
        rw [← hr1, ← hr2, compPermFun_apply, compPermFun_apply]; rfl
      rw [him_eq]; exact (Finset.mem_filter.mp him_mem).2.1
    · push Not at hC
      have hC2 : ∀ C : compsWithPat (graphH2 z') P, e.1.2 ∉ C.1 := fun C h2 =>
        hC C ((smallComps_closed (graphH2 z') (Finset.mem_filter.mp C.2).1 he).mpr h2)
      have hfx : edgeImage (compPerm σ) e = e := by
        apply Subtype.ext
        change (min (compPermFun σ e.1.1) (compPermFun σ e.1.2),
          max (compPermFun σ e.1.1) (compPermFun σ e.1.2)) = e.1
        rw [compPermFun_fix σ hC, compPermFun_fix σ hC2,
          min_eq_left_of_lt e.2, max_eq_right_of_lt e.2]
      rw [hfx]; exact hp.1
  have hweq := weightW_change_2 z' z'' (fun e => (hz'' e).1) (fun e => (hz'' e).2.1)
  have hcle := Finset.card_le_card hsub
  have hwle : weightW z' ≤ weightW z'' := by omega
  have hAcard : A2.card = weightW z'' - weightW z' := by
    have hs : A2.card + (graphH2 z').card = (graphH2 z'').card := Finset.card_sdiff_add_card_eq_card hsub
    omega
  have hsdiff : graphH2 z' = graphH2 z'' \ A2 := by
    ext g; simp only [A2, Finset.mem_sdiff]
    exact ⟨fun h => ⟨hsub h, fun ⟨_, hn⟩ => hn h⟩,
           fun ⟨h1, h2⟩ => by_contra fun hn => h2 ⟨h1, hn⟩⟩
  exact ⟨hwle, Finset.sdiff_subset, hAcard, hsdiff⟩

/-- Elementary permutation hit bound: if each `x : α` has `|bad x| ≤ T`, then the number of
`ψ : Equiv.Perm α` with `k ≤ #{x | ψ x ∈ bad x}` is at most `2 ^ |α| * T ^ k * (|α| - k)!`. -/
lemma card_perm_hits_le {α : Type*} [Fintype α] (T k : ℕ) (bad : α → Finset α)
    (hbad : ∀ x, (bad x).card ≤ T) :
    (Finset.univ.filter fun ψ : Equiv.Perm α =>
      k ≤ (Finset.univ.filter fun x : α => ψ x ∈ bad x).card).card ≤
      2 ^ Fintype.card α * T ^ k * (Fintype.card α - k).factorial := by
  let m := Fintype.card α
  by_cases hkm : k ≤ m
  · let Hit := Finset.univ.filter fun ψ : Equiv.Perm α =>
      k ≤ (Finset.univ.filter fun x : α => ψ x ∈ bad x).card
    have hcov : Hit ⊆ ((Finset.univ : Finset α).powersetCard k).biUnion fun J =>
        Finset.univ.filter fun ψ : Equiv.Perm α => ∀ x ∈ J, ψ x ∈ bad x := by
      intro ψ hψ
      obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hψ).2
      exact Finset.mem_biUnion.mpr ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJcard⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => (Finset.mem_filter.mp (hJsub hx)).2⟩⟩
    have hperJ : ∀ J : Finset α, J.card = k →
        (Finset.univ.filter fun ψ : Equiv.Perm α => ∀ x ∈ J, ψ x ∈ bad x).card ≤
          T ^ k * (m - k).factorial := by
      intro J hJk
      let GoodFun := Finset.univ.filter fun g : (J → α) =>
        Function.Injective g ∧ ∀ x : J, g x ∈ bad x.1
      have hgf_card : GoodFun.card ≤ T ^ k := by
        let Valid := Finset.univ.filter fun g : (J → α) => ∀ x : J, g x ∈ bad x.1
        have hsub : GoodFun ⊆ Valid := fun g hg =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2.2⟩
        have hv : Valid.card = ∏ x : J, (bad x.1).card := by
          have hveq : Valid = Fintype.piFinset (fun x : J => bad x.1) := by
            ext g; simp [Valid, Fintype.mem_piFinset]
          rw [hveq, Fintype.card_piFinset]
        calc GoodFun.card ≤ Valid.card := Finset.card_le_card hsub
          _ = ∏ x : J, (bad x.1).card := hv
          _ ≤ ∏ _x : J, T := Finset.prod_le_prod' fun x _ => hbad x.1
          _ = T ^ k := by simp [hJk]
      have hfib : ∀ g ∈ GoodFun,
          (Finset.univ.filter fun ψ : Equiv.Perm α => ∀ x : J, ψ x.1 = g x).card ≤
            (m - k).factorial := by
        intro g hg
        have hginj : Function.Injective g := (Finset.mem_filter.mp hg).2.1
        let Im : Finset α := Finset.univ.image g
        have hIm : Im.card = k := by
          rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_coe, hJk]
        have hcJc : Fintype.card {x : α // x ∉ J} = m - k := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe, hJk]
        have hcImc : Fintype.card {y : α // y ∉ Im} = m - k := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe, hIm]
        let Fg := Finset.univ.filter fun ψ : Equiv.Perm α => ∀ x : J, ψ x.1 = g x
        let rest : {ψ // ψ ∈ Fg} → ({x : α // x ∉ J} ≃ {y : α // y ∉ Im}) := fun ⟨ψ, hψ⟩ =>
          have hψg := (Finset.mem_filter.mp hψ).2
          have hmap : ∀ x, x ∉ J → ψ x ∉ Im := by
            intro x hx him; rcases Finset.mem_image.mp him with ⟨z, _, hz⟩
            rw [← hψg z] at hz; exact hx (ψ.injective hz ▸ z.2)
          have hmap_inv : ∀ y, y ∉ Im → ψ.symm y ∉ J := by
            intro y hy hj; apply hy
            refine Finset.mem_image.mpr ⟨⟨ψ.symm y, hj⟩, Finset.mem_univ _, ?_⟩
            rw [← hψg ⟨ψ.symm y, hj⟩, Equiv.apply_symm_apply]
          { toFun := fun x => ⟨ψ x.1, hmap x.1 x.2⟩
            invFun := fun y => ⟨ψ.symm y.1, hmap_inv y.1 y.2⟩
            left_inv := fun x => Subtype.ext (ψ.left_inv x.1)
            right_inv := fun y => Subtype.ext (ψ.right_inv y.1) }
        have hrinj : Function.Injective rest := by
          intro ⟨ψ1, h1⟩ ⟨ψ2, h2⟩ hr
          apply Subtype.ext; apply Equiv.ext; intro x
          by_cases hx : x ∈ J
          · exact ((Finset.mem_filter.mp h1).2 ⟨x, hx⟩).trans
              ((Finset.mem_filter.mp h2).2 ⟨x, hx⟩).symm
          · exact congr_arg Subtype.val (Equiv.congr_fun hr ⟨x, hx⟩)
        obtain ⟨e0⟩ : Nonempty ({x : α // x ∉ J} ≃ {y : α // y ∉ Im}) :=
          ⟨Fintype.equivOfCardEq (hcJc.trans hcImc.symm)⟩
        calc Fg.card = Fg.attach.card := Finset.card_attach.symm
          _ ≤ Fintype.card ({x : α // x ∉ J} ≃ {y : α // y ∉ Im}) :=
              Fintype.card_le_of_injective rest hrinj
          _ = (m - k).factorial := by
              rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e0.symm),
                Fintype.card_perm, hcJc]
      have hcovJ : (Finset.univ.filter fun ψ : Equiv.Perm α => ∀ x ∈ J, ψ x ∈ bad x) ⊆
          GoodFun.biUnion fun g =>
            Finset.univ.filter fun ψ : Equiv.Perm α => ∀ x : J, ψ x.1 = g x := by
        intro ψ hψ
        refine Finset.mem_biUnion.mpr ⟨fun x => ψ x.1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun a b h => Subtype.ext (ψ.injective h),
            fun x => (Finset.mem_filter.mp hψ).2 x.1 x.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩⟩
      calc (Finset.univ.filter fun ψ : Equiv.Perm α => ∀ x ∈ J, ψ x ∈ bad x).card
          ≤ ∑ g ∈ GoodFun, (Finset.univ.filter fun ψ : Equiv.Perm α => ∀ x : J, ψ x.1 = g x).card :=
            le_trans (Finset.card_le_card hcovJ) Finset.card_biUnion_le
        _ ≤ ∑ _g ∈ GoodFun, (m - k).factorial := Finset.sum_le_sum hfib
        _ ≤ T ^ k * (m - k).factorial := by
            simp only [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hgf_card
    have hch : ((Finset.univ : Finset α).powersetCard k).card ≤ 2 ^ m := by
      refine le_trans (Finset.card_le_card (fun J hJ => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hJ).1)) ?_
      simp [m]
    calc Hit.card
        ≤ ∑ J ∈ (Finset.univ : Finset α).powersetCard k,
            (Finset.univ.filter fun ψ : Equiv.Perm α => ∀ x ∈ J, ψ x ∈ bad x).card :=
          le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
      _ ≤ ∑ _J ∈ (Finset.univ : Finset α).powersetCard k, T ^ k * (m - k).factorial :=
          Finset.sum_le_sum fun J hJ => hperJ J (Finset.mem_powersetCard.mp hJ).2
      _ ≤ 2 ^ m * T ^ k * (m - k).factorial := by
          simp only [Finset.sum_const, smul_eq_mul, mul_assoc]
          exact Nat.mul_le_mul_right _ hch
  · have hem : (Finset.univ.filter fun ψ : Equiv.Perm α =>
        k ≤ (Finset.univ.filter fun x : α => ψ x ∈ bad x).card) = ∅ := by
      ext ψ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]
      exact lt_of_le_of_lt (Finset.card_le_univ _) (by omega)
    rw [hem, Finset.card_empty]; exact Nat.zero_le _

/-- Elementary Stirling lower bound: `(k : ℝ) ^ k ≤ 3 ^ k * k!`. -/
lemma pow_le_three_pow_mul_factorial (k : ℕ) : (k : ℝ) ^ k ≤ (3 : ℝ) ^ k * (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · norm_num
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hm : (0 : ℝ) < (m : ℝ) := by positivity
        have hstep : ((m : ℝ) + 1) ^ m ≤ 3 * (m : ℝ) ^ m := by
          have h1 : (1 + 1 / (m : ℝ)) ^ m ≤ (3 : ℝ) := by
            calc (1 + 1 / (m : ℝ)) ^ m
                ≤ (Real.exp (1 / (m : ℝ))) ^ m :=
                  pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (m : ℝ))]) m
              _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel (ne_of_gt hm)]
              _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have h2 : ((m : ℝ) + 1) ^ m = (m : ℝ) ^ m * (1 + 1 / (m : ℝ)) ^ m := by
            rw [← mul_pow]; congr 1; field_simp
          rw [h2, mul_comm]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
        calc ((m + 1 : ℕ) : ℝ) ^ (m + 1)
            = ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ m := by rw [Nat.cast_add, Nat.cast_one, pow_succ']
          _ ≤ ((m : ℝ) + 1) * (3 * (m : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ ≤ ((m : ℝ) + 1) * (3 * ((3 : ℝ) ^ m * (m.factorial : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left ih (by norm_num))
                (by positivity)
          _ = (3 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) := by
              rw [Nat.factorial_succ, pow_succ', Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring

/-- Step 2 weighted double-counting bound. -/
lemma card_le_of_inj_hitPerm {α β : Type*} [Fintype α]
    (s : Finset β) (T k m : ℕ) (hcardα : Fintype.card α = m)
    (bad : α → Finset α) (hbad : ∀ C, (bad C).card ≤ T)
    (ψOf : {x // x ∈ s} → Equiv.Perm α) (hinj : Function.Injective ψOf)
    (hmem : ∀ p : {x // x ∈ s}, k ≤ (Finset.univ.filter fun C : α => ψOf p C ∈ bad C).card) :
    s.card ≤ 2 ^ m * T ^ k * (m - k).factorial := by
  classical
  let Hit := Finset.univ.filter fun ψ : Equiv.Perm α =>
    k ≤ (Finset.univ.filter fun C : α => ψ C ∈ bad C).card
  have h1 : s.card ≤ Hit.card := by
    calc s.card = s.attach.card := Finset.card_attach.symm
      _ = (s.attach.image ψOf).card := (Finset.card_image_of_injective s.attach hinj).symm
      _ ≤ Hit.card := Finset.card_le_card fun ψ hψ => by
          rcases Finset.mem_image.mp hψ with ⟨p, _, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem p⟩
  subst hcardα; exact le_trans h1 (card_perm_hits_le T k bad hbad)

lemma step2_bad_card_le {n T : ℕ} (H0 : Finset (Edge n)) (P : CompPat T)
    (ρ1 π01 : Equiv.Perm (Fin n)) (C : compsWithPat H0 P) :
    (cfilter (Finset.univ : Finset (compsWithPat H0 P)) fun D =>
      ∃ r : Fin (P.1.1 + 1), ρ1 (compEmb D r) = π01 (compEmb C r)).card ≤ T := by
  let α := compsWithPat H0 P
  let F (r : Fin (P.1.1 + 1)) := cfilter (Finset.univ : Finset α) fun D =>
    ρ1 (compEmb D r) = π01 (compEmb C r)
  have hcov : (cfilter (Finset.univ : Finset α) fun D =>
      ∃ r : Fin (P.1.1 + 1), ρ1 (compEmb D r) = π01 (compEmb C r)).card ≤
      ∑ r : Fin (P.1.1 + 1), (F r).card :=
    card_le_sum_of_forall _ Finset.univ F fun D hD => by
      rcases (mem_cfilter.mp hD).2 with ⟨r, hr⟩
      exact ⟨r, Finset.mem_univ _, mem_cfilter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  have h1le : ∀ r, (F r).card ≤ 1 := fun r =>
    Finset.card_le_one.mpr fun D1 h1 D2 h2 =>
      compEmb_fst_eq (ρ1.injective
        ((mem_cfilter.mp h1).2.trans (mem_cfilter.mp h2).2.symm))
  calc _ ≤ ∑ r : Fin (P.1.1 + 1), (F r).card := hcov
    _ ≤ ∑ _r : Fin (P.1.1 + 1), 1 := Finset.sum_le_sum fun r _ => h1le r
    _ = P.1.1 + 1 := by simp
    _ ≤ T := P.1.2

lemma step2_fib_card_aux {n T : ℕ} (G : Observation n 2) (π0 ρ : Alignment n 2)
    (P : CompPat T) (k m : ℕ) (H0 : Finset (Edge n))
    (fib : Finset (Alignment n 2))
    (hfib : ∀ π' ∈ fib,
      k ≤ ((compsWithPat (graphH2 (pull G π')) P).filter fun C =>
        ∃ v ∈ C, π' 1 v = π0 1 v).card ∧
      (compsWithPat (graphH2 (pull G π')) P).card = m ∧
      graphH2 (pull G π') = H0 ∧
      ∃ σ : Equiv.Perm (compsWithPat (graphH2 (pull G π')) P),
        updAlign1 π' (π' 1 * compPerm σ) = ρ) :
    fib.card ≤ 2 ^ m * T ^ k * (m - k).factorial := by
  by_cases hne : fib.Nonempty
  · have hm0 : (compsWithPat H0 P).card = m := by
      rcases hne with ⟨π0', h0⟩
      rcases hfib π0' h0 with ⟨_, hm, hH, _⟩; rwa [← hH]
    let α := compsWithPat H0 P
    have hcardα : Fintype.card α = m := by rw [Fintype.card_coe, hm0]
    let bad (C : α) : Finset α := cfilter Finset.univ fun D : α =>
      ∃ r : Fin (P.1.1 + 1), ρ 1 (compEmb D r) = π0 1 (compEmb C r)
    have hbad_le : ∀ C : α, (bad C).card ≤ T := step2_bad_card_le H0 P (ρ 1) (π0 1)
    have hcast : ∀ (H1 : Finset (Edge n)) (_ : H1 = H0)
        (τ : Equiv.Perm (compsWithPat H1 P)),
        ∃ σ0 : Equiv.Perm α, (compPerm τ : Equiv.Perm (Fin n)) = compPerm σ0 := by
      intro H1 hH1; subst hH1; exact fun τ => ⟨τ, rfl⟩
    have hmap : ∀ π' ∈ fib, ∃ ψ : Equiv.Perm α,
        k ≤ (cfilter (Finset.univ : Finset α) fun C => ψ C ∈ bad C).card ∧
        π' = updAlign1 ρ (ρ 1 * compPerm ψ) := by
      intro π' hπ'
      rcases hfib π' hπ' with ⟨hkhit, _, hHeq0, σ, hρeq⟩
      obtain ⟨σ0, hσ0⟩ := hcast _ hHeq0 σ
      let ψ : Equiv.Perm α := σ0.symm
      have hinv : (compPerm σ)⁻¹ = compPerm ψ := by
        rw [hσ0]; exact Equiv.ext fun _ => rfl
      have hπ'1 : π' 1 = ρ 1 * compPerm ψ := by
        have h1 : ρ 1 = π' 1 * compPerm σ := (congr_fun hρeq 1).symm
        rw [h1, mul_assoc, ← hinv, mul_inv_cancel, mul_one]
      have hπ'eq : π' = updAlign1 ρ (ρ 1 * compPerm ψ) := by
        funext j; fin_cases j
        · change π' 0 = ρ 0; exact congr_fun hρeq 0
        · exact hπ'1
      refine ⟨ψ, ?_, hπ'eq⟩
      let Pfix (C : α) : Prop := ∃ v ∈ C.1, π' 1 v = π0 1 v
      have hhit_eq : ((compsWithPat (graphH2 (pull G π')) P).filter fun C =>
          ∃ v ∈ C, π' 1 v = π0 1 v).card = (cfilter Finset.univ Pfix).card := by
        rw [hHeq0]
        refine Finset.card_bij (fun C hC => ⟨C, (Finset.mem_filter.mp hC).1⟩)
          (fun C hC => mem_cfilter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hC).2⟩)
          (fun _ _ _ _ h => congr_arg Subtype.val h)
          (fun C hC => ⟨C.1, Finset.mem_filter.mpr ⟨C.2, (mem_cfilter.mp hC).2⟩, rfl⟩)
      rw [hhit_eq] at hkhit
      refine le_trans hkhit (Finset.card_le_card fun C hC => ?_)
      rcases (mem_cfilter.mp hC).2 with ⟨v, hvC, hvfix⟩
      obtain ⟨r, rfl⟩ := exists_compEmb_eq C hvC
      refine mem_cfilter.mpr ⟨Finset.mem_univ _, mem_cfilter.mpr ⟨Finset.mem_univ _, r, ?_⟩⟩
      have h1 : π' 1 (compEmb C r) = ρ 1 (compPermFun ψ (compEmb C r)) :=
        Equiv.congr_fun hπ'1 (compEmb C r)
      rw [compPermFun_apply ψ C r] at h1
      exact h1.symm.trans hvfix
    choose ψOf hψMem hψEq using fun (p : {x // x ∈ fib}) => hmap p.1 p.2
    have hinj : Function.Injective ψOf := fun a b hab => by
      apply Subtype.ext; rw [hψEq a, hψEq b, hab]
    refine card_le_of_inj_hitPerm fib T k m hcardα bad hbad_le ψOf hinj fun p =>
      le_trans (hψMem p) (card_filter_le_dec _ _ (fun _ => Classical.propDecidable _) _ fun _ h => h)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

lemma step2_in_card_aux {n T : ℕ} (G : Observation n 2) (π0 : Alignment n 2)
    (hH2_all : ∀ ρ : Alignment n 2, (graphH2 (pull G ρ)).card ≤ 100 * n)
    (P : CompPat T) (k m : ℕ) (ρ : Alignment n 2) (d : ℕ) :
    let hitComps (π' : Alignment n 2) (P : CompPat T) : ℕ :=
      ((compsWithPat (graphH2 (pull G π')) P).filter fun C =>
        ∃ v ∈ C, π' 1 v = π0 1 v).card
    let Bm := Finset.univ.filter fun π' : Alignment n 2 =>
      k ≤ hitComps π' P ∧ (compsWithPat (graphH2 (pull G π')) P).card = m
    let out2 (π' : Alignment n 2) : Finset (Alignment n 2) :=
      Finset.univ.image fun σ : Equiv.Perm (compsWithPat (graphH2 (pull G π')) P) =>
        updAlign1 π' (π' 1 * compPerm σ)
    (Bm.filter fun π' => ρ ∈ out2 π' ∧
      weightW (pull G ρ) - weightW (pull G π') = d).card ≤
      ((100 * n).choose d) * (2 ^ m * T ^ k * (m - k).factorial) := by
  intro hitComps Bm out2
  let Pre := Bm.filter fun π' => ρ ∈ out2 π' ∧
    weightW (pull G ρ) - weightW (pull G π') = d
  let fib (A2 : Finset (Edge n)) := cfilter Pre fun π' =>
    graphH2 (pull G π') = graphH2 (pull G ρ) \ A2
  have hcov : Pre.card ≤ ∑ A2 ∈ (graphH2 (pull G ρ)).powersetCard d, (fib A2).card :=
    card_le_sum_of_forall Pre ((graphH2 (pull G ρ)).powersetCard d) fib fun π' hπ' => by
      rcases (Finset.mem_filter.mp hπ').2 with ⟨hout, hd⟩
      rcases Finset.mem_image.mp hout with ⟨σ, _, hρeq⟩
      rcases step2_perm_props G π' P σ with ⟨_, hA2s, hA2c, hsdiff⟩
      rw [hρeq] at hA2s hA2c hsdiff
      exact ⟨graphH2 (pull G ρ) \ graphH2 (pull G π'),
        Finset.mem_powersetCard.mpr ⟨hA2s, hA2c.trans hd⟩,
        mem_cfilter.mpr ⟨hπ', hsdiff⟩⟩
  have hfib_le : ∀ A2, (fib A2).card ≤ 2 ^ m * T ^ k * (m - k).factorial := fun A2 =>
    step2_fib_card_aux G π0 ρ P k m (graphH2 (pull G ρ) \ A2) (fib A2) fun π' hπ' => by
      rcases mem_cfilter.mp hπ' with ⟨hP, hH⟩
      rcases Finset.mem_filter.mp hP with ⟨hB, hout, _⟩
      rcases (Finset.mem_filter.mp hB).2 with ⟨hk, hm⟩
      rcases Finset.mem_image.mp hout with ⟨σ, _, hρeq⟩
      exact ⟨hk, hm, hH, σ, hρeq⟩
  calc Pre.card ≤ ∑ A2 ∈ (graphH2 (pull G ρ)).powersetCard d, (fib A2).card := hcov
    _ ≤ ∑ _A2 ∈ (graphH2 (pull G ρ)).powersetCard d,
          (2 ^ m * T ^ k * (m - k).factorial) := Finset.sum_le_sum fun A2 _ => hfib_le A2
    _ ≤ (100 * n).choose d * (2 ^ m * T ^ k * (m - k).factorial) := by
        simp only [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
        exact Nat.mul_le_mul_right _ (Nat.choose_le_choose d (hH2_all ρ))

lemma step2_double_count {n T : ℕ} (hT : 1 ≤ T) {ε0 : ℝ} (hε0 : 0 < ε0) (hn : 400 ≤ n)
    (G : Observation n 2) (π0 : Alignment n 2)
    (hG2 : (Finset.univ.filter fun e : Edge n => G 2 e = true).card ≤ 100 * n) :
    let KT : ℕ := Fintype.card (CompPat T)
    let k : ℕ := ⌈(ε0 / (2 * (KT : ℝ) * (T : ℝ))) * (n : ℝ)⌉₊
    (∑ π' : Alignment n 2,
      if IsMid ε0 T G π0 π' then (gammaN n) ^ weightW (pull G π') else 0) ≤
      (KT : ℝ) * ((n : ℝ) + 1) * Real.exp 400 * (2 : ℝ) ^ n *
        ((3 * (T : ℝ)) / (k : ℝ)) ^ k *
        ∑ ρ : Alignment n 2, (gammaN n) ^ weightW (pull G ρ) := by
  intro KT k
  have hKT_pos : 1 ≤ KT := by
    have : Nonempty (CompPat T) := ⟨⟨⟨0, hT⟩, fun _ _ => false⟩⟩
    exact Fintype.card_pos
  have hk_pos : 1 ≤ k := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
  have hH2_all : ∀ ρ : Alignment n 2, (graphH2 (pull G ρ)).card ≤ 100 * n := by
    intro ρ
    refine le_trans (Finset.card_le_card fun e he =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩) ?_
    have : (Finset.univ.filter fun e : Edge n => pull G ρ e 2 = true).card =
        (Finset.univ.filter fun e : Edge n => G 2 e = true).card := by
      rw [Finset.card_filter, Finset.card_filter]
      exact Equiv.sum_comp (edgeImageEquiv (ρ 1)) (fun e => if G 2 e = true then 1 else 0)
    omega
  -- Pigeonhole: every `π'` with `IsMid` admits `(P : CompPat T)` with at least `k` hit components
  let hitComps (π' : Alignment n 2) (P : CompPat T) : ℕ :=
    ((compsWithPat (graphH2 (pull G π')) P).filter fun C =>
      ∃ v ∈ C, π' 1 v = π0 1 v).card
  have hpigeon : ∀ π' : Alignment n 2, IsMid ε0 T G π0 π' →
      ∃ P : CompPat T, k ≤ hitComps π' P := by
    intro π' ⟨hov, hbad⟩
    let H := graphH2 (pull G π')
    let GoodFix := Finset.univ.filter fun v : Fin n => IsSmallComp H T v ∧ π' 1 v = π0 1 v
    have hgf_gt : (ε0 / 2) * (n : ℝ) < (GoodFix.card : ℝ) := by
      have hsub : (Finset.univ.filter fun v : Fin n => π' 1 v = π0 1 v) ⊆
          GoodFix ∪ (Finset.univ.filter fun v : Fin n => ¬ IsSmallComp H T v) := fun v hv => by
        by_cases h : IsSmallComp H T v
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h,
            (Finset.mem_filter.mp hv).2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hc : ((Finset.univ.filter fun v : Fin n => π' 1 v = π0 1 v).card : ℝ) ≤
          (GoodFix.card : ℝ) +
            ((Finset.univ.filter fun v : Fin n => ¬ IsSmallComp H T v).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      linarith
    have hcov : GoodFix ⊆ (Finset.univ : Finset (CompPat T)).biUnion fun P =>
        ((compsWithPat H P).filter fun C => ∃ v ∈ C, π' 1 v = π0 1 v).biUnion id := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨hsm, hfix⟩
      have hCsm : compOf H v ∈ smallComps H T :=
        Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm⟩, rfl⟩
      rcases smallComps_card_bounds hCsm with ⟨h1, h2⟩
      refine Finset.mem_biUnion.mpr ⟨patOf H (compOf H v) h1 h2, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨compOf H v,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hCsm, h1, h2, rfl⟩,
            v, compOf_self H v, hfix⟩,
          compOf_self H v⟩⟩
    have hsum_ge : GoodFix.card ≤ (∑ P : CompPat T, hitComps π' P) * T := by
      rw [Finset.sum_mul]
      refine le_trans (Finset.card_le_card hcov) (le_trans Finset.card_biUnion_le
        (Finset.sum_le_sum fun P _ => ?_))
      refine le_trans Finset.card_biUnion_le ?_
      calc (∑ C ∈ (compsWithPat H P).filter (fun C => ∃ v ∈ C, π' 1 v = π0 1 v), C.card)
          ≤ ∑ _C ∈ (compsWithPat H P).filter (fun C => ∃ v ∈ C, π' 1 v = π0 1 v), T :=
            Finset.sum_le_sum fun C hC =>
              (smallComps_card_bounds (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1).2
        _ = hitComps π' P * T := by simp only [Finset.sum_const, smul_eq_mul, hitComps, H]
    by_contra hall; push Not at hall
    -- If every `hitComps π' P < k = ⌈δ n⌉₊`, then `hitComps π' P ≤ (ε0 / (2 * KT * T)) * n`!
    have hleP : ∀ P : CompPat T,
        (hitComps π' P : ℝ) ≤ (ε0 / (2 * (KT : ℝ) * (T : ℝ))) * (n : ℝ) := fun P =>
      le_of_lt (Nat.lt_ceil.mp (hall P))
    have htot : (GoodFix.card : ℝ) ≤ (ε0 / 2) * (n : ℝ) := by
      have h1 : (GoodFix.card : ℝ) ≤ (∑ P : CompPat T, (hitComps π' P : ℝ)) * (T : ℝ) := by
        exact_mod_cast hsum_ge
      have h2 : (∑ P : CompPat T, (hitComps π' P : ℝ)) ≤
          (KT : ℝ) * ((ε0 / (2 * (KT : ℝ) * (T : ℝ))) * (n : ℝ)) := by
        simpa [KT] using Finset.sum_le_sum fun P (_ : P ∈ Finset.univ) => hleP P
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (T : ℝ))
      have halg : (KT : ℝ) * ((ε0 / (2 * (KT : ℝ) * (T : ℝ))) * (n : ℝ)) * (T : ℝ) =
          (ε0 / 2) * (n : ℝ) := by
        have hK0 : (KT : ℝ) ≠ 0 := by positivity
        have hT0 : (T : ℝ) ≠ 0 := by positivity
        field_simp
      linarith
    linarith
  -- Per `(P : CompPat T, m ∈ range (n + 1))` double-counting bound
  have hperPm : ∀ (P : CompPat T) (m : ℕ),
      (∑ π' : Alignment n 2,
        if k ≤ hitComps π' P ∧ (compsWithPat (graphH2 (pull G π')) P).card = m then
          (gammaN n) ^ weightW (pull G π') else 0) ≤
        Real.exp 400 * (2 : ℝ) ^ n * ((3 * (T : ℝ)) / (k : ℝ)) ^ k *
          ∑ ρ : Alignment n 2, (gammaN n) ^ weightW (pull G ρ) := by
    intro P m
    let Bm := Finset.univ.filter fun π' : Alignment n 2 =>
      k ≤ hitComps π' P ∧ (compsWithPat (graphH2 (pull G π')) P).card = m
    rw [← Finset.sum_filter]
    by_cases hkm : k ≤ m
    · have hgn_pos := gammaN_pos hn
      -- Out-set of `π' ∈ Bm`: `m!` distinct alignments `updAlign1 π' (π' 1 * compPerm σ)`
      let out2 (π' : Alignment n 2) : Finset (Alignment n 2) :=
        (Finset.univ : Finset (Equiv.Perm (compsWithPat (graphH2 (pull G π')) P))).image
          fun σ => updAlign1 π' (π' 1 * compPerm σ)
      have hout2_card : ∀ π' ∈ Bm, (out2 π').card = m.factorial := by
        intro π' hπ'
        have hinj : Function.Injective
            (fun σ : Equiv.Perm (compsWithPat (graphH2 (pull G π')) P) =>
              updAlign1 π' (π' 1 * compPerm σ)) := fun σ1 σ2 h =>
          compPerm_injective (mul_left_cancel (congr_fun h 1))
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_perm,
          Fintype.card_coe, (Finset.mem_filter.mp hπ').2.2]
      -- In-degree for fixed `ρ : Alignment n 2` and `d ≤ 100 * n`:
      have hin2_card : ∀ (ρ : Alignment n 2) (d : ℕ),
          (Bm.filter fun π' => ρ ∈ out2 π' ∧
            weightW (pull G ρ) - weightW (pull G π') = d).card ≤
            ((100 * n).choose d) * (2 ^ m * T ^ k * (m - k).factorial) :=
        fun ρ d => step2_in_card_aux G π0 hH2_all P k m ρ d
      -- Combine out2 and in2!
      by_cases hne : Bm.Nonempty
      · have hm_le : m ≤ n := by
          rcases hne with ⟨π', hπ'⟩
          rw [← (Finset.mem_filter.mp hπ').2.2]
          calc (compsWithPat (graphH2 (pull G π')) P).card
              = ∑ _C ∈ compsWithPat (graphH2 (pull G π')) P, 1 := by simp
            _ ≤ ∑ C ∈ compsWithPat (graphH2 (pull G π')) P, C.card :=
                Finset.sum_le_sum fun C hC =>
                  (smallComps_card_bounds (Finset.mem_filter.mp hC).1).1
            _ = ((compsWithPat (graphH2 (pull G π')) P).biUnion id).card :=
                (Finset.card_biUnion fun C1 h1 C2 h2 hne =>
                  smallComps_disjoint _ (Finset.mem_filter.mp h1).1
                    (Finset.mem_filter.mp h2).1 hne).symm
            _ ≤ n := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin])
        have hstep : (m.factorial : ℝ) * (∑ π' ∈ Bm, (gammaN n) ^ weightW (pull G π')) ≤
            ∑ ρ : Alignment n 2, ∑ d ∈ Finset.range (100 * n + 1),
              (((100 * n).choose d : ℕ) : ℝ) *
                ((2 : ℝ) ^ n * (T : ℝ) ^ k * ((m - k).factorial : ℝ)) *
                (gammaN n)⁻¹ ^ d * (gammaN n) ^ weightW (pull G ρ) := by
          rw [Finset.mul_sum]
          have h1 : ∀ π' ∈ Bm, (m.factorial : ℝ) * (gammaN n) ^ weightW (pull G π') =
              ∑ ρ ∈ out2 π', (gammaN n) ^ weightW (pull G π') := fun π' hπ' => by
            rw [Finset.sum_const, hout2_card π' hπ', nsmul_eq_mul]
          rw [Finset.sum_congr rfl h1]
          have h2 : ∀ π' ∈ Bm,
              (∑ ρ ∈ out2 π', (gammaN n) ^ weightW (pull G π')) =
                ∑ ρ : Alignment n 2, ∑ d ∈ Finset.range (100 * n + 1),
                  if ρ ∈ out2 π' ∧ weightW (pull G ρ) - weightW (pull G π') = d then
                    (gammaN n)⁻¹ ^ d * (gammaN n) ^ weightW (pull G ρ) else 0 := by
            intro π' _
            rw [← Finset.sum_subset (Finset.subset_univ (out2 π')) (fun ρ _ hn => by simp [hn])]
            refine Finset.sum_congr rfl fun ρ hρ => ?_
            rcases Finset.mem_image.mp hρ with ⟨σ, _, rfl⟩
            rcases step2_perm_props G π' P σ with ⟨hwle, hA2s, hA2c, _⟩
            have hdle : weightW (pull G (updAlign1 π' (π' 1 * compPerm σ))) -
                weightW (pull G π') ≤ 100 * n :=
              hA2c ▸ le_trans (Finset.card_le_card hA2s) (hH2_all _)
            simp only [hρ, true_and]
            rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]
            set w1 := weightW (pull G π')
            set w2 := weightW (pull G (updAlign1 π' (π' 1 * compPerm σ)))
            set d0 := w2 - w1
            have hsp : w2 = d0 + w1 := by omega
            change _ = (gammaN n)⁻¹ ^ d0 * (gammaN n) ^ w2
            rw [hsp, pow_add, ← mul_assoc, ← mul_pow,
              inv_mul_cancel₀ (ne_of_gt hgn_pos), one_pow, one_mul]
          rw [Finset.sum_congr rfl h2, Finset.sum_comm]
          refine Finset.sum_le_sum fun ρ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun d _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (by positivity)
          have hinc := hin2_card ρ d
          have h2mn : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hm_le
          have hinc' := le_trans hinc (Nat.mul_le_mul_left _
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2mn)))
          exact_mod_cast hinc'
        have hmfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
        rw [← le_div_iff₀' hmfac_pos] at hstep
        refine le_trans hstep ?_
        rw [div_le_iff₀' hmfac_pos]
        have hfac_ratio : (T : ℝ) ^ k * ((m - k).factorial : ℝ) ≤
            ((3 * (T : ℝ)) / (k : ℝ)) ^ k * (m.factorial : ℝ) := by
          have hmk : k.factorial * (m - k).factorial ≤ m.factorial := by
            have hpos : 1 ≤ m.choose k := Nat.choose_pos hkm
            have := Nat.choose_mul_factorial_mul_factorial hkm
            nlinarith
          have hmk' : (k.factorial : ℝ) * ((m - k).factorial : ℝ) ≤ (m.factorial : ℝ) := by
            exact_mod_cast hmk
          have hst := pow_le_three_pow_mul_factorial k
          have hk0 : (0 : ℝ) < (k : ℝ) ^ k := by positivity
          rw [div_pow, mul_pow, div_mul_eq_mul_div, le_div_iff₀ hk0]
          calc (T : ℝ) ^ k * ((m - k).factorial : ℝ) * (k : ℝ) ^ k
              ≤ (T : ℝ) ^ k * ((m - k).factorial : ℝ) * ((3 : ℝ) ^ k * (k.factorial : ℝ)) :=
                mul_le_mul_of_nonneg_left hst (by positivity)
            _ = (3 : ℝ) ^ k * (T : ℝ) ^ k * ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) := by ring
            _ ≤ (3 : ℝ) ^ k * (T : ℝ) ^ k * (m.factorial : ℝ) :=
                mul_le_mul_of_nonneg_left hmk' (by positivity)
        have hbin := sum_choose_gamma_inv_le (n := n) (K := 100 * n) hn le_rfl
        have hpull : (∑ ρ : Alignment n 2, ∑ d ∈ Finset.range (100 * n + 1),
            (((100 * n).choose d : ℕ) : ℝ) *
              ((2 : ℝ) ^ n * (T : ℝ) ^ k * ((m - k).factorial : ℝ)) *
              (gammaN n)⁻¹ ^ d * (gammaN n) ^ weightW (pull G ρ)) =
            (∑ d ∈ Finset.range (100 * n + 1), (((100 * n).choose d : ℕ) : ℝ) * (gammaN n)⁻¹ ^ d) *
              (2 : ℝ) ^ n * ((T : ℝ) ^ k * ((m - k).factorial : ℝ)) *
              (∑ ρ : Alignment n 2, (gammaN n) ^ weightW (pull G ρ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => by ring
        rw [hpull]
        calc (∑ d ∈ Finset.range (100 * n + 1), (((100 * n).choose d : ℕ) : ℝ) * (gammaN n)⁻¹ ^ d) *
              (2 : ℝ) ^ n * ((T : ℝ) ^ k * ((m - k).factorial : ℝ)) *
              (∑ ρ : Alignment n 2, (gammaN n) ^ weightW (pull G ρ))
            ≤ Real.exp 400 * (2 : ℝ) ^ n *
              (((3 * (T : ℝ)) / (k : ℝ)) ^ k * (m.factorial : ℝ)) *
              (∑ ρ : Alignment n 2, (gammaN n) ^ weightW (pull G ρ)) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_right hbin (by positivity)) hfac_ratio
                  (by positivity) (by positivity))
                (Finset.sum_nonneg fun _ _ => by positivity)
          _ = (m.factorial : ℝ) * (Real.exp 400 * (2 : ℝ) ^ n *
              ((3 * (T : ℝ)) / (k : ℝ)) ^ k *
              ∑ ρ : Alignment n 2, (gammaN n) ^ weightW (pull G ρ)) := by ring
      · change (∑ a ∈ Bm, _) ≤ _
        rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    · have hem : Bm = ∅ := by
        ext π'; simp only [Bm, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]; rintro ⟨h1, rfl⟩
        exact hkm (le_trans h1 (Finset.card_filter_le _ _))
      change (∑ a ∈ Bm, _) ≤ _
      rw [hem, Finset.sum_empty]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => pow_nonneg (le_of_lt (gammaN_pos hn)) _)
  -- Union bound over `(P : CompPat T, m ∈ range (n + 1))`
  have hpt : ∀ π' : Alignment n 2,
      (if IsMid ε0 T G π0 π' then (gammaN n) ^ weightW (pull G π') else 0) ≤
        ∑ P : CompPat T, ∑ m ∈ Finset.range (n + 1),
          if k ≤ hitComps π' P ∧ (compsWithPat (graphH2 (pull G π')) P).card = m then
            (gammaN n) ^ weightW (pull G π') else 0 := by
    intro π'
    have hnn : ∀ P m, 0 ≤ (if k ≤ hitComps π' P ∧
        (compsWithPat (graphH2 (pull G π')) P).card = m then
        (gammaN n) ^ weightW (pull G π') else 0) :=
      fun _ _ => by split_ifs; exact pow_nonneg (le_of_lt (gammaN_pos hn)) _; exact le_rfl
    by_cases hm : IsMid ε0 T G π0 π'
    · rw [if_pos hm]
      obtain ⟨P0, hP0⟩ := hpigeon π' hm
      set m0 := (compsWithPat (graphH2 (pull G π')) P0).card
      have hm0_le : m0 ≤ n := by
        calc m0 = ∑ _C ∈ compsWithPat (graphH2 (pull G π')) P0, 1 := by simp [m0]
          _ ≤ ∑ C ∈ compsWithPat (graphH2 (pull G π')) P0, C.card :=
              Finset.sum_le_sum fun C hC =>
                (smallComps_card_bounds (Finset.mem_filter.mp hC).1).1
          _ = ((compsWithPat (graphH2 (pull G π')) P0).biUnion id).card :=
              (Finset.card_biUnion fun C1 h1 C2 h2 hne =>
                smallComps_disjoint _ (Finset.mem_filter.mp h1).1
                  (Finset.mem_filter.mp h2).1 hne).symm
          _ ≤ n := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin])
      refine le_trans ?_ (Finset.single_le_sum
        (fun P _ => Finset.sum_nonneg fun m _ => hnn P m) (Finset.mem_univ P0))
      refine le_trans ?_ (Finset.single_le_sum (fun m _ => hnn P0 m)
        (Finset.mem_range.mpr (by omega : m0 < n + 1)))
      rw [if_pos ⟨hP0, rfl⟩]
    · rw [if_neg hm]
      exact Finset.sum_nonneg fun P _ => Finset.sum_nonneg fun m _ => hnn P m
  refine le_trans (Finset.sum_le_sum fun π' _ => hpt π') ?_
  rw [Finset.sum_comm]
  calc (∑ P : CompPat T, ∑ π' : Alignment n 2, ∑ m ∈ Finset.range (n + 1),
        if k ≤ hitComps π' P ∧ (compsWithPat (graphH2 (pull G π')) P).card = m then
          (gammaN n) ^ weightW (pull G π') else 0)
      = ∑ P : CompPat T, ∑ m ∈ Finset.range (n + 1), ∑ π' : Alignment n 2,
          if k ≤ hitComps π' P ∧ (compsWithPat (graphH2 (pull G π')) P).card = m then
            (gammaN n) ^ weightW (pull G π') else 0 :=
        Finset.sum_congr rfl fun P _ => Finset.sum_comm
    _ ≤ ∑ _P : CompPat T, ∑ _m ∈ Finset.range (n + 1),
          Real.exp 400 * (2 : ℝ) ^ n * ((3 * (T : ℝ)) / (k : ℝ)) ^ k *
            ∑ ρ : Alignment n 2, (gammaN n) ^ weightW (pull G ρ) :=
        Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun m _ => hperPm P m
    _ = (KT : ℝ) * ((n : ℝ) + 1) * Real.exp 400 * (2 : ℝ) ^ n *
          ((3 * (T : ℝ)) / (k : ℝ)) ^ k *
          ∑ ρ : Alignment n 2, (gammaN n) ^ weightW (pull G ρ) := by
        simp [KT, Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-! ### Final assembly: `success ≤ 3 / 8 < 1` for all large `n` -/

theorem disproof_main :
    ¬ (∀ (q : ℕ) (intensity s : ℝ), 1 ≤ q → 0 < intensity → 0 < s → s < 1 →
      1 < intensity * s * (1 - (1 - s) ^ q) →
      ∃ ε : ℝ, 0 < ε ∧
        ∃ estimate : (n : ℕ) → Observation n q → Alignment n q,
          Tendsto (fun n => success intensity s ε (estimate n)) atTop (𝓝 1)) := by
  intro hmain
  rcases params_valid with ⟨hq, hlam, hs0, hs1, hc⟩
  obtain ⟨ε, hε, est, hlim⟩ := hmain 2 lam sParam hq hlam hs0 hs1 hc
  let ε0 : ℝ := min ε 1
  have hε0 : 0 < ε0 := lt_min hε one_pos
  have hε0_le : ε0 ≤ ε := min_le_left _ _
  obtain ⟨T, N0, hT1, hN0, hbad⟩ := exists_T_prob_not_good_le hε0
  let KT : ℕ := Fintype.card (CompPat T)
  have hKT1 : 1 ≤ KT := by
    have : Nonempty (CompPat T) := ⟨⟨⟨0, hT1⟩, fun _ _ => false⟩⟩
    exact Fintype.card_pos
  let δ : ℝ := ε0 / (2 * (KT : ℝ) * (T : ℝ))
  have hδ : 0 < δ := by positivity
  -- Choose `n` large so `((n+1)^2 * KT * exp(800)) * 16^n * (3*T / ⌈δ*n⌉₊)^{⌈δ*n⌉₊} ≤ 1/8`
  let base : ℝ := (32 : ℝ) ^ (1 / δ)
  have hbase_pos : 0 < base := Real.rpow_pos_of_pos (by norm_num) _
  -- Asymptotic decay: `(KT : ℝ) * ((n : ℝ) + 1) ^ 2 * Real.exp 800 * (1 / 2) ^ n → 0`
  have hdecay : Tendsto (fun n : ℕ =>
      (KT : ℝ) * ((n : ℝ) + 1) ^ 2 * Real.exp 800 * ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
    -- `(n + 1)^2 ≤ 4 * (3/2)^n` eventually, or use `tendsto_pow_const_mul_const_pow_of_lt_one`
    have h1 : ∀ n : ℕ, ((n : ℝ) + 1) ^ 2 ≤ (4 : ℝ) * ((n : ℝ) ^ 2 + 1) := fun n => by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      exact tendsto_pow_const_mul_const_pow_of_lt_one 2 (by norm_num) (by norm_num)
    have h3 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h4 : Tendsto (fun n : ℕ =>
        (KT : ℝ) * Real.exp 800 * 4 * ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n))
        atTop (𝓝 0) := by
      simpa using (h2.add h3).const_mul ((KT : ℝ) * Real.exp 800 * 4)
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) h4
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h1 n) (by positivity : (0 : ℝ) ≤ (KT : ℝ) * Real.exp 800))
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)
    linarith
  obtain ⟨N1, hN1⟩ := (tendsto_atTop_nhds.mp hdecay) (Set.Iio (1 / 8)) (by norm_num) isOpen_Iio
  obtain ⟨N2, hN2⟩ := (tendsto_atTop_nhds.mp hlim) (Set.Ioi (1 / 2)) (by norm_num) isOpen_Ioi
  let N : ℕ := max (max (max N0 100000) (max N1 N2))
    (max (⌈(16 * (accBound : ℝ) * (T : ℝ)) / ε0⌉₊ + 1)
         (⌈(3 * (T : ℝ) * base) / δ⌉₊ + 1))
  have hgt : (1 / 2 : ℝ) < success lam sParam ε (est N) :=
    hN2 N (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hle : success lam sParam ε (est N) ≤ 3 / 8 := by
    have hN_N0 : N0 ≤ N :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hN_100k : 100000 ≤ N :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hN_N1 : N1 ≤ N :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hN_T : (16 * (accBound : ℝ) * (T : ℝ)) / ε0 ≤ (N : ℝ) := by
      have h1 : ⌈(16 * (accBound : ℝ) * (T : ℝ)) / ε0⌉₊ ≤ N :=
        le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hN_base : (3 * (T : ℝ) * base) / δ ≤ (N : ℝ) := by
      have h1 : ⌈(3 * (T : ℝ) * base) / δ⌉₊ ≤ N :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hpost : ∀ G : Observation N 2,
        (∑ π : Alignment N 2,
          if ε0 < overlap (est N G) π ∧ GoodEps ε0 T (pull G π) then
            (gammaN N) ^ weightW (pull G π) else 0) ≤
          (1 / 8 : ℝ) * ∑ ρ : Alignment N 2, (gammaN N) ^ weightW (pull G ρ) := by
      intro G
      by_cases hne : ∃ π : Alignment N 2, ε0 < overlap (est N G) π ∧ GoodEps ε0 T (pull G π)
      · rcases hne with ⟨πs, _, hgs⟩
        have hG2 : (Finset.univ.filter fun e : Edge N => G 2 e = true).card ≤ 100 * N := by
          have : (graphCoord (pull G πs) 2).card =
              (Finset.univ.filter fun e : Edge N => G 2 e = true).card := by
            rw [graphCoord, Finset.card_filter, Finset.card_filter]
            exact Equiv.sum_comp (edgeImageEquiv (πs 1)) (fun e => if G 2 e = true then 1 else 0)
          rw [← this]; exact hgs.2.1
        have hs1 := step1_double_count hε0 hN_100k hN_T G (est N G)
        have hs2 := step2_double_count hT1 hε0 (by omega) G (est N G) hG2
        set k : ℕ := ⌈δ * (N : ℝ)⌉₊
        have hk_ge : δ * (N : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
        have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk_ge
        have hratio_le : (3 * (T : ℝ)) / (k : ℝ) ≤ base⁻¹ := by
          rw [div_le_iff₀ hk_pos]
          have h1 : 3 * (T : ℝ) * base ≤ δ * (N : ℝ) := by
            linarith [(div_le_iff₀ hδ).mp hN_base]
          have h2 : 3 * (T : ℝ) ≤ base⁻¹ * (δ * (N : ℝ)) := by
            rw [inv_mul_eq_div, le_div_iff₀' hbase_pos]; linarith
          exact le_trans h2 (mul_le_mul_of_nonneg_left hk_ge (by positivity))
        have hpow_le : ((3 * (T : ℝ)) / (k : ℝ)) ^ k ≤ (32 : ℝ)⁻¹ ^ N := by
          have hbinv_le1 : base⁻¹ ≤ 1 := by
            refine inv_le_one_of_one_le₀ ?_
            exact Real.one_le_rpow (by norm_num) (by positivity)
          calc ((3 * (T : ℝ)) / (k : ℝ)) ^ k
              ≤ (base⁻¹) ^ k := pow_le_pow_left₀ (by positivity) hratio_le k
            _ = Real.rpow (base⁻¹) (k : ℝ) := (Real.rpow_natCast _ k).symm
            _ ≤ Real.rpow (base⁻¹) (δ * (N : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_ge (by positivity) hbinv_le1 hk_ge
            _ = (Real.rpow base (δ * (N : ℝ)))⁻¹ :=
                Real.inv_rpow (le_of_lt hbase_pos) _
            _ = ((32 : ℝ) ^ (N : ℝ))⁻¹ := by
                have hex : base ^ (δ * (N : ℝ)) = (32 : ℝ) ^ (N : ℝ) := by
                  rw [show base = (32 : ℝ) ^ (1 / δ) from rfl,
                    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 32)]
                  congr 1; field_simp
                exact congr_arg Inv.inv hex
            _ = (32 : ℝ)⁻¹ ^ N := by rw [Real.rpow_natCast, inv_pow]
        have hcoeff : ((N : ℝ) + 1) * Real.exp 400 * (8 : ℝ) ^ N *
            ((KT : ℝ) * ((N : ℝ) + 1) * Real.exp 400 * (2 : ℝ) ^ N *
              ((3 * (T : ℝ)) / (k : ℝ)) ^ k) ≤ 1 / 8 := by
          have h1 : ((N : ℝ) + 1) * Real.exp 400 * (8 : ℝ) ^ N *
              ((KT : ℝ) * ((N : ℝ) + 1) * Real.exp 400 * (2 : ℝ) ^ N *
                ((3 * (T : ℝ)) / (k : ℝ)) ^ k) ≤
              ((N : ℝ) + 1) * Real.exp 400 * (8 : ℝ) ^ N *
              ((KT : ℝ) * ((N : ℝ) + 1) * Real.exp 400 * (2 : ℝ) ^ N *
                (32 : ℝ)⁻¹ ^ N) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by positivity))
              (by positivity)
          have h2 : ((N : ℝ) + 1) * Real.exp 400 * (8 : ℝ) ^ N *
              ((KT : ℝ) * ((N : ℝ) + 1) * Real.exp 400 * (2 : ℝ) ^ N * (32 : ℝ)⁻¹ ^ N) =
              (KT : ℝ) * ((N : ℝ) + 1) ^ 2 * Real.exp 800 * (1 / 2 : ℝ) ^ N := by
            have hexp : Real.exp 400 * Real.exp 400 = Real.exp 800 := by
              rw [← Real.exp_add]; norm_num
            have hpw : (8 : ℝ) ^ N * (2 : ℝ) ^ N * (32 : ℝ)⁻¹ ^ N = (1 / 2 : ℝ) ^ N := by
              rw [← mul_pow, ← mul_pow]; norm_num
            calc ((N : ℝ) + 1) * Real.exp 400 * (8 : ℝ) ^ N *
                  ((KT : ℝ) * ((N : ℝ) + 1) * Real.exp 400 * (2 : ℝ) ^ N * (32 : ℝ)⁻¹ ^ N)
                = (KT : ℝ) * ((N : ℝ) + 1) ^ 2 * (Real.exp 400 * Real.exp 400) *
                    ((8 : ℝ) ^ N * (2 : ℝ) ^ N * (32 : ℝ)⁻¹ ^ N) := by ring
              _ = _ := by rw [hexp, hpw]
          exact le_trans h1 (h2 ▸ le_of_lt (hN1 N hN_N1))
        refine le_trans hs1 ?_
        refine le_trans (mul_le_mul_of_nonneg_left hs2 (by positivity)) ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcoeff
          (Finset.sum_nonneg fun _ _ => pow_nonneg (le_of_lt (gammaN_pos (by omega))) _)
      · push Not at hne
        have h0 : ∀ π : Alignment N 2, ¬ (ε0 < overlap (est N G) π ∧ GoodEps ε0 T (pull G π)) :=
          fun π ⟨h1, h2⟩ => not_not.mpr h2 (hne π h1)
        simp only [h0, ↓reduceIte, Finset.sum_const_zero]
        exact mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun _ _ => pow_nonneg (le_of_lt (gammaN_pos (by omega))) _)
    have hsucc := success_le_bad_add_posterior (by omega) hε0_le (by norm_num)
      (GoodEps ε0 T) (est N) hpost
    have hb := hbad N hN_N0
    linarith
  linarith

end
end Arxiv250217142Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2502_17142.main) :=
  Arxiv250217142Disproof.disproof_main
