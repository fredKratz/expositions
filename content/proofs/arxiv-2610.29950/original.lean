import OMAStatements.S_arxiv_2610_29950
import Mathlib
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic

open Polynomial
open scoped BigOperators
namespace MacdonaldRowTrace

variable {K : Type*} [Field K]

noncomputable def trace (Q t : K) (p : K[X]) : K :=
  p.sum fun n c => c / (1 - Q * t ^ n)

@[simp] theorem trace_zero (Q t : K) : trace Q t 0 = 0 := by
  simp [trace]

@[simp] theorem trace_add (Q t : K) (p q : K[X]) :
    trace Q t (p + q) = trace Q t p + trace Q t q := by
  unfold trace
  exact Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => add_div _ _ _)

@[simp] theorem trace_monomial (Q t c : K) (n : ℕ) :
    trace Q t (monomial n c) = c / (1 - Q * t ^ n) := by
  simp [trace]

theorem trace_shift_sub (Q t : K) (h : ∀ n : ℕ, 1 - Q * t ^ n ≠ 0) (p : K[X]) :
    trace Q t p - Q * trace Q t (p.comp (C t * X)) = p.eval 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [add_comp, trace_add, eval_add]
      linear_combination hp + hq
  | monomial n c =>
      have hc : (monomial n c : K[X]).comp (C t * X) = monomial n (c * t ^ n) := by
        ext k
        rw [Polynomial.comp_C_mul_X_coeff]
        by_cases hk : n = k
        · subst k; simp
        · simp [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_monomial, hk]
      rw [hc, trace_monomial, trace_monomial]
      simp only [eval_monomial, one_pow, mul_one]
      field_simp [h n]
      <;> ring

inductive Letter where
  | down | up | hole | stay | empty
  deriving DecidableEq

def letterCharge : Letter → ℤ
  | .down => -1
  | .up => 1
  | .hole | .stay | .empty => 0

def charge (w : List Letter) : ℤ := (w.map letterCharge).sum

noncomputable def factor : Letter → K[X]
  | .down => 1 - X
  | .up | .stay | .empty => 1
  | .hole => X

noncomputable def wordPoly (t : K) : List Letter → K[X]
  | [] => 1
  | a :: w => (factor a).comp (C (t ^ charge w) * X) * wordPoly t w

@[simp] theorem charge_nil : charge [] = 0 := rfl
@[simp] theorem charge_cons (a : Letter) (w : List Letter) :
    charge (a :: w) = letterCharge a + charge w := by simp [charge]

@[simp] theorem charge_append (w v : List Letter) : charge (w ++ v) = charge w + charge v := by
  simp [charge]

theorem wordPoly_eval_vanish (t : K) (ht : t ≠ 0) (w : List Letter) (r : ℤ)
    (hr : 0 ≤ r) (hc : charge w + r < 0) : (wordPoly t w).eval (t ^ r) = 0 := by
  induction w generalizing r with
  | nil => simp only [charge_nil] at hc; omega
  | cons a w ih =>
      rw [charge_cons] at hc
      by_cases hw : charge w + r < 0
      · simp only [wordPoly, eval_mul, ih r hr hw, mul_zero]
      · cases a with
        | down =>
            have hz : charge w + r = 0 := by simp only [letterCharge] at hc; omega
            have hpow : t ^ charge w * t ^ r = 1 := by
              rw [← zpow_add₀ ht, hz, zpow_zero]
            simp [wordPoly, factor, eval_comp, hpow]
        | up => simp only [letterCharge] at hc; omega
        | hole => simp only [letterCharge] at hc; omega
        | stay => simp only [letterCharge] at hc; omega
        | empty => simp only [letterCharge] at hc; omega

theorem scale_comp_scale (t : K) (ht : t ≠ 0) (p : K[X]) (a b : ℤ) :
    (p.comp (C (t ^ a) * X)).comp (C (t ^ b) * X) =
      p.comp (C (t ^ (a+b)) * X) := by
  rw [comp_assoc]
  congr 1
  simp [mul_comp, C_comp, X_comp, zpow_add₀ ht, map_mul, mul_assoc]

theorem wordPoly_append (t : K) (ht : t ≠ 0) (w v : List Letter) :
    wordPoly t (w ++ v) = (wordPoly t w).comp (C (t ^ charge v) * X) * wordPoly t v := by
  induction w with
  | nil => simp [wordPoly]
  | cons a w ih =>
      simp only [List.cons_append, wordPoly, charge_append, ih, mul_comp, comp_assoc,
        C_comp, X_comp]
      have he : C (t ^ charge w) * (C (t ^ charge v) * (X : K[X])) =
          C (t ^ (charge w + charge v)) * X := by
        rw [zpow_add₀ ht, map_mul]
        ring
      rw [he]
      ring

theorem trace_cyclic_up (Q t : K) (ht : t ≠ 0)
    (h : ∀ n : ℕ, 1 - Q * t ^ n ≠ 0) (w : List Letter) (hc : charge w = -1) :
    trace Q t (wordPoly t (.up :: w)) = Q * trace Q t (wordPoly t (w ++ [.up])) := by
  have hv : (wordPoly t w).eval 1 = 0 := by
    simpa using wordPoly_eval_vanish t ht w 0 (by omega) (by omega)
  have hs := trace_shift_sub Q t h (wordPoly t w)
  rw [hv] at hs
  simpa [wordPoly, factor, wordPoly_append t ht, charge, letterCharge] using sub_eq_zero.mp hs

@[simp] theorem trace_C_mul (Q t c : K) (p : K[X]) :
    trace Q t (C c * p) = c * trace Q t p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [mul_add, hp, hq]
  | monomial n a => simp [C_mul_monomial, mul_div_assoc]

theorem wordPoly_context_linear (t : K) (ht : t ≠ 0) (p u v w s : List Letter)
    (a b : K) (hv : charge v = charge u) (hw : charge w = charge u)
    (hpoly : wordPoly t u = C a * wordPoly t v + C b * wordPoly t w) :
    wordPoly t (p ++ u ++ s) =
      C a * wordPoly t (p ++ v ++ s) + C b * wordPoly t (p ++ w ++ s) := by
  simp only [wordPoly_append t ht, charge_append, hv, hw]
  rw [hpoly]
  simp only [add_comp, mul_comp, C_comp]
  ring

theorem wordPoly_down_up (t : K) :
    wordPoly t [.down, .up] = C t * wordPoly t [.up, .down] + C (1 - t) := by
  simp [wordPoly, factor, charge, letterCharge]
  ring

theorem wordPoly_hole_up (t : K) :
    wordPoly t [.hole, .up] = C t * wordPoly t [.up, .hole] := by
  simp [wordPoly, factor, charge, letterCharge]

theorem wordPoly_down_up_context (t : K) (ht : t ≠ 0) (p s : List Letter) :
    wordPoly t (p ++ [.down, .up] ++ s) =
      C t * wordPoly t (p ++ [.up, .down] ++ s) + C (1 - t) * wordPoly t (p ++ s) := by
  simpa [wordPoly] using wordPoly_context_linear t ht p [.down,.up] [.up,.down] [] s t (1-t)
    (by decide) (by decide) (by simpa [wordPoly] using wordPoly_down_up t)

theorem trace_down_up_context (Q t : K) (ht : t ≠ 0) (p s : List Letter) :
    trace Q t (wordPoly t (p ++ [.down, .up] ++ s)) =
      t * trace Q t (wordPoly t (p ++ [.up, .down] ++ s)) +
        (1-t) * trace Q t (wordPoly t (p ++ s)) := by
  rw [wordPoly_down_up_context t ht, trace_add, trace_C_mul, trace_C_mul]

def letterScore : Letter → ℕ
  | .down | .hole | .stay => 1
  | .up | .empty => 0

def score (w : List Letter) : ℕ := (w.map letterScore).sum

def isService : Letter → Bool
  | .down | .stay => true
  | _ => false

noncomputable def contractPoly (t : K) : List Letter → K[X]
  | [] => 0
  | a :: w => (factor a).comp (C (t ^ (charge w + 1)) * X) * contractPoly t w +
      if isService a then C (t ^ score w) * wordPoly t w else 0

@[simp] theorem score_nil : score [] = 0 := rfl
@[simp] theorem score_cons (a : Letter) (w : List Letter) :
    score (a :: w) = letterScore a + score w := by simp [score]
@[simp] theorem score_append (w v : List Letter) : score (w ++ v) = score w + score v := by
  simp [score]

theorem wordPoly_shift_expand (t : K) (ht : t ≠ 0) (w : List Letter) :
    (wordPoly t w).comp (C t * X) =
      C (t ^ score w) * wordPoly t w + C (1-t) * contractPoly t w := by
  induction w with
  | nil => simp [wordPoly, contractPoly]
  | cons a w ih =>
      simp only [wordPoly, mul_comp, comp_assoc]
      have he : C (t ^ charge w) * (C t * (X : K[X])) =
          C (t ^ (charge w + 1)) * X := by
        rw [zpow_add₀ ht]
        simp [map_mul, mul_assoc]
      simp only [mul_comp, C_comp, X_comp, he, ih, score_cons, contractPoly]
      cases a <;> simp [factor, isService, letterScore, pow_add,
        zpow_add₀ ht, map_mul, mul_comp, sub_comp, one_comp, X_comp, C_comp]
      <;> ring

theorem trace_carrier_circuit (Q t : K) (ht : t ≠ 0)
    (h : ∀ n : ℕ, 1-Q*t^n ≠ 0) (p s : List Letter)
    (hc : charge p + charge s = -1) :
    let f := (wordPoly t p).comp (C (t ^ (charge s + 1)) * X)
    let g := (wordPoly t p).comp (C (t ^ charge s) * X)
    (1-Q*t^(score p + score s)) * trace Q t (f * wordPoly t s) =
      (1-t) * (trace Q t ((contractPoly t p).comp (C (t ^ charge s) * X) * wordPoly t s) +
        Q*t^score p * trace Q t (f * contractPoly t s)) := by
  let f := (wordPoly t p).comp (C (t ^ (charge s + 1)) * X)
  let g := (wordPoly t p).comp (C (t ^ charge s) * X)
  change (1-Q*t^(score p + score s)) * trace Q t (f * wordPoly t s) = _
  have hgf : g.comp (C t * X) = f := by
    simpa only [g, f, zpow_one] using scale_comp_scale t ht (wordPoly t p) (charge s) 1
  have hpg : f = C (t^score p) * g +
      C (1-t) * (contractPoly t p).comp (C (t ^ charge s) * X) := by
    have h0 := congrArg (fun z : K[X] => z.comp (C (t ^ charge s) * X))
      (wordPoly_shift_expand t ht p)
    have he : ((wordPoly t p).comp (C t * X)).comp (C (t ^ charge s) * X) = f := by
      simpa only [f, zpow_one, add_comm] using scale_comp_scale t ht (wordPoly t p) 1 (charge s)
    rw [he] at h0
    simpa only [add_comp, mul_comp, C_comp, g] using h0
  have hP : trace Q t (f * wordPoly t s) = t^score p * trace Q t (g * wordPoly t s) +
      (1-t) * trace Q t ((contractPoly t p).comp (C (t ^ charge s) * X) * wordPoly t s) := by
    rw [hpg, add_mul, trace_add]
    simp only [mul_assoc, trace_C_mul]
  have hS : trace Q t (f * (wordPoly t s).comp (C t * X)) =
      t^score s * trace Q t (f * wordPoly t s) +
      (1-t) * trace Q t (f * contractPoly t s) := by
    rw [wordPoly_shift_expand t ht s]
    calc
      _ = trace Q t (C (t^score s) * (f * wordPoly t s) +
          C (1-t) * (f * contractPoly t s)) := by congr 1; ring
      _ = _ := by rw [trace_add, trace_C_mul, trace_C_mul]
  have hv : (g * wordPoly t s).eval 1 = 0 := by
    have h0 := wordPoly_eval_vanish t ht (p++s) 0 (by omega) (by simp [charge_append, hc])
    simpa only [wordPoly_append t ht, zpow_zero, g] using h0
  have hC : trace Q t (g * wordPoly t s) =
      Q * trace Q t (f * (wordPoly t s).comp (C t * X)) := by
    have h0 := trace_shift_sub Q t h (g * wordPoly t s)
    rw [hv, mul_comp, hgf] at h0
    exact sub_eq_zero.mp h0
  rw [pow_add]
  linear_combination hP + (t^score p)*hC + Q*(t^score p)*hS

section Queue
variable {α : Type*} [LinearOrder α]

noncomputable def cyclic (a x b : α) : Prop :=
  (a < x ∧ x < b) ∨ (x < b ∧ b < a) ∨ (b < a ∧ a < x)

noncomputable def rowFactor (Q t : K) (A E : Finset α) (a b : α) : K := by
  classical
  exact (if b < a then Q else 1) *
    t ^ ((E ∪ A.erase a).filter fun x => cyclic a x b).card * (1-t) /
    (1-Q*t^(E.card+A.card))

noncomputable def queueKernel (Q t : K) (E : Finset α) : Finset α → List α → K
  | A, [] => if A = ∅ then 1 else 0
  | A, b :: B => by
      classical
      exact if b ∈ A then queueKernel Q t E (A.erase b) B else
        ∑ a ∈ A, rowFactor Q t A E a b * queueKernel Q t E (A.erase a) B

@[simp] theorem queueKernel_nil (Q t : K) (A E : Finset α) :
    queueKernel Q t E A [] = if A = ∅ then 1 else 0 := rfl

@[simp] theorem queueKernel_cons_member (Q t : K) (A E : Finset α) (b : α) (B : List α)
    (hb : b ∈ A) : queueKernel Q t E A (b::B) = queueKernel Q t E (A.erase b) B := by
  simp [queueKernel, hb]

theorem queueKernel_cons_nonmember (Q t : K) (A E : Finset α) (b : α) (B : List α)
    (hb : b ∉ A) : queueKernel Q t E A (b::B) =
      ∑ a ∈ A, rowFactor Q t A E a b * queueKernel Q t E (A.erase a) B := by
  classical
  simp [queueKernel, hb]

end Queue

noncomputable def atom {n : ℕ} (A B E : Finset (Fin n)) (i : Fin n) : Letter := by
  classical
  exact if i ∈ A then (if i ∈ B then .stay else .down)
    else if i ∈ B then .up else if i ∈ E then .hole else .empty

noncomputable def labelWord {n : ℕ} (A B E : Finset (Fin n)) : List Letter :=
  List.ofFn (atom A B E)

theorem atom_charge {n : ℕ} (A B E : Finset (Fin n)) (i : Fin n) :
    letterCharge (atom A B E i) =
      (if i ∈ B then (1 : ℤ) else 0) - (if i ∈ A then 1 else 0) := by
  classical
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> by_cases he : i ∈ E <;>
    simp [atom, letterCharge, ha, hb, he]

theorem labelWord_charge {n : ℕ} (A B E : Finset (Fin n)) :
    charge (labelWord A B E) = (B.card : ℤ) - (A.card : ℤ) := by
  classical
  simp only [charge, labelWord, List.map_ofFn, List.sum_ofFn]
  change (∑ i : Fin n, letterCharge (atom A B E i)) = (B.card : ℤ) - (A.card : ℤ)
  simp_rw [atom_charge]
  rw [Finset.sum_sub_distrib]
  simp

end MacdonaldRowTrace

open scoped BigOperators

namespace D7MacdonaldCut
open OMA.S_arxiv_2610_29950

abbrev CutFilling {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) :=
  {u : Box n // u ∈ diagramFrom μ (r+1)} → Fin n

noncomputable def cutLabel {n : ℕ} {μ : Fin n → ℕ} {r : ℕ}
    (β : Fin n → Fin n) (σ : CutFilling μ r) (u : Box n) : Fin n := by
  classical
  exact if h : u ∈ diagramFrom μ (r+1) then σ ⟨u,h⟩ else β u.1

noncomputable def labeledCoinversion {n : ℕ} (L : Box n → Fin n) (u v : Box n) : Prop :=
  (L u < L v ∧ L v < L (below u)) ∨
  (L v < L (below u) ∧ L (below u) < L u) ∨
  (L (below u) < L u ∧ L u < L v)

noncomputable def labeledBoxWeight {n : ℕ} (μ : Fin n → ℕ) (L : Box n → Fin n)
    (restricted : Bool) (u : Box n) : Weights := by
  classical
  let q := parameter 0
  let t := parameter 1
  let legPlusOne := μ u.1 - u.2 + 1
  let armBoxes := arm μ u
  let c := (armBoxes.filter (labeledCoinversion L u)).card
  let trivialHits := if restricted then
      (hittingBoxes μ u).filter fun v => L (above v) = L v else ∅
  let removedCoinversions :=
    (trivialHits.filter fun v => labeledCoinversion L u (above v)).card
  let descent := if L (below u) < L u then legPlusOne else 0
  exact if L u = L (below u) then 1 else
    q ^ descent * t ^ (c - removedCoinversions) * (1-t) /
      (1-q^legPlusOne*t^(armBoxes.card+1-trivialHits.card))

noncomputable def cutAllowed {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (β : Fin n → Fin n)
    (σ : CutFilling μ r) (restricted : Bool) : Prop :=
  (∀ u ∈ diagramFrom μ r, ∀ v ∈ diagramFrom μ r,
    Attacks u v → cutLabel β σ u ≠ cutLabel β σ v) ∧
  (restricted = true → ∀ u ∈ diagramFrom μ (r+1), ∀ v ∈ hittingBoxes μ u,
    cutLabel β σ u ≠ cutLabel β σ v)

noncomputable def cutSum {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Fin n → Fin n) (restricted : Bool) : MvPolynomial (Fin n) Weights := by
  classical
  exact ∑ σ ∈ (Finset.univ.filter fun σ : CutFilling μ r => cutAllowed μ r β σ restricted),
    MvPolynomial.C (∏ u ∈ diagramFrom μ (r+1), labeledBoxWeight μ (cutLabel β σ) restricted u) *
      (∏ u ∈ diagramFrom μ (r+1), MvPolynomial.X (cutLabel β σ u))

theorem cutSum_zero {n : ℕ} (μ : Fin n → ℕ) (res : Bool) :
    cutSum μ 0 id res = fillingSum μ res := by
  rfl

theorem diagramFrom_eq_empty {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (h : ∀ i, μ i < r) : diagramFrom μ r = ∅ := by
  classical
  ext u
  simp only [diagramFrom, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_Icc, Finset.notMem_empty, iff_false]
  rintro ⟨i,j,⟨hr,hj⟩,hij⟩
  have := h i
  omega

end D7MacdonaldCut

namespace D7MacdonaldBlocks

abbrev Active {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) := {i : Fin n // r ≤ μ i}

def SameBlock {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (i j : Active μ r) : Prop :=
  μ i.val = μ j.val ∧ ∀ k : Fin n,
    min i.val.val j.val.val < k.val → k.val < max i.val.val j.val.val →
      μ k = μ i.val ∨ μ k < r

theorem between_cover (i j k l : ℕ) (hi : min i l < k) (hl : k < max i l) :
    k = j ∨ (min i j < k ∧ k < max i j) ∨ (min j l < k ∧ k < max j l) := by
  omega

theorem sameBlock_refl {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (i : Active μ r) :
    SameBlock μ r i i := by
  refine ⟨rfl, ?_⟩
  intro k hk hk'
  simp only [min_self, max_self] at hk hk'
  omega

theorem sameBlock_symm {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) {i j : Active μ r}
    (h : SameBlock μ r i j) : SameBlock μ r j i := by
  refine ⟨h.1.symm, ?_⟩
  intro k hk hk'
  have hv := h.2 k (by simpa [min_comm] using hk) (by simpa [max_comm] using hk')
  simpa only [h.1] using hv

theorem sameBlock_trans {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) {i j l : Active μ r}
    (hij : SameBlock μ r i j) (hjl : SameBlock μ r j l) : SameBlock μ r i l := by
  refine ⟨hij.1.trans hjl.1, ?_⟩
  intro k hk hk'
  rcases between_cover i.val.val j.val.val k.val l.val.val hk hk' with he | he | he
  · have hkj : k = j.val := Fin.ext he
    left
    rw [hkj, hij.1]
  · exact hij.2 k he.1 he.2
  · simpa only [hij.1] using hjl.2 k he.1 he.2

def blockSetoid {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) : Setoid (Active μ r) where
  r := SameBlock μ r
  iseqv := ⟨sameBlock_refl μ r, fun h => sameBlock_symm μ r h,
    fun h h' => sameBlock_trans μ r h h'⟩

abbrev Blocks {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) := Quotient (blockSetoid μ r)

noncomputable instance {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) : Fintype (Blocks μ r) :=
  Fintype.ofFinite _

theorem sameBlock_between {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    {i j : Active μ r} (hij : SameBlock μ r i j) (k : Active μ r)
    (hk : min i.val.val j.val.val < k.val.val)
    (hk' : k.val.val < max i.val.val j.val.val) : SameBlock μ r i k := by
  have hka := k.property
  have hm : μ k.val = μ i.val := (hij.2 k.val hk hk').resolve_right (by omega)
  refine ⟨hm.symm, ?_⟩
  intro l hl hl'
  exact hij.2 l (by omega) (by omega)

theorem sameBlock_side {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    {i j : Active μ r} (hij : SameBlock μ r i j) (u : Active μ r)
    (hu : ¬ SameBlock μ r i u) :
    (u.val < i.val ↔ u.val < j.val) := by
  have hui : u ≠ i := by intro h; subst u; exact hu (sameBlock_refl μ r i)
  have huj : u ≠ j := by intro h; subst u; exact hu hij
  have hni : u.val.val ≠ i.val.val := by
    intro h; exact hui (Subtype.ext (Fin.ext h))
  have hnj : u.val.val ≠ j.val.val := by
    intro h; exact huj (Subtype.ext (Fin.ext h))
  constructor
  · intro h
    by_contra hn
    have hbetween : min i.val.val j.val.val < u.val.val ∧
        u.val.val < max i.val.val j.val.val := by
      have hval : u.val.val < i.val.val := h
      have hnval : ¬u.val.val < j.val.val := hn
      omega
    exact hu (sameBlock_between μ r hij u hbetween.1 hbetween.2)
  · intro h
    by_contra hn
    have hbetween : min i.val.val j.val.val < u.val.val ∧
        u.val.val < max i.val.val j.val.val := by
      have hval : u.val.val < j.val.val := h
      have hnval : ¬u.val.val < i.val.val := hn
      omega
    exact hu (sameBlock_between μ r hij u hbetween.1 hbetween.2)

def lowerActive {n : ℕ} {μ : Fin n → ℕ} {r : ℕ} (i : Active μ (r+1)) : Active μ r :=
  ⟨i.val, le_trans (Nat.le_succ r) i.property⟩

theorem sameBlock_succ {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    {i j : Active μ (r+1)} (h : SameBlock μ r (lowerActive i) (lowerActive j)) :
    SameBlock μ (r+1) i j := by
  refine ⟨h.1, ?_⟩
  intro k hk hk'
  rcases h.2 k hk hk' with he | he
  · exact Or.inl he
  · exact Or.inr (by omega)

theorem sameBlock_height {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    {i j : Active μ r} (h : SameBlock μ r i j) :
    r+1 ≤ μ i.val ↔ r+1 ≤ μ j.val := by rw [h.1]

end D7MacdonaldBlocks

namespace MacdonaldRowTrace
variable {K : Type*} [Field K]

def matchedLetter : Letter → Letter
  | .down => .empty
  | .stay => .up
  | _ => .empty

theorem matchedLetter_charge (a : Letter) (ha : isService a = true) :
    letterCharge (matchedLetter a) = letterCharge a + 1 := by
  cases a <;> simp_all [isService, matchedLetter, letterCharge]

theorem wordPoly_matched (t : K) (a : Letter) (w : List Letter) (ha : isService a = true) :
    wordPoly t (matchedLetter a :: w) = wordPoly t w := by
  cases a <;> simp_all [isService, matchedLetter, wordPoly, factor]

def contractions : List Letter → List (ℕ × List Letter)
  | [] => []
  | a :: w =>
      let tail := (contractions w).map fun kv => (kv.1, a :: kv.2)
      if isService a then (score w, matchedLetter a :: w) :: tail else tail

theorem contractions_charge (w : List Letter) :
    ∀ kv ∈ contractions w, charge kv.2 = charge w + 1 := by
  induction w with
  | nil => simp [contractions]
  | cons a w ih =>
      intro kv hk
      by_cases ha : isService a = true
      · simp only [contractions, ha, ↓reduceIte, List.mem_cons] at hk
        rcases hk with hk | hk
        · subst kv
          rw [charge_cons, matchedLetter_charge a ha, charge_cons]
          omega
        · obtain ⟨⟨l,v⟩, hv, heq⟩ := List.mem_map.mp hk
          subst kv
          simp only [charge_cons]
          rw [ih (l,v) hv]
          omega
      · simp only [contractions, ha, ↓reduceIte] at hk
        obtain ⟨⟨l,v⟩, hv, heq⟩ := List.mem_map.mp hk
        subst kv
        simp only [charge_cons]
        rw [ih (l,v) hv]
        omega

noncomputable def weightedWords (t : K) (ls : List (ℕ × List Letter)) : K[X] :=
  (ls.map fun kv => C (t ^ kv.1) * wordPoly t kv.2).sum

@[simp] theorem weightedWords_nil (t : K) : weightedWords t [] = 0 := rfl
@[simp] theorem weightedWords_cons (t : K) (kv : ℕ × List Letter) (ls) :
    weightedWords t (kv::ls) = C (t ^ kv.1) * wordPoly t kv.2 + weightedWords t ls := rfl

theorem weightedWords_prefix (t : K) (a : Letter) (w : List Letter)
    (ls : List (ℕ × List Letter)) (hc : ∀ kv ∈ ls, charge kv.2 = charge w + 1) :
    weightedWords t (ls.map fun kv => (kv.1,a::kv.2)) =
      (factor a).comp (C (t ^ (charge w + 1)) * X) * weightedWords t ls := by
  revert hc
  induction ls with
  | nil => intro hc; simp
  | cons kv ls ih =>
      intro hc
      obtain ⟨k,v⟩ := kv
      have hv := hc (k,v) (by simp)
      have htail : ∀ z ∈ ls, charge z.2 = charge w + 1 := fun z hz => hc z (by simp [hz])
      simp only [List.map_cons, weightedWords_cons]
      rw [wordPoly, hv, ih htail]
      ring

theorem contractPoly_eq_contractions (t : K) (w : List Letter) :
    contractPoly t w = weightedWords t (contractions w) := by
  induction w with
  | nil => simp [contractPoly, contractions]
  | cons a w ih =>
      have hp := weightedWords_prefix t a w (contractions w) (contractions_charge w)
      by_cases ha : isService a = true
      · simp only [contractPoly, contractions, ha, ↓reduceIte, weightedWords_cons]
        rw [wordPoly_matched t a w ha, hp, ← ih]
        ring
      · simp [contractPoly, contractions, ha]
        rw [hp, ← ih]

end MacdonaldRowTrace

namespace D7MacdonaldAverage
open scoped BigOperators

variable {S G R : Type*} [Fintype S] [Fintype G] [Nonempty G]
  [CommRing R] [IsDomain R] [CharZero R]

theorem sum_averaged_weight (p : G → Equiv.Perm S) (f w : S → R)
    (hf : ∀ g x, f (p g x) = f x) :
    (∑ x, (∑ g, w (p g x)) * f x) = (Fintype.card G : R) * ∑ x, w x * f x := by
  classical
  have hs (g : G) : (∑ x, w (p g x) * f x) = ∑ x, w x * f x := by
    calc
      _ = ∑ x, w (p g x) * f (p g x) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hf]
      _ = _ := Fintype.sum_equiv (p g)
        (fun x => w (p g x) * f (p g x)) (fun x => w x * f x) (fun x => rfl)
  calc
    _ = ∑ g, ∑ x, w (p g x) * f x := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = ∑ _g : G, ∑ x, w x * f x := by simp_rw [hs]
    _ = _ := by simp [nsmul_eq_mul]

theorem sum_eq_of_equal_averages (p : G → Equiv.Perm S) (f w₀ w₁ : S → R)
    (hf : ∀ g x, f (p g x) = f x)
    (hw : ∀ x, (∑ g, w₀ (p g x)) = ∑ g, w₁ (p g x)) :
    (∑ x, w₀ x * f x) = ∑ x, w₁ x * f x := by
  have hc : (Fintype.card G : R) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hc
  rw [← sum_averaged_weight p f w₀ hf, ← sum_averaged_weight p f w₁ hf]
  apply Finset.sum_congr rfl
  intro x hx
  rw [hw]

end D7MacdonaldAverage

namespace D7MacdonaldCut
open OMA.S_arxiv_2610_29950
open D7MacdonaldBlocks

noncomputable def extendBasement {n : ℕ} {μ : Fin n → ℕ} {r : ℕ}
    (β : Active μ r → Fin n) (i : Fin n) : Fin n := by
  classical
  exact if h : r ≤ μ i then β ⟨i,h⟩ else i

noncomputable def typedCutSum {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (restricted : Bool) : MvPolynomial (Fin n) Weights :=
  cutSum μ r (extendBasement β) restricted

@[simp] theorem extendBasement_apply {n : ℕ} {μ : Fin n → ℕ} {r : ℕ}
    (β : Active μ r → Fin n) (i : Active μ r) : extendBasement β i.val = β i := by
  simp [extendBasement, i.property]

theorem typedCutSum_zero {n : ℕ} (μ : Fin n → ℕ) (res : Bool) :
    typedCutSum μ 0 (fun i => i.val) res = fillingSum μ res := by
  have he : extendBasement (μ:=μ) (r:=0) (fun i => i.val) = id := by
    funext i
    simp [extendBasement]
  rw [typedCutSum, he, cutSum_zero]

end D7MacdonaldCut

namespace D7MacdonaldCut
open OMA.S_arxiv_2610_29950
open D7MacdonaldBlocks

theorem mem_diagramFrom_iff {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (u : Box n) :
    u ∈ diagramFrom μ r ↔ r ≤ u.2 ∧ u.2 ≤ μ u.1 := by
  classical
  simp only [diagramFrom, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨i,j,hj,rfl⟩
    exact hj
  · intro h
    exact ⟨u.1,u.2,h,rfl⟩

@[simp] theorem cutLabel_basement {n : ℕ} {μ : Fin n → ℕ} {r : ℕ}
    (β : Active μ r → Fin n) (σ : CutFilling μ r) (i : Active μ r) :
    cutLabel (extendBasement β) σ (i.val,r) = β i := by
  classical
  have hu : (i.val,r) ∉ diagramFrom μ (r+1) := by
    intro h
    have h' := (mem_diagramFrom_iff μ (r+1) (i.val,r)).mp h
    omega
  simp [cutLabel, hu, extendBasement, i.property]

theorem cutAllowed_injective {n : ℕ} {μ : Fin n → ℕ} {r : ℕ}
    (β : Active μ r → Fin n) (σ : CutFilling μ r) (res : Bool)
    (ha : cutAllowed μ r (extendBasement β) σ res) : Function.Injective β := by
  classical
  intro i j he
  by_contra hij
  have hi : (i.val,r) ∈ diagramFrom μ r :=
    (mem_diagramFrom_iff μ r _).mpr ⟨le_rfl,i.property⟩
  have hj : (j.val,r) ∈ diagramFrom μ r :=
    (mem_diagramFrom_iff μ r _).mpr ⟨le_rfl,j.property⟩
  have hatt : Attacks (i.val,r) (j.val,r) := by
    refine ⟨?_, Or.inl rfl⟩
    intro h
    apply hij
    apply Subtype.ext
    exact congrArg Prod.fst h
  have hneq := ha.1 (i.val,r) hi (j.val,r) hj hatt
  have hbad : β i ≠ β j := by simpa only [cutLabel_basement] using hneq
  exact hbad he

theorem typedCutSum_eq_zero_of_noninjective {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (res : Bool) (hβ : ¬Function.Injective β) :
    typedCutSum μ r β res = 0 := by
  classical
  unfold typedCutSum cutSum
  apply Finset.sum_eq_zero
  intro σ hσ
  have ha := (Finset.mem_filter.mp hσ).2
  exact False.elim (hβ (cutAllowed_injective β σ res ha))

theorem hitting_basement_iff {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (i : Active μ r) (j : Active μ (r+1)) :
    (i.val,r) ∈ hittingBoxes μ (j.val,r+1) ↔
      i.val < j.val ∧ SameBlock μ r i (lowerActive j) := by
  classical
  have hl : (i.val,r) ∈ hittingBoxes μ (j.val,r+1) ↔
      i.val < j.val ∧ μ i.val = μ j.val ∧
        ∀ k : Fin n, i.val < k → k < j.val → μ k = μ j.val ∨ μ k < r := by
    simp [hittingBoxes, mem_diagramFrom_iff, i.property]
  rw [hl]
  simp only [SameBlock, lowerActive]
  constructor
  · rintro ⟨hij,hm,hall⟩
    refine ⟨hij,hm,?_⟩
    intro k hk hk'
    have hlo : min i.val.val j.val.val = i.val.val := min_eq_left (Nat.le_of_lt hij)
    have hhi : max i.val.val j.val.val = j.val.val := max_eq_right (Nat.le_of_lt hij)
    rw [hlo] at hk
    rw [hhi] at hk'
    simpa only [hm] using hall k hk hk'
  · rintro ⟨hij,hm,hall⟩
    refine ⟨hij,hm,?_⟩
    intro k hk hk'
    have hlo : min i.val.val j.val.val = i.val.val := min_eq_left (Nat.le_of_lt hij)
    have hhi : max i.val.val j.val.val = j.val.val := max_eq_right (Nat.le_of_lt hij)
    have hh := hall k (by rw [hlo]; exact hk) (by rw [hhi]; exact hk')
    simpa only [hm] using hh

end D7MacdonaldCut

namespace D7MacdonaldParameters
open OMA.S_arxiv_2610_29950
abbrev BaseRing := MvPolynomial (Fin 2) ℚ

theorem parameter_ne_zero (i : Fin 2) : parameter i ≠ 0 := by
  intro h
  apply MvPolynomial.X_ne_zero (R := ℚ) i
  apply IsFractionRing.injective BaseRing Weights
  simpa [parameter] using h

theorem parameter_denominator_ne_zero (l k : ℕ) (hl : 0 < l) :
    1 - parameter 0 ^ l * parameter 1 ^ k ≠ 0 := by
  intro h
  have he : (1 : Weights) = parameter 0 ^ l * parameter 1 ^ k := sub_eq_zero.mp h
  have hp : (1 : BaseRing) = MvPolynomial.X (0 : Fin 2) ^ l * MvPolynomial.X (1 : Fin 2) ^ k := by
    apply IsFractionRing.injective BaseRing Weights
    simpa [parameter, map_pow, map_mul] using he
  have hc := congrArg (MvPolynomial.eval fun _ : Fin 2 => (0 : ℚ)) hp
  simpa [Nat.ne_of_gt hl] using hc

end D7MacdonaldParameters

namespace MacdonaldRowTrace
variable {K : Type*} [Field K]

theorem wordPoly_map_congr {ι : Type*} (t : K) (ls : List ι) (f g : ι → Letter)
    (h : ∀ i, letterCharge (f i) = letterCharge (g i) ∧ (factor (f i) : K[X]) = factor (g i)) :
    charge (ls.map f) = charge (ls.map g) ∧ wordPoly t (ls.map f) = wordPoly t (ls.map g) := by
  induction ls with
  | nil => simp [wordPoly]
  | cons a ls ih =>
      obtain ⟨hc,hp⟩ := ih
      constructor
      · simp only [List.map_cons, charge_cons, (h a).1, hc]
      · simp only [List.map_cons, wordPoly, (h a).2, hc, hp]

theorem charge_map_zero {ι : Type*} (f : ι → Letter)
    (hf : ∀ i, letterCharge (f i) = 0) (ls : List ι) : charge (ls.map f) = 0 := by
  induction ls with
  | nil => rfl
  | cons a ls ih => simpa only [List.map_cons, charge_cons, hf a, zero_add] using ih

theorem wordPoly_map_zeroCharge {ι : Type*} (t : K) (f : ι → Letter)
    (hf : ∀ i, letterCharge (f i) = 0) (ls : List ι) :
    wordPoly t (ls.map f) = (ls.map fun i => (factor (f i) : K[X])).prod := by
  induction ls with
  | nil => simp [wordPoly]
  | cons a ls ih => simp [wordPoly, charge_map_zero f hf, ih]

theorem wordPoly_labelWord_empty {n : ℕ} (t : K) (E : Finset (Fin n)) :
    wordPoly t (labelWord ∅ ∅ E) = (X : K[X]) ^ E.card := by
  classical
  have hc (i : Fin n) : letterCharge (atom ∅ ∅ E i) = 0 := by
    by_cases he : i ∈ E <;> simp [atom, letterCharge, he]
  have hf (i : Fin n) : (factor (atom ∅ ∅ E i) : K[X]) = if i ∈ E then X else 1 := by
    by_cases he : i ∈ E <;> simp [atom, factor, he]
  have hp := wordPoly_map_zeroCharge t (atom ∅ ∅ E) hc (List.finRange n)
  have hh : wordPoly t (labelWord ∅ ∅ E) = ∏ i : Fin n, (factor (atom ∅ ∅ E i) : K[X]) := by
    simpa only [labelWord, ← List.ofFn_eq_map, List.prod_ofFn] using hp
  rw [hh]
  simp_rw [hf]
  rw [Fintype.prod_ite_mem]
  simp

theorem trace_labelWord_empty {n : ℕ} (Q t : K)
    (h : ∀ k : ℕ, 1-Q*t^k ≠ 0) (E : Finset (Fin n)) :
    (1-Q*t^E.card) * trace Q t (wordPoly t (labelWord ∅ ∅ E)) = 1 := by
  rw [wordPoly_labelWord_empty]
  have hm : (X : K[X]) ^ E.card = monomial E.card (1 : K) := by
    simp [← C_mul_X_pow_eq_monomial]
  rw [hm, trace_monomial]
  field_simp [h E.card]

theorem wordPoly_labelWord_erase_common {n : ℕ} (t : K) (A B E : Finset (Fin n))
    (b : Fin n) (ha : b ∈ A) (hb : b ∈ B) (he : b ∉ E) :
    wordPoly t (labelWord A B E) = wordPoly t (labelWord (A.erase b) (B.erase b) E) := by
  classical
  have hpoint (i : Fin n) :
      letterCharge (atom A B E i) = letterCharge (atom (A.erase b) (B.erase b) E i) ∧
      (factor (atom A B E i) : K[X]) = factor (atom (A.erase b) (B.erase b) E i) := by
    by_cases hi : i = b
    · subst i
      simp [atom, ha, hb, he, letterCharge, factor]
    · simp [atom, Finset.mem_erase, hi, Ne.symm hi]
  have hp := wordPoly_map_congr t (List.finRange n) (atom A B E)
    (atom (A.erase b) (B.erase b) E) hpoint
  simpa only [labelWord, List.ofFn_eq_map] using hp.2

theorem atom_score {n : ℕ} (A B E : Finset (Fin n))
    (hAE : Disjoint A E) (hBE : Disjoint B E) (i : Fin n) :
    letterScore (atom A B E i) = (if i ∈ A then 1 else 0) + (if i ∈ E then 1 else 0) := by
  classical
  have hnAE : ¬(i ∈ A ∧ i ∈ E) := by
    rintro ⟨ha,he⟩
    exact Finset.disjoint_left.mp hAE ha he
  have hnBE : ¬(i ∈ B ∧ i ∈ E) := by
    rintro ⟨hb,he⟩
    exact Finset.disjoint_left.mp hBE hb he
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> by_cases he : i ∈ E <;>
    simp_all [atom, letterScore]

theorem labelWord_score {n : ℕ} (A B E : Finset (Fin n))
    (hAE : Disjoint A E) (hBE : Disjoint B E) :
    score (labelWord A B E) = A.card + E.card := by
  classical
  simp only [score, labelWord, List.map_ofFn, List.sum_ofFn]
  change (∑ i : Fin n, letterScore (atom A B E i)) = A.card + E.card
  simp_rw [atom_score A B E hAE hBE]
  rw [Finset.sum_add_distrib]
  simp

end MacdonaldRowTrace

namespace MacdonaldRowTrace
variable {K : Type*} [Field K]

def taggedContractions {ι : Type*} (f : ι → Letter) : List ι → List (ι × List ι × List Letter)
  | [] => []
  | x::xs =>
      let tail := (taggedContractions f xs).map fun q => (q.1,q.2.1,f x::q.2.2)
      if isService (f x) then (x,xs,matchedLetter (f x)::xs.map f)::tail else tail

theorem contractions_map_tagged {ι : Type*} (f : ι → Letter) (ls : List ι) :
    contractions (ls.map f) = (taggedContractions f ls).map
      (fun q => (score (q.2.1.map f),q.2.2)) := by
  induction ls with
  | nil => simp [contractions, taggedContractions]
  | cons x xs ih =>
      by_cases ha : isService (f x) = true <;>
        simp [contractions, taggedContractions, ha, ih, List.map_map, Function.comp_def]

theorem taggedContractions_labels {ι : Type*} (f : ι → Letter) (ls : List ι) :
    (taggedContractions f ls).map Prod.fst = ls.filter (fun x => isService (f x)) := by
  induction ls with
  | nil => simp [taggedContractions]
  | cons x xs ih =>
      by_cases ha : isService (f x) = true <;>
        simp [taggedContractions, ha, List.map_map, Function.comp_def, ih]

theorem isService_atom_iff {n : ℕ} (A B E : Finset (Fin n)) (i : Fin n) :
    isService (atom A B E i) = true ↔ i ∈ A := by
  classical
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> by_cases he : i ∈ E <;>
    simp [atom, isService, ha, hb, he]

theorem atom_erase_other {n : ℕ} (A B E : Finset (Fin n)) (a i : Fin n) (hi : i ≠ a) :
    atom (A.erase a) B E i = atom A B E i := by
  classical
  simp [atom, Finset.mem_erase, hi]

theorem atom_erase_service {n : ℕ} (A B E : Finset (Fin n)) (a : Fin n)
    (ha : a ∈ A) (he : a ∉ E) : atom (A.erase a) B E a = matchedLetter (atom A B E a) := by
  classical
  by_cases hb : a ∈ B <;> simp [atom, matchedLetter, ha, hb, he]

theorem atom_map_erase_of_not_mem {n : ℕ} (A B E : Finset (Fin n)) (a : Fin n)
    (ls : List (Fin n)) (ha : a ∉ ls) :
    ls.map (atom (A.erase a) B E) = ls.map (atom A B E) := by
  apply List.map_congr_left
  intro i hi
  apply atom_erase_other
  intro he
  subst i
  exact ha hi

theorem tagged_word_eq {n : ℕ} (A B E : Finset (Fin n)) (hAE : Disjoint A E)
    (ls : List (Fin n)) (hnd : ls.Nodup) :
    ∀ q ∈ taggedContractions (atom A B E) ls,
      q.1 ∈ A ∧ q.1 ∈ ls ∧ q.2.2 = ls.map (atom (A.erase q.1) B E) := by
  classical
  induction ls with
  | nil => simp [taggedContractions]
  | cons x xs ih =>
      have hnot : x ∉ xs := (List.nodup_cons.mp hnd).1
      have hxs : xs.Nodup := (List.nodup_cons.mp hnd).2
      intro q hq
      by_cases hs : isService (atom A B E x) = true
      · simp only [taggedContractions, hs, ↓reduceIte, List.mem_cons] at hq
        rcases hq with hq | hq
        · subst q
          have hx : x ∈ A := (isService_atom_iff A B E x).mp hs
          have he : x ∉ E := Finset.disjoint_left.mp hAE hx
          refine ⟨hx,by simp,?_⟩
          simp only [List.map_cons, atom_erase_service A B E x hx he]
          rw [atom_map_erase_of_not_mem A B E x xs hnot]
        · obtain ⟨⟨a,rest,v⟩, hv, heq⟩ := List.mem_map.mp hq
          subst q
          obtain ⟨ha,ham,hv⟩ := ih hxs (a,rest,v) hv
          change v = xs.map (atom (A.erase a) B E) at hv
          have hxa : x ≠ a := by intro h; subst a; exact hnot ham
          refine ⟨ha,by simp [ham],?_⟩
          simp only [List.map_cons, atom_erase_other A B E a x hxa, hv]
      · simp only [taggedContractions] at hq
        rw [if_neg hs] at hq
        obtain ⟨⟨a,rest,v⟩, hv, heq⟩ := List.mem_map.mp hq
        subst q
        obtain ⟨ha,ham,hv⟩ := ih hxs (a,rest,v) hv
        change v = xs.map (atom (A.erase a) B E) at hv
        have hxa : x ≠ a := by intro h; subst a; exact hnot ham
        refine ⟨ha,by simp [ham],?_⟩
        simp only [List.map_cons, atom_erase_other A B E a x hxa, hv]

end MacdonaldRowTrace

namespace MacdonaldRowTrace
variable {K : Type*} [Field K]

theorem trace_weightedWords_right (Q t : K) (ht : t ≠ 0)
    (ls : List (ℕ × List Letter)) (s : List Letter) :
    trace Q t ((weightedWords t ls).comp (C (t ^ charge s) * X) * wordPoly t s) =
      (ls.map fun kv => t^kv.1 * trace Q t (wordPoly t (kv.2 ++ s))).sum := by
  induction ls with
  | nil => simp
  | cons kv ls ih =>
      obtain ⟨k,v⟩ := kv
      simp only [weightedWords_cons, add_comp, mul_comp, C_comp, add_mul, trace_add,
        List.map_cons, List.sum_cons, ih]
      rw [mul_assoc, trace_C_mul, ← wordPoly_append t ht]

theorem trace_weightedWords_left (Q t : K) (ht : t ≠ 0) (p : List Letter) (c : ℤ)
    (ls : List (ℕ × List Letter)) (hc : ∀ kv ∈ ls, charge kv.2 = c) :
    trace Q t ((wordPoly t p).comp (C (t ^ c) * X) * weightedWords t ls) =
      (ls.map fun kv => t^kv.1 * trace Q t (wordPoly t (p ++ kv.2))).sum := by
  revert hc
  induction ls with
  | nil => intro hc; simp
  | cons kv ls ih =>
      obtain ⟨k,v⟩ := kv
      intro hc
      have hv := hc (k,v) (by simp)
      have htail : ∀ z ∈ ls, charge z.2 = c := fun z hz => hc z (by simp [hz])
      simp only [weightedWords_cons, mul_add, trace_add, List.map_cons, List.sum_cons]
      rw [ih htail]
      congr 1
      have he : (wordPoly t p).comp (C (t ^ c) * X) * (C (t ^ k) * wordPoly t v) =
          C (t ^ k) * ((wordPoly t p).comp (C (t ^ c) * X) * wordPoly t v) := by ring
      rw [he, trace_C_mul, wordPoly_append t ht, hv]

theorem trace_carrier_expanded (Q t : K) (ht : t ≠ 0)
    (h : ∀ n : ℕ, 1-Q*t^n ≠ 0) (p s : List Letter)
    (hc : charge p + charge s = -1) :
    (1-Q*t^(score p+score s)) * trace Q t (wordPoly t (p ++ .up :: s)) =
      (1-t) *
        (( (contractions p).map fun kv => t^kv.1 * trace Q t (wordPoly t (kv.2 ++ s))).sum +
          Q*t^score p *
            ((contractions s).map fun kv => t^kv.1 * trace Q t (wordPoly t (p ++ kv.2))).sum) := by
  have hh := trace_carrier_circuit Q t ht h p s hc
  dsimp only at hh
  rw [contractPoly_eq_contractions, contractPoly_eq_contractions,
    trace_weightedWords_right Q t ht, trace_weightedWords_left Q t ht p (charge s+1)
      (contractions s) (contractions_charge s)] at hh
  have he : wordPoly t (p ++ .up :: s) =
      (wordPoly t p).comp (C (t ^ (charge s+1)) * X) * wordPoly t s := by
    rw [wordPoly_append t ht]
    simp [wordPoly, factor, charge_cons, letterCharge, add_comm]
  rw [← he] at hh
  exact hh

end MacdonaldRowTrace

namespace MacdonaldRowTrace
variable {K : Type*} [Field K]

theorem tagged_label_mem {ι : Type*} (f : ι → Letter) (ls : List ι)
    (q : ι × List ι × List Letter) (hq : q ∈ taggedContractions f ls) : q.1 ∈ ls := by
  have hh : q.1 ∈ (taggedContractions f ls).map Prod.fst := List.mem_map_of_mem hq
  rw [taggedContractions_labels] at hh
  exact (List.mem_filter.mp hh).1

theorem tagged_suffix {ι : Type*} [LinearOrder ι] (f : ι → Letter)
    (ls : List ι) (hs : ls.Pairwise (· < ·)) :
    ∀ q ∈ taggedContractions f ls, q.2.1 = ls.filter (fun x => decide (q.1 < x)) := by
  induction ls with
  | nil => simp [taggedContractions]
  | cons x xs ih =>
      have hhead := (List.pairwise_cons.mp hs).1
      have htail := (List.pairwise_cons.mp hs).2
      intro q hq
      by_cases ha : isService (f x) = true
      · simp only [taggedContractions, ha, ↓reduceIte, List.mem_cons] at hq
        rcases hq with hq | hq
        · subst q
          have hf : xs.filter (fun y => decide (x < y)) = xs := by
            apply List.filter_eq_self.mpr
            intro y hy
            simpa using hhead y hy
          simpa [hf]
        · obtain ⟨⟨a,rest,v⟩, hv, heq⟩ := List.mem_map.mp hq
          subst q
          have ham := tagged_label_mem f xs (a,rest,v) hv
          have hxa := hhead a ham
          have hax : ¬a < x := not_lt_of_ge (le_of_lt hxa)
          simpa [hax] using ih htail (a,rest,v) hv
      · simp only [taggedContractions] at hq
        rw [if_neg ha] at hq
        obtain ⟨⟨a,rest,v⟩, hv, heq⟩ := List.mem_map.mp hq
        subst q
        have ham := tagged_label_mem f xs (a,rest,v) hv
        have hxa := hhead a ham
        have hax : ¬a < x := not_lt_of_ge (le_of_lt hxa)
        simpa [hax] using ih htail (a,rest,v) hv

theorem finRange_split {n : ℕ} (b : Fin n) :
    (List.finRange n).take b.val ++ b :: (List.finRange n).drop (b.val+1) = List.finRange n := by
  have hh := List.take_append_drop b.val (List.finRange n)
  have hlen : b.val < (List.finRange n).length := by simpa using b.isLt
  have he : (List.finRange n)[b.val] = b := by
    apply Fin.ext
    simp
  rw [List.drop_eq_getElem_cons hlen, he] at hh
  exact hh

theorem labelWord_split_source {n : ℕ} (A B E : Finset (Fin n)) (b : Fin n)
    (ha : b ∉ A) (hb : b ∈ B) :
    labelWord A B E =
      ((List.finRange n).take b.val).map (atom A B E) ++ .up ::
        ((List.finRange n).drop (b.val+1)).map (atom A B E) := by
  classical
  have hh := congrArg (List.map (atom A B E)) (finRange_split b)
  have he : atom A B E b = .up := by simp [atom, ha, hb]
  simp only [List.map_append, List.map_cons, he] at hh
  simpa only [labelWord, List.ofFn_eq_map] using hh.symm

theorem wordPoly_empty_middle (t : K) (p s : List Letter) :
    wordPoly t (p ++ .empty :: s) = wordPoly t (p ++ s) := by
  induction p with
  | nil => simp [wordPoly, factor]
  | cons a p ih => simp [wordPoly, factor, charge_append, charge_cons, letterCharge, ih]

end MacdonaldRowTrace

namespace MacdonaldRowTrace
variable {K : Type*} [Field K]

theorem list_sum_map_filter {ι R : Type*} [AddMonoid R] (ls : List ι)
    (p : ι → Bool) (f : ι → R) :
    ((ls.filter p).map f).sum = (ls.map fun i => if p i then f i else 0).sum := by
  induction ls with
  | nil => simp
  | cons x xs ih => by_cases hp : p x = true <;> simp [hp, ih]

theorem sum_filter_finRange {n : ℕ} {R : Type*} [AddCommMonoid R]
    (p : Fin n → Bool) (f : Fin n → R) :
    (((List.finRange n).filter p).map f).sum = ∑ i : Fin n, if p i then f i else 0 := by
  have hh := list_sum_map_filter (List.finRange n) p f
  simpa only [← List.ofFn_eq_map, List.sum_ofFn] using hh

theorem atom_score_indicator {n : ℕ} (A B E : Finset (Fin n))
    (hAE : Disjoint A E) (hBE : Disjoint B E) (i : Fin n) :
    letterScore (atom A B E i) = if i ∈ A ∪ E then 1 else 0 := by
  classical
  rw [atom_score A B E hAE hBE]
  by_cases ha : i ∈ A
  · have he : i ∉ E := Finset.disjoint_left.mp hAE ha
    simp [ha, he]
  · simp [ha]

theorem score_filter_finRange {n : ℕ} (A B E : Finset (Fin n))
    (hAE : Disjoint A E) (hBE : Disjoint B E) (p : Fin n → Bool) :
    score (((List.finRange n).filter p).map (atom A B E)) =
      ((A ∪ E).filter fun i => p i).card := by
  classical
  unfold score
  rw [List.map_map]
  change (((List.finRange n).filter p).map fun i => letterScore (atom A B E i)).sum = _
  rw [sum_filter_finRange]
  have hh (i : Fin n) : (if p i then letterScore (atom A B E i) else 0) =
      if i ∈ (A ∪ E).filter (fun i => p i) then 1 else 0 := by
    rw [atom_score_indicator A B E hAE hBE]
    by_cases hp : p i = true <;> by_cases hu : i ∈ A ∪ E <;> simp [hp,hu]
  simp_rw [hh]
  simp
  congr 1
  ext i
  simp

theorem filter_split_sorted {ι : Type*} [LinearOrder ι] (p s : List ι) (b : ι)
    (hs : (p ++ b::s).Pairwise (· < ·)) :
    (p ++ b::s).filter (fun x => decide (x < b)) = p ∧
      (p ++ b::s).filter (fun x => decide (b < x)) = s := by
  have hpairs := List.pairwise_append.mp hs
  have hleft (x) (hx : x ∈ p) : x < b := hpairs.2.2 x hx b (by simp)
  have hright (x) (hx : x ∈ s) : b < x := (List.pairwise_cons.mp hpairs.2.1).1 x hx
  have hp₁ : p.filter (fun x => decide (x < b)) = p := by
    apply List.filter_eq_self.mpr
    intro x hx
    simpa using hleft x hx
  have hp₀ : p.filter (fun x => decide (b < x)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simpa using not_lt_of_ge (le_of_lt (hleft x hx))
  have hs₁ : s.filter (fun x => decide (b < x)) = s := by
    apply List.filter_eq_self.mpr
    intro x hx
    simpa using hright x hx
  have hs₀ : s.filter (fun x => decide (x < b)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simpa using not_lt_of_ge (le_of_lt (hright x hx))
  simp [List.filter_append, hp₁,hp₀,hs₁,hs₀]

def prefixLabels {n : ℕ} (b : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (i < b)

def suffixLabels {n : ℕ} (b : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (b < i)

@[simp] theorem mem_prefixLabels {n : ℕ} (b i : Fin n) : i ∈ prefixLabels b ↔ i < b := by
  simp [prefixLabels]
@[simp] theorem mem_suffixLabels {n : ℕ} (b i : Fin n) : i ∈ suffixLabels b ↔ b < i := by
  simp [suffixLabels]

theorem prefix_suffix_split {n : ℕ} (b : Fin n) :
    prefixLabels b ++ b :: suffixLabels b = List.finRange n := by
  let p := (List.finRange n).take b.val
  let s := (List.finRange n).drop (b.val+1)
  have hh : p ++ b::s = List.finRange n := finRange_split b
  have hs : (p ++ b::s).Pairwise (· < ·) := by rw [hh]; exact List.pairwise_lt_finRange n
  have hf := filter_split_sorted p s b hs
  have hp : prefixLabels b = p := by unfold prefixLabels; rw [←hh]; exact hf.1
  have ht : suffixLabels b = s := by unfold suffixLabels; rw [←hh]; exact hf.2
  rw [hp,ht]
  exact hh

theorem labelWord_split_filtered {n : ℕ} (A B E : Finset (Fin n)) (b : Fin n) :
    labelWord A B E = (prefixLabels b).map (atom A B E) ++ atom A B E b ::
      (suffixLabels b).map (atom A B E) := by
  have hh := congrArg (List.map (atom A B E)) (prefix_suffix_split b)
  simpa only [List.map_append, List.map_cons, labelWord, List.ofFn_eq_map] using hh.symm

theorem prefixLabels_nodup {n : ℕ} (b : Fin n) : (prefixLabels b).Nodup :=
  List.Pairwise.filter _ (List.nodup_finRange n)
theorem suffixLabels_nodup {n : ℕ} (b : Fin n) : (suffixLabels b).Nodup :=
  List.Pairwise.filter _ (List.nodup_finRange n)
theorem prefixLabels_pairwise {n : ℕ} (b : Fin n) : (prefixLabels b).Pairwise (· < ·) :=
  List.Pairwise.filter _ (List.pairwise_lt_finRange n)
theorem suffixLabels_pairwise {n : ℕ} (b : Fin n) : (suffixLabels b).Pairwise (· < ·) :=
  List.Pairwise.filter _ (List.pairwise_lt_finRange n)

end MacdonaldRowTrace

namespace MacdonaldRowTrace
noncomputable local instance d7DecidableProp_0 (p : Prop) : Decidable p := Classical.propDecidable p

@[simp] theorem cyclic_same {ι : Type*} [LinearOrder ι] (a b : ι) : ¬cyclic a a b := by
  unfold cyclic
  rintro (h|h|h)
  · exact (lt_irrefl a) h.1
  · exact lt_asymm h.1 h.2
  · exact (lt_irrefl a) h.2

theorem cyclic_of_lt {ι : Type*} [LinearOrder ι] {a b : ι} (hab : a < b) (x : ι) :
    cyclic a x b ↔ a < x ∧ x < b := by
  have hba : ¬b < a := not_lt_of_ge (le_of_lt hab)
  simp [cyclic,hba]

theorem cyclic_of_gt {ι : Type*} [LinearOrder ι] {a b : ι} (hba : b < a) (x : ι) :
    cyclic a x b ↔ x < b ∨ a < x := by
  unfold cyclic
  constructor
  · rintro (h|h|h)
    · exact Or.inl h.2
    · exact Or.inl h.1
    · exact Or.inr h.2
  · rintro (h|h)
    · exact Or.inr (Or.inl ⟨h,hba⟩)
    · exact Or.inr (Or.inr ⟨hba,h⟩)

theorem cyclic_filter_erase {n : ℕ} (A E : Finset (Fin n)) (a b : Fin n) :
    ((A ∪ E).filter fun x => cyclic a x b) = ((E ∪ A.erase a).filter fun x => cyclic a x b) := by
  classical
  ext x
  by_cases hx : x = a
  · subst x; simp
  · simp [Finset.mem_erase,hx,Ne.symm hx,or_comm]

theorem score_prefix_stop {n : ℕ} (A B E : Finset (Fin n))
    (hAE : Disjoint A E) (hBE : Disjoint B E) (a b : Fin n) (hab : a < b) :
    score (((prefixLabels b).filter fun i => decide (a < i)).map (atom A B E)) =
      ((E ∪ A.erase a).filter fun i => cyclic a i b).card := by
  classical
  calc
    _ = ((A ∪ E).filter fun i => cyclic a i b).card := by
      unfold prefixLabels
      rw [List.filter_filter, score_filter_finRange A B E hAE hBE]
      congr 1
      ext i
      simp [cyclic_of_lt hab,and_assoc,and_comm,and_left_comm]
    _ = _ := congrArg Finset.card (cyclic_filter_erase A E a b)

theorem score_suffix_stop {n : ℕ} (A B E : Finset (Fin n))
    (hAE : Disjoint A E) (hBE : Disjoint B E) (a b : Fin n) (hba : b < a) :
    score (((suffixLabels b).filter fun i => decide (a < i)).map (atom A B E)) =
      ((A ∪ E).filter fun i => a < i).card := by
  classical
  unfold suffixLabels
  rw [List.filter_filter, score_filter_finRange A B E hAE hBE]
  congr 1
  ext i
  simp only [Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hu,ha,hb⟩
    exact ⟨hu,ha⟩
  · rintro ⟨hu,ha⟩
    exact ⟨hu,ha,lt_trans hba ha⟩

theorem score_wrapped_stop {n : ℕ} (A B E : Finset (Fin n))
    (hAE : Disjoint A E) (hBE : Disjoint B E) (a b : Fin n) (hba : b < a) :
    score ((prefixLabels b).map (atom A B E)) +
      score (((suffixLabels b).filter fun i => decide (a < i)).map (atom A B E)) =
        ((E ∪ A.erase a).filter fun i => cyclic a i b).card := by
  classical
  have hp : score ((prefixLabels b).map (atom A B E)) =
      ((A ∪ E).filter fun i => i < b).card := by
    simpa [prefixLabels] using score_filter_finRange A B E hAE hBE (fun i => decide (i < b))
  rw [hp, score_suffix_stop A B E hAE hBE a b hba]
  have hd : Disjoint ((A ∪ E).filter fun i => i < b) ((A ∪ E).filter fun i => a < i) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact not_lt_of_ge (le_of_lt hba) (lt_trans (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2)
  have hu : ((A ∪ E).filter fun i => i < b) ∪ ((A ∪ E).filter fun i => a < i) =
      ((A ∪ E).filter fun i => cyclic a i b) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, cyclic_of_gt hba]
    tauto
  calc
    _ = (((A ∪ E).filter fun i => i < b) ∪ ((A ∪ E).filter fun i => a < i)).card :=
      (Finset.card_union_of_disjoint hd).symm
    _ = ((A ∪ E).filter fun i => cyclic a i b).card := congrArg Finset.card hu
    _ = _ := congrArg Finset.card (cyclic_filter_erase A E a b)

end MacdonaldRowTrace

namespace MacdonaldRowTrace
variable {K : Type*} [Field K]

theorem atom_eraseB_other {n : ℕ} (A B E : Finset (Fin n)) (b i : Fin n) (hi : i ≠ b) :
    atom A (B.erase b) E i = atom A B E i := by
  classical
  simp [atom, Finset.mem_erase, hi]

theorem atom_map_eraseB_of_not_mem {n : ℕ} (A B E : Finset (Fin n)) (b : Fin n)
    (ls : List (Fin n)) (hb : b ∉ ls) :
    ls.map (atom A (B.erase b) E) = ls.map (atom A B E) := by
  apply List.map_congr_left
  intro i hi
  apply atom_eraseB_other
  intro he
  subst i
  exact hb hi

theorem prefix_stop_word {n : ℕ} (t : K) (A B E : Finset (Fin n))
    (hAE : Disjoint A E) (b : Fin n) (hbA : b ∉ A) (hbE : b ∉ E)
    (q : Fin n × List (Fin n) × List Letter)
    (hq : q ∈ taggedContractions (atom A B E) (prefixLabels b)) :
    wordPoly t (q.2.2 ++ (suffixLabels b).map (atom A B E)) =
      wordPoly t (labelWord (A.erase q.1) (B.erase b) E) := by
  classical
  obtain ⟨ha,ham,hw⟩ := tagged_word_eq A B E hAE (prefixLabels b) (prefixLabels_nodup b) q hq
  have hab : q.1 < b := (mem_prefixLabels b q.1).mp ham
  have hnotS : q.1 ∉ suffixLabels b := by
    intro h
    exact lt_asymm hab ((mem_suffixLabels b q.1).mp h)
  have hP := atom_map_eraseB_of_not_mem (A.erase q.1) B E b (prefixLabels b) (by simp)
  have hS : (suffixLabels b).map (atom (A.erase q.1) (B.erase b) E) =
      (suffixLabels b).map (atom A B E) := by
    rw [atom_map_eraseB_of_not_mem (A.erase q.1) B E b (suffixLabels b) (by simp),
      atom_map_erase_of_not_mem A B E q.1 (suffixLabels b) hnotS]
  have he : atom (A.erase q.1) (B.erase b) E b = .empty := by
    simp [atom, Finset.mem_erase, hbA,hbE]
  rw [labelWord_split_filtered (A.erase q.1) (B.erase b) E b, he,
    wordPoly_empty_middle, hP,hS,←hw]

theorem suffix_stop_word {n : ℕ} (t : K) (A B E : Finset (Fin n))
    (hAE : Disjoint A E) (b : Fin n) (hbA : b ∉ A) (hbE : b ∉ E)
    (q : Fin n × List (Fin n) × List Letter)
    (hq : q ∈ taggedContractions (atom A B E) (suffixLabels b)) :
    wordPoly t ((prefixLabels b).map (atom A B E) ++ q.2.2) =
      wordPoly t (labelWord (A.erase q.1) (B.erase b) E) := by
  classical
  obtain ⟨ha,ham,hw⟩ := tagged_word_eq A B E hAE (suffixLabels b) (suffixLabels_nodup b) q hq
  have hba : b < q.1 := (mem_suffixLabels b q.1).mp ham
  have hnotP : q.1 ∉ prefixLabels b := by
    intro h
    exact lt_asymm hba ((mem_prefixLabels b q.1).mp h)
  have hP : (prefixLabels b).map (atom (A.erase q.1) (B.erase b) E) =
      (prefixLabels b).map (atom A B E) := by
    rw [atom_map_eraseB_of_not_mem (A.erase q.1) B E b (prefixLabels b) (by simp),
      atom_map_erase_of_not_mem A B E q.1 (prefixLabels b) hnotP]
  have hS := atom_map_eraseB_of_not_mem (A.erase q.1) B E b (suffixLabels b) (by simp)
  have he : atom (A.erase q.1) (B.erase b) E b = .empty := by
    simp [atom, Finset.mem_erase, hbA,hbE]
  rw [labelWord_split_filtered (A.erase q.1) (B.erase b) E b, he,
    wordPoly_empty_middle, hP,hS,←hw]

theorem source_split_charge {n : ℕ} (A B E : Finset (Fin n))
    (hcard : A.card = B.card) (b : Fin n) (hbA : b ∉ A) (hbB : b ∈ B) :
    charge ((prefixLabels b).map (atom A B E)) +
      charge ((suffixLabels b).map (atom A B E)) = -1 := by
  classical
  have hup : atom A B E b = .up := by simp [atom,hbA,hbB]
  have hh := labelWord_charge A B E
  rw [labelWord_split_filtered A B E b, hup, charge_append, charge_cons] at hh
  simp only [letterCharge] at hh
  omega

theorem source_split_score {n : ℕ} (A B E : Finset (Fin n))
    (hAE : Disjoint A E) (hBE : Disjoint B E) (b : Fin n) (hbA : b ∉ A) (hbB : b ∈ B) :
    score ((prefixLabels b).map (atom A B E)) +
      score ((suffixLabels b).map (atom A B E)) = A.card + E.card := by
  classical
  have hup : atom A B E b = .up := by simp [atom,hbA,hbB]
  have hh := labelWord_score A B E hAE hBE
  rw [labelWord_split_filtered A B E b, hup, score_append, score_cons] at hh
  simpa only [letterScore,zero_add] using hh

end MacdonaldRowTrace

namespace MacdonaldRowTrace
variable {K : Type*} [Field K]

noncomputable abbrev cycleCount {n : ℕ} (A E : Finset (Fin n)) (a b : Fin n) : ℕ := by
  classical
  exact ((E ∪ A.erase a).filter fun i => cyclic a i b).card

theorem contractions_tagged_sum {ι R : Type*} [AddMonoid R]
    (f : ι → Letter) (ls : List ι) (F : ℕ → List Letter → R) :
    ((contractions (ls.map f)).map (fun kv => F kv.1 kv.2)).sum =
      ((taggedContractions f ls).map fun q => F (score (q.2.1.map f)) q.2.2).sum := by
  simp only [contractions_map_tagged, List.map_map, Function.comp_def]

theorem tagged_sum_eq_filter_sum {ι R : Type*} [AddMonoid R]
    (f : ι → Letter) (ls : List ι) (F : ι × List ι × List Letter → R) (g : ι → R)
    (h : ∀ q ∈ taggedContractions f ls, F q = g q.1) :
    ((taggedContractions f ls).map F).sum = ((ls.filter fun i => isService (f i)).map g).sum := by
  have hm : (taggedContractions f ls).map F = (taggedContractions f ls).map (fun q => g q.1) := by
    apply List.map_congr_left
    exact h
  rw [hm]
  have hh := congrArg (fun xs : List ι => (xs.map g).sum) (taggedContractions_labels f ls)
  simpa only [List.map_map, Function.comp_def] using hh

theorem tagged_atom_sum {n : ℕ} {R : Type*} [AddMonoid R]
    (A B E : Finset (Fin n)) (ls : List (Fin n))
    (F : Fin n × List (Fin n) × List Letter → R) (g : Fin n → R)
    (h : ∀ q ∈ taggedContractions (atom A B E) ls, F q = g q.1) :
    ((taggedContractions (atom A B E) ls).map F).sum =
      ((ls.filter fun i => decide (i ∈ A)).map g).sum := by
  classical
  rw [tagged_sum_eq_filter_sum (atom A B E) ls F g h]
  have he : (fun i => isService (atom A B E i)) = (fun i => decide (i ∈ A)) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simpa using isService_atom_iff A B E i
  rw [he]

theorem mul_list_map_sum {ι R : Type*} [Semiring R] (c : R) (ls : List ι) (f : ι → R) :
    c * (ls.map f).sum = (ls.map fun i => c * f i).sum := by
  induction ls with
  | nil => simp
  | cons i ls ih => simp [mul_add,ih]

theorem prefix_carrier_sum {n : ℕ} (Q t : K) (A B E : Finset (Fin n))
    (hAE : Disjoint A E) (hBE : Disjoint B E) (b : Fin n) (hbA : b ∉ A) (hbE : b ∉ E) :
    ((contractions ((prefixLabels b).map (atom A B E))).map fun kv =>
      t^kv.1 * trace Q t (wordPoly t (kv.2 ++ (suffixLabels b).map (atom A B E)))).sum =
    ∑ a : Fin n, if a ∈ A ∧ a < b then
      t^cycleCount A E a b * trace Q t (wordPoly t (labelWord (A.erase a) (B.erase b) E)) else 0 := by
  classical
  let g (a : Fin n) : K :=
    t^cycleCount A E a b * trace Q t (wordPoly t (labelWord (A.erase a) (B.erase b) E))
  rw [contractions_tagged_sum (atom A B E) (prefixLabels b)
    (fun k v => t^k * trace Q t (wordPoly t (v ++ (suffixLabels b).map (atom A B E))))]
  have hq (q : Fin n × List (Fin n) × List Letter)
      (hq : q ∈ taggedContractions (atom A B E) (prefixLabels b)) :
      t^score (q.2.1.map (atom A B E)) *
        trace Q t (wordPoly t (q.2.2 ++ (suffixLabels b).map (atom A B E))) = g q.1 := by
    have ham := tagged_label_mem (atom A B E) (prefixLabels b) q hq
    have hab := (mem_prefixLabels b q.1).mp ham
    have hr := tagged_suffix (atom A B E) (prefixLabels b) (prefixLabels_pairwise b) q hq
    dsimp only [g]
    rw [hr,score_prefix_stop A B E hAE hBE q.1 b hab,
      prefix_stop_word t A B E hAE b hbA hbE q hq]
  rw [tagged_atom_sum A B E (prefixLabels b) _ g hq]
  unfold prefixLabels
  rw [List.filter_filter,sum_filter_finRange]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  rfl

theorem suffix_carrier_sum {n : ℕ} (Q t : K) (A B E : Finset (Fin n))
    (hAE : Disjoint A E) (hBE : Disjoint B E) (b : Fin n) (hbA : b ∉ A) (hbE : b ∉ E) :
    t^score ((prefixLabels b).map (atom A B E)) *
      ((contractions ((suffixLabels b).map (atom A B E))).map fun kv =>
        t^kv.1 * trace Q t (wordPoly t ((prefixLabels b).map (atom A B E) ++ kv.2))).sum =
    ∑ a : Fin n, if a ∈ A ∧ b < a then
      t^cycleCount A E a b * trace Q t (wordPoly t (labelWord (A.erase a) (B.erase b) E)) else 0 := by
  classical
  let g (a : Fin n) : K :=
    t^cycleCount A E a b * trace Q t (wordPoly t (labelWord (A.erase a) (B.erase b) E))
  rw [mul_list_map_sum, contractions_tagged_sum (atom A B E) (suffixLabels b)
    (fun k v => t^score ((prefixLabels b).map (atom A B E)) *
      (t^k * trace Q t (wordPoly t ((prefixLabels b).map (atom A B E) ++ v))))]
  have hq (q : Fin n × List (Fin n) × List Letter)
      (hq : q ∈ taggedContractions (atom A B E) (suffixLabels b)) :
      t^score ((prefixLabels b).map (atom A B E)) *
        (t^score (q.2.1.map (atom A B E)) *
          trace Q t (wordPoly t ((prefixLabels b).map (atom A B E) ++ q.2.2))) = g q.1 := by
    have ham := tagged_label_mem (atom A B E) (suffixLabels b) q hq
    have hba := (mem_suffixLabels b q.1).mp ham
    have hr := tagged_suffix (atom A B E) (suffixLabels b) (suffixLabels_pairwise b) q hq
    rw [← mul_assoc, ← pow_add]
    dsimp only [g]
    rw [hr,score_wrapped_stop A B E hAE hBE q.1 b hba,
      suffix_stop_word t A B E hAE b hbA hbE q hq]
  rw [tagged_atom_sum A B E (suffixLabels b) _ g hq]
  unfold suffixLabels
  rw [List.filter_filter,sum_filter_finRange]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  rfl

end MacdonaldRowTrace

namespace MacdonaldRowTrace
variable {K : Type*} [Field K]

theorem split_cyclic_sum {n : ℕ} (Q : K) (A : Finset (Fin n)) (b : Fin n)
    (hb : b ∉ A) (f : Fin n → K) :
    (∑ a : Fin n, if a ∈ A ∧ a < b then f a else 0) +
      Q * (∑ a : Fin n, if a ∈ A ∧ b < a then f a else 0) =
        ∑ a ∈ A, (if b < a then Q else 1) * f a := by
  classical
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ a : Fin n, if a ∈ A then (if b < a then Q else 1) * f a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a ∈ A
      · have hn : a ≠ b := by intro he; subst a; exact hb ha
        rcases lt_or_gt_of_ne hn with hab | hba
        · simp [ha,hab,not_lt_of_ge (le_of_lt hab)]
        · simp [ha,hba,not_lt_of_ge (le_of_lt hba)]
      · simp [ha]
    _ = _ := by simp

theorem trace_labelWord_noncommon_circuit {n : ℕ} (Q t : K) (ht : t ≠ 0)
    (h : ∀ k : ℕ, 1-Q*t^k ≠ 0) (A B E : Finset (Fin n))
    (hAE : Disjoint A E) (hBE : Disjoint B E) (hcard : A.card = B.card)
    (b : Fin n) (hbA : b ∉ A) (hbB : b ∈ B) :
    (1-Q*t^(A.card+E.card)) * trace Q t (wordPoly t (labelWord A B E)) =
      (1-t) * ∑ a ∈ A, (if b < a then Q else 1) * t^cycleCount A E a b *
        trace Q t (wordPoly t (labelWord (A.erase a) (B.erase b) E)) := by
  classical
  have hbE : b ∉ E := fun he => Finset.disjoint_left.mp hBE hbB he
  have hc := source_split_charge A B E hcard b hbA hbB
  have hh := trace_carrier_expanded Q t ht h
    ((prefixLabels b).map (atom A B E)) ((suffixLabels b).map (atom A B E)) hc
  have hup : atom A B E b = .up := by simp [atom,hbA,hbB]
  have hw : labelWord A B E =
      (prefixLabels b).map (atom A B E) ++ .up :: (suffixLabels b).map (atom A B E) := by
    rw [labelWord_split_filtered A B E b,hup]
  rw [←hw, source_split_score A B E hAE hBE b hbA hbB,
    prefix_carrier_sum Q t A B E hAE hBE b hbA hbE] at hh
  rw [mul_assoc Q, suffix_carrier_sum Q t A B E hAE hBE b hbA hbE] at hh
  rw [split_cyclic_sum Q A b hbA] at hh
  simpa only [mul_assoc] using hh

theorem trace_labelWord_noncommon {n : ℕ} (Q t : K) (ht : t ≠ 0)
    (h : ∀ k : ℕ, 1-Q*t^k ≠ 0) (A B E : Finset (Fin n))
    (hAE : Disjoint A E) (hBE : Disjoint B E) (hcard : A.card = B.card)
    (b : Fin n) (hbA : b ∉ A) (hbB : b ∈ B) :
    trace Q t (wordPoly t (labelWord A B E)) =
      ∑ a ∈ A, rowFactor Q t A E a b *
        trace Q t (wordPoly t (labelWord (A.erase a) (B.erase b) E)) := by
  classical
  apply (mul_left_cancel₀ (h (A.card+E.card)))
  rw [trace_labelWord_noncommon_circuit Q t ht h A B E hAE hBE hcard b hbA hbB]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  dsimp only [rowFactor, cycleCount]
  have hd : 1-Q*t^(E.card+A.card) ≠ 0 := h _
  rw [Nat.add_comm A.card E.card]
  field_simp [hd]

end MacdonaldRowTrace

namespace MacdonaldRowTrace
variable {K : Type*} [Field K]

theorem queueKernel_trace {n : ℕ} (Q t : K) (ht : t ≠ 0)
    (h : ∀ k : ℕ, 1-Q*t^k ≠ 0) (E : Finset (Fin n))
    (L : List (Fin n)) (hL : L.Nodup) (A : Finset (Fin n))
    (hcard : A.card = L.length) (hAE : Disjoint A E) (hBE : Disjoint L.toFinset E) :
    queueKernel Q t E A L =
      (1-Q*t^E.card) * trace Q t (wordPoly t (labelWord A L.toFinset E)) := by
  classical
  induction L generalizing A with
  | nil =>
      have hA : A = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
      subst A
      simpa using (trace_labelWord_empty Q t h E).symm
  | cons b L ih =>
      have hbn : b ∉ L := (List.nodup_cons.mp hL).1
      have hLn : L.Nodup := (List.nodup_cons.mp hL).2
      have heq : (b::L).toFinset.erase b = L.toFinset := by simp [hbn]
      have hbE : b ∉ E := fun he => Finset.disjoint_left.mp hBE (by simp) he
      have hBE' : Disjoint L.toFinset E := by
        apply Finset.disjoint_left.mpr
        intro i hi he
        exact Finset.disjoint_left.mp hBE (by simp only [List.toFinset_cons,Finset.mem_insert]; exact Or.inr hi) he
      have hsub (a : Fin n) (ha : a ∈ A) :
          queueKernel Q t E (A.erase a) L =
            (1-Q*t^E.card) * trace Q t (wordPoly t (labelWord (A.erase a) L.toFinset E)) := by
        apply ih hLn (A.erase a)
        · rw [Finset.card_erase_of_mem ha]
          simp only [List.length_cons] at hcard
          omega
        · exact hAE.mono_left (Finset.erase_subset _ _)
        · exact hBE'
      by_cases hbA : b ∈ A
      · rw [queueKernel_cons_member Q t A E b L hbA, hsub b hbA,
          wordPoly_labelWord_erase_common t A (b::L).toFinset E b hbA (by simp) hbE, heq]
      · have hc : A.card = (b::L).toFinset.card := by
          rw [List.toFinset_card_of_nodup hL]
          exact hcard
        rw [queueKernel_cons_nonmember Q t A E b L hbA,
          trace_labelWord_noncommon Q t ht h A (b::L).toFinset E hAE hBE hc b hbA (by simp),
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        rw [hsub a ha, heq]
        ring

theorem wordPoly_labelWord_sdiff {n : ℕ} (t : K) (A B E : Finset (Fin n))
    (hAE : Disjoint A E) (hBE : Disjoint B E) :
    wordPoly t (labelWord A B E) = wordPoly t (labelWord (A\B) (B\A) E) := by
  classical
  have hp (i : Fin n) :
      letterCharge (atom A B E i) = letterCharge (atom (A\B) (B\A) E i) ∧
      (factor (atom A B E i) : K[X]) = factor (atom (A\B) (B\A) E i) := by
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> by_cases he : i ∈ E
    all_goals simp_all [atom,Finset.mem_sdiff,letterCharge,factor,Finset.disjoint_left]
  have hh := wordPoly_map_congr t (List.finRange n) (atom A B E) (atom (A\B) (B\A) E) hp
  simpa only [labelWord,List.ofFn_eq_map] using hh.2

theorem queueKernel_order_invariant {n : ℕ} (Q t : K) (ht : t ≠ 0)
    (h : ∀ k : ℕ, 1-Q*t^k ≠ 0) (E A : Finset (Fin n))
    (L M : List (Fin n)) (hL : L.Nodup) (hM : M.Nodup)
    (hc : A.card = L.length) (heq : L.toFinset = M.toFinset)
    (hAE : Disjoint A E) (hLE : Disjoint L.toFinset E) :
    queueKernel Q t E A L = queueKernel Q t E A M := by
  have hcM : A.card = M.length := by
    rw [←List.toFinset_card_of_nodup hL,heq,List.toFinset_card_of_nodup hM] at hc
    exact hc
  rw [queueKernel_trace Q t ht h E L hL A hc hAE hLE,
    queueKernel_trace Q t ht h E M hM A hcM hAE (by simpa [←heq] using hLE), heq]

end MacdonaldRowTrace

namespace D7MacdonaldCut
open OMA.S_arxiv_2610_29950 D7MacdonaldBlocks

abbrev RowFilling {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) := Active μ (r+1) → Fin n

def rowBox {n : ℕ} {μ : Fin n → ℕ} {r : ℕ} (i : Active μ (r+1)) :
    {u : Box n // u ∈ diagramFrom μ (r+1)} :=
  ⟨(i.val,r+1),(mem_diagramFrom_iff μ (r+1) _).mpr ⟨le_rfl,i.property⟩⟩

def upperBox {n : ℕ} {μ : Fin n → ℕ} {r : ℕ}
    (u : {u : Box n // u ∈ diagramFrom μ (r+1+1)}) :
    {u : Box n // u ∈ diagramFrom μ (r+1)} := by
  refine ⟨u.val,(mem_diagramFrom_iff μ (r+1) _).mpr ?_⟩
  have hu := (mem_diagramFrom_iff μ (r+1+1) u.val).mp u.property
  exact ⟨by omega,hu.2⟩

noncomputable def splitFilling {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) :
    CutFilling μ r ≃ RowFilling μ r × CutFilling μ (r+1) where
  toFun σ := (fun i => σ (rowBox i),fun u => σ (upperBox u))
  invFun x u := by
    classical
    have hu := (mem_diagramFrom_iff μ (r+1) u.val).mp u.property
    exact if h : u.val.2 = r+1 then x.1 ⟨u.val.1,by omega⟩ else
      x.2 ⟨u.val,(mem_diagramFrom_iff μ (r+1+1) u.val).mpr ⟨by omega,hu.2⟩⟩
  left_inv σ := by
    funext u
    dsimp
    split
    · rename_i h
      congr 1
      apply Subtype.ext
      exact Prod.ext rfl h.symm
    · rfl
  right_inv x := by
    rcases x with ⟨α,τ⟩
    apply Prod.ext
    · funext i
      simp [rowBox]
    · funext u
      have hu := (mem_diagramFrom_iff μ (r+1+1) u.val).mp u.property
      have hn : u.val.2 ≠ r+1 := by omega
      dsimp only [upperBox]
      split
      · rename_i he
        exact False.elim (hn he)
      · rfl

@[simp] theorem splitFilling_apply_row {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (α : RowFilling μ r) (τ : CutFilling μ (r+1)) (i : Active μ (r+1)) :
    (splitFilling μ r).symm (α,τ) (rowBox i) = α i := by
  change (splitFilling μ r ((splitFilling μ r).symm (α,τ))).1 i = α i
  rw [Equiv.apply_symm_apply]

@[simp] theorem splitFilling_apply_upper {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (α : RowFilling μ r) (τ : CutFilling μ (r+1))
    (u : {u : Box n // u ∈ diagramFrom μ (r+1+1)}) :
    (splitFilling μ r).symm (α,τ) (upperBox u) = τ u := by
  change (splitFilling μ r ((splitFilling μ r).symm (α,τ))).2 u = τ u
  rw [Equiv.apply_symm_apply]

theorem splitFilling_label_upper {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Fin n → Fin n) (α : RowFilling μ r) (τ : CutFilling μ (r+1))
    (u : Box n) (hu : u ∈ diagramFrom μ (r+1)) :
    cutLabel β ((splitFilling μ r).symm (α,τ)) u = cutLabel (extendBasement α) τ u := by
  classical
  have hum := (mem_diagramFrom_iff μ (r+1) u).mp hu
  by_cases hrow : u.2 = r+1
  · have hi : r+1 ≤ μ u.1 := by omega
    let i : Active μ (r+1) := ⟨u.1,hi⟩
    have he : u = (i.val,r+1) := Prod.ext rfl hrow
    have hs : (⟨u,hu⟩ : {v : Box n // v ∈ diagramFrom μ (r+1)}) = rowBox i :=
      Subtype.ext he
    have hleft : cutLabel β ((splitFilling μ r).symm (α,τ)) u = α i := by
      simp only [cutLabel,dif_pos hu]
      rw [hs]
      exact splitFilling_apply_row μ r α τ i
    have hright : cutLabel (extendBasement α) τ u = α i := by
      simpa only [←he] using cutLabel_basement α τ i
    exact hleft.trans hright.symm
  · have hu' : u ∈ diagramFrom μ (r+1+1) :=
      (mem_diagramFrom_iff μ (r+1+1) u).mpr ⟨by omega,hum.2⟩
    simp only [cutLabel,dif_pos hu,dif_pos hu']
    exact splitFilling_apply_upper μ r α τ ⟨u,hu'⟩

noncomputable def twoRowLabel {n : ℕ} {μ : Fin n → ℕ} {r : ℕ}
    (β : Fin n → Fin n) (α : RowFilling μ r) (u : Box n) : Fin n := by
  classical
  exact if h : u.2 = r+1 ∧ r+1 ≤ μ u.1 then α ⟨u.1,h.2⟩ else β u.1

theorem splitFilling_label_lower {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Fin n → Fin n) (α : RowFilling μ r) (τ : CutFilling μ (r+1))
    (u : Box n) (hr : u.2 ≤ r+1) :
    cutLabel β ((splitFilling μ r).symm (α,τ)) u = twoRowLabel β α u := by
  classical
  by_cases hu : u ∈ diagramFrom μ (r+1)
  · have hum := (mem_diagramFrom_iff μ (r+1) u).mp hu
    have hrow : u.2 = r+1 := by omega
    have hi : r+1 ≤ μ u.1 := by omega
    let i : Active μ (r+1) := ⟨u.1,hi⟩
    have he : u = (i.val,r+1) := Prod.ext rfl hrow
    have hs : (⟨u,hu⟩ : {v : Box n // v ∈ diagramFrom μ (r+1)}) = rowBox i :=
      Subtype.ext he
    simp only [cutLabel,dif_pos hu,twoRowLabel,dif_pos (show u.2 = r+1 ∧ r+1 ≤ μ u.1 from ⟨hrow,hi⟩)]
    rw [hs]
    exact splitFilling_apply_row μ r α τ i
  · have hn : ¬(u.2 = r+1 ∧ r+1 ≤ μ u.1) := by
      rintro ⟨hrow,hmu⟩
      exact hu ((mem_diagramFrom_iff μ (r+1) u).mpr ⟨by omega,by omega⟩)
    simp only [cutLabel,dif_neg hu,twoRowLabel,dif_neg hn]

end D7MacdonaldCut

namespace D7MacdonaldCut
open OMA.S_arxiv_2610_29950 D7MacdonaldBlocks

theorem arm_rows {n : ℕ} (μ : Fin n → ℕ) (u v : Box n) (hv : v ∈ arm μ u) :
    v.2 = u.2 ∨ v.2+1 = u.2 := by
  classical
  have hh := (Finset.mem_filter.mp hv).2
  rcases hh with hh|hh
  · exact Or.inl hh.1
  · exact Or.inr hh.1

theorem hitting_rows {n : ℕ} (μ : Fin n → ℕ) (u v : Box n) (hv : v ∈ hittingBoxes μ u) :
    v.2+1 = u.2 := by
  classical
  exact (Finset.mem_filter.mp hv).2.1

theorem labeledCoinversion_congr {n : ℕ} (L L' : Box n → Fin n) (u v : Box n)
    (hu : L u = L' u) (hv : L v = L' v) (hb : L (below u) = L' (below u)) :
    labeledCoinversion L u v ↔ labeledCoinversion L' u v := by
  simp only [labeledCoinversion,hu,hv,hb]

theorem labeledBoxWeight_congr_rows {n : ℕ} (μ : Fin n → ℕ)
    (L L' : Box n → Fin n) (res : Bool) (u : Box n) (hu : u ∈ diagramFrom μ 1)
    (h : ∀ v : Box n, v ∈ diagramFrom μ 0 → v.2 = u.2 ∨ v.2+1 = u.2 → L v = L' v) :
    labeledBoxWeight μ L res u = labeledBoxWeight μ L' res u := by
  classical
  have hum := (mem_diagramFrom_iff μ 1 u).mp hu
  have hself := h u ((mem_diagramFrom_iff μ 0 u).mpr ⟨by omega,hum.2⟩) (Or.inl rfl)
  have hbelow : L (below u) = L' (below u) := by
    apply h
    · apply (mem_diagramFrom_iff μ 0 (below u)).mpr
      simp only [below]
      omega
    · right
      simp only [below]
      omega
  have hc : (arm μ u).filter (labeledCoinversion L u) =
      (arm μ u).filter (labeledCoinversion L' u) := by
    apply Finset.filter_congr
    intro v hv
    exact labeledCoinversion_congr L L' u v hself (h v (Finset.mem_filter.mp hv).1 (arm_rows μ u v hv)) hbelow
  have hhit (v : Box n) (hv : v ∈ hittingBoxes μ u) :
      L v = L' v ∧ L (above v) = L' (above v) := by
    have hr := hitting_rows μ u v hv
    have hvd : v ∈ diagramFrom μ 0 := (Finset.mem_filter.mp hv).1
    have hm : μ v.1 = μ u.1 := (Finset.mem_filter.mp hv).2.2.2.1
    have hav : above v ∈ diagramFrom μ 0 := by
      apply (mem_diagramFrom_iff μ 0 (above v)).mpr
      simp only [above]
      constructor
      · omega
      · rw [hr,hm]
        exact hum.2
    exact ⟨h v hvd (Or.inr hr),h (above v) hav (Or.inl hr)⟩
  have ht : (if res then (hittingBoxes μ u).filter (fun v => L (above v) = L v) else ∅) =
      (if res then (hittingBoxes μ u).filter (fun v => L' (above v) = L' v) else ∅) := by
    congr 1
    apply Finset.filter_congr
    intro v hv
    rw [(hhit v hv).1,(hhit v hv).2]
  have hrem : ((if res then (hittingBoxes μ u).filter (fun v => L (above v) = L v) else ∅).filter
      (fun v => labeledCoinversion L u (above v))) =
      ((if res then (hittingBoxes μ u).filter (fun v => L' (above v) = L' v) else ∅).filter
        (fun v => labeledCoinversion L' u (above v))) := by
    rw [ht]
    apply Finset.filter_congr
    intro v hv
    have hvhit : v ∈ hittingBoxes μ u := by
      cases res with
      | false => simp at hv
      | true => exact (Finset.mem_filter.mp hv).1
    exact labeledCoinversion_congr L L' u (above v) hself (hhit v hvhit).2 hbelow
  unfold labeledBoxWeight
  dsimp only
  rw [hc,hrem,ht,hself,hbelow]

theorem splitFilling_weight_upper {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Fin n → Fin n) (α : RowFilling μ r) (τ : CutFilling μ (r+1))
    (res : Bool) (u : Box n) (hu : u ∈ diagramFrom μ (r+1+1)) :
    labeledBoxWeight μ (cutLabel β ((splitFilling μ r).symm (α,τ))) res u =
      labeledBoxWeight μ (cutLabel (extendBasement α) τ) res u := by
  apply labeledBoxWeight_congr_rows μ _ _ res u
    (by
      apply (mem_diagramFrom_iff μ 1 u).mpr
      have hh := (mem_diagramFrom_iff μ (r+1+1) u).mp hu
      exact ⟨by omega,hh.2⟩)
  intro v hvd hv
  apply splitFilling_label_upper μ r β α τ v
  apply (mem_diagramFrom_iff μ (r+1) v).mpr
  have hu' := (mem_diagramFrom_iff μ (r+1+1) u).mp hu
  have hv' := (mem_diagramFrom_iff μ 0 v).mp hvd
  exact ⟨by rcases hv with hv|hv <;> omega,hv'.2⟩

theorem splitFilling_weight_row {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Fin n → Fin n) (α : RowFilling μ r) (τ : CutFilling μ (r+1))
    (res : Bool) (i : Active μ (r+1)) :
    labeledBoxWeight μ (cutLabel β ((splitFilling μ r).symm (α,τ))) res (i.val,r+1) =
      labeledBoxWeight μ (twoRowLabel β α) res (i.val,r+1) := by
  apply labeledBoxWeight_congr_rows μ _ _ res (i.val,r+1)
    ((mem_diagramFrom_iff μ 1 _).mpr ⟨by omega,i.property⟩)
  intro v hvd hv
  apply splitFilling_label_lower μ r β α τ v
  rcases hv with hv|hv <;> simp only at hv <;> omega

end D7MacdonaldCut

namespace D7MacdonaldCut
open OMA.S_arxiv_2610_29950 D7MacdonaldBlocks

theorem diagramFrom_mono {n : ℕ} (μ : Fin n → ℕ) {r s : ℕ} (hs : s ≤ r) :
    diagramFrom μ r ⊆ diagramFrom μ s := by
  intro u hu
  have hu' := (mem_diagramFrom_iff μ r u).mp hu
  exact (mem_diagramFrom_iff μ s u).mpr ⟨hs.trans hu'.1,hu'.2⟩

theorem hitting_mem_lower_diagram {n : ℕ} (μ : Fin n → ℕ) (k : ℕ) (u v : Box n)
    (hu : u ∈ diagramFrom μ (k+1)) (hv : v ∈ hittingBoxes μ u) :
    v ∈ diagramFrom μ k := by
  have hr := hitting_rows μ u v hv
  have hum := (mem_diagramFrom_iff μ (k+1) u).mp hu
  have hvm := (mem_diagramFrom_iff μ 0 v).mp (Finset.mem_filter.mp hv).1
  exact (mem_diagramFrom_iff μ k v).mpr ⟨by omega,hvm.2⟩

theorem attacks_rows {n : ℕ} {u v : Box n} (h : Attacks u v) :
    u.2 ≤ v.2+1 ∧ v.2 ≤ u.2+1 := by
  rcases h.2 with h|h|h <;> omega

noncomputable def twoRowBoard {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) : Finset (Box n) := by
  classical
  exact (diagramFrom μ r).filter fun u => u.2 ≤ r+1

noncomputable def rowAllowed {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Fin n → Fin n) (α : RowFilling μ r) (res : Bool) : Prop :=
  (∀ u ∈ twoRowBoard μ r, ∀ v ∈ twoRowBoard μ r,
      Attacks u v → twoRowLabel β α u ≠ twoRowLabel β α v) ∧
  (res = true → ∀ u ∈ diagramFrom μ (r+1), u.2 = r+1 →
      ∀ v ∈ hittingBoxes μ u, twoRowLabel β α u ≠ twoRowLabel β α v)

theorem cutAllowed_split {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Fin n → Fin n) (α : RowFilling μ r) (τ : CutFilling μ (r+1)) (res : Bool) :
    cutAllowed μ r β ((splitFilling μ r).symm (α,τ)) res ↔
      rowAllowed μ r β α res ∧ cutAllowed μ (r+1) (extendBasement α) τ res := by
  classical
  constructor
  · intro hc
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro u hu v hv ha
      have hum := Finset.mem_filter.mp hu
      have hvm := Finset.mem_filter.mp hv
      have hh := hc.1 u hum.1 v hvm.1 ha
      simpa only [splitFilling_label_lower μ r β α τ u hum.2,
        splitFilling_label_lower μ r β α τ v hvm.2] using hh
    · intro hres u hu hr v hv
      have hh := hc.2 hres u hu v hv
      have hvrow := hitting_rows μ u v hv
      simpa only [splitFilling_label_lower μ r β α τ u (by omega),
        splitFilling_label_lower μ r β α τ v (by omega)] using hh
    · intro u hu v hv ha
      have hh := hc.1 u (diagramFrom_mono μ (Nat.le_succ r) hu)
        v (diagramFrom_mono μ (Nat.le_succ r) hv) ha
      simpa only [splitFilling_label_upper μ r β α τ u hu,
        splitFilling_label_upper μ r β α τ v hv] using hh
    · intro hres u hu v hv
      have hh := hc.2 hres u (diagramFrom_mono μ (Nat.le_succ (r+1)) hu) v hv
      have hum := diagramFrom_mono μ (Nat.le_succ (r+1)) hu
      have hvm := hitting_mem_lower_diagram μ (r+1) u v hu hv
      simpa only [splitFilling_label_upper μ r β α τ u hum,
        splitFilling_label_upper μ r β α τ v hvm] using hh
  · rintro ⟨hrow,hup⟩
    constructor
    · intro u hu v hv ha
      have hum := (mem_diagramFrom_iff μ r u).mp hu
      have hvm := (mem_diagramFrom_iff μ r v).mp hv
      have had := attacks_rows ha
      by_cases hb : u.2 = r ∨ v.2 = r
      · have hur : u.2 ≤ r+1 := by rcases hb with hb|hb <;> omega
        have hvr : v.2 ≤ r+1 := by rcases hb with hb|hb <;> omega
        have hh := hrow.1 u (Finset.mem_filter.mpr ⟨hu,hur⟩)
          v (Finset.mem_filter.mpr ⟨hv,hvr⟩) ha
        simpa only [splitFilling_label_lower μ r β α τ u hur,
          splitFilling_label_lower μ r β α τ v hvr] using hh
      · have hur : u ∈ diagramFrom μ (r+1) :=
          (mem_diagramFrom_iff μ (r+1) u).mpr ⟨by omega,hum.2⟩
        have hvr : v ∈ diagramFrom μ (r+1) :=
          (mem_diagramFrom_iff μ (r+1) v).mpr ⟨by omega,hvm.2⟩
        have hh := hup.1 u hur v hvr ha
        simpa only [splitFilling_label_upper μ r β α τ u hur,
          splitFilling_label_upper μ r β α τ v hvr] using hh
    · intro hres u hu v hv
      have hum := (mem_diagramFrom_iff μ (r+1) u).mp hu
      have hvrow := hitting_rows μ u v hv
      by_cases hrowU : u.2 = r+1
      · have hh := hrow.2 hres u hu hrowU v hv
        simpa only [splitFilling_label_lower μ r β α τ u (by omega),
          splitFilling_label_lower μ r β α τ v (by omega)] using hh
      · have hu' : u ∈ diagramFrom μ (r+1+1) :=
          (mem_diagramFrom_iff μ (r+1+1) u).mpr ⟨by omega,hum.2⟩
        have hv' := hitting_mem_lower_diagram μ (r+1) u v hu' hv
        have hh := hup.2 hres u hu' v hv
        simpa only [splitFilling_label_upper μ r β α τ u hu,
          splitFilling_label_upper μ r β α τ v hv'] using hh

theorem prod_diagram_split {n : ℕ} {M : Type*} [CommMonoid M]
    (μ : Fin n → ℕ) (r : ℕ) (f : Box n → M) :
    (∏ u ∈ diagramFrom μ (r+1),f u) =
      (∏ i : Active μ (r+1),f (i.val,r+1)) * (∏ u ∈ diagramFrom μ (r+1+1),f u) := by
  classical
  have hupper : ((diagramFrom μ (r+1)).filter fun u => ¬u.2 = r+1) =
      diagramFrom μ (r+1+1) := by
    ext u
    simp only [Finset.mem_filter,mem_diagramFrom_iff]
    omega
  have hrow : (∏ u ∈ (diagramFrom μ (r+1)).filter (fun u => u.2 = r+1),f u) =
      ∏ i : Active μ (r+1),f (i.val,r+1) := by
    symm
    apply Finset.prod_bij (fun i _ => (i.val,r+1))
    · intro i _
      exact Finset.mem_filter.mpr ⟨(mem_diagramFrom_iff μ (r+1) _).mpr ⟨le_rfl,i.property⟩,rfl⟩
    · intro i _ j _ hij
      exact Subtype.ext (Prod.mk.inj hij).1
    · intro u hu
      have hum := (Finset.mem_filter.mp hu)
      have hum' := (mem_diagramFrom_iff μ (r+1) u).mp hum.1
      refine ⟨⟨u.1,by omega⟩,Finset.mem_univ _,?_⟩
      exact Prod.ext rfl hum.2.symm
    · intro i _
      rfl
  rw [← Finset.prod_filter_mul_prod_filter_not (diagramFrom μ (r+1)) (fun u => u.2 = r+1) f,
    hupper,hrow]

noncomputable def rowMonomial {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (α : RowFilling μ r) :
    MvPolynomial (Fin n) Weights :=
  ∏ i : Active μ (r+1), MvPolynomial.X (α i)

noncomputable def rowWeight {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Fin n → Fin n) (α : RowFilling μ r) (res : Bool) : MvPolynomial (Fin n) Weights :=
  MvPolynomial.C (∏ i : Active μ (r+1),labeledBoxWeight μ (twoRowLabel β α) res (i.val,r+1)) *
    rowMonomial μ r α

end D7MacdonaldCut

namespace D7MacdonaldCut
open OMA.S_arxiv_2610_29950 D7MacdonaldBlocks
noncomputable local instance d7DecidableProp_1 (p : Prop) : Decidable p := Classical.propDecidable p

noncomputable def cutTerm {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Fin n → Fin n) (σ : CutFilling μ r) (res : Bool) : MvPolynomial (Fin n) Weights :=
  MvPolynomial.C (∏ u ∈ diagramFrom μ (r+1),labeledBoxWeight μ (cutLabel β σ) res u) *
    (∏ u ∈ diagramFrom μ (r+1),MvPolynomial.X (cutLabel β σ u))

theorem cutSum_eq_sum {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Fin n → Fin n) (res : Bool) :
    cutSum μ r β res = ∑ σ : CutFilling μ r, if cutAllowed μ r β σ res then cutTerm μ r β σ res else 0 := by
  classical
  simp only [cutSum,Finset.sum_filter,cutTerm]

@[simp] theorem splitFilling_label_row {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Fin n → Fin n) (α : RowFilling μ r) (τ : CutFilling μ (r+1)) (i : Active μ (r+1)) :
    cutLabel β ((splitFilling μ r).symm (α,τ)) (i.val,r+1) = α i := by
  classical
  have hu : (i.val,r+1) ∈ diagramFrom μ (r+1) := (rowBox i).property
  simp only [cutLabel,dif_pos hu]
  exact splitFilling_apply_row μ r α τ i

theorem cutTerm_split {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Fin n → Fin n) (α : RowFilling μ r) (τ : CutFilling μ (r+1)) (res : Bool) :
    cutTerm μ r β ((splitFilling μ r).symm (α,τ)) res =
      rowWeight μ r β α res * cutTerm μ (r+1) (extendBasement α) τ res := by
  classical
  have hw : (∏ u ∈ diagramFrom μ (r+1),
      labeledBoxWeight μ (cutLabel β ((splitFilling μ r).symm (α,τ))) res u) =
      (∏ i : Active μ (r+1),labeledBoxWeight μ (twoRowLabel β α) res (i.val,r+1)) *
        (∏ u ∈ diagramFrom μ (r+1+1),labeledBoxWeight μ (cutLabel (extendBasement α) τ) res u) := by
    rw [prod_diagram_split]
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      exact splitFilling_weight_row μ r β α τ res i
    · apply Finset.prod_congr rfl
      intro u hu
      exact splitFilling_weight_upper μ r β α τ res u hu
  have hx : (∏ u ∈ diagramFrom μ (r+1),
      (MvPolynomial.X (cutLabel β ((splitFilling μ r).symm (α,τ)) u) : MvPolynomial (Fin n) Weights)) =
      rowMonomial μ r α *
        (∏ u ∈ diagramFrom μ (r+1+1),MvPolynomial.X (cutLabel (extendBasement α) τ u)) := by
    rw [prod_diagram_split]
    congr 1
    · simp only [splitFilling_label_row,rowMonomial]
    · apply Finset.prod_congr rfl
      intro u hu
      rw [splitFilling_label_upper μ r β α τ u (diagramFrom_mono μ (Nat.le_succ (r+1)) hu)]
  unfold cutTerm rowWeight
  rw [hw,hx,map_mul]
  ring

theorem cutSum_transfer {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Fin n → Fin n) (res : Bool) :
    cutSum μ r β res = ∑ α : RowFilling μ r,
      (if rowAllowed μ r β α res then rowWeight μ r β α res else 0) * typedCutSum μ (r+1) α res := by
  classical
  rw [cutSum_eq_sum]
  have hs := Fintype.sum_equiv (splitFilling μ r)
    (fun σ => if cutAllowed μ r β σ res then cutTerm μ r β σ res else 0)
    (fun x => if cutAllowed μ r β ((splitFilling μ r).symm x) res then
      cutTerm μ r β ((splitFilling μ r).symm x) res else 0)
    (fun σ => by simp)
  rw [hs,Fintype.sum_prod_type]
  simp_rw [cutAllowed_split,cutTerm_split]
  apply Finset.sum_congr rfl
  intro α _
  rw [typedCutSum,cutSum_eq_sum]
  by_cases ha : rowAllowed μ r β α res
  · simp only [ha,true_and,ite_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    by_cases ht : cutAllowed μ (r+1) (extendBasement α) τ res <;> simp [ht]
  · simp [ha]

end D7MacdonaldCut

namespace MacdonaldRowTrace
variable {K : Type*} [Field K]

noncomputable def vectorRange {n m : ℕ} (a : Fin m → Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.image a

@[simp] theorem mem_vectorRange {n m : ℕ} (a : Fin m → Fin n) (x : Fin n) :
    x ∈ vectorRange a ↔ x ∈ Set.range a := by
  classical
  simp [vectorRange,Set.mem_range]

@[simp] theorem vectorRange_cons {n m : ℕ} (x : Fin n) (a : Fin m → Fin n) :
    vectorRange (Fin.cons x a) = insert x (vectorRange a) := by
  classical
  ext y
  simp only [mem_vectorRange,Finset.mem_insert,Fin.range_cons,Set.mem_insert_iff]

noncomputable def validAssignment {n m : ℕ} (A : Finset (Fin n)) (a : Fin m → Fin n) : Prop :=
  Function.Injective a ∧ vectorRange a = A

theorem validAssignment_cons {n m : ℕ} (A : Finset (Fin n)) (x : Fin n) (a : Fin m → Fin n) :
    validAssignment A (Fin.cons x a) ↔ x ∈ A ∧ validAssignment (A.erase x) a := by
  classical
  unfold validAssignment
  rw [Fin.cons_injective_iff,vectorRange_cons]
  constructor
  · rintro ⟨⟨hx,ha⟩,hA⟩
    have hx' : x ∉ vectorRange a := by simpa using hx
    refine ⟨by rw [←hA]; simp,ha,?_⟩
    rw [←hA,Finset.erase_insert hx']
  · rintro ⟨hx,ha,hr⟩
    have hx' : x ∉ vectorRange a := by rw [hr]; simp
    refine ⟨⟨by simpa using hx',ha⟩,?_⟩
    rw [hr,Finset.insert_erase hx]

def vectorSplit {n m : ℕ} : (Fin (m+1) → Fin n) ≃ Fin n × (Fin m → Fin n) where
  toFun a := (a 0,Fin.tail a)
  invFun p := Fin.cons p.1 p.2
  left_inv a := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv p := by
    rcases p with ⟨x,a⟩
    rfl

noncomputable def matchingTerm {n : ℕ} (Q t : K) (E : Finset (Fin n)) :
    (m : ℕ) → (Fin m → Fin n) → (Fin m → Fin n) → K
  | 0,_,_ => 1
  | m+1,a,b => by
      classical
      exact (if b 0 ∈ vectorRange (Fin.tail a) then 0 else
        if a 0 = b 0 then 1 else rowFactor Q t (vectorRange a) E (a 0) (b 0)) *
          matchingTerm Q t E m (Fin.tail a) (Fin.tail b)

noncomputable def matchingSum {n : ℕ} (Q t : K) (E A : Finset (Fin n))
    (m : ℕ) (b : Fin m → Fin n) : K := by
  classical
  exact ∑ a : Fin m → Fin n, if validAssignment A a then matchingTerm Q t E m a b else 0

noncomputable def headFactor {n : ℕ} (Q t : K) (E A : Finset (Fin n)) (a b : Fin n) : K := by
  classical
  exact if b ∈ A.erase a then 0 else if a = b then 1 else rowFactor Q t A E a b

theorem matchingTerm_cons_valid {n m : ℕ} (Q t : K) (E A : Finset (Fin n))
    (x b : Fin n) (a bs : Fin m → Fin n) (hx : x ∈ A)
    (ha : validAssignment (A.erase x) a) :
    matchingTerm Q t E (m+1) (Fin.cons x a) (Fin.cons b bs) =
      headFactor Q t E A x b * matchingTerm Q t E m a bs := by
  classical
  have hr : vectorRange a = A.erase x := ha.2
  have hr' : vectorRange (Fin.cons x a) = A := (validAssignment_cons A x a).mpr ⟨hx,ha⟩ |>.2
  simp only [matchingTerm,Fin.cons_zero,Fin.tail_cons,hr,hr',headFactor]

theorem matchingSum_cons {n m : ℕ} (Q t : K) (E A : Finset (Fin n))
    (b : Fin n) (bs : Fin m → Fin n) :
    matchingSum Q t E A (m+1) (Fin.cons b bs) =
      ∑ x ∈ A, headFactor Q t E A x b * matchingSum Q t E (A.erase x) m bs := by
  classical
  unfold matchingSum
  have hs := Fintype.sum_equiv (vectorSplit (n:=n) (m:=m))
    (fun a => if validAssignment A a then matchingTerm Q t E (m+1) a (Fin.cons b bs) else 0)
    (fun p => if validAssignment A (Fin.cons p.1 p.2) then
      matchingTerm Q t E (m+1) (Fin.cons p.1 p.2) (Fin.cons b bs) else 0)
    (fun a => by rw [←(vectorSplit (n:=n) (m:=m)).left_inv a]; rfl)
  rw [hs,Fintype.sum_prod_type]
  simp_rw [validAssignment_cons]
  have hp (x : Fin n) :
      (∑ a : Fin m → Fin n, if x ∈ A ∧ validAssignment (A.erase x) a then
        matchingTerm Q t E (m+1) (Fin.cons x a) (Fin.cons b bs) else 0) =
      if x ∈ A then headFactor Q t E A x b *
        (∑ a : Fin m → Fin n, if validAssignment (A.erase x) a then matchingTerm Q t E m a bs else 0) else 0 := by
    by_cases hx : x ∈ A
    · simp only [hx,true_and,ite_true]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : validAssignment (A.erase x) a
      · simp only [ha,ite_true,matchingTerm_cons_valid Q t E A x b a bs hx ha]
      · simp [ha]
    · simp [hx]
  simp_rw [hp]
  simp

theorem headFactor_member {n : ℕ} (Q t : K) (E A : Finset (Fin n))
    (a b : Fin n) (ha : a ∈ A) (hb : b ∈ A) :
    headFactor Q t E A a b = if a = b then 1 else 0 := by
  classical
  by_cases he : a = b
  · subst a
    simp [headFactor]
  · simp [headFactor,Finset.mem_erase,he,Ne.symm he,hb]

theorem headFactor_nonmember {n : ℕ} (Q t : K) (E A : Finset (Fin n))
    (a b : Fin n) (ha : a ∈ A) (hb : b ∉ A) :
    headFactor Q t E A a b = rowFactor Q t A E a b := by
  classical
  have hab : a ≠ b := by intro he; subst a; exact hb ha
  simp [headFactor,Finset.mem_erase,hb,hab]

theorem matchingSum_eq_queueKernel {n m : ℕ} (Q t : K) (E A : Finset (Fin n))
    (b : Fin m → Fin n) :
    matchingSum Q t E A m b = queueKernel Q t E A (List.ofFn b) := by
  classical
  induction m generalizing A with
  | zero =>
      have hinj (a : Fin 0 → Fin n) : Function.Injective a := by
        intro i
        exact Fin.elim0 i
      by_cases hA : A = ∅
      · subst A
        simp [matchingSum,validAssignment,vectorRange,matchingTerm,hinj]
      · simp [matchingSum,validAssignment,vectorRange,matchingTerm,hinj,hA,Ne.symm hA]
  | succ m ih =>
      have hb : b = Fin.cons (b 0) (Fin.tail b) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      rw [hb,matchingSum_cons,List.ofFn_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,ih]
      by_cases hmem : b 0 ∈ A
      · rw [queueKernel_cons_member Q t A E (b 0) _ hmem]
        calc
          _ = ∑ a ∈ A, (if a = b 0 then (1 : K) else 0) *
              queueKernel Q t E (A.erase a) (List.ofFn (Fin.tail b)) := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [headFactor_member Q t E A a (b 0) ha hmem]
          _ = _ := by simp [hmem]
      · rw [queueKernel_cons_nonmember Q t A E (b 0) _ hmem]
        apply Finset.sum_congr rfl
        intro a ha
        rw [headFactor_nonmember Q t E A a (b 0) ha hmem]

end MacdonaldRowTrace

namespace MacdonaldRowTrace
variable {K : Type*} [Field K]

theorem queueKernel_compression {n : ℕ} (Q t : K) (ht : t ≠ 0)
    (h : ∀ k : ℕ, 1-Q*t^k ≠ 0) (E A : Finset (Fin n))
    (L : List (Fin n)) (hL : L.Nodup) (hc : A.card = L.length)
    (hAE : Disjoint A E) (hLE : Disjoint L.toFinset E) :
    queueKernel Q t E A L =
      queueKernel Q t E (A\L.toFinset) (L.filter fun b => decide (b ∉ A)) := by
  classical
  have hf : (L.filter fun b => decide (b ∉ A)).toFinset = L.toFinset\A := by
    ext b
    simp
  have hn : (L.filter fun b => decide (b ∉ A)).Nodup := hL.filter _
  have hc' : (A\L.toFinset).card = (L.filter fun b => decide (b ∉ A)).length := by
    rw [←List.toFinset_card_of_nodup hn,hf]
    apply Finset.card_sdiff_eq_card_sdiff_iff.mpr
    simpa [List.toFinset_card_of_nodup hL] using hc
  have hAE' : Disjoint (A\L.toFinset) E := hAE.mono_left Finset.sdiff_subset
  have hLE' : Disjoint (L.filter fun b => decide (b ∉ A)).toFinset E := by
    rw [hf]
    exact hLE.mono_left Finset.sdiff_subset
  calc
    _ = (1-Q*t^E.card) * trace Q t
        (wordPoly t (labelWord (A\L.toFinset) (L.toFinset\A) E)) := by
      rw [queueKernel_trace Q t ht h E L hL A hc hAE hLE,
        wordPoly_labelWord_sdiff t A L.toFinset E hAE hLE]
    _ = _ := by
      rw [queueKernel_trace Q t ht h E _ hn _ hc' hAE' hLE',hf]

end MacdonaldRowTrace

namespace D7MacdonaldAverage

noncomputable local instance d7DecidableProp_2 (p : Prop) : Decidable p := Classical.propDecidable p

noncomputable def assignmentOrbitEquiv {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (α : I → J) (hα : Function.Injective α) :
    Equiv.Perm I ≃ {a : I → J // Function.Injective a ∧ Finset.univ.image a = Finset.univ.image α} := by
  classical
  let g : Equiv.Perm I → {a : I → J // Function.Injective a ∧ Finset.univ.image a = Finset.univ.image α} :=
    fun ρ => ⟨α ∘ ρ,hα.comp ρ.injective,by
      ext x
      simp only [Finset.mem_image,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨ρ i,rfl⟩
      · rintro ⟨i,hi⟩
        exact ⟨ρ.symm i,by simpa [Function.comp_def] using hi⟩⟩
  apply Equiv.ofBijective g
  constructor
  · intro ρ σ he
    apply Equiv.ext
    intro i
    apply hα
    exact congrFun (congrArg Subtype.val he) i
  · rintro ⟨a,ha⟩
    have hex (i : I) : ∃ j : I, α j = a i := by
      have hm : a i ∈ Finset.univ.image α := by
        rw [←ha.2]
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      simpa only [Finset.mem_image,Finset.mem_univ,true_and] using hm
    let f : I → I := fun i => Classical.choose (hex i)
    have hf (i : I) : α (f i) = a i := Classical.choose_spec (hex i)
    have hfi : Function.Injective f := by
      intro i j hij
      apply ha.1
      rw [←hf i,←hf j,hij]
    let ρ : Equiv.Perm I := Equiv.ofBijective f ⟨hfi,Finite.surjective_of_injective hfi⟩
    refine ⟨ρ,?_⟩
    apply Subtype.ext
    funext i
    exact hf i

theorem sum_perm_injective {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [AddCommMonoid R]
    (α : I → J) (hα : Function.Injective α) (F : (I → J) → R) :
    (∑ ρ : Equiv.Perm I,F (α ∘ ρ)) =
      ∑ a : I → J, if Function.Injective a ∧ Finset.univ.image a = Finset.univ.image α then F a else 0 := by
  classical
  let P (a : I → J) : Prop := Function.Injective a ∧ Finset.univ.image a = Finset.univ.image α
  letI : Fintype {a : I → J // P a} := Fintype.ofFinite _
  have he := Fintype.sum_equiv (assignmentOrbitEquiv α hα)
    (fun ρ => F (α ∘ ρ)) (fun a => F a.val) (fun ρ => rfl)
  rw [he]
  symm
  calc
    _ = ∑ a ∈ Finset.univ.filter P,F a := by rw [Finset.sum_filter]
    _ = ∑ a : {a : I → J // P a},F a.val := Finset.sum_subtype _ (by simp) F

end D7MacdonaldAverage

namespace MacdonaldRowTrace
variable {K : Type*} [Field K]

theorem sum_perm_matchingTerm {n m : ℕ} (Q t : K) (E : Finset (Fin n))
    (a b : Fin m → Fin n) (ha : Function.Injective a) :
    (∑ ρ : Equiv.Perm (Fin m),matchingTerm Q t E m (a ∘ ρ) b) =
      queueKernel Q t E (vectorRange a) (List.ofFn b) := by
  classical
  rw [←matchingSum_eq_queueKernel Q t E (vectorRange a) b]
  have hh := D7MacdonaldAverage.sum_perm_injective a ha (fun v => matchingTerm Q t E m v b)
  calc
    _ = ∑ v : Fin m → Fin n,
        if Function.Injective v ∧ Finset.univ.image v = Finset.univ.image a then matchingTerm Q t E m v b else 0 := hh
    _ = _ := by
      unfold matchingSum
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : validAssignment (vectorRange a) v
      · have hv' : Function.Injective v ∧ Finset.univ.image v = Finset.univ.image a := hv
        simp only [if_pos hv,if_pos hv']
      · have hv' : ¬(Function.Injective v ∧ Finset.univ.image v = Finset.univ.image a) := hv
        simp only [if_neg hv,if_neg hv']

end MacdonaldRowTrace

namespace MacdonaldRowTrace
variable {K : Type*} [Field K]

noncomputable def restrictedKernel {n : ℕ} (Q t : K) (E : Finset (Fin n)) :
    Finset (Fin n) → List (Fin n) → K
  | A,[] => if A = ∅ then 1 else 0
  | A,b::L => by
      classical
      exact if b ∈ A then restrictedKernel Q t E (A.erase b) L else
        ∑ a ∈ A\L.toFinset, rowFactor Q t (A\L.toFinset) E a b * restrictedKernel Q t E (A.erase a) L

theorem filter_erase_not_mem {n : ℕ} (L : List (Fin n)) (A : Finset (Fin n))
    (a : Fin n) (ha : a ∉ L) :
    L.filter (fun b => decide (b ∉ A.erase a)) = L.filter (fun b => decide (b ∉ A)) := by
  classical
  apply List.filter_congr
  intro b hb
  have hba : b ≠ a := by intro he; subst b; exact ha hb
  simp [Finset.mem_erase,hba]

theorem restrictedKernel_eq_compressed {n : ℕ} (Q t : K) (E A : Finset (Fin n))
    (L : List (Fin n)) (hL : L.Nodup) :
    restrictedKernel Q t E A L =
      queueKernel Q t E (A\L.toFinset) (L.filter fun b => decide (b ∉ A)) := by
  classical
  induction L generalizing A with
  | nil => simp [restrictedKernel]
  | cons b L ih =>
      have hbL : b ∉ L := (List.nodup_cons.mp hL).1
      have hLn : L.Nodup := (List.nodup_cons.mp hL).2
      by_cases hb : b ∈ A
      · have hset : (A.erase b)\L.toFinset = A\(b::L).toFinset := by
          ext x
          simp only [Finset.mem_sdiff,Finset.mem_erase,List.toFinset_cons,Finset.mem_insert]
          tauto
        simp only [restrictedKernel,hb,ite_true]
        rw [ih (A.erase b) hLn,hset,filter_erase_not_mem L A b hbL]
        simp [hb]
      · have hset : A\(b::L).toFinset = A\L.toFinset := by
          ext x
          simp only [Finset.mem_sdiff,List.toFinset_cons,Finset.mem_insert]
          constructor
          · exact fun h => ⟨h.1,fun hx => h.2 (Or.inr hx)⟩
          · rintro ⟨hx,hn⟩
            refine ⟨hx,?_⟩
            rintro (he|hm)
            · subst x; exact hb hx
            · exact hn hm
        have hb' : b ∉ A\L.toFinset := fun hm => hb (Finset.mem_sdiff.mp hm).1
        have hfl : (b::L).filter (fun x => decide (x ∉ A)) = b::(L.filter fun x => decide (x ∉ A)) := by
          simp [hb]
        simp only [restrictedKernel,if_neg hb]
        rw [hfl,hset,queueKernel_cons_nonmember Q t (A\L.toFinset) E b _ hb']
        apply Finset.sum_congr rfl
        intro a ha
        have haL : a ∉ L := by simpa using (Finset.mem_sdiff.mp ha).2
        have he : (A.erase a)\L.toFinset = (A\L.toFinset).erase a := by
          ext x
          simp only [Finset.mem_sdiff,Finset.mem_erase]
          tauto
        rw [ih (A.erase a) hLn,he,filter_erase_not_mem L A a haL]

theorem queueKernel_eq_restrictedKernel {n : ℕ} (Q t : K) (ht : t ≠ 0)
    (h : ∀ k : ℕ, 1-Q*t^k ≠ 0) (E A : Finset (Fin n))
    (L : List (Fin n)) (hL : L.Nodup) (hc : A.card = L.length)
    (hAE : Disjoint A E) (hLE : Disjoint L.toFinset E) :
    queueKernel Q t E A L = restrictedKernel Q t E A L := by
  rw [restrictedKernel_eq_compressed Q t E A L hL]
  exact queueKernel_compression Q t ht h E A L hL hc hAE hLE

end MacdonaldRowTrace

namespace MacdonaldRowTrace
variable {K : Type*} [Field K]

noncomputable def strictCompatible {n m : ℕ} (a b : Fin m → Fin n) : Prop :=
  ∀ i j, i ≠ j → a i ≠ b j

theorem strictCompatible_cons {n m : ℕ} (x b : Fin n) (a bs : Fin m → Fin n) :
    strictCompatible (Fin.cons x a) (Fin.cons b bs) ↔
      x ∉ vectorRange bs ∧ b ∉ vectorRange a ∧ strictCompatible a bs := by
  classical
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · rw [mem_vectorRange]
      rintro ⟨j,hj⟩
      exact h 0 j.succ (Ne.symm (Fin.succ_ne_zero j)) (by simpa using hj.symm)
    · rw [mem_vectorRange]
      rintro ⟨i,hi⟩
      exact h i.succ 0 (by simp) (by simpa using hi)
    · intro i j hij
      exact h i.succ j.succ (by simpa using hij)
  · rintro ⟨hx,hb,h⟩ i
    refine Fin.cases ?_ (fun i' => ?_) i
    · intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · intro hij
        exact False.elim (hij rfl)
      · intro _ he
        exact hx ((mem_vectorRange bs x).mpr ⟨j',by simpa using he.symm⟩)
    · intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · intro _ he
        exact hb ((mem_vectorRange a b).mpr ⟨i',by simpa using he⟩)
      · intro hij
        exact h i' j' (by simpa using hij)

noncomputable def verticalLabels {n m : ℕ} (a b : Fin m → Fin n) : Finset (Fin n) := by
  classical
  exact (Finset.univ.filter fun i => a i = b i).image a

theorem verticalLabels_eq_inter {n m : ℕ} (a b : Fin m → Fin n) (h : strictCompatible a b) :
    verticalLabels a b = vectorRange a ∩ vectorRange b := by
  classical
  ext x
  simp only [verticalLabels,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_inter,mem_vectorRange,Set.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,rfl⟩,⟨i,hi.symm⟩⟩
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    have he : i = j := by
      by_contra hn
      exact h i j hn (hi.trans hj.symm)
    subst j
    exact ⟨i,hi.trans hj.symm,hi⟩

noncomputable def restrictedMatchingTerm {n : ℕ} (Q t : K) (E : Finset (Fin n)) :
    (m : ℕ) → (Fin m → Fin n) → (Fin m → Fin n) → K
  | 0,_,_ => 1
  | m+1,a,b => by
      classical
      exact (if a 0 = b 0 then 1 else
        rowFactor Q t (vectorRange a\verticalLabels (Fin.tail a) (Fin.tail b)) E (a 0) (b 0)) *
          restrictedMatchingTerm Q t E m (Fin.tail a) (Fin.tail b)

noncomputable def restrictedMatchingSum {n : ℕ} (Q t : K) (E A : Finset (Fin n))
    (m : ℕ) (b : Fin m → Fin n) : K := by
  classical
  exact ∑ a : Fin m → Fin n,
    if validAssignment A a ∧ strictCompatible a b then restrictedMatchingTerm Q t E m a b else 0

noncomputable def restrictedHeadFactor {n m : ℕ} (Q t : K) (E A : Finset (Fin n))
    (a b : Fin n) (bs : Fin m → Fin n) : K := by
  classical
  exact if b ∈ A.erase a ∨ a ∈ vectorRange bs then 0 else
    if a = b then 1 else rowFactor Q t (A\vectorRange bs) E a b

theorem restrictedMatchingTerm_cons_valid {n m : ℕ} (Q t : K) (E A : Finset (Fin n))
    (x b : Fin n) (a bs : Fin m → Fin n) (hx : x ∈ A)
    (ha : validAssignment (A.erase x) a)
    (hcomp : strictCompatible (Fin.cons x a) (Fin.cons b bs)) :
    restrictedMatchingTerm Q t E (m+1) (Fin.cons x a) (Fin.cons b bs) =
      restrictedHeadFactor Q t E A x b bs * restrictedMatchingTerm Q t E m a bs := by
  classical
  obtain ⟨hxB,hbA,hc⟩ := (strictCompatible_cons x b a bs).mp hcomp
  have hr : vectorRange a = A.erase x := ha.2
  have hr' : vectorRange (Fin.cons x a) = A := ((validAssignment_cons A x a).mpr ⟨hx,ha⟩).2
  have hdel : A\((A.erase x) ∩ vectorRange bs) = A\vectorRange bs := by
    ext y
    simp only [Finset.mem_sdiff,Finset.mem_inter,Finset.mem_erase]
    by_cases hy : y = x
    · subst y
      simp [hxB]
    · tauto
  simp only [restrictedMatchingTerm,Fin.cons_zero,Fin.tail_cons]
  rw [verticalLabels_eq_inter a bs hc,hr,hr',hdel]
  simp only [restrictedHeadFactor,←hr,hbA,hxB,false_or,ite_false]

theorem restrictedMatchingSum_cons {n m : ℕ} (Q t : K) (E A : Finset (Fin n))
    (b : Fin n) (bs : Fin m → Fin n) :
    restrictedMatchingSum Q t E A (m+1) (Fin.cons b bs) =
      ∑ x ∈ A, restrictedHeadFactor Q t E A x b bs * restrictedMatchingSum Q t E (A.erase x) m bs := by
  classical
  unfold restrictedMatchingSum
  have hs := Fintype.sum_equiv (vectorSplit (n:=n) (m:=m))
    (fun a => if validAssignment A a ∧ strictCompatible a (Fin.cons b bs) then
      restrictedMatchingTerm Q t E (m+1) a (Fin.cons b bs) else 0)
    (fun p => if validAssignment A (Fin.cons p.1 p.2) ∧ strictCompatible (Fin.cons p.1 p.2) (Fin.cons b bs) then
      restrictedMatchingTerm Q t E (m+1) (Fin.cons p.1 p.2) (Fin.cons b bs) else 0)
    (fun a => by rw [←(vectorSplit (n:=n) (m:=m)).left_inv a]; rfl)
  rw [hs,Fintype.sum_prod_type]
  have hp (x : Fin n) (a : Fin m → Fin n) :
      (if validAssignment A (Fin.cons x a) ∧ strictCompatible (Fin.cons x a) (Fin.cons b bs) then
        restrictedMatchingTerm Q t E (m+1) (Fin.cons x a) (Fin.cons b bs) else 0) =
      if x ∈ A then restrictedHeadFactor Q t E A x b bs *
        (if validAssignment (A.erase x) a ∧ strictCompatible a bs then restrictedMatchingTerm Q t E m a bs else 0) else 0 := by
    by_cases hx : x ∈ A
    · by_cases ha : validAssignment (A.erase x) a
      · by_cases hc : strictCompatible a bs
        · have hr : vectorRange a = A.erase x := ha.2
          by_cases hxB : x ∈ vectorRange bs
          · have hn : ¬strictCompatible (Fin.cons x a) (Fin.cons b bs) := fun h => (strictCompatible_cons x b a bs).mp h |>.1 hxB
            simp [hx,ha,hc,hn,restrictedHeadFactor,hxB]
          · by_cases hbA : b ∈ A.erase x
            · have hn : ¬strictCompatible (Fin.cons x a) (Fin.cons b bs) := fun h =>
                (strictCompatible_cons x b a bs).mp h |>.2.1 (by simpa [hr] using hbA)
              simp [hx,ha,hc,hn,restrictedHeadFactor,hbA]
            · have hfull : strictCompatible (Fin.cons x a) (Fin.cons b bs) :=
                (strictCompatible_cons x b a bs).mpr ⟨hxB,by simpa [hr] using hbA,hc⟩
              simp only [validAssignment_cons,hx,ha,hfull,hc,and_self,ite_true]
              exact restrictedMatchingTerm_cons_valid Q t E A x b a bs hx ha hfull
        · have hn : ¬strictCompatible (Fin.cons x a) (Fin.cons b bs) := fun h => hc ((strictCompatible_cons x b a bs).mp h).2.2
          simp [hn,hc,hx,ha]
      · simp [validAssignment_cons,hx,ha]
    · simp [validAssignment_cons,hx]
  simp_rw [hp]
  have hsum (x : Fin n) :
      (∑ a : Fin m → Fin n, if x ∈ A then restrictedHeadFactor Q t E A x b bs *
        (if validAssignment (A.erase x) a ∧ strictCompatible a bs then restrictedMatchingTerm Q t E m a bs else 0) else 0) =
      if x ∈ A then restrictedHeadFactor Q t E A x b bs *
        (∑ a : Fin m → Fin n,if validAssignment (A.erase x) a ∧ strictCompatible a bs then restrictedMatchingTerm Q t E m a bs else 0) else 0 := by
    by_cases hx : x ∈ A <;> simp [hx,Finset.mul_sum]
  simp_rw [hsum]
  simp

end MacdonaldRowTrace

namespace D7MacdonaldBlocks

noncomputable def ColumnBlock {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (i j : Fin n) : Prop :=
  μ i = μ j ∧ ∀ k : Fin n, min i.val j.val < k.val → k.val < max i.val j.val → μ k = μ i ∨ μ k < r

theorem columnBlock_refl {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (i : Fin n) : ColumnBlock μ r i i := by
  refine ⟨rfl,?_⟩
  intro k hk hk'
  simp only [min_self,max_self] at hk hk'
  omega

theorem columnBlock_symm {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) {i j : Fin n}
    (h : ColumnBlock μ r i j) : ColumnBlock μ r j i := by
  refine ⟨h.1.symm,?_⟩
  intro k hk hk'
  have hh := h.2 k (by simpa [min_comm] using hk) (by simpa [max_comm] using hk')
  simpa only [h.1] using hh

theorem columnBlock_trans {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) {i j l : Fin n}
    (hij : ColumnBlock μ r i j) (hjl : ColumnBlock μ r j l) : ColumnBlock μ r i l := by
  refine ⟨hij.1.trans hjl.1,?_⟩
  intro k hk hk'
  rcases between_cover i.val j.val k.val l.val hk hk' with he | he | he
  · have hkj : k = j := Fin.ext he
    left
    rw [hkj,hij.1]
  · exact hij.2 k he.1 he.2
  · simpa only [hij.1] using hjl.2 k he.1 he.2

theorem columnBlock_side {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) {i j u : Fin n}
    (hi : r ≤ μ i) (hu : r ≤ μ u) (hij : ColumnBlock μ r i j) (hn : ¬ColumnBlock μ r i u) :
    u < i ↔ u < j := by
  have hj : r ≤ μ j := by rw [←hij.1]; exact hi
  exact sameBlock_side μ r (i:=⟨i,hi⟩) (j:=⟨j,hj⟩) hij ⟨u,hu⟩ hn

theorem columnBlock_side_right {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) {i j u : Fin n}
    (hi : r ≤ μ i) (hu : r ≤ μ u) (hij : ColumnBlock μ r i j) (hn : ¬ColumnBlock μ r i u) :
    i < u ↔ j < u := by
  have hl := columnBlock_side μ r hi hu hij hn
  have hui : u ≠ i := by intro he; subst u; exact hn (columnBlock_refl μ r i)
  have huj : u ≠ j := by intro he; subst u; exact hn hij
  have hui' : u.val ≠ i.val := fun he => hui (Fin.ext he)
  have huj' : u.val ≠ j.val := fun he => huj (Fin.ext he)
  change (u.val < i.val ↔ u.val < j.val) at hl
  change i.val < u.val ↔ j.val < u.val
  omega

end D7MacdonaldBlocks

namespace D7MacdonaldCut
open OMA.S_arxiv_2610_29950 D7MacdonaldBlocks

theorem arm_fixed_row_iff {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (i : Fin n) (v : Box n) :
    v ∈ arm μ (i,r+1) ↔ v ∈ diagramFrom μ 0 ∧
      ((v.2 = r+1 ∧ v.1 < i ∧ μ v.1 ≤ μ i) ∨ (v.2 = r ∧ i < v.1 ∧ μ v.1 < μ i)) := by
  classical
  simp only [arm,Finset.mem_filter]
  constructor
  · rintro ⟨hd,h|h⟩
    · exact ⟨hd,Or.inl h⟩
    · exact ⟨hd,Or.inr ⟨by omega,h.2⟩⟩
  · rintro ⟨hd,h|h⟩
    · exact ⟨hd,Or.inl h⟩
    · exact ⟨hd,Or.inr ⟨by omega,h.2⟩⟩

noncomputable def exteriorArm {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (i : Fin n) : Finset (Box n) := by
  classical
  exact (arm μ (i,r+1)).filter fun v => ¬ColumnBlock μ r i v.1

theorem exteriorArm_eq {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) {i j : Fin n}
    (hi : r+1 ≤ μ i) (hij : ColumnBlock μ r i j) : exteriorArm μ r i = exteriorArm μ r j := by
  classical
  have hj : r+1 ≤ μ j := by rw [←hij.1]; exact hi
  ext v
  by_cases hact : r ≤ μ v.1
  · by_cases hmem : ColumnBlock μ r i v.1
    · have hjmem := columnBlock_trans μ r (columnBlock_symm μ r hij) hmem
      simp only [exteriorArm,Finset.mem_filter,hmem,hjmem,not_true_eq_false,and_false]
    · have hjnot : ¬ColumnBlock μ r j v.1 := fun hm => hmem (columnBlock_trans μ r hij hm)
      have hleft := columnBlock_side μ r (by omega : r ≤ μ i) hact hij hmem
      have hright := columnBlock_side_right μ r (by omega : r ≤ μ i) hact hij hmem
      simp only [exteriorArm,Finset.mem_filter,arm_fixed_row_iff,hmem,hjnot,not_false_eq_true,and_true]
      rw [hleft,hright,hij.1]
  · have hn (k : Fin n) : v ∉ arm μ (k,r+1) := by
      intro hv
      have hvm := (mem_diagramFrom_iff μ 0 v).mp (Finset.mem_filter.mp hv).1
      have hvr := arm_rows μ (k,r+1) v hv
      rcases hvr with hvr|hvr <;> simp only at hvr <;> omega
    simp only [exteriorArm,Finset.mem_filter,hn i,hn j,false_and]

end D7MacdonaldCut

namespace D7MacdonaldCut
open OMA.S_arxiv_2610_29950 D7MacdonaldBlocks

abbrev BaselinePerm {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) :=
  {ρ : Equiv.Perm (Active μ r) // ∀ i, SameBlock μ r i (ρ i)}

abbrev UpperPerm {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) :=
  {ρ : Equiv.Perm (Active μ (r+1)) // ∀ i, SameBlock μ r (lowerActive i) (lowerActive (ρ i))}

noncomputable instance {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) : Fintype (BaselinePerm μ r) := Fintype.ofFinite _
noncomputable instance {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) : Fintype (UpperPerm μ r) := Fintype.ofFinite _

instance {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) : Nonempty (UpperPerm μ r) :=
  ⟨⟨Equiv.refl _,fun i => sameBlock_refl μ r (lowerActive i)⟩⟩

noncomputable def rowAction {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (ρ : UpperPerm μ r) :
    Equiv.Perm (RowFilling μ r) where
  toFun α := α ∘ ρ.val
  invFun α := α ∘ ρ.val.symm
  left_inv α := by funext i; simp [Function.comp_def]
  right_inv α := by funext i; simp [Function.comp_def]

def upperPermNext {n : ℕ} {μ : Fin n → ℕ} {r : ℕ} (ρ : UpperPerm μ r) : BaselinePerm μ (r+1) :=
  ⟨ρ.val,fun i => sameBlock_succ μ r (ρ.property i)⟩

noncomputable def rowKernel {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (res : Bool) : MvPolynomial (Fin n) Weights := by
  classical
  exact if rowAllowed μ r (extendBasement β) α res then rowWeight μ r (extendBasement β) α res else 0

theorem typedCutSum_transfer {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (res : Bool) :
    typedCutSum μ r β res = ∑ α : RowFilling μ r,rowKernel μ r β α res * typedCutSum μ (r+1) α res := by
  exact cutSum_transfer μ r (extendBasement β) res

def CutProperty {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) : Prop :=
  (∀ β : Active μ r → Fin n,typedCutSum μ r β false = typedCutSum μ r β true) ∧
  (∀ (β : Active μ r → Fin n) (ρ : BaselinePerm μ r) (res : Bool),
    typedCutSum μ r (β ∘ ρ.val) res = typedCutSum μ r β res)

theorem cutProperty_step {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (ih : CutProperty μ (r+1))
    (hcomp : ∀ (β : Active μ r → Fin n) (α : RowFilling μ r),
      (∑ ρ : UpperPerm μ r,rowKernel μ r β (rowAction μ r ρ α) false) =
        ∑ ρ : UpperPerm μ r,rowKernel μ r β (rowAction μ r ρ α) true)
    (hsym : ∀ (β : Active μ r → Fin n) (σ : BaselinePerm μ r) (α : RowFilling μ r),
      (∑ ρ : UpperPerm μ r,rowKernel μ r (β ∘ σ.val) (rowAction μ r ρ α) false) =
        ∑ ρ : UpperPerm μ r,rowKernel μ r β (rowAction μ r ρ α) false) :
    CutProperty μ r := by
  classical
  have hf (ρ : UpperPerm μ r) (α : RowFilling μ r) :
      typedCutSum μ (r+1) (rowAction μ r ρ α) false = typedCutSum μ (r+1) α false :=
    ih.2 α (upperPermNext ρ) false
  have heq (β : Active μ r → Fin n) : typedCutSum μ r β false = typedCutSum μ r β true := by
    rw [typedCutSum_transfer,typedCutSum_transfer]
    calc
      _ = ∑ α : RowFilling μ r,rowKernel μ r β α true * typedCutSum μ (r+1) α false :=
        D7MacdonaldAverage.sum_eq_of_equal_averages (rowAction μ r)
          (fun α => typedCutSum μ (r+1) α false) (fun α => rowKernel μ r β α false)
          (fun α => rowKernel μ r β α true) hf (hcomp β)
      _ = _ := by simp_rw [ih.1]
  have hinv (β : Active μ r → Fin n) (σ : BaselinePerm μ r) :
      typedCutSum μ r (β ∘ σ.val) false = typedCutSum μ r β false := by
    rw [typedCutSum_transfer,typedCutSum_transfer]
    exact D7MacdonaldAverage.sum_eq_of_equal_averages (rowAction μ r)
      (fun α => typedCutSum μ (r+1) α false) (fun α => rowKernel μ r (β ∘ σ.val) α false)
      (fun α => rowKernel μ r β α false) hf (hsym β σ)
  refine ⟨heq,?_⟩
  intro β σ res
  cases res with
  | false => exact hinv β σ
  | true => rw [←heq (β ∘ σ.val),←heq β]; exact hinv β σ

theorem cutSum_terminal {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (h : ∀ i,μ i < r) (β : Fin n → Fin n) (res : Bool) : cutSum μ r β res = 1 := by
  classical
  have hd := diagramFrom_eq_empty μ r h
  have hd' := diagramFrom_eq_empty μ (r+1) (fun i => by have := h i; omega)
  have ha (σ : CutFilling μ r) : cutAllowed μ r β σ res := by simp [cutAllowed,hd,hd']
  have ht (σ : CutFilling μ r) : cutTerm μ r β σ res = 1 := by simp [cutTerm,hd']
  have hc : Fintype.card (CutFilling μ r) = 1 := by
    letI : IsEmpty {u : Box n // u ∈ diagramFrom μ (r+1)} :=
      ⟨fun u => by simpa only [hd',Finset.notMem_empty] using u.property⟩
    letI : Unique (CutFilling μ r) := inferInstance
    exact Fintype.card_unique
  rw [cutSum_eq_sum]
  simp [ha,ht,hc]

theorem cutProperty_terminal {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (h : ∀ i,μ i < r) : CutProperty μ r := by
  constructor
  · intro β
    simp only [typedCutSum,cutSum_terminal μ r h]
  · intro β ρ res
    simp only [typedCutSum,cutSum_terminal μ r h]

theorem fillingSum_eq_of_row_averages {n : ℕ} (μ : Fin n → ℕ)
    (hcomp : ∀ (r : ℕ) (β : Active μ r → Fin n) (α : RowFilling μ r),
      (∑ ρ : UpperPerm μ r,rowKernel μ r β (rowAction μ r ρ α) false) =
        ∑ ρ : UpperPerm μ r,rowKernel μ r β (rowAction μ r ρ α) true)
    (hsym : ∀ (r : ℕ) (β : Active μ r → Fin n) (σ : BaselinePerm μ r) (α : RowFilling μ r),
      (∑ ρ : UpperPerm μ r,rowKernel μ r (β ∘ σ.val) (rowAction μ r ρ α) false) =
        ∑ ρ : UpperPerm μ r,rowKernel μ r β (rowAction μ r ρ α) false) :
    fillingSum μ false = fillingSum μ true := by
  classical
  let R := Finset.univ.sup μ + 1
  have hR : ∀ i,μ i < R := by
    intro i
    have hi : μ i ≤ Finset.univ.sup μ := Finset.le_sup (Finset.mem_univ i)
    omega
  have hbase := cutProperty_terminal μ R hR
  have hzero : CutProperty μ 0 := Nat.decreasingInduction
    (motive:=fun r _ => CutProperty μ r)
    (fun r _ ih => cutProperty_step μ r ih (hcomp r) (hsym r)) hbase (Nat.zero_le R)
  simpa only [typedCutSum_zero] using hzero.1 (fun i => i.val)

end D7MacdonaldCut

namespace MacdonaldRowTrace
variable {K : Type*} [Field K]
noncomputable local instance d7DecidableProp_3 (p : Prop) : Decidable p := Classical.propDecidable p

theorem vectorRange_eq_ofFn_toFinset {n m : ℕ} (a : Fin m → Fin n) :
    vectorRange a = (List.ofFn a).toFinset := by
  classical
  ext x
  simp [mem_vectorRange,Set.mem_range,List.mem_ofFn]

theorem restrictedHeadFactor_member {n m : ℕ} (Q t : K) (E A : Finset (Fin n))
    (a b : Fin n) (bs : Fin m → Fin n) (ha : a ∈ A) (hb : b ∈ A) (hbn : b ∉ vectorRange bs) :
    restrictedHeadFactor Q t E A a b bs = if a = b then 1 else 0 := by
  classical
  by_cases he : a = b
  · subst a
    simp [restrictedHeadFactor,hbn]
  · simp [restrictedHeadFactor,Finset.mem_erase,he,Ne.symm he,hb]

theorem restrictedHeadFactor_nonmember {n m : ℕ} (Q t : K) (E A : Finset (Fin n))
    (a b : Fin n) (bs : Fin m → Fin n) (ha : a ∈ A) (hb : b ∉ A) :
    restrictedHeadFactor Q t E A a b bs =
      if a ∈ vectorRange bs then 0 else rowFactor Q t (A\vectorRange bs) E a b := by
  classical
  have hab : a ≠ b := by intro he; subst a; exact hb ha
  simp [restrictedHeadFactor,Finset.mem_erase,hb,hab]

theorem restrictedMatchingSum_eq_restrictedKernel {n m : ℕ} (Q t : K) (E A : Finset (Fin n))
    (b : Fin m → Fin n) (hL : (List.ofFn b).Nodup) :
    restrictedMatchingSum Q t E A m b = restrictedKernel Q t E A (List.ofFn b) := by
  classical
  induction m generalizing A with
  | zero =>
      have hinj (a : Fin 0 → Fin n) : Function.Injective a := by intro i; exact Fin.elim0 i
      have hsc (a : Fin 0 → Fin n) : strictCompatible a b := by intro i; exact Fin.elim0 i
      by_cases hA : A = ∅
      · subst A
        simp [restrictedMatchingSum,validAssignment,vectorRange,restrictedMatchingTerm,restrictedKernel,hinj,hsc]
      · simp [restrictedMatchingSum,validAssignment,vectorRange,restrictedMatchingTerm,restrictedKernel,
          hinj,hsc,hA,Ne.symm hA]
  | succ m ih =>
      have hb : b = Fin.cons (b 0) (Fin.tail b) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      have hbn : b 0 ∉ vectorRange (Fin.tail b) := by
        rw [vectorRange_eq_ofFn_toFinset]
        have hh : b 0 ∉ List.ofFn (Fin.tail b) := by
          have he : List.ofFn b = b 0 :: List.ofFn (Fin.tail b) := by rw [hb,List.ofFn_succ]; rfl
          rw [he] at hL
          exact (List.nodup_cons.mp hL).1
        simpa using hh
      have hTail : (List.ofFn (Fin.tail b)).Nodup := by
        have he : List.ofFn b = b 0 :: List.ofFn (Fin.tail b) := by rw [hb,List.ofFn_succ]; rfl
        rw [he] at hL
        exact (List.nodup_cons.mp hL).2
      rw [hb,restrictedMatchingSum_cons,List.ofFn_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      by_cases hmem : b 0 ∈ A
      · simp only [restrictedKernel,if_pos hmem]
        calc
          _ = ∑ a ∈ A,(if a = b 0 then (1 : K) else 0) *
              restrictedMatchingSum Q t E (A.erase a) m (Fin.tail b) := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [restrictedHeadFactor_member Q t E A a (b 0) (Fin.tail b) ha hmem hbn]
          _ = restrictedMatchingSum Q t E (A.erase (b 0)) m (Fin.tail b) := by simp [hmem]
          _ = _ := ih (A.erase (b 0)) (Fin.tail b) hTail
      · simp only [restrictedKernel,if_neg hmem]
        rw [←vectorRange_eq_ofFn_toFinset (Fin.tail b)]
        calc
          _ = ∑ a ∈ A\vectorRange (Fin.tail b),restrictedHeadFactor Q t E A a (b 0) (Fin.tail b) *
              restrictedMatchingSum Q t E (A.erase a) m (Fin.tail b) := by
            symm
            apply Finset.sum_subset Finset.sdiff_subset
            intro a ha hn
            have haB : a ∈ vectorRange (Fin.tail b) := by
              by_contra hnot
              exact hn (Finset.mem_sdiff.mpr ⟨ha,hnot⟩)
            rw [restrictedHeadFactor_nonmember Q t E A a (b 0) (Fin.tail b) ha hmem,if_pos haB,zero_mul]
          _ = _ := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [restrictedHeadFactor_nonmember Q t E A a (b 0) (Fin.tail b)
              (Finset.mem_sdiff.mp ha).1 hmem,if_neg (Finset.mem_sdiff.mp ha).2,
              ih (A.erase a) (Fin.tail b) hTail]

theorem sum_perm_restrictedMatchingTerm {n m : ℕ} (Q t : K) (E : Finset (Fin n))
    (a b : Fin m → Fin n) (ha : Function.Injective a) (hL : (List.ofFn b).Nodup) :
    (∑ ρ : Equiv.Perm (Fin m),if strictCompatible (a ∘ ρ) b then
      restrictedMatchingTerm Q t E m (a ∘ ρ) b else 0) =
      restrictedKernel Q t E (vectorRange a) (List.ofFn b) := by
  classical
  rw [←restrictedMatchingSum_eq_restrictedKernel Q t E (vectorRange a) b hL,
    D7MacdonaldAverage.sum_perm_injective a ha
      (fun v => if strictCompatible v b then restrictedMatchingTerm Q t E m v b else 0)]
  unfold restrictedMatchingSum validAssignment vectorRange
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> simp_all

theorem local_orbit_compression {n m : ℕ} (Q t : K) (ht : t ≠ 0)
    (h : ∀ k : ℕ,1-Q*t^k ≠ 0) (E : Finset (Fin n)) (a b : Fin m → Fin n)
    (ha : Function.Injective a) (hL : (List.ofFn b).Nodup)
    (hAE : Disjoint (vectorRange a) E) (hBE : Disjoint (List.ofFn b).toFinset E) :
    (∑ ρ : Equiv.Perm (Fin m),matchingTerm Q t E m (a ∘ ρ) b) =
      ∑ ρ : Equiv.Perm (Fin m),if strictCompatible (a ∘ ρ) b then
        restrictedMatchingTerm Q t E m (a ∘ ρ) b else 0 := by
  rw [sum_perm_matchingTerm Q t E a b ha,sum_perm_restrictedMatchingTerm Q t E a b ha hL]
  apply queueKernel_eq_restrictedKernel Q t ht h E (vectorRange a) (List.ofFn b) hL
  · rw [vectorRange,Finset.card_image_of_injective _ ha,Finset.card_univ,Fintype.card_fin,List.length_ofFn]
  · exact hAE
  · exact hBE

end MacdonaldRowTrace

namespace D7MacdonaldAverage

def fiberPermEquiv {I C : Type*} (f : I → C) :
    {ρ : Equiv.Perm I // ∀ i,f (ρ i) = f i} ≃ (∀ c : C,Equiv.Perm {i : I // f i = c}) where
  toFun ρ c :=
    { toFun i := ⟨ρ.val i.val,(ρ.property i.val).trans i.property⟩
      invFun i := ⟨ρ.val.symm i.val,by
        have h := ρ.property (ρ.val.symm i.val)
        rw [ρ.val.apply_symm_apply] at h
        exact h.symm.trans i.property⟩
      left_inv i := Subtype.ext (ρ.val.symm_apply_apply i.val)
      right_inv i := Subtype.ext (ρ.val.apply_symm_apply i.val) }
  invFun π :=
    ⟨(((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight π)).trans
      (Equiv.sigmaFiberEquiv f)),fun i => (π (f i) ⟨i,rfl⟩).property⟩
  left_inv ρ := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    rfl
  right_inv π := by
    funext c
    apply Equiv.ext
    rintro ⟨i,hi⟩
    subst c
    rfl

end D7MacdonaldAverage

namespace D7MacdonaldCut
open OMA.S_arxiv_2610_29950 D7MacdonaldBlocks
noncomputable local instance d7DecidableProp_4 (p : Prop) : Decidable p := Classical.propDecidable p

def upperClass {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (i : Active μ (r+1)) : Blocks μ r :=
  Quotient.mk (blockSetoid μ r) (lowerActive i)

abbrev UpperFiber {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (c : Blocks μ r) :=
  {i : Active μ (r+1) // upperClass μ r i = c}

noncomputable instance {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (c : Blocks μ r) :
    Fintype (UpperFiber μ r c) := Fintype.ofFinite _

theorem upperClass_eq_iff {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (i j : Active μ (r+1)) :
    upperClass μ r i = upperClass μ r j ↔ SameBlock μ r (lowerActive i) (lowerActive j) :=
  ⟨fun h => Quotient.exact (s:=blockSetoid μ r) h,
    fun h => Quotient.sound (s:=blockSetoid μ r) h⟩

noncomputable def upperPermPreservingEquiv {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) :
    UpperPerm μ r ≃ {ρ : Equiv.Perm (Active μ (r+1)) // ∀ i,upperClass μ r (ρ i) = upperClass μ r i} where
  toFun ρ := ⟨ρ.val,fun i => (Quotient.sound (ρ.property i)).symm⟩
  invFun ρ := ⟨ρ.val,fun i => Quotient.exact (ρ.property i).symm⟩
  left_inv ρ := by apply Subtype.ext; rfl
  right_inv ρ := by apply Subtype.ext; rfl

noncomputable def upperPermFibers {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) :
    UpperPerm μ r ≃ (∀ c : Blocks μ r,Equiv.Perm (UpperFiber μ r c)) :=
  (upperPermPreservingEquiv μ r).trans (D7MacdonaldAverage.fiberPermEquiv (upperClass μ r))

@[simp] theorem upperPermFibers_apply_val {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (ρ : UpperPerm μ r) (c : Blocks μ r) (i : UpperFiber μ r c) :
    ((upperPermFibers μ r ρ) c i).val = ρ.val i.val := rfl

theorem sum_prod_upperPerm {n : ℕ} {R : Type*} [CommSemiring R] (μ : Fin n → ℕ) (r : ℕ)
    (F : ∀ c : Blocks μ r,Equiv.Perm (UpperFiber μ r c) → R) :
    (∑ ρ : UpperPerm μ r,∏ c : Blocks μ r,F c ((upperPermFibers μ r ρ) c)) =
      ∏ c : Blocks μ r,∑ π : Equiv.Perm (UpperFiber μ r c),F c π := by
  classical
  calc
    _ = ∑ π : (∀ c : Blocks μ r,Equiv.Perm (UpperFiber μ r c)),∏ c : Blocks μ r,F c (π c) :=
      Fintype.sum_equiv (upperPermFibers μ r) _ _ (fun _ => rfl)
    _ = _ := (Fintype.prod_sum F).symm

noncomputable def upperOrder {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (c : Blocks μ r) :
    Fin (Fintype.card (UpperFiber μ r c)) ≃ UpperFiber μ r c :=
  Fin.revPerm.trans (Fintype.orderIsoFinOfCardEq (UpperFiber μ r c) rfl).toEquiv

theorem upperOrder_lt_iff {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (c : Blocks μ r)
    (i j : Fin (Fintype.card (UpperFiber μ r c))) :
    (upperOrder μ r c i).val.val < (upperOrder μ r c j).val.val ↔ j < i := by
  change (Fintype.orderIsoFinOfCardEq (UpperFiber μ r c) rfl i.rev) <
    (Fintype.orderIsoFinOfCardEq (UpperFiber μ r c) rfl j.rev) ↔ j < i
  rw [OrderIso.lt_iff_lt,Fin.rev_lt_rev]

noncomputable def blockLeg {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (c : Blocks μ r) : ℕ :=
  if h : Nonempty (UpperFiber μ r c) then μ (Classical.choice h).val.val-r else 1

noncomputable def blockExterior {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (c : Blocks μ r) : Finset (Box n) :=
  if h : Nonempty (UpperFiber μ r c) then exteriorArm μ r (Classical.choice h).val.val else ∅

theorem blockLeg_pos {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (c : Blocks μ r) : 0 < blockLeg μ r c := by
  classical
  unfold blockLeg
  split
  · rename_i h
    have hi := (Classical.choice h).val.property
    omega
  · omega

theorem blockLeg_of_mem {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (c : Blocks μ r) (i : UpperFiber μ r c) :
    blockLeg μ r c = μ i.val.val-r := by
  classical
  have hn : Nonempty (UpperFiber μ r c) := ⟨i⟩
  rw [blockLeg,dif_pos hn]
  have he : upperClass μ r (Classical.choice hn).val = upperClass μ r i.val :=
    (Classical.choice hn).property.trans i.property.symm
  have hh := (upperClass_eq_iff μ r _ _).mp he
  have hheight : μ (Classical.choice hn).val.val = μ i.val.val := hh.1
  rw [hheight]

theorem blockExterior_of_mem {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (c : Blocks μ r) (i : UpperFiber μ r c) :
    blockExterior μ r c = exteriorArm μ r i.val.val := by
  classical
  have hn : Nonempty (UpperFiber μ r c) := ⟨i⟩
  rw [blockExterior,dif_pos hn]
  have he : upperClass μ r (Classical.choice hn).val = upperClass μ r i.val :=
    (Classical.choice hn).property.trans i.property.symm
  exact exteriorArm_eq μ r (Classical.choice hn).val.property ((upperClass_eq_iff μ r _ _).mp he)

noncomputable def blockTopLabels {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (α : RowFilling μ r) (c : Blocks μ r) :
    Fin (Fintype.card (UpperFiber μ r c)) → Fin n := fun i => α (upperOrder μ r c i).val

noncomputable def blockBottomLabels {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (c : Blocks μ r) :
    Fin (Fintype.card (UpperFiber μ r c)) → Fin n := fun i => β (lowerActive (upperOrder μ r c i).val)

end D7MacdonaldCut

namespace D7MacdonaldCut
open OMA.S_arxiv_2610_29950 D7MacdonaldBlocks

@[simp] theorem twoRowLabel_top {n : ℕ} {μ : Fin n → ℕ} {r : ℕ}
    (β : Fin n → Fin n) (α : RowFilling μ r) (i : Active μ (r+1)) :
    twoRowLabel β α (i.val,r+1) = α i := by
  classical
  simp [twoRowLabel,i.property]

@[simp] theorem twoRowLabel_bottom {n : ℕ} {μ : Fin n → ℕ} {r : ℕ}
    (β : Fin n → Fin n) (α : RowFilling μ r) (i : Fin n) :
    twoRowLabel β α (i,r) = β i := by
  classical
  simp [twoRowLabel]

theorem top_mem_twoRowBoard {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (i : Active μ (r+1)) :
    (i.val,r+1) ∈ twoRowBoard μ r := by
  exact Finset.mem_filter.mpr ⟨(mem_diagramFrom_iff μ r _).mpr ⟨by omega,i.property⟩,le_rfl⟩

theorem bottom_mem_twoRowBoard {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (i : Active μ r) :
    (i.val,r) ∈ twoRowBoard μ r := by
  exact Finset.mem_filter.mpr ⟨(mem_diagramFrom_iff μ r _).mpr ⟨le_rfl,i.property⟩,by omega⟩

theorem attacks_symm {n : ℕ} {u v : Box n} (h : Attacks u v) : Attacks v u := by
  refine ⟨Ne.symm h.1,?_⟩
  rcases h.2 with hh|hh|hh
  · exact Or.inl hh.symm
  · exact Or.inr (Or.inr hh)
  · exact Or.inr (Or.inl hh)

theorem attacks_same_row {n : ℕ} (r : ℕ) (i j : Fin n) (hij : i ≠ j) : Attacks (i,r) (j,r) :=
  ⟨fun he => hij (Prod.mk.inj he).1,Or.inl rfl⟩

theorem attacks_upper_basement {n : ℕ} (r : ℕ) (i j : Fin n) :
    Attacks (i,r+1) (j,r) ↔ i < j := by
  constructor
  · intro ha
    rcases ha.2 with ha|ha|ha
    · omega
    · exact ha.2
    · omega
  · intro hij
    refine ⟨?_,Or.inr (Or.inl ⟨rfl,hij⟩)⟩
    intro he
    have hh := congrArg Prod.snd he
    simp only at hh
    omega

noncomputable def rowConditions {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (res : Bool) : Prop :=
  Function.Injective β ∧ Function.Injective α ∧
  (∀ (i : Active μ (r+1)) (j : Active μ r),i.val < j.val → α i ≠ β j) ∧
  (res = true → ∀ (i : Active μ (r+1)) (j : Active μ r),
    j.val < i.val → SameBlock μ r j (lowerActive i) → α i ≠ β j)

theorem rowAllowed_iff_conditions {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (res : Bool) :
    rowAllowed μ r (extendBasement β) α res ↔ rowConditions μ r β α res := by
  classical
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro i j he
      by_contra hn
      have hc := h.1 (i.val,r) (bottom_mem_twoRowBoard μ r i)
        (j.val,r) (bottom_mem_twoRowBoard μ r j)
        (attacks_same_row r i.val j.val (fun hij => hn (Subtype.ext hij)))
      exact hc (by simpa only [twoRowLabel_bottom,extendBasement_apply] using he)
    · intro i j he
      by_contra hn
      have hc := h.1 (i.val,r+1) (top_mem_twoRowBoard μ r i)
        (j.val,r+1) (top_mem_twoRowBoard μ r j)
        (attacks_same_row (r+1) i.val j.val (fun hij => hn (Subtype.ext hij)))
      exact hc (by simpa only [twoRowLabel_top] using he)
    · intro i j hij
      have hc := h.1 (i.val,r+1) (top_mem_twoRowBoard μ r i)
        (j.val,r) (bottom_mem_twoRowBoard μ r j) ((attacks_upper_basement r i.val j.val).mpr hij)
      simpa only [twoRowLabel_top,twoRowLabel_bottom,extendBasement_apply] using hc
    · intro hres i j hji hsame
      have hc := h.2 hres (i.val,r+1) (rowBox i).property rfl (j.val,r)
        ((hitting_basement_iff μ r j i).mpr ⟨hji,hsame⟩)
      simpa only [twoRowLabel_top,twoRowLabel_bottom,extendBasement_apply] using hc
  · rintro ⟨hβ,hα,hcross,hhit⟩
    constructor
    · rintro ⟨i,ir⟩ hu ⟨j,jr⟩ hv ha
      have hum := (mem_diagramFrom_iff μ r (i,ir)).mp (Finset.mem_filter.mp hu).1
      have hvm := (mem_diagramFrom_iff μ r (j,jr)).mp (Finset.mem_filter.mp hv).1
      have hur : ir ≤ r+1 := (Finset.mem_filter.mp hu).2
      have hvr : jr ≤ r+1 := (Finset.mem_filter.mp hv).2
      have hirow : ir = r ∨ ir = r+1 := by omega
      have hjrow : jr = r ∨ jr = r+1 := by omega
      rcases hirow with hirow|hirow <;> rcases hjrow with hjrow|hjrow
      · subst ir
        subst jr
        let ii : Active μ r := ⟨i,hum.2⟩
        let jj : Active μ r := ⟨j,hvm.2⟩
        rw [twoRowLabel_bottom,twoRowLabel_bottom,extendBasement_apply β ii,extendBasement_apply β jj]
        intro he
        have hij : i = j := congrArg Subtype.val (hβ he)
        exact ha.1 (Prod.ext hij rfl)
      · subst ir
        subst jr
        let ii : Active μ r := ⟨i,hum.2⟩
        let jj : Active μ (r+1) := ⟨j,hvm.2⟩
        have hij := (attacks_upper_basement r j i).mp (attacks_symm ha)
        change twoRowLabel (extendBasement β) α (ii.val,r) ≠ twoRowLabel (extendBasement β) α (jj.val,r+1)
        rw [twoRowLabel_bottom,twoRowLabel_top (extendBasement β) α jj,extendBasement_apply β ii]
        exact Ne.symm (hcross jj ii hij)
      · subst ir
        subst jr
        let ii : Active μ (r+1) := ⟨i,hum.2⟩
        let jj : Active μ r := ⟨j,hvm.2⟩
        have hij := (attacks_upper_basement r i j).mp ha
        change twoRowLabel (extendBasement β) α (ii.val,r+1) ≠ twoRowLabel (extendBasement β) α (jj.val,r)
        rw [twoRowLabel_top (extendBasement β) α ii,twoRowLabel_bottom,extendBasement_apply β jj]
        exact hcross ii jj hij
      · subst ir
        subst jr
        let ii : Active μ (r+1) := ⟨i,hum.2⟩
        let jj : Active μ (r+1) := ⟨j,hvm.2⟩
        rw [twoRowLabel_top (extendBasement β) α ii,twoRowLabel_top (extendBasement β) α jj]
        intro he
        have hij : i = j := congrArg Subtype.val (hα he)
        exact ha.1 (Prod.ext hij rfl)
    · intro hres u hu hr v hv
      have hum := (mem_diagramFrom_iff μ (r+1) u).mp hu
      have hvr : v.2 = r := by have hh := hitting_rows μ u v hv; omega
      have hvm := (mem_diagramFrom_iff μ r v).mp (hitting_mem_lower_diagram μ r u v hu hv)
      let i : Active μ (r+1) := ⟨u.1,by omega⟩
      let j : Active μ r := ⟨v.1,by omega⟩
      have hue : u = (i.val,r+1) := Prod.ext rfl hr
      have hve : v = (j.val,r) := Prod.ext rfl hvr
      have hv' : (j.val,r) ∈ hittingBoxes μ (i.val,r+1) := by simpa only [hue,hve] using hv
      obtain ⟨hji,hsame⟩ := (hitting_basement_iff μ r j i).mp hv'
      have hc := hhit hres i j hji hsame
      rw [hue,hve,twoRowLabel_top,twoRowLabel_bottom,extendBasement_apply]
      exact hc

end D7MacdonaldCut

namespace D7MacdonaldCut
open OMA.S_arxiv_2610_29950 D7MacdonaldBlocks

noncomputable def ExternalConditions {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) : Prop :=
  Function.Injective β ∧ Function.Injective α ∧
  (∀ (i : Active μ (r+1)) (j : Active μ r),
    i.val < j.val → ¬SameBlock μ r (lowerActive i) j → α i ≠ β j)

def upperPermInv {n : ℕ} {μ : Fin n → ℕ} {r : ℕ} (ρ : UpperPerm μ r) : UpperPerm μ r :=
  ⟨ρ.val.symm,fun i => by
    have h := sameBlock_symm μ r (ρ.property (ρ.val.symm i))
    simpa only [ρ.val.apply_symm_apply] using h⟩

def baselinePermInv {n : ℕ} {μ : Fin n → ℕ} {r : ℕ} (ρ : BaselinePerm μ r) : BaselinePerm μ r :=
  ⟨ρ.val.symm,fun i => by
    have h := sameBlock_symm μ r (ρ.property (ρ.val.symm i))
    simpa only [ρ.val.apply_symm_apply] using h⟩

theorem externalConditions_upper_forward {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (ρ : UpperPerm μ r)
    (h : ExternalConditions μ r β α) : ExternalConditions μ r β (rowAction μ r ρ α) := by
  refine ⟨h.1,h.2.1.comp ρ.val.injective,?_⟩
  intro i j hij hn
  have hr := ρ.property i
  have hn' : ¬SameBlock μ r (lowerActive (ρ.val i)) j := fun hh => hn (sameBlock_trans μ r hr hh)
  have hp : (ρ.val i).val < j.val :=
    (columnBlock_side_right μ r (i:=i.val) (j:=(ρ.val i).val) (u:=j.val)
      (lowerActive i).property j.property hr hn).mp hij
  exact h.2.2 (ρ.val i) j hp hn'

theorem externalConditions_upper_iff {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (ρ : UpperPerm μ r) :
    ExternalConditions μ r β (rowAction μ r ρ α) ↔ ExternalConditions μ r β α := by
  constructor
  · intro h
    have hh := externalConditions_upper_forward μ r β (rowAction μ r ρ α) (upperPermInv ρ) h
    change ExternalConditions μ r β ((rowAction μ r ρ).symm (rowAction μ r ρ α)) at hh
    simpa only [Equiv.symm_apply_apply] using hh
  · exact externalConditions_upper_forward μ r β α ρ

theorem externalConditions_baseline_forward {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (ρ : BaselinePerm μ r)
    (h : ExternalConditions μ r β α) : ExternalConditions μ r (β ∘ ρ.val) α := by
  refine ⟨h.1.comp ρ.val.injective,h.2.1,?_⟩
  intro i j hij hn
  have hr := ρ.property j
  have hn' : ¬SameBlock μ r (lowerActive i) (ρ.val j) := by
    intro hh
    exact hn (sameBlock_trans μ r hh (sameBlock_symm μ r hr))
  have hnot : ¬SameBlock μ r j (lowerActive i) := fun hh => hn (sameBlock_symm μ r hh)
  have hp : i.val < (ρ.val j).val := (sameBlock_side μ r hr (lowerActive i) hnot).mp hij
  exact h.2.2 i (ρ.val j) hp hn'

theorem externalConditions_baseline_iff {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (ρ : BaselinePerm μ r) :
    ExternalConditions μ r (β ∘ ρ.val) α ↔ ExternalConditions μ r β α := by
  constructor
  · intro h
    have hh := externalConditions_baseline_forward μ r (β ∘ ρ.val) α (baselinePermInv ρ) h
    have he : (β ∘ ρ.val) ∘ (baselinePermInv ρ).val = β := by
      funext i
      simp [baselinePermInv,Function.comp_def]
    simpa only [he] using hh
  · exact externalConditions_baseline_forward μ r β α ρ

theorem exteriorArm_column_congr {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (u v k : Fin n) (hu : r ≤ μ u) (hv : r ≤ μ v) (hvk : ColumnBlock μ r v k) (s : ℕ) :
    (v,s) ∈ exteriorArm μ r u ↔ (k,s) ∈ exteriorArm μ r u := by
  classical
  by_cases hm : ColumnBlock μ r u v
  · have hm' := columnBlock_trans μ r hm hvk
    simp only [exteriorArm,Finset.mem_filter,hm,hm',not_true_eq_false,and_false]
  · have hn : ¬ColumnBlock μ r u k := fun hh => hm (columnBlock_trans μ r hh (columnBlock_symm μ r hvk))
    have hnv : ¬ColumnBlock μ r v u := fun hh => hm (columnBlock_symm μ r hh)
    have hl := columnBlock_side_right μ r hv hu hvk hnv
    have hr := columnBlock_side μ r hv hu hvk hnv
    simp only [exteriorArm,Finset.mem_filter,arm_fixed_row_iff,mem_diagramFrom_iff,
      hm,hn,not_false_eq_true,and_true,Prod.fst,Prod.snd]
    rw [hl,hr,hvk.1]

end D7MacdonaldCut

namespace D7MacdonaldCut
open OMA.S_arxiv_2610_29950 D7MacdonaldBlocks
noncomputable local instance d7DecidableProp_5 (p : Prop) : Decidable p := Classical.propDecidable p

theorem arm_cases {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (u : Active μ (r+1)) (v : Box n)
    (hv : v ∈ arm μ (u.val,r+1)) :
    (∃ i : Active μ (r+1),v = (i.val,r+1) ∧ i.val < u.val ∧ μ i.val ≤ μ u.val) ∨
      (∃ i : Active μ r,v = (i.val,r) ∧ u.val < i.val ∧ μ i.val < μ u.val) := by
  have hh := (arm_fixed_row_iff μ r u.val v).mp hv
  have hd := (mem_diagramFrom_iff μ 0 v).mp hh.1
  rcases hh.2 with ⟨hr,hi,hm⟩|⟨hr,hi,hm⟩
  · exact Or.inl ⟨⟨v.1,by omega⟩,Prod.ext rfl hr,hi,hm⟩
  · exact Or.inr ⟨⟨v.1,by omega⟩,Prod.ext rfl hr,hi,hm⟩

theorem arm_cross_not_sameBlock {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (u i : Active μ (r+1)) (j : Active μ r)
    (hi : i.val < u.val) (hj : u.val < j.val) (hm : μ j.val < μ u.val) :
    ¬SameBlock μ r (lowerActive i) j := by
  intro h
  have hheight : μ i.val = μ j.val := h.1
  have hmid : μ u.val = μ i.val ∨ μ u.val < r := h.2 u.val (by
    change min i.val.val j.val.val < u.val.val
    omega) (by
    change u.val.val < max i.val.val j.val.val
    omega)
  have hu := u.property
  rcases hmid with hmid|hmid <;> omega

theorem arm_labels_injective {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (h : ExternalConditions μ r β α)
    (u : Active μ (r+1)) :
    Set.InjOn (twoRowLabel (extendBasement β) α) (arm μ (u.val,r+1) : Set (Box n)) := by
  intro v hv w hw he
  rcases arm_cases μ r u v hv with ⟨i,rfl,hi,him⟩|⟨i,rfl,hi,him⟩ <;>
    rcases arm_cases μ r u w hw with ⟨j,rfl,hj,hjm⟩|⟨j,rfl,hj,hjm⟩
  · have hij : i = j := h.2.1 (by simpa only [twoRowLabel_top] using he)
    exact Prod.ext (congrArg Subtype.val hij) rfl
  · have hn := arm_cross_not_sameBlock μ r u i j hi hj hjm
    have hc := h.2.2 i j (lt_trans hi hj) hn
    exact False.elim (hc (by simpa only [twoRowLabel_top,twoRowLabel_bottom,extendBasement_apply] using he))
  · have hn := arm_cross_not_sameBlock μ r u j i hj hi him
    have hc := h.2.2 j i (lt_trans hj hi) hn
    exact False.elim (hc (by simpa only [twoRowLabel_top,twoRowLabel_bottom,extendBasement_apply] using he.symm))
  · have hij : i = j := h.1 (by simpa only [twoRowLabel_bottom,extendBasement_apply] using he)
    exact Prod.ext (congrArg Subtype.val hij) rfl

theorem exterior_label_ne_top {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (h : ExternalConditions μ r β α)
    (u : Active μ (r+1)) (v : Box n) (hv : v ∈ exteriorArm μ r u.val) :
    twoRowLabel (extendBasement β) α v ≠ α u := by
  have hva : v ∈ arm μ (u.val,r+1) := (Finset.mem_filter.mp hv).1
  rcases arm_cases μ r u v hva with ⟨i,rfl,hi,him⟩|⟨i,rfl,hi,him⟩
  · intro he
    have hie : i = u := h.2.1 (by simpa only [twoRowLabel_top] using he)
    exact (ne_of_lt hi) (congrArg Subtype.val hie)
  · have hn : ¬SameBlock μ r (lowerActive u) i := by
      intro hh
      have he : μ u.val = μ i.val := hh.1
      omega
    have hc := Ne.symm (h.2.2 u i hi hn)
    simpa only [twoRowLabel_bottom,extendBasement_apply] using hc

theorem exterior_label_ne_bottom {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (h : ExternalConditions μ r β α)
    (u : Active μ (r+1)) (v : Box n) (hv : v ∈ exteriorArm μ r u.val) :
    twoRowLabel (extendBasement β) α v ≠ β (lowerActive u) := by
  have hva : v ∈ arm μ (u.val,r+1) := (Finset.mem_filter.mp hv).1
  have hnot : ¬ColumnBlock μ r u.val v.1 := (Finset.mem_filter.mp hv).2
  rcases arm_cases μ r u v hva with ⟨i,rfl,hi,him⟩|⟨i,rfl,hi,him⟩
  · have hn : ¬SameBlock μ r (lowerActive i) (lowerActive u) := by
      intro hh
      exact hnot (sameBlock_symm μ r hh)
    have hc := h.2.2 i (lowerActive u) hi hn
    simpa only [twoRowLabel_top] using hc
  · intro he
    have hie : i = lowerActive u := h.1 (by simpa only [twoRowLabel_bottom,extendBasement_apply] using he)
    exact (ne_of_gt hi) (congrArg Subtype.val hie)

noncomputable def blockExteriorLabels {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (c : Blocks μ r) : Finset (Fin n) :=
  (blockExterior μ r c).image (twoRowLabel (extendBasement β) α)

theorem blockTop_injective {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (α : RowFilling μ r) (ha : Function.Injective α) (c : Blocks μ r) :
    Function.Injective (blockTopLabels μ r α c) := by
  intro i j he
  apply (upperOrder μ r c).injective
  apply Subtype.ext
  exact ha he

theorem lowerActive_injective {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) :
    Function.Injective (lowerActive (μ:=μ) (r:=r)) := by
  intro i j he
  apply Subtype.ext
  exact congrArg (fun x : Active μ r => x.val) he

theorem blockBottom_injective {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (hb : Function.Injective β) (c : Blocks μ r) :
    Function.Injective (blockBottomLabels μ r β c) := by
  intro i j he
  apply (upperOrder μ r c).injective
  apply Subtype.ext
  apply lowerActive_injective μ r
  exact hb he

theorem blockExterior_disjoint_top {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (h : ExternalConditions μ r β α) (c : Blocks μ r) :
    Disjoint (MacdonaldRowTrace.vectorRange (blockTopLabels μ r α c)) (blockExteriorLabels μ r β α c) := by
  apply Finset.disjoint_left.mpr
  intro x hx he
  obtain ⟨i,hi⟩ := (MacdonaldRowTrace.mem_vectorRange (blockTopLabels μ r α c) x).mp hx
  obtain ⟨v,hv,hve⟩ := Finset.mem_image.mp he
  have hv' : v ∈ exteriorArm μ r (upperOrder μ r c i).val.val := by
    rwa [blockExterior_of_mem μ r c (upperOrder μ r c i)] at hv
  exact (exterior_label_ne_top μ r β α h (upperOrder μ r c i).val v hv') (hve.trans hi.symm)

theorem blockExterior_disjoint_bottom {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (h : ExternalConditions μ r β α) (c : Blocks μ r) :
    Disjoint (MacdonaldRowTrace.vectorRange (blockBottomLabels μ r β c)) (blockExteriorLabels μ r β α c) := by
  apply Finset.disjoint_left.mpr
  intro x hx he
  obtain ⟨i,hi⟩ := (MacdonaldRowTrace.mem_vectorRange (blockBottomLabels μ r β c) x).mp hx
  obtain ⟨v,hv,hve⟩ := Finset.mem_image.mp he
  have hv' : v ∈ exteriorArm μ r (upperOrder μ r c i).val.val := by
    rwa [blockExterior_of_mem μ r c (upperOrder μ r c i)] at hv
  exact (exterior_label_ne_bottom μ r β α h (upperOrder μ r c i).val v hv') (hve.trans hi.symm)

theorem block_local_orbit_compression {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (h : ExternalConditions μ r β α) (c : Blocks μ r) :
    (∑ ρ : Equiv.Perm (Fin (Fintype.card (UpperFiber μ r c))),
      MacdonaldRowTrace.matchingTerm (parameter 0 ^ blockLeg μ r c) (parameter 1)
        (blockExteriorLabels μ r β α c) _ ((blockTopLabels μ r α c) ∘ ρ) (blockBottomLabels μ r β c)) =
      ∑ ρ : Equiv.Perm (Fin (Fintype.card (UpperFiber μ r c))),
        if MacdonaldRowTrace.strictCompatible ((blockTopLabels μ r α c) ∘ ρ) (blockBottomLabels μ r β c) then
          MacdonaldRowTrace.restrictedMatchingTerm (parameter 0 ^ blockLeg μ r c) (parameter 1)
            (blockExteriorLabels μ r β α c) _ ((blockTopLabels μ r α c) ∘ ρ) (blockBottomLabels μ r β c) else 0 := by
  classical
  apply MacdonaldRowTrace.local_orbit_compression _ _ (D7MacdonaldParameters.parameter_ne_zero 1)
    (fun k => D7MacdonaldParameters.parameter_denominator_ne_zero (blockLeg μ r c) k (blockLeg_pos μ r c))
  · exact blockTop_injective μ r α h.2.1 c
  · exact List.nodup_ofFn_ofInjective (blockBottom_injective μ r β h.1 c)
  · exact blockExterior_disjoint_top μ r β α h c
  · rw [←MacdonaldRowTrace.vectorRange_eq_ofFn_toFinset]
    exact blockExterior_disjoint_bottom μ r β α h c

end D7MacdonaldCut

namespace MacdonaldRowTrace
variable {K : Type*} [Field K]
noncomputable local instance d7DecidableProp_6 (p : Prop) : Decidable p := Classical.propDecidable p

noncomputable def suffixRange {n m : ℕ} (a : Fin m → Fin n) (i : Fin m) : Finset (Fin n) :=
  (Finset.univ.filter fun j => i ≤ j).image a

noncomputable def suffixVertical {n m : ℕ} (a b : Fin m → Fin n) (i : Fin m) : Finset (Fin n) :=
  (Finset.univ.filter fun j => i ≤ j ∧ a j = b j).image a

theorem suffixRange_cons_zero {n m : ℕ} (x : Fin n) (a : Fin m → Fin n) :
    suffixRange (Fin.cons x a) 0 = vectorRange (Fin.cons x a) := by
  classical
  simp [suffixRange,vectorRange]

theorem suffixRange_cons_succ {n m : ℕ} (x : Fin n) (a : Fin m → Fin n) (i : Fin m) :
    suffixRange (Fin.cons x a) i.succ = suffixRange a i := by
  classical
  have hn : ¬i.succ ≤ (0 : Fin (m+1)) := by intro h; change i.val+1 ≤ 0 at h; omega
  ext y
  simp [suffixRange,Fin.exists_fin_succ,hn]

theorem suffixVertical_cons_zero {n m : ℕ} (x b : Fin n) (a bs : Fin m → Fin n) :
    suffixVertical (Fin.cons x a) (Fin.cons b bs) 0 = verticalLabels (Fin.cons x a) (Fin.cons b bs) := by
  classical
  simp [suffixVertical,verticalLabels]

theorem suffixVertical_cons_succ {n m : ℕ} (x b : Fin n) (a bs : Fin m → Fin n) (i : Fin m) :
    suffixVertical (Fin.cons x a) (Fin.cons b bs) i.succ = suffixVertical a bs i := by
  classical
  have hn : ¬i.succ ≤ (0 : Fin (m+1)) := by intro h; change i.val+1 ≤ 0 at h; omega
  ext y
  simp [suffixVertical,Fin.exists_fin_succ,hn]

theorem verticalLabels_cons_nonvertical {n m : ℕ} (x b : Fin n) (a bs : Fin m → Fin n) (he : x ≠ b) :
    verticalLabels (Fin.cons x a) (Fin.cons b bs) = verticalLabels a bs := by
  classical
  ext y
  simp [verticalLabels,Fin.exists_fin_succ,he]

noncomputable def ordinaryCell {n m : ℕ} (Q t : K) (E : Finset (Fin n)) (a b : Fin m → Fin n) (i : Fin m) : K :=
  if a i = b i then 1 else rowFactor Q t (suffixRange a i) E (a i) (b i)

noncomputable def restrictedCell {n m : ℕ} (Q t : K) (E : Finset (Fin n)) (a b : Fin m → Fin n) (i : Fin m) : K :=
  if a i = b i then 1 else rowFactor Q t (suffixRange a i\suffixVertical a b i) E (a i) (b i)

theorem ordinaryCell_cons_zero {n m : ℕ} (Q t : K) (E : Finset (Fin n))
    (x b : Fin n) (a bs : Fin m → Fin n) :
    ordinaryCell Q t E (Fin.cons x a) (Fin.cons b bs) 0 =
      if x = b then 1 else rowFactor Q t (vectorRange (Fin.cons x a)) E x b := by
  simp only [ordinaryCell,Fin.cons_zero,suffixRange_cons_zero]

theorem ordinaryCell_cons_succ {n m : ℕ} (Q t : K) (E : Finset (Fin n))
    (x b : Fin n) (a bs : Fin m → Fin n) (i : Fin m) :
    ordinaryCell Q t E (Fin.cons x a) (Fin.cons b bs) i.succ = ordinaryCell Q t E a bs i := by
  simp only [ordinaryCell,Fin.cons_succ,suffixRange_cons_succ]

theorem restrictedCell_cons_zero {n m : ℕ} (Q t : K) (E : Finset (Fin n))
    (x b : Fin n) (a bs : Fin m → Fin n) :
    restrictedCell Q t E (Fin.cons x a) (Fin.cons b bs) 0 =
      if x = b then 1 else rowFactor Q t (vectorRange (Fin.cons x a)\verticalLabels a bs) E x b := by
  classical
  by_cases he : x = b
  · simp [restrictedCell,he]
  · simp only [restrictedCell,Fin.cons_zero,suffixRange_cons_zero,suffixVertical_cons_zero,
      verticalLabels_cons_nonvertical x b a bs he,if_neg he]

theorem restrictedCell_cons_succ {n m : ℕ} (Q t : K) (E : Finset (Fin n))
    (x b : Fin n) (a bs : Fin m → Fin n) (i : Fin m) :
    restrictedCell Q t E (Fin.cons x a) (Fin.cons b bs) i.succ = restrictedCell Q t E a bs i := by
  simp only [restrictedCell,Fin.cons_succ,suffixRange_cons_succ,suffixVertical_cons_succ]

noncomputable def ordinaryCompatible {n m : ℕ} (a b : Fin m → Fin n) : Prop :=
  ∀ i j,j < i → a i ≠ b j

theorem ordinaryCompatible_cons {n m : ℕ} (x b : Fin n) (a bs : Fin m → Fin n) :
    ordinaryCompatible (Fin.cons x a) (Fin.cons b bs) ↔ b ∉ vectorRange a ∧ ordinaryCompatible a bs := by
  constructor
  · intro h
    constructor
    · rw [mem_vectorRange]
      rintro ⟨i,hi⟩
      exact h i.succ 0 (by simp) (by simpa using hi)
    · intro i j hij
      exact h i.succ j.succ (by simpa using hij)
  · rintro ⟨hb,h⟩ i
    refine Fin.cases ?_ (fun i' => ?_) i
    · intro j hj
      exact False.elim ((not_lt_of_ge (Fin.zero_le j)) hj)
    · intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · intro _ he
        exact hb ((mem_vectorRange a b).mpr ⟨i',by simpa using he⟩)
      · intro hij
        exact h i' j' (by simpa using hij)

theorem matchingTerm_eq_product {n m : ℕ} (Q t : K) (E : Finset (Fin n)) (a b : Fin m → Fin n) :
    matchingTerm Q t E m a b = if ordinaryCompatible a b then ∏ i : Fin m,ordinaryCell Q t E a b i else 0 := by
  classical
  induction m with
  | zero =>
      have hc : ordinaryCompatible a b := by intro i; exact Fin.elim0 i
      simp [matchingTerm,hc]
  | succ m ih =>
      have ha : a = Fin.cons (a 0) (Fin.tail a) := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      have hb : b = Fin.cons (b 0) (Fin.tail b) := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      rw [ha,hb,matchingTerm,Fin.prod_univ_succ,ordinaryCompatible_cons]
      simp only [Fin.cons_zero,Fin.tail_cons,ordinaryCell_cons_zero,ordinaryCell_cons_succ,ih]
      by_cases hm : b 0 ∈ vectorRange (Fin.tail a) <;>
        by_cases hc : ordinaryCompatible (Fin.tail a) (Fin.tail b) <;> simp [hm,hc]

theorem restrictedMatchingTerm_eq_product {n m : ℕ} (Q t : K) (E : Finset (Fin n)) (a b : Fin m → Fin n) :
    restrictedMatchingTerm Q t E m a b = ∏ i : Fin m,restrictedCell Q t E a b i := by
  induction m with
  | zero => simp [restrictedMatchingTerm]
  | succ m ih =>
      have ha : a = Fin.cons (a 0) (Fin.tail a) := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      have hb : b = Fin.cons (b 0) (Fin.tail b) := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      rw [ha,hb,restrictedMatchingTerm,Fin.prod_univ_succ]
      simp only [Fin.cons_zero,Fin.tail_cons,restrictedCell_cons_zero,restrictedCell_cons_succ,ih]

end MacdonaldRowTrace

namespace D7MacdonaldCut
open OMA.S_arxiv_2610_29950 D7MacdonaldBlocks
noncomputable local instance d7DecidableProp_7 (p : Prop) : Decidable p := Classical.propDecidable p

theorem blockExteriorLabels_upper_subset {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (ρ : UpperPerm μ r) (c : Blocks μ r) :
    blockExteriorLabels μ r β (rowAction μ r ρ α) c ⊆ blockExteriorLabels μ r β α c := by
  classical
  intro x hx
  obtain ⟨v,hv,hvx⟩ := Finset.mem_image.mp hx
  by_cases hn : Nonempty (UpperFiber μ r c)
  · let u := (Classical.choice hn).val
    have hve : v ∈ exteriorArm μ r u.val := by
      rwa [blockExterior_of_mem μ r c (Classical.choice hn)] at hv
    rcases arm_cases μ r u v (Finset.mem_filter.mp hve).1 with ⟨i,rfl,hi,him⟩|⟨i,rfl,hi,him⟩
    · have hr := ρ.property i
      have hv' : ((ρ.val i).val,r+1) ∈ exteriorArm μ r u.val :=
        (exteriorArm_column_congr μ r u.val i.val (ρ.val i).val
          (lowerActive u).property (lowerActive i).property hr (r+1)).mp hve
      apply Finset.mem_image.mpr
      refine ⟨((ρ.val i).val,r+1),?_,?_⟩
      · rwa [blockExterior_of_mem μ r c (Classical.choice hn)]
      · have hh : (rowAction μ r ρ α) i = x := by simpa only [twoRowLabel_top] using hvx
        change α (ρ.val i) = x at hh
        simpa only [twoRowLabel_top] using hh
    · apply Finset.mem_image.mpr
      refine ⟨(i.val,r),?_,?_⟩
      · rwa [blockExterior_of_mem μ r c (Classical.choice hn)]
      · simpa only [twoRowLabel_bottom] using hvx
  · have he : blockExterior μ r c = ∅ := by simp [blockExterior,hn]
    exact False.elim (by simpa only [he,Finset.notMem_empty] using hv)

theorem blockExteriorLabels_upper {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (ρ : UpperPerm μ r) (c : Blocks μ r) :
    blockExteriorLabels μ r β (rowAction μ r ρ α) c = blockExteriorLabels μ r β α c := by
  apply Finset.Subset.antisymm (blockExteriorLabels_upper_subset μ r β α ρ c)
  have hh := blockExteriorLabels_upper_subset μ r β (rowAction μ r ρ α) (upperPermInv ρ) c
  change blockExteriorLabels μ r β ((rowAction μ r ρ).symm (rowAction μ r ρ α)) c ⊆
    blockExteriorLabels μ r β (rowAction μ r ρ α) c at hh
  simpa only [Equiv.symm_apply_apply] using hh

theorem blockExteriorLabels_baseline_subset {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (ρ : BaselinePerm μ r) (c : Blocks μ r) :
    blockExteriorLabels μ r (β ∘ ρ.val) α c ⊆ blockExteriorLabels μ r β α c := by
  classical
  intro x hx
  obtain ⟨v,hv,hvx⟩ := Finset.mem_image.mp hx
  by_cases hn : Nonempty (UpperFiber μ r c)
  · let u := (Classical.choice hn).val
    have hve : v ∈ exteriorArm μ r u.val := by
      rwa [blockExterior_of_mem μ r c (Classical.choice hn)] at hv
    rcases arm_cases μ r u v (Finset.mem_filter.mp hve).1 with ⟨i,rfl,hi,him⟩|⟨i,rfl,hi,him⟩
    · apply Finset.mem_image.mpr
      refine ⟨(i.val,r+1),?_,?_⟩
      · rwa [blockExterior_of_mem μ r c (Classical.choice hn)]
      · simpa only [twoRowLabel_top] using hvx
    · have hr := ρ.property i
      have hv' : ((ρ.val i).val,r) ∈ exteriorArm μ r u.val :=
        (exteriorArm_column_congr μ r u.val i.val (ρ.val i).val
          (lowerActive u).property i.property hr r).mp hve
      apply Finset.mem_image.mpr
      refine ⟨((ρ.val i).val,r),?_,?_⟩
      · rwa [blockExterior_of_mem μ r c (Classical.choice hn)]
      · simpa only [twoRowLabel_bottom,extendBasement_apply,Function.comp_def] using hvx
  · have he : blockExterior μ r c = ∅ := by simp [blockExterior,hn]
    exact False.elim (by simpa only [he,Finset.notMem_empty] using hv)

theorem blockExteriorLabels_baseline {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (ρ : BaselinePerm μ r) (c : Blocks μ r) :
    blockExteriorLabels μ r (β ∘ ρ.val) α c = blockExteriorLabels μ r β α c := by
  apply Finset.Subset.antisymm (blockExteriorLabels_baseline_subset μ r β α ρ c)
  have hh := blockExteriorLabels_baseline_subset μ r (β ∘ ρ.val) α (baselinePermInv ρ) c
  have he : (β ∘ ρ.val) ∘ (baselinePermInv ρ).val = β := by
    funext i
    simp [baselinePermInv,Function.comp_def]
  simpa only [he] using hh

theorem rowMonomial_upper {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (α : RowFilling μ r) (ρ : UpperPerm μ r) : rowMonomial μ r (rowAction μ r ρ α) = rowMonomial μ r α := by
  exact Fintype.prod_equiv ρ.val _ _ (fun _ => rfl)

theorem blockBottom_range_baseline_subset {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (ρ : BaselinePerm μ r) (c : Blocks μ r) :
    MacdonaldRowTrace.vectorRange (blockBottomLabels μ r (β ∘ ρ.val) c) ⊆
      MacdonaldRowTrace.vectorRange (blockBottomLabels μ r β c) := by
  classical
  intro x hx
  obtain ⟨i,hi⟩ := (MacdonaldRowTrace.mem_vectorRange _ x).mp hx
  let u := (upperOrder μ r c i).val
  let j : Active μ (r+1) := ⟨(ρ.val (lowerActive u)).val,by
    have hh : μ u.val = μ (ρ.val (lowerActive u)).val := (ρ.property (lowerActive u)).1
    rw [←hh]
    exact u.property⟩
  have hj : upperClass μ r j = c := by
    have hs : SameBlock μ r (lowerActive u) (lowerActive j) := ρ.property (lowerActive u)
    have he := (upperClass_eq_iff μ r u j).mpr hs
    exact he.symm.trans (upperOrder μ r c i).property
  let v : UpperFiber μ r c := ⟨j,hj⟩
  apply (MacdonaldRowTrace.mem_vectorRange _ x).mpr
  refine ⟨(upperOrder μ r c).symm v,?_⟩
  simp only [blockBottomLabels,Equiv.apply_symm_apply]
  have he : lowerActive j = ρ.val (lowerActive u) := Subtype.ext rfl
  change β (lowerActive j) = x
  rw [he]
  exact hi

theorem blockBottom_range_baseline {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (ρ : BaselinePerm μ r) (c : Blocks μ r) :
    MacdonaldRowTrace.vectorRange (blockBottomLabels μ r (β ∘ ρ.val) c) =
      MacdonaldRowTrace.vectorRange (blockBottomLabels μ r β c) := by
  apply Finset.Subset.antisymm (blockBottom_range_baseline_subset μ r β ρ c)
  have hh := blockBottom_range_baseline_subset μ r (β ∘ ρ.val) (baselinePermInv ρ) c
  have he : (β ∘ ρ.val) ∘ (baselinePermInv ρ).val = β := by
    funext i
    simp [baselinePermInv,Function.comp_def]
  simpa only [he] using hh

end D7MacdonaldCut

namespace MacdonaldRowTrace

theorem strictCompatible_iff_two_directions {n m : ℕ} (a b : Fin m → Fin n) :
    strictCompatible a b ↔ ordinaryCompatible a b ∧ (∀ i j,i < j → a i ≠ b j) := by
  constructor
  · intro h
    exact ⟨fun i j hij => h i j (ne_of_gt hij),fun i j hij => h i j (ne_of_lt hij)⟩
  · rintro ⟨h₀,h₁⟩ i j hij
    rcases lt_or_gt_of_ne hij with hij|hij
    · exact h₁ i j hij
    · exact h₀ i j hij

end MacdonaldRowTrace

namespace D7MacdonaldCut
open OMA.S_arxiv_2610_29950 D7MacdonaldBlocks

theorem upperFiber_sameBlock {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (c : Blocks μ r)
    (i j : UpperFiber μ r c) : SameBlock μ r (lowerActive i.val) (lowerActive j.val) :=
  (upperClass_eq_iff μ r i.val j.val).mp (i.property.trans j.property.symm)

noncomputable def blockConditions {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (res : Bool) : Prop :=
  ∀ c : Blocks μ r,MacdonaldRowTrace.ordinaryCompatible (blockTopLabels μ r α c) (blockBottomLabels μ r β c) ∧
    (res = true → ∀ i j,i < j → blockTopLabels μ r α c i ≠ blockBottomLabels μ r β c j)

theorem rowConditions_iff_blocks {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (res : Bool) :
    rowConditions μ r β α res ↔ ExternalConditions μ r β α ∧ blockConditions μ r β α res := by
  constructor
  · rintro ⟨hβ,hα,hcross,hhit⟩
    refine ⟨⟨hβ,hα,fun i j hij _ => hcross i j hij⟩,?_⟩
    intro c
    constructor
    · intro i j hji
      exact hcross (upperOrder μ r c i).val (lowerActive (upperOrder μ r c j).val)
        ((upperOrder_lt_iff μ r c i j).mpr hji)
    · intro hres i j hij
      exact hhit hres (upperOrder μ r c i).val (lowerActive (upperOrder μ r c j).val)
        ((upperOrder_lt_iff μ r c j i).mpr hij)
        (upperFiber_sameBlock μ r c (upperOrder μ r c j) (upperOrder μ r c i))
  · rintro ⟨hext,hblocks⟩
    refine ⟨hext.1,hext.2.1,?_,?_⟩
    · intro i j hij
      by_cases hs : SameBlock μ r (lowerActive i) j
      · let jU : Active μ (r+1) := ⟨j.val,by
          have hh : μ i.val = μ j.val := hs.1
          rw [←hh]
          exact i.property⟩
        let c := upperClass μ r i
        let fi : UpperFiber μ r c := ⟨i,rfl⟩
        let fj : UpperFiber μ r c := ⟨jU,((upperClass_eq_iff μ r i jU).mpr hs).symm⟩
        let ki := (upperOrder μ r c).symm fi
        let kj := (upperOrder μ r c).symm fj
        have hp : kj < ki := (upperOrder_lt_iff μ r c ki kj).mp (by
          simpa only [ki,kj,Equiv.apply_symm_apply,fi,fj] using hij)
        have hc := (hblocks c).1 ki kj hp
        have hc' : α i ≠ β (lowerActive jU) := by
          simpa only [blockTopLabels,blockBottomLabels,ki,kj,Equiv.apply_symm_apply,fi,fj] using hc
        have he : lowerActive jU = j := Subtype.ext rfl
        simpa only [he] using hc'
      · exact hext.2.2 i j hij hs
    · intro hres i j hji hs
      let jU : Active μ (r+1) := ⟨j.val,by
        have hh : μ j.val = μ i.val := hs.1
        rw [hh]
        exact i.property⟩
      let c := upperClass μ r i
      let fi : UpperFiber μ r c := ⟨i,rfl⟩
      let fj : UpperFiber μ r c := ⟨jU,((upperClass_eq_iff μ r jU i).mpr hs)⟩
      let ki := (upperOrder μ r c).symm fi
      let kj := (upperOrder μ r c).symm fj
      have hp : ki < kj := (upperOrder_lt_iff μ r c kj ki).mp (by
        simpa only [ki,kj,Equiv.apply_symm_apply,fi,fj] using hji)
      have hc := (hblocks c).2 hres ki kj hp
      have hc' : α i ≠ β (lowerActive jU) := by
        simpa only [blockTopLabels,blockBottomLabels,ki,kj,Equiv.apply_symm_apply,fi,fj] using hc
      have he : lowerActive jU = j := Subtype.ext rfl
      simpa only [he] using hc'

theorem rowAllowed_iff_blocks {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (res : Bool) :
    rowAllowed μ r (extendBasement β) α res ↔ ExternalConditions μ r β α ∧ blockConditions μ r β α res :=
  (rowAllowed_iff_conditions μ r β α res).trans (rowConditions_iff_blocks μ r β α res)

end D7MacdonaldCut

namespace D7MacdonaldCut
open OMA.S_arxiv_2610_29950 D7MacdonaldBlocks
noncomputable local instance d7DecidableProp_8 (p : Prop) : Decidable p := Classical.propDecidable p

noncomputable def blockBox {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (c : Blocks μ r) (s : ℕ)
    (i : Fin (Fintype.card (UpperFiber μ r c))) : Box n := ((upperOrder μ r c i).val.val,s)

noncomputable def upperFiberOfSame {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (c : Blocks μ r)
    (i : UpperFiber μ r c) (j : Active μ (r+1))
    (h : SameBlock μ r (lowerActive i.val) (lowerActive j)) : UpperFiber μ r c :=
  ⟨j,((upperClass_eq_iff μ r i.val j).mpr h).symm.trans i.property⟩

theorem arm_eq_exterior_union_left {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (c : Blocks μ r)
    (i : Fin (Fintype.card (UpperFiber μ r c))) :
    arm μ (blockBox μ r c (r+1) i) = exteriorArm μ r (upperOrder μ r c i).val.val ∪
      ((Finset.univ.filter fun j => i < j).image (blockBox μ r c (r+1))) := by
  classical
  let u := (upperOrder μ r c i).val
  ext v
  constructor
  · intro hv
    rcases arm_cases μ r u v hv with ⟨j,rfl,hju,hjm⟩|⟨j,rfl,huj,hjm⟩
    · by_cases hs : ColumnBlock μ r u.val j.val
      · let fj := upperFiberOfSame μ r c (upperOrder μ r c i) j hs
        let k := (upperOrder μ r c).symm fj
        have hk : i < k := (upperOrder_lt_iff μ r c k i).mp (by
          simpa only [k,Equiv.apply_symm_apply,fj,upperFiberOfSame] using hju)
        apply Finset.mem_union.mpr
        right
        exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩,by
          simp only [blockBox,k,Equiv.apply_symm_apply,fj,upperFiberOfSame]⟩
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hv,hs⟩))
    · have hs : ¬ColumnBlock μ r u.val j.val := by
        intro hs
        have hmu : μ u.val = μ j.val := hs.1
        omega
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hv,hs⟩))
  · intro hv
    rcases Finset.mem_union.mp hv with hv|hv
    · exact (Finset.mem_filter.mp hv).1
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
      have hji : i < j := (Finset.mem_filter.mp hj).2
      have hp := (upperOrder_lt_iff μ r c j i).mpr hji
      have hh : μ (upperOrder μ r c j).val.val = μ u.val :=
        (upperFiber_sameBlock μ r c (upperOrder μ r c j) (upperOrder μ r c i)).1
      apply (arm_fixed_row_iff μ r u.val _).mpr
      refine ⟨(mem_diagramFrom_iff μ 0 _).mpr ⟨by omega,(upperOrder μ r c j).val.property⟩,
        Or.inl ⟨rfl,hp,le_of_eq hh⟩⟩

theorem exterior_disjoint_left {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (c : Blocks μ r)
    (i : Fin (Fintype.card (UpperFiber μ r c))) :
    Disjoint (exteriorArm μ r (upperOrder μ r c i).val.val)
      ((Finset.univ.filter fun j => i < j).image (blockBox μ r c (r+1))) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hv he
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
  have hn := (Finset.mem_filter.mp hv).2
  exact hn (upperFiber_sameBlock μ r c (upperOrder μ r c i) (upperOrder μ r c j))

theorem hittingBoxes_eq_left {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (c : Blocks μ r)
    (i : Fin (Fintype.card (UpperFiber μ r c))) :
    hittingBoxes μ (blockBox μ r c (r+1) i) =
      (Finset.univ.filter fun j => i < j).image (blockBox μ r c r) := by
  classical
  let u := (upperOrder μ r c i).val
  ext v
  constructor
  · intro hv
    have hvrow : v.2 = r := by have hh := hitting_rows μ (u.val,r+1) v hv; omega
    have hvm := (mem_diagramFrom_iff μ 0 v).mp (Finset.mem_filter.mp hv).1
    let j : Active μ r := ⟨v.1,by omega⟩
    have hve : v = (j.val,r) := Prod.ext rfl hvrow
    have hhit : (j.val,r) ∈ hittingBoxes μ (u.val,r+1) := by simpa only [hve,blockBox,u] using hv
    obtain ⟨hju,hs⟩ := (hitting_basement_iff μ r j u).mp hhit
    let jU : Active μ (r+1) := ⟨j.val,by
      have hh : μ j.val = μ u.val := hs.1
      rw [hh]
      exact u.property⟩
    let fj := upperFiberOfSame μ r c (upperOrder μ r c i) jU (sameBlock_symm μ r hs)
    let k := (upperOrder μ r c).symm fj
    have hk : i < k := (upperOrder_lt_iff μ r c k i).mp (by
      simpa only [k,Equiv.apply_symm_apply,fj,upperFiberOfSame] using hju)
    apply Finset.mem_image.mpr
    refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩,?_⟩
    rw [hve]
    simp only [blockBox,k,Equiv.apply_symm_apply,fj,upperFiberOfSame] <;> rfl
  · intro hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    apply (hitting_basement_iff μ r (lowerActive (upperOrder μ r c j).val) u).mpr
    exact ⟨(upperOrder_lt_iff μ r c j i).mpr (Finset.mem_filter.mp hj).2,
      upperFiber_sameBlock μ r c (upperOrder μ r c j) (upperOrder μ r c i)⟩

end D7MacdonaldCut

namespace MacdonaldRowTrace
noncomputable local instance d7DecidableProp_9 (p : Prop) : Decidable p := Classical.propDecidable p

theorem suffixRange_erase {n m : ℕ} (a : Fin m → Fin n) (ha : Function.Injective a) (i : Fin m) :
    (suffixRange a i).erase (a i) = (Finset.univ.filter fun j => i < j).image a := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨hxn,hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨j,hj,hje⟩ := Finset.mem_image.mp hx
    have hle : i ≤ j := (Finset.mem_filter.mp hj).2
    have hne : i ≠ j := by intro he; subst j; exact hxn hje.symm
    have hnv : i.val ≠ j.val := fun he => hne (Fin.ext he)
    have hlt : i < j := by omega
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩,hje⟩
  · intro hx
    obtain ⟨j,hj,hje⟩ := Finset.mem_image.mp hx
    have hlt : i < j := (Finset.mem_filter.mp hj).2
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_of_lt hlt⟩,hje⟩⟩
    intro hxe
    exact (ne_of_gt hlt) (ha (hje.trans hxe))

theorem suffixVertical_nonvertical {n m : ℕ} (a b : Fin m → Fin n) (i : Fin m) (hi : a i ≠ b i) :
    suffixVertical a b i = (Finset.univ.filter fun j => i < j ∧ a j = b j).image a := by
  classical
  unfold suffixVertical
  have hs : (Finset.univ.filter fun j => i ≤ j ∧ a j = b j) =
      (Finset.univ.filter fun j => i < j ∧ a j = b j) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hle,heq⟩
      have hne : i ≠ j := by intro he; subst j; exact hi heq
      have hnv : i.val ≠ j.val := fun he => hne (Fin.ext he)
      exact ⟨by omega,heq⟩
    · exact fun h => ⟨le_of_lt h.1,h.2⟩
  rw [hs]

end MacdonaldRowTrace

namespace D7MacdonaldCut
open OMA.S_arxiv_2610_29950 D7MacdonaldBlocks
noncomputable local instance d7DecidableProp_10 (p : Prop) : Decidable p := Classical.propDecidable p

@[simp] theorem above_blockBox {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (c : Blocks μ r)
    (i : Fin (Fintype.card (UpperFiber μ r c))) :
    above (blockBox μ r c r i) = blockBox μ r c (r+1) i := rfl

@[simp] theorem below_blockBox {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (c : Blocks μ r)
    (i : Fin (Fintype.card (UpperFiber μ r c))) :
    below (blockBox μ r c (r+1) i) = blockBox μ r c r i := by simp [below,blockBox]

@[simp] theorem label_blockBox_top {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (c : Blocks μ r)
    (i : Fin (Fintype.card (UpperFiber μ r c))) :
    twoRowLabel (extendBasement β) α (blockBox μ r c (r+1) i) = blockTopLabels μ r α c i :=
  twoRowLabel_top (extendBasement β) α (upperOrder μ r c i).val

@[simp] theorem label_blockBox_bottom {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (c : Blocks μ r)
    (i : Fin (Fintype.card (UpperFiber μ r c))) :
    twoRowLabel (extendBasement β) α (blockBox μ r c r i) = blockBottomLabels μ r β c i := by
  exact (twoRowLabel_bottom (extendBasement β) α (upperOrder μ r c i).val.val).trans
    (extendBasement_apply β (lowerActive (upperOrder μ r c i).val))

theorem coinversion_blockBox {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (c : Blocks μ r)
    (i : Fin (Fintype.card (UpperFiber μ r c))) (v : Box n) :
    labeledCoinversion (twoRowLabel (extendBasement β) α) (blockBox μ r c (r+1) i) v ↔
      MacdonaldRowTrace.cyclic (blockTopLabels μ r α c i) (twoRowLabel (extendBasement β) α v)
        (blockBottomLabels μ r β c i) := by
  simp only [labeledCoinversion,MacdonaldRowTrace.cyclic,label_blockBox_top,below_blockBox,label_blockBox_bottom]

theorem arm_image_labels {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (ha : Function.Injective α) (c : Blocks μ r)
    (i : Fin (Fintype.card (UpperFiber μ r c))) :
    (arm μ (blockBox μ r c (r+1) i)).image (twoRowLabel (extendBasement β) α) =
      blockExteriorLabels μ r β α c ∪
        (MacdonaldRowTrace.suffixRange (blockTopLabels μ r α c) i).erase (blockTopLabels μ r α c i) := by
  classical
  rw [arm_eq_exterior_union_left,Finset.image_union,Finset.image_image,
    MacdonaldRowTrace.suffixRange_erase _ (blockTop_injective μ r α ha c)]
  simp only [Function.comp_def]
  congr 1
  · rw [←blockExterior_of_mem μ r c (upperOrder μ r c i)]
    rfl
  · have he : (fun j => twoRowLabel (extendBasement β) α (blockBox μ r c (r+1) j)) = blockTopLabels μ r α c :=
      funext (label_blockBox_top μ r β α c)
    rw [he]

theorem card_filter_image_labels {I J : Type*} [DecidableEq I] [DecidableEq J]
    (S : Finset I) (f : I → J) (hf : Set.InjOn f (S : Set I)) (p : J → Prop) :
    (S.filter fun x => p (f x)).card = ((S.image f).filter p).card := by
  classical
  rw [Finset.filter_image]
  exact (Finset.card_image_of_injOn (hf.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1))).symm

noncomputable def actualTrivialHits {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (c : Blocks μ r)
    (i : Fin (Fintype.card (UpperFiber μ r c))) : Finset (Box n) :=
  (hittingBoxes μ (blockBox μ r c (r+1) i)).filter fun v =>
    twoRowLabel (extendBasement β) α (above v) = twoRowLabel (extendBasement β) α v

theorem trivialHits_image_labels {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (c : Blocks μ r)
    (i : Fin (Fintype.card (UpperFiber μ r c))) :
    (actualTrivialHits μ r β α c i).image (fun v => twoRowLabel (extendBasement β) α (above v)) =
      (Finset.univ.filter fun j => i < j ∧ blockTopLabels μ r α c j = blockBottomLabels μ r β c j).image
        (blockTopLabels μ r α c) := by
  classical
  unfold actualTrivialHits
  rw [hittingBoxes_eq_left,Finset.filter_image,Finset.image_image]
  simp only [Function.comp_def,above_blockBox,label_blockBox_top,label_blockBox_bottom,Finset.filter_filter] <;> rfl

theorem blockBox_injective {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (c : Blocks μ r) (s : ℕ) :
    Function.Injective (blockBox μ r c s) := by
  intro i j he
  apply (upperOrder μ r c).injective
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun v : Box n => v.1) he

theorem trivialAbove_labels_injective {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (ha : Function.Injective α) (c : Blocks μ r)
    (i : Fin (Fintype.card (UpperFiber μ r c))) :
    Set.InjOn (fun v => twoRowLabel (extendBasement β) α (above v))
      (actualTrivialHits μ r β α c i : Set (Box n)) := by
  intro v hv w hw he
  have hv' := (Finset.mem_filter.mp hv).1
  have hw' := (Finset.mem_filter.mp hw).1
  rw [hittingBoxes_eq_left] at hv' hw'
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv'
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hw'
  have hjk : blockTopLabels μ r α c j = blockTopLabels μ r α c k := by
    simpa only [above_blockBox,label_blockBox_top] using he
  exact congrArg (blockBox μ r c r) (blockTop_injective μ r α ha c hjk)

end D7MacdonaldCut

namespace MacdonaldRowTrace
variable {K : Type*} [Field K]
noncomputable local instance d7DecidableProp_11 (p : Prop) : Decidable p := Classical.propDecidable p

theorem mem_suffixRange_self {n m : ℕ} (a : Fin m → Fin n) (i : Fin m) : a i ∈ suffixRange a i := by
  classical
  exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩,rfl⟩

theorem suffixRange_subset_range {n m : ℕ} (a : Fin m → Fin n) (i : Fin m) : suffixRange a i ⊆ vectorRange a := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  exact (mem_vectorRange a (a j)).mpr ⟨j,rfl⟩

theorem suffixVertical_subset_erase {n m : ℕ} (a b : Fin m → Fin n)
    (ha : Function.Injective a) (i : Fin m) (hi : a i ≠ b i) :
    suffixVertical a b i ⊆ (suffixRange a i).erase (a i) := by
  classical
  intro x hx
  obtain ⟨j,hj,hje⟩ := Finset.mem_image.mp hx
  obtain ⟨hle,heq⟩ := (Finset.mem_filter.mp hj).2
  apply Finset.mem_erase.mpr
  refine ⟨?_,Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hle⟩,hje⟩⟩
  intro hxe
  have hji : j = i := ha (hje.trans hxe)
  subst j
  exact hi heq

theorem deletion_filter_count {n : ℕ} (S E T : Finset (Fin n)) (a b : Fin n)
    (hES : Disjoint E S) (hTS : T ⊆ S.erase a) :
    (((E ∪ S.erase a).filter fun x => cyclic a x b).card - (T.filter fun x => cyclic a x b).card) =
      ((E ∪ (S\T).erase a).filter fun x => cyclic a x b).card := by
  classical
  have hsub : T ⊆ E ∪ S.erase a := fun x hx => Finset.mem_union.mpr (Or.inr (hTS hx))
  have hF : (T.filter fun x => cyclic a x b) ⊆ ((E ∪ S.erase a).filter fun x => cyclic a x b) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
  have hd : ((E ∪ S.erase a).filter fun x => cyclic a x b)\(T.filter fun x => cyclic a x b) =
      ((E ∪ S.erase a)\T).filter (fun x => cyclic a x b) := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_filter]
    tauto
  have hs : (E ∪ S.erase a)\T = E ∪ (S\T).erase a := by
    ext x
    have hn : ¬(x ∈ E ∧ x ∈ T) := by
      rintro ⟨he,ht⟩
      exact Finset.disjoint_left.mp hES he (Finset.mem_of_mem_erase (hTS ht))
    simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_erase]
    tauto
  rw [←Finset.card_sdiff_of_subset hF,hd,hs]

theorem deletion_denominator_count {n : ℕ} (S E T : Finset (Fin n)) (a : Fin n)
    (ha : a ∈ S) (hES : Disjoint E S) (hTS : T ⊆ S.erase a) :
    (E ∪ S.erase a).card+1-T.card = E.card+(S\T).card := by
  classical
  have hE : Disjoint E (S.erase a) := hES.mono_right (Finset.erase_subset _ _)
  have hT : T ⊆ S := hTS.trans (Finset.erase_subset _ _)
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨a,ha⟩
  have hle := Finset.card_le_card hTS
  rw [Finset.card_erase_of_mem ha] at hle
  rw [Finset.card_union_of_disjoint hE,Finset.card_erase_of_mem ha,Finset.card_sdiff_of_subset hT]
  omega

theorem cell_stats_eq_rowFactor {n : ℕ} (Q t : K) (S E T : Finset (Fin n)) (a b : Fin n)
    (ha : a ∈ S) (hES : Disjoint E S) (hTS : T ⊆ S.erase a) :
    (if b < a then Q else 1) *
      t^(((E ∪ S.erase a).filter fun x => cyclic a x b).card - (T.filter fun x => cyclic a x b).card) * (1-t) /
        (1-Q*t^((E ∪ S.erase a).card+1-T.card)) = rowFactor Q t (S\T) E a b := by
  rw [deletion_filter_count S E T a b hES hTS,deletion_denominator_count S E T a ha hES hTS]
  rfl

end MacdonaldRowTrace

namespace MacdonaldRowTrace
variable {K : Type*} [Field K]

noncomputable def modelCell {n m : ℕ} (res : Bool) (Q t : K) (E : Finset (Fin n)) (a b : Fin m → Fin n) (i : Fin m) : K :=
  match res with
  | false => ordinaryCell Q t E a b i
  | true => restrictedCell Q t E a b i

end MacdonaldRowTrace

namespace D7MacdonaldCut
open OMA.S_arxiv_2610_29950 D7MacdonaldBlocks
noncomputable local instance d7DecidableProp_12 (p : Prop) : Decidable p := Classical.propDecidable p

noncomputable def modelTrivialHits {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (c : Blocks μ r)
    (i : Fin (Fintype.card (UpperFiber μ r c))) (res : Bool) : Finset (Box n) :=
  if res then actualTrivialHits μ r β α c i else ∅

theorem boxWeight_eq_modelCell {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (h : ExternalConditions μ r β α) (c : Blocks μ r)
    (i : Fin (Fintype.card (UpperFiber μ r c))) (res : Bool) :
    labeledBoxWeight μ (twoRowLabel (extendBasement β) α) res (blockBox μ r c (r+1) i) =
      MacdonaldRowTrace.modelCell res (parameter 0 ^ blockLeg μ r c) (parameter 1)
        (blockExteriorLabels μ r β α c) (blockTopLabels μ r α c) (blockBottomLabels μ r β c) i := by
  classical
  let L := twoRowLabel (extendBasement β) α
  let a := blockTopLabels μ r α c
  let b := blockBottomLabels μ r β c
  let S := MacdonaldRowTrace.suffixRange a i
  let E := blockExteriorLabels μ r β α c
  let T := if res then MacdonaldRowTrace.suffixVertical a b i else ∅
  let H := modelTrivialHits μ r β α c i res
  let A := arm μ (blockBox μ r c (r+1) i)
  let p (x : Fin n) := MacdonaldRowTrace.cyclic (a i) x (b i)
  have hleg : μ (blockBox μ r c (r+1) i).1-(blockBox μ r c (r+1) i).2+1 = blockLeg μ r c := by
    have hh := blockLeg_of_mem μ r c (upperOrder μ r c i)
    have hi := (upperOrder μ r c i).val.property
    simp only [blockBox]
    omega
  have htop : L (blockBox μ r c (r+1) i) = a i := label_blockBox_top μ r β α c i
  have hbottom : L (below (blockBox μ r c (r+1) i)) = b i := by
    rw [below_blockBox]
    exact label_blockBox_bottom μ r β α c i
  by_cases he : a i = b i
  · have hlabel : L (blockBox μ r c (r+1) i) = L (below (blockBox μ r c (r+1) i)) := by
      simpa only [L,label_blockBox_top,below_blockBox,label_blockBox_bottom] using he
    rw [show labeledBoxWeight μ L res (blockBox μ r c (r+1) i) = 1 from by simp [labeledBoxWeight,hlabel]]
    have he' : blockTopLabels μ r α c i = blockBottomLabels μ r β c i := he
    cases res <;> simp only [MacdonaldRowTrace.modelCell,MacdonaldRowTrace.ordinaryCell,
      MacdonaldRowTrace.restrictedCell,if_pos he']
  · have hα := blockTop_injective μ r α h.2.1 c
    have hAI : Set.InjOn L (A : Set (Box n)) := arm_labels_injective μ r β α h (upperOrder μ r c i).val
    have hImageA : A.image L = E ∪ S.erase (a i) := arm_image_labels μ r β α h.2.1 c i
    have hImageH : H.image (fun v => L (above v)) = T := by
      cases res with
      | false => simp [H,T,modelTrivialHits]
      | true =>
          change (actualTrivialHits μ r β α c i).image (fun v => L (above v)) = MacdonaldRowTrace.suffixVertical a b i
          rw [trivialHits_image_labels,MacdonaldRowTrace.suffixVertical_nonvertical a b i he]
    have hHS : H ⊆ actualTrivialHits μ r β α c i := by cases res <;> simp [H,modelTrivialHits]
    have hHI : Set.InjOn (fun v => L (above v)) (H : Set (Box n)) :=
      (trivialAbove_labels_injective μ r β α h.2.1 c i).mono hHS
    have hcA : A.card = (E ∪ S.erase (a i)).card := by
      rw [←Finset.card_image_of_injOn hAI,hImageA]
    have hcH : H.card = T.card := by
      rw [←Finset.card_image_of_injOn hHI,hImageH]
    have hcoinvA : (A.filter (labeledCoinversion L (blockBox μ r c (r+1) i))).card =
        ((E ∪ S.erase (a i)).filter p).card := by
      have hf : A.filter (labeledCoinversion L (blockBox μ r c (r+1) i)) = A.filter (fun v => p (L v)) := by
        apply Finset.filter_congr
        intro v hv
        exact coinversion_blockBox μ r β α c i v
      rw [hf,card_filter_image_labels A L hAI p,hImageA]
    have hcoinvH : (H.filter fun v => labeledCoinversion L (blockBox μ r c (r+1) i) (above v)).card =
        (T.filter p).card := by
      have hf : (H.filter fun v => labeledCoinversion L (blockBox μ r c (r+1) i) (above v)) =
          H.filter (fun v => p (L (above v))) := by
        apply Finset.filter_congr
        intro v hv
        exact coinversion_blockBox μ r β α c i (above v)
      rw [hf,card_filter_image_labels H (fun v => L (above v)) hHI p,hImageH]
    have hS : a i ∈ S := MacdonaldRowTrace.mem_suffixRange_self a i
    have hES : Disjoint E S := (blockExterior_disjoint_top μ r β α h c).symm.mono_right
      (MacdonaldRowTrace.suffixRange_subset_range a i)
    have hTS : T ⊆ S.erase (a i) := by
      cases res with
      | false => simp [T]
      | true => exact MacdonaldRowTrace.suffixVertical_subset_erase a b hα i he
    have hmodel : (if res then
        (hittingBoxes μ (blockBox μ r c (r+1) i)).filter (fun v => L (above v) = L v) else ∅) = H := rfl
    have hcell : MacdonaldRowTrace.modelCell res (parameter 0 ^ blockLeg μ r c) (parameter 1) E a b i =
        MacdonaldRowTrace.rowFactor (parameter 0 ^ blockLeg μ r c) (parameter 1) (S\T) E (a i) (b i) := by
      cases res <;> simp [MacdonaldRowTrace.modelCell,MacdonaldRowTrace.ordinaryCell,
        MacdonaldRowTrace.restrictedCell,he,T,S]
    rw [hcell]
    rw [←MacdonaldRowTrace.cell_stats_eq_rowFactor (parameter 0 ^ blockLeg μ r c) (parameter 1)
      S E T (a i) (b i) hS hES hTS]
    change labeledBoxWeight μ L res (blockBox μ r c (r+1) i) = _
    unfold labeledBoxWeight
    dsimp only
    rw [htop,hbottom,hleg,if_neg he,hmodel,hcoinvA,hcoinvH,hcA,hcH]
    have hd : parameter 0 ^ (if b i < a i then blockLeg μ r c else 0) =
        if b i < a i then parameter 0 ^ blockLeg μ r c else 1 := by split_ifs <;> simp
    rw [hd]

end D7MacdonaldCut

namespace MacdonaldRowTrace
variable {K : Type*} [Field K]
noncomputable local instance d7DecidableProp_13 (p : Prop) : Decidable p := Classical.propDecidable p

noncomputable def localCellCondition {n m : ℕ} (res : Bool) (a b : Fin m → Fin n) : Prop :=
  ordinaryCompatible a b ∧ (res = true → ∀ i j,i < j → a i ≠ b j)

noncomputable def localTerm {n m : ℕ} (res : Bool) (Q t : K) (E : Finset (Fin n)) (a b : Fin m → Fin n) : K :=
  match res with
  | false => matchingTerm Q t E m a b
  | true => if strictCompatible a b then restrictedMatchingTerm Q t E m a b else 0

theorem localTerm_eq_product {n m : ℕ} (res : Bool) (Q t : K) (E : Finset (Fin n)) (a b : Fin m → Fin n) :
    localTerm res Q t E a b =
      if localCellCondition res a b then ∏ i : Fin m,modelCell res Q t E a b i else 0 := by
  cases res <;> simp [localTerm,localCellCondition,modelCell,matchingTerm_eq_product,
    restrictedMatchingTerm_eq_product,strictCompatible_iff_two_directions]

end MacdonaldRowTrace

namespace D7MacdonaldCut
open OMA.S_arxiv_2610_29950 D7MacdonaldBlocks
noncomputable local instance d7DecidableProp_14 (p : Prop) : Decidable p := Classical.propDecidable p

theorem prod_upper_fiber {n : ℕ} {M : Type*} [CommMonoid M] (μ : Fin n → ℕ) (r : ℕ)
    (f : Active μ (r+1) → M) :
    (∏ i : Active μ (r+1),f i) =
      ∏ c : Blocks μ r,∏ i : Fin (Fintype.card (UpperFiber μ r c)),f (upperOrder μ r c i).val := by
  classical
  calc
    _ = ∏ x : (Σ c : Blocks μ r,UpperFiber μ r c),f x.2.val :=
      (Fintype.prod_equiv (Equiv.sigmaFiberEquiv (upperClass μ r)) _ _ (fun _ => rfl)).symm
    _ = ∏ c : Blocks μ r,∏ j : UpperFiber μ r c,f j.val := by rw [Fintype.prod_sigma]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro c _
      exact (Fintype.prod_equiv (upperOrder μ r c) _ _ (fun _ => rfl)).symm

noncomputable def blockTerm {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (res : Bool) (c : Blocks μ r) : Weights :=
  MacdonaldRowTrace.localTerm res (parameter 0 ^ blockLeg μ r c) (parameter 1)
    (blockExteriorLabels μ r β α c) (blockTopLabels μ r α c) (blockBottomLabels μ r β c)

theorem rowKernel_factor {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (h : ExternalConditions μ r β α) (res : Bool) :
    rowKernel μ r β α res = MvPolynomial.C (∏ c : Blocks μ r,blockTerm μ r β α res c) * rowMonomial μ r α := by
  classical
  have hp : (∏ j : Active μ (r+1),labeledBoxWeight μ (twoRowLabel (extendBasement β) α) res (j.val,r+1)) =
      ∏ c : Blocks μ r,∏ i : Fin (Fintype.card (UpperFiber μ r c)),
        MacdonaldRowTrace.modelCell res (parameter 0 ^ blockLeg μ r c) (parameter 1)
          (blockExteriorLabels μ r β α c) (blockTopLabels μ r α c) (blockBottomLabels μ r β c) i := by
    rw [prod_upper_fiber μ r]
    apply Finset.prod_congr rfl
    intro c _
    apply Finset.prod_congr rfl
    intro i _
    exact boxWeight_eq_modelCell μ r β α h c i res
  by_cases hb : blockConditions μ r β α res
  · have hrow := (rowAllowed_iff_blocks μ r β α res).mpr ⟨h,hb⟩
    have ht (c : Blocks μ r) : blockTerm μ r β α res c =
        ∏ i : Fin (Fintype.card (UpperFiber μ r c)),
          MacdonaldRowTrace.modelCell res (parameter 0 ^ blockLeg μ r c) (parameter 1)
            (blockExteriorLabels μ r β α c) (blockTopLabels μ r α c) (blockBottomLabels μ r β c) i := by
      have hc : MacdonaldRowTrace.localCellCondition res (blockTopLabels μ r α c) (blockBottomLabels μ r β c) := hb c
      rw [blockTerm,MacdonaldRowTrace.localTerm_eq_product,if_pos hc]
    simp only [rowKernel,if_pos hrow,rowWeight]
    rw [hp]
    simp_rw [ht]
  · have hrow : ¬rowAllowed μ r (extendBasement β) α res := fun hh => hb ((rowAllowed_iff_blocks μ r β α res).mp hh).2
    have hbn : ¬∀ c : Blocks μ r,MacdonaldRowTrace.localCellCondition res
        (blockTopLabels μ r α c) (blockBottomLabels μ r β c) := hb
    obtain ⟨c,hc⟩ := not_forall.mp hbn
    have hz : blockTerm μ r β α res c = 0 := by
      rw [blockTerm,MacdonaldRowTrace.localTerm_eq_product,if_neg hc]
    have hpz : (∏ c : Blocks μ r,blockTerm μ r β α res c) = 0 := Finset.prod_eq_zero (Finset.mem_univ c) hz
    simp [rowKernel,hrow,hpz]

theorem rowKernel_zero_of_not_external {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (h : ¬ExternalConditions μ r β α) (res : Bool) :
    rowKernel μ r β α res = 0 := by
  have hh : ¬rowAllowed μ r (extendBasement β) α res := fun hr => h ((rowAllowed_iff_blocks μ r β α res).mp hr).1
  simp [rowKernel,hh]

noncomputable def positionPermEquiv {n : ℕ} (μ : Fin n → ℕ) (r : ℕ) (c : Blocks μ r) :
    Equiv.Perm (UpperFiber μ r c) ≃ Equiv.Perm (Fin (Fintype.card (UpperFiber μ r c))) :=
  Equiv.permCongr (upperOrder μ r c).symm

theorem blockTopLabels_upper {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (α : RowFilling μ r) (ρ : UpperPerm μ r) (c : Blocks μ r) :
    blockTopLabels μ r (rowAction μ r ρ α) c =
      (blockTopLabels μ r α c) ∘ (positionPermEquiv μ r c ((upperPermFibers μ r ρ) c)) := by
  funext i
  change α (ρ.val (upperOrder μ r c i).val) =
    α ((upperOrder μ r c ((upperOrder μ r c).symm (((upperPermFibers μ r ρ) c) (upperOrder μ r c i)))).val)
  rw [Equiv.apply_symm_apply]
  rfl

noncomputable def blockAverage {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (res : Bool) (c : Blocks μ r) : Weights :=
  ∑ ρ : Equiv.Perm (Fin (Fintype.card (UpperFiber μ r c))),
    MacdonaldRowTrace.localTerm res (parameter 0 ^ blockLeg μ r c) (parameter 1)
      (blockExteriorLabels μ r β α c) ((blockTopLabels μ r α c) ∘ ρ) (blockBottomLabels μ r β c)

theorem rowOrbit_formula {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (h : ExternalConditions μ r β α) (res : Bool) :
    (∑ ρ : UpperPerm μ r,rowKernel μ r β (rowAction μ r ρ α) res) =
      MvPolynomial.C (∏ c : Blocks μ r,blockAverage μ r β α res c) * rowMonomial μ r α := by
  classical
  let F (c : Blocks μ r) (π : Equiv.Perm (UpperFiber μ r c)) : Weights :=
    MacdonaldRowTrace.localTerm res (parameter 0 ^ blockLeg μ r c) (parameter 1)
      (blockExteriorLabels μ r β α c) ((blockTopLabels μ r α c) ∘ (positionPermEquiv μ r c π))
        (blockBottomLabels μ r β c)
  have hpoint (ρ : UpperPerm μ r) : rowKernel μ r β (rowAction μ r ρ α) res =
      MvPolynomial.C (∏ c : Blocks μ r,F c ((upperPermFibers μ r ρ) c)) * rowMonomial μ r α := by
    rw [rowKernel_factor μ r β (rowAction μ r ρ α) (externalConditions_upper_forward μ r β α ρ h) res,
      rowMonomial_upper]
    apply congrArg (fun v : Weights => MvPolynomial.C v * rowMonomial μ r α)
    apply Finset.prod_congr rfl
    intro c _
    dsimp only [blockTerm,F]
    rw [blockExteriorLabels_upper,blockTopLabels_upper]
  simp_rw [hpoint]
  rw [←Finset.sum_mul,←map_sum,sum_prod_upperPerm]
  apply congrArg (fun v : Weights => MvPolynomial.C v * rowMonomial μ r α)
  apply Finset.prod_congr rfl
  intro c _
  exact Fintype.sum_equiv (positionPermEquiv μ r c) _ _ (fun _ => rfl)

theorem rowOrbit_zero {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (h : ¬ExternalConditions μ r β α) (res : Bool) :
    (∑ ρ : UpperPerm μ r,rowKernel μ r β (rowAction μ r ρ α) res) = 0 := by
  apply Finset.sum_eq_zero
  intro ρ _
  apply rowKernel_zero_of_not_external μ r β (rowAction μ r ρ α) _ res
  intro he
  exact h ((externalConditions_upper_iff μ r β α ρ).mp he)

theorem rowOrbit_compression {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) :
    (∑ ρ : UpperPerm μ r,rowKernel μ r β (rowAction μ r ρ α) false) =
      ∑ ρ : UpperPerm μ r,rowKernel μ r β (rowAction μ r ρ α) true := by
  classical
  by_cases h : ExternalConditions μ r β α
  · rw [rowOrbit_formula μ r β α h false,rowOrbit_formula μ r β α h true]
    apply congrArg (fun v : Weights => MvPolynomial.C v * rowMonomial μ r α)
    apply Finset.prod_congr rfl
    intro c _
    exact block_local_orbit_compression μ r β α h c
  · rw [rowOrbit_zero μ r β α h false,rowOrbit_zero μ r β α h true]

end D7MacdonaldCut

namespace D7MacdonaldCut
open OMA.S_arxiv_2610_29950 D7MacdonaldBlocks
noncomputable local instance d7DecidableProp_15 (p : Prop) : Decidable p := Classical.propDecidable p

theorem blockAverage_baseline {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (α : RowFilling μ r) (h : ExternalConditions μ r β α)
    (σ : BaselinePerm μ r) (c : Blocks μ r) :
    blockAverage μ r (β ∘ σ.val) α false c = blockAverage μ r β α false c := by
  classical
  let a := blockTopLabels μ r α c
  let b₀ := blockBottomLabels μ r β c
  let b₁ := blockBottomLabels μ r (β ∘ σ.val) c
  let E₀ := blockExteriorLabels μ r β α c
  let E₁ := blockExteriorLabels μ r (β ∘ σ.val) α c
  let Q := parameter 0 ^ blockLeg μ r c
  let t := parameter 1
  have ha : Function.Injective a := blockTop_injective μ r α h.2.1 c
  have hb₀ : Function.Injective b₀ := blockBottom_injective μ r β h.1 c
  have hb₁ : Function.Injective b₁ := blockBottom_injective μ r (β ∘ σ.val) (h.1.comp σ.val.injective) c
  have hE : E₁ = E₀ := blockExteriorLabels_baseline μ r β α σ c
  have hB : (List.ofFn b₁).toFinset = (List.ofFn b₀).toFinset := by
    rw [←MacdonaldRowTrace.vectorRange_eq_ofFn_toFinset b₁,←MacdonaldRowTrace.vectorRange_eq_ofFn_toFinset b₀]
    exact blockBottom_range_baseline μ r β σ c
  have hcard : (MacdonaldRowTrace.vectorRange a).card = (List.ofFn b₁).length := by
    rw [MacdonaldRowTrace.vectorRange,Finset.card_image_of_injective _ ha,Finset.card_univ,Fintype.card_fin,List.length_ofFn]
  have hAE : Disjoint (MacdonaldRowTrace.vectorRange a) E₀ := blockExterior_disjoint_top μ r β α h c
  have hLE : Disjoint (List.ofFn b₁).toFinset E₀ := by
    rw [←MacdonaldRowTrace.vectorRange_eq_ofFn_toFinset b₁,←hE]
    exact blockExterior_disjoint_bottom μ r (β ∘ σ.val) α
      (externalConditions_baseline_forward μ r β α σ h) c
  change (∑ ρ : Equiv.Perm (Fin (Fintype.card (UpperFiber μ r c))),
      MacdonaldRowTrace.matchingTerm Q t E₁ _ (a ∘ ρ) b₁) =
    ∑ ρ : Equiv.Perm (Fin (Fintype.card (UpperFiber μ r c))),
      MacdonaldRowTrace.matchingTerm Q t E₀ _ (a ∘ ρ) b₀
  rw [MacdonaldRowTrace.sum_perm_matchingTerm Q t E₁ a b₁ ha,
    MacdonaldRowTrace.sum_perm_matchingTerm Q t E₀ a b₀ ha,hE]
  exact MacdonaldRowTrace.queueKernel_order_invariant Q t (D7MacdonaldParameters.parameter_ne_zero 1)
    (fun k => D7MacdonaldParameters.parameter_denominator_ne_zero (blockLeg μ r c) k (blockLeg_pos μ r c))
    E₀ (MacdonaldRowTrace.vectorRange a) (List.ofFn b₁) (List.ofFn b₀)
    (List.nodup_ofFn_ofInjective hb₁) (List.nodup_ofFn_ofInjective hb₀) hcard hB hAE hLE

theorem rowOrbit_baseline {n : ℕ} (μ : Fin n → ℕ) (r : ℕ)
    (β : Active μ r → Fin n) (σ : BaselinePerm μ r) (α : RowFilling μ r) :
    (∑ ρ : UpperPerm μ r,rowKernel μ r (β ∘ σ.val) (rowAction μ r ρ α) false) =
      ∑ ρ : UpperPerm μ r,rowKernel μ r β (rowAction μ r ρ α) false := by
  classical
  by_cases h : ExternalConditions μ r β α
  · rw [rowOrbit_formula μ r (β ∘ σ.val) α (externalConditions_baseline_forward μ r β α σ h) false,
      rowOrbit_formula μ r β α h false]
    apply congrArg (fun v : Weights => MvPolynomial.C v * rowMonomial μ r α)
    apply Finset.prod_congr rfl
    intro c _
    exact blockAverage_baseline μ r β α h σ c
  · have hn : ¬ExternalConditions μ r (β ∘ σ.val) α := fun he =>
        h ((externalConditions_baseline_iff μ r β α σ).mp he)
    rw [rowOrbit_zero μ r (β ∘ σ.val) α hn false,rowOrbit_zero μ r β α h false]

theorem whole_root {n : ℕ} (μ : Fin n → ℕ) : fillingSum μ false = fillingSum μ true := by
  apply fillingSum_eq_of_row_averages μ
  · exact rowOrbit_compression μ
  · exact rowOrbit_baseline μ

end D7MacdonaldCut

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_29950.main := by
  intro n μ
  exact D7MacdonaldCut.whole_root μ

