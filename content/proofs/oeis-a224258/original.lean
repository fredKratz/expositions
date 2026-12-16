import OMAStatements.S_oeis_a224258
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Vector.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
A224258: exact enumeration of n-by-four ternary arrays with unimodal rows,
diagonals and antidiagonals and nondecreasing columns.

Three rows of history suffice for the two diagonal orientations. An exact
matrix/list equivalence, including global column monotonicity, identifies
canonical finite-set cardinalities with paths in a closed 3691-state table.
Kernel checks certify every transition and thirteen count vectors, stored
using 23 distinct state profiles. A ninth finite difference vanishes from
suffix length three; linear induction and the initial values prove every
part of the polynomial, generating-function and recurrence conjunction.

Source: https://oeis.org/A224258
Array definition: R. H. Hardin (2013).
Generating-function and recurrence conjectures: Colin Barker (2018).
Canonical matrix statement: PR36247.
Infrastructure is adapted from our independent A224041, A224042 and
A224160 proofs; all predicates, finite data and formulas are checked anew.
-/

namespace A224258Proof
open OMA.S_oeis_a224258
abbrev Col := Fin 4 → Fin 3

def adjacent (u v : Col) : Prop := ∀ i : Fin 4, u i ≤ v i
instance (u v : Col) : Decidable (adjacent u v) :=
  inferInstanceAs (Decidable (∀ i : Fin 4, u i ≤ v i))

structure State where
  history : List Col

def columnValues (c : Col) : List ℕ := List.ofFn fun i => (c i).val

theorem columnValues_injective : Function.Injective columnValues := by
  intro c d h
  have hf := List.ofFn_injective h
  funext i
  exact Fin.ext (congrFun hf i)

theorem state_eq_iff (s t : State) : s = t ↔
    s.history.map columnValues = t.history.map columnValues := by
  constructor
  · rintro rfl; rfl
  · intro hh
    have hh' : s.history = t.history :=
      (List.map_injective_iff.mpr columnValues_injective) hh
    cases s
    cases t
    cases hh'
    rfl

instance instDecidableEqState : DecidableEq State := fun s t =>
  decidable_of_iff _ (state_eq_iff s t).symm

def start : State := ⟨[]⟩

def headOK (s : State) (c : Col) : Prop :=
  match s.history with
  | [] => True
  | d :: _ => adjacent c d
instance instDecidableHeadOK : (s : State) → (c : Col) → Decidable (headOK s c)
  | ⟨[]⟩, _ => inferInstanceAs (Decidable True)
  | ⟨d :: _⟩, c => inferInstanceAs (Decidable (adjacent c d))

def zeroCol : Col := fun _ => 0

def valleyOK (l : List Col) : Prop :=
  ∀ i1 i2 i3 : Fin 4, i1 < i2 → i2 < i3 → i3.val - i1.val < l.length →
    ¬ ((l.getD (i3.val - i2.val) zeroCol) i2 <
          (l.getD (i3.val - i1.val) zeroCol) i1 ∧
       (l.getD (i3.val - i2.val) zeroCol) i2 < (l.getD 0 zeroCol) i3)

def triples : List (Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]

theorem mem_triples (i1 i2 i3 : Fin 4) :
    (i1,i2,i3) ∈ triples ↔ i1 < i2 ∧ i2 < i3 := by
  have h : ∀ i1 i2 i3 : Fin 4, (i1,i2,i3) ∈ triples ↔ i1 < i2 ∧ i2 < i3 := by
    decide +kernel
  exact h i1 i2 i3

def tripleOK (l : List Col) (t : Fin 4 × Fin 4 × Fin 4) : Prop :=
  t.2.2.val - t.1.val < l.length →
    ¬ ((l.getD (t.2.2.val - t.2.1.val) zeroCol) t.2.1 <
          (l.getD (t.2.2.val - t.1.val) zeroCol) t.1 ∧
       (l.getD (t.2.2.val - t.2.1.val) zeroCol) t.2.1 <
          (l.getD 0 zeroCol) t.2.2)
instance (l : List Col) (t : Fin 4 × Fin 4 × Fin 4) : Decidable (tripleOK l t) := by
  unfold tripleOK; infer_instance

def valleyCheck (l : List Col) : Bool := triples.all fun t => decide (tripleOK l t)

theorem valleyCheck_iff (l : List Col) : valleyCheck l = true ↔ valleyOK l := by
  simp only [valleyCheck, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h i1 i2 i3 h12 h23 hlen
    exact h (i1,i2,i3) ((mem_triples i1 i2 i3).mpr ⟨h12,h23⟩) hlen
  · intro h t ht
    rcases t with ⟨i1,i2,i3⟩
    have hh := (mem_triples i1 i2 i3).mp ht
    exact h i1 i2 i3 hh.1 hh.2

def rowOK (c : Col) : Prop :=
  ∀ i1 i2 i3 : Fin 4, i1 < i2 → i2 < i3 →
    ¬ (c i2 < c i1 ∧ c i2 < c i3)
def rowCheck (c : Col) : Bool := triples.all fun t =>
  decide (¬ (c t.2.1 < c t.1 ∧ c t.2.1 < c t.2.2))
theorem rowCheck_iff (c : Col) : rowCheck c = true ↔ rowOK c := by
  simp only [rowCheck, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h i1 i2 i3 h12 h23
    exact h (i1,i2,i3) ((mem_triples i1 i2 i3).mpr ⟨h12,h23⟩)
  · intro h t ht
    rcases t with ⟨i1,i2,i3⟩
    have hh := (mem_triples i1 i2 i3).mp ht
    exact h i1 i2 i3 hh.1 hh.2

def diagOK (l : List Col) : Prop :=
  ∀ i1 i2 i3 : Fin 4, i1 < i2 → i2 < i3 → i3.val - i1.val < l.length →
    ¬ ((l.getD (i2.val - i1.val) zeroCol) i2 < (l.getD 0 zeroCol) i1 ∧
       (l.getD (i2.val - i1.val) zeroCol) i2 < (l.getD (i3.val - i1.val) zeroCol) i3)
def diagTripleOK (l : List Col) (t : Fin 4 × Fin 4 × Fin 4) : Prop :=
  t.2.2.val - t.1.val < l.length →
    ¬ ((l.getD (t.2.1.val - t.1.val) zeroCol) t.2.1 < (l.getD 0 zeroCol) t.1 ∧
       (l.getD (t.2.1.val - t.1.val) zeroCol) t.2.1 <
         (l.getD (t.2.2.val - t.1.val) zeroCol) t.2.2)
instance (l : List Col) (t : Fin 4 × Fin 4 × Fin 4) : Decidable (diagTripleOK l t) := by
  unfold diagTripleOK; infer_instance
def diagCheck (l : List Col) : Bool := triples.all fun t => decide (diagTripleOK l t)
theorem diagCheck_iff (l : List Col) : diagCheck l = true ↔ diagOK l := by
  simp only [diagCheck, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h i1 i2 i3 h12 h23 hlen
    exact h (i1,i2,i3) ((mem_triples i1 i2 i3).mpr ⟨h12,h23⟩) hlen
  · intro h t ht
    rcases t with ⟨i1,i2,i3⟩
    have hh := (mem_triples i1 i2 i3).mp ht
    exact h i1 i2 i3 hh.1 hh.2

def localOK (s : State) (c : Col) : Prop :=
  rowCheck c = true ∧ headOK s c ∧ diagCheck (c :: s.history) = true ∧
    valleyCheck (c :: s.history) = true
instance (s : State) (c : Col) : Decidable (localOK s c) := inferInstanceAs
  (Decidable (rowCheck c = true ∧ headOK s c ∧ diagCheck (c :: s.history) = true ∧
    valleyCheck (c :: s.history) = true))

def nextState (s : State) (c : Col) : State := ⟨(c :: s.history).take 3⟩
def step (s : State) (c : Col) : Option State :=
  if localOK s c then some (nextState s c) else none

def decode (c : Fin 81) (i : Fin 4) : Fin 3 :=
  ⟨c.val / 3 ^ (3 - i.val) % 3, Nat.mod_lt _ (by decide)⟩
def allCols : List Col := List.ofFn decode
theorem decode_injective : Function.Injective decode := by decide +kernel
noncomputable def colEquiv : Fin 81 ≃ Col :=
  Equiv.ofBijective decode
    ((Fintype.bijective_iff_injective_and_card decode).mpr
      ⟨decode_injective, by simp⟩)
theorem sum_allCols (f : Col → ℕ) :
    (allCols.map f).sum = ∑ c : Col, f c := by
  rw [allCols, List.map_ofFn, List.sum_ofFn]
  exact colEquiv.sum_comp f

def successors (s : State) : List State := allCols.filterMap (step s)
end A224258Proof

namespace A224258Proof
open OMA.S_oeis_a224258

def arrayOf (l : List Col) : Fin l.length → Fin 4 → Fin 3 := fun j i => l.get j i

def GoodList (l : List Col) : Prop := RowsUnimodal (arrayOf l) ∧
  ColumnsNondecreasing (arrayOf l) ∧ DiagonalsUnimodal (arrayOf l) ∧
  AntidiagonalsUnimodal (arrayOf l)

def DiagAll (l : List Col) : Prop :=
  ∀ i₁ i₂ i₃ : Fin 4, ∀ j₁ j₂ j₃ : ℕ,
    j₁ < l.length → j₂ < l.length → j₃ < l.length → i₁ < i₂ → i₂ < i₃ →
    i₁.val + j₂ = i₂.val + j₁ → i₂.val + j₃ = i₃.val + j₂ →
    ¬ ((l.getD j₂ zeroCol) i₂ < (l.getD j₁ zeroCol) i₁ ∧
      (l.getD j₂ zeroCol) i₂ < (l.getD j₃ zeroCol) i₃)

def AntiAll (l : List Col) : Prop :=
  ∀ i₁ i₂ i₃ : Fin 4, ∀ j₁ j₂ j₃ : ℕ,
    j₁ < l.length → j₂ < l.length → j₃ < l.length → i₁ < i₂ → i₂ < i₃ →
    i₁.val + j₁ = i₂.val + j₂ → i₂.val + j₂ = i₃.val + j₃ →
    ¬ ((l.getD j₂ zeroCol) i₂ < (l.getD j₁ zeroCol) i₁ ∧
      (l.getD j₂ zeroCol) i₂ < (l.getD j₃ zeroCol) i₃)

def Spec (l : List Col) : Prop :=
  (∀ c ∈ l, rowOK c) ∧ l.IsChain adjacent ∧ DiagAll l ∧ AntiAll l

end A224258Proof

namespace A224258Proof
open OMA.S_oeis_a224258

theorem goodList_iff_spec (l : List Col) : GoodList l ↔ Spec l := by
  let : Trans adjacent adjacent adjacent := ⟨by
    intro a b c hab hbc i
    exact le_trans (hab i) (hbc i)⟩
  constructor
  · rintro ⟨hr, hc, hd, ha⟩
    refine ⟨?_, List.isChain_iff_getElem.mpr ?_, ?_, ?_⟩
    · intro c hm
      rcases List.mem_iff_get.mp hm with ⟨j, rfl⟩
      exact hr j
    · intro j hj i
      exact hc ⟨j, by omega⟩ ⟨j + 1, hj⟩ i (by simp)
    · intro i₁ i₂ i₃ j₁ j₂ j₃ hj₁ hj₂ hj₃ hi₁ hi₂ he₁ he₂
      rw [List.getD_eq_getElem l zeroCol hj₁,
        List.getD_eq_getElem l zeroCol hj₂, List.getD_eq_getElem l zeroCol hj₃]
      exact hd ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ ⟨j₃, hj₃⟩ i₁ i₂ i₃
        (by simp only [Fin.mk_lt_mk]; omega) (by simp only [Fin.mk_lt_mk]; omega) he₁ he₂
    · intro i₁ i₂ i₃ j₁ j₂ j₃ hj₁ hj₂ hj₃ hi₁ hi₂ he₁ he₂
      rw [List.getD_eq_getElem l zeroCol hj₁,
        List.getD_eq_getElem l zeroCol hj₂, List.getD_eq_getElem l zeroCol hj₃]
      have hh := ha ⟨j₃, hj₃⟩ ⟨j₂, hj₂⟩ ⟨j₁, hj₁⟩ i₃ i₂ i₁
        (by simp only [Fin.mk_lt_mk]; omega) (by simp only [Fin.mk_lt_mk]; omega)
        (by simp only; omega) (by simp only; omega)
      exact fun h => hh ⟨h.2, h.1⟩
  · rintro ⟨hr, hc, hd, ha⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      exact hr (l.get j) (List.get_mem l j)
    · intro j₁ j₂ i hle
      obtain rfl | hlt := Fin.eq_or_lt_of_le hle
      · exact le_rfl
      · exact ((List.isChain_iff_pairwise.mp hc).rel_get_of_lt hlt) i
    · intro j₁ j₂ j₃ i₁ i₂ i₃ hj₁ hj₂ he₁ he₂
      have hh := hd i₁ i₂ i₃ j₁.val j₂.val j₃.val j₁.isLt j₂.isLt j₃.isLt
        (by omega) (by omega) he₁ he₂
      rw [List.getD_eq_getElem l zeroCol j₁.isLt,
        List.getD_eq_getElem l zeroCol j₂.isLt, List.getD_eq_getElem l zeroCol j₃.isLt] at hh
      exact hh
    · intro j₁ j₂ j₃ i₁ i₂ i₃ hj₁ hj₂ he₁ he₂
      have hh := ha i₃ i₂ i₁ j₃.val j₂.val j₁.val j₃.isLt j₂.isLt j₁.isLt
        (by omega) (by omega) (by omega) (by omega)
      rw [List.getD_eq_getElem l zeroCol j₁.isLt,
        List.getD_eq_getElem l zeroCol j₂.isLt, List.getD_eq_getElem l zeroCol j₃.isLt] at hh
      exact fun h => hh ⟨h.2, h.1⟩

theorem goodList_ofFn {n : ℕ} (w : Fin n → Col) : GoodList (List.ofFn w) ↔
    RowsUnimodal w ∧ ColumnsNondecreasing w ∧ DiagonalsUnimodal w ∧ AntidiagonalsUnimodal w := by
  constructor
  · rintro ⟨hr, hc, hd, ha⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j₁ j₂ j₃ h₁ h₂
      simpa [arrayOf, List.get_eq_getElem] using
        hr ⟨i.val, by rw [List.length_ofFn]; exact i.isLt⟩ j₁ j₂ j₃ h₁ h₂
    · intro i₁ i₂ j h
      simpa [arrayOf, List.get_eq_getElem] using
        hc ⟨i₁.val, by rw [List.length_ofFn]; exact i₁.isLt⟩
          ⟨i₂.val, by rw [List.length_ofFn]; exact i₂.isLt⟩ j h
    · intro i₁ i₂ i₃ j₁ j₂ j₃ h₁ h₂ he₁ he₂
      simpa [arrayOf, List.get_eq_getElem] using
        hd ⟨i₁.val, by rw [List.length_ofFn]; exact i₁.isLt⟩
          ⟨i₂.val, by rw [List.length_ofFn]; exact i₂.isLt⟩
          ⟨i₃.val, by rw [List.length_ofFn]; exact i₃.isLt⟩ j₁ j₂ j₃ h₁ h₂ he₁ he₂
    · intro i₁ i₂ i₃ j₁ j₂ j₃ h₁ h₂ he₁ he₂
      simpa [arrayOf, List.get_eq_getElem] using
        ha ⟨i₁.val, by rw [List.length_ofFn]; exact i₁.isLt⟩
          ⟨i₂.val, by rw [List.length_ofFn]; exact i₂.isLt⟩
          ⟨i₃.val, by rw [List.length_ofFn]; exact i₃.isLt⟩ j₁ j₂ j₃ h₁ h₂ he₁ he₂
  · rintro ⟨hr, hc, hd, ha⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j₁ j₂ j₃ h₁ h₂
      simpa [arrayOf, List.get_eq_getElem] using
        hr ⟨i.val, by simpa using i.isLt⟩ j₁ j₂ j₃ h₁ h₂
    · intro i₁ i₂ j h
      simpa [arrayOf, List.get_eq_getElem] using
        hc ⟨i₁.val, by simpa using i₁.isLt⟩ ⟨i₂.val, by simpa using i₂.isLt⟩ j h
    · intro i₁ i₂ i₃ j₁ j₂ j₃ h₁ h₂ he₁ he₂
      simpa [arrayOf, List.get_eq_getElem] using
        hd ⟨i₁.val, by simpa using i₁.isLt⟩ ⟨i₂.val, by simpa using i₂.isLt⟩
          ⟨i₃.val, by simpa using i₃.isLt⟩ j₁ j₂ j₃ h₁ h₂ he₁ he₂
    · intro i₁ i₂ i₃ j₁ j₂ j₃ h₁ h₂ he₁ he₂
      simpa [arrayOf, List.get_eq_getElem] using
        ha ⟨i₁.val, by simpa using i₁.isLt⟩ ⟨i₂.val, by simpa using i₂.isLt⟩
          ⟨i₃.val, by simpa using i₃.isLt⟩ j₁ j₂ j₃ h₁ h₂ he₁ he₂

theorem a_eq_card_words (n : ℕ) :
    a n = Nat.card {w : Fin n → Col // GoodList (List.ofFn w)} := by
  classical
  calc
    a n = Nat.card {w : Fin n → Col // RowsUnimodal w ∧ ColumnsNondecreasing w ∧
        DiagonalsUnimodal w ∧ AntidiagonalsUnimodal w} := by
      simp [a, Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ = _ := Nat.card_congr ((Equiv.refl (Fin n → Col)).subtypeEquiv (by
      intro w
      exact (goodList_ofFn w).symm))

end A224258Proof

namespace A224258Proof

theorem diag_tail {c : Col} {l : List Col} (h : DiagAll (c :: l)) : DiagAll l := by
  intro i₁ i₂ i₃ j₁ j₂ j₃ h₁ h₂ h₃ hi₁ hi₂ he₁ he₂
  have hh := h i₁ i₂ i₃ (j₁ + 1) (j₂ + 1) (j₃ + 1)
    (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)
    hi₁ hi₂ (by omega) (by omega)
  simpa only [List.getD_cons_succ] using hh

theorem anti_tail {c : Col} {l : List Col} (h : AntiAll (c :: l)) : AntiAll l := by
  intro i₁ i₂ i₃ j₁ j₂ j₃ h₁ h₂ h₃ hi₁ hi₂ he₁ he₂
  have hh := h i₁ i₂ i₃ (j₁ + 1) (j₂ + 1) (j₃ + 1)
    (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)
    hi₁ hi₂ (by omega) (by omega)
  simpa only [List.getD_cons_succ] using hh

theorem diag_cons_iff (c : Col) (l : List Col) :
    DiagAll (c :: l) ↔ diagOK (c :: l) ∧ DiagAll l := by
  constructor
  · intro h
    refine ⟨?_, diag_tail h⟩
    intro i₁ i₂ i₃ hi₁ hi₂ hj
    exact h i₁ i₂ i₃ 0 (i₂.val - i₁.val) (i₃.val - i₁.val)
      (by simp) (by omega) hj hi₁ hi₂ (by omega) (by omega)
  · rintro ⟨hv, hl⟩
    intro i₁ i₂ i₃ j₁ j₂ j₃ h₁ h₂ h₃ hi₁ hi₂ he₁ he₂
    cases j₁ with
    | zero =>
        have hj₂ : j₂ = i₂.val - i₁.val := by omega
        have hj₃ : j₃ = i₃.val - i₁.val := by omega
        subst j₂
        subst j₃
        exact hv i₁ i₂ i₃ hi₁ hi₂ h₃
    | succ j₁ =>
        cases j₂ with
        | zero => omega
        | succ j₂ =>
            cases j₃ with
            | zero => omega
            | succ j₃ =>
                have hh := hl i₁ i₂ i₃ j₁ j₂ j₃
                  (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)
                  hi₁ hi₂ (by omega) (by omega)
                simpa only [List.getD_cons_succ] using hh

theorem anti_cons_iff (c : Col) (l : List Col) :
    AntiAll (c :: l) ↔ valleyOK (c :: l) ∧ AntiAll l := by
  constructor
  · intro h
    refine ⟨?_, anti_tail h⟩
    intro i₁ i₂ i₃ hi₁ hi₂ hj
    exact h i₁ i₂ i₃ (i₃.val - i₁.val) (i₃.val - i₂.val) 0
      hj (by omega) (by simp) hi₁ hi₂ (by omega) (by omega)
  · rintro ⟨hv, hl⟩
    intro i₁ i₂ i₃ j₁ j₂ j₃ h₁ h₂ h₃ hi₁ hi₂ he₁ he₂
    cases j₃ with
    | zero =>
        have hj₁ : j₁ = i₃.val - i₁.val := by omega
        have hj₂ : j₂ = i₃.val - i₂.val := by omega
        subst j₁
        subst j₂
        exact hv i₁ i₂ i₃ hi₁ hi₂ h₁
    | succ j₃ =>
        cases j₂ with
        | zero => omega
        | succ j₂ =>
            cases j₁ with
            | zero => omega
            | succ j₁ =>
                have hh := hl i₁ i₂ i₃ j₁ j₂ j₃
                  (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)
                  hi₁ hi₂ (by omega) (by omega)
                simpa only [List.getD_cons_succ] using hh

theorem spec_nil : Spec [] := by simp [Spec, DiagAll, AntiAll]

theorem spec_cons_iff (c : Col) (l : List Col) :
    Spec (c :: l) ↔ rowOK c ∧ (∀ d ∈ l.head?, adjacent c d) ∧
      diagOK (c :: l) ∧ valleyOK (c :: l) ∧ Spec l := by
  constructor
  · intro h
    have hc := List.isChain_cons.mp h.2.1
    have hd := (diag_cons_iff c l).mp h.2.2.1
    have ha := (anti_cons_iff c l).mp h.2.2.2
    exact ⟨h.1 c (by simp), hc.1, hd.1, ha.1,
      ⟨fun d hd => h.1 d (List.mem_cons_of_mem c hd), hc.2, hd.2, ha.2⟩⟩
  · rintro ⟨hr, hc, hd, ha, hl⟩
    refine ⟨?_, List.isChain_cons.mpr ⟨hc, hl.2.1⟩,
      (diag_cons_iff c l).mpr ⟨hd, hl.2.2.1⟩,
      (anti_cons_iff c l).mpr ⟨ha, hl.2.2.2⟩⟩
    intro d hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hr
    · exact hl.1 d hm

theorem spec_tail {c : Col} {l : List Col} (h : Spec (c :: l)) : Spec l :=
  ((spec_cons_iff c l).mp h).2.2.2.2

theorem getD_take_of_lt {A : Type*} (l : List A) (k j : ℕ) (a : A)
    (hj : j < k) : (l.take k).getD j a = l.getD j a := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]

theorem valleyOK_take (l : List Col) : valleyOK (l.take 4) ↔ valleyOK l := by
  constructor
  · intro h i₁ i₂ i₃ hi₁ hi₂ hj
    have hb : i₃.val - i₁.val < 4 := by omega
    have hm : i₃.val - i₂.val < 4 := by omega
    have hh := h i₁ i₂ i₃ hi₁ hi₂ (by simpa only [List.length_take, Nat.lt_min] using And.intro hb hj)
    simpa only [getD_take_of_lt l 4 _ zeroCol hb,
      getD_take_of_lt l 4 _ zeroCol hm, getD_take_of_lt l 4 0 zeroCol (by decide)] using hh
  · intro h i₁ i₂ i₃ hi₁ hi₂ hj
    have hb : i₃.val - i₁.val < 4 := by omega
    have hm : i₃.val - i₂.val < 4 := by omega
    have hj' : i₃.val - i₁.val < l.length := by
      simp only [List.length_take, Nat.lt_min] at hj
      exact hj.2
    have hh := h i₁ i₂ i₃ hi₁ hi₂ hj'
    simpa only [getD_take_of_lt l 4 _ zeroCol hb,
      getD_take_of_lt l 4 _ zeroCol hm, getD_take_of_lt l 4 0 zeroCol (by decide)] using hh

theorem valleyOK_cons_take (c : Col) (l : List Col) :
    valleyOK (c :: l.take 3) ↔ valleyOK (c :: l) := by
  simpa only [List.take_succ_cons] using valleyOK_take (c :: l)

theorem diagOK_take (l : List Col) : diagOK (l.take 4) ↔ diagOK l := by
  constructor
  · intro h i₁ i₂ i₃ hi₁ hi₂ hj
    have hb : i₃.val - i₁.val < 4 := by omega
    have hm : i₂.val - i₁.val < 4 := by omega
    have hh := h i₁ i₂ i₃ hi₁ hi₂ (by simpa only [List.length_take, Nat.lt_min] using And.intro hb hj)
    simpa only [getD_take_of_lt l 4 _ zeroCol hb,
      getD_take_of_lt l 4 _ zeroCol hm, getD_take_of_lt l 4 0 zeroCol (by decide)] using hh
  · intro h i₁ i₂ i₃ hi₁ hi₂ hj
    have hb : i₃.val - i₁.val < 4 := by omega
    have hm : i₂.val - i₁.val < 4 := by omega
    have hj' : i₃.val - i₁.val < l.length := by
      simp only [List.length_take, Nat.lt_min] at hj
      exact hj.2
    have hh := h i₁ i₂ i₃ hi₁ hi₂ hj'
    simpa only [getD_take_of_lt l 4 _ zeroCol hb,
      getD_take_of_lt l 4 _ zeroCol hm, getD_take_of_lt l 4 0 zeroCol (by decide)] using hh

theorem diagOK_cons_take (c : Col) (l : List Col) :
    diagOK (c :: l.take 3) ↔ diagOK (c :: l) := by
  simpa only [List.take_succ_cons] using diagOK_take (c :: l)

end A224258Proof

namespace A224258Proof

def runFrom (s : State) : List Col → Option State
  | [] => some s
  | c :: l => (step s c).bind (fun t => runFrom t l)

def run : List Col → Option State
  | [] => some start
  | c :: l => (run l).bind (fun s => step s c)

theorem runFrom_append (s : State) (l r : List Col) :
    runFrom s (l ++ r) = (runFrom s l).bind (fun t => runFrom t r) := by
  induction l generalizing s with
  | nil => rfl
  | cons c l ih =>
      cases he : step s c <;> simp [runFrom, he, ih]

theorem run_eq_reverse (l : List Col) : run l = runFrom start l.reverse := by
  induction l with
  | nil => rfl
  | cons c l ih =>
      rw [run, List.reverse_cons, runFrom_append, ih]
      congr 1
      funext s
      simp [runFrom]

end A224258Proof

namespace A224258Proof

theorem run_tracks {l : List Col} {s : State} (h : run l = some s) :
    s.history = l.take 3 := by
  induction l generalizing s with
  | nil =>
      have hs : start = s := by simpa [run] using h
      subst s
      rfl
  | cons c l ih =>
      cases ht : run l with
      | none => simp [run, ht] at h
      | some t =>
          have hs : step t c = some s := by simpa [run, ht] using h
          have htrack := ih ht
          by_cases hok : localOK t c
          · have he : nextState t c = s := by simpa [step, hok] using hs
            subst s
            simp [nextState, htrack, List.take_take]
          · simp [step, hok] at hs

theorem localOK_iff_tracks {l : List Col} {s : State}
    (ht : s.history = l.take 3) (c : Col) :
    localOK s c ↔ rowOK c ∧ (∀ d ∈ l.head?, adjacent c d) ∧
      diagOK (c :: l) ∧ valleyOK (c :: l) := by
  simp only [localOK, ht, rowCheck_iff, diagCheck_iff, valleyCheck_iff,
    diagOK_cons_take, valleyOK_cons_take]
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  cases l <;> simp [headOK, ht]

theorem run_correct_spec (l : List Col) : (run l).isSome = true ↔ Spec l := by
  induction l with
  | nil => simp [run, spec_nil]
  | cons c l ih =>
      cases ht : run l with
      | none =>
          constructor
          · simp [run, ht]
          · intro h
            have := ih.mpr (spec_tail h)
            simp [ht] at this
      | some s =>
          have hl : Spec l := ih.mp (by simp [ht])
          calc
            (run (c :: l)).isSome = true ↔ localOK s c := by
              simp only [run, ht, Option.bind_some]
              by_cases hok : localOK s c <;> simp [step, hok]
            _ ↔ _ := localOK_iff_tracks (run_tracks ht) c
            _ ↔ Spec (c :: l) := by
              rw [spec_cons_iff]
              simp [hl]

end A224258Proof

namespace A224258Count
variable {S : Type*}
def paths (succ : S → List S) (accepted : S → ℕ) : ℕ → S → ℕ
  | 0, s => accepted s
  | n + 1, s => ((succ s).map (paths succ accepted n)).sum

lemma sum_balance (L : List S) (f : Fin 13 → S → ℕ)
    (h : ∀ s, f 12 s + 36 * f 10 s + 126 * f 8 s + 84 * f 6 s + 9 * f 4 s =
      9 * f 11 s + 84 * f 9 s + 126 * f 7 s + 36 * f 5 s + f 3 s) :
    (L.map (f 12)).sum + 36 * (L.map (f 10)).sum + 126 * (L.map (f 8)).sum + 84 * (L.map (f 6)).sum + 9 * (L.map (f 4)).sum =
      9 * (L.map (f 11)).sum + 84 * (L.map (f 9)).sum + 126 * (L.map (f 7)).sum + 36 * (L.map (f 5)).sum + (L.map (f 3)).sum := by
  induction L with
  | nil => simp
  | cons s L ih =>
    simp only [List.map_cons, List.sum_cons]
    have hs := h s
    omega

theorem paths_recurrence (succ : S → List S) (accepted : S → ℕ)
    (hbase : ∀ s, paths succ accepted 12 s + 36 * paths succ accepted 10 s + 126 * paths succ accepted 8 s + 84 * paths succ accepted 6 s + 9 * paths succ accepted 4 s =
      9 * paths succ accepted 11 s + 84 * paths succ accepted 9 s + 126 * paths succ accepted 7 s + 36 * paths succ accepted 5 s + paths succ accepted 3 s) :
    ∀ n s, paths succ accepted (n + 12) s + 36 * paths succ accepted (n + 10) s + 126 * paths succ accepted (n + 8) s + 84 * paths succ accepted (n + 6) s + 9 * paths succ accepted (n + 4) s =
      9 * paths succ accepted (n + 11) s + 84 * paths succ accepted (n + 9) s + 126 * paths succ accepted (n + 7) s + 36 * paths succ accepted (n + 5) s + paths succ accepted (n + 3) s := by
  intro n
  induction n with
  | zero => simpa using hbase
  | succ n ih =>
    intro s
    change ((succ s).map (paths succ accepted (n + 12))).sum + 36 * ((succ s).map (paths succ accepted (n + 10))).sum + 126 * ((succ s).map (paths succ accepted (n + 8))).sum + 84 * ((succ s).map (paths succ accepted (n + 6))).sum + 9 * ((succ s).map (paths succ accepted (n + 4))).sum =
      9 * ((succ s).map (paths succ accepted (n + 11))).sum + 84 * ((succ s).map (paths succ accepted (n + 9))).sum + 126 * ((succ s).map (paths succ accepted (n + 7))).sum + 36 * ((succ s).map (paths succ accepted (n + 5))).sum + ((succ s).map (paths succ accepted (n + 3))).sum
    exact sum_balance (succ s) (fun k => paths succ accepted (n + k.val)) ih

theorem paths_eq_vectors (succ : S → List S) (accepted : S → ℕ)
    (v : Fin 13 → S → ℕ) (hzero : ∀ s, v 0 s = accepted s)
    (hnext : ∀ k : Fin 12, ∀ s,
      ((succ s).map (v k.castSucc)).sum = v k.succ s) :
    ∀ k : Fin 13, ∀ s, paths succ accepted k.val s = v k s := by
  intro k
  induction k using Fin.induction with
  | zero => intro s; exact (hzero s).symm
  | succ k ih =>
    intro s
    change ((succ s).map (paths succ accepted k.val)).sum = v k.succ s
    rw [show paths succ accepted k.val = v k.castSucc from funext ih]
    exact hnext k s
end A224258Count

namespace A224258Proof
open OMA.S_oeis_a224258

open scoped BigOperators

theorem card_lists {A : Type*} (n : ℕ) (P : List A → Prop) :
    Nat.card {w : List A // w.length = n ∧ P w} =
      Nat.card {w : Fin n → A // P (List.ofFn w)} := by
  let e : {w : List A // w.length = n ∧ P w} ≃
      {v : List.Vector A n // P v.val} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun w : List A => w.length = n) P).symm
  apply Nat.card_congr
  refine e.trans ((Equiv.vectorEquivFin A n).subtypeEquiv ?_)
  intro v
  change P v.val ↔ P (List.ofFn v.get)
  have hv : List.ofFn v.get = v.val := by
    calc
      List.ofFn v.get = v.toList := by
        simpa only [List.Vector.toList_ofFn] using
          congrArg List.Vector.toList (List.Vector.ofFn_get v)
      _ = v.val := by cases v; rfl
  rw [hv]

theorem card_words_succ {A : Type*} [Fintype A] (n : ℕ)
    (P : (Fin (n + 1) → A) → Prop) :
    Nat.card {w : Fin (n + 1) → A // P w} =
      ∑ a : A, Nat.card {v : Fin n → A // P (Fin.cons a v)} := by
  classical
  calc
    _ = Nat.card {p : A × (Fin n → A) // P (Fin.cons p.1 p.2)} :=
      Nat.card_congr ((Fin.consEquiv (fun _ : Fin (n + 1) => A)).symm.subtypeEquiv
        (by intro w; simp [Fin.consEquiv]))
    _ = Nat.card (Σ a : A, {v : Fin n → A // P (Fin.cons a v)}) :=
      Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun a v => P (Fin.cons a v)))
    _ = _ := Nat.card_sigma

noncomputable def suffixCount (s : State) (n : ℕ) : ℕ :=
  Nat.card {w : Fin n → Col // (runFrom s (List.ofFn w)).isSome = true}

lemma suffixCount_zero (s : State) : suffixCount s 0 = 1 := by
  simp [suffixCount, runFrom, Nat.card_eq_fintype_card]

lemma suffixCount_succ (s : State) (n : ℕ) :
    suffixCount s (n + 1) =
      ∑ c : Col, (step s c).elim 0 (fun t => suffixCount t n) := by
  classical
  unfold suffixCount
  rw [card_words_succ]
  apply Finset.sum_congr rfl
  intro c _
  cases h : step s c with
  | none => simp [runFrom, h, Nat.card_eq_fintype_card]
  | some t => simp [runFrom, h]

lemma sum_filterMap {A B : Type*} (L : List A) (f : A → Option B) (g : B → ℕ) :
    ((L.filterMap f).map g).sum = (L.map (fun a => (f a).elim 0 g)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => cases h : f a <;> simp [h, ih]

variable {I : Type*}

theorem suffixCount_eq_paths
    (state : I → State) (succ : I → List I) (accepted : I → ℕ)
    (hstep : ∀ i, allCols.filterMap (step (state i)) = (succ i).map state)
    (haccept : ∀ i, 1 = accepted i) :
    ∀ n i, suffixCount (state i) n = A224258Count.paths succ accepted n i := by
  intro n
  induction n with
  | zero => intro i; exact (suffixCount_zero _).trans (haccept i)
  | succ n ih =>
    intro i
    rw [suffixCount_succ, ← sum_allCols, ← sum_filterMap, hstep, List.map_map]
    change ((succ i).map (fun j => suffixCount (state j) n)).sum = _
    rw [show (fun j => suffixCount (state j) n) =
      A224258Count.paths succ accepted n from funext ih]
    rfl

theorem run_correct (l : List Col) : (run l).isSome = true ↔ GoodList l :=
  (run_correct_spec l).trans (goodList_iff_spec l).symm

theorem a_eq_suffix
    (hcorrect : ∀ l, (run l).isSome = true ↔ GoodList l) (n : ℕ) :
    a n = suffixCount start n := by
  let e : {l : List Col // l.length = n ∧ GoodList l} ≃
      {l : List Col // l.length = n ∧ (runFrom start l).isSome = true} := {
    toFun := fun l => ⟨l.val.reverse, by
      refine ⟨by simpa using l.property.1, ?_⟩
      rw [← run_eq_reverse]
      exact (hcorrect l.val).mpr l.property.2⟩
    invFun := fun l => ⟨l.val.reverse, by
      refine ⟨by simpa using l.property.1, ?_⟩
      apply (hcorrect l.val.reverse).mp
      rw [run_eq_reverse, List.reverse_reverse]
      exact l.property.2⟩
    left_inv := by intro l; apply Subtype.ext; simp
    right_inv := by intro l; apply Subtype.ext; simp }
  calc
    a n = Nat.card {l : List Col // l.length = n ∧ GoodList l} := by
      rw [card_lists]
      exact a_eq_card_words n
    _ = Nat.card {l : List Col // l.length = n ∧
        (runFrom start l).isSome = true} := Nat.card_congr e
    _ = suffixCount start n := by rw [card_lists]; rfl

theorem a_eq_paths
    (hcorrect : ∀ l, (run l).isSome = true ↔ GoodList l)
    (state : I → State) (succ : I → List I) (accepted : I → ℕ) (initial : I)
    (hstep : ∀ i, allCols.filterMap (step (state i)) = (succ i).map state)
    (haccept : ∀ i, 1 = accepted i) (hstart : state initial = start) (n : ℕ) :
    a n = A224258Count.paths succ accepted n initial := by
  rw [a_eq_suffix hcorrect, ← hstart]
  exact suffixCount_eq_paths state succ accepted hstep haccept n initial

end A224258Proof

namespace A224258Table
open A224258Proof
set_option maxHeartbeats 0 in
private def codesBlock (b : ℕ) : List (List ℕ) :=
  if b < 231 then
    if b < 115 then
      if b < 57 then
        if b < 28 then
          if b < 14 then
            if b < 7 then
              if b < 3 then
                if b < 1 then
                  [[], [0], [1], [2], [3], [4], [5], [6]]
                else
                  if b < 2 then
                    [[7], [8], [9], [12], [13], [14], [15], [16]]
                  else
                    [[17], [18], [21], [22], [24], [25], [26], [27]]
              else
                if b < 5 then
                  if b < 4 then
                    [[36], [39], [40], [41], [42], [43], [44], [45]]
                  else
                    [[48], [49], [51], [52], [53], [54], [63], [66]]
                else
                  if b < 6 then
                    [[67], [72], [75], [76], [78], [79], [80], [0, 0]]
                  else
                    [[0, 1], [1, 1], [0, 2], [1, 2], [2, 2], [0, 3], [3, 3], [0, 4]]
            else
              if b < 10 then
                if b < 8 then
                  [[1, 4], [3, 4], [4, 4], [0, 5], [1, 5], [2, 5], [3, 5], [4, 5]]
                else
                  if b < 9 then
                    [[5, 5], [0, 6], [3, 6], [6, 6], [0, 7], [1, 7], [3, 7], [4, 7]]
                  else
                    [[6, 7], [7, 7], [0, 8], [1, 8], [2, 8], [3, 8], [4, 8], [5, 8]]
              else
                if b < 12 then
                  if b < 11 then
                    [[6, 8], [7, 8], [8, 8], [0, 9], [9, 9], [0, 12], [3, 12], [9, 12]]
                  else
                    [[12, 12], [0, 13], [1, 13], [3, 13], [4, 13], [9, 13], [12, 13], [13, 13]]
                else
                  if b < 13 then
                    [[0, 14], [1, 14], [2, 14], [3, 14], [4, 14], [5, 14], [9, 14], [12, 14]]
                  else
                    [[13, 14], [14, 14], [0, 15], [3, 15], [6, 15], [9, 15], [12, 15], [15, 15]]
          else
            if b < 21 then
              if b < 17 then
                if b < 15 then
                  [[0, 16], [1, 16], [3, 16], [4, 16], [6, 16], [7, 16], [9, 16], [12, 16]]
                else
                  if b < 16 then
                    [[13, 16], [15, 16], [16, 16], [0, 17], [1, 17], [2, 17], [3, 17], [4, 17]]
                  else
                    [[5, 17], [6, 17], [7, 17], [8, 17], [9, 17], [12, 17], [13, 17], [14, 17]]
              else
                if b < 19 then
                  if b < 18 then
                    [[15, 17], [16, 17], [17, 17], [0, 18], [9, 18], [18, 18], [0, 21], [3, 21]]
                  else
                    [[9, 21], [12, 21], [18, 21], [21, 21], [0, 22], [1, 22], [3, 22], [4, 22]]
                else
                  if b < 20 then
                    [[9, 22], [12, 22], [13, 22], [18, 22], [21, 22], [22, 22], [0, 24], [3, 24]]
                  else
                    [[6, 24], [9, 24], [12, 24], [15, 24], [18, 24], [21, 24], [24, 24], [0, 25]]
            else
              if b < 24 then
                if b < 22 then
                  [[1, 25], [3, 25], [4, 25], [6, 25], [7, 25], [9, 25], [12, 25], [13, 25]]
                else
                  if b < 23 then
                    [[15, 25], [16, 25], [18, 25], [21, 25], [22, 25], [24, 25], [25, 25], [0, 26]]
                  else
                    [[1, 26], [2, 26], [3, 26], [4, 26], [5, 26], [6, 26], [7, 26], [8, 26]]
              else
                if b < 26 then
                  if b < 25 then
                    [[9, 26], [12, 26], [13, 26], [14, 26], [15, 26], [16, 26], [17, 26], [18, 26]]
                  else
                    [[21, 26], [22, 26], [24, 26], [25, 26], [26, 26], [0, 27], [27, 27], [0, 36]]
                else
                  if b < 27 then
                    [[9, 36], [27, 36], [36, 36], [0, 39], [3, 39], [9, 39], [12, 39], [27, 39]]
                  else
                    [[36, 39], [39, 39], [0, 40], [1, 40], [3, 40], [4, 40], [9, 40], [12, 40]]
        else
          if b < 42 then
            if b < 35 then
              if b < 31 then
                if b < 29 then
                  [[13, 40], [27, 40], [36, 40], [39, 40], [40, 40], [0, 41], [1, 41], [2, 41]]
                else
                  if b < 30 then
                    [[3, 41], [4, 41], [5, 41], [9, 41], [12, 41], [13, 41], [14, 41], [27, 41]]
                  else
                    [[36, 41], [39, 41], [40, 41], [41, 41], [0, 42], [3, 42], [6, 42], [9, 42]]
              else
                if b < 33 then
                  if b < 32 then
                    [[12, 42], [15, 42], [27, 42], [36, 42], [39, 42], [42, 42], [0, 43], [1, 43]]
                  else
                    [[3, 43], [4, 43], [6, 43], [7, 43], [9, 43], [12, 43], [13, 43], [15, 43]]
                else
                  if b < 34 then
                    [[16, 43], [27, 43], [36, 43], [39, 43], [40, 43], [42, 43], [43, 43], [0, 44]]
                  else
                    [[1, 44], [2, 44], [3, 44], [4, 44], [5, 44], [6, 44], [7, 44], [8, 44]]
            else
              if b < 38 then
                if b < 36 then
                  [[9, 44], [12, 44], [13, 44], [14, 44], [15, 44], [16, 44], [17, 44], [27, 44]]
                else
                  if b < 37 then
                    [[36, 44], [39, 44], [40, 44], [41, 44], [42, 44], [43, 44], [44, 44], [0, 45]]
                  else
                    [[9, 45], [18, 45], [27, 45], [36, 45], [45, 45], [0, 48], [3, 48], [9, 48]]
              else
                if b < 40 then
                  if b < 39 then
                    [[12, 48], [18, 48], [21, 48], [27, 48], [36, 48], [39, 48], [45, 48], [48, 48]]
                  else
                    [[0, 49], [1, 49], [3, 49], [4, 49], [9, 49], [12, 49], [13, 49], [18, 49]]
                else
                  if b < 41 then
                    [[21, 49], [22, 49], [27, 49], [36, 49], [39, 49], [40, 49], [45, 49], [48, 49]]
                  else
                    [[49, 49], [0, 51], [3, 51], [6, 51], [9, 51], [12, 51], [15, 51], [18, 51]]
          else
            if b < 49 then
              if b < 45 then
                if b < 43 then
                  [[21, 51], [24, 51], [27, 51], [36, 51], [39, 51], [42, 51], [45, 51], [48, 51]]
                else
                  if b < 44 then
                    [[51, 51], [0, 52], [1, 52], [3, 52], [4, 52], [6, 52], [7, 52], [9, 52]]
                  else
                    [[12, 52], [13, 52], [15, 52], [16, 52], [18, 52], [21, 52], [22, 52], [24, 52]]
              else
                if b < 47 then
                  if b < 46 then
                    [[25, 52], [27, 52], [36, 52], [39, 52], [40, 52], [42, 52], [43, 52], [45, 52]]
                  else
                    [[48, 52], [49, 52], [51, 52], [52, 52], [0, 53], [1, 53], [2, 53], [3, 53]]
                else
                  if b < 48 then
                    [[4, 53], [5, 53], [6, 53], [7, 53], [8, 53], [9, 53], [12, 53], [13, 53]]
                  else
                    [[14, 53], [15, 53], [16, 53], [17, 53], [18, 53], [21, 53], [22, 53], [24, 53]]
            else
              if b < 53 then
                if b < 51 then
                  if b < 50 then
                    [[25, 53], [26, 53], [27, 53], [36, 53], [39, 53], [40, 53], [41, 53], [42, 53]]
                  else
                    [[43, 53], [44, 53], [45, 53], [48, 53], [49, 53], [51, 53], [52, 53], [53, 53]]
                else
                  if b < 52 then
                    [[0, 54], [27, 54], [54, 54], [0, 63], [9, 63], [27, 63], [36, 63], [54, 63]]
                  else
                    [[63, 63], [0, 66], [3, 66], [9, 66], [12, 66], [27, 66], [36, 66], [39, 66]]
              else
                if b < 55 then
                  if b < 54 then
                    [[54, 66], [63, 66], [66, 66], [0, 67], [1, 67], [3, 67], [4, 67], [9, 67]]
                  else
                    [[12, 67], [13, 67], [27, 67], [36, 67], [39, 67], [40, 67], [54, 67], [63, 67]]
                else
                  if b < 56 then
                    [[66, 67], [67, 67], [0, 72], [9, 72], [18, 72], [27, 72], [36, 72], [45, 72]]
                  else
                    [[54, 72], [63, 72], [72, 72], [0, 75], [3, 75], [9, 75], [12, 75], [18, 75]]
      else
        if b < 86 then
          if b < 71 then
            if b < 64 then
              if b < 60 then
                if b < 58 then
                  [[21, 75], [27, 75], [36, 75], [39, 75], [45, 75], [48, 75], [54, 75], [63, 75]]
                else
                  if b < 59 then
                    [[66, 75], [72, 75], [75, 75], [0, 76], [1, 76], [3, 76], [4, 76], [9, 76]]
                  else
                    [[12, 76], [13, 76], [18, 76], [21, 76], [22, 76], [27, 76], [36, 76], [39, 76]]
              else
                if b < 62 then
                  if b < 61 then
                    [[40, 76], [45, 76], [48, 76], [49, 76], [54, 76], [63, 76], [66, 76], [67, 76]]
                  else
                    [[72, 76], [75, 76], [76, 76], [0, 78], [3, 78], [6, 78], [9, 78], [12, 78]]
                else
                  if b < 63 then
                    [[15, 78], [18, 78], [21, 78], [24, 78], [27, 78], [36, 78], [39, 78], [42, 78]]
                  else
                    [[45, 78], [48, 78], [51, 78], [54, 78], [63, 78], [66, 78], [72, 78], [75, 78]]
            else
              if b < 67 then
                if b < 65 then
                  [[78, 78], [0, 79], [1, 79], [3, 79], [4, 79], [6, 79], [7, 79], [9, 79]]
                else
                  if b < 66 then
                    [[12, 79], [13, 79], [15, 79], [16, 79], [18, 79], [21, 79], [22, 79], [24, 79]]
                  else
                    [[25, 79], [27, 79], [36, 79], [39, 79], [40, 79], [42, 79], [43, 79], [45, 79]]
              else
                if b < 69 then
                  if b < 68 then
                    [[48, 79], [49, 79], [51, 79], [52, 79], [54, 79], [63, 79], [66, 79], [67, 79]]
                  else
                    [[72, 79], [75, 79], [76, 79], [78, 79], [79, 79], [0, 80], [1, 80], [2, 80]]
                else
                  if b < 70 then
                    [[3, 80], [4, 80], [5, 80], [6, 80], [7, 80], [8, 80], [9, 80], [12, 80]]
                  else
                    [[13, 80], [14, 80], [15, 80], [16, 80], [17, 80], [18, 80], [21, 80], [22, 80]]
          else
            if b < 78 then
              if b < 74 then
                if b < 72 then
                  [[24, 80], [25, 80], [26, 80], [27, 80], [36, 80], [39, 80], [40, 80], [41, 80]]
                else
                  if b < 73 then
                    [[42, 80], [43, 80], [44, 80], [45, 80], [48, 80], [49, 80], [51, 80], [52, 80]]
                  else
                    [[53, 80], [54, 80], [63, 80], [66, 80], [67, 80], [72, 80], [75, 80], [76, 80]]
              else
                if b < 76 then
                  if b < 75 then
                    [[78, 80], [79, 80], [80, 80], [0, 0, 0], [0, 0, 1], [0, 1, 1], [1, 1, 1], [0, 0, 2]]
                  else
                    [[0, 1, 2], [1, 1, 2], [0, 2, 2], [1, 2, 2], [2, 2, 2], [0, 0, 3], [0, 3, 3], [3, 3, 3]]
                else
                  if b < 77 then
                    [[0, 0, 4], [0, 1, 4], [1, 1, 4], [0, 3, 4], [3, 3, 4], [0, 4, 4], [1, 4, 4], [3, 4, 4]]
                  else
                    [[4, 4, 4], [0, 0, 5], [0, 1, 5], [1, 1, 5], [0, 2, 5], [1, 2, 5], [2, 2, 5], [0, 3, 5]]
            else
              if b < 82 then
                if b < 80 then
                  if b < 79 then
                    [[3, 3, 5], [0, 4, 5], [1, 4, 5], [3, 4, 5], [4, 4, 5], [0, 5, 5], [1, 5, 5], [2, 5, 5]]
                  else
                    [[3, 5, 5], [4, 5, 5], [5, 5, 5], [0, 0, 6], [0, 3, 6], [3, 3, 6], [0, 6, 6], [3, 6, 6]]
                else
                  if b < 81 then
                    [[6, 6, 6], [0, 0, 7], [0, 1, 7], [1, 1, 7], [0, 3, 7], [3, 3, 7], [0, 4, 7], [1, 4, 7]]
                  else
                    [[3, 4, 7], [4, 4, 7], [0, 6, 7], [3, 6, 7], [6, 6, 7], [0, 7, 7], [1, 7, 7], [3, 7, 7]]
              else
                if b < 84 then
                  if b < 83 then
                    [[4, 7, 7], [6, 7, 7], [7, 7, 7], [0, 0, 8], [0, 1, 8], [1, 1, 8], [0, 2, 8], [1, 2, 8]]
                  else
                    [[2, 2, 8], [0, 3, 8], [3, 3, 8], [0, 4, 8], [1, 4, 8], [3, 4, 8], [4, 4, 8], [0, 5, 8]]
                else
                  if b < 85 then
                    [[1, 5, 8], [2, 5, 8], [3, 5, 8], [4, 5, 8], [5, 5, 8], [0, 6, 8], [3, 6, 8], [6, 6, 8]]
                  else
                    [[0, 7, 8], [1, 7, 8], [3, 7, 8], [4, 7, 8], [6, 7, 8], [7, 7, 8], [0, 8, 8], [1, 8, 8]]
        else
          if b < 100 then
            if b < 93 then
              if b < 89 then
                if b < 87 then
                  [[2, 8, 8], [3, 8, 8], [4, 8, 8], [5, 8, 8], [6, 8, 8], [7, 8, 8], [8, 8, 8], [0, 0, 9]]
                else
                  if b < 88 then
                    [[0, 9, 9], [9, 9, 9], [0, 0, 12], [0, 3, 12], [3, 3, 12], [0, 9, 12], [9, 9, 12], [0, 12,
                    12]]
                  else
                    [[3, 12, 12], [9, 12, 12], [12, 12, 12], [0, 0, 13], [0, 1, 13], [0, 3, 13], [3, 3, 13], [0,
                    4, 13]]
              else
                if b < 91 then
                  if b < 90 then
                    [[1, 4, 13], [3, 4, 13], [4, 4, 13], [0, 9, 13], [0, 12, 13], [3, 12, 13], [9, 12, 13], [12,
                    12, 13]]
                  else
                    [[0, 13, 13], [1, 13, 13], [3, 13, 13], [4, 13, 13], [9, 13, 13], [12, 13, 13], [13, 13,
                    13], [0, 0, 14]]
                else
                  if b < 92 then
                    [[0, 1, 14], [0, 2, 14], [0, 3, 14], [3, 3, 14], [0, 4, 14], [1, 4, 14], [3, 4, 14], [4, 4,
                    14]]
                  else
                    [[0, 5, 14], [1, 5, 14], [2, 5, 14], [3, 5, 14], [4, 5, 14], [5, 5, 14], [0, 9, 14], [0, 12,
                    14]]
            else
              if b < 96 then
                if b < 94 then
                  [[3, 12, 14], [9, 12, 14], [12, 12, 14], [0, 13, 14], [1, 13, 14], [3, 13, 14], [4, 13, 14],
                  [9, 13, 14]]
                else
                  if b < 95 then
                    [[12, 13, 14], [13, 13, 14], [0, 14, 14], [1, 14, 14], [2, 14, 14], [3, 14, 14], [4, 14,
                    14], [5, 14, 14]]
                  else
                    [[9, 14, 14], [12, 14, 14], [13, 14, 14], [14, 14, 14], [0, 0, 15], [0, 3, 15], [3, 3, 15],
                    [0, 6, 15]]
              else
                if b < 98 then
                  if b < 97 then
                    [[3, 6, 15], [6, 6, 15], [0, 9, 15], [9, 9, 15], [0, 12, 15], [3, 12, 15], [9, 12, 15], [12,
                    12, 15]]
                  else
                    [[0, 15, 15], [3, 15, 15], [6, 15, 15], [9, 15, 15], [12, 15, 15], [15, 15, 15], [0, 0, 16],
                    [0, 1, 16]]
                else
                  if b < 99 then
                    [[0, 3, 16], [3, 3, 16], [0, 4, 16], [1, 4, 16], [3, 4, 16], [4, 4, 16], [0, 6, 16], [3, 6,
                    16]]
                  else
                    [[6, 6, 16], [0, 7, 16], [1, 7, 16], [3, 7, 16], [4, 7, 16], [6, 7, 16], [7, 7, 16], [0, 9,
                    16]]
          else
            if b < 107 then
              if b < 103 then
                if b < 101 then
                  [[0, 12, 16], [3, 12, 16], [9, 12, 16], [12, 12, 16], [0, 13, 16], [1, 13, 16], [3, 13, 16],
                  [4, 13, 16]]
                else
                  if b < 102 then
                    [[9, 13, 16], [12, 13, 16], [13, 13, 16], [0, 15, 16], [3, 15, 16], [6, 15, 16], [9, 15,
                    16], [12, 15, 16]]
                  else
                    [[15, 15, 16], [0, 16, 16], [1, 16, 16], [3, 16, 16], [4, 16, 16], [6, 16, 16], [7, 16, 16],
                    [9, 16, 16]]
              else
                if b < 105 then
                  if b < 104 then
                    [[12, 16, 16], [13, 16, 16], [15, 16, 16], [16, 16, 16], [0, 0, 17], [0, 1, 17], [0, 2, 17],
                    [0, 3, 17]]
                  else
                    [[3, 3, 17], [0, 4, 17], [1, 4, 17], [3, 4, 17], [4, 4, 17], [0, 5, 17], [1, 5, 17], [2, 5,
                    17]]
                else
                  if b < 106 then
                    [[3, 5, 17], [4, 5, 17], [5, 5, 17], [0, 6, 17], [3, 6, 17], [6, 6, 17], [0, 7, 17], [1, 7,
                    17]]
                  else
                    [[3, 7, 17], [4, 7, 17], [6, 7, 17], [7, 7, 17], [0, 8, 17], [1, 8, 17], [2, 8, 17], [3, 8,
                    17]]
            else
              if b < 111 then
                if b < 109 then
                  if b < 108 then
                    [[4, 8, 17], [5, 8, 17], [6, 8, 17], [7, 8, 17], [8, 8, 17], [0, 9, 17], [0, 12, 17], [3,
                    12, 17]]
                  else
                    [[9, 12, 17], [12, 12, 17], [0, 13, 17], [1, 13, 17], [3, 13, 17], [4, 13, 17], [9, 13, 17],
                    [12, 13, 17]]
                else
                  if b < 110 then
                    [[13, 13, 17], [0, 14, 17], [1, 14, 17], [2, 14, 17], [3, 14, 17], [4, 14, 17], [5, 14, 17],
                    [9, 14, 17]]
                  else
                    [[12, 14, 17], [13, 14, 17], [14, 14, 17], [0, 15, 17], [3, 15, 17], [6, 15, 17], [9, 15,
                    17], [12, 15, 17]]
              else
                if b < 113 then
                  if b < 112 then
                    [[15, 15, 17], [0, 16, 17], [1, 16, 17], [3, 16, 17], [4, 16, 17], [6, 16, 17], [7, 16, 17],
                    [9, 16, 17]]
                  else
                    [[12, 16, 17], [13, 16, 17], [15, 16, 17], [16, 16, 17], [0, 17, 17], [1, 17, 17], [2, 17,
                    17], [3, 17, 17]]
                else
                  if b < 114 then
                    [[4, 17, 17], [5, 17, 17], [6, 17, 17], [7, 17, 17], [8, 17, 17], [9, 17, 17], [12, 17, 17],
                    [13, 17, 17]]
                  else
                    [[14, 17, 17], [15, 17, 17], [16, 17, 17], [17, 17, 17], [0, 0, 18], [0, 9, 18], [9, 9, 18],
                    [0, 18, 18]]
    else
      if b < 173 then
        if b < 144 then
          if b < 129 then
            if b < 122 then
              if b < 118 then
                if b < 116 then
                  [[9, 18, 18], [18, 18, 18], [0, 0, 21], [0, 3, 21], [3, 3, 21], [0, 9, 21], [9, 9, 21], [0,
                  12, 21]]
                else
                  if b < 117 then
                    [[3, 12, 21], [9, 12, 21], [12, 12, 21], [0, 18, 21], [9, 18, 21], [18, 18, 21], [0, 21,
                    21], [3, 21, 21]]
                  else
                    [[9, 21, 21], [12, 21, 21], [18, 21, 21], [21, 21, 21], [0, 0, 22], [0, 1, 22], [0, 3, 22],
                    [3, 3, 22]]
              else
                if b < 120 then
                  if b < 119 then
                    [[0, 4, 22], [1, 4, 22], [3, 4, 22], [4, 4, 22], [0, 9, 22], [0, 12, 22], [3, 12, 22], [9,
                    12, 22]]
                  else
                    [[12, 12, 22], [0, 13, 22], [1, 13, 22], [3, 13, 22], [4, 13, 22], [9, 13, 22], [12, 13,
                    22], [13, 13, 22]]
                else
                  if b < 121 then
                    [[0, 18, 22], [0, 21, 22], [3, 21, 22], [9, 21, 22], [12, 21, 22], [18, 21, 22], [21, 21,
                    22], [0, 22, 22]]
                  else
                    [[1, 22, 22], [3, 22, 22], [4, 22, 22], [9, 22, 22], [12, 22, 22], [13, 22, 22], [18, 22,
                    22], [21, 22, 22]]
            else
              if b < 125 then
                if b < 123 then
                  [[22, 22, 22], [0, 0, 24], [0, 3, 24], [3, 3, 24], [0, 6, 24], [3, 6, 24], [6, 6, 24], [0, 9,
                  24]]
                else
                  if b < 124 then
                    [[9, 9, 24], [0, 12, 24], [3, 12, 24], [9, 12, 24], [12, 12, 24], [0, 15, 24], [3, 15, 24],
                    [6, 15, 24]]
                  else
                    [[9, 15, 24], [12, 15, 24], [15, 15, 24], [0, 18, 24], [9, 18, 24], [18, 18, 24], [0, 21,
                    24], [3, 21, 24]]
              else
                if b < 127 then
                  if b < 126 then
                    [[9, 21, 24], [12, 21, 24], [18, 21, 24], [21, 21, 24], [0, 24, 24], [3, 24, 24], [6, 24,
                    24], [9, 24, 24]]
                  else
                    [[12, 24, 24], [15, 24, 24], [18, 24, 24], [21, 24, 24], [24, 24, 24], [0, 0, 25], [0, 1,
                    25], [0, 3, 25]]
                else
                  if b < 128 then
                    [[3, 3, 25], [0, 4, 25], [1, 4, 25], [3, 4, 25], [4, 4, 25], [0, 6, 25], [3, 6, 25], [6, 6,
                    25]]
                  else
                    [[0, 7, 25], [1, 7, 25], [3, 7, 25], [4, 7, 25], [6, 7, 25], [7, 7, 25], [0, 9, 25], [0, 12,
                    25]]
          else
            if b < 136 then
              if b < 132 then
                if b < 130 then
                  [[3, 12, 25], [9, 12, 25], [12, 12, 25], [0, 13, 25], [1, 13, 25], [3, 13, 25], [4, 13, 25],
                  [9, 13, 25]]
                else
                  if b < 131 then
                    [[12, 13, 25], [13, 13, 25], [0, 15, 25], [3, 15, 25], [6, 15, 25], [9, 15, 25], [12, 15,
                    25], [15, 15, 25]]
                  else
                    [[0, 16, 25], [1, 16, 25], [3, 16, 25], [4, 16, 25], [6, 16, 25], [7, 16, 25], [9, 16, 25],
                    [12, 16, 25]]
              else
                if b < 134 then
                  if b < 133 then
                    [[13, 16, 25], [15, 16, 25], [16, 16, 25], [0, 18, 25], [0, 21, 25], [3, 21, 25], [9, 21,
                    25], [12, 21, 25]]
                  else
                    [[18, 21, 25], [21, 21, 25], [0, 22, 25], [1, 22, 25], [3, 22, 25], [4, 22, 25], [9, 22,
                    25], [12, 22, 25]]
                else
                  if b < 135 then
                    [[13, 22, 25], [18, 22, 25], [21, 22, 25], [22, 22, 25], [0, 24, 25], [3, 24, 25], [6, 24,
                    25], [9, 24, 25]]
                  else
                    [[12, 24, 25], [15, 24, 25], [18, 24, 25], [21, 24, 25], [24, 24, 25], [0, 25, 25], [1, 25,
                    25], [3, 25, 25]]
            else
              if b < 140 then
                if b < 138 then
                  if b < 137 then
                    [[4, 25, 25], [6, 25, 25], [7, 25, 25], [9, 25, 25], [12, 25, 25], [13, 25, 25], [15, 25,
                    25], [16, 25, 25]]
                  else
                    [[18, 25, 25], [21, 25, 25], [22, 25, 25], [24, 25, 25], [25, 25, 25], [0, 0, 26], [0, 1,
                    26], [0, 2, 26]]
                else
                  if b < 139 then
                    [[0, 3, 26], [3, 3, 26], [0, 4, 26], [1, 4, 26], [3, 4, 26], [4, 4, 26], [0, 5, 26], [1, 5,
                    26]]
                  else
                    [[3, 5, 26], [4, 5, 26], [0, 6, 26], [3, 6, 26], [6, 6, 26], [0, 7, 26], [1, 7, 26], [3, 7,
                    26]]
              else
                if b < 142 then
                  if b < 141 then
                    [[4, 7, 26], [6, 7, 26], [7, 7, 26], [0, 8, 26], [1, 8, 26], [2, 8, 26], [3, 8, 26], [4, 8,
                    26]]
                  else
                    [[5, 8, 26], [6, 8, 26], [7, 8, 26], [8, 8, 26], [0, 9, 26], [0, 12, 26], [3, 12, 26], [9,
                    12, 26]]
                else
                  if b < 143 then
                    [[12, 12, 26], [0, 13, 26], [1, 13, 26], [3, 13, 26], [4, 13, 26], [9, 13, 26], [12, 13,
                    26], [13, 13, 26]]
                  else
                    [[0, 14, 26], [1, 14, 26], [3, 14, 26], [4, 14, 26], [9, 14, 26], [12, 14, 26], [13, 14,
                    26], [0, 15, 26]]
        else
          if b < 158 then
            if b < 151 then
              if b < 147 then
                if b < 145 then
                  [[3, 15, 26], [6, 15, 26], [9, 15, 26], [12, 15, 26], [15, 15, 26], [0, 16, 26], [1, 16, 26],
                  [3, 16, 26]]
                else
                  if b < 146 then
                    [[4, 16, 26], [6, 16, 26], [7, 16, 26], [9, 16, 26], [12, 16, 26], [13, 16, 26], [15, 16,
                    26], [16, 16, 26]]
                  else
                    [[0, 17, 26], [1, 17, 26], [2, 17, 26], [3, 17, 26], [4, 17, 26], [5, 17, 26], [6, 17, 26],
                    [7, 17, 26]]
              else
                if b < 149 then
                  if b < 148 then
                    [[8, 17, 26], [9, 17, 26], [12, 17, 26], [13, 17, 26], [14, 17, 26], [15, 17, 26], [16, 17,
                    26], [17, 17, 26]]
                  else
                    [[0, 18, 26], [0, 21, 26], [3, 21, 26], [9, 21, 26], [12, 21, 26], [0, 22, 26], [1, 22, 26],
                    [3, 22, 26]]
                else
                  if b < 150 then
                    [[4, 22, 26], [9, 22, 26], [12, 22, 26], [13, 22, 26], [0, 24, 26], [3, 24, 26], [6, 24,
                    26], [9, 24, 26]]
                  else
                    [[12, 24, 26], [15, 24, 26], [18, 24, 26], [21, 24, 26], [24, 24, 26], [0, 25, 26], [1, 25,
                    26], [3, 25, 26]]
            else
              if b < 154 then
                if b < 152 then
                  [[4, 25, 26], [6, 25, 26], [7, 25, 26], [9, 25, 26], [12, 25, 26], [13, 25, 26], [15, 25, 26],
                  [16, 25, 26]]
                else
                  if b < 153 then
                    [[18, 25, 26], [21, 25, 26], [22, 25, 26], [24, 25, 26], [25, 25, 26], [0, 26, 26], [1, 26,
                    26], [2, 26, 26]]
                  else
                    [[3, 26, 26], [4, 26, 26], [5, 26, 26], [6, 26, 26], [7, 26, 26], [8, 26, 26], [9, 26, 26],
                    [12, 26, 26]]
              else
                if b < 156 then
                  if b < 155 then
                    [[13, 26, 26], [14, 26, 26], [15, 26, 26], [16, 26, 26], [17, 26, 26], [18, 26, 26], [21,
                    26, 26], [22, 26, 26]]
                  else
                    [[24, 26, 26], [25, 26, 26], [26, 26, 26], [0, 0, 27], [0, 27, 27], [27, 27, 27], [0, 0,
                    36], [0, 9, 36]]
                else
                  if b < 157 then
                    [[9, 9, 36], [0, 27, 36], [27, 27, 36], [0, 36, 36], [9, 36, 36], [27, 36, 36], [36, 36,
                    36], [0, 0, 39]]
                  else
                    [[0, 3, 39], [0, 9, 39], [9, 9, 39], [0, 12, 39], [3, 12, 39], [9, 12, 39], [12, 12, 39],
                    [0, 27, 39]]
          else
            if b < 165 then
              if b < 161 then
                if b < 159 then
                  [[0, 36, 39], [9, 36, 39], [27, 36, 39], [36, 36, 39], [0, 39, 39], [3, 39, 39], [9, 39, 39],
                  [12, 39, 39]]
                else
                  if b < 160 then
                    [[27, 39, 39], [36, 39, 39], [39, 39, 39], [0, 0, 40], [0, 1, 40], [0, 3, 40], [0, 4, 40],
                    [1, 4, 40]]
                  else
                    [[0, 9, 40], [0, 12, 40], [3, 12, 40], [9, 12, 40], [12, 12, 40], [0, 13, 40], [1, 13, 40],
                    [3, 13, 40]]
              else
                if b < 163 then
                  if b < 162 then
                    [[4, 13, 40], [9, 13, 40], [12, 13, 40], [13, 13, 40], [0, 27, 40], [0, 36, 40], [27, 36,
                    40], [0, 39, 40]]
                  else
                    [[3, 39, 40], [9, 39, 40], [12, 39, 40], [27, 39, 40], [36, 39, 40], [39, 39, 40], [0, 40,
                    40], [1, 40, 40]]
                else
                  if b < 164 then
                    [[3, 40, 40], [4, 40, 40], [9, 40, 40], [12, 40, 40], [13, 40, 40], [27, 40, 40], [36, 40,
                    40], [39, 40, 40]]
                  else
                    [[40, 40, 40], [0, 0, 41], [0, 1, 41], [0, 2, 41], [0, 3, 41], [0, 4, 41], [1, 4, 41], [0,
                    5, 41]]
            else
              if b < 169 then
                if b < 167 then
                  if b < 166 then
                    [[1, 5, 41], [2, 5, 41], [0, 9, 41], [0, 12, 41], [3, 12, 41], [9, 12, 41], [12, 12, 41],
                    [0, 13, 41]]
                  else
                    [[1, 13, 41], [3, 13, 41], [4, 13, 41], [9, 13, 41], [12, 13, 41], [13, 13, 41], [0, 14,
                    41], [1, 14, 41]]
                else
                  if b < 168 then
                    [[2, 14, 41], [3, 14, 41], [4, 14, 41], [5, 14, 41], [9, 14, 41], [12, 14, 41], [13, 14,
                    41], [14, 14, 41]]
                  else
                    [[0, 27, 41], [0, 36, 41], [27, 36, 41], [0, 39, 41], [3, 39, 41], [9, 39, 41], [12, 39,
                    41], [27, 39, 41]]
              else
                if b < 171 then
                  if b < 170 then
                    [[36, 39, 41], [39, 39, 41], [0, 40, 41], [1, 40, 41], [3, 40, 41], [4, 40, 41], [9, 40,
                    41], [12, 40, 41]]
                  else
                    [[13, 40, 41], [27, 40, 41], [36, 40, 41], [39, 40, 41], [40, 40, 41], [0, 41, 41], [1, 41,
                    41], [2, 41, 41]]
                else
                  if b < 172 then
                    [[3, 41, 41], [4, 41, 41], [5, 41, 41], [9, 41, 41], [12, 41, 41], [13, 41, 41], [14, 41,
                    41], [27, 41, 41]]
                  else
                    [[36, 41, 41], [39, 41, 41], [40, 41, 41], [41, 41, 41], [0, 0, 42], [0, 3, 42], [0, 6, 42],
                    [0, 9, 42]]
      else
        if b < 202 then
          if b < 187 then
            if b < 180 then
              if b < 176 then
                if b < 174 then
                  [[9, 9, 42], [0, 12, 42], [3, 12, 42], [9, 12, 42], [12, 12, 42], [0, 15, 42], [3, 15, 42],
                  [6, 15, 42]]
                else
                  if b < 175 then
                    [[9, 15, 42], [12, 15, 42], [15, 15, 42], [0, 27, 42], [0, 36, 42], [9, 36, 42], [27, 36,
                    42], [36, 36, 42]]
                  else
                    [[0, 39, 42], [3, 39, 42], [9, 39, 42], [12, 39, 42], [27, 39, 42], [36, 39, 42], [39, 39,
                    42], [0, 42, 42]]
              else
                if b < 178 then
                  if b < 177 then
                    [[3, 42, 42], [6, 42, 42], [9, 42, 42], [12, 42, 42], [15, 42, 42], [27, 42, 42], [36, 42,
                    42], [39, 42, 42]]
                  else
                    [[42, 42, 42], [0, 0, 43], [0, 1, 43], [0, 3, 43], [0, 4, 43], [1, 4, 43], [0, 6, 43], [0,
                    7, 43]]
                else
                  if b < 179 then
                    [[1, 7, 43], [0, 9, 43], [0, 12, 43], [3, 12, 43], [9, 12, 43], [12, 12, 43], [0, 13, 43],
                    [1, 13, 43]]
                  else
                    [[3, 13, 43], [4, 13, 43], [9, 13, 43], [12, 13, 43], [13, 13, 43], [0, 15, 43], [3, 15,
                    43], [6, 15, 43]]
            else
              if b < 183 then
                if b < 181 then
                  [[9, 15, 43], [12, 15, 43], [15, 15, 43], [0, 16, 43], [1, 16, 43], [3, 16, 43], [4, 16, 43],
                  [6, 16, 43]]
                else
                  if b < 182 then
                    [[7, 16, 43], [9, 16, 43], [12, 16, 43], [13, 16, 43], [15, 16, 43], [16, 16, 43], [0, 27,
                    43], [0, 36, 43]]
                  else
                    [[27, 36, 43], [0, 39, 43], [3, 39, 43], [9, 39, 43], [12, 39, 43], [27, 39, 43], [36, 39,
                    43], [39, 39, 43]]
              else
                if b < 185 then
                  if b < 184 then
                    [[0, 40, 43], [1, 40, 43], [3, 40, 43], [4, 40, 43], [9, 40, 43], [12, 40, 43], [13, 40,
                    43], [27, 40, 43]]
                  else
                    [[36, 40, 43], [39, 40, 43], [40, 40, 43], [0, 42, 43], [3, 42, 43], [6, 42, 43], [9, 42,
                    43], [12, 42, 43]]
                else
                  if b < 186 then
                    [[15, 42, 43], [27, 42, 43], [36, 42, 43], [39, 42, 43], [42, 42, 43], [0, 43, 43], [1, 43,
                    43], [3, 43, 43]]
                  else
                    [[4, 43, 43], [6, 43, 43], [7, 43, 43], [9, 43, 43], [12, 43, 43], [13, 43, 43], [15, 43,
                    43], [16, 43, 43]]
          else
            if b < 194 then
              if b < 190 then
                if b < 188 then
                  [[27, 43, 43], [36, 43, 43], [39, 43, 43], [40, 43, 43], [42, 43, 43], [43, 43, 43], [0, 0,
                  44], [0, 1, 44]]
                else
                  if b < 189 then
                    [[0, 2, 44], [0, 3, 44], [0, 4, 44], [1, 4, 44], [0, 5, 44], [1, 5, 44], [2, 5, 44], [0, 6,
                    44]]
                  else
                    [[0, 7, 44], [1, 7, 44], [0, 8, 44], [1, 8, 44], [2, 8, 44], [0, 9, 44], [0, 12, 44], [3,
                    12, 44]]
              else
                if b < 192 then
                  if b < 191 then
                    [[9, 12, 44], [12, 12, 44], [0, 13, 44], [1, 13, 44], [3, 13, 44], [4, 13, 44], [9, 13, 44],
                    [12, 13, 44]]
                  else
                    [[13, 13, 44], [0, 14, 44], [1, 14, 44], [2, 14, 44], [3, 14, 44], [4, 14, 44], [5, 14, 44],
                    [9, 14, 44]]
                else
                  if b < 193 then
                    [[12, 14, 44], [13, 14, 44], [14, 14, 44], [0, 15, 44], [3, 15, 44], [6, 15, 44], [9, 15,
                    44], [12, 15, 44]]
                  else
                    [[15, 15, 44], [0, 16, 44], [1, 16, 44], [3, 16, 44], [4, 16, 44], [6, 16, 44], [7, 16, 44],
                    [9, 16, 44]]
            else
              if b < 198 then
                if b < 196 then
                  if b < 195 then
                    [[12, 16, 44], [13, 16, 44], [15, 16, 44], [16, 16, 44], [0, 17, 44], [1, 17, 44], [2, 17,
                    44], [3, 17, 44]]
                  else
                    [[4, 17, 44], [5, 17, 44], [6, 17, 44], [7, 17, 44], [8, 17, 44], [9, 17, 44], [12, 17, 44],
                    [13, 17, 44]]
                else
                  if b < 197 then
                    [[14, 17, 44], [15, 17, 44], [16, 17, 44], [17, 17, 44], [0, 27, 44], [0, 36, 44], [27, 36,
                    44], [0, 39, 44]]
                  else
                    [[3, 39, 44], [9, 39, 44], [12, 39, 44], [27, 39, 44], [36, 39, 44], [39, 39, 44], [0, 40,
                    44], [1, 40, 44]]
              else
                if b < 200 then
                  if b < 199 then
                    [[3, 40, 44], [4, 40, 44], [9, 40, 44], [12, 40, 44], [13, 40, 44], [27, 40, 44], [36, 40,
                    44], [39, 40, 44]]
                  else
                    [[40, 40, 44], [0, 41, 44], [1, 41, 44], [2, 41, 44], [3, 41, 44], [4, 41, 44], [5, 41, 44],
                    [9, 41, 44]]
                else
                  if b < 201 then
                    [[12, 41, 44], [13, 41, 44], [14, 41, 44], [27, 41, 44], [36, 41, 44], [39, 41, 44], [40,
                    41, 44], [41, 41, 44]]
                  else
                    [[0, 42, 44], [3, 42, 44], [6, 42, 44], [9, 42, 44], [12, 42, 44], [15, 42, 44], [27, 42,
                    44], [36, 42, 44]]
        else
          if b < 216 then
            if b < 209 then
              if b < 205 then
                if b < 203 then
                  [[39, 42, 44], [42, 42, 44], [0, 43, 44], [1, 43, 44], [3, 43, 44], [4, 43, 44], [6, 43, 44],
                  [7, 43, 44]]
                else
                  if b < 204 then
                    [[9, 43, 44], [12, 43, 44], [13, 43, 44], [15, 43, 44], [16, 43, 44], [27, 43, 44], [36, 43,
                    44], [39, 43, 44]]
                  else
                    [[40, 43, 44], [42, 43, 44], [43, 43, 44], [0, 44, 44], [1, 44, 44], [2, 44, 44], [3, 44,
                    44], [4, 44, 44]]
              else
                if b < 207 then
                  if b < 206 then
                    [[5, 44, 44], [6, 44, 44], [7, 44, 44], [8, 44, 44], [9, 44, 44], [12, 44, 44], [13, 44,
                    44], [14, 44, 44]]
                  else
                    [[15, 44, 44], [16, 44, 44], [17, 44, 44], [27, 44, 44], [36, 44, 44], [39, 44, 44], [40,
                    44, 44], [41, 44, 44]]
                else
                  if b < 208 then
                    [[42, 44, 44], [43, 44, 44], [44, 44, 44], [0, 0, 45], [0, 9, 45], [9, 9, 45], [0, 18, 45],
                    [9, 18, 45]]
                  else
                    [[18, 18, 45], [0, 27, 45], [27, 27, 45], [0, 36, 45], [9, 36, 45], [27, 36, 45], [36, 36,
                    45], [0, 45, 45]]
            else
              if b < 212 then
                if b < 210 then
                  [[9, 45, 45], [18, 45, 45], [27, 45, 45], [36, 45, 45], [45, 45, 45], [0, 0, 48], [0, 3, 48],
                  [0, 9, 48]]
                else
                  if b < 211 then
                    [[9, 9, 48], [0, 12, 48], [3, 12, 48], [9, 12, 48], [12, 12, 48], [0, 18, 48], [9, 18, 48],
                    [18, 18, 48]]
                  else
                    [[0, 21, 48], [3, 21, 48], [9, 21, 48], [12, 21, 48], [18, 21, 48], [21, 21, 48], [0, 27,
                    48], [0, 36, 48]]
              else
                if b < 214 then
                  if b < 213 then
                    [[9, 36, 48], [27, 36, 48], [36, 36, 48], [0, 39, 48], [3, 39, 48], [9, 39, 48], [12, 39,
                    48], [27, 39, 48]]
                  else
                    [[36, 39, 48], [39, 39, 48], [0, 45, 48], [9, 45, 48], [18, 45, 48], [27, 45, 48], [36, 45,
                    48], [45, 45, 48]]
                else
                  if b < 215 then
                    [[0, 48, 48], [3, 48, 48], [9, 48, 48], [12, 48, 48], [18, 48, 48], [21, 48, 48], [27, 48,
                    48], [36, 48, 48]]
                  else
                    [[39, 48, 48], [45, 48, 48], [48, 48, 48], [0, 0, 49], [0, 1, 49], [0, 3, 49], [0, 4, 49],
                    [1, 4, 49]]
          else
            if b < 223 then
              if b < 219 then
                if b < 217 then
                  [[0, 9, 49], [0, 12, 49], [3, 12, 49], [9, 12, 49], [12, 12, 49], [0, 13, 49], [1, 13, 49],
                  [3, 13, 49]]
                else
                  if b < 218 then
                    [[4, 13, 49], [9, 13, 49], [12, 13, 49], [13, 13, 49], [0, 18, 49], [0, 21, 49], [3, 21,
                    49], [9, 21, 49]]
                  else
                    [[12, 21, 49], [18, 21, 49], [21, 21, 49], [0, 22, 49], [1, 22, 49], [3, 22, 49], [4, 22,
                    49], [9, 22, 49]]
              else
                if b < 221 then
                  if b < 220 then
                    [[12, 22, 49], [13, 22, 49], [18, 22, 49], [21, 22, 49], [22, 22, 49], [0, 27, 49], [0, 36,
                    49], [27, 36, 49]]
                  else
                    [[0, 39, 49], [3, 39, 49], [9, 39, 49], [12, 39, 49], [27, 39, 49], [36, 39, 49], [39, 39,
                    49], [0, 40, 49]]
                else
                  if b < 222 then
                    [[1, 40, 49], [3, 40, 49], [4, 40, 49], [9, 40, 49], [12, 40, 49], [13, 40, 49], [27, 40,
                    49], [36, 40, 49]]
                  else
                    [[39, 40, 49], [40, 40, 49], [0, 45, 49], [27, 45, 49], [0, 48, 49], [3, 48, 49], [9, 48,
                    49], [12, 48, 49]]
            else
              if b < 227 then
                if b < 225 then
                  if b < 224 then
                    [[18, 48, 49], [21, 48, 49], [27, 48, 49], [36, 48, 49], [39, 48, 49], [45, 48, 49], [48,
                    48, 49], [0, 49, 49]]
                  else
                    [[1, 49, 49], [3, 49, 49], [4, 49, 49], [9, 49, 49], [12, 49, 49], [13, 49, 49], [18, 49,
                    49], [21, 49, 49]]
                else
                  if b < 226 then
                    [[22, 49, 49], [27, 49, 49], [36, 49, 49], [39, 49, 49], [40, 49, 49], [45, 49, 49], [48,
                    49, 49], [49, 49, 49]]
                  else
                    [[0, 0, 51], [0, 3, 51], [0, 6, 51], [0, 9, 51], [9, 9, 51], [0, 12, 51], [3, 12, 51], [9,
                    12, 51]]
              else
                if b < 229 then
                  if b < 228 then
                    [[12, 12, 51], [0, 15, 51], [3, 15, 51], [6, 15, 51], [9, 15, 51], [12, 15, 51], [15, 15,
                    51], [0, 18, 51]]
                  else
                    [[9, 18, 51], [18, 18, 51], [0, 21, 51], [3, 21, 51], [9, 21, 51], [12, 21, 51], [18, 21,
                    51], [21, 21, 51]]
                else
                  if b < 230 then
                    [[0, 24, 51], [3, 24, 51], [6, 24, 51], [9, 24, 51], [12, 24, 51], [15, 24, 51], [18, 24,
                    51], [21, 24, 51]]
                  else
                    [[24, 24, 51], [0, 27, 51], [0, 36, 51], [9, 36, 51], [27, 36, 51], [36, 36, 51], [0, 39,
                    51], [3, 39, 51]]
  else
    if b < 346 then
      if b < 288 then
        if b < 259 then
          if b < 245 then
            if b < 238 then
              if b < 234 then
                if b < 232 then
                  [[9, 39, 51], [12, 39, 51], [27, 39, 51], [36, 39, 51], [39, 39, 51], [0, 42, 51], [3, 42,
                  51], [6, 42, 51]]
                else
                  if b < 233 then
                    [[9, 42, 51], [12, 42, 51], [15, 42, 51], [27, 42, 51], [36, 42, 51], [39, 42, 51], [42, 42,
                    51], [0, 45, 51]]
                  else
                    [[9, 45, 51], [18, 45, 51], [27, 45, 51], [36, 45, 51], [45, 45, 51], [0, 48, 51], [3, 48,
                    51], [9, 48, 51]]
              else
                if b < 236 then
                  if b < 235 then
                    [[12, 48, 51], [18, 48, 51], [21, 48, 51], [27, 48, 51], [36, 48, 51], [39, 48, 51], [45,
                    48, 51], [48, 48, 51]]
                  else
                    [[0, 51, 51], [3, 51, 51], [6, 51, 51], [9, 51, 51], [12, 51, 51], [15, 51, 51], [18, 51,
                    51], [21, 51, 51]]
                else
                  if b < 237 then
                    [[24, 51, 51], [27, 51, 51], [36, 51, 51], [39, 51, 51], [42, 51, 51], [45, 51, 51], [48,
                    51, 51], [51, 51, 51]]
                  else
                    [[0, 0, 52], [0, 1, 52], [0, 3, 52], [0, 4, 52], [1, 4, 52], [0, 6, 52], [0, 7, 52], [1, 7,
                    52]]
            else
              if b < 241 then
                if b < 239 then
                  [[0, 9, 52], [0, 12, 52], [3, 12, 52], [9, 12, 52], [12, 12, 52], [0, 13, 52], [1, 13, 52],
                  [3, 13, 52]]
                else
                  if b < 240 then
                    [[4, 13, 52], [9, 13, 52], [12, 13, 52], [13, 13, 52], [0, 15, 52], [3, 15, 52], [6, 15,
                    52], [9, 15, 52]]
                  else
                    [[12, 15, 52], [15, 15, 52], [0, 16, 52], [1, 16, 52], [3, 16, 52], [4, 16, 52], [6, 16,
                    52], [7, 16, 52]]
              else
                if b < 243 then
                  if b < 242 then
                    [[9, 16, 52], [12, 16, 52], [13, 16, 52], [15, 16, 52], [16, 16, 52], [0, 18, 52], [0, 21,
                    52], [3, 21, 52]]
                  else
                    [[9, 21, 52], [12, 21, 52], [18, 21, 52], [21, 21, 52], [0, 22, 52], [1, 22, 52], [3, 22,
                    52], [4, 22, 52]]
                else
                  if b < 244 then
                    [[9, 22, 52], [12, 22, 52], [13, 22, 52], [18, 22, 52], [21, 22, 52], [22, 22, 52], [0, 24,
                    52], [3, 24, 52]]
                  else
                    [[6, 24, 52], [9, 24, 52], [12, 24, 52], [15, 24, 52], [18, 24, 52], [21, 24, 52], [24, 24,
                    52], [0, 25, 52]]
          else
            if b < 252 then
              if b < 248 then
                if b < 246 then
                  [[1, 25, 52], [3, 25, 52], [4, 25, 52], [6, 25, 52], [7, 25, 52], [9, 25, 52], [12, 25, 52],
                  [13, 25, 52]]
                else
                  if b < 247 then
                    [[15, 25, 52], [16, 25, 52], [18, 25, 52], [21, 25, 52], [22, 25, 52], [24, 25, 52], [25,
                    25, 52], [0, 27, 52]]
                  else
                    [[0, 36, 52], [27, 36, 52], [0, 39, 52], [3, 39, 52], [9, 39, 52], [12, 39, 52], [27, 39,
                    52], [36, 39, 52]]
              else
                if b < 250 then
                  if b < 249 then
                    [[39, 39, 52], [0, 40, 52], [1, 40, 52], [3, 40, 52], [4, 40, 52], [9, 40, 52], [12, 40,
                    52], [13, 40, 52]]
                  else
                    [[27, 40, 52], [36, 40, 52], [39, 40, 52], [40, 40, 52], [0, 42, 52], [3, 42, 52], [6, 42,
                    52], [9, 42, 52]]
                else
                  if b < 251 then
                    [[12, 42, 52], [15, 42, 52], [27, 42, 52], [36, 42, 52], [39, 42, 52], [42, 42, 52], [0, 43,
                    52], [1, 43, 52]]
                  else
                    [[3, 43, 52], [4, 43, 52], [6, 43, 52], [7, 43, 52], [9, 43, 52], [12, 43, 52], [13, 43,
                    52], [15, 43, 52]]
            else
              if b < 255 then
                if b < 253 then
                  [[16, 43, 52], [27, 43, 52], [36, 43, 52], [39, 43, 52], [40, 43, 52], [42, 43, 52], [43, 43,
                  52], [0, 45, 52]]
                else
                  if b < 254 then
                    [[27, 45, 52], [0, 48, 52], [3, 48, 52], [9, 48, 52], [12, 48, 52], [18, 48, 52], [21, 48,
                    52], [27, 48, 52]]
                  else
                    [[36, 48, 52], [39, 48, 52], [45, 48, 52], [48, 48, 52], [0, 49, 52], [1, 49, 52], [3, 49,
                    52], [4, 49, 52]]
              else
                if b < 257 then
                  if b < 256 then
                    [[9, 49, 52], [12, 49, 52], [13, 49, 52], [18, 49, 52], [21, 49, 52], [22, 49, 52], [27, 49,
                    52], [36, 49, 52]]
                  else
                    [[39, 49, 52], [40, 49, 52], [45, 49, 52], [48, 49, 52], [49, 49, 52], [0, 51, 52], [3, 51,
                    52], [6, 51, 52]]
                else
                  if b < 258 then
                    [[9, 51, 52], [12, 51, 52], [15, 51, 52], [18, 51, 52], [21, 51, 52], [24, 51, 52], [27, 51,
                    52], [36, 51, 52]]
                  else
                    [[39, 51, 52], [42, 51, 52], [45, 51, 52], [48, 51, 52], [51, 51, 52], [0, 52, 52], [1, 52,
                    52], [3, 52, 52]]
        else
          if b < 273 then
            if b < 266 then
              if b < 262 then
                if b < 260 then
                  [[4, 52, 52], [6, 52, 52], [7, 52, 52], [9, 52, 52], [12, 52, 52], [13, 52, 52], [15, 52, 52],
                  [16, 52, 52]]
                else
                  if b < 261 then
                    [[18, 52, 52], [21, 52, 52], [22, 52, 52], [24, 52, 52], [25, 52, 52], [27, 52, 52], [36,
                    52, 52], [39, 52, 52]]
                  else
                    [[40, 52, 52], [42, 52, 52], [43, 52, 52], [45, 52, 52], [48, 52, 52], [49, 52, 52], [51,
                    52, 52], [52, 52, 52]]
              else
                if b < 264 then
                  if b < 263 then
                    [[0, 0, 53], [0, 1, 53], [0, 2, 53], [0, 3, 53], [0, 4, 53], [1, 4, 53], [0, 5, 53], [1, 5,
                    53]]
                  else
                    [[0, 6, 53], [0, 7, 53], [1, 7, 53], [0, 8, 53], [1, 8, 53], [2, 8, 53], [0, 9, 53], [0, 12,
                    53]]
                else
                  if b < 265 then
                    [[3, 12, 53], [9, 12, 53], [12, 12, 53], [0, 13, 53], [1, 13, 53], [3, 13, 53], [4, 13, 53],
                    [9, 13, 53]]
                  else
                    [[12, 13, 53], [13, 13, 53], [0, 14, 53], [1, 14, 53], [3, 14, 53], [4, 14, 53], [9, 14,
                    53], [12, 14, 53]]
            else
              if b < 269 then
                if b < 267 then
                  [[13, 14, 53], [0, 15, 53], [3, 15, 53], [6, 15, 53], [9, 15, 53], [12, 15, 53], [15, 15, 53],
                  [0, 16, 53]]
                else
                  if b < 268 then
                    [[1, 16, 53], [3, 16, 53], [4, 16, 53], [6, 16, 53], [7, 16, 53], [9, 16, 53], [12, 16, 53],
                    [13, 16, 53]]
                  else
                    [[15, 16, 53], [16, 16, 53], [0, 17, 53], [1, 17, 53], [2, 17, 53], [3, 17, 53], [4, 17,
                    53], [5, 17, 53]]
              else
                if b < 271 then
                  if b < 270 then
                    [[6, 17, 53], [7, 17, 53], [8, 17, 53], [9, 17, 53], [12, 17, 53], [13, 17, 53], [14, 17,
                    53], [15, 17, 53]]
                  else
                    [[16, 17, 53], [17, 17, 53], [0, 18, 53], [0, 21, 53], [3, 21, 53], [9, 21, 53], [12, 21,
                    53], [0, 22, 53]]
                else
                  if b < 272 then
                    [[1, 22, 53], [3, 22, 53], [4, 22, 53], [9, 22, 53], [12, 22, 53], [13, 22, 53], [0, 24,
                    53], [3, 24, 53]]
                  else
                    [[6, 24, 53], [9, 24, 53], [12, 24, 53], [15, 24, 53], [18, 24, 53], [21, 24, 53], [24, 24,
                    53], [0, 25, 53]]
          else
            if b < 280 then
              if b < 276 then
                if b < 274 then
                  [[1, 25, 53], [3, 25, 53], [4, 25, 53], [6, 25, 53], [7, 25, 53], [9, 25, 53], [12, 25, 53],
                  [13, 25, 53]]
                else
                  if b < 275 then
                    [[15, 25, 53], [16, 25, 53], [18, 25, 53], [21, 25, 53], [22, 25, 53], [24, 25, 53], [25,
                    25, 53], [0, 26, 53]]
                  else
                    [[1, 26, 53], [2, 26, 53], [3, 26, 53], [4, 26, 53], [5, 26, 53], [6, 26, 53], [7, 26, 53],
                    [8, 26, 53]]
              else
                if b < 278 then
                  if b < 277 then
                    [[9, 26, 53], [12, 26, 53], [13, 26, 53], [14, 26, 53], [15, 26, 53], [16, 26, 53], [17, 26,
                    53], [18, 26, 53]]
                  else
                    [[21, 26, 53], [22, 26, 53], [24, 26, 53], [25, 26, 53], [26, 26, 53], [0, 27, 53], [0, 36,
                    53], [27, 36, 53]]
                else
                  if b < 279 then
                    [[0, 39, 53], [3, 39, 53], [9, 39, 53], [12, 39, 53], [27, 39, 53], [36, 39, 53], [39, 39,
                    53], [0, 40, 53]]
                  else
                    [[1, 40, 53], [3, 40, 53], [4, 40, 53], [9, 40, 53], [12, 40, 53], [13, 40, 53], [27, 40,
                    53], [36, 40, 53]]
            else
              if b < 284 then
                if b < 282 then
                  if b < 281 then
                    [[39, 40, 53], [40, 40, 53], [0, 41, 53], [1, 41, 53], [3, 41, 53], [4, 41, 53], [9, 41,
                    53], [12, 41, 53]]
                  else
                    [[13, 41, 53], [27, 41, 53], [36, 41, 53], [39, 41, 53], [40, 41, 53], [0, 42, 53], [3, 42,
                    53], [6, 42, 53]]
                else
                  if b < 283 then
                    [[9, 42, 53], [12, 42, 53], [15, 42, 53], [27, 42, 53], [36, 42, 53], [39, 42, 53], [42, 42,
                    53], [0, 43, 53]]
                  else
                    [[1, 43, 53], [3, 43, 53], [4, 43, 53], [6, 43, 53], [7, 43, 53], [9, 43, 53], [12, 43, 53],
                    [13, 43, 53]]
              else
                if b < 286 then
                  if b < 285 then
                    [[15, 43, 53], [16, 43, 53], [27, 43, 53], [36, 43, 53], [39, 43, 53], [40, 43, 53], [42,
                    43, 53], [43, 43, 53]]
                  else
                    [[0, 44, 53], [1, 44, 53], [2, 44, 53], [3, 44, 53], [4, 44, 53], [5, 44, 53], [6, 44, 53],
                    [7, 44, 53]]
                else
                  if b < 287 then
                    [[8, 44, 53], [9, 44, 53], [12, 44, 53], [13, 44, 53], [14, 44, 53], [15, 44, 53], [16, 44,
                    53], [17, 44, 53]]
                  else
                    [[27, 44, 53], [36, 44, 53], [39, 44, 53], [40, 44, 53], [41, 44, 53], [42, 44, 53], [43,
                    44, 53], [44, 44, 53]]
      else
        if b < 317 then
          if b < 302 then
            if b < 295 then
              if b < 291 then
                if b < 289 then
                  [[0, 45, 53], [27, 45, 53], [0, 48, 53], [3, 48, 53], [9, 48, 53], [12, 48, 53], [27, 48, 53],
                  [36, 48, 53]]
                else
                  if b < 290 then
                    [[39, 48, 53], [0, 49, 53], [1, 49, 53], [3, 49, 53], [4, 49, 53], [9, 49, 53], [12, 49,
                    53], [13, 49, 53]]
                  else
                    [[27, 49, 53], [36, 49, 53], [39, 49, 53], [40, 49, 53], [0, 51, 53], [3, 51, 53], [6, 51,
                    53], [9, 51, 53]]
              else
                if b < 293 then
                  if b < 292 then
                    [[12, 51, 53], [15, 51, 53], [18, 51, 53], [21, 51, 53], [24, 51, 53], [27, 51, 53], [36,
                    51, 53], [39, 51, 53]]
                  else
                    [[42, 51, 53], [45, 51, 53], [48, 51, 53], [51, 51, 53], [0, 52, 53], [1, 52, 53], [3, 52,
                    53], [4, 52, 53]]
                else
                  if b < 294 then
                    [[6, 52, 53], [7, 52, 53], [9, 52, 53], [12, 52, 53], [13, 52, 53], [15, 52, 53], [16, 52,
                    53], [18, 52, 53]]
                  else
                    [[21, 52, 53], [22, 52, 53], [24, 52, 53], [25, 52, 53], [27, 52, 53], [36, 52, 53], [39,
                    52, 53], [40, 52, 53]]
            else
              if b < 298 then
                if b < 296 then
                  [[42, 52, 53], [43, 52, 53], [45, 52, 53], [48, 52, 53], [49, 52, 53], [51, 52, 53], [52, 52,
                  53], [0, 53, 53]]
                else
                  if b < 297 then
                    [[1, 53, 53], [2, 53, 53], [3, 53, 53], [4, 53, 53], [5, 53, 53], [6, 53, 53], [7, 53, 53],
                    [8, 53, 53]]
                  else
                    [[9, 53, 53], [12, 53, 53], [13, 53, 53], [14, 53, 53], [15, 53, 53], [16, 53, 53], [17, 53,
                    53], [18, 53, 53]]
              else
                if b < 300 then
                  if b < 299 then
                    [[21, 53, 53], [22, 53, 53], [24, 53, 53], [25, 53, 53], [26, 53, 53], [27, 53, 53], [36,
                    53, 53], [39, 53, 53]]
                  else
                    [[40, 53, 53], [41, 53, 53], [42, 53, 53], [43, 53, 53], [44, 53, 53], [45, 53, 53], [48,
                    53, 53], [49, 53, 53]]
                else
                  if b < 301 then
                    [[51, 53, 53], [52, 53, 53], [53, 53, 53], [0, 0, 54], [0, 27, 54], [27, 27, 54], [0, 54,
                    54], [27, 54, 54]]
                  else
                    [[54, 54, 54], [0, 0, 63], [0, 9, 63], [9, 9, 63], [0, 27, 63], [27, 27, 63], [0, 36, 63],
                    [9, 36, 63]]
          else
            if b < 309 then
              if b < 305 then
                if b < 303 then
                  [[27, 36, 63], [36, 36, 63], [0, 54, 63], [27, 54, 63], [54, 54, 63], [0, 63, 63], [9, 63,
                  63], [27, 63, 63]]
                else
                  if b < 304 then
                    [[36, 63, 63], [54, 63, 63], [63, 63, 63], [0, 0, 66], [0, 3, 66], [0, 9, 66], [9, 9, 66],
                    [0, 12, 66]]
                  else
                    [[3, 12, 66], [9, 12, 66], [12, 12, 66], [0, 27, 66], [0, 36, 66], [9, 36, 66], [27, 36,
                    66], [36, 36, 66]]
              else
                if b < 307 then
                  if b < 306 then
                    [[0, 39, 66], [3, 39, 66], [9, 39, 66], [12, 39, 66], [27, 39, 66], [36, 39, 66], [39, 39,
                    66], [0, 54, 66]]
                  else
                    [[0, 63, 66], [9, 63, 66], [27, 63, 66], [36, 63, 66], [54, 63, 66], [63, 63, 66], [0, 66,
                    66], [3, 66, 66]]
                else
                  if b < 308 then
                    [[9, 66, 66], [12, 66, 66], [27, 66, 66], [36, 66, 66], [39, 66, 66], [54, 66, 66], [63, 66,
                    66], [66, 66, 66]]
                  else
                    [[0, 0, 67], [0, 1, 67], [0, 3, 67], [0, 4, 67], [1, 4, 67], [0, 9, 67], [0, 12, 67], [3,
                    12, 67]]
            else
              if b < 313 then
                if b < 311 then
                  if b < 310 then
                    [[9, 12, 67], [12, 12, 67], [0, 13, 67], [1, 13, 67], [3, 13, 67], [4, 13, 67], [9, 13, 67],
                    [12, 13, 67]]
                  else
                    [[13, 13, 67], [0, 27, 67], [0, 36, 67], [27, 36, 67], [0, 39, 67], [3, 39, 67], [9, 39,
                    67], [12, 39, 67]]
                else
                  if b < 312 then
                    [[27, 39, 67], [36, 39, 67], [39, 39, 67], [0, 40, 67], [1, 40, 67], [3, 40, 67], [4, 40,
                    67], [9, 40, 67]]
                  else
                    [[12, 40, 67], [13, 40, 67], [27, 40, 67], [36, 40, 67], [39, 40, 67], [40, 40, 67], [0, 54,
                    67], [0, 63, 67]]
              else
                if b < 315 then
                  if b < 314 then
                    [[27, 63, 67], [54, 63, 67], [0, 66, 67], [3, 66, 67], [9, 66, 67], [12, 66, 67], [27, 66,
                    67], [36, 66, 67]]
                  else
                    [[39, 66, 67], [54, 66, 67], [63, 66, 67], [66, 66, 67], [0, 67, 67], [1, 67, 67], [3, 67,
                    67], [4, 67, 67]]
                else
                  if b < 316 then
                    [[9, 67, 67], [12, 67, 67], [13, 67, 67], [27, 67, 67], [36, 67, 67], [39, 67, 67], [40, 67,
                    67], [54, 67, 67]]
                  else
                    [[63, 67, 67], [66, 67, 67], [67, 67, 67], [0, 0, 72], [0, 9, 72], [9, 9, 72], [0, 18, 72],
                    [9, 18, 72]]
        else
          if b < 331 then
            if b < 324 then
              if b < 320 then
                if b < 318 then
                  [[18, 18, 72], [0, 27, 72], [27, 27, 72], [0, 36, 72], [9, 36, 72], [27, 36, 72], [36, 36,
                  72], [0, 45, 72]]
                else
                  if b < 319 then
                    [[9, 45, 72], [18, 45, 72], [27, 45, 72], [36, 45, 72], [45, 45, 72], [0, 54, 72], [27, 54,
                    72], [54, 54, 72]]
                  else
                    [[0, 63, 72], [9, 63, 72], [27, 63, 72], [36, 63, 72], [54, 63, 72], [63, 63, 72], [0, 72,
                    72], [9, 72, 72]]
              else
                if b < 322 then
                  if b < 321 then
                    [[18, 72, 72], [27, 72, 72], [36, 72, 72], [45, 72, 72], [54, 72, 72], [63, 72, 72], [72,
                    72, 72], [0, 0, 75]]
                  else
                    [[0, 3, 75], [0, 9, 75], [9, 9, 75], [0, 12, 75], [3, 12, 75], [9, 12, 75], [12, 12, 75],
                    [0, 18, 75]]
                else
                  if b < 323 then
                    [[9, 18, 75], [18, 18, 75], [0, 21, 75], [3, 21, 75], [9, 21, 75], [12, 21, 75], [18, 21,
                    75], [21, 21, 75]]
                  else
                    [[0, 27, 75], [0, 36, 75], [9, 36, 75], [27, 36, 75], [36, 36, 75], [0, 39, 75], [3, 39,
                    75], [9, 39, 75]]
            else
              if b < 327 then
                if b < 325 then
                  [[12, 39, 75], [27, 39, 75], [36, 39, 75], [39, 39, 75], [0, 45, 75], [9, 45, 75], [18, 45,
                  75], [27, 45, 75]]
                else
                  if b < 326 then
                    [[36, 45, 75], [45, 45, 75], [0, 48, 75], [3, 48, 75], [9, 48, 75], [12, 48, 75], [18, 48,
                    75], [21, 48, 75]]
                  else
                    [[27, 48, 75], [36, 48, 75], [39, 48, 75], [45, 48, 75], [48, 48, 75], [0, 54, 75], [0, 63,
                    75], [9, 63, 75]]
              else
                if b < 329 then
                  if b < 328 then
                    [[27, 63, 75], [36, 63, 75], [54, 63, 75], [63, 63, 75], [0, 66, 75], [3, 66, 75], [9, 66,
                    75], [12, 66, 75]]
                  else
                    [[27, 66, 75], [36, 66, 75], [39, 66, 75], [54, 66, 75], [63, 66, 75], [66, 66, 75], [0, 72,
                    75], [9, 72, 75]]
                else
                  if b < 330 then
                    [[18, 72, 75], [27, 72, 75], [36, 72, 75], [45, 72, 75], [54, 72, 75], [63, 72, 75], [72,
                    72, 75], [0, 75, 75]]
                  else
                    [[3, 75, 75], [9, 75, 75], [12, 75, 75], [18, 75, 75], [21, 75, 75], [27, 75, 75], [36, 75,
                    75], [39, 75, 75]]
          else
            if b < 338 then
              if b < 334 then
                if b < 332 then
                  [[45, 75, 75], [48, 75, 75], [54, 75, 75], [63, 75, 75], [66, 75, 75], [72, 75, 75], [75, 75,
                  75], [0, 0, 76]]
                else
                  if b < 333 then
                    [[0, 1, 76], [0, 3, 76], [0, 4, 76], [1, 4, 76], [0, 9, 76], [0, 12, 76], [3, 12, 76], [9,
                    12, 76]]
                  else
                    [[12, 12, 76], [0, 13, 76], [1, 13, 76], [3, 13, 76], [4, 13, 76], [9, 13, 76], [12, 13,
                    76], [13, 13, 76]]
              else
                if b < 336 then
                  if b < 335 then
                    [[0, 18, 76], [0, 21, 76], [3, 21, 76], [9, 21, 76], [12, 21, 76], [18, 21, 76], [21, 21,
                    76], [0, 22, 76]]
                  else
                    [[1, 22, 76], [3, 22, 76], [4, 22, 76], [9, 22, 76], [12, 22, 76], [13, 22, 76], [18, 22,
                    76], [21, 22, 76]]
                else
                  if b < 337 then
                    [[22, 22, 76], [0, 27, 76], [0, 36, 76], [27, 36, 76], [0, 39, 76], [3, 39, 76], [9, 39,
                    76], [12, 39, 76]]
                  else
                    [[27, 39, 76], [36, 39, 76], [39, 39, 76], [0, 40, 76], [1, 40, 76], [3, 40, 76], [4, 40,
                    76], [9, 40, 76]]
            else
              if b < 342 then
                if b < 340 then
                  if b < 339 then
                    [[12, 40, 76], [13, 40, 76], [27, 40, 76], [36, 40, 76], [39, 40, 76], [40, 40, 76], [0, 45,
                    76], [27, 45, 76]]
                  else
                    [[0, 48, 76], [3, 48, 76], [9, 48, 76], [12, 48, 76], [18, 48, 76], [21, 48, 76], [27, 48,
                    76], [36, 48, 76]]
                else
                  if b < 341 then
                    [[39, 48, 76], [45, 48, 76], [48, 48, 76], [0, 49, 76], [1, 49, 76], [3, 49, 76], [4, 49,
                    76], [9, 49, 76]]
                  else
                    [[12, 49, 76], [13, 49, 76], [18, 49, 76], [21, 49, 76], [22, 49, 76], [27, 49, 76], [36,
                    49, 76], [39, 49, 76]]
              else
                if b < 344 then
                  if b < 343 then
                    [[40, 49, 76], [45, 49, 76], [48, 49, 76], [49, 49, 76], [0, 54, 76], [0, 63, 76], [27, 63,
                    76], [54, 63, 76]]
                  else
                    [[0, 66, 76], [3, 66, 76], [9, 66, 76], [12, 66, 76], [27, 66, 76], [36, 66, 76], [39, 66,
                    76], [54, 66, 76]]
                else
                  if b < 345 then
                    [[63, 66, 76], [66, 66, 76], [0, 67, 76], [1, 67, 76], [3, 67, 76], [4, 67, 76], [9, 67,
                    76], [12, 67, 76]]
                  else
                    [[13, 67, 76], [27, 67, 76], [36, 67, 76], [39, 67, 76], [40, 67, 76], [54, 67, 76], [63,
                    67, 76], [66, 67, 76]]
    else
      if b < 404 then
        if b < 375 then
          if b < 360 then
            if b < 353 then
              if b < 349 then
                if b < 347 then
                  [[67, 67, 76], [0, 72, 76], [27, 72, 76], [54, 72, 76], [0, 75, 76], [3, 75, 76], [9, 75, 76],
                  [12, 75, 76]]
                else
                  if b < 348 then
                    [[18, 75, 76], [21, 75, 76], [27, 75, 76], [36, 75, 76], [39, 75, 76], [45, 75, 76], [48,
                    75, 76], [54, 75, 76]]
                  else
                    [[63, 75, 76], [66, 75, 76], [72, 75, 76], [75, 75, 76], [0, 76, 76], [1, 76, 76], [3, 76,
                    76], [4, 76, 76]]
              else
                if b < 351 then
                  if b < 350 then
                    [[9, 76, 76], [12, 76, 76], [13, 76, 76], [18, 76, 76], [21, 76, 76], [22, 76, 76], [27, 76,
                    76], [36, 76, 76]]
                  else
                    [[39, 76, 76], [40, 76, 76], [45, 76, 76], [48, 76, 76], [49, 76, 76], [54, 76, 76], [63,
                    76, 76], [66, 76, 76]]
                else
                  if b < 352 then
                    [[67, 76, 76], [72, 76, 76], [75, 76, 76], [76, 76, 76], [0, 0, 78], [0, 3, 78], [0, 6, 78],
                    [0, 9, 78]]
                  else
                    [[9, 9, 78], [0, 12, 78], [3, 12, 78], [9, 12, 78], [12, 12, 78], [0, 15, 78], [3, 15, 78],
                    [9, 15, 78]]
            else
              if b < 356 then
                if b < 354 then
                  [[12, 15, 78], [0, 18, 78], [9, 18, 78], [18, 18, 78], [0, 21, 78], [3, 21, 78], [9, 21, 78],
                  [12, 21, 78]]
                else
                  if b < 355 then
                    [[18, 21, 78], [21, 21, 78], [0, 24, 78], [3, 24, 78], [6, 24, 78], [9, 24, 78], [12, 24,
                    78], [15, 24, 78]]
                  else
                    [[18, 24, 78], [21, 24, 78], [24, 24, 78], [0, 27, 78], [0, 36, 78], [9, 36, 78], [27, 36,
                    78], [36, 36, 78]]
              else
                if b < 358 then
                  if b < 357 then
                    [[0, 39, 78], [3, 39, 78], [9, 39, 78], [12, 39, 78], [27, 39, 78], [36, 39, 78], [39, 39,
                    78], [0, 42, 78]]
                  else
                    [[3, 42, 78], [9, 42, 78], [12, 42, 78], [27, 42, 78], [36, 42, 78], [39, 42, 78], [0, 45,
                    78], [9, 45, 78]]
                else
                  if b < 359 then
                    [[18, 45, 78], [27, 45, 78], [36, 45, 78], [45, 45, 78], [0, 48, 78], [3, 48, 78], [9, 48,
                    78], [12, 48, 78]]
                  else
                    [[18, 48, 78], [21, 48, 78], [27, 48, 78], [36, 48, 78], [39, 48, 78], [45, 48, 78], [48,
                    48, 78], [0, 51, 78]]
          else
            if b < 367 then
              if b < 363 then
                if b < 361 then
                  [[3, 51, 78], [6, 51, 78], [9, 51, 78], [12, 51, 78], [15, 51, 78], [18, 51, 78], [21, 51,
                  78], [24, 51, 78]]
                else
                  if b < 362 then
                    [[27, 51, 78], [36, 51, 78], [39, 51, 78], [42, 51, 78], [45, 51, 78], [48, 51, 78], [51,
                    51, 78], [0, 54, 78]]
                  else
                    [[0, 63, 78], [9, 63, 78], [27, 63, 78], [36, 63, 78], [0, 66, 78], [3, 66, 78], [9, 66,
                    78], [12, 66, 78]]
              else
                if b < 365 then
                  if b < 364 then
                    [[27, 66, 78], [36, 66, 78], [39, 66, 78], [0, 72, 78], [9, 72, 78], [18, 72, 78], [27, 72,
                    78], [36, 72, 78]]
                  else
                    [[45, 72, 78], [54, 72, 78], [63, 72, 78], [72, 72, 78], [0, 75, 78], [3, 75, 78], [9, 75,
                    78], [12, 75, 78]]
                else
                  if b < 366 then
                    [[18, 75, 78], [21, 75, 78], [27, 75, 78], [36, 75, 78], [39, 75, 78], [45, 75, 78], [48,
                    75, 78], [54, 75, 78]]
                  else
                    [[63, 75, 78], [66, 75, 78], [72, 75, 78], [75, 75, 78], [0, 78, 78], [3, 78, 78], [6, 78,
                    78], [9, 78, 78]]
            else
              if b < 371 then
                if b < 369 then
                  if b < 368 then
                    [[12, 78, 78], [15, 78, 78], [18, 78, 78], [21, 78, 78], [24, 78, 78], [27, 78, 78], [36,
                    78, 78], [39, 78, 78]]
                  else
                    [[42, 78, 78], [45, 78, 78], [48, 78, 78], [51, 78, 78], [54, 78, 78], [63, 78, 78], [66,
                    78, 78], [72, 78, 78]]
                else
                  if b < 370 then
                    [[75, 78, 78], [78, 78, 78], [0, 0, 79], [0, 1, 79], [0, 3, 79], [0, 4, 79], [1, 4, 79], [0,
                    6, 79]]
                  else
                    [[0, 7, 79], [1, 7, 79], [0, 9, 79], [0, 12, 79], [3, 12, 79], [9, 12, 79], [12, 12, 79],
                    [0, 13, 79]]
              else
                if b < 373 then
                  if b < 372 then
                    [[1, 13, 79], [3, 13, 79], [4, 13, 79], [9, 13, 79], [12, 13, 79], [13, 13, 79], [0, 15,
                    79], [3, 15, 79]]
                  else
                    [[9, 15, 79], [12, 15, 79], [0, 16, 79], [1, 16, 79], [3, 16, 79], [4, 16, 79], [9, 16, 79],
                    [12, 16, 79]]
                else
                  if b < 374 then
                    [[13, 16, 79], [0, 18, 79], [0, 21, 79], [3, 21, 79], [9, 21, 79], [12, 21, 79], [18, 21,
                    79], [21, 21, 79]]
                  else
                    [[0, 22, 79], [1, 22, 79], [3, 22, 79], [4, 22, 79], [9, 22, 79], [12, 22, 79], [13, 22,
                    79], [18, 22, 79]]
        else
          if b < 389 then
            if b < 382 then
              if b < 378 then
                if b < 376 then
                  [[21, 22, 79], [22, 22, 79], [0, 24, 79], [3, 24, 79], [6, 24, 79], [9, 24, 79], [12, 24, 79],
                  [15, 24, 79]]
                else
                  if b < 377 then
                    [[18, 24, 79], [21, 24, 79], [24, 24, 79], [0, 25, 79], [1, 25, 79], [3, 25, 79], [4, 25,
                    79], [6, 25, 79]]
                  else
                    [[7, 25, 79], [9, 25, 79], [12, 25, 79], [13, 25, 79], [15, 25, 79], [16, 25, 79], [18, 25,
                    79], [21, 25, 79]]
              else
                if b < 380 then
                  if b < 379 then
                    [[22, 25, 79], [24, 25, 79], [25, 25, 79], [0, 27, 79], [0, 36, 79], [27, 36, 79], [0, 39,
                    79], [3, 39, 79]]
                  else
                    [[9, 39, 79], [12, 39, 79], [27, 39, 79], [36, 39, 79], [39, 39, 79], [0, 40, 79], [1, 40,
                    79], [3, 40, 79]]
                else
                  if b < 381 then
                    [[4, 40, 79], [9, 40, 79], [12, 40, 79], [13, 40, 79], [27, 40, 79], [36, 40, 79], [39, 40,
                    79], [40, 40, 79]]
                  else
                    [[0, 42, 79], [3, 42, 79], [9, 42, 79], [12, 42, 79], [27, 42, 79], [36, 42, 79], [39, 42,
                    79], [0, 43, 79]]
            else
              if b < 385 then
                if b < 383 then
                  [[1, 43, 79], [3, 43, 79], [4, 43, 79], [9, 43, 79], [12, 43, 79], [13, 43, 79], [27, 43, 79],
                  [36, 43, 79]]
                else
                  if b < 384 then
                    [[39, 43, 79], [40, 43, 79], [0, 45, 79], [27, 45, 79], [0, 48, 79], [3, 48, 79], [9, 48,
                    79], [12, 48, 79]]
                  else
                    [[18, 48, 79], [21, 48, 79], [27, 48, 79], [36, 48, 79], [39, 48, 79], [45, 48, 79], [48,
                    48, 79], [0, 49, 79]]
              else
                if b < 387 then
                  if b < 386 then
                    [[1, 49, 79], [3, 49, 79], [4, 49, 79], [9, 49, 79], [12, 49, 79], [13, 49, 79], [18, 49,
                    79], [21, 49, 79]]
                  else
                    [[22, 49, 79], [27, 49, 79], [36, 49, 79], [39, 49, 79], [40, 49, 79], [45, 49, 79], [48,
                    49, 79], [49, 49, 79]]
                else
                  if b < 388 then
                    [[0, 51, 79], [3, 51, 79], [6, 51, 79], [9, 51, 79], [12, 51, 79], [15, 51, 79], [18, 51,
                    79], [21, 51, 79]]
                  else
                    [[24, 51, 79], [27, 51, 79], [36, 51, 79], [39, 51, 79], [42, 51, 79], [45, 51, 79], [48,
                    51, 79], [51, 51, 79]]
          else
            if b < 396 then
              if b < 392 then
                if b < 390 then
                  [[0, 52, 79], [1, 52, 79], [3, 52, 79], [4, 52, 79], [6, 52, 79], [7, 52, 79], [9, 52, 79],
                  [12, 52, 79]]
                else
                  if b < 391 then
                    [[13, 52, 79], [15, 52, 79], [16, 52, 79], [18, 52, 79], [21, 52, 79], [22, 52, 79], [24,
                    52, 79], [25, 52, 79]]
                  else
                    [[27, 52, 79], [36, 52, 79], [39, 52, 79], [40, 52, 79], [42, 52, 79], [43, 52, 79], [45,
                    52, 79], [48, 52, 79]]
              else
                if b < 394 then
                  if b < 393 then
                    [[49, 52, 79], [51, 52, 79], [52, 52, 79], [0, 54, 79], [0, 63, 79], [27, 63, 79], [0, 66,
                    79], [3, 66, 79]]
                  else
                    [[9, 66, 79], [12, 66, 79], [27, 66, 79], [36, 66, 79], [39, 66, 79], [0, 67, 79], [1, 67,
                    79], [3, 67, 79]]
                else
                  if b < 395 then
                    [[4, 67, 79], [9, 67, 79], [12, 67, 79], [13, 67, 79], [27, 67, 79], [36, 67, 79], [39, 67,
                    79], [40, 67, 79]]
                  else
                    [[0, 72, 79], [27, 72, 79], [54, 72, 79], [0, 75, 79], [3, 75, 79], [9, 75, 79], [12, 75,
                    79], [18, 75, 79]]
            else
              if b < 400 then
                if b < 398 then
                  if b < 397 then
                    [[21, 75, 79], [27, 75, 79], [36, 75, 79], [39, 75, 79], [45, 75, 79], [48, 75, 79], [54,
                    75, 79], [63, 75, 79]]
                  else
                    [[66, 75, 79], [72, 75, 79], [75, 75, 79], [0, 76, 79], [1, 76, 79], [3, 76, 79], [4, 76,
                    79], [9, 76, 79]]
                else
                  if b < 399 then
                    [[12, 76, 79], [13, 76, 79], [18, 76, 79], [21, 76, 79], [22, 76, 79], [27, 76, 79], [36,
                    76, 79], [39, 76, 79]]
                  else
                    [[40, 76, 79], [45, 76, 79], [48, 76, 79], [49, 76, 79], [54, 76, 79], [63, 76, 79], [66,
                    76, 79], [67, 76, 79]]
              else
                if b < 402 then
                  if b < 401 then
                    [[72, 76, 79], [75, 76, 79], [76, 76, 79], [0, 78, 79], [3, 78, 79], [6, 78, 79], [9, 78,
                    79], [12, 78, 79]]
                  else
                    [[15, 78, 79], [18, 78, 79], [21, 78, 79], [24, 78, 79], [27, 78, 79], [36, 78, 79], [39,
                    78, 79], [42, 78, 79]]
                else
                  if b < 403 then
                    [[45, 78, 79], [48, 78, 79], [51, 78, 79], [54, 78, 79], [63, 78, 79], [66, 78, 79], [72,
                    78, 79], [75, 78, 79]]
                  else
                    [[78, 78, 79], [0, 79, 79], [1, 79, 79], [3, 79, 79], [4, 79, 79], [6, 79, 79], [7, 79, 79],
                    [9, 79, 79]]
      else
        if b < 433 then
          if b < 418 then
            if b < 411 then
              if b < 407 then
                if b < 405 then
                  [[12, 79, 79], [13, 79, 79], [15, 79, 79], [16, 79, 79], [18, 79, 79], [21, 79, 79], [22, 79,
                  79], [24, 79, 79]]
                else
                  if b < 406 then
                    [[25, 79, 79], [27, 79, 79], [36, 79, 79], [39, 79, 79], [40, 79, 79], [42, 79, 79], [43,
                    79, 79], [45, 79, 79]]
                  else
                    [[48, 79, 79], [49, 79, 79], [51, 79, 79], [52, 79, 79], [54, 79, 79], [63, 79, 79], [66,
                    79, 79], [67, 79, 79]]
              else
                if b < 409 then
                  if b < 408 then
                    [[72, 79, 79], [75, 79, 79], [76, 79, 79], [78, 79, 79], [79, 79, 79], [0, 0, 80], [0, 1,
                    80], [0, 2, 80]]
                  else
                    [[0, 3, 80], [0, 4, 80], [1, 4, 80], [0, 5, 80], [1, 5, 80], [0, 6, 80], [0, 7, 80], [1, 7,
                    80]]
                else
                  if b < 410 then
                    [[0, 8, 80], [1, 8, 80], [2, 8, 80], [0, 9, 80], [0, 12, 80], [3, 12, 80], [9, 12, 80], [12,
                    12, 80]]
                  else
                    [[0, 13, 80], [1, 13, 80], [3, 13, 80], [4, 13, 80], [9, 13, 80], [12, 13, 80], [13, 13,
                    80], [0, 14, 80]]
            else
              if b < 414 then
                if b < 412 then
                  [[1, 14, 80], [3, 14, 80], [4, 14, 80], [9, 14, 80], [12, 14, 80], [13, 14, 80], [0, 15, 80],
                  [3, 15, 80]]
                else
                  if b < 413 then
                    [[9, 15, 80], [12, 15, 80], [0, 16, 80], [1, 16, 80], [3, 16, 80], [4, 16, 80], [9, 16, 80],
                    [12, 16, 80]]
                  else
                    [[13, 16, 80], [0, 17, 80], [1, 17, 80], [2, 17, 80], [3, 17, 80], [4, 17, 80], [5, 17, 80],
                    [9, 17, 80]]
              else
                if b < 416 then
                  if b < 415 then
                    [[12, 17, 80], [13, 17, 80], [14, 17, 80], [0, 18, 80], [0, 21, 80], [3, 21, 80], [9, 21,
                    80], [12, 21, 80]]
                  else
                    [[0, 22, 80], [1, 22, 80], [3, 22, 80], [4, 22, 80], [9, 22, 80], [12, 22, 80], [13, 22,
                    80], [0, 24, 80]]
                else
                  if b < 417 then
                    [[3, 24, 80], [6, 24, 80], [9, 24, 80], [12, 24, 80], [15, 24, 80], [18, 24, 80], [21, 24,
                    80], [24, 24, 80]]
                  else
                    [[0, 25, 80], [1, 25, 80], [3, 25, 80], [4, 25, 80], [6, 25, 80], [7, 25, 80], [9, 25, 80],
                    [12, 25, 80]]
          else
            if b < 425 then
              if b < 421 then
                if b < 419 then
                  [[13, 25, 80], [15, 25, 80], [16, 25, 80], [18, 25, 80], [21, 25, 80], [22, 25, 80], [24, 25,
                  80], [25, 25, 80]]
                else
                  if b < 420 then
                    [[0, 26, 80], [1, 26, 80], [2, 26, 80], [3, 26, 80], [4, 26, 80], [5, 26, 80], [6, 26, 80],
                    [7, 26, 80]]
                  else
                    [[8, 26, 80], [9, 26, 80], [12, 26, 80], [13, 26, 80], [14, 26, 80], [15, 26, 80], [16, 26,
                    80], [17, 26, 80]]
              else
                if b < 423 then
                  if b < 422 then
                    [[18, 26, 80], [21, 26, 80], [22, 26, 80], [24, 26, 80], [25, 26, 80], [26, 26, 80], [0, 27,
                    80], [0, 36, 80]]
                  else
                    [[27, 36, 80], [0, 39, 80], [3, 39, 80], [9, 39, 80], [12, 39, 80], [27, 39, 80], [36, 39,
                    80], [39, 39, 80]]
                else
                  if b < 424 then
                    [[0, 40, 80], [1, 40, 80], [3, 40, 80], [4, 40, 80], [9, 40, 80], [12, 40, 80], [13, 40,
                    80], [27, 40, 80]]
                  else
                    [[36, 40, 80], [39, 40, 80], [40, 40, 80], [0, 41, 80], [1, 41, 80], [3, 41, 80], [4, 41,
                    80], [9, 41, 80]]
            else
              if b < 429 then
                if b < 427 then
                  if b < 426 then
                    [[12, 41, 80], [13, 41, 80], [27, 41, 80], [36, 41, 80], [39, 41, 80], [40, 41, 80], [0, 42,
                    80], [3, 42, 80]]
                  else
                    [[9, 42, 80], [12, 42, 80], [27, 42, 80], [36, 42, 80], [39, 42, 80], [0, 43, 80], [1, 43,
                    80], [3, 43, 80]]
                else
                  if b < 428 then
                    [[4, 43, 80], [9, 43, 80], [12, 43, 80], [13, 43, 80], [27, 43, 80], [36, 43, 80], [39, 43,
                    80], [40, 43, 80]]
                  else
                    [[0, 44, 80], [1, 44, 80], [2, 44, 80], [3, 44, 80], [4, 44, 80], [5, 44, 80], [9, 44, 80],
                    [12, 44, 80]]
              else
                if b < 431 then
                  if b < 430 then
                    [[13, 44, 80], [14, 44, 80], [27, 44, 80], [36, 44, 80], [39, 44, 80], [40, 44, 80], [41,
                    44, 80], [0, 45, 80]]
                  else
                    [[27, 45, 80], [0, 48, 80], [3, 48, 80], [9, 48, 80], [12, 48, 80], [27, 48, 80], [36, 48,
                    80], [39, 48, 80]]
                else
                  if b < 432 then
                    [[0, 49, 80], [1, 49, 80], [3, 49, 80], [4, 49, 80], [9, 49, 80], [12, 49, 80], [13, 49,
                    80], [27, 49, 80]]
                  else
                    [[36, 49, 80], [39, 49, 80], [40, 49, 80], [0, 51, 80], [3, 51, 80], [6, 51, 80], [9, 51,
                    80], [12, 51, 80]]
        else
          if b < 447 then
            if b < 440 then
              if b < 436 then
                if b < 434 then
                  [[15, 51, 80], [18, 51, 80], [21, 51, 80], [24, 51, 80], [27, 51, 80], [36, 51, 80], [39, 51,
                  80], [42, 51, 80]]
                else
                  if b < 435 then
                    [[45, 51, 80], [48, 51, 80], [51, 51, 80], [0, 52, 80], [1, 52, 80], [3, 52, 80], [4, 52,
                    80], [6, 52, 80]]
                  else
                    [[7, 52, 80], [9, 52, 80], [12, 52, 80], [13, 52, 80], [15, 52, 80], [16, 52, 80], [18, 52,
                    80], [21, 52, 80]]
              else
                if b < 438 then
                  if b < 437 then
                    [[22, 52, 80], [24, 52, 80], [25, 52, 80], [27, 52, 80], [36, 52, 80], [39, 52, 80], [40,
                    52, 80], [42, 52, 80]]
                  else
                    [[43, 52, 80], [45, 52, 80], [48, 52, 80], [49, 52, 80], [51, 52, 80], [52, 52, 80], [0, 53,
                    80], [1, 53, 80]]
                else
                  if b < 439 then
                    [[2, 53, 80], [3, 53, 80], [4, 53, 80], [5, 53, 80], [6, 53, 80], [7, 53, 80], [8, 53, 80],
                    [9, 53, 80]]
                  else
                    [[12, 53, 80], [13, 53, 80], [14, 53, 80], [15, 53, 80], [16, 53, 80], [17, 53, 80], [18,
                    53, 80], [21, 53, 80]]
            else
              if b < 443 then
                if b < 441 then
                  [[22, 53, 80], [24, 53, 80], [25, 53, 80], [26, 53, 80], [27, 53, 80], [36, 53, 80], [39, 53,
                  80], [40, 53, 80]]
                else
                  if b < 442 then
                    [[41, 53, 80], [42, 53, 80], [43, 53, 80], [44, 53, 80], [45, 53, 80], [48, 53, 80], [49,
                    53, 80], [51, 53, 80]]
                  else
                    [[52, 53, 80], [53, 53, 80], [0, 54, 80], [0, 63, 80], [27, 63, 80], [0, 66, 80], [3, 66,
                    80], [9, 66, 80]]
              else
                if b < 445 then
                  if b < 444 then
                    [[12, 66, 80], [27, 66, 80], [36, 66, 80], [39, 66, 80], [0, 67, 80], [1, 67, 80], [3, 67,
                    80], [4, 67, 80]]
                  else
                    [[9, 67, 80], [12, 67, 80], [13, 67, 80], [27, 67, 80], [36, 67, 80], [39, 67, 80], [40, 67,
                    80], [0, 72, 80]]
                else
                  if b < 446 then
                    [[27, 72, 80], [54, 72, 80], [0, 75, 80], [3, 75, 80], [9, 75, 80], [12, 75, 80], [27, 75,
                    80], [36, 75, 80]]
                  else
                    [[39, 75, 80], [54, 75, 80], [63, 75, 80], [66, 75, 80], [0, 76, 80], [1, 76, 80], [3, 76,
                    80], [4, 76, 80]]
          else
            if b < 454 then
              if b < 450 then
                if b < 448 then
                  [[9, 76, 80], [12, 76, 80], [13, 76, 80], [27, 76, 80], [36, 76, 80], [39, 76, 80], [40, 76,
                  80], [54, 76, 80]]
                else
                  if b < 449 then
                    [[63, 76, 80], [66, 76, 80], [67, 76, 80], [0, 78, 80], [3, 78, 80], [6, 78, 80], [9, 78,
                    80], [12, 78, 80]]
                  else
                    [[15, 78, 80], [18, 78, 80], [21, 78, 80], [24, 78, 80], [27, 78, 80], [36, 78, 80], [39,
                    78, 80], [42, 78, 80]]
              else
                if b < 452 then
                  if b < 451 then
                    [[45, 78, 80], [48, 78, 80], [51, 78, 80], [54, 78, 80], [63, 78, 80], [66, 78, 80], [72,
                    78, 80], [75, 78, 80]]
                  else
                    [[78, 78, 80], [0, 79, 80], [1, 79, 80], [3, 79, 80], [4, 79, 80], [6, 79, 80], [7, 79, 80],
                    [9, 79, 80]]
                else
                  if b < 453 then
                    [[12, 79, 80], [13, 79, 80], [15, 79, 80], [16, 79, 80], [18, 79, 80], [21, 79, 80], [22,
                    79, 80], [24, 79, 80]]
                  else
                    [[25, 79, 80], [27, 79, 80], [36, 79, 80], [39, 79, 80], [40, 79, 80], [42, 79, 80], [43,
                    79, 80], [45, 79, 80]]
            else
              if b < 458 then
                if b < 456 then
                  if b < 455 then
                    [[48, 79, 80], [49, 79, 80], [51, 79, 80], [52, 79, 80], [54, 79, 80], [63, 79, 80], [66,
                    79, 80], [67, 79, 80]]
                  else
                    [[72, 79, 80], [75, 79, 80], [76, 79, 80], [78, 79, 80], [79, 79, 80], [0, 80, 80], [1, 80,
                    80], [2, 80, 80]]
                else
                  if b < 457 then
                    [[3, 80, 80], [4, 80, 80], [5, 80, 80], [6, 80, 80], [7, 80, 80], [8, 80, 80], [9, 80, 80],
                    [12, 80, 80]]
                  else
                    [[13, 80, 80], [14, 80, 80], [15, 80, 80], [16, 80, 80], [17, 80, 80], [18, 80, 80], [21,
                    80, 80], [22, 80, 80]]
              else
                if b < 460 then
                  if b < 459 then
                    [[24, 80, 80], [25, 80, 80], [26, 80, 80], [27, 80, 80], [36, 80, 80], [39, 80, 80], [40,
                    80, 80], [41, 80, 80]]
                  else
                    [[42, 80, 80], [43, 80, 80], [44, 80, 80], [45, 80, 80], [48, 80, 80], [49, 80, 80], [51,
                    80, 80], [52, 80, 80]]
                else
                  if b < 461 then
                    [[53, 80, 80], [54, 80, 80], [63, 80, 80], [66, 80, 80], [67, 80, 80], [72, 80, 80], [75,
                    80, 80], [76, 80, 80]]
                  else
                    [[78, 80, 80], [79, 80, 80], [80, 80, 80]]

def codes (i : Fin 3691) : List ℕ :=
  (codesBlock (i.val / 8)).getD (i.val % 8) []
def state (i : Fin 3691) : State :=
  ⟨(codes i).map (fun c => decode ⟨c % 81, Nat.mod_lt _ (by decide)⟩)⟩
set_option maxHeartbeats 0 in
private def succBlock (b : ℕ) : List (List (Fin 3691)) :=
  if b < 231 then
    if b < 115 then
      if b < 57 then
        if b < 28 then
          if b < 14 then
            if b < 7 then
              if b < 3 then
                if b < 1 then
                  [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
                  26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [47],
                  [48, 49], [50, 51, 52], [53, 54], [55, 56, 57, 58], [59, 60, 61, 62, 63, 64], [65, 66, 67]]
                else
                  if b < 2 then
                    [[68, 69, 70, 71, 72, 73], [74, 75, 76, 77, 78, 79, 80, 81, 82], [83, 84], [85, 86, 87, 88],
                    [89, 90, 91, 92, 93, 94, 95], [96, 97, 98, 99, 100, 101, 102, 103, 104, 105], [106, 107,
                    108, 109, 110, 111], [112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122]]
                  else
                    [[123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138], [139,
                    140, 141], [142, 143, 144, 145, 146, 147], [148, 149, 150, 151, 152, 153, 154, 155, 156,
                    157], [158, 159, 160, 161, 162, 163, 164, 165, 166], [167, 168, 169, 170, 171, 172, 173,
                    174, 175, 176, 177, 178, 179, 180, 181, 182], [183, 184, 185, 186, 187, 188, 189, 190, 191,
                    192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204], [205, 206]]
              else
                if b < 5 then
                  if b < 4 then
                    [[207, 208, 209, 210], [211, 212, 213, 214, 215, 216, 217], [218, 219, 220, 221, 222, 223,
                    224, 225, 226, 227, 228], [229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241,
                    242, 243], [244, 245, 246, 247, 248, 249, 250, 251, 252, 253], [254, 255, 256, 257, 258,
                    259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270], [271, 272, 273, 274, 275, 276,
                    277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294],
                    [295, 296, 297, 298, 299, 300]]
                  else
                    [[301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311], [312, 313, 314, 315, 316, 317,
                    318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328], [329, 330, 331, 332, 333, 334, 335,
                    336, 337, 338, 339, 340, 341, 342, 343, 344], [345, 346, 347, 348, 349, 350, 351, 352, 353,
                    354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371],
                    [372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389,
                    390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407],
                    [408, 409, 410], [411, 412, 413, 414, 415, 416], [417, 418, 419, 420, 421, 422, 423, 424,
                    425, 426]]
                else
                  if b < 6 then
                    [[427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441], [442, 443,
                    444, 445, 446, 447, 448, 449, 450], [451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461,
                    462, 463, 464, 465, 466], [467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479,
                    480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490], [491, 492, 493, 494, 495, 496, 497,
                    498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512], [513, 514, 515,
                    516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533,
                    534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548], [549, 550, 551,
                    552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569,
                    570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587,
                    588, 589, 590, 591, 592, 593, 594], [595]]
                  else
                    [[596], [597, 598], [599], [600, 601], [602, 603, 604], [605], [606, 607], [608]]
            else
              if b < 10 then
                if b < 8 then
                  [[609, 610], [611, 612], [613, 614, 615, 616], [617], [618, 619], [620, 621, 622], [623, 624],
                  [625, 626, 627, 628]]
                else
                  if b < 9 then
                    [[629, 630, 631, 632, 633, 634], [635], [636, 637], [638, 639, 640], [641], [642, 643],
                    [644, 645], [646, 647, 648, 649]]
                  else
                    [[650, 651, 652], [653, 654, 655, 656, 657, 658], [659], [660, 661], [662, 663, 664], [665,
                    666], [667, 668, 669, 670], [671, 672, 673, 674, 675, 676]]
              else
                if b < 12 then
                  if b < 11 then
                    [[677, 678, 679], [680, 681, 682, 683, 684, 685], [686, 687, 688, 689, 690, 691, 692, 693,
                    694], [695], [696, 697], [698], [699, 700], [701, 702]]
                  else
                    [[703, 704, 705, 706], [707], [708], [709, 710], [711, 712, 713, 714], [715], [716, 717,
                    718, 719], [720, 721, 722, 723, 724, 725, 726]]
                else
                  if b < 13 then
                    [[727], [728], [729], [730, 731], [732, 733, 734, 735], [736, 737, 738, 739, 740, 741],
                    [742], [743, 744, 745, 746]]
                  else
                    [[747, 748, 749, 750, 751, 752, 753], [754, 755, 756, 757, 758, 759, 760, 761, 762, 763],
                    [764], [765, 766], [767, 768, 769], [770, 771], [772, 773, 774, 775], [776, 777, 778, 779,
                    780, 781]]
          else
            if b < 21 then
              if b < 17 then
                if b < 15 then
                  [[782], [783], [784, 785], [786, 787, 788, 789], [790, 791, 792], [793, 794, 795, 796, 797,
                  798], [799], [800, 801, 802, 803]]
                else
                  if b < 16 then
                    [[804, 805, 806, 807, 808, 809, 810], [811, 812, 813, 814, 815, 816], [817, 818, 819, 820,
                    821, 822, 823, 824, 825, 826, 827], [828], [829], [830], [831, 832], [833, 834, 835, 836]]
                  else
                    [[837, 838, 839, 840, 841, 842], [843, 844, 845], [846, 847, 848, 849, 850, 851], [852, 853,
                    854, 855, 856, 857, 858, 859, 860], [861], [862, 863, 864, 865], [866, 867, 868, 869, 870,
                    871, 872], [873, 874, 875, 876, 877, 878, 879, 880, 881, 882]]
              else
                if b < 19 then
                  if b < 18 then
                    [[883, 884, 885, 886, 887, 888], [889, 890, 891, 892, 893, 894, 895, 896, 897, 898, 899],
                    [900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 915], [916],
                    [917, 918], [919, 920, 921], [922], [923, 924]]
                  else
                    [[925, 926], [927, 928, 929, 930], [931, 932, 933], [934, 935, 936, 937, 938, 939], [940],
                    [941], [942, 943], [944, 945, 946, 947]]
                else
                  if b < 20 then
                    [[948], [949, 950, 951, 952], [953, 954, 955, 956, 957, 958, 959], [960], [961, 962, 963,
                    964, 965, 966], [967, 968, 969, 970, 971, 972, 973, 974, 975, 976], [977], [978, 979]]
                  else
                    [[980, 981, 982], [983, 984], [985, 986, 987, 988], [989, 990, 991, 992, 993, 994], [995,
                    996, 997], [998, 999, 1000, 1001, 1002, 1003], [1004, 1005, 1006, 1007, 1008, 1009, 1010,
                    1011, 1012], [1013]]
            else
              if b < 24 then
                if b < 22 then
                  [[1014], [1015, 1016], [1017, 1018, 1019, 1020], [1021, 1022, 1023], [1024, 1025, 1026, 1027,
                  1028, 1029], [1030], [1031, 1032, 1033, 1034], [1035, 1036, 1037, 1038, 1039, 1040, 1041]]
                else
                  if b < 23 then
                    [[1042, 1043, 1044, 1045, 1046, 1047], [1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055,
                    1056, 1057, 1058], [1059], [1060, 1061, 1062, 1063, 1064, 1065], [1066, 1067, 1068, 1069,
                    1070, 1071, 1072, 1073, 1074, 1075], [1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084],
                    [1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099,
                    1100], [1101]]
                  else
                    [[1102], [1103], [1104, 1105], [1106, 1107, 1108, 1109], [1110, 1111, 1112, 1113], [1114,
                    1115, 1116], [1117, 1118, 1119, 1120, 1121, 1122], [1123, 1124, 1125, 1126, 1127, 1128,
                    1129, 1130, 1131]]
              else
                if b < 26 then
                  if b < 25 then
                    [[1132], [1133, 1134, 1135, 1136], [1137, 1138, 1139, 1140, 1141, 1142, 1143], [1144, 1145,
                    1146, 1147, 1148, 1149, 1150], [1151, 1152, 1153, 1154, 1155, 1156], [1157, 1158, 1159,
                    1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167], [1168, 1169, 1170, 1171, 1172, 1173, 1174,
                    1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183], [1184]]
                  else
                    [[1185, 1186, 1187, 1188], [1189, 1190, 1191, 1192, 1193, 1194, 1195], [1196, 1197, 1198,
                    1199, 1200, 1201, 1202, 1203, 1204], [1205, 1206, 1207, 1208, 1209, 1210, 1211, 1212, 1213,
                    1214, 1215, 1216, 1217, 1218, 1219, 1220], [1221, 1222, 1223, 1224, 1225, 1226, 1227, 1228,
                    1229, 1230, 1231, 1232, 1233, 1234, 1235, 1236, 1237, 1238, 1239, 1240, 1241, 1242], [1243],
                    [1244, 1245], [1246]]
                else
                  if b < 27 then
                    [[1247, 1248], [1249, 1250], [1251, 1252, 1253, 1254], [1255], [1256], [1257, 1258], [1259,
                    1260, 1261, 1262], [1263]]
                  else
                    [[1264, 1265, 1266, 1267], [1268, 1269, 1270, 1271, 1272, 1273, 1274], [1275], [1276],
                    [1277], [1278, 1279], [1280], [1281, 1282, 1283, 1284]]
        else
          if b < 42 then
            if b < 35 then
              if b < 31 then
                if b < 29 then
                  [[1285, 1286, 1287, 1288, 1289, 1290, 1291], [1292], [1293, 1294], [1295, 1296, 1297, 1298,
                  1299, 1300, 1301], [1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309, 1310, 1311, 1312], [1313],
                  [1314], [1315]]
                else
                  if b < 30 then
                    [[1316], [1317, 1318], [1319, 1320, 1321], [1322], [1323, 1324, 1325, 1326], [1327, 1328,
                    1329, 1330, 1331, 1332, 1333], [1334, 1335, 1336, 1337, 1338, 1339, 1340, 1341, 1342, 1343],
                    [1344]]
                  else
                    [[1345, 1346], [1347, 1348, 1349, 1350, 1351, 1352, 1353], [1354, 1355, 1356, 1357, 1358,
                    1359, 1360, 1361, 1362, 1363, 1364], [1365, 1366, 1367, 1368, 1369, 1370, 1371, 1372, 1373,
                    1374, 1375, 1376, 1377, 1378, 1379], [1380], [1381], [1382], [1383, 1384]]
              else
                if b < 33 then
                  if b < 32 then
                    [[1385, 1386, 1387, 1388], [1389, 1390, 1391, 1392, 1393, 1394], [1395], [1396, 1397, 1398,
                    1399], [1400, 1401, 1402, 1403, 1404, 1405, 1406], [1407, 1408, 1409, 1410, 1411, 1412,
                    1413, 1414, 1415, 1416], [1417], [1418]]
                  else
                    [[1419], [1420, 1421], [1422], [1423, 1424], [1425], [1426, 1427, 1428, 1429], [1430, 1431,
                    1432, 1433, 1434, 1435, 1436], [1437, 1438, 1439, 1440, 1441, 1442]]
                else
                  if b < 34 then
                    [[1443, 1444, 1445, 1446, 1447, 1448, 1449, 1450, 1451, 1452, 1453], [1454], [1455, 1456],
                    [1457, 1458, 1459, 1460, 1461, 1462, 1463], [1464, 1465, 1466, 1467, 1468, 1469, 1470, 1471,
                    1472, 1473, 1474], [1475, 1476, 1477, 1478, 1479, 1480, 1481, 1482, 1483, 1484], [1485,
                    1486, 1487, 1488, 1489, 1490, 1491, 1492, 1493, 1494, 1495, 1496, 1497, 1498, 1499, 1500,
                    1501], [1502]]
                  else
                    [[1503], [1504], [1505], [1506, 1507], [1508, 1509, 1510], [1511], [1512, 1513], [1514,
                    1515, 1516]]
            else
              if b < 38 then
                if b < 36 then
                  [[1517], [1518, 1519, 1520, 1521], [1522, 1523, 1524, 1525, 1526, 1527, 1528], [1529, 1530,
                  1531, 1532, 1533, 1534, 1535, 1536, 1537, 1538], [1539, 1540, 1541, 1542, 1543, 1544], [1545,
                  1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555], [1556, 1557, 1558, 1559, 1560,
                  1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571], [1572]]
                else
                  if b < 37 then
                    [[1573, 1574], [1575, 1576, 1577, 1578, 1579, 1580, 1581], [1582, 1583, 1584, 1585, 1586,
                    1587, 1588, 1589, 1590, 1591, 1592], [1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601,
                    1602, 1603, 1604, 1605, 1606, 1607], [1608, 1609, 1610, 1611, 1612, 1613, 1614, 1615, 1616,
                    1617], [1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631,
                    1632, 1633, 1634], [1635, 1636, 1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1645, 1646,
                    1647, 1648, 1649, 1650, 1651, 1652, 1653, 1654, 1655, 1656, 1657, 1658], [1659]]
                  else
                    [[1660, 1661], [1662, 1663, 1664], [1665, 1666], [1667, 1668, 1669, 1670], [1671, 1672,
                    1673, 1674, 1675, 1676], [1677], [1678], [1679, 1680]]
              else
                if b < 40 then
                  if b < 39 then
                    [[1681, 1682, 1683, 1684], [1685, 1686, 1687], [1688, 1689, 1690, 1691, 1692, 1693], [1694],
                    [1695, 1696, 1697, 1698], [1699, 1700, 1701, 1702, 1703, 1704, 1705], [1706, 1707, 1708,
                    1709, 1710, 1711], [1712, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722]]
                  else
                    [[1723], [1724], [1725], [1726, 1727], [1728], [1729, 1730, 1731, 1732], [1733, 1734, 1735,
                    1736, 1737, 1738, 1739], [1740]]
                else
                  if b < 41 then
                    [[1741, 1742, 1743, 1744, 1745, 1746], [1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754,
                    1755, 1756], [1757], [1758, 1759], [1760, 1761, 1762, 1763, 1764, 1765, 1766], [1767, 1768,
                    1769, 1770, 1771, 1772, 1773, 1774, 1775, 1776, 1777], [1778, 1779], [1780, 1781, 1782,
                    1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790]]
                  else
                    [[1791, 1792, 1793, 1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805,
                    1806, 1807], [1808], [1809], [1810], [1811, 1812], [1813, 1814, 1815, 1816], [1817, 1818,
                    1819, 1820, 1821, 1822], [1823, 1824, 1825]]
          else
            if b < 49 then
              if b < 45 then
                if b < 43 then
                  [[1826, 1827, 1828, 1829, 1830, 1831], [1832, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840],
                  [1841], [1842, 1843, 1844, 1845], [1846, 1847, 1848, 1849, 1850, 1851, 1852], [1853, 1854,
                  1855, 1856, 1857, 1858, 1859, 1860, 1861, 1862], [1863, 1864, 1865, 1866, 1867, 1868], [1869,
                  1870, 1871, 1872, 1873, 1874, 1875, 1876, 1877, 1878, 1879]]
                else
                  if b < 44 then
                    [[1880, 1881, 1882, 1883, 1884, 1885, 1886, 1887, 1888, 1889, 1890, 1891, 1892, 1893, 1894,
                    1895], [1896], [1897], [1898], [1899, 1900], [1901], [1902, 1903], [1904]]
                  else
                    [[1905, 1906, 1907, 1908], [1909, 1910, 1911, 1912, 1913, 1914, 1915], [1916, 1917, 1918,
                    1919, 1920, 1921], [1922, 1923, 1924, 1925, 1926, 1927, 1928, 1929, 1930, 1931, 1932],
                    [1933], [1934, 1935, 1936, 1937, 1938, 1939], [1940, 1941, 1942, 1943, 1944, 1945, 1946,
                    1947, 1948, 1949], [1950, 1951, 1952, 1953, 1954, 1955, 1956, 1957, 1958]]
              else
                if b < 47 then
                  if b < 46 then
                    [[1959, 1960, 1961, 1962, 1963, 1964, 1965, 1966, 1967, 1968, 1969, 1970, 1971, 1972, 1973,
                    1974], [1975], [1976, 1977], [1978, 1979, 1980, 1981, 1982, 1983, 1984], [1985, 1986, 1987,
                    1988, 1989, 1990, 1991, 1992, 1993, 1994, 1995], [1996, 1997, 1998, 1999, 2000, 2001, 2002,
                    2003, 2004, 2005], [2006, 2007, 2008, 2009, 2010, 2011, 2012, 2013, 2014, 2015, 2016, 2017,
                    2018, 2019, 2020, 2021, 2022], [2023, 2024]]
                  else
                    [[2025, 2026, 2027, 2028, 2029, 2030, 2031, 2032, 2033, 2034, 2035], [2036, 2037, 2038,
                    2039, 2040, 2041, 2042, 2043, 2044, 2045, 2046, 2047, 2048, 2049, 2050, 2051, 2052], [2053,
                    2054, 2055, 2056, 2057, 2058, 2059, 2060, 2061, 2062, 2063, 2064, 2065, 2066, 2067, 2068],
                    [2069, 2070, 2071, 2072, 2073, 2074, 2075, 2076, 2077, 2078, 2079, 2080, 2081, 2082, 2083,
                    2084, 2085, 2086, 2087, 2088, 2089, 2090, 2091, 2092, 2093, 2094, 2095], [2096], [2097],
                    [2098], [2099]]
                else
                  if b < 48 then
                    [[2100, 2101], [2102, 2103], [2104], [2105, 2106], [2107, 2108, 2109], [2110], [2111, 2112,
                    2113, 2114], [2115, 2116, 2117, 2118, 2119, 2120, 2121]]
                  else
                    [[2122, 2123, 2124, 2125, 2126, 2127, 2128], [2129, 2130, 2131, 2132, 2133, 2134], [2135,
                    2136, 2137, 2138, 2139, 2140, 2141, 2142, 2143, 2144, 2145], [2146, 2147, 2148, 2149, 2150,
                    2151, 2152, 2153, 2154, 2155, 2156, 2157, 2158, 2159, 2160, 2161], [2162], [2163, 2164,
                    2165, 2166], [2167, 2168, 2169, 2170, 2171, 2172, 2173], [2174, 2175, 2176, 2177, 2178,
                    2179, 2180, 2181, 2182]]
            else
              if b < 53 then
                if b < 51 then
                  if b < 50 then
                    [[2183, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197,
                    2198], [2199, 2200, 2201, 2202, 2203, 2204, 2205, 2206, 2207, 2208, 2209, 2210, 2211, 2212,
                    2213, 2214, 2215, 2216, 2217, 2218, 2219, 2220], [2221], [2222, 2223], [2224, 2225, 2226,
                    2227, 2228, 2229, 2230], [2231, 2232, 2233, 2234, 2235, 2236, 2237, 2238, 2239, 2240, 2241],
                    [2242, 2243, 2244, 2245, 2246, 2247, 2248, 2249, 2250, 2251, 2252], [2253, 2254, 2255, 2256,
                    2257, 2258, 2259, 2260, 2261, 2262]]
                  else
                    [[2263, 2264, 2265, 2266, 2267, 2268, 2269, 2270, 2271, 2272, 2273, 2274, 2275, 2276, 2277,
                    2278, 2279], [2280, 2281, 2282, 2283, 2284, 2285, 2286, 2287, 2288, 2289, 2290, 2291, 2292,
                    2293, 2294, 2295, 2296, 2297, 2298, 2299, 2300, 2301, 2302, 2303], [2304, 2305], [2306,
                    2307, 2308, 2309, 2310, 2311, 2312], [2313, 2314, 2315, 2316, 2317, 2318, 2319, 2320, 2321,
                    2322, 2323], [2324, 2325, 2326, 2327, 2328, 2329, 2330, 2331, 2332, 2333, 2334, 2335, 2336,
                    2337, 2338, 2339], [2340, 2341, 2342, 2343, 2344, 2345, 2346, 2347, 2348, 2349, 2350, 2351,
                    2352, 2353, 2354, 2355, 2356, 2357, 2358, 2359, 2360, 2361, 2362, 2363, 2364, 2365, 2366],
                    [2367, 2368, 2369, 2370, 2371, 2372, 2373, 2374, 2375, 2376, 2377, 2378, 2379, 2380, 2381,
                    2382, 2383, 2384, 2385, 2386, 2387, 2388, 2389, 2390, 2391, 2392, 2393, 2394, 2395, 2396,
                    2397, 2398, 2399, 2400, 2401, 2402]]
                else
                  if b < 52 then
                    [[2403], [2404, 2405], [2406, 2407, 2408], [2409], [2410, 2411], [2412, 2413], [2414, 2415,
                    2416, 2417], [2418, 2419, 2420]]
                  else
                    [[2421, 2422, 2423, 2424, 2425, 2426], [2427], [2428], [2429, 2430], [2431, 2432, 2433,
                    2434], [2435], [2436, 2437, 2438, 2439], [2440, 2441, 2442, 2443, 2444, 2445, 2446]]
              else
                if b < 55 then
                  if b < 54 then
                    [[2447], [2448, 2449, 2450, 2451, 2452, 2453], [2454, 2455, 2456, 2457, 2458, 2459, 2460,
                    2461, 2462, 2463], [2464], [2465], [2466], [2467, 2468], [2469]]
                  else
                    [[2470, 2471, 2472, 2473], [2474, 2475, 2476, 2477, 2478, 2479, 2480], [2481], [2482, 2483],
                    [2484, 2485, 2486, 2487, 2488, 2489, 2490], [2491, 2492, 2493, 2494, 2495, 2496, 2497, 2498,
                    2499, 2500, 2501], [2502], [2503, 2504, 2505]]
                else
                  if b < 56 then
                    [[2506, 2507, 2508, 2509, 2510, 2511, 2512, 2513, 2514, 2515], [2516, 2517, 2518, 2519,
                    2520, 2521, 2522, 2523, 2524, 2525, 2526, 2527, 2528, 2529, 2530], [2531], [2532, 2533],
                    [2534, 2535, 2536], [2537, 2538], [2539, 2540, 2541, 2542], [2543, 2544, 2545, 2546, 2547,
                    2548]]
                  else
                    [[2549, 2550, 2551], [2552, 2553, 2554, 2555, 2556, 2557], [2558, 2559, 2560, 2561, 2562,
                    2563, 2564, 2565, 2566], [2567], [2568], [2569, 2570], [2571, 2572, 2573, 2574], [2575,
                    2576, 2577]]
      else
        if b < 86 then
          if b < 71 then
            if b < 64 then
              if b < 60 then
                if b < 58 then
                  [[2578, 2579, 2580, 2581, 2582, 2583], [2584], [2585, 2586, 2587, 2588], [2589, 2590, 2591,
                  2592, 2593, 2594, 2595], [2596, 2597, 2598, 2599, 2600, 2601], [2602, 2603, 2604, 2605, 2606,
                  2607, 2608, 2609, 2610, 2611, 2612], [2613], [2614, 2615, 2616, 2617, 2618, 2619]]
                else
                  if b < 59 then
                    [[2620, 2621, 2622, 2623, 2624, 2625, 2626, 2627, 2628, 2629], [2630, 2631, 2632, 2633,
                    2634, 2635, 2636, 2637, 2638], [2639, 2640, 2641, 2642, 2643, 2644, 2645, 2646, 2647, 2648,
                    2649, 2650, 2651, 2652, 2653, 2654], [2655], [2656], [2657], [2658, 2659], [2660]]
                  else
                    [[2661, 2662, 2663, 2664], [2665, 2666, 2667, 2668, 2669, 2670, 2671], [2672], [2673, 2674,
                    2675, 2676, 2677, 2678], [2679, 2680, 2681, 2682, 2683, 2684, 2685, 2686, 2687, 2688],
                    [2689], [2690, 2691], [2692, 2693, 2694, 2695, 2696, 2697, 2698]]
              else
                if b < 62 then
                  if b < 61 then
                    [[2699, 2700, 2701, 2702, 2703, 2704, 2705, 2706, 2707, 2708, 2709], [2710, 2711], [2712,
                    2713, 2714, 2715, 2716, 2717, 2718, 2719, 2720, 2721, 2722], [2723, 2724, 2725, 2726, 2727,
                    2728, 2729, 2730, 2731, 2732, 2733, 2734, 2735, 2736, 2737, 2738, 2739], [2740], [2741,
                    2742, 2743], [2744, 2745, 2746, 2747, 2748, 2749, 2750, 2751, 2752, 2753], [2754, 2755,
                    2756, 2757, 2758, 2759, 2760, 2761, 2762, 2763, 2764, 2765, 2766, 2767, 2768]]
                  else
                    [[2769, 2770, 2771], [2772, 2773, 2774, 2775, 2776, 2777, 2778, 2779, 2780, 2781, 2782,
                    2783, 2784, 2785, 2786, 2787], [2788, 2789, 2790, 2791, 2792, 2793, 2794, 2795, 2796, 2797,
                    2798, 2799, 2800, 2801, 2802, 2803, 2804, 2805, 2806, 2807, 2808, 2809, 2810, 2811], [2812],
                    [2813], [2814], [2815, 2816], [2817, 2818, 2819, 2820]]
                else
                  if b < 63 then
                    [[2821, 2822, 2823, 2824], [2825, 2826, 2827], [2828, 2829, 2830, 2831, 2832, 2833], [2834,
                    2835, 2836, 2837, 2838, 2839, 2840, 2841, 2842], [2843], [2844, 2845, 2846, 2847], [2848,
                    2849, 2850, 2851, 2852, 2853, 2854], [2855, 2856, 2857, 2858, 2859, 2860, 2861]]
                  else
                    [[2862, 2863, 2864, 2865, 2866, 2867], [2868, 2869, 2870, 2871, 2872, 2873, 2874, 2875,
                    2876, 2877, 2878], [2879, 2880, 2881, 2882, 2883, 2884, 2885, 2886, 2887, 2888, 2889, 2890,
                    2891, 2892, 2893, 2894], [2895], [2896, 2897, 2898, 2899], [2900, 2901, 2902, 2903, 2904,
                    2905, 2906], [2907, 2908, 2909, 2910, 2911, 2912, 2913, 2914, 2915], [2916, 2917, 2918,
                    2919, 2920, 2921, 2922, 2923, 2924, 2925, 2926, 2927, 2928, 2929, 2930, 2931]]
            else
              if b < 67 then
                if b < 65 then
                  [[2932, 2933, 2934, 2935, 2936, 2937, 2938, 2939, 2940, 2941, 2942, 2943, 2944, 2945, 2946,
                  2947, 2948, 2949, 2950, 2951, 2952, 2953], [2954], [2955], [2956], [2957, 2958], [2959],
                  [2960, 2961], [2962]]
                else
                  if b < 66 then
                    [[2963, 2964, 2965, 2966], [2967, 2968, 2969, 2970, 2971, 2972, 2973], [2974, 2975, 2976,
                    2977], [2978, 2979, 2980, 2981, 2982, 2983, 2984], [2985], [2986, 2987, 2988, 2989, 2990,
                    2991], [2992, 2993, 2994, 2995, 2996, 2997, 2998, 2999, 3000, 3001], [3002, 3003, 3004,
                    3005, 3006, 3007, 3008, 3009, 3010]]
                  else
                    [[3011, 3012, 3013, 3014, 3015, 3016, 3017, 3018, 3019, 3020, 3021, 3022, 3023, 3024, 3025,
                    3026], [3027], [3028, 3029], [3030, 3031, 3032, 3033, 3034, 3035, 3036], [3037, 3038, 3039,
                    3040, 3041, 3042, 3043, 3044, 3045, 3046, 3047], [3048, 3049, 3050, 3051, 3052, 3053, 3054],
                    [3055, 3056, 3057, 3058, 3059, 3060, 3061, 3062, 3063, 3064, 3065], [3066, 3067]]
              else
                if b < 69 then
                  if b < 68 then
                    [[3068, 3069, 3070, 3071, 3072, 3073, 3074, 3075, 3076, 3077, 3078], [3079, 3080, 3081,
                    3082, 3083, 3084, 3085, 3086, 3087, 3088, 3089, 3090, 3091, 3092, 3093, 3094, 3095], [3096,
                    3097, 3098, 3099, 3100, 3101, 3102, 3103, 3104, 3105, 3106, 3107, 3108, 3109, 3110, 3111],
                    [3112, 3113, 3114, 3115, 3116, 3117, 3118, 3119, 3120, 3121, 3122, 3123, 3124, 3125, 3126,
                    3127, 3128, 3129, 3130, 3131, 3132, 3133, 3134, 3135, 3136, 3137, 3138], [3139], [3140,
                    3141], [3142, 3143, 3144, 3145, 3146, 3147, 3148], [3149, 3150, 3151, 3152, 3153, 3154,
                    3155, 3156, 3157, 3158, 3159]]
                  else
                    [[3160, 3161, 3162], [3163, 3164, 3165, 3166, 3167, 3168, 3169, 3170, 3171, 3172, 3173,
                    3174, 3175, 3176, 3177, 3178], [3179, 3180, 3181, 3182, 3183, 3184, 3185, 3186, 3187, 3188,
                    3189, 3190, 3191, 3192, 3193, 3194, 3195, 3196, 3197, 3198, 3199, 3200, 3201, 3202], [3203,
                    3204, 3205, 3206, 3207, 3208, 3209, 3210, 3211, 3212, 3213, 3214, 3215, 3216, 3217, 3218,
                    3219, 3220, 3221, 3222, 3223, 3224], [3225, 3226, 3227, 3228, 3229, 3230, 3231, 3232, 3233,
                    3234, 3235, 3236, 3237, 3238, 3239, 3240, 3241, 3242, 3243, 3244, 3245, 3246, 3247, 3248,
                    3249, 3250, 3251, 3252, 3253, 3254, 3255, 3256, 3257, 3258, 3259, 3260], [3261], [3262],
                    [3263]]
                else
                  if b < 70 then
                    [[3264], [3265, 3266], [3267, 3268], [3269], [3270, 3271], [3272, 3273, 3274], [3275],
                    [3276, 3277, 3278, 3279]]
                  else
                    [[3280, 3281, 3282, 3283, 3284, 3285, 3286], [3287, 3288, 3289, 3290, 3291, 3292, 3293],
                    [3294, 3295, 3296, 3297], [3298, 3299, 3300, 3301, 3302, 3303, 3304], [3305, 3306, 3307,
                    3308, 3309, 3310, 3311, 3312, 3313, 3314], [3315], [3316, 3317, 3318, 3319], [3320, 3321,
                    3322, 3323, 3324, 3325, 3326]]
          else
            if b < 78 then
              if b < 74 then
                if b < 72 then
                  [[3327, 3328, 3329, 3330, 3331, 3332, 3333, 3334, 3335], [3336, 3337, 3338, 3339, 3340, 3341,
                  3342, 3343, 3344, 3345, 3346, 3347, 3348, 3349, 3350, 3351], [3352, 3353, 3354, 3355, 3356,
                  3357, 3358, 3359, 3360, 3361, 3362, 3363, 3364, 3365, 3366, 3367, 3368, 3369, 3370, 3371,
                  3372, 3373], [3374], [3375, 3376], [3377, 3378, 3379, 3380, 3381, 3382, 3383], [3384, 3385,
                  3386, 3387, 3388, 3389, 3390, 3391, 3392, 3393, 3394], [3395, 3396, 3397, 3398, 3399, 3400,
                  3401, 3402, 3403, 3404, 3405]]
                else
                  if b < 73 then
                    [[3406, 3407, 3408, 3409, 3410, 3411, 3412], [3413, 3414, 3415, 3416, 3417, 3418, 3419,
                    3420, 3421, 3422, 3423], [3424, 3425, 3426, 3427, 3428, 3429, 3430, 3431, 3432, 3433, 3434,
                    3435, 3436, 3437, 3438], [3439, 3440], [3441, 3442, 3443, 3444, 3445, 3446, 3447], [3448,
                    3449, 3450, 3451, 3452, 3453, 3454, 3455, 3456, 3457, 3458], [3459, 3460, 3461, 3462, 3463,
                    3464, 3465, 3466, 3467, 3468, 3469, 3470, 3471, 3472, 3473, 3474], [3475, 3476, 3477, 3478,
                    3479, 3480, 3481, 3482, 3483, 3484, 3485, 3486, 3487, 3488, 3489, 3490, 3491, 3492, 3493,
                    3494, 3495, 3496, 3497, 3498, 3499, 3500, 3501]]
                  else
                    [[3502, 3503, 3504, 3505, 3506, 3507, 3508, 3509, 3510, 3511, 3512, 3513, 3514, 3515, 3516,
                    3517, 3518, 3519, 3520, 3521, 3522, 3523, 3524, 3525, 3526, 3527, 3528, 3529, 3530, 3531,
                    3532, 3533, 3534, 3535, 3536, 3537], [3538], [3539, 3540], [3541, 3542, 3543, 3544, 3545,
                    3546, 3547], [3548, 3549, 3550, 3551, 3552, 3553, 3554, 3555, 3556, 3557, 3558], [3559,
                    3560, 3561], [3562, 3563, 3564, 3565, 3566, 3567, 3568, 3569, 3570, 3571], [3572, 3573,
                    3574, 3575, 3576, 3577, 3578, 3579, 3580, 3581, 3582, 3583, 3584, 3585, 3586]]
              else
                if b < 76 then
                  if b < 75 then
                    [[3587, 3588, 3589, 3590, 3591, 3592, 3593, 3594, 3595, 3596, 3597, 3598, 3599, 3600, 3601,
                    3602, 3603, 3604, 3605, 3606, 3607, 3608], [3609, 3610, 3611, 3612, 3613, 3614, 3615, 3616,
                    3617, 3618, 3619, 3620, 3621, 3622, 3623, 3624, 3625, 3626, 3627, 3628, 3629, 3630, 3631,
                    3632, 3633, 3634, 3635, 3636, 3637, 3638, 3639, 3640, 3641, 3642, 3643, 3644], [3645, 3646,
                    3647, 3648, 3649, 3650, 3651, 3652, 3653, 3654, 3655, 3656, 3657, 3658, 3659, 3660, 3661,
                    3662, 3663, 3664, 3665, 3666, 3667, 3668, 3669, 3670, 3671, 3672, 3673, 3674, 3675, 3676,
                    3677, 3678, 3679, 3680, 3681, 3682, 3683, 3684, 3685, 3686, 3687, 3688, 3689, 3690], [595],
                    [595], [596], [597, 598], [595]]
                  else
                    [[596], [597, 598], [599], [600, 601], [602, 603, 604], [595], [605], [606, 607]]
                else
                  if b < 77 then
                    [[595], [596], [597, 598], [605], [606, 607], [608], [609, 610], [611, 612]]
                  else
                    [[613, 614, 615, 616], [595], [596], [597, 598], [599], [600, 601], [602, 603, 604], [605]]
            else
              if b < 82 then
                if b < 80 then
                  if b < 79 then
                    [[606, 607], [608], [609, 610], [611, 612], [613, 614, 615, 616], [617], [618, 619], [620,
                    621, 622]]
                  else
                    [[623, 624], [625, 626, 627, 628], [629, 630, 631, 632, 633, 634], [595], [605], [606, 607],
                    [635], [636, 637]]
                else
                  if b < 81 then
                    [[638, 639, 640], [595], [596], [597, 598], [605], [606, 607], [608], [609, 610]]
                  else
                    [[611, 612], [613, 614, 615, 616], [635], [636, 637], [638, 639, 640], [641], [642, 643],
                    [644, 645]]
              else
                if b < 84 then
                  if b < 83 then
                    [[646, 647, 648, 649], [650, 651, 652], [653, 654, 655, 656, 657, 658], [595], [596], [597,
                    598], [599], [600, 601]]
                  else
                    [[602, 603, 604], [605], [606, 607], [608], [609, 610], [611, 612], [613, 614, 615, 616],
                    [617]]
                else
                  if b < 85 then
                    [[618, 619], [620, 621, 622], [623, 624], [625, 626, 627, 628], [629, 630, 631, 632, 633,
                    634], [635], [636, 637], [638, 639, 640]]
                  else
                    [[641], [642, 643], [644, 645], [646, 647, 648, 649], [650, 651, 652], [653, 654, 655, 656,
                    657, 658], [659], [660, 661]]
        else
          if b < 100 then
            if b < 93 then
              if b < 89 then
                if b < 87 then
                  [[662, 663, 664], [665, 666], [667, 668, 669, 670], [671, 672, 673, 674, 675, 676], [677, 678,
                  679], [680, 681, 682, 683, 684, 685], [686, 687, 688, 689, 690, 691, 692, 693, 694], [595]]
                else
                  if b < 88 then
                    [[695], [696, 697], [595], [605], [606, 607], [695], [696, 697], [698]]
                  else
                    [[699, 700], [701, 702], [703, 704, 705, 706], [595], [596], [605], [606, 607], [608]]
              else
                if b < 91 then
                  if b < 90 then
                    [[609, 610], [611, 612], [613, 614, 615, 616], [695], [698], [699, 700], [701, 702], [703,
                    704, 705, 706]]
                  else
                    [[707], [708], [709, 710], [711, 712, 713, 714], [715], [716, 717, 718, 719], [720, 721,
                    722, 723, 724, 725, 726], [595]]
                else
                  if b < 92 then
                    [[596], [599], [605], [606, 607], [608], [609, 610], [611, 612], [613, 614, 615, 616]]
                  else
                    [[617], [618, 619], [620, 621, 622], [623, 624], [625, 626, 627, 628], [629, 630, 631, 632,
                    633, 634], [695], [698]]
            else
              if b < 96 then
                if b < 94 then
                  [[699, 700], [701, 702], [703, 704, 705, 706], [707], [708], [709, 710], [711, 712, 713, 714],
                  [715]]
                else
                  if b < 95 then
                    [[716, 717, 718, 719], [720, 721, 722, 723, 724, 725, 726], [727], [728], [729], [730, 731],
                    [732, 733, 734, 735], [736, 737, 738, 739, 740, 741]]
                  else
                    [[742], [743, 744, 745, 746], [747, 748, 749, 750, 751, 752, 753], [754, 755, 756, 757, 758,
                    759, 760, 761, 762, 763], [595], [605], [606, 607], [635]]
              else
                if b < 98 then
                  if b < 97 then
                    [[636, 637], [638, 639, 640], [695], [696, 697], [698], [699, 700], [701, 702], [703, 704,
                    705, 706]]
                  else
                    [[764], [765, 766], [767, 768, 769], [770, 771], [772, 773, 774, 775], [776, 777, 778, 779,
                    780, 781], [595], [596]]
                else
                  if b < 99 then
                    [[605], [606, 607], [608], [609, 610], [611, 612], [613, 614, 615, 616], [635], [636, 637]]
                  else
                    [[638, 639, 640], [641], [642, 643], [644, 645], [646, 647, 648, 649], [650, 651, 652],
                    [653, 654, 655, 656, 657, 658], [695]]
          else
            if b < 107 then
              if b < 103 then
                if b < 101 then
                  [[698], [699, 700], [701, 702], [703, 704, 705, 706], [707], [708], [709, 710], [711, 712,
                  713, 714]]
                else
                  if b < 102 then
                    [[715], [716, 717, 718, 719], [720, 721, 722, 723, 724, 725, 726], [764], [765, 766], [767,
                    768, 769], [770, 771], [772, 773, 774, 775]]
                  else
                    [[776, 777, 778, 779, 780, 781], [782], [783], [784, 785], [786, 787, 788, 789], [790, 791,
                    792], [793, 794, 795, 796, 797, 798], [799]]
              else
                if b < 105 then
                  if b < 104 then
                    [[800, 801, 802, 803], [804, 805, 806, 807, 808, 809, 810], [811, 812, 813, 814, 815, 816],
                    [817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827], [595], [596], [599], [605]]
                  else
                    [[606, 607], [608], [609, 610], [611, 612], [613, 614, 615, 616], [617], [618, 619], [620,
                    621, 622]]
                else
                  if b < 106 then
                    [[623, 624], [625, 626, 627, 628], [629, 630, 631, 632, 633, 634], [635], [636, 637], [638,
                    639, 640], [641], [642, 643]]
                  else
                    [[644, 645], [646, 647, 648, 649], [650, 651, 652], [653, 654, 655, 656, 657, 658], [659],
                    [660, 661], [662, 663, 664], [665, 666]]
            else
              if b < 111 then
                if b < 109 then
                  if b < 108 then
                    [[667, 668, 669, 670], [671, 672, 673, 674, 675, 676], [677, 678, 679], [680, 681, 682, 683,
                    684, 685], [686, 687, 688, 689, 690, 691, 692, 693, 694], [695], [698], [699, 700]]
                  else
                    [[701, 702], [703, 704, 705, 706], [707], [708], [709, 710], [711, 712, 713, 714], [715],
                    [716, 717, 718, 719]]
                else
                  if b < 110 then
                    [[720, 721, 722, 723, 724, 725, 726], [727], [728], [729], [730, 731], [732, 733, 734, 735],
                    [736, 737, 738, 739, 740, 741], [742]]
                  else
                    [[743, 744, 745, 746], [747, 748, 749, 750, 751, 752, 753], [754, 755, 756, 757, 758, 759,
                    760, 761, 762, 763], [764], [765, 766], [767, 768, 769], [770, 771], [772, 773, 774, 775]]
              else
                if b < 113 then
                  if b < 112 then
                    [[776, 777, 778, 779, 780, 781], [782], [783], [784, 785], [786, 787, 788, 789], [790, 791,
                    792], [793, 794, 795, 796, 797, 798], [799]]
                  else
                    [[800, 801, 802, 803], [804, 805, 806, 807, 808, 809, 810], [811, 812, 813, 814, 815, 816],
                    [817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827], [828], [829], [830], [831, 832]]
                else
                  if b < 114 then
                    [[833, 834, 835, 836], [837, 838, 839, 840, 841, 842], [843, 844, 845], [846, 847, 848, 849,
                    850, 851], [852, 853, 854, 855, 856, 857, 858, 859, 860], [861], [862, 863, 864, 865], [866,
                    867, 868, 869, 870, 871, 872]]
                  else
                    [[873, 874, 875, 876, 877, 878, 879, 880, 881, 882], [883, 884, 885, 886, 887, 888], [889,
                    890, 891, 892, 893, 894, 895, 896, 897, 898, 899], [900, 901, 902, 903, 904, 905, 906, 907,
                    908, 909, 910, 911, 912, 913, 914, 915], [595], [695], [696, 697], [916]]
    else
      if b < 173 then
        if b < 144 then
          if b < 129 then
            if b < 122 then
              if b < 118 then
                if b < 116 then
                  [[917, 918], [919, 920, 921], [595], [605], [606, 607], [695], [696, 697], [698]]
                else
                  if b < 117 then
                    [[699, 700], [701, 702], [703, 704, 705, 706], [916], [917, 918], [919, 920, 921], [922],
                    [923, 924]]
                  else
                    [[925, 926], [927, 928, 929, 930], [931, 932, 933], [934, 935, 936, 937, 938, 939], [595],
                    [596], [605], [606, 607]]
              else
                if b < 120 then
                  if b < 119 then
                    [[608], [609, 610], [611, 612], [613, 614, 615, 616], [695], [698], [699, 700], [701, 702]]
                  else
                    [[703, 704, 705, 706], [707], [708], [709, 710], [711, 712, 713, 714], [715], [716, 717,
                    718, 719], [720, 721, 722, 723, 724, 725, 726]]
                else
                  if b < 121 then
                    [[916], [922], [923, 924], [925, 926], [927, 928, 929, 930], [931, 932, 933], [934, 935,
                    936, 937, 938, 939], [940]]
                  else
                    [[941], [942, 943], [944, 945, 946, 947], [948], [949, 950, 951, 952], [953, 954, 955, 956,
                    957, 958, 959], [960], [961, 962, 963, 964, 965, 966]]
            else
              if b < 125 then
                if b < 123 then
                  [[967, 968, 969, 970, 971, 972, 973, 974, 975, 976], [595], [605], [606, 607], [635], [636,
                  637], [638, 639, 640], [695]]
                else
                  if b < 124 then
                    [[696, 697], [698], [699, 700], [701, 702], [703, 704, 705, 706], [764], [765, 766], [767,
                    768, 769]]
                  else
                    [[770, 771], [772, 773, 774, 775], [776, 777, 778, 779, 780, 781], [916], [917, 918], [919,
                    920, 921], [922], [923, 924]]
              else
                if b < 127 then
                  if b < 126 then
                    [[925, 926], [927, 928, 929, 930], [931, 932, 933], [934, 935, 936, 937, 938, 939], [977],
                    [978, 979], [980, 981, 982], [983, 984]]
                  else
                    [[985, 986, 987, 988], [989, 990, 991, 992, 993, 994], [995, 996, 997], [998, 999, 1000,
                    1001, 1002, 1003], [1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012], [595], [596],
                    [605]]
                else
                  if b < 128 then
                    [[606, 607], [608], [609, 610], [611, 612], [613, 614, 615, 616], [635], [636, 637], [638,
                    639, 640]]
                  else
                    [[641], [642, 643], [644, 645], [646, 647, 648, 649], [650, 651, 652], [653, 654, 655, 656,
                    657, 658], [695], [698]]
          else
            if b < 136 then
              if b < 132 then
                if b < 130 then
                  [[699, 700], [701, 702], [703, 704, 705, 706], [707], [708], [709, 710], [711, 712, 713, 714],
                  [715]]
                else
                  if b < 131 then
                    [[716, 717, 718, 719], [720, 721, 722, 723, 724, 725, 726], [764], [765, 766], [767, 768,
                    769], [770, 771], [772, 773, 774, 775], [776, 777, 778, 779, 780, 781]]
                  else
                    [[782], [783], [784, 785], [786, 787, 788, 789], [790, 791, 792], [793, 794, 795, 796, 797,
                    798], [799], [800, 801, 802, 803]]
              else
                if b < 134 then
                  if b < 133 then
                    [[804, 805, 806, 807, 808, 809, 810], [811, 812, 813, 814, 815, 816], [817, 818, 819, 820,
                    821, 822, 823, 824, 825, 826, 827], [916], [922], [923, 924], [925, 926], [927, 928, 929,
                    930]]
                  else
                    [[931, 932, 933], [934, 935, 936, 937, 938, 939], [940], [941], [942, 943], [944, 945, 946,
                    947], [948], [949, 950, 951, 952]]
                else
                  if b < 135 then
                    [[953, 954, 955, 956, 957, 958, 959], [960], [961, 962, 963, 964, 965, 966], [967, 968, 969,
                    970, 971, 972, 973, 974, 975, 976], [977], [978, 979], [980, 981, 982], [983, 984]]
                  else
                    [[985, 986, 987, 988], [989, 990, 991, 992, 993, 994], [995, 996, 997], [998, 999, 1000,
                    1001, 1002, 1003], [1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012], [1013], [1014],
                    [1015, 1016]]
            else
              if b < 140 then
                if b < 138 then
                  if b < 137 then
                    [[1017, 1018, 1019, 1020], [1021, 1022, 1023], [1024, 1025, 1026, 1027, 1028, 1029], [1030],
                    [1031, 1032, 1033, 1034], [1035, 1036, 1037, 1038, 1039, 1040, 1041], [1042, 1043, 1044,
                    1045, 1046, 1047], [1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058]]
                  else
                    [[1059], [1060, 1061, 1062, 1063, 1064, 1065], [1066, 1067, 1068, 1069, 1070, 1071, 1072,
                    1073, 1074, 1075], [1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084], [1085, 1086,
                    1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100], [595],
                    [596], [599]]
                else
                  if b < 139 then
                    [[605], [606, 607], [608], [609, 610], [611, 612], [613, 614, 615, 616], [617], [618, 619]]
                  else
                    [[623, 624], [625, 626, 627, 628], [635], [636, 637], [638, 639, 640], [641], [642, 643],
                    [644, 645]]
              else
                if b < 142 then
                  if b < 141 then
                    [[646, 647, 648, 649], [650, 651, 652], [653, 654, 655, 656, 657, 658], [659], [660, 661],
                    [662, 663, 664], [665, 666], [667, 668, 669, 670]]
                  else
                    [[671, 672, 673, 674, 675, 676], [677, 678, 679], [680, 681, 682, 683, 684, 685], [686, 687,
                    688, 689, 690, 691, 692, 693, 694], [695], [698], [699, 700], [701, 702]]
                else
                  if b < 143 then
                    [[703, 704, 705, 706], [707], [708], [709, 710], [711, 712, 713, 714], [715], [716, 717,
                    718, 719], [720, 721, 722, 723, 724, 725, 726]]
                  else
                    [[727], [728], [730, 731], [732, 733, 734, 735], [742], [743, 744, 745, 746], [747, 748,
                    749, 750, 751, 752, 753], [764]]
        else
          if b < 158 then
            if b < 151 then
              if b < 147 then
                if b < 145 then
                  [[765, 766], [767, 768, 769], [770, 771], [772, 773, 774, 775], [776, 777, 778, 779, 780,
                  781], [782], [783], [784, 785]]
                else
                  if b < 146 then
                    [[786, 787, 788, 789], [790, 791, 792], [793, 794, 795, 796, 797, 798], [799], [800, 801,
                    802, 803], [804, 805, 806, 807, 808, 809, 810], [811, 812, 813, 814, 815, 816], [817, 818,
                    819, 820, 821, 822, 823, 824, 825, 826, 827]]
                  else
                    [[828], [829], [830], [831, 832], [833, 834, 835, 836], [837, 838, 839, 840, 841, 842],
                    [843, 844, 845], [846, 847, 848, 849, 850, 851]]
              else
                if b < 149 then
                  if b < 148 then
                    [[852, 853, 854, 855, 856, 857, 858, 859, 860], [861], [862, 863, 864, 865], [866, 867, 868,
                    869, 870, 871, 872], [873, 874, 875, 876, 877, 878, 879, 880, 881, 882], [883, 884, 885,
                    886, 887, 888], [889, 890, 891, 892, 893, 894, 895, 896, 897, 898, 899], [900, 901, 902,
                    903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 915]]
                  else
                    [[916], [922], [923, 924], [925, 926], [927, 928, 929, 930], [940], [941], [942, 943]]
                else
                  if b < 150 then
                    [[944, 945, 946, 947], [948], [949, 950, 951, 952], [953, 954, 955, 956, 957, 958, 959],
                    [977], [978, 979], [980, 981, 982], [983, 984]]
                  else
                    [[985, 986, 987, 988], [989, 990, 991, 992, 993, 994], [995, 996, 997], [998, 999, 1000,
                    1001, 1002, 1003], [1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012], [1013], [1014],
                    [1015, 1016]]
            else
              if b < 154 then
                if b < 152 then
                  [[1017, 1018, 1019, 1020], [1021, 1022, 1023], [1024, 1025, 1026, 1027, 1028, 1029], [1030],
                  [1031, 1032, 1033, 1034], [1035, 1036, 1037, 1038, 1039, 1040, 1041], [1042, 1043, 1044, 1045,
                  1046, 1047], [1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058]]
                else
                  if b < 153 then
                    [[1059], [1060, 1061, 1062, 1063, 1064, 1065], [1066, 1067, 1068, 1069, 1070, 1071, 1072,
                    1073, 1074, 1075], [1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084], [1085, 1086,
                    1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100], [1101],
                    [1102], [1103]]
                  else
                    [[1104, 1105], [1106, 1107, 1108, 1109], [1110, 1111, 1112, 1113], [1114, 1115, 1116],
                    [1117, 1118, 1119, 1120, 1121, 1122], [1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130,
                    1131], [1132], [1133, 1134, 1135, 1136]]
              else
                if b < 156 then
                  if b < 155 then
                    [[1137, 1138, 1139, 1140, 1141, 1142, 1143], [1144, 1145, 1146, 1147, 1148, 1149, 1150],
                    [1151, 1152, 1153, 1154, 1155, 1156], [1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165,
                    1166, 1167], [1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180,
                    1181, 1182, 1183], [1184], [1185, 1186, 1187, 1188], [1189, 1190, 1191, 1192, 1193, 1194,
                    1195]]
                  else
                    [[1196, 1197, 1198, 1199, 1200, 1201, 1202, 1203, 1204], [1205, 1206, 1207, 1208, 1209,
                    1210, 1211, 1212, 1213, 1214, 1215, 1216, 1217, 1218, 1219, 1220], [1221, 1222, 1223, 1224,
                    1225, 1226, 1227, 1228, 1229, 1230, 1231, 1232, 1233, 1234, 1235, 1236, 1237, 1238, 1239,
                    1240, 1241, 1242], [595], [1243], [1244, 1245], [595], [695]]
                else
                  if b < 157 then
                    [[696, 697], [1243], [1244, 1245], [1246], [1247, 1248], [1249, 1250], [1251, 1252, 1253,
                    1254], [595]]
                  else
                    [[605], [695], [696, 697], [698], [699, 700], [701, 702], [703, 704, 705, 706], [1243]]
          else
            if b < 165 then
              if b < 161 then
                if b < 159 then
                  [[1246], [1247, 1248], [1249, 1250], [1251, 1252, 1253, 1254], [1255], [1256], [1257, 1258],
                  [1259, 1260, 1261, 1262]]
                else
                  if b < 160 then
                    [[1263], [1264, 1265, 1266, 1267], [1268, 1269, 1270, 1271, 1272, 1273, 1274], [595], [596],
                    [605], [608], [609]]
                  else
                    [[695], [698], [699, 700], [701, 702], [703, 704, 705, 706], [707], [708], [709, 710]]
              else
                if b < 163 then
                  if b < 162 then
                    [[711, 712, 713, 714], [715], [716, 717, 718, 719], [720, 721, 722, 723, 724, 725, 726],
                    [1243], [1246], [1249], [1255]]
                  else
                    [[1256], [1257, 1258], [1259, 1260, 1261, 1262], [1263], [1264, 1265, 1266, 1267], [1268,
                    1269, 1270, 1271, 1272, 1273, 1274], [1275], [1276]]
                else
                  if b < 164 then
                    [[1277], [1278, 1279], [1280], [1281, 1282, 1283, 1284], [1285, 1286, 1287, 1288, 1289,
                    1290, 1291], [1292], [1293, 1294], [1295, 1296, 1297, 1298, 1299, 1300, 1301]]
                  else
                    [[1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309, 1310, 1311, 1312], [595], [596], [599],
                    [605], [608], [609], [617]]
            else
              if b < 169 then
                if b < 167 then
                  if b < 166 then
                    [[618], [620], [695], [698], [699, 700], [701, 702], [703, 704, 705, 706], [707]]
                  else
                    [[708], [709, 710], [711, 712, 713, 714], [715], [716, 717, 718, 719], [720, 721, 722, 723,
                    724, 725, 726], [727], [728]]
                else
                  if b < 168 then
                    [[729], [730, 731], [732, 733, 734, 735], [736, 737, 738, 739, 740, 741], [742], [743, 744,
                    745, 746], [747, 748, 749, 750, 751, 752, 753], [754, 755, 756, 757, 758, 759, 760, 761,
                    762, 763]]
                  else
                    [[1243], [1246], [1249], [1255], [1256], [1257, 1258], [1259, 1260, 1261, 1262], [1263]]
              else
                if b < 171 then
                  if b < 170 then
                    [[1264, 1265, 1266, 1267], [1268, 1269, 1270, 1271, 1272, 1273, 1274], [1275], [1276],
                    [1277], [1278, 1279], [1280], [1281, 1282, 1283, 1284]]
                  else
                    [[1285, 1286, 1287, 1288, 1289, 1290, 1291], [1292], [1293, 1294], [1295, 1296, 1297, 1298,
                    1299, 1300, 1301], [1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309, 1310, 1311, 1312],
                    [1313], [1314], [1315]]
                else
                  if b < 172 then
                    [[1316], [1317, 1318], [1319, 1320, 1321], [1322], [1323, 1324, 1325, 1326], [1327, 1328,
                    1329, 1330, 1331, 1332, 1333], [1334, 1335, 1336, 1337, 1338, 1339, 1340, 1341, 1342, 1343],
                    [1344]]
                  else
                    [[1345, 1346], [1347, 1348, 1349, 1350, 1351, 1352, 1353], [1354, 1355, 1356, 1357, 1358,
                    1359, 1360, 1361, 1362, 1363, 1364], [1365, 1366, 1367, 1368, 1369, 1370, 1371, 1372, 1373,
                    1374, 1375, 1376, 1377, 1378, 1379], [595], [605], [635], [695]]
      else
        if b < 202 then
          if b < 187 then
            if b < 180 then
              if b < 176 then
                if b < 174 then
                  [[696, 697], [698], [699, 700], [701, 702], [703, 704, 705, 706], [764], [765, 766], [767,
                  768, 769]]
                else
                  if b < 175 then
                    [[770, 771], [772, 773, 774, 775], [776, 777, 778, 779, 780, 781], [1243], [1246], [1247,
                    1248], [1249, 1250], [1251, 1252, 1253, 1254]]
                  else
                    [[1255], [1256], [1257, 1258], [1259, 1260, 1261, 1262], [1263], [1264, 1265, 1266, 1267],
                    [1268, 1269, 1270, 1271, 1272, 1273, 1274], [1380]]
              else
                if b < 178 then
                  if b < 177 then
                    [[1381], [1382], [1383, 1384], [1385, 1386, 1387, 1388], [1389, 1390, 1391, 1392, 1393,
                    1394], [1395], [1396, 1397, 1398, 1399], [1400, 1401, 1402, 1403, 1404, 1405, 1406]]
                  else
                    [[1407, 1408, 1409, 1410, 1411, 1412, 1413, 1414, 1415, 1416], [595], [596], [605], [608],
                    [609], [635], [641]]
                else
                  if b < 179 then
                    [[642], [695], [698], [699, 700], [701, 702], [703, 704, 705, 706], [707], [708]]
                  else
                    [[709, 710], [711, 712, 713, 714], [715], [716, 717, 718, 719], [720, 721, 722, 723, 724,
                    725, 726], [764], [765, 766], [767, 768, 769]]
            else
              if b < 183 then
                if b < 181 then
                  [[770, 771], [772, 773, 774, 775], [776, 777, 778, 779, 780, 781], [782], [783], [784, 785],
                  [786, 787, 788, 789], [790, 791, 792]]
                else
                  if b < 182 then
                    [[793, 794, 795, 796, 797, 798], [799], [800, 801, 802, 803], [804, 805, 806, 807, 808, 809,
                    810], [811, 812, 813, 814, 815, 816], [817, 818, 819, 820, 821, 822, 823, 824, 825, 826,
                    827], [1243], [1246]]
                  else
                    [[1249], [1255], [1256], [1257, 1258], [1259, 1260, 1261, 1262], [1263], [1264, 1265, 1266,
                    1267], [1268, 1269, 1270, 1271, 1272, 1273, 1274]]
              else
                if b < 185 then
                  if b < 184 then
                    [[1275], [1276], [1277], [1278, 1279], [1280], [1281, 1282, 1283, 1284], [1285, 1286, 1287,
                    1288, 1289, 1290, 1291], [1292]]
                  else
                    [[1293, 1294], [1295, 1296, 1297, 1298, 1299, 1300, 1301], [1302, 1303, 1304, 1305, 1306,
                    1307, 1308, 1309, 1310, 1311, 1312], [1380], [1381], [1382], [1383, 1384], [1385, 1386,
                    1387, 1388]]
                else
                  if b < 186 then
                    [[1389, 1390, 1391, 1392, 1393, 1394], [1395], [1396, 1397, 1398, 1399], [1400, 1401, 1402,
                    1403, 1404, 1405, 1406], [1407, 1408, 1409, 1410, 1411, 1412, 1413, 1414, 1415, 1416],
                    [1417], [1418], [1419]]
                  else
                    [[1420, 1421], [1422], [1423, 1424], [1425], [1426, 1427, 1428, 1429], [1430, 1431, 1432,
                    1433, 1434, 1435, 1436], [1437, 1438, 1439, 1440, 1441, 1442], [1443, 1444, 1445, 1446,
                    1447, 1448, 1449, 1450, 1451, 1452, 1453]]
          else
            if b < 194 then
              if b < 190 then
                if b < 188 then
                  [[1454], [1455, 1456], [1457, 1458, 1459, 1460, 1461, 1462, 1463], [1464, 1465, 1466, 1467,
                  1468, 1469, 1470, 1471, 1472, 1473, 1474], [1475, 1476, 1477, 1478, 1479, 1480, 1481, 1482,
                  1483, 1484], [1485, 1486, 1487, 1488, 1489, 1490, 1491, 1492, 1493, 1494, 1495, 1496, 1497,
                  1498, 1499, 1500, 1501], [595], [596]]
                else
                  if b < 189 then
                    [[599], [605], [608], [609], [617], [618], [620], [635]]
                  else
                    [[641], [642], [659], [660], [662], [695], [698], [699, 700]]
              else
                if b < 192 then
                  if b < 191 then
                    [[701, 702], [703, 704, 705, 706], [707], [708], [709, 710], [711, 712, 713, 714], [715],
                    [716, 717, 718, 719]]
                  else
                    [[720, 721, 722, 723, 724, 725, 726], [727], [728], [729], [730, 731], [732, 733, 734, 735],
                    [736, 737, 738, 739, 740, 741], [742]]
                else
                  if b < 193 then
                    [[743, 744, 745, 746], [747, 748, 749, 750, 751, 752, 753], [754, 755, 756, 757, 758, 759,
                    760, 761, 762, 763], [764], [765, 766], [767, 768, 769], [770, 771], [772, 773, 774, 775]]
                  else
                    [[776, 777, 778, 779, 780, 781], [782], [783], [784, 785], [786, 787, 788, 789], [790, 791,
                    792], [793, 794, 795, 796, 797, 798], [799]]
            else
              if b < 198 then
                if b < 196 then
                  if b < 195 then
                    [[800, 801, 802, 803], [804, 805, 806, 807, 808, 809, 810], [811, 812, 813, 814, 815, 816],
                    [817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827], [828], [829], [830], [831, 832]]
                  else
                    [[833, 834, 835, 836], [837, 838, 839, 840, 841, 842], [843, 844, 845], [846, 847, 848, 849,
                    850, 851], [852, 853, 854, 855, 856, 857, 858, 859, 860], [861], [862, 863, 864, 865], [866,
                    867, 868, 869, 870, 871, 872]]
                else
                  if b < 197 then
                    [[873, 874, 875, 876, 877, 878, 879, 880, 881, 882], [883, 884, 885, 886, 887, 888], [889,
                    890, 891, 892, 893, 894, 895, 896, 897, 898, 899], [900, 901, 902, 903, 904, 905, 906, 907,
                    908, 909, 910, 911, 912, 913, 914, 915], [1243], [1246], [1249], [1255]]
                  else
                    [[1256], [1257, 1258], [1259, 1260, 1261, 1262], [1263], [1264, 1265, 1266, 1267], [1268,
                    1269, 1270, 1271, 1272, 1273, 1274], [1275], [1276]]
              else
                if b < 200 then
                  if b < 199 then
                    [[1277], [1278, 1279], [1280], [1281, 1282, 1283, 1284], [1285, 1286, 1287, 1288, 1289,
                    1290, 1291], [1292], [1293, 1294], [1295, 1296, 1297, 1298, 1299, 1300, 1301]]
                  else
                    [[1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309, 1310, 1311, 1312], [1313], [1314], [1315],
                    [1316], [1317, 1318], [1319, 1320, 1321], [1322]]
                else
                  if b < 201 then
                    [[1323, 1324, 1325, 1326], [1327, 1328, 1329, 1330, 1331, 1332, 1333], [1334, 1335, 1336,
                    1337, 1338, 1339, 1340, 1341, 1342, 1343], [1344], [1345, 1346], [1347, 1348, 1349, 1350,
                    1351, 1352, 1353], [1354, 1355, 1356, 1357, 1358, 1359, 1360, 1361, 1362, 1363, 1364],
                    [1365, 1366, 1367, 1368, 1369, 1370, 1371, 1372, 1373, 1374, 1375, 1376, 1377, 1378, 1379]]
                  else
                    [[1380], [1381], [1382], [1383, 1384], [1385, 1386, 1387, 1388], [1389, 1390, 1391, 1392,
                    1393, 1394], [1395], [1396, 1397, 1398, 1399]]
        else
          if b < 216 then
            if b < 209 then
              if b < 205 then
                if b < 203 then
                  [[1400, 1401, 1402, 1403, 1404, 1405, 1406], [1407, 1408, 1409, 1410, 1411, 1412, 1413, 1414,
                  1415, 1416], [1417], [1418], [1419], [1420, 1421], [1422], [1423, 1424]]
                else
                  if b < 204 then
                    [[1425], [1426, 1427, 1428, 1429], [1430, 1431, 1432, 1433, 1434, 1435, 1436], [1437, 1438,
                    1439, 1440, 1441, 1442], [1443, 1444, 1445, 1446, 1447, 1448, 1449, 1450, 1451, 1452, 1453],
                    [1454], [1455, 1456], [1457, 1458, 1459, 1460, 1461, 1462, 1463]]
                  else
                    [[1464, 1465, 1466, 1467, 1468, 1469, 1470, 1471, 1472, 1473, 1474], [1475, 1476, 1477,
                    1478, 1479, 1480, 1481, 1482, 1483, 1484], [1485, 1486, 1487, 1488, 1489, 1490, 1491, 1492,
                    1493, 1494, 1495, 1496, 1497, 1498, 1499, 1500, 1501], [1502], [1503], [1504], [1505],
                    [1506, 1507]]
              else
                if b < 207 then
                  if b < 206 then
                    [[1508, 1509, 1510], [1511], [1512, 1513], [1514, 1515, 1516], [1517], [1518, 1519, 1520,
                    1521], [1522, 1523, 1524, 1525, 1526, 1527, 1528], [1529, 1530, 1531, 1532, 1533, 1534,
                    1535, 1536, 1537, 1538]]
                  else
                    [[1539, 1540, 1541, 1542, 1543, 1544], [1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552,
                    1553, 1554, 1555], [1556, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567,
                    1568, 1569, 1570, 1571], [1572], [1573, 1574], [1575, 1576, 1577, 1578, 1579, 1580, 1581],
                    [1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592], [1593, 1594, 1595, 1596,
                    1597, 1598, 1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607]]
                else
                  if b < 208 then
                    [[1608, 1609, 1610, 1611, 1612, 1613, 1614, 1615, 1616, 1617], [1618, 1619, 1620, 1621,
                    1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1632, 1633, 1634], [1635, 1636,
                    1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1645, 1646, 1647, 1648, 1649, 1650, 1651,
                    1652, 1653, 1654, 1655, 1656, 1657, 1658], [595], [695], [696, 697], [916], [917, 918]]
                  else
                    [[919, 920, 921], [1243], [1244, 1245], [1246], [1247, 1248], [1249, 1250], [1251, 1252,
                    1253, 1254], [1659]]
            else
              if b < 212 then
                if b < 210 then
                  [[1660, 1661], [1662, 1663, 1664], [1665, 1666], [1667, 1668, 1669, 1670], [1671, 1672, 1673,
                  1674, 1675, 1676], [595], [605], [695]]
                else
                  if b < 211 then
                    [[696, 697], [698], [699, 700], [701, 702], [703, 704, 705, 706], [916], [917, 918], [919,
                    920, 921]]
                  else
                    [[922], [923, 924], [925, 926], [927, 928, 929, 930], [931, 932, 933], [934, 935, 936, 937,
                    938, 939], [1243], [1246]]
              else
                if b < 214 then
                  if b < 213 then
                    [[1247, 1248], [1249, 1250], [1251, 1252, 1253, 1254], [1255], [1256], [1257, 1258], [1259,
                    1260, 1261, 1262], [1263]]
                  else
                    [[1264, 1265, 1266, 1267], [1268, 1269, 1270, 1271, 1272, 1273, 1274], [1659], [1660, 1661],
                    [1662, 1663, 1664], [1665, 1666], [1667, 1668, 1669, 1670], [1671, 1672, 1673, 1674, 1675,
                    1676]]
                else
                  if b < 215 then
                    [[1677], [1678], [1679, 1680], [1681, 1682, 1683, 1684], [1685, 1686, 1687], [1688, 1689,
                    1690, 1691, 1692, 1693], [1694], [1695, 1696, 1697, 1698]]
                  else
                    [[1699, 1700, 1701, 1702, 1703, 1704, 1705], [1706, 1707, 1708, 1709, 1710, 1711], [1712,
                    1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722], [595], [596], [605], [608],
                    [609]]
          else
            if b < 223 then
              if b < 219 then
                if b < 217 then
                  [[695], [698], [699, 700], [701, 702], [703, 704, 705, 706], [707], [708], [709, 710]]
                else
                  if b < 218 then
                    [[711, 712, 713, 714], [715], [716, 717, 718, 719], [720, 721, 722, 723, 724, 725, 726],
                    [916], [922], [923, 924], [925, 926]]
                  else
                    [[927, 928, 929, 930], [931, 932, 933], [934, 935, 936, 937, 938, 939], [940], [941], [942,
                    943], [944, 945, 946, 947], [948]]
              else
                if b < 221 then
                  if b < 220 then
                    [[949, 950, 951, 952], [953, 954, 955, 956, 957, 958, 959], [960], [961, 962, 963, 964, 965,
                    966], [967, 968, 969, 970, 971, 972, 973, 974, 975, 976], [1243], [1246], [1249]]
                  else
                    [[1255], [1256], [1257, 1258], [1259, 1260, 1261, 1262], [1263], [1264, 1265, 1266, 1267],
                    [1268, 1269, 1270, 1271, 1272, 1273, 1274], [1275]]
                else
                  if b < 222 then
                    [[1276], [1277], [1278, 1279], [1280], [1281, 1282, 1283, 1284], [1285, 1286, 1287, 1288,
                    1289, 1290, 1291], [1292], [1293, 1294]]
                  else
                    [[1295, 1296, 1297, 1298, 1299, 1300, 1301], [1302, 1303, 1304, 1305, 1306, 1307, 1308,
                    1309, 1310, 1311, 1312], [1659], [1665], [1677], [1678], [1679, 1680], [1681, 1682, 1683,
                    1684]]
            else
              if b < 227 then
                if b < 225 then
                  if b < 224 then
                    [[1685, 1686, 1687], [1688, 1689, 1690, 1691, 1692, 1693], [1694], [1695, 1696, 1697, 1698],
                    [1699, 1700, 1701, 1702, 1703, 1704, 1705], [1706, 1707, 1708, 1709, 1710, 1711], [1712,
                    1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722], [1723]]
                  else
                    [[1724], [1725], [1726, 1727], [1728], [1729, 1730, 1731, 1732], [1733, 1734, 1735, 1736,
                    1737, 1738, 1739], [1740], [1741, 1742, 1743, 1744, 1745, 1746]]
                else
                  if b < 226 then
                    [[1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1756], [1757], [1758, 1759], [1760,
                    1761, 1762, 1763, 1764, 1765, 1766], [1767, 1768, 1769, 1770, 1771, 1772, 1773, 1774, 1775,
                    1776, 1777], [1778, 1779], [1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789,
                    1790], [1791, 1792, 1793, 1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804,
                    1805, 1806, 1807]]
                  else
                    [[595], [605], [635], [695], [696, 697], [698], [699, 700], [701, 702]]
              else
                if b < 229 then
                  if b < 228 then
                    [[703, 704, 705, 706], [764], [765, 766], [767, 768, 769], [770, 771], [772, 773, 774, 775],
                    [776, 777, 778, 779, 780, 781], [916]]
                  else
                    [[917, 918], [919, 920, 921], [922], [923, 924], [925, 926], [927, 928, 929, 930], [931,
                    932, 933], [934, 935, 936, 937, 938, 939]]
                else
                  if b < 230 then
                    [[977], [978, 979], [980, 981, 982], [983, 984], [985, 986, 987, 988], [989, 990, 991, 992,
                    993, 994], [995, 996, 997], [998, 999, 1000, 1001, 1002, 1003]]
                  else
                    [[1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012], [1243], [1246], [1247, 1248],
                    [1249, 1250], [1251, 1252, 1253, 1254], [1255], [1256]]
  else
    if b < 346 then
      if b < 288 then
        if b < 259 then
          if b < 245 then
            if b < 238 then
              if b < 234 then
                if b < 232 then
                  [[1257, 1258], [1259, 1260, 1261, 1262], [1263], [1264, 1265, 1266, 1267], [1268, 1269, 1270,
                  1271, 1272, 1273, 1274], [1380], [1381], [1382]]
                else
                  if b < 233 then
                    [[1383, 1384], [1385, 1386, 1387, 1388], [1389, 1390, 1391, 1392, 1393, 1394], [1395],
                    [1396, 1397, 1398, 1399], [1400, 1401, 1402, 1403, 1404, 1405, 1406], [1407, 1408, 1409,
                    1410, 1411, 1412, 1413, 1414, 1415, 1416], [1659]]
                  else
                    [[1660, 1661], [1662, 1663, 1664], [1665, 1666], [1667, 1668, 1669, 1670], [1671, 1672,
                    1673, 1674, 1675, 1676], [1677], [1678], [1679, 1680]]
              else
                if b < 236 then
                  if b < 235 then
                    [[1681, 1682, 1683, 1684], [1685, 1686, 1687], [1688, 1689, 1690, 1691, 1692, 1693], [1694],
                    [1695, 1696, 1697, 1698], [1699, 1700, 1701, 1702, 1703, 1704, 1705], [1706, 1707, 1708,
                    1709, 1710, 1711], [1712, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722]]
                  else
                    [[1808], [1809], [1810], [1811, 1812], [1813, 1814, 1815, 1816], [1817, 1818, 1819, 1820,
                    1821, 1822], [1823, 1824, 1825], [1826, 1827, 1828, 1829, 1830, 1831]]
                else
                  if b < 237 then
                    [[1832, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840], [1841], [1842, 1843, 1844, 1845],
                    [1846, 1847, 1848, 1849, 1850, 1851, 1852], [1853, 1854, 1855, 1856, 1857, 1858, 1859, 1860,
                    1861, 1862], [1863, 1864, 1865, 1866, 1867, 1868], [1869, 1870, 1871, 1872, 1873, 1874,
                    1875, 1876, 1877, 1878, 1879], [1880, 1881, 1882, 1883, 1884, 1885, 1886, 1887, 1888, 1889,
                    1890, 1891, 1892, 1893, 1894, 1895]]
                  else
                    [[595], [596], [605], [608], [609], [635], [641], [642]]
            else
              if b < 241 then
                if b < 239 then
                  [[695], [698], [699, 700], [701, 702], [703, 704, 705, 706], [707], [708], [709, 710]]
                else
                  if b < 240 then
                    [[711, 712, 713, 714], [715], [716, 717, 718, 719], [720, 721, 722, 723, 724, 725, 726],
                    [764], [765, 766], [767, 768, 769], [770, 771]]
                  else
                    [[772, 773, 774, 775], [776, 777, 778, 779, 780, 781], [782], [783], [784, 785], [786, 787,
                    788, 789], [790, 791, 792], [793, 794, 795, 796, 797, 798]]
              else
                if b < 243 then
                  if b < 242 then
                    [[799], [800, 801, 802, 803], [804, 805, 806, 807, 808, 809, 810], [811, 812, 813, 814, 815,
                    816], [817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827], [916], [922], [923, 924]]
                  else
                    [[925, 926], [927, 928, 929, 930], [931, 932, 933], [934, 935, 936, 937, 938, 939], [940],
                    [941], [942, 943], [944, 945, 946, 947]]
                else
                  if b < 244 then
                    [[948], [949, 950, 951, 952], [953, 954, 955, 956, 957, 958, 959], [960], [961, 962, 963,
                    964, 965, 966], [967, 968, 969, 970, 971, 972, 973, 974, 975, 976], [977], [978, 979]]
                  else
                    [[980, 981, 982], [983, 984], [985, 986, 987, 988], [989, 990, 991, 992, 993, 994], [995,
                    996, 997], [998, 999, 1000, 1001, 1002, 1003], [1004, 1005, 1006, 1007, 1008, 1009, 1010,
                    1011, 1012], [1013]]
          else
            if b < 252 then
              if b < 248 then
                if b < 246 then
                  [[1014], [1015, 1016], [1017, 1018, 1019, 1020], [1021, 1022, 1023], [1024, 1025, 1026, 1027,
                  1028, 1029], [1030], [1031, 1032, 1033, 1034], [1035, 1036, 1037, 1038, 1039, 1040, 1041]]
                else
                  if b < 247 then
                    [[1042, 1043, 1044, 1045, 1046, 1047], [1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055,
                    1056, 1057, 1058], [1059], [1060, 1061, 1062, 1063, 1064, 1065], [1066, 1067, 1068, 1069,
                    1070, 1071, 1072, 1073, 1074, 1075], [1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084],
                    [1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099,
                    1100], [1243]]
                  else
                    [[1246], [1249], [1255], [1256], [1257, 1258], [1259, 1260, 1261, 1262], [1263], [1264,
                    1265, 1266, 1267]]
              else
                if b < 250 then
                  if b < 249 then
                    [[1268, 1269, 1270, 1271, 1272, 1273, 1274], [1275], [1276], [1277], [1278, 1279], [1280],
                    [1281, 1282, 1283, 1284], [1285, 1286, 1287, 1288, 1289, 1290, 1291]]
                  else
                    [[1292], [1293, 1294], [1295, 1296, 1297, 1298, 1299, 1300, 1301], [1302, 1303, 1304, 1305,
                    1306, 1307, 1308, 1309, 1310, 1311, 1312], [1380], [1381], [1382], [1383, 1384]]
                else
                  if b < 251 then
                    [[1385, 1386, 1387, 1388], [1389, 1390, 1391, 1392, 1393, 1394], [1395], [1396, 1397, 1398,
                    1399], [1400, 1401, 1402, 1403, 1404, 1405, 1406], [1407, 1408, 1409, 1410, 1411, 1412,
                    1413, 1414, 1415, 1416], [1417], [1418]]
                  else
                    [[1419], [1420, 1421], [1422], [1423, 1424], [1425], [1426, 1427, 1428, 1429], [1430, 1431,
                    1432, 1433, 1434, 1435, 1436], [1437, 1438, 1439, 1440, 1441, 1442]]
            else
              if b < 255 then
                if b < 253 then
                  [[1443, 1444, 1445, 1446, 1447, 1448, 1449, 1450, 1451, 1452, 1453], [1454], [1455, 1456],
                  [1457, 1458, 1459, 1460, 1461, 1462, 1463], [1464, 1465, 1466, 1467, 1468, 1469, 1470, 1471,
                  1472, 1473, 1474], [1475, 1476, 1477, 1478, 1479, 1480, 1481, 1482, 1483, 1484], [1485, 1486,
                  1487, 1488, 1489, 1490, 1491, 1492, 1493, 1494, 1495, 1496, 1497, 1498, 1499, 1500, 1501],
                  [1659]]
                else
                  if b < 254 then
                    [[1665], [1677], [1678], [1679, 1680], [1681, 1682, 1683, 1684], [1685, 1686, 1687], [1688,
                    1689, 1690, 1691, 1692, 1693], [1694]]
                  else
                    [[1695, 1696, 1697, 1698], [1699, 1700, 1701, 1702, 1703, 1704, 1705], [1706, 1707, 1708,
                    1709, 1710, 1711], [1712, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722],
                    [1723], [1724], [1725], [1726, 1727]]
              else
                if b < 257 then
                  if b < 256 then
                    [[1728], [1729, 1730, 1731, 1732], [1733, 1734, 1735, 1736, 1737, 1738, 1739], [1740],
                    [1741, 1742, 1743, 1744, 1745, 1746], [1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755,
                    1756], [1757], [1758, 1759]]
                  else
                    [[1760, 1761, 1762, 1763, 1764, 1765, 1766], [1767, 1768, 1769, 1770, 1771, 1772, 1773,
                    1774, 1775, 1776, 1777], [1778, 1779], [1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787,
                    1788, 1789, 1790], [1791, 1792, 1793, 1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802,
                    1803, 1804, 1805, 1806, 1807], [1808], [1809], [1810]]
                else
                  if b < 258 then
                    [[1811, 1812], [1813, 1814, 1815, 1816], [1817, 1818, 1819, 1820, 1821, 1822], [1823, 1824,
                    1825], [1826, 1827, 1828, 1829, 1830, 1831], [1832, 1833, 1834, 1835, 1836, 1837, 1838,
                    1839, 1840], [1841], [1842, 1843, 1844, 1845]]
                  else
                    [[1846, 1847, 1848, 1849, 1850, 1851, 1852], [1853, 1854, 1855, 1856, 1857, 1858, 1859,
                    1860, 1861, 1862], [1863, 1864, 1865, 1866, 1867, 1868], [1869, 1870, 1871, 1872, 1873,
                    1874, 1875, 1876, 1877, 1878, 1879], [1880, 1881, 1882, 1883, 1884, 1885, 1886, 1887, 1888,
                    1889, 1890, 1891, 1892, 1893, 1894, 1895], [1896], [1897], [1898]]
        else
          if b < 273 then
            if b < 266 then
              if b < 262 then
                if b < 260 then
                  [[1899, 1900], [1901], [1902, 1903], [1904], [1905, 1906, 1907, 1908], [1909, 1910, 1911,
                  1912, 1913, 1914, 1915], [1916, 1917, 1918, 1919, 1920, 1921], [1922, 1923, 1924, 1925, 1926,
                  1927, 1928, 1929, 1930, 1931, 1932]]
                else
                  if b < 261 then
                    [[1933], [1934, 1935, 1936, 1937, 1938, 1939], [1940, 1941, 1942, 1943, 1944, 1945, 1946,
                    1947, 1948, 1949], [1950, 1951, 1952, 1953, 1954, 1955, 1956, 1957, 1958], [1959, 1960,
                    1961, 1962, 1963, 1964, 1965, 1966, 1967, 1968, 1969, 1970, 1971, 1972, 1973, 1974], [1975],
                    [1976, 1977], [1978, 1979, 1980, 1981, 1982, 1983, 1984]]
                  else
                    [[1985, 1986, 1987, 1988, 1989, 1990, 1991, 1992, 1993, 1994, 1995], [1996, 1997, 1998,
                    1999, 2000, 2001, 2002, 2003, 2004, 2005], [2006, 2007, 2008, 2009, 2010, 2011, 2012, 2013,
                    2014, 2015, 2016, 2017, 2018, 2019, 2020, 2021, 2022], [2023, 2024], [2025, 2026, 2027,
                    2028, 2029, 2030, 2031, 2032, 2033, 2034, 2035], [2036, 2037, 2038, 2039, 2040, 2041, 2042,
                    2043, 2044, 2045, 2046, 2047, 2048, 2049, 2050, 2051, 2052], [2053, 2054, 2055, 2056, 2057,
                    2058, 2059, 2060, 2061, 2062, 2063, 2064, 2065, 2066, 2067, 2068], [2069, 2070, 2071, 2072,
                    2073, 2074, 2075, 2076, 2077, 2078, 2079, 2080, 2081, 2082, 2083, 2084, 2085, 2086, 2087,
                    2088, 2089, 2090, 2091, 2092, 2093, 2094, 2095]]
              else
                if b < 264 then
                  if b < 263 then
                    [[595], [596], [599], [605], [608], [609], [617], [618]]
                  else
                    [[635], [641], [642], [659], [660], [662], [695], [698]]
                else
                  if b < 265 then
                    [[699, 700], [701, 702], [703, 704, 705, 706], [707], [708], [709, 710], [711, 712, 713,
                    714], [715]]
                  else
                    [[716, 717, 718, 719], [720, 721, 722, 723, 724, 725, 726], [727], [728], [730, 731], [732,
                    733, 734, 735], [742], [743, 744, 745, 746]]
            else
              if b < 269 then
                if b < 267 then
                  [[747, 748, 749, 750, 751, 752, 753], [764], [765, 766], [767, 768, 769], [770, 771], [772,
                  773, 774, 775], [776, 777, 778, 779, 780, 781], [782]]
                else
                  if b < 268 then
                    [[783], [784, 785], [786, 787, 788, 789], [790, 791, 792], [793, 794, 795, 796, 797, 798],
                    [799], [800, 801, 802, 803], [804, 805, 806, 807, 808, 809, 810]]
                  else
                    [[811, 812, 813, 814, 815, 816], [817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827],
                    [828], [829], [830], [831, 832], [833, 834, 835, 836], [837, 838, 839, 840, 841, 842]]
              else
                if b < 271 then
                  if b < 270 then
                    [[843, 844, 845], [846, 847, 848, 849, 850, 851], [852, 853, 854, 855, 856, 857, 858, 859,
                    860], [861], [862, 863, 864, 865], [866, 867, 868, 869, 870, 871, 872], [873, 874, 875, 876,
                    877, 878, 879, 880, 881, 882], [883, 884, 885, 886, 887, 888]]
                  else
                    [[889, 890, 891, 892, 893, 894, 895, 896, 897, 898, 899], [900, 901, 902, 903, 904, 905,
                    906, 907, 908, 909, 910, 911, 912, 913, 914, 915], [916], [922], [923, 924], [925, 926],
                    [927, 928, 929, 930], [940]]
                else
                  if b < 272 then
                    [[941], [942, 943], [944, 945, 946, 947], [948], [949, 950, 951, 952], [953, 954, 955, 956,
                    957, 958, 959], [977], [978, 979]]
                  else
                    [[980, 981, 982], [983, 984], [985, 986, 987, 988], [989, 990, 991, 992, 993, 994], [995,
                    996, 997], [998, 999, 1000, 1001, 1002, 1003], [1004, 1005, 1006, 1007, 1008, 1009, 1010,
                    1011, 1012], [1013]]
          else
            if b < 280 then
              if b < 276 then
                if b < 274 then
                  [[1014], [1015, 1016], [1017, 1018, 1019, 1020], [1021, 1022, 1023], [1024, 1025, 1026, 1027,
                  1028, 1029], [1030], [1031, 1032, 1033, 1034], [1035, 1036, 1037, 1038, 1039, 1040, 1041]]
                else
                  if b < 275 then
                    [[1042, 1043, 1044, 1045, 1046, 1047], [1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055,
                    1056, 1057, 1058], [1059], [1060, 1061, 1062, 1063, 1064, 1065], [1066, 1067, 1068, 1069,
                    1070, 1071, 1072, 1073, 1074, 1075], [1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084],
                    [1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099,
                    1100], [1101]]
                  else
                    [[1102], [1103], [1104, 1105], [1106, 1107, 1108, 1109], [1110, 1111, 1112, 1113], [1114,
                    1115, 1116], [1117, 1118, 1119, 1120, 1121, 1122], [1123, 1124, 1125, 1126, 1127, 1128,
                    1129, 1130, 1131]]
              else
                if b < 278 then
                  if b < 277 then
                    [[1132], [1133, 1134, 1135, 1136], [1137, 1138, 1139, 1140, 1141, 1142, 1143], [1144, 1145,
                    1146, 1147, 1148, 1149, 1150], [1151, 1152, 1153, 1154, 1155, 1156], [1157, 1158, 1159,
                    1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167], [1168, 1169, 1170, 1171, 1172, 1173, 1174,
                    1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183], [1184]]
                  else
                    [[1185, 1186, 1187, 1188], [1189, 1190, 1191, 1192, 1193, 1194, 1195], [1196, 1197, 1198,
                    1199, 1200, 1201, 1202, 1203, 1204], [1205, 1206, 1207, 1208, 1209, 1210, 1211, 1212, 1213,
                    1214, 1215, 1216, 1217, 1218, 1219, 1220], [1221, 1222, 1223, 1224, 1225, 1226, 1227, 1228,
                    1229, 1230, 1231, 1232, 1233, 1234, 1235, 1236, 1237, 1238, 1239, 1240, 1241, 1242], [1243],
                    [1246], [1249]]
                else
                  if b < 279 then
                    [[1255], [1256], [1257, 1258], [1259, 1260, 1261, 1262], [1263], [1264, 1265, 1266, 1267],
                    [1268, 1269, 1270, 1271, 1272, 1273, 1274], [1275]]
                  else
                    [[1276], [1277], [1278, 1279], [1280], [1281, 1282, 1283, 1284], [1285, 1286, 1287, 1288,
                    1289, 1290, 1291], [1292], [1293, 1294]]
            else
              if b < 284 then
                if b < 282 then
                  if b < 281 then
                    [[1295, 1296, 1297, 1298, 1299, 1300, 1301], [1302, 1303, 1304, 1305, 1306, 1307, 1308,
                    1309, 1310, 1311, 1312], [1313], [1314], [1316], [1317, 1318], [1322], [1323, 1324, 1325,
                    1326]]
                  else
                    [[1327, 1328, 1329, 1330, 1331, 1332, 1333], [1344], [1345, 1346], [1347, 1348, 1349, 1350,
                    1351, 1352, 1353], [1354, 1355, 1356, 1357, 1358, 1359, 1360, 1361, 1362, 1363, 1364],
                    [1380], [1381], [1382]]
                else
                  if b < 283 then
                    [[1383, 1384], [1385, 1386, 1387, 1388], [1389, 1390, 1391, 1392, 1393, 1394], [1395],
                    [1396, 1397, 1398, 1399], [1400, 1401, 1402, 1403, 1404, 1405, 1406], [1407, 1408, 1409,
                    1410, 1411, 1412, 1413, 1414, 1415, 1416], [1417]]
                  else
                    [[1418], [1419], [1420, 1421], [1422], [1423, 1424], [1425], [1426, 1427, 1428, 1429],
                    [1430, 1431, 1432, 1433, 1434, 1435, 1436]]
              else
                if b < 286 then
                  if b < 285 then
                    [[1437, 1438, 1439, 1440, 1441, 1442], [1443, 1444, 1445, 1446, 1447, 1448, 1449, 1450,
                    1451, 1452, 1453], [1454], [1455, 1456], [1457, 1458, 1459, 1460, 1461, 1462, 1463], [1464,
                    1465, 1466, 1467, 1468, 1469, 1470, 1471, 1472, 1473, 1474], [1475, 1476, 1477, 1478, 1479,
                    1480, 1481, 1482, 1483, 1484], [1485, 1486, 1487, 1488, 1489, 1490, 1491, 1492, 1493, 1494,
                    1495, 1496, 1497, 1498, 1499, 1500, 1501]]
                  else
                    [[1502], [1503], [1504], [1505], [1506, 1507], [1508, 1509, 1510], [1511], [1512, 1513]]
                else
                  if b < 287 then
                    [[1514, 1515, 1516], [1517], [1518, 1519, 1520, 1521], [1522, 1523, 1524, 1525, 1526, 1527,
                    1528], [1529, 1530, 1531, 1532, 1533, 1534, 1535, 1536, 1537, 1538], [1539, 1540, 1541,
                    1542, 1543, 1544], [1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555],
                    [1556, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570,
                    1571]]
                  else
                    [[1572], [1573, 1574], [1575, 1576, 1577, 1578, 1579, 1580, 1581], [1582, 1583, 1584, 1585,
                    1586, 1587, 1588, 1589, 1590, 1591, 1592], [1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600,
                    1601, 1602, 1603, 1604, 1605, 1606, 1607], [1608, 1609, 1610, 1611, 1612, 1613, 1614, 1615,
                    1616, 1617], [1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630,
                    1631, 1632, 1633, 1634], [1635, 1636, 1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1645,
                    1646, 1647, 1648, 1649, 1650, 1651, 1652, 1653, 1654, 1655, 1656, 1657, 1658]]
      else
        if b < 317 then
          if b < 302 then
            if b < 295 then
              if b < 291 then
                if b < 289 then
                  [[1659], [1665], [1677], [1678], [1679, 1680], [1681, 1682, 1683, 1684], [1694], [1695, 1696,
                  1697, 1698]]
                else
                  if b < 290 then
                    [[1699, 1700, 1701, 1702, 1703, 1704, 1705], [1723], [1724], [1725], [1726, 1727], [1728],
                    [1729, 1730, 1731, 1732], [1733, 1734, 1735, 1736, 1737, 1738, 1739]]
                  else
                    [[1757], [1758, 1759], [1760, 1761, 1762, 1763, 1764, 1765, 1766], [1767, 1768, 1769, 1770,
                    1771, 1772, 1773, 1774, 1775, 1776, 1777], [1808], [1809], [1810], [1811, 1812]]
              else
                if b < 293 then
                  if b < 292 then
                    [[1813, 1814, 1815, 1816], [1817, 1818, 1819, 1820, 1821, 1822], [1823, 1824, 1825], [1826,
                    1827, 1828, 1829, 1830, 1831], [1832, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840],
                    [1841], [1842, 1843, 1844, 1845], [1846, 1847, 1848, 1849, 1850, 1851, 1852]]
                  else
                    [[1853, 1854, 1855, 1856, 1857, 1858, 1859, 1860, 1861, 1862], [1863, 1864, 1865, 1866,
                    1867, 1868], [1869, 1870, 1871, 1872, 1873, 1874, 1875, 1876, 1877, 1878, 1879], [1880,
                    1881, 1882, 1883, 1884, 1885, 1886, 1887, 1888, 1889, 1890, 1891, 1892, 1893, 1894, 1895],
                    [1896], [1897], [1898], [1899, 1900]]
                else
                  if b < 294 then
                    [[1901], [1902, 1903], [1904], [1905, 1906, 1907, 1908], [1909, 1910, 1911, 1912, 1913,
                    1914, 1915], [1916, 1917, 1918, 1919, 1920, 1921], [1922, 1923, 1924, 1925, 1926, 1927,
                    1928, 1929, 1930, 1931, 1932], [1933]]
                  else
                    [[1934, 1935, 1936, 1937, 1938, 1939], [1940, 1941, 1942, 1943, 1944, 1945, 1946, 1947,
                    1948, 1949], [1950, 1951, 1952, 1953, 1954, 1955, 1956, 1957, 1958], [1959, 1960, 1961,
                    1962, 1963, 1964, 1965, 1966, 1967, 1968, 1969, 1970, 1971, 1972, 1973, 1974], [1975],
                    [1976, 1977], [1978, 1979, 1980, 1981, 1982, 1983, 1984], [1985, 1986, 1987, 1988, 1989,
                    1990, 1991, 1992, 1993, 1994, 1995]]
            else
              if b < 298 then
                if b < 296 then
                  [[1996, 1997, 1998, 1999, 2000, 2001, 2002, 2003, 2004, 2005], [2006, 2007, 2008, 2009, 2010,
                  2011, 2012, 2013, 2014, 2015, 2016, 2017, 2018, 2019, 2020, 2021, 2022], [2023, 2024], [2025,
                  2026, 2027, 2028, 2029, 2030, 2031, 2032, 2033, 2034, 2035], [2036, 2037, 2038, 2039, 2040,
                  2041, 2042, 2043, 2044, 2045, 2046, 2047, 2048, 2049, 2050, 2051, 2052], [2053, 2054, 2055,
                  2056, 2057, 2058, 2059, 2060, 2061, 2062, 2063, 2064, 2065, 2066, 2067, 2068], [2069, 2070,
                  2071, 2072, 2073, 2074, 2075, 2076, 2077, 2078, 2079, 2080, 2081, 2082, 2083, 2084, 2085,
                  2086, 2087, 2088, 2089, 2090, 2091, 2092, 2093, 2094, 2095], [2096]]
                else
                  if b < 297 then
                    [[2097], [2098], [2099], [2100, 2101], [2102, 2103], [2104], [2105, 2106], [2107, 2108,
                    2109]]
                  else
                    [[2110], [2111, 2112, 2113, 2114], [2115, 2116, 2117, 2118, 2119, 2120, 2121], [2122, 2123,
                    2124, 2125, 2126, 2127, 2128], [2129, 2130, 2131, 2132, 2133, 2134], [2135, 2136, 2137,
                    2138, 2139, 2140, 2141, 2142, 2143, 2144, 2145], [2146, 2147, 2148, 2149, 2150, 2151, 2152,
                    2153, 2154, 2155, 2156, 2157, 2158, 2159, 2160, 2161], [2162]]
              else
                if b < 300 then
                  if b < 299 then
                    [[2163, 2164, 2165, 2166], [2167, 2168, 2169, 2170, 2171, 2172, 2173], [2174, 2175, 2176,
                    2177, 2178, 2179, 2180, 2181, 2182], [2183, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191,
                    2192, 2193, 2194, 2195, 2196, 2197, 2198], [2199, 2200, 2201, 2202, 2203, 2204, 2205, 2206,
                    2207, 2208, 2209, 2210, 2211, 2212, 2213, 2214, 2215, 2216, 2217, 2218, 2219, 2220], [2221],
                    [2222, 2223], [2224, 2225, 2226, 2227, 2228, 2229, 2230]]
                  else
                    [[2231, 2232, 2233, 2234, 2235, 2236, 2237, 2238, 2239, 2240, 2241], [2242, 2243, 2244,
                    2245, 2246, 2247, 2248, 2249, 2250, 2251, 2252], [2253, 2254, 2255, 2256, 2257, 2258, 2259,
                    2260, 2261, 2262], [2263, 2264, 2265, 2266, 2267, 2268, 2269, 2270, 2271, 2272, 2273, 2274,
                    2275, 2276, 2277, 2278, 2279], [2280, 2281, 2282, 2283, 2284, 2285, 2286, 2287, 2288, 2289,
                    2290, 2291, 2292, 2293, 2294, 2295, 2296, 2297, 2298, 2299, 2300, 2301, 2302, 2303], [2304,
                    2305], [2306, 2307, 2308, 2309, 2310, 2311, 2312], [2313, 2314, 2315, 2316, 2317, 2318,
                    2319, 2320, 2321, 2322, 2323]]
                else
                  if b < 301 then
                    [[2324, 2325, 2326, 2327, 2328, 2329, 2330, 2331, 2332, 2333, 2334, 2335, 2336, 2337, 2338,
                    2339], [2340, 2341, 2342, 2343, 2344, 2345, 2346, 2347, 2348, 2349, 2350, 2351, 2352, 2353,
                    2354, 2355, 2356, 2357, 2358, 2359, 2360, 2361, 2362, 2363, 2364, 2365, 2366], [2367, 2368,
                    2369, 2370, 2371, 2372, 2373, 2374, 2375, 2376, 2377, 2378, 2379, 2380, 2381, 2382, 2383,
                    2384, 2385, 2386, 2387, 2388, 2389, 2390, 2391, 2392, 2393, 2394, 2395, 2396, 2397, 2398,
                    2399, 2400, 2401, 2402], [595], [1243], [1244, 1245], [2403], [2404, 2405]]
                  else
                    [[2406, 2407, 2408], [595], [695], [696, 697], [1243], [1244, 1245], [1246], [1247, 1248]]
          else
            if b < 309 then
              if b < 305 then
                if b < 303 then
                  [[1249, 1250], [1251, 1252, 1253, 1254], [2403], [2404, 2405], [2406, 2407, 2408], [2409],
                  [2410, 2411], [2412, 2413]]
                else
                  if b < 304 then
                    [[2414, 2415, 2416, 2417], [2418, 2419, 2420], [2421, 2422, 2423, 2424, 2425, 2426], [595],
                    [605], [695], [696, 697], [698]]
                  else
                    [[699, 700], [701, 702], [703, 704, 705, 706], [1243], [1246], [1247, 1248], [1249, 1250],
                    [1251, 1252, 1253, 1254]]
              else
                if b < 307 then
                  if b < 306 then
                    [[1255], [1256], [1257, 1258], [1259, 1260, 1261, 1262], [1263], [1264, 1265, 1266, 1267],
                    [1268, 1269, 1270, 1271, 1272, 1273, 1274], [2403]]
                  else
                    [[2409], [2410, 2411], [2412, 2413], [2414, 2415, 2416, 2417], [2418, 2419, 2420], [2421,
                    2422, 2423, 2424, 2425, 2426], [2427], [2428]]
                else
                  if b < 308 then
                    [[2429, 2430], [2431, 2432, 2433, 2434], [2435], [2436, 2437, 2438, 2439], [2440, 2441,
                    2442, 2443, 2444, 2445, 2446], [2447], [2448, 2449, 2450, 2451, 2452, 2453], [2454, 2455,
                    2456, 2457, 2458, 2459, 2460, 2461, 2462, 2463]]
                  else
                    [[595], [596], [605], [608], [609], [695], [698], [699, 700]]
            else
              if b < 313 then
                if b < 311 then
                  if b < 310 then
                    [[701, 702], [703, 704, 705, 706], [707], [708], [709, 710], [711, 712, 713, 714], [715],
                    [716, 717, 718, 719]]
                  else
                    [[720, 721, 722, 723, 724, 725, 726], [1243], [1246], [1249], [1255], [1256], [1257, 1258],
                    [1259, 1260, 1261, 1262]]
                else
                  if b < 312 then
                    [[1263], [1264, 1265, 1266, 1267], [1268, 1269, 1270, 1271, 1272, 1273, 1274], [1275],
                    [1276], [1277], [1278, 1279], [1280]]
                  else
                    [[1281, 1282, 1283, 1284], [1285, 1286, 1287, 1288, 1289, 1290, 1291], [1292], [1293, 1294],
                    [1295, 1296, 1297, 1298, 1299, 1300, 1301], [1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309,
                    1310, 1311, 1312], [2403], [2409]]
              else
                if b < 315 then
                  if b < 314 then
                    [[2412], [2418], [2427], [2428], [2429, 2430], [2431, 2432, 2433, 2434], [2435], [2436,
                    2437, 2438, 2439]]
                  else
                    [[2440, 2441, 2442, 2443, 2444, 2445, 2446], [2447], [2448, 2449, 2450, 2451, 2452, 2453],
                    [2454, 2455, 2456, 2457, 2458, 2459, 2460, 2461, 2462, 2463], [2464], [2465], [2466], [2467,
                    2468]]
                else
                  if b < 316 then
                    [[2469], [2470, 2471, 2472, 2473], [2474, 2475, 2476, 2477, 2478, 2479, 2480], [2481],
                    [2482, 2483], [2484, 2485, 2486, 2487, 2488, 2489, 2490], [2491, 2492, 2493, 2494, 2495,
                    2496, 2497, 2498, 2499, 2500, 2501], [2502]]
                  else
                    [[2503, 2504, 2505], [2506, 2507, 2508, 2509, 2510, 2511, 2512, 2513, 2514, 2515], [2516,
                    2517, 2518, 2519, 2520, 2521, 2522, 2523, 2524, 2525, 2526, 2527, 2528, 2529, 2530], [595],
                    [695], [696, 697], [916], [917, 918]]
        else
          if b < 331 then
            if b < 324 then
              if b < 320 then
                if b < 318 then
                  [[919, 920, 921], [1243], [1244, 1245], [1246], [1247, 1248], [1249, 1250], [1251, 1252, 1253,
                  1254], [1659]]
                else
                  if b < 319 then
                    [[1660, 1661], [1662, 1663, 1664], [1665, 1666], [1667, 1668, 1669, 1670], [1671, 1672,
                    1673, 1674, 1675, 1676], [2403], [2404, 2405], [2406, 2407, 2408]]
                  else
                    [[2409], [2410, 2411], [2412, 2413], [2414, 2415, 2416, 2417], [2418, 2419, 2420], [2421,
                    2422, 2423, 2424, 2425, 2426], [2531], [2532, 2533]]
              else
                if b < 322 then
                  if b < 321 then
                    [[2534, 2535, 2536], [2537, 2538], [2539, 2540, 2541, 2542], [2543, 2544, 2545, 2546, 2547,
                    2548], [2549, 2550, 2551], [2552, 2553, 2554, 2555, 2556, 2557], [2558, 2559, 2560, 2561,
                    2562, 2563, 2564, 2565, 2566], [595]]
                  else
                    [[605], [695], [696, 697], [698], [699, 700], [701, 702], [703, 704, 705, 706], [916]]
                else
                  if b < 323 then
                    [[917, 918], [919, 920, 921], [922], [923, 924], [925, 926], [927, 928, 929, 930], [931,
                    932, 933], [934, 935, 936, 937, 938, 939]]
                  else
                    [[1243], [1246], [1247, 1248], [1249, 1250], [1251, 1252, 1253, 1254], [1255], [1256],
                    [1257, 1258]]
            else
              if b < 327 then
                if b < 325 then
                  [[1259, 1260, 1261, 1262], [1263], [1264, 1265, 1266, 1267], [1268, 1269, 1270, 1271, 1272,
                  1273, 1274], [1659], [1660, 1661], [1662, 1663, 1664], [1665, 1666]]
                else
                  if b < 326 then
                    [[1667, 1668, 1669, 1670], [1671, 1672, 1673, 1674, 1675, 1676], [1677], [1678], [1679,
                    1680], [1681, 1682, 1683, 1684], [1685, 1686, 1687], [1688, 1689, 1690, 1691, 1692, 1693]]
                  else
                    [[1694], [1695, 1696, 1697, 1698], [1699, 1700, 1701, 1702, 1703, 1704, 1705], [1706, 1707,
                    1708, 1709, 1710, 1711], [1712, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722],
                    [2403], [2409], [2410, 2411]]
              else
                if b < 329 then
                  if b < 328 then
                    [[2412, 2413], [2414, 2415, 2416, 2417], [2418, 2419, 2420], [2421, 2422, 2423, 2424, 2425,
                    2426], [2427], [2428], [2429, 2430], [2431, 2432, 2433, 2434]]
                  else
                    [[2435], [2436, 2437, 2438, 2439], [2440, 2441, 2442, 2443, 2444, 2445, 2446], [2447],
                    [2448, 2449, 2450, 2451, 2452, 2453], [2454, 2455, 2456, 2457, 2458, 2459, 2460, 2461, 2462,
                    2463], [2531], [2532, 2533]]
                else
                  if b < 330 then
                    [[2534, 2535, 2536], [2537, 2538], [2539, 2540, 2541, 2542], [2543, 2544, 2545, 2546, 2547,
                    2548], [2549, 2550, 2551], [2552, 2553, 2554, 2555, 2556, 2557], [2558, 2559, 2560, 2561,
                    2562, 2563, 2564, 2565, 2566], [2567]]
                  else
                    [[2568], [2569, 2570], [2571, 2572, 2573, 2574], [2575, 2576, 2577], [2578, 2579, 2580,
                    2581, 2582, 2583], [2584], [2585, 2586, 2587, 2588], [2589, 2590, 2591, 2592, 2593, 2594,
                    2595]]
          else
            if b < 338 then
              if b < 334 then
                if b < 332 then
                  [[2596, 2597, 2598, 2599, 2600, 2601], [2602, 2603, 2604, 2605, 2606, 2607, 2608, 2609, 2610,
                  2611, 2612], [2613], [2614, 2615, 2616, 2617, 2618, 2619], [2620, 2621, 2622, 2623, 2624,
                  2625, 2626, 2627, 2628, 2629], [2630, 2631, 2632, 2633, 2634, 2635, 2636, 2637, 2638], [2639,
                  2640, 2641, 2642, 2643, 2644, 2645, 2646, 2647, 2648, 2649, 2650, 2651, 2652, 2653, 2654],
                  [595]]
                else
                  if b < 333 then
                    [[596], [605], [608], [609], [695], [698], [699, 700], [701, 702]]
                  else
                    [[703, 704, 705, 706], [707], [708], [709, 710], [711, 712, 713, 714], [715], [716, 717,
                    718, 719], [720, 721, 722, 723, 724, 725, 726]]
              else
                if b < 336 then
                  if b < 335 then
                    [[916], [922], [923, 924], [925, 926], [927, 928, 929, 930], [931, 932, 933], [934, 935,
                    936, 937, 938, 939], [940]]
                  else
                    [[941], [942, 943], [944, 945, 946, 947], [948], [949, 950, 951, 952], [953, 954, 955, 956,
                    957, 958, 959], [960], [961, 962, 963, 964, 965, 966]]
                else
                  if b < 337 then
                    [[967, 968, 969, 970, 971, 972, 973, 974, 975, 976], [1243], [1246], [1249], [1255], [1256],
                    [1257, 1258], [1259, 1260, 1261, 1262]]
                  else
                    [[1263], [1264, 1265, 1266, 1267], [1268, 1269, 1270, 1271, 1272, 1273, 1274], [1275],
                    [1276], [1277], [1278, 1279], [1280]]
            else
              if b < 342 then
                if b < 340 then
                  if b < 339 then
                    [[1281, 1282, 1283, 1284], [1285, 1286, 1287, 1288, 1289, 1290, 1291], [1292], [1293, 1294],
                    [1295, 1296, 1297, 1298, 1299, 1300, 1301], [1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309,
                    1310, 1311, 1312], [1659], [1665]]
                  else
                    [[1677], [1678], [1679, 1680], [1681, 1682, 1683, 1684], [1685, 1686, 1687], [1688, 1689,
                    1690, 1691, 1692, 1693], [1694], [1695, 1696, 1697, 1698]]
                else
                  if b < 341 then
                    [[1699, 1700, 1701, 1702, 1703, 1704, 1705], [1706, 1707, 1708, 1709, 1710, 1711], [1712,
                    1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722], [1723], [1724], [1725], [1726,
                    1727], [1728]]
                  else
                    [[1729, 1730, 1731, 1732], [1733, 1734, 1735, 1736, 1737, 1738, 1739], [1740], [1741, 1742,
                    1743, 1744, 1745, 1746], [1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1756],
                    [1757], [1758, 1759], [1760, 1761, 1762, 1763, 1764, 1765, 1766]]
              else
                if b < 344 then
                  if b < 343 then
                    [[1767, 1768, 1769, 1770, 1771, 1772, 1773, 1774, 1775, 1776, 1777], [1778, 1779], [1780,
                    1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790], [1791, 1792, 1793, 1794, 1795,
                    1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805, 1806, 1807], [2403], [2409],
                    [2412], [2418]]
                  else
                    [[2427], [2428], [2429, 2430], [2431, 2432, 2433, 2434], [2435], [2436, 2437, 2438, 2439],
                    [2440, 2441, 2442, 2443, 2444, 2445, 2446], [2447]]
                else
                  if b < 345 then
                    [[2448, 2449, 2450, 2451, 2452, 2453], [2454, 2455, 2456, 2457, 2458, 2459, 2460, 2461,
                    2462, 2463], [2464], [2465], [2466], [2467, 2468], [2469], [2470, 2471, 2472, 2473]]
                  else
                    [[2474, 2475, 2476, 2477, 2478, 2479, 2480], [2481], [2482, 2483], [2484, 2485, 2486, 2487,
                    2488, 2489, 2490], [2491, 2492, 2493, 2494, 2495, 2496, 2497, 2498, 2499, 2500, 2501],
                    [2502], [2503, 2504, 2505], [2506, 2507, 2508, 2509, 2510, 2511, 2512, 2513, 2514, 2515]]
    else
      if b < 404 then
        if b < 375 then
          if b < 360 then
            if b < 353 then
              if b < 349 then
                if b < 347 then
                  [[2516, 2517, 2518, 2519, 2520, 2521, 2522, 2523, 2524, 2525, 2526, 2527, 2528, 2529, 2530],
                  [2531], [2537], [2549], [2567], [2568], [2569, 2570], [2571, 2572, 2573, 2574]]
                else
                  if b < 348 then
                    [[2575, 2576, 2577], [2578, 2579, 2580, 2581, 2582, 2583], [2584], [2585, 2586, 2587, 2588],
                    [2589, 2590, 2591, 2592, 2593, 2594, 2595], [2596, 2597, 2598, 2599, 2600, 2601], [2602,
                    2603, 2604, 2605, 2606, 2607, 2608, 2609, 2610, 2611, 2612], [2613]]
                  else
                    [[2614, 2615, 2616, 2617, 2618, 2619], [2620, 2621, 2622, 2623, 2624, 2625, 2626, 2627,
                    2628, 2629], [2630, 2631, 2632, 2633, 2634, 2635, 2636, 2637, 2638], [2639, 2640, 2641,
                    2642, 2643, 2644, 2645, 2646, 2647, 2648, 2649, 2650, 2651, 2652, 2653, 2654], [2655],
                    [2656], [2657], [2658, 2659]]
              else
                if b < 351 then
                  if b < 350 then
                    [[2660], [2661, 2662, 2663, 2664], [2665, 2666, 2667, 2668, 2669, 2670, 2671], [2672],
                    [2673, 2674, 2675, 2676, 2677, 2678], [2679, 2680, 2681, 2682, 2683, 2684, 2685, 2686, 2687,
                    2688], [2689], [2690, 2691]]
                  else
                    [[2692, 2693, 2694, 2695, 2696, 2697, 2698], [2699, 2700, 2701, 2702, 2703, 2704, 2705,
                    2706, 2707, 2708, 2709], [2710, 2711], [2712, 2713, 2714, 2715, 2716, 2717, 2718, 2719,
                    2720, 2721, 2722], [2723, 2724, 2725, 2726, 2727, 2728, 2729, 2730, 2731, 2732, 2733, 2734,
                    2735, 2736, 2737, 2738, 2739], [2740], [2741, 2742, 2743], [2744, 2745, 2746, 2747, 2748,
                    2749, 2750, 2751, 2752, 2753]]
                else
                  if b < 352 then
                    [[2754, 2755, 2756, 2757, 2758, 2759, 2760, 2761, 2762, 2763, 2764, 2765, 2766, 2767, 2768],
                    [2769, 2770, 2771], [2772, 2773, 2774, 2775, 2776, 2777, 2778, 2779, 2780, 2781, 2782, 2783,
                    2784, 2785, 2786, 2787], [2788, 2789, 2790, 2791, 2792, 2793, 2794, 2795, 2796, 2797, 2798,
                    2799, 2800, 2801, 2802, 2803, 2804, 2805, 2806, 2807, 2808, 2809, 2810, 2811], [595], [605],
                    [635], [695]]
                  else
                    [[696, 697], [698], [699, 700], [701, 702], [703, 704, 705, 706], [764], [765, 766], [770,
                    771]]
            else
              if b < 356 then
                if b < 354 then
                  [[772, 773, 774, 775], [916], [917, 918], [919, 920, 921], [922], [923, 924], [925, 926],
                  [927, 928, 929, 930]]
                else
                  if b < 355 then
                    [[931, 932, 933], [934, 935, 936, 937, 938, 939], [977], [978, 979], [980, 981, 982], [983,
                    984], [985, 986, 987, 988], [989, 990, 991, 992, 993, 994]]
                  else
                    [[995, 996, 997], [998, 999, 1000, 1001, 1002, 1003], [1004, 1005, 1006, 1007, 1008, 1009,
                    1010, 1011, 1012], [1243], [1246], [1247, 1248], [1249, 1250], [1251, 1252, 1253, 1254]]
              else
                if b < 358 then
                  if b < 357 then
                    [[1255], [1256], [1257, 1258], [1259, 1260, 1261, 1262], [1263], [1264, 1265, 1266, 1267],
                    [1268, 1269, 1270, 1271, 1272, 1273, 1274], [1380]]
                  else
                    [[1381], [1383, 1384], [1385, 1386, 1387, 1388], [1395], [1396, 1397, 1398, 1399], [1400,
                    1401, 1402, 1403, 1404, 1405, 1406], [1659], [1660, 1661]]
                else
                  if b < 359 then
                    [[1662, 1663, 1664], [1665, 1666], [1667, 1668, 1669, 1670], [1671, 1672, 1673, 1674, 1675,
                    1676], [1677], [1678], [1679, 1680], [1681, 1682, 1683, 1684]]
                  else
                    [[1685, 1686, 1687], [1688, 1689, 1690, 1691, 1692, 1693], [1694], [1695, 1696, 1697, 1698],
                    [1699, 1700, 1701, 1702, 1703, 1704, 1705], [1706, 1707, 1708, 1709, 1710, 1711], [1712,
                    1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722], [1808]]
          else
            if b < 367 then
              if b < 363 then
                if b < 361 then
                  [[1809], [1810], [1811, 1812], [1813, 1814, 1815, 1816], [1817, 1818, 1819, 1820, 1821, 1822],
                  [1823, 1824, 1825], [1826, 1827, 1828, 1829, 1830, 1831], [1832, 1833, 1834, 1835, 1836, 1837,
                  1838, 1839, 1840]]
                else
                  if b < 362 then
                    [[1841], [1842, 1843, 1844, 1845], [1846, 1847, 1848, 1849, 1850, 1851, 1852], [1853, 1854,
                    1855, 1856, 1857, 1858, 1859, 1860, 1861, 1862], [1863, 1864, 1865, 1866, 1867, 1868],
                    [1869, 1870, 1871, 1872, 1873, 1874, 1875, 1876, 1877, 1878, 1879], [1880, 1881, 1882, 1883,
                    1884, 1885, 1886, 1887, 1888, 1889, 1890, 1891, 1892, 1893, 1894, 1895], [2403]]
                  else
                    [[2409], [2410, 2411], [2412, 2413], [2414, 2415, 2416, 2417], [2427], [2428], [2429, 2430],
                    [2431, 2432, 2433, 2434]]
              else
                if b < 365 then
                  if b < 364 then
                    [[2435], [2436, 2437, 2438, 2439], [2440, 2441, 2442, 2443, 2444, 2445, 2446], [2531],
                    [2532, 2533], [2534, 2535, 2536], [2537, 2538], [2539, 2540, 2541, 2542]]
                  else
                    [[2543, 2544, 2545, 2546, 2547, 2548], [2549, 2550, 2551], [2552, 2553, 2554, 2555, 2556,
                    2557], [2558, 2559, 2560, 2561, 2562, 2563, 2564, 2565, 2566], [2567], [2568], [2569, 2570],
                    [2571, 2572, 2573, 2574]]
                else
                  if b < 366 then
                    [[2575, 2576, 2577], [2578, 2579, 2580, 2581, 2582, 2583], [2584], [2585, 2586, 2587, 2588],
                    [2589, 2590, 2591, 2592, 2593, 2594, 2595], [2596, 2597, 2598, 2599, 2600, 2601], [2602,
                    2603, 2604, 2605, 2606, 2607, 2608, 2609, 2610, 2611, 2612], [2613]]
                  else
                    [[2614, 2615, 2616, 2617, 2618, 2619], [2620, 2621, 2622, 2623, 2624, 2625, 2626, 2627,
                    2628, 2629], [2630, 2631, 2632, 2633, 2634, 2635, 2636, 2637, 2638], [2639, 2640, 2641,
                    2642, 2643, 2644, 2645, 2646, 2647, 2648, 2649, 2650, 2651, 2652, 2653, 2654], [2812],
                    [2813], [2814], [2815, 2816]]
            else
              if b < 371 then
                if b < 369 then
                  if b < 368 then
                    [[2817, 2818, 2819, 2820], [2821, 2822, 2823, 2824], [2825, 2826, 2827], [2828, 2829, 2830,
                    2831, 2832, 2833], [2834, 2835, 2836, 2837, 2838, 2839, 2840, 2841, 2842], [2843], [2844,
                    2845, 2846, 2847], [2848, 2849, 2850, 2851, 2852, 2853, 2854]]
                  else
                    [[2855, 2856, 2857, 2858, 2859, 2860, 2861], [2862, 2863, 2864, 2865, 2866, 2867], [2868,
                    2869, 2870, 2871, 2872, 2873, 2874, 2875, 2876, 2877, 2878], [2879, 2880, 2881, 2882, 2883,
                    2884, 2885, 2886, 2887, 2888, 2889, 2890, 2891, 2892, 2893, 2894], [2895], [2896, 2897,
                    2898, 2899], [2900, 2901, 2902, 2903, 2904, 2905, 2906], [2907, 2908, 2909, 2910, 2911,
                    2912, 2913, 2914, 2915]]
                else
                  if b < 370 then
                    [[2916, 2917, 2918, 2919, 2920, 2921, 2922, 2923, 2924, 2925, 2926, 2927, 2928, 2929, 2930,
                    2931], [2932, 2933, 2934, 2935, 2936, 2937, 2938, 2939, 2940, 2941, 2942, 2943, 2944, 2945,
                    2946, 2947, 2948, 2949, 2950, 2951, 2952, 2953], [595], [596], [605], [608], [609], [635]]
                  else
                    [[641], [642], [695], [698], [699, 700], [701, 702], [703, 704, 705, 706], [707]]
              else
                if b < 373 then
                  if b < 372 then
                    [[708], [709, 710], [711, 712, 713, 714], [715], [716, 717, 718, 719], [720, 721, 722, 723,
                    724, 725, 726], [764], [765, 766]]
                  else
                    [[770, 771], [772, 773, 774, 775], [782], [783], [784, 785], [786, 787, 788, 789], [799],
                    [800, 801, 802, 803]]
                else
                  if b < 374 then
                    [[804, 805, 806, 807, 808, 809, 810], [916], [922], [923, 924], [925, 926], [927, 928, 929,
                    930], [931, 932, 933], [934, 935, 936, 937, 938, 939]]
                  else
                    [[940], [941], [942, 943], [944, 945, 946, 947], [948], [949, 950, 951, 952], [953, 954,
                    955, 956, 957, 958, 959], [960]]
        else
          if b < 389 then
            if b < 382 then
              if b < 378 then
                if b < 376 then
                  [[961, 962, 963, 964, 965, 966], [967, 968, 969, 970, 971, 972, 973, 974, 975, 976], [977],
                  [978, 979], [980, 981, 982], [983, 984], [985, 986, 987, 988], [989, 990, 991, 992, 993, 994]]
                else
                  if b < 377 then
                    [[995, 996, 997], [998, 999, 1000, 1001, 1002, 1003], [1004, 1005, 1006, 1007, 1008, 1009,
                    1010, 1011, 1012], [1013], [1014], [1015, 1016], [1017, 1018, 1019, 1020], [1021, 1022,
                    1023]]
                  else
                    [[1024, 1025, 1026, 1027, 1028, 1029], [1030], [1031, 1032, 1033, 1034], [1035, 1036, 1037,
                    1038, 1039, 1040, 1041], [1042, 1043, 1044, 1045, 1046, 1047], [1048, 1049, 1050, 1051,
                    1052, 1053, 1054, 1055, 1056, 1057, 1058], [1059], [1060, 1061, 1062, 1063, 1064, 1065]]
              else
                if b < 380 then
                  if b < 379 then
                    [[1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075], [1076, 1077, 1078, 1079,
                    1080, 1081, 1082, 1083, 1084], [1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094,
                    1095, 1096, 1097, 1098, 1099, 1100], [1243], [1246], [1249], [1255], [1256]]
                  else
                    [[1257, 1258], [1259, 1260, 1261, 1262], [1263], [1264, 1265, 1266, 1267], [1268, 1269,
                    1270, 1271, 1272, 1273, 1274], [1275], [1276], [1277]]
                else
                  if b < 381 then
                    [[1278, 1279], [1280], [1281, 1282, 1283, 1284], [1285, 1286, 1287, 1288, 1289, 1290, 1291],
                    [1292], [1293, 1294], [1295, 1296, 1297, 1298, 1299, 1300, 1301], [1302, 1303, 1304, 1305,
                    1306, 1307, 1308, 1309, 1310, 1311, 1312]]
                  else
                    [[1380], [1381], [1383, 1384], [1385, 1386, 1387, 1388], [1395], [1396, 1397, 1398, 1399],
                    [1400, 1401, 1402, 1403, 1404, 1405, 1406], [1417]]
            else
              if b < 385 then
                if b < 383 then
                  [[1418], [1419], [1420, 1421], [1425], [1426, 1427, 1428, 1429], [1430, 1431, 1432, 1433,
                  1434, 1435, 1436], [1454], [1455, 1456]]
                else
                  if b < 384 then
                    [[1457, 1458, 1459, 1460, 1461, 1462, 1463], [1464, 1465, 1466, 1467, 1468, 1469, 1470,
                    1471, 1472, 1473, 1474], [1659], [1665], [1677], [1678], [1679, 1680], [1681, 1682, 1683,
                    1684]]
                  else
                    [[1685, 1686, 1687], [1688, 1689, 1690, 1691, 1692, 1693], [1694], [1695, 1696, 1697, 1698],
                    [1699, 1700, 1701, 1702, 1703, 1704, 1705], [1706, 1707, 1708, 1709, 1710, 1711], [1712,
                    1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722], [1723]]
              else
                if b < 387 then
                  if b < 386 then
                    [[1724], [1725], [1726, 1727], [1728], [1729, 1730, 1731, 1732], [1733, 1734, 1735, 1736,
                    1737, 1738, 1739], [1740], [1741, 1742, 1743, 1744, 1745, 1746]]
                  else
                    [[1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1756], [1757], [1758, 1759], [1760,
                    1761, 1762, 1763, 1764, 1765, 1766], [1767, 1768, 1769, 1770, 1771, 1772, 1773, 1774, 1775,
                    1776, 1777], [1778, 1779], [1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789,
                    1790], [1791, 1792, 1793, 1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804,
                    1805, 1806, 1807]]
                else
                  if b < 388 then
                    [[1808], [1809], [1810], [1811, 1812], [1813, 1814, 1815, 1816], [1817, 1818, 1819, 1820,
                    1821, 1822], [1823, 1824, 1825], [1826, 1827, 1828, 1829, 1830, 1831]]
                  else
                    [[1832, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840], [1841], [1842, 1843, 1844, 1845],
                    [1846, 1847, 1848, 1849, 1850, 1851, 1852], [1853, 1854, 1855, 1856, 1857, 1858, 1859, 1860,
                    1861, 1862], [1863, 1864, 1865, 1866, 1867, 1868], [1869, 1870, 1871, 1872, 1873, 1874,
                    1875, 1876, 1877, 1878, 1879], [1880, 1881, 1882, 1883, 1884, 1885, 1886, 1887, 1888, 1889,
                    1890, 1891, 1892, 1893, 1894, 1895]]
          else
            if b < 396 then
              if b < 392 then
                if b < 390 then
                  [[1896], [1897], [1898], [1899, 1900], [1901], [1902, 1903], [1904], [1905, 1906, 1907, 1908]]
                else
                  if b < 391 then
                    [[1909, 1910, 1911, 1912, 1913, 1914, 1915], [1916, 1917, 1918, 1919, 1920, 1921], [1922,
                    1923, 1924, 1925, 1926, 1927, 1928, 1929, 1930, 1931, 1932], [1933], [1934, 1935, 1936,
                    1937, 1938, 1939], [1940, 1941, 1942, 1943, 1944, 1945, 1946, 1947, 1948, 1949], [1950,
                    1951, 1952, 1953, 1954, 1955, 1956, 1957, 1958], [1959, 1960, 1961, 1962, 1963, 1964, 1965,
                    1966, 1967, 1968, 1969, 1970, 1971, 1972, 1973, 1974]]
                  else
                    [[1975], [1976, 1977], [1978, 1979, 1980, 1981, 1982, 1983, 1984], [1985, 1986, 1987, 1988,
                    1989, 1990, 1991, 1992, 1993, 1994, 1995], [1996, 1997, 1998, 1999, 2000, 2001, 2002, 2003,
                    2004, 2005], [2006, 2007, 2008, 2009, 2010, 2011, 2012, 2013, 2014, 2015, 2016, 2017, 2018,
                    2019, 2020, 2021, 2022], [2023, 2024], [2025, 2026, 2027, 2028, 2029, 2030, 2031, 2032,
                    2033, 2034, 2035]]
              else
                if b < 394 then
                  if b < 393 then
                    [[2036, 2037, 2038, 2039, 2040, 2041, 2042, 2043, 2044, 2045, 2046, 2047, 2048, 2049, 2050,
                    2051, 2052], [2053, 2054, 2055, 2056, 2057, 2058, 2059, 2060, 2061, 2062, 2063, 2064, 2065,
                    2066, 2067, 2068], [2069, 2070, 2071, 2072, 2073, 2074, 2075, 2076, 2077, 2078, 2079, 2080,
                    2081, 2082, 2083, 2084, 2085, 2086, 2087, 2088, 2089, 2090, 2091, 2092, 2093, 2094, 2095],
                    [2403], [2409], [2412], [2427], [2428]]
                  else
                    [[2429, 2430], [2431, 2432, 2433, 2434], [2435], [2436, 2437, 2438, 2439], [2440, 2441,
                    2442, 2443, 2444, 2445, 2446], [2464], [2465], [2466]]
                else
                  if b < 395 then
                    [[2467, 2468], [2469], [2470, 2471, 2472, 2473], [2474, 2475, 2476, 2477, 2478, 2479, 2480],
                    [2481], [2482, 2483], [2484, 2485, 2486, 2487, 2488, 2489, 2490], [2491, 2492, 2493, 2494,
                    2495, 2496, 2497, 2498, 2499, 2500, 2501]]
                  else
                    [[2531], [2537], [2549], [2567], [2568], [2569, 2570], [2571, 2572, 2573, 2574], [2575,
                    2576, 2577]]
            else
              if b < 400 then
                if b < 398 then
                  if b < 397 then
                    [[2578, 2579, 2580, 2581, 2582, 2583], [2584], [2585, 2586, 2587, 2588], [2589, 2590, 2591,
                    2592, 2593, 2594, 2595], [2596, 2597, 2598, 2599, 2600, 2601], [2602, 2603, 2604, 2605,
                    2606, 2607, 2608, 2609, 2610, 2611, 2612], [2613], [2614, 2615, 2616, 2617, 2618, 2619]]
                  else
                    [[2620, 2621, 2622, 2623, 2624, 2625, 2626, 2627, 2628, 2629], [2630, 2631, 2632, 2633,
                    2634, 2635, 2636, 2637, 2638], [2639, 2640, 2641, 2642, 2643, 2644, 2645, 2646, 2647, 2648,
                    2649, 2650, 2651, 2652, 2653, 2654], [2655], [2656], [2657], [2658, 2659], [2660]]
                else
                  if b < 399 then
                    [[2661, 2662, 2663, 2664], [2665, 2666, 2667, 2668, 2669, 2670, 2671], [2672], [2673, 2674,
                    2675, 2676, 2677, 2678], [2679, 2680, 2681, 2682, 2683, 2684, 2685, 2686, 2687, 2688],
                    [2689], [2690, 2691], [2692, 2693, 2694, 2695, 2696, 2697, 2698]]
                  else
                    [[2699, 2700, 2701, 2702, 2703, 2704, 2705, 2706, 2707, 2708, 2709], [2710, 2711], [2712,
                    2713, 2714, 2715, 2716, 2717, 2718, 2719, 2720, 2721, 2722], [2723, 2724, 2725, 2726, 2727,
                    2728, 2729, 2730, 2731, 2732, 2733, 2734, 2735, 2736, 2737, 2738, 2739], [2740], [2741,
                    2742, 2743], [2744, 2745, 2746, 2747, 2748, 2749, 2750, 2751, 2752, 2753], [2754, 2755,
                    2756, 2757, 2758, 2759, 2760, 2761, 2762, 2763, 2764, 2765, 2766, 2767, 2768]]
              else
                if b < 402 then
                  if b < 401 then
                    [[2769, 2770, 2771], [2772, 2773, 2774, 2775, 2776, 2777, 2778, 2779, 2780, 2781, 2782,
                    2783, 2784, 2785, 2786, 2787], [2788, 2789, 2790, 2791, 2792, 2793, 2794, 2795, 2796, 2797,
                    2798, 2799, 2800, 2801, 2802, 2803, 2804, 2805, 2806, 2807, 2808, 2809, 2810, 2811], [2812],
                    [2813], [2814], [2815, 2816], [2817, 2818, 2819, 2820]]
                  else
                    [[2821, 2822, 2823, 2824], [2825, 2826, 2827], [2828, 2829, 2830, 2831, 2832, 2833], [2834,
                    2835, 2836, 2837, 2838, 2839, 2840, 2841, 2842], [2843], [2844, 2845, 2846, 2847], [2848,
                    2849, 2850, 2851, 2852, 2853, 2854], [2855, 2856, 2857, 2858, 2859, 2860, 2861]]
                else
                  if b < 403 then
                    [[2862, 2863, 2864, 2865, 2866, 2867], [2868, 2869, 2870, 2871, 2872, 2873, 2874, 2875,
                    2876, 2877, 2878], [2879, 2880, 2881, 2882, 2883, 2884, 2885, 2886, 2887, 2888, 2889, 2890,
                    2891, 2892, 2893, 2894], [2895], [2896, 2897, 2898, 2899], [2900, 2901, 2902, 2903, 2904,
                    2905, 2906], [2907, 2908, 2909, 2910, 2911, 2912, 2913, 2914, 2915], [2916, 2917, 2918,
                    2919, 2920, 2921, 2922, 2923, 2924, 2925, 2926, 2927, 2928, 2929, 2930, 2931]]
                  else
                    [[2932, 2933, 2934, 2935, 2936, 2937, 2938, 2939, 2940, 2941, 2942, 2943, 2944, 2945, 2946,
                    2947, 2948, 2949, 2950, 2951, 2952, 2953], [2954], [2955], [2956], [2957, 2958], [2959],
                    [2960, 2961], [2962]]
      else
        if b < 433 then
          if b < 418 then
            if b < 411 then
              if b < 407 then
                if b < 405 then
                  [[2963, 2964, 2965, 2966], [2967, 2968, 2969, 2970, 2971, 2972, 2973], [2974, 2975, 2976,
                  2977], [2978, 2979, 2980, 2981, 2982, 2983, 2984], [2985], [2986, 2987, 2988, 2989, 2990,
                  2991], [2992, 2993, 2994, 2995, 2996, 2997, 2998, 2999, 3000, 3001], [3002, 3003, 3004, 3005,
                  3006, 3007, 3008, 3009, 3010]]
                else
                  if b < 406 then
                    [[3011, 3012, 3013, 3014, 3015, 3016, 3017, 3018, 3019, 3020, 3021, 3022, 3023, 3024, 3025,
                    3026], [3027], [3028, 3029], [3030, 3031, 3032, 3033, 3034, 3035, 3036], [3037, 3038, 3039,
                    3040, 3041, 3042, 3043, 3044, 3045, 3046, 3047], [3048, 3049, 3050, 3051, 3052, 3053, 3054],
                    [3055, 3056, 3057, 3058, 3059, 3060, 3061, 3062, 3063, 3064, 3065], [3066, 3067]]
                  else
                    [[3068, 3069, 3070, 3071, 3072, 3073, 3074, 3075, 3076, 3077, 3078], [3079, 3080, 3081,
                    3082, 3083, 3084, 3085, 3086, 3087, 3088, 3089, 3090, 3091, 3092, 3093, 3094, 3095], [3096,
                    3097, 3098, 3099, 3100, 3101, 3102, 3103, 3104, 3105, 3106, 3107, 3108, 3109, 3110, 3111],
                    [3112, 3113, 3114, 3115, 3116, 3117, 3118, 3119, 3120, 3121, 3122, 3123, 3124, 3125, 3126,
                    3127, 3128, 3129, 3130, 3131, 3132, 3133, 3134, 3135, 3136, 3137, 3138], [3139], [3140,
                    3141], [3142, 3143, 3144, 3145, 3146, 3147, 3148], [3149, 3150, 3151, 3152, 3153, 3154,
                    3155, 3156, 3157, 3158, 3159]]
              else
                if b < 409 then
                  if b < 408 then
                    [[3160, 3161, 3162], [3163, 3164, 3165, 3166, 3167, 3168, 3169, 3170, 3171, 3172, 3173,
                    3174, 3175, 3176, 3177, 3178], [3179, 3180, 3181, 3182, 3183, 3184, 3185, 3186, 3187, 3188,
                    3189, 3190, 3191, 3192, 3193, 3194, 3195, 3196, 3197, 3198, 3199, 3200, 3201, 3202], [3203,
                    3204, 3205, 3206, 3207, 3208, 3209, 3210, 3211, 3212, 3213, 3214, 3215, 3216, 3217, 3218,
                    3219, 3220, 3221, 3222, 3223, 3224], [3225, 3226, 3227, 3228, 3229, 3230, 3231, 3232, 3233,
                    3234, 3235, 3236, 3237, 3238, 3239, 3240, 3241, 3242, 3243, 3244, 3245, 3246, 3247, 3248,
                    3249, 3250, 3251, 3252, 3253, 3254, 3255, 3256, 3257, 3258, 3259, 3260], [595], [596],
                    [599]]
                  else
                    [[605], [608], [609], [617], [618], [635], [641], [642]]
                else
                  if b < 410 then
                    [[659], [660], [662], [695], [698], [699, 700], [701, 702], [703, 704, 705, 706]]
                  else
                    [[707], [708], [709, 710], [711, 712, 713, 714], [715], [716, 717, 718, 719], [720, 721,
                    722, 723, 724, 725, 726], [727]]
            else
              if b < 414 then
                if b < 412 then
                  [[728], [730, 731], [732, 733, 734, 735], [742], [743, 744, 745, 746], [747, 748, 749, 750,
                  751, 752, 753], [764], [765, 766]]
                else
                  if b < 413 then
                    [[770, 771], [772, 773, 774, 775], [782], [783], [784, 785], [786, 787, 788, 789], [799],
                    [800, 801, 802, 803]]
                  else
                    [[804, 805, 806, 807, 808, 809, 810], [828], [829], [830], [831, 832], [833, 834, 835, 836],
                    [837, 838, 840, 841], [861]]
              else
                if b < 416 then
                  if b < 415 then
                    [[862, 863, 864, 865], [866, 867, 868, 869, 870, 871, 872], [873, 874, 876, 877, 879, 880,
                    881], [916], [922], [923, 924], [925, 926], [927, 928, 929, 930]]
                  else
                    [[940], [941], [942, 943], [944, 945, 946, 947], [948], [949, 950, 951, 952], [953, 954,
                    955, 956, 957, 958, 959], [977]]
                else
                  if b < 417 then
                    [[978, 979], [980, 981, 982], [983, 984], [985, 986, 987, 988], [989, 990, 991, 992, 993,
                    994], [995, 996, 997], [998, 999, 1000, 1001, 1002, 1003], [1004, 1005, 1006, 1007, 1008,
                    1009, 1010, 1011, 1012]]
                  else
                    [[1013], [1014], [1015, 1016], [1017, 1018, 1019, 1020], [1021, 1022, 1023], [1024, 1025,
                    1026, 1027, 1028, 1029], [1030], [1031, 1032, 1033, 1034]]
          else
            if b < 425 then
              if b < 421 then
                if b < 419 then
                  [[1035, 1036, 1037, 1038, 1039, 1040, 1041], [1042, 1043, 1044, 1045, 1046, 1047], [1048,
                  1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058], [1059], [1060, 1061, 1062, 1063,
                  1064, 1065], [1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075], [1076, 1077, 1078,
                  1079, 1080, 1081, 1082, 1083, 1084], [1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093,
                  1094, 1095, 1096, 1097, 1098, 1099, 1100]]
                else
                  if b < 420 then
                    [[1101], [1102], [1103], [1104, 1105], [1106, 1107, 1108, 1109], [1110, 1111, 1112, 1113],
                    [1114, 1115, 1116], [1117, 1118, 1119, 1120, 1121, 1122]]
                  else
                    [[1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131], [1132], [1133, 1134, 1135, 1136],
                    [1137, 1138, 1139, 1140, 1141, 1142, 1143], [1144, 1145, 1146, 1147, 1148, 1149, 1150],
                    [1151, 1152, 1153, 1154, 1155, 1156], [1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165,
                    1166, 1167], [1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180,
                    1181, 1182, 1183]]
              else
                if b < 423 then
                  if b < 422 then
                    [[1184], [1185, 1186, 1187, 1188], [1189, 1190, 1191, 1192, 1193, 1194, 1195], [1196, 1197,
                    1198, 1199, 1200, 1201, 1202, 1203, 1204], [1205, 1206, 1207, 1208, 1209, 1210, 1211, 1212,
                    1213, 1214, 1215, 1216, 1217, 1218, 1219, 1220], [1221, 1222, 1223, 1224, 1225, 1226, 1227,
                    1228, 1229, 1230, 1231, 1232, 1233, 1234, 1235, 1236, 1237, 1238, 1239, 1240, 1241, 1242],
                    [1243], [1246]]
                  else
                    [[1249], [1255], [1256], [1257, 1258], [1259, 1260, 1261, 1262], [1263], [1264, 1265, 1266,
                    1267], [1268, 1269, 1270, 1271, 1272, 1273, 1274]]
                else
                  if b < 424 then
                    [[1275], [1276], [1277], [1278, 1279], [1280], [1281, 1282, 1283, 1284], [1285, 1286, 1287,
                    1288, 1289, 1290, 1291], [1292]]
                  else
                    [[1293, 1294], [1295, 1296, 1297, 1298, 1299, 1300, 1301], [1302, 1303, 1304, 1305, 1306,
                    1307, 1308, 1309, 1310, 1311, 1312], [1313], [1314], [1316], [1317, 1318], [1322]]
            else
              if b < 429 then
                if b < 427 then
                  if b < 426 then
                    [[1323, 1324, 1325, 1326], [1327, 1328, 1329, 1330, 1331, 1332, 1333], [1344], [1345, 1346],
                    [1347, 1348, 1349, 1350, 1351, 1352, 1353], [1354, 1355, 1356, 1357, 1358, 1359, 1360, 1361,
                    1362, 1363, 1364], [1380], [1381]]
                  else
                    [[1383, 1384], [1385, 1386, 1387, 1388], [1395], [1396, 1397, 1398, 1399], [1400, 1401,
                    1402, 1403, 1404, 1405, 1406], [1417], [1418], [1419]]
                else
                  if b < 428 then
                    [[1420, 1421], [1425], [1426, 1427, 1428, 1429], [1430, 1431, 1432, 1433, 1434, 1435, 1436],
                    [1454], [1455, 1456], [1457, 1458, 1459, 1460, 1461, 1462, 1463], [1464, 1465, 1466, 1467,
                    1468, 1469, 1470, 1471, 1472, 1473, 1474]]
                  else
                    [[1502], [1503], [1504], [1505], [1506, 1507], [1508, 1509], [1517], [1518, 1519, 1520,
                    1521]]
              else
                if b < 431 then
                  if b < 430 then
                    [[1522, 1523, 1524, 1525, 1526, 1527, 1528], [1529, 1530, 1532, 1533, 1535, 1536, 1537],
                    [1572], [1573, 1574], [1575, 1576, 1577, 1578, 1579, 1580, 1581], [1582, 1583, 1584, 1585,
                    1586, 1587, 1588, 1589, 1590, 1591, 1592], [1593, 1594, 1596, 1597, 1599, 1600, 1601, 1603,
                    1604, 1605, 1606], [1659]]
                  else
                    [[1665], [1677], [1678], [1679, 1680], [1681, 1682, 1683, 1684], [1694], [1695, 1696, 1697,
                    1698], [1699, 1700, 1701, 1702, 1703, 1704, 1705]]
                else
                  if b < 432 then
                    [[1723], [1724], [1725], [1726, 1727], [1728], [1729, 1730, 1731, 1732], [1733, 1734, 1735,
                    1736, 1737, 1738, 1739], [1757]]
                  else
                    [[1758, 1759], [1760, 1761, 1762, 1763, 1764, 1765, 1766], [1767, 1768, 1769, 1770, 1771,
                    1772, 1773, 1774, 1775, 1776, 1777], [1808], [1809], [1810], [1811, 1812], [1813, 1814,
                    1815, 1816]]
        else
          if b < 447 then
            if b < 440 then
              if b < 436 then
                if b < 434 then
                  [[1817, 1818, 1819, 1820, 1821, 1822], [1823, 1824, 1825], [1826, 1827, 1828, 1829, 1830,
                  1831], [1832, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840], [1841], [1842, 1843, 1844,
                  1845], [1846, 1847, 1848, 1849, 1850, 1851, 1852], [1853, 1854, 1855, 1856, 1857, 1858, 1859,
                  1860, 1861, 1862]]
                else
                  if b < 435 then
                    [[1863, 1864, 1865, 1866, 1867, 1868], [1869, 1870, 1871, 1872, 1873, 1874, 1875, 1876,
                    1877, 1878, 1879], [1880, 1881, 1882, 1883, 1884, 1885, 1886, 1887, 1888, 1889, 1890, 1891,
                    1892, 1893, 1894, 1895], [1896], [1897], [1898], [1899, 1900], [1901]]
                  else
                    [[1902, 1903], [1904], [1905, 1906, 1907, 1908], [1909, 1910, 1911, 1912, 1913, 1914, 1915],
                    [1916, 1917, 1918, 1919, 1920, 1921], [1922, 1923, 1924, 1925, 1926, 1927, 1928, 1929, 1930,
                    1931, 1932], [1933], [1934, 1935, 1936, 1937, 1938, 1939]]
              else
                if b < 438 then
                  if b < 437 then
                    [[1940, 1941, 1942, 1943, 1944, 1945, 1946, 1947, 1948, 1949], [1950, 1951, 1952, 1953,
                    1954, 1955, 1956, 1957, 1958], [1959, 1960, 1961, 1962, 1963, 1964, 1965, 1966, 1967, 1968,
                    1969, 1970, 1971, 1972, 1973, 1974], [1975], [1976, 1977], [1978, 1979, 1980, 1981, 1982,
                    1983, 1984], [1985, 1986, 1987, 1988, 1989, 1990, 1991, 1992, 1993, 1994, 1995], [1996,
                    1997, 1998, 1999, 2000, 2001, 2002, 2003, 2004, 2005]]
                  else
                    [[2006, 2007, 2008, 2009, 2010, 2011, 2012, 2013, 2014, 2015, 2016, 2017, 2018, 2019, 2020,
                    2021, 2022], [2023, 2024], [2025, 2026, 2027, 2028, 2029, 2030, 2031, 2032, 2033, 2034,
                    2035], [2036, 2037, 2038, 2039, 2040, 2041, 2042, 2043, 2044, 2045, 2046, 2047, 2048, 2049,
                    2050, 2051, 2052], [2053, 2054, 2055, 2056, 2057, 2058, 2059, 2060, 2061, 2062, 2063, 2064,
                    2065, 2066, 2067, 2068], [2069, 2070, 2071, 2072, 2073, 2074, 2075, 2076, 2077, 2078, 2079,
                    2080, 2081, 2082, 2083, 2084, 2085, 2086, 2087, 2088, 2089, 2090, 2091, 2092, 2093, 2094,
                    2095], [2096], [2097]]
                else
                  if b < 439 then
                    [[2098], [2099], [2100, 2101], [2102, 2103], [2104], [2105, 2106], [2107, 2108, 2109],
                    [2110]]
                  else
                    [[2111, 2112, 2113, 2114], [2115, 2116, 2117, 2118, 2119, 2120, 2121], [2122, 2123, 2124,
                    2125, 2126, 2127, 2128], [2129, 2130, 2131, 2132, 2133, 2134], [2135, 2136, 2137, 2138,
                    2139, 2140, 2141, 2142, 2143, 2144, 2145], [2146, 2147, 2148, 2149, 2150, 2151, 2152, 2153,
                    2154, 2155, 2156, 2157, 2158, 2159, 2160, 2161], [2162], [2163, 2164, 2165, 2166]]
            else
              if b < 443 then
                if b < 441 then
                  [[2167, 2168, 2169, 2170, 2171, 2172, 2173], [2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181,
                  2182], [2183, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196,
                  2197, 2198], [2199, 2200, 2201, 2202, 2203, 2204, 2205, 2206, 2207, 2208, 2209, 2210, 2211,
                  2212, 2213, 2214, 2215, 2216, 2217, 2218, 2219, 2220], [2221], [2222, 2223], [2224, 2225,
                  2226, 2227, 2228, 2229, 2230], [2231, 2232, 2233, 2234, 2235, 2236, 2237, 2238, 2239, 2240,
                  2241]]
                else
                  if b < 442 then
                    [[2242, 2243, 2244, 2245, 2246, 2247, 2248, 2249, 2250, 2251, 2252], [2253, 2254, 2255,
                    2256, 2257, 2258, 2259, 2260, 2261, 2262], [2263, 2264, 2265, 2266, 2267, 2268, 2269, 2270,
                    2271, 2272, 2273, 2274, 2275, 2276, 2277, 2278, 2279], [2280, 2281, 2282, 2283, 2284, 2285,
                    2286, 2287, 2288, 2289, 2290, 2291, 2292, 2293, 2294, 2295, 2296, 2297, 2298, 2299, 2300,
                    2301, 2302, 2303], [2304, 2305], [2306, 2307, 2308, 2309, 2310, 2311, 2312], [2313, 2314,
                    2315, 2316, 2317, 2318, 2319, 2320, 2321, 2322, 2323], [2324, 2325, 2326, 2327, 2328, 2329,
                    2330, 2331, 2332, 2333, 2334, 2335, 2336, 2337, 2338, 2339]]
                  else
                    [[2340, 2341, 2342, 2343, 2344, 2345, 2346, 2347, 2348, 2349, 2350, 2351, 2352, 2353, 2354,
                    2355, 2356, 2357, 2358, 2359, 2360, 2361, 2362, 2363, 2364, 2365, 2366], [2367, 2368, 2369,
                    2370, 2371, 2372, 2373, 2374, 2375, 2376, 2377, 2378, 2379, 2380, 2381, 2382, 2383, 2384,
                    2385, 2386, 2387, 2388, 2389, 2390, 2391, 2392, 2393, 2394, 2395, 2396, 2397, 2398, 2399,
                    2400, 2401, 2402], [2403], [2409], [2412], [2427], [2428], [2429, 2430]]
              else
                if b < 445 then
                  if b < 444 then
                    [[2431, 2432, 2433, 2434], [2435], [2436, 2437, 2438, 2439], [2440, 2441, 2442, 2443, 2444,
                    2445, 2446], [2464], [2465], [2466], [2467, 2468]]
                  else
                    [[2469], [2470, 2471, 2472, 2473], [2474, 2475, 2476, 2477, 2478, 2479, 2480], [2481],
                    [2482, 2483], [2484, 2485, 2486, 2487, 2488, 2489, 2490], [2491, 2492, 2493, 2494, 2495,
                    2496, 2497, 2498, 2499, 2500, 2501], [2531]]
                else
                  if b < 446 then
                    [[2537], [2549], [2567], [2568], [2569, 2570], [2571, 2572, 2573, 2574], [2584], [2585,
                    2586, 2587, 2588]]
                  else
                    [[2589, 2590, 2591, 2592, 2593, 2594, 2595], [2613], [2614, 2615, 2616, 2617], [2620, 2621,
                    2622, 2623, 2624, 2625, 2626], [2655], [2656], [2657], [2658, 2659]]
          else
            if b < 454 then
              if b < 450 then
                if b < 448 then
                  [[2660], [2661, 2662, 2663, 2664], [2665, 2666, 2667, 2668, 2669, 2670, 2671], [2689], [2690,
                  2691], [2692, 2693, 2694, 2695, 2696, 2697, 2698], [2699, 2700, 2701, 2702, 2703, 2704, 2705,
                  2706, 2707, 2708, 2709], [2740]]
                else
                  if b < 449 then
                    [[2741, 2742], [2744, 2745, 2746, 2747, 2748, 2749, 2750], [2754, 2755, 2756, 2757, 2758,
                    2759, 2760, 2761, 2762, 2763, 2764], [2812], [2813], [2814], [2815, 2816], [2817, 2818,
                    2819, 2820]]
                  else
                    [[2821, 2822, 2823, 2824], [2825, 2826, 2827], [2828, 2829, 2830, 2831, 2832, 2833], [2834,
                    2835, 2836, 2837, 2838, 2839, 2840, 2841, 2842], [2843], [2844, 2845, 2846, 2847], [2848,
                    2849, 2850, 2851, 2852, 2853, 2854], [2855, 2856, 2857, 2858, 2859, 2860, 2861]]
              else
                if b < 452 then
                  if b < 451 then
                    [[2862, 2863, 2864, 2865, 2866, 2867], [2868, 2869, 2870, 2871, 2872, 2873, 2874, 2875,
                    2876, 2877, 2878], [2879, 2880, 2881, 2882, 2883, 2884, 2885, 2886, 2887, 2888, 2889, 2890,
                    2891, 2892, 2893, 2894], [2895], [2896, 2897, 2898, 2899], [2900, 2901, 2902, 2903, 2904,
                    2905, 2906], [2907, 2908, 2909, 2910, 2911, 2912, 2913, 2914, 2915], [2916, 2917, 2918,
                    2919, 2920, 2921, 2922, 2923, 2924, 2925, 2926, 2927, 2928, 2929, 2930, 2931]]
                  else
                    [[2932, 2933, 2934, 2935, 2936, 2937, 2938, 2939, 2940, 2941, 2942, 2943, 2944, 2945, 2946,
                    2947, 2948, 2949, 2950, 2951, 2952, 2953], [2954], [2955], [2956], [2957, 2958], [2959],
                    [2960, 2961], [2962]]
                else
                  if b < 453 then
                    [[2963, 2964, 2965, 2966], [2967, 2968, 2969, 2970, 2971, 2972, 2973], [2974, 2975, 2976,
                    2977], [2978, 2979, 2980, 2981, 2982, 2983, 2984], [2985], [2986, 2987, 2988, 2989, 2990,
                    2991], [2992, 2993, 2994, 2995, 2996, 2997, 2998, 2999, 3000, 3001], [3002, 3003, 3004,
                    3005, 3006, 3007, 3008, 3009, 3010]]
                  else
                    [[3011, 3012, 3013, 3014, 3015, 3016, 3017, 3018, 3019, 3020, 3021, 3022, 3023, 3024, 3025,
                    3026], [3027], [3028, 3029], [3030, 3031, 3032, 3033, 3034, 3035, 3036], [3037, 3038, 3039,
                    3040, 3041, 3042, 3043, 3044, 3045, 3046, 3047], [3048, 3049, 3050, 3051, 3052, 3053, 3054],
                    [3055, 3056, 3057, 3058, 3059, 3060, 3061, 3062, 3063, 3064, 3065], [3066, 3067]]
            else
              if b < 458 then
                if b < 456 then
                  if b < 455 then
                    [[3068, 3069, 3070, 3071, 3072, 3073, 3074, 3075, 3076, 3077, 3078], [3079, 3080, 3081,
                    3082, 3083, 3084, 3085, 3086, 3087, 3088, 3089, 3090, 3091, 3092, 3093, 3094, 3095], [3096,
                    3097, 3098, 3099, 3100, 3101, 3102, 3103, 3104, 3105, 3106, 3107, 3108, 3109, 3110, 3111],
                    [3112, 3113, 3114, 3115, 3116, 3117, 3118, 3119, 3120, 3121, 3122, 3123, 3124, 3125, 3126,
                    3127, 3128, 3129, 3130, 3131, 3132, 3133, 3134, 3135, 3136, 3137, 3138], [3139], [3140,
                    3141], [3142, 3143, 3144, 3145, 3146, 3147, 3148], [3149, 3150, 3151, 3152, 3153, 3154,
                    3155, 3156, 3157, 3158, 3159]]
                  else
                    [[3160, 3161, 3162], [3163, 3164, 3165, 3166, 3167, 3168, 3169, 3170, 3171, 3172, 3173,
                    3174, 3175, 3176, 3177, 3178], [3179, 3180, 3181, 3182, 3183, 3184, 3185, 3186, 3187, 3188,
                    3189, 3190, 3191, 3192, 3193, 3194, 3195, 3196, 3197, 3198, 3199, 3200, 3201, 3202], [3203,
                    3204, 3205, 3206, 3207, 3208, 3209, 3210, 3211, 3212, 3213, 3214, 3215, 3216, 3217, 3218,
                    3219, 3220, 3221, 3222, 3223, 3224], [3225, 3226, 3227, 3228, 3229, 3230, 3231, 3232, 3233,
                    3234, 3235, 3236, 3237, 3238, 3239, 3240, 3241, 3242, 3243, 3244, 3245, 3246, 3247, 3248,
                    3249, 3250, 3251, 3252, 3253, 3254, 3255, 3256, 3257, 3258, 3259, 3260], [3261], [3262],
                    [3263]]
                else
                  if b < 457 then
                    [[3264], [3265, 3266], [3267, 3268], [3269], [3270, 3271], [3272, 3273, 3274], [3275],
                    [3276, 3277, 3278, 3279]]
                  else
                    [[3280, 3281, 3282, 3283, 3284, 3285, 3286], [3287, 3288, 3289, 3290, 3291, 3292, 3293],
                    [3294, 3295, 3296, 3297], [3298, 3299, 3300, 3301, 3302, 3303, 3304], [3305, 3306, 3307,
                    3308, 3309, 3310, 3311, 3312, 3313, 3314], [3315], [3316, 3317, 3318, 3319], [3320, 3321,
                    3322, 3323, 3324, 3325, 3326]]
              else
                if b < 460 then
                  if b < 459 then
                    [[3327, 3328, 3329, 3330, 3331, 3332, 3333, 3334, 3335], [3336, 3337, 3338, 3339, 3340,
                    3341, 3342, 3343, 3344, 3345, 3346, 3347, 3348, 3349, 3350, 3351], [3352, 3353, 3354, 3355,
                    3356, 3357, 3358, 3359, 3360, 3361, 3362, 3363, 3364, 3365, 3366, 3367, 3368, 3369, 3370,
                    3371, 3372, 3373], [3374], [3375, 3376], [3377, 3378, 3379, 3380, 3381, 3382, 3383], [3384,
                    3385, 3386, 3387, 3388, 3389, 3390, 3391, 3392, 3393, 3394], [3395, 3396, 3397, 3398, 3399,
                    3400, 3401, 3402, 3403, 3404, 3405]]
                  else
                    [[3406, 3407, 3408, 3409, 3410, 3411, 3412], [3413, 3414, 3415, 3416, 3417, 3418, 3419,
                    3420, 3421, 3422, 3423], [3424, 3425, 3426, 3427, 3428, 3429, 3430, 3431, 3432, 3433, 3434,
                    3435, 3436, 3437, 3438], [3439, 3440], [3441, 3442, 3443, 3444, 3445, 3446, 3447], [3448,
                    3449, 3450, 3451, 3452, 3453, 3454, 3455, 3456, 3457, 3458], [3459, 3460, 3461, 3462, 3463,
                    3464, 3465, 3466, 3467, 3468, 3469, 3470, 3471, 3472, 3473, 3474], [3475, 3476, 3477, 3478,
                    3479, 3480, 3481, 3482, 3483, 3484, 3485, 3486, 3487, 3488, 3489, 3490, 3491, 3492, 3493,
                    3494, 3495, 3496, 3497, 3498, 3499, 3500, 3501]]
                else
                  if b < 461 then
                    [[3502, 3503, 3504, 3505, 3506, 3507, 3508, 3509, 3510, 3511, 3512, 3513, 3514, 3515, 3516,
                    3517, 3518, 3519, 3520, 3521, 3522, 3523, 3524, 3525, 3526, 3527, 3528, 3529, 3530, 3531,
                    3532, 3533, 3534, 3535, 3536, 3537], [3538], [3539, 3540], [3541, 3542, 3543, 3544, 3545,
                    3546, 3547], [3548, 3549, 3550, 3551, 3552, 3553, 3554, 3555, 3556, 3557, 3558], [3559,
                    3560, 3561], [3562, 3563, 3564, 3565, 3566, 3567, 3568, 3569, 3570, 3571], [3572, 3573,
                    3574, 3575, 3576, 3577, 3578, 3579, 3580, 3581, 3582, 3583, 3584, 3585, 3586]]
                  else
                    [[3587, 3588, 3589, 3590, 3591, 3592, 3593, 3594, 3595, 3596, 3597, 3598, 3599, 3600, 3601,
                    3602, 3603, 3604, 3605, 3606, 3607, 3608], [3609, 3610, 3611, 3612, 3613, 3614, 3615, 3616,
                    3617, 3618, 3619, 3620, 3621, 3622, 3623, 3624, 3625, 3626, 3627, 3628, 3629, 3630, 3631,
                    3632, 3633, 3634, 3635, 3636, 3637, 3638, 3639, 3640, 3641, 3642, 3643, 3644], [3645, 3646,
                    3647, 3648, 3649, 3650, 3651, 3652, 3653, 3654, 3655, 3656, 3657, 3658, 3659, 3660, 3661,
                    3662, 3663, 3664, 3665, 3666, 3667, 3668, 3669, 3670, 3671, 3672, 3673, 3674, 3675, 3676,
                    3677, 3678, 3679, 3680, 3681, 3682, 3683, 3684, 3685, 3686, 3687, 3688, 3689, 3690]]

def succ (i : Fin 3691) : List (Fin 3691) :=
  (succBlock (i.val / 8)).getD (i.val % 8) []
set_option maxHeartbeats 0 in
private def vectorClassBlock (b : ℕ) : List (ℕ) :=
  if b < 231 then
    if b < 115 then
      if b < 57 then
        if b < 28 then
          if b < 14 then
            if b < 7 then
              if b < 3 then
                if b < 1 then
                  [0, 1, 2, 3, 2, 4, 5, 3]
                else
                  if b < 2 then
                    [5, 6, 2, 4, 7, 8, 5, 9]
                  else
                    [10, 3, 5, 8, 6, 10, 11, 2]
              else
                if b < 5 then
                  if b < 4 then
                    [4, 7, 12, 13, 8, 14, 15, 5]
                  else
                    [9, 14, 10, 16, 17, 3, 5, 8]
                else
                  if b < 6 then
                    [13, 6, 10, 15, 11, 17, 18, 1]
                  else
                    [1, 2, 1, 2, 3, 1, 2, 1]
            else
              if b < 10 then
                if b < 8 then
                  [2, 2, 4, 1, 2, 3, 2, 4]
                else
                  if b < 9 then
                    [5, 1, 2, 3, 1, 2, 2, 4]
                  else
                    [3, 5, 1, 2, 3, 2, 4, 5]
              else
                if b < 12 then
                  if b < 11 then
                    [3, 5, 6, 1, 2, 1, 2, 2]
                  else
                    [4, 1, 1, 2, 4, 1, 4, 7]
                else
                  if b < 13 then
                    [1, 1, 1, 2, 4, 5, 1, 4]
                  else
                    [7, 8, 1, 2, 3, 2, 4, 5]
          else
            if b < 21 then
              if b < 17 then
                if b < 15 then
                  [1, 1, 2, 4, 3, 5, 1, 4]
                else
                  if b < 16 then
                    [7, 5, 9, 1, 1, 1, 2, 4]
                  else
                    [5, 3, 5, 6, 1, 4, 7, 8]
              else
                if b < 19 then
                  if b < 18 then
                    [5, 9, 10, 1, 2, 3, 1, 2]
                  else
                    [2, 4, 3, 5, 1, 1, 2, 4]
                else
                  if b < 20 then
                    [1, 4, 7, 1, 5, 8, 1, 2]
                  else
                    [3, 2, 4, 5, 3, 5, 6, 1]
            else
              if b < 24 then
                if b < 22 then
                  [1, 2, 4, 3, 5, 1, 4, 7]
                else
                  if b < 23 then
                    [5, 9, 1, 5, 8, 6, 10, 1]
                  else
                    [1, 1, 2, 4, 4, 3, 5, 6]
              else
                if b < 26 then
                  if b < 25 then
                    [1, 4, 7, 7, 5, 9, 10, 1]
                  else
                    [4, 7, 6, 10, 11, 1, 2, 1]
                else
                  if b < 27 then
                    [2, 2, 4, 1, 1, 2, 4, 1]
                  else
                    [4, 7, 1, 1, 1, 19, 1, 4]
        else
          if b < 42 then
            if b < 35 then
              if b < 31 then
                if b < 29 then
                  [7, 1, 19, 7, 12, 1, 1, 1]
                else
                  if b < 30 then
                    [1, 19, 20, 1, 4, 7, 8, 1]
                  else
                    [19, 7, 12, 13, 1, 1, 1, 2]
              else
                if b < 33 then
                  if b < 32 then
                    [4, 5, 1, 4, 7, 8, 1, 1]
                  else
                    [1, 19, 1, 19, 1, 4, 7, 5]
                else
                  if b < 34 then
                    [9, 1, 19, 7, 12, 8, 14, 1]
                  else
                    [1, 1, 1, 19, 20, 1, 19, 20]
            else
              if b < 38 then
                if b < 36 then
                  [1, 4, 7, 8, 5, 9, 10, 1]
                else
                  if b < 37 then
                    [19, 7, 12, 13, 8, 14, 15, 1]
                  else
                    [2, 3, 2, 4, 5, 1, 1, 2]
              else
                if b < 40 then
                  if b < 39 then
                    [4, 3, 5, 1, 4, 7, 5, 9]
                  else
                    [1, 1, 1, 19, 1, 4, 7, 1]
                else
                  if b < 41 then
                    [5, 8, 1, 19, 7, 12, 19, 9]
                  else
                    [14, 1, 1, 1, 2, 4, 5, 3]
          else
            if b < 49 then
              if b < 45 then
                if b < 43 then
                  [5, 6, 1, 4, 7, 8, 5, 9]
                else
                  if b < 44 then
                    [10, 1, 1, 1, 19, 1, 19, 1]
                  else
                    [4, 7, 5, 9, 1, 5, 8, 6]
              else
                if b < 47 then
                  if b < 46 then
                    [10, 1, 19, 7, 12, 8, 14, 19]
                  else
                    [9, 14, 10, 16, 1, 1, 1, 1]
                else
                  if b < 48 then
                    [19, 19, 1, 19, 20, 1, 4, 7]
                  else
                    [7, 5, 9, 10, 1, 4, 7, 6]
            else
              if b < 53 then
                if b < 51 then
                  if b < 50 then
                    [10, 11, 1, 19, 7, 12, 12, 8]
                  else
                    [14, 15, 19, 7, 12, 10, 16, 17]
                else
                  if b < 52 then
                    [1, 2, 3, 1, 2, 2, 4, 3]
                  else
                    [5, 1, 1, 2, 4, 1, 4, 7]
              else
                if b < 55 then
                  if b < 54 then
                    [1, 5, 8, 1, 1, 1, 19, 1]
                  else
                    [4, 7, 1, 19, 7, 12, 1, 20]
                else
                  if b < 56 then
                    [8, 13, 1, 2, 3, 2, 4, 5]
                  else
                    [3, 5, 6, 1, 1, 2, 4, 3]
      else
        if b < 86 then
          if b < 71 then
            if b < 64 then
              if b < 60 then
                if b < 58 then
                  [5, 1, 4, 7, 5, 9, 1, 5]
                else
                  if b < 59 then
                    [8, 6, 10, 1, 1, 1, 19, 1]
                  else
                    [4, 7, 1, 5, 8, 1, 19, 7]
              else
                if b < 62 then
                  if b < 61 then
                    [12, 19, 9, 14, 1, 20, 8, 13]
                  else
                    [20, 10, 15, 1, 1, 1, 2, 4]
                else
                  if b < 63 then
                    [4, 3, 5, 6, 1, 4, 7, 7]
                  else
                    [5, 9, 10, 1, 4, 7, 6, 10]
            else
              if b < 67 then
                if b < 65 then
                  [11, 1, 1, 1, 19, 1, 19, 1]
                else
                  if b < 66 then
                    [4, 7, 4, 7, 1, 5, 8, 6]
                  else
                    [10, 1, 19, 7, 12, 7, 12, 19]
              else
                if b < 69 then
                  if b < 68 then
                    [9, 14, 10, 16, 1, 19, 7, 12]
                  else
                    [20, 10, 15, 11, 17, 1, 1, 1]
                else
                  if b < 70 then
                    [1, 19, 19, 1, 19, 20, 1, 4]
                  else
                    [7, 7, 4, 7, 21, 1, 4, 7]
          else
            if b < 78 then
              if b < 74 then
                if b < 72 then
                  [6, 10, 11, 1, 19, 7, 12, 12]
                else
                  if b < 73 then
                    [7, 12, 22, 19, 7, 12, 10, 16]
                  else
                    [17, 1, 19, 7, 12, 20, 21, 22]
              else
                if b < 76 then
                  if b < 75 then
                    [11, 17, 18, 1, 1, 1, 2, 1]
                  else
                    [1, 2, 1, 2, 3, 1, 1, 2]
                else
                  if b < 77 then
                    [1, 1, 2, 1, 2, 1, 2, 2]
                  else
                    [4, 1, 1, 2, 1, 2, 3, 1]
            else
              if b < 82 then
                if b < 80 then
                  if b < 79 then
                    [2, 1, 2, 2, 4, 1, 2, 3]
                  else
                    [2, 4, 5, 1, 1, 2, 1, 2]
                else
                  if b < 81 then
                    [3, 1, 1, 2, 1, 2, 1, 2]
                  else
                    [2, 4, 1, 2, 3, 1, 2, 2]
              else
                if b < 84 then
                  if b < 83 then
                    [4, 3, 5, 1, 1, 2, 1, 2]
                  else
                    [3, 1, 2, 1, 2, 2, 4, 1]
                else
                  if b < 85 then
                    [2, 3, 2, 4, 5, 1, 2, 3]
                  else
                    [1, 2, 2, 4, 3, 5, 1, 2]
        else
          if b < 100 then
            if b < 93 then
              if b < 89 then
                if b < 87 then
                  [3, 2, 4, 5, 3, 5, 6, 1]
                else
                  if b < 88 then
                    [1, 2, 1, 1, 2, 1, 2, 1]
                  else
                    [2, 2, 4, 1, 1, 1, 2, 1]
              else
                if b < 91 then
                  if b < 90 then
                    [2, 2, 4, 1, 1, 2, 2, 4]
                  else
                    [1, 1, 2, 4, 1, 4, 7, 1]
                else
                  if b < 92 then
                    [1, 1, 1, 2, 1, 2, 2, 4]
                  else
                    [1, 2, 3, 2, 4, 5, 1, 1]
            else
              if b < 96 then
                if b < 94 then
                  [2, 2, 4, 1, 1, 2, 4, 1]
                else
                  if b < 95 then
                    [4, 7, 1, 1, 1, 2, 4, 5]
                  else
                    [1, 4, 7, 8, 1, 1, 2, 1]
              else
                if b < 98 then
                  if b < 97 then
                    [2, 3, 1, 2, 1, 2, 2, 4]
                  else
                    [1, 2, 3, 2, 4, 5, 1, 1]
                else
                  if b < 99 then
                    [1, 2, 1, 2, 2, 4, 1, 2]
                  else
                    [3, 1, 2, 2, 4, 3, 5, 1]
          else
            if b < 107 then
              if b < 103 then
                if b < 101 then
                  [1, 2, 2, 4, 1, 1, 2, 4]
                else
                  if b < 102 then
                    [1, 4, 7, 1, 2, 3, 2, 4]
                  else
                    [5, 1, 1, 2, 4, 3, 5, 1]
              else
                if b < 105 then
                  if b < 104 then
                    [4, 7, 5, 9, 1, 1, 1, 1]
                  else
                    [2, 1, 2, 2, 4, 1, 2, 3]
                else
                  if b < 106 then
                    [2, 4, 5, 1, 2, 3, 1, 2]
                  else
                    [2, 4, 3, 5, 1, 2, 3, 2]
            else
              if b < 111 then
                if b < 109 then
                  if b < 108 then
                    [4, 5, 3, 5, 6, 1, 1, 2]
                  else
                    [2, 4, 1, 1, 2, 4, 1, 4]
                else
                  if b < 110 then
                    [7, 1, 1, 1, 2, 4, 5, 1]
                  else
                    [4, 7, 8, 1, 2, 3, 2, 4]
              else
                if b < 113 then
                  if b < 112 then
                    [5, 1, 1, 2, 4, 3, 5, 1]
                  else
                    [4, 7, 5, 9, 1, 1, 1, 2]
                else
                  if b < 114 then
                    [4, 5, 3, 5, 6, 1, 4, 7]
                  else
                    [8, 5, 9, 10, 1, 1, 2, 1]
    else
      if b < 173 then
        if b < 144 then
          if b < 129 then
            if b < 122 then
              if b < 118 then
                if b < 116 then
                  [2, 3, 1, 1, 2, 1, 2, 1]
                else
                  if b < 117 then
                    [2, 2, 4, 1, 2, 3, 1, 2]
                  else
                    [2, 4, 3, 5, 1, 1, 1, 2]
              else
                if b < 120 then
                  if b < 119 then
                    [1, 2, 2, 4, 1, 1, 2, 2]
                  else
                    [4, 1, 1, 2, 4, 1, 4, 7]
                else
                  if b < 121 then
                    [1, 1, 2, 2, 4, 3, 5, 1]
                  else
                    [1, 2, 4, 1, 4, 7, 1, 5]
            else
              if b < 125 then
                if b < 123 then
                  [8, 1, 1, 2, 1, 2, 3, 1]
                else
                  if b < 124 then
                    [2, 1, 2, 2, 4, 1, 2, 3]
                  else
                    [2, 4, 5, 1, 2, 3, 1, 2]
              else
                if b < 127 then
                  if b < 126 then
                    [2, 4, 3, 5, 1, 2, 3, 2]
                  else
                    [4, 5, 3, 5, 6, 1, 1, 1]
                else
                  if b < 128 then
                    [2, 1, 2, 2, 4, 1, 2, 3]
                  else
                    [1, 2, 2, 4, 3, 5, 1, 1]
          else
            if b < 136 then
              if b < 132 then
                if b < 130 then
                  [2, 2, 4, 1, 1, 2, 4, 1]
                else
                  if b < 131 then
                    [4, 7, 1, 2, 3, 2, 4, 5]
                  else
                    [1, 1, 2, 4, 3, 5, 1, 4]
              else
                if b < 134 then
                  if b < 133 then
                    [7, 5, 9, 1, 1, 2, 2, 4]
                  else
                    [3, 5, 1, 1, 2, 4, 1, 4]
                else
                  if b < 135 then
                    [7, 1, 5, 8, 1, 2, 3, 2]
                  else
                    [4, 5, 3, 5, 6, 1, 1, 2]
            else
              if b < 140 then
                if b < 138 then
                  if b < 137 then
                    [4, 3, 5, 1, 4, 7, 5, 9]
                  else
                    [1, 5, 8, 6, 10, 1, 1, 1]
                else
                  if b < 139 then
                    [1, 2, 1, 2, 2, 4, 1, 2]
                  else
                    [2, 4, 1, 2, 3, 1, 2, 2]
              else
                if b < 142 then
                  if b < 141 then
                    [4, 3, 5, 1, 2, 3, 2, 4]
                  else
                    [5, 3, 5, 6, 1, 1, 2, 2]
                else
                  if b < 143 then
                    [4, 1, 1, 2, 4, 1, 4, 7]
                  else
                    [1, 1, 2, 4, 1, 4, 7, 1]
        else
          if b < 158 then
            if b < 151 then
              if b < 147 then
                if b < 145 then
                  [2, 3, 2, 4, 5, 1, 1, 2]
                else
                  if b < 146 then
                    [4, 3, 5, 1, 4, 7, 5, 9]
                  else
                    [1, 1, 1, 2, 4, 5, 3, 5]
              else
                if b < 149 then
                  if b < 148 then
                    [6, 1, 4, 7, 8, 5, 9, 10]
                  else
                    [1, 1, 2, 2, 4, 1, 1, 2]
                else
                  if b < 150 then
                    [4, 1, 4, 7, 1, 2, 3, 2]
                  else
                    [4, 5, 3, 5, 6, 1, 1, 2]
            else
              if b < 154 then
                if b < 152 then
                  [4, 3, 5, 1, 4, 7, 5, 9]
                else
                  if b < 153 then
                    [1, 5, 8, 6, 10, 1, 1, 1]
                  else
                    [2, 4, 4, 3, 5, 6, 1, 4]
              else
                if b < 156 then
                  if b < 155 then
                    [7, 7, 5, 9, 10, 1, 4, 7]
                  else
                    [6, 10, 11, 1, 1, 2, 1, 1]
                else
                  if b < 157 then
                    [2, 1, 2, 1, 2, 2, 4, 1]
                  else
                    [1, 1, 2, 1, 2, 2, 4, 1]
          else
            if b < 165 then
              if b < 161 then
                if b < 159 then
                  [1, 2, 2, 4, 1, 1, 2, 4]
                else
                  if b < 160 then
                    [1, 4, 7, 1, 1, 1, 1, 1]
                  else
                    [1, 1, 2, 2, 4, 1, 1, 2]
              else
                if b < 163 then
                  if b < 162 then
                    [4, 1, 4, 7, 1, 1, 1, 1]
                  else
                    [1, 2, 4, 1, 4, 7, 1, 1]
                else
                  if b < 164 then
                    [1, 19, 1, 4, 7, 1, 19, 7]
                  else
                    [12, 1, 1, 1, 1, 1, 1, 1]
            else
              if b < 169 then
                if b < 167 then
                  if b < 166 then
                    [1, 1, 1, 1, 2, 2, 4, 1]
                  else
                    [1, 2, 4, 1, 4, 7, 1, 1]
                else
                  if b < 168 then
                    [1, 2, 4, 5, 1, 4, 7, 8]
                  else
                    [1, 1, 1, 1, 1, 2, 4, 1]
              else
                if b < 171 then
                  if b < 170 then
                    [4, 7, 1, 1, 1, 19, 1, 4]
                  else
                    [7, 1, 19, 7, 12, 1, 1, 1]
                else
                  if b < 172 then
                    [1, 19, 20, 1, 4, 7, 8, 1]
                  else
                    [19, 7, 12, 13, 1, 1, 1, 1]
      else
        if b < 202 then
          if b < 187 then
            if b < 180 then
              if b < 176 then
                if b < 174 then
                  [2, 1, 2, 2, 4, 1, 2, 3]
                else
                  if b < 175 then
                    [2, 4, 5, 1, 1, 2, 2, 4]
                  else
                    [1, 1, 2, 4, 1, 4, 7, 1]
              else
                if b < 178 then
                  if b < 177 then
                    [1, 1, 2, 4, 5, 1, 4, 7]
                  else
                    [8, 1, 1, 1, 1, 1, 1, 1]
                else
                  if b < 179 then
                    [1, 1, 1, 2, 2, 4, 1, 1]
                  else
                    [2, 4, 1, 4, 7, 1, 2, 3]
            else
              if b < 183 then
                if b < 181 then
                  [2, 4, 5, 1, 1, 2, 4, 3]
                else
                  if b < 182 then
                    [5, 1, 4, 7, 5, 9, 1, 1]
                  else
                    [1, 1, 1, 2, 4, 1, 4, 7]
              else
                if b < 185 then
                  if b < 184 then
                    [1, 1, 1, 19, 1, 4, 7, 1]
                  else
                    [19, 7, 12, 1, 1, 1, 2, 4]
                else
                  if b < 186 then
                    [5, 1, 4, 7, 8, 1, 1, 1]
                  else
                    [19, 1, 19, 1, 4, 7, 5, 9]
          else
            if b < 194 then
              if b < 190 then
                if b < 188 then
                  [1, 19, 7, 12, 8, 14, 1, 1]
                else
                  if b < 189 then
                    [1, 1, 1, 1, 1, 1, 1, 1]
                  else
                    [1, 1, 1, 1, 1, 1, 1, 2]
              else
                if b < 192 then
                  if b < 191 then
                    [2, 4, 1, 1, 2, 4, 1, 4]
                  else
                    [7, 1, 1, 1, 2, 4, 5, 1]
                else
                  if b < 193 then
                    [4, 7, 8, 1, 2, 3, 2, 4]
                  else
                    [5, 1, 1, 2, 4, 3, 5, 1]
            else
              if b < 198 then
                if b < 196 then
                  if b < 195 then
                    [4, 7, 5, 9, 1, 1, 1, 2]
                  else
                    [4, 5, 3, 5, 6, 1, 4, 7]
                else
                  if b < 197 then
                    [8, 5, 9, 10, 1, 1, 1, 1]
                  else
                    [1, 2, 4, 1, 4, 7, 1, 1]
              else
                if b < 200 then
                  if b < 199 then
                    [1, 19, 1, 4, 7, 1, 19, 7]
                  else
                    [12, 1, 1, 1, 1, 19, 20, 1]
                else
                  if b < 201 then
                    [4, 7, 8, 1, 19, 7, 12, 13]
                  else
                    [1, 1, 1, 2, 4, 5, 1, 4]
        else
          if b < 216 then
            if b < 209 then
              if b < 205 then
                if b < 203 then
                  [7, 8, 1, 1, 1, 19, 1, 19]
                else
                  if b < 204 then
                    [1, 4, 7, 5, 9, 1, 19, 7]
                  else
                    [12, 8, 14, 1, 1, 1, 1, 19]
              else
                if b < 207 then
                  if b < 206 then
                    [20, 1, 19, 20, 1, 4, 7, 8]
                  else
                    [5, 9, 10, 1, 19, 7, 12, 13]
                else
                  if b < 208 then
                    [8, 14, 15, 1, 1, 2, 1, 2]
                  else
                    [3, 1, 2, 1, 2, 2, 4, 1]
            else
              if b < 212 then
                if b < 210 then
                  [2, 3, 2, 4, 5, 1, 1, 1]
                else
                  if b < 211 then
                    [2, 1, 2, 2, 4, 1, 2, 3]
                  else
                    [1, 2, 2, 4, 3, 5, 1, 1]
              else
                if b < 214 then
                  if b < 213 then
                    [2, 2, 4, 1, 1, 2, 4, 1]
                  else
                    [4, 7, 1, 2, 3, 2, 4, 5]
                else
                  if b < 215 then
                    [1, 1, 2, 4, 3, 5, 1, 4]
                  else
                    [7, 5, 9, 1, 1, 1, 1, 1]
          else
            if b < 223 then
              if b < 219 then
                if b < 217 then
                  [1, 1, 2, 2, 4, 1, 1, 2]
                else
                  if b < 218 then
                    [4, 1, 4, 7, 1, 1, 2, 2]
                  else
                    [4, 3, 5, 1, 1, 2, 4, 1]
              else
                if b < 221 then
                  if b < 220 then
                    [4, 7, 1, 5, 8, 1, 1, 1]
                  else
                    [1, 1, 2, 4, 1, 4, 7, 1]
                else
                  if b < 222 then
                    [1, 1, 19, 1, 4, 7, 1, 19]
                  else
                    [7, 12, 1, 1, 1, 1, 2, 4]
            else
              if b < 227 then
                if b < 225 then
                  if b < 224 then
                    [3, 5, 1, 4, 7, 5, 9, 1]
                  else
                    [1, 1, 19, 1, 4, 7, 1, 5]
                else
                  if b < 226 then
                    [8, 1, 19, 7, 12, 19, 9, 14]
                  else
                    [1, 1, 1, 1, 2, 1, 2, 2]
              else
                if b < 229 then
                  if b < 228 then
                    [4, 1, 2, 3, 2, 4, 5, 1]
                  else
                    [2, 3, 1, 2, 2, 4, 3, 5]
                else
                  if b < 230 then
                    [1, 2, 3, 2, 4, 5, 3, 5]
                  else
                    [6, 1, 1, 2, 2, 4, 1, 1]
  else
    if b < 346 then
      if b < 288 then
        if b < 259 then
          if b < 245 then
            if b < 238 then
              if b < 234 then
                if b < 232 then
                  [2, 4, 1, 4, 7, 1, 1, 1]
                else
                  if b < 233 then
                    [2, 4, 5, 1, 4, 7, 8, 1]
                  else
                    [2, 3, 2, 4, 5, 1, 1, 2]
              else
                if b < 236 then
                  if b < 235 then
                    [4, 3, 5, 1, 4, 7, 5, 9]
                  else
                    [1, 1, 1, 2, 4, 5, 3, 5]
                else
                  if b < 237 then
                    [6, 1, 4, 7, 8, 5, 9, 10]
                  else
                    [1, 1, 1, 1, 1, 1, 1, 1]
            else
              if b < 241 then
                if b < 239 then
                  [1, 1, 2, 2, 4, 1, 1, 2]
                else
                  if b < 240 then
                    [4, 1, 4, 7, 1, 2, 3, 2]
                  else
                    [4, 5, 1, 1, 2, 4, 3, 5]
              else
                if b < 243 then
                  if b < 242 then
                    [1, 4, 7, 5, 9, 1, 1, 2]
                  else
                    [2, 4, 3, 5, 1, 1, 2, 4]
                else
                  if b < 244 then
                    [1, 4, 7, 1, 5, 8, 1, 2]
                  else
                    [3, 2, 4, 5, 3, 5, 6, 1]
          else
            if b < 252 then
              if b < 248 then
                if b < 246 then
                  [1, 2, 4, 3, 5, 1, 4, 7]
                else
                  if b < 247 then
                    [5, 9, 1, 5, 8, 6, 10, 1]
                  else
                    [1, 1, 1, 1, 2, 4, 1, 4]
              else
                if b < 250 then
                  if b < 249 then
                    [7, 1, 1, 1, 19, 1, 4, 7]
                  else
                    [1, 19, 7, 12, 1, 1, 1, 2]
                else
                  if b < 251 then
                    [4, 5, 1, 4, 7, 8, 1, 1]
                  else
                    [1, 19, 1, 19, 1, 4, 7, 5]
            else
              if b < 255 then
                if b < 253 then
                  [9, 1, 19, 7, 12, 8, 14, 1]
                else
                  if b < 254 then
                    [1, 1, 1, 2, 4, 3, 5, 1]
                  else
                    [4, 7, 5, 9, 1, 1, 1, 19]
              else
                if b < 257 then
                  if b < 256 then
                    [1, 4, 7, 1, 5, 8, 1, 19]
                  else
                    [7, 12, 19, 9, 14, 1, 1, 1]
                else
                  if b < 258 then
                    [2, 4, 5, 3, 5, 6, 1, 4]
                  else
                    [7, 8, 5, 9, 10, 1, 1, 1]
        else
          if b < 273 then
            if b < 266 then
              if b < 262 then
                if b < 260 then
                  [19, 1, 19, 1, 4, 7, 5, 9]
                else
                  if b < 261 then
                    [1, 5, 8, 6, 10, 1, 19, 7]
                  else
                    [12, 8, 14, 19, 9, 14, 10, 16]
              else
                if b < 264 then
                  if b < 263 then
                    [1, 1, 1, 1, 1, 1, 1, 1]
                  else
                    [1, 1, 1, 1, 1, 1, 1, 1]
                else
                  if b < 265 then
                    [2, 2, 4, 1, 1, 2, 4, 1]
                  else
                    [4, 7, 1, 1, 2, 4, 1, 4]
            else
              if b < 269 then
                if b < 267 then
                  [7, 1, 2, 3, 2, 4, 5, 1]
                else
                  if b < 268 then
                    [1, 2, 4, 3, 5, 1, 4, 7]
                  else
                    [5, 9, 1, 1, 1, 2, 4, 5]
              else
                if b < 271 then
                  if b < 270 then
                    [3, 5, 6, 1, 4, 7, 8, 5]
                  else
                    [9, 10, 1, 1, 2, 2, 4, 1]
                else
                  if b < 272 then
                    [1, 2, 4, 1, 4, 7, 1, 2]
                  else
                    [3, 2, 4, 5, 3, 5, 6, 1]
          else
            if b < 280 then
              if b < 276 then
                if b < 274 then
                  [1, 2, 4, 3, 5, 1, 4, 7]
                else
                  if b < 275 then
                    [5, 9, 1, 5, 8, 6, 10, 1]
                  else
                    [1, 1, 2, 4, 4, 3, 5, 6]
              else
                if b < 278 then
                  if b < 277 then
                    [1, 4, 7, 7, 5, 9, 10, 1]
                  else
                    [4, 7, 6, 10, 11, 1, 1, 1]
                else
                  if b < 279 then
                    [1, 1, 2, 4, 1, 4, 7, 1]
                  else
                    [1, 1, 19, 1, 4, 7, 1, 19]
            else
              if b < 284 then
                if b < 282 then
                  if b < 281 then
                    [7, 12, 1, 1, 1, 19, 1, 4]
                  else
                    [7, 1, 19, 7, 12, 1, 1, 1]
                else
                  if b < 283 then
                    [2, 4, 5, 1, 4, 7, 8, 1]
                  else
                    [1, 1, 19, 1, 19, 1, 4, 7]
              else
                if b < 286 then
                  if b < 285 then
                    [5, 9, 1, 19, 7, 12, 8, 14]
                  else
                    [1, 1, 1, 1, 19, 20, 1, 19]
                else
                  if b < 287 then
                    [20, 1, 4, 7, 8, 5, 9, 10]
                  else
                    [1, 19, 7, 12, 13, 8, 14, 15]
      else
        if b < 317 then
          if b < 302 then
            if b < 295 then
              if b < 291 then
                if b < 289 then
                  [1, 1, 1, 1, 2, 4, 1, 4]
                else
                  if b < 290 then
                    [7, 1, 1, 1, 19, 1, 4, 7]
                  else
                    [1, 19, 7, 12, 1, 1, 1, 2]
              else
                if b < 293 then
                  if b < 292 then
                    [4, 5, 3, 5, 6, 1, 4, 7]
                  else
                    [8, 5, 9, 10, 1, 1, 1, 19]
                else
                  if b < 294 then
                    [1, 19, 1, 4, 7, 5, 9, 1]
                  else
                    [5, 8, 6, 10, 1, 19, 7, 12]
            else
              if b < 298 then
                if b < 296 then
                  [8, 14, 19, 9, 14, 10, 16, 1]
                else
                  if b < 297 then
                    [1, 1, 1, 19, 19, 1, 19, 20]
                  else
                    [1, 4, 7, 7, 5, 9, 10, 1]
              else
                if b < 300 then
                  if b < 299 then
                    [4, 7, 6, 10, 11, 1, 19, 7]
                  else
                    [12, 12, 8, 14, 15, 19, 7, 12]
                else
                  if b < 301 then
                    [10, 16, 17, 1, 1, 2, 1, 2]
                  else
                    [3, 1, 1, 2, 1, 2, 1, 2]
          else
            if b < 309 then
              if b < 305 then
                if b < 303 then
                  [2, 4, 1, 2, 3, 1, 2, 2]
                else
                  if b < 304 then
                    [4, 3, 5, 1, 1, 1, 2, 1]
                  else
                    [2, 2, 4, 1, 1, 2, 2, 4]
              else
                if b < 307 then
                  if b < 306 then
                    [1, 1, 2, 4, 1, 4, 7, 1]
                  else
                    [1, 2, 2, 4, 3, 5, 1, 1]
                else
                  if b < 308 then
                    [2, 4, 1, 4, 7, 1, 5, 8]
                  else
                    [1, 1, 1, 1, 1, 1, 1, 2]
            else
              if b < 313 then
                if b < 311 then
                  if b < 310 then
                    [2, 4, 1, 1, 2, 4, 1, 4]
                  else
                    [7, 1, 1, 1, 1, 1, 2, 4]
                else
                  if b < 312 then
                    [1, 4, 7, 1, 1, 1, 19, 1]
                  else
                    [4, 7, 1, 19, 7, 12, 1, 1]
              else
                if b < 315 then
                  if b < 314 then
                    [1, 1, 1, 1, 2, 4, 1, 4]
                  else
                    [7, 1, 5, 8, 1, 1, 1, 19]
                else
                  if b < 316 then
                    [1, 4, 7, 1, 19, 7, 12, 1]
                  else
                    [20, 8, 13, 1, 1, 2, 1, 2]
        else
          if b < 331 then
            if b < 324 then
              if b < 320 then
                if b < 318 then
                  [3, 1, 2, 1, 2, 2, 4, 1]
                else
                  if b < 319 then
                    [2, 3, 2, 4, 5, 1, 2, 3]
                  else
                    [1, 2, 2, 4, 3, 5, 1, 2]
              else
                if b < 322 then
                  if b < 321 then
                    [3, 2, 4, 5, 3, 5, 6, 1]
                  else
                    [1, 1, 2, 1, 2, 2, 4, 1]
                else
                  if b < 323 then
                    [2, 3, 1, 2, 2, 4, 3, 5]
                  else
                    [1, 1, 2, 2, 4, 1, 1, 2]
            else
              if b < 327 then
                if b < 325 then
                  [4, 1, 4, 7, 1, 2, 3, 2]
                else
                  if b < 326 then
                    [4, 5, 1, 1, 2, 4, 3, 5]
                  else
                    [1, 4, 7, 5, 9, 1, 1, 2]
              else
                if b < 329 then
                  if b < 328 then
                    [2, 4, 3, 5, 1, 1, 2, 4]
                  else
                    [1, 4, 7, 1, 5, 8, 1, 2]
                else
                  if b < 330 then
                    [3, 2, 4, 5, 3, 5, 6, 1]
                  else
                    [1, 2, 4, 3, 5, 1, 4, 7]
          else
            if b < 338 then
              if b < 334 then
                if b < 332 then
                  [5, 9, 1, 5, 8, 6, 10, 1]
                else
                  if b < 333 then
                    [1, 1, 1, 1, 1, 1, 2, 2]
                  else
                    [4, 1, 1, 2, 4, 1, 4, 7]
              else
                if b < 336 then
                  if b < 335 then
                    [1, 1, 2, 2, 4, 3, 5, 1]
                  else
                    [1, 2, 4, 1, 4, 7, 1, 5]
                else
                  if b < 337 then
                    [8, 1, 1, 1, 1, 1, 2, 4]
                  else
                    [1, 4, 7, 1, 1, 1, 19, 1]
            else
              if b < 342 then
                if b < 340 then
                  if b < 339 then
                    [4, 7, 1, 19, 7, 12, 1, 1]
                  else
                    [1, 1, 2, 4, 3, 5, 1, 4]
                else
                  if b < 341 then
                    [7, 5, 9, 1, 1, 1, 19, 1]
                  else
                    [4, 7, 1, 5, 8, 1, 19, 7]
              else
                if b < 344 then
                  if b < 343 then
                    [12, 19, 9, 14, 1, 1, 1, 1]
                  else
                    [1, 1, 2, 4, 1, 4, 7, 1]
                else
                  if b < 345 then
                    [5, 8, 1, 1, 1, 19, 1, 4]
                  else
                    [7, 1, 19, 7, 12, 1, 20, 8]
    else
      if b < 404 then
        if b < 375 then
          if b < 360 then
            if b < 353 then
              if b < 349 then
                if b < 347 then
                  [13, 1, 1, 1, 1, 1, 2, 4]
                else
                  if b < 348 then
                    [3, 5, 1, 4, 7, 5, 9, 1]
                  else
                    [5, 8, 6, 10, 1, 1, 1, 19]
              else
                if b < 351 then
                  if b < 350 then
                    [1, 4, 7, 1, 5, 8, 1, 19]
                  else
                    [7, 12, 19, 9, 14, 1, 20, 8]
                else
                  if b < 352 then
                    [13, 20, 10, 15, 1, 1, 1, 1]
                  else
                    [2, 1, 2, 2, 4, 1, 2, 2]
            else
              if b < 356 then
                if b < 354 then
                  [4, 1, 2, 3, 1, 2, 2, 4]
                else
                  if b < 355 then
                    [3, 5, 1, 2, 3, 2, 4, 5]
                  else
                    [3, 5, 6, 1, 1, 2, 2, 4]
              else
                if b < 358 then
                  if b < 357 then
                    [1, 1, 2, 4, 1, 4, 7, 1]
                  else
                    [1, 2, 4, 1, 4, 7, 1, 2]
                else
                  if b < 359 then
                    [3, 2, 4, 5, 1, 1, 2, 4]
                  else
                    [3, 5, 1, 4, 7, 5, 9, 1]
          else
            if b < 367 then
              if b < 363 then
                if b < 361 then
                  [1, 1, 2, 4, 5, 3, 5, 6]
                else
                  if b < 362 then
                    [1, 4, 7, 8, 5, 9, 10, 1]
                  else
                    [1, 2, 2, 4, 1, 1, 2, 4]
              else
                if b < 365 then
                  if b < 364 then
                    [1, 4, 7, 1, 2, 3, 2, 4]
                  else
                    [5, 3, 5, 6, 1, 1, 2, 4]
                else
                  if b < 366 then
                    [3, 5, 1, 4, 7, 5, 9, 1]
                  else
                    [5, 8, 6, 10, 1, 1, 1, 2]
            else
              if b < 371 then
                if b < 369 then
                  if b < 368 then
                    [4, 4, 3, 5, 6, 1, 4, 7]
                  else
                    [7, 5, 9, 10, 1, 4, 7, 6]
                else
                  if b < 370 then
                    [10, 11, 1, 1, 1, 1, 1, 1]
                  else
                    [1, 1, 1, 1, 2, 2, 4, 1]
              else
                if b < 373 then
                  if b < 372 then
                    [1, 2, 4, 1, 4, 7, 1, 2]
                  else
                    [2, 4, 1, 1, 2, 4, 1, 4]
                else
                  if b < 374 then
                    [7, 1, 1, 2, 2, 4, 3, 5]
                  else
                    [1, 1, 2, 4, 1, 4, 7, 1]
        else
          if b < 389 then
            if b < 382 then
              if b < 378 then
                if b < 376 then
                  [5, 8, 1, 2, 3, 2, 4, 5]
                else
                  if b < 377 then
                    [3, 5, 6, 1, 1, 2, 4, 3]
                  else
                    [5, 1, 4, 7, 5, 9, 1, 5]
              else
                if b < 380 then
                  if b < 379 then
                    [8, 6, 10, 1, 1, 1, 1, 1]
                  else
                    [2, 4, 1, 4, 7, 1, 1, 1]
                else
                  if b < 381 then
                    [19, 1, 4, 7, 1, 19, 7, 12]
                  else
                    [1, 1, 2, 4, 1, 4, 7, 1]
            else
              if b < 385 then
                if b < 383 then
                  [1, 1, 19, 1, 4, 7, 1, 19]
                else
                  if b < 384 then
                    [7, 12, 1, 1, 1, 1, 2, 4]
                  else
                    [3, 5, 1, 4, 7, 5, 9, 1]
              else
                if b < 387 then
                  if b < 386 then
                    [1, 1, 19, 1, 4, 7, 1, 5]
                  else
                    [8, 1, 19, 7, 12, 19, 9, 14]
                else
                  if b < 388 then
                    [1, 1, 1, 2, 4, 5, 3, 5]
                  else
                    [6, 1, 4, 7, 8, 5, 9, 10]
          else
            if b < 396 then
              if b < 392 then
                if b < 390 then
                  [1, 1, 1, 19, 1, 19, 1, 4]
                else
                  if b < 391 then
                    [7, 5, 9, 1, 5, 8, 6, 10]
                  else
                    [1, 19, 7, 12, 8, 14, 19, 9]
              else
                if b < 394 then
                  if b < 393 then
                    [14, 10, 16, 1, 1, 1, 1, 1]
                  else
                    [2, 4, 1, 4, 7, 1, 1, 1]
                else
                  if b < 395 then
                    [19, 1, 4, 7, 1, 19, 7, 12]
                  else
                    [1, 1, 1, 1, 1, 2, 4, 3]
            else
              if b < 400 then
                if b < 398 then
                  if b < 397 then
                    [5, 1, 4, 7, 5, 9, 1, 5]
                  else
                    [8, 6, 10, 1, 1, 1, 19, 1]
                else
                  if b < 399 then
                    [4, 7, 1, 5, 8, 1, 19, 7]
                  else
                    [12, 19, 9, 14, 1, 20, 8, 13]
              else
                if b < 402 then
                  if b < 401 then
                    [20, 10, 15, 1, 1, 1, 2, 4]
                  else
                    [4, 3, 5, 6, 1, 4, 7, 7]
                else
                  if b < 403 then
                    [5, 9, 10, 1, 4, 7, 6, 10]
                  else
                    [11, 1, 1, 1, 19, 1, 19, 1]
      else
        if b < 433 then
          if b < 418 then
            if b < 411 then
              if b < 407 then
                if b < 405 then
                  [4, 7, 4, 7, 1, 5, 8, 6]
                else
                  if b < 406 then
                    [10, 1, 19, 7, 12, 7, 12, 19]
                  else
                    [9, 14, 10, 16, 1, 19, 7, 12]
              else
                if b < 409 then
                  if b < 408 then
                    [20, 10, 15, 11, 17, 1, 1, 1]
                  else
                    [1, 1, 1, 1, 1, 1, 1, 1]
                else
                  if b < 410 then
                    [1, 1, 1, 1, 1, 2, 2, 4]
                  else
                    [1, 1, 2, 4, 1, 4, 7, 1]
            else
              if b < 414 then
                if b < 412 then
                  [1, 2, 4, 1, 4, 7, 1, 2]
                else
                  if b < 413 then
                    [2, 4, 1, 1, 2, 4, 1, 4]
                  else
                    [7, 1, 1, 1, 2, 4, 4, 1]
              else
                if b < 416 then
                  if b < 415 then
                    [4, 7, 7, 1, 1, 2, 2, 4]
                  else
                    [1, 1, 2, 4, 1, 4, 7, 1]
                else
                  if b < 417 then
                    [2, 3, 2, 4, 5, 3, 5, 6]
                  else
                    [1, 1, 2, 4, 3, 5, 1, 4]
          else
            if b < 425 then
              if b < 421 then
                if b < 419 then
                  [7, 5, 9, 1, 5, 8, 6, 10]
                else
                  if b < 420 then
                    [1, 1, 1, 2, 4, 4, 3, 5]
                  else
                    [6, 1, 4, 7, 7, 5, 9, 10]
              else
                if b < 423 then
                  if b < 422 then
                    [1, 4, 7, 6, 10, 11, 1, 1]
                  else
                    [1, 1, 1, 2, 4, 1, 4, 7]
                else
                  if b < 424 then
                    [1, 1, 1, 19, 1, 4, 7, 1]
                  else
                    [19, 7, 12, 1, 1, 1, 19, 1]
            else
              if b < 429 then
                if b < 427 then
                  if b < 426 then
                    [4, 7, 1, 19, 7, 12, 1, 1]
                  else
                    [2, 4, 1, 4, 7, 1, 1, 1]
                else
                  if b < 428 then
                    [19, 1, 4, 7, 1, 19, 7, 12]
                  else
                    [1, 1, 1, 1, 19, 19, 1, 4]
              else
                if b < 431 then
                  if b < 430 then
                    [7, 7, 1, 19, 7, 12, 12, 1]
                  else
                    [1, 1, 1, 2, 4, 1, 4, 7]
                else
                  if b < 432 then
                    [1, 1, 1, 19, 1, 4, 7, 1]
                  else
                    [19, 7, 12, 1, 1, 1, 2, 4]
        else
          if b < 447 then
            if b < 440 then
              if b < 436 then
                if b < 434 then
                  [5, 3, 5, 6, 1, 4, 7, 8]
                else
                  if b < 435 then
                    [5, 9, 10, 1, 1, 1, 19, 1]
                  else
                    [19, 1, 4, 7, 5, 9, 1, 5]
              else
                if b < 438 then
                  if b < 437 then
                    [8, 6, 10, 1, 19, 7, 12, 8]
                  else
                    [14, 19, 9, 14, 10, 16, 1, 1]
                else
                  if b < 439 then
                    [1, 1, 19, 19, 1, 19, 20, 1]
                  else
                    [4, 7, 7, 5, 9, 10, 1, 4]
            else
              if b < 443 then
                if b < 441 then
                  [7, 6, 10, 11, 1, 19, 7, 12]
                else
                  if b < 442 then
                    [12, 8, 14, 15, 19, 7, 12, 10]
                  else
                    [16, 17, 1, 1, 1, 1, 1, 2]
              else
                if b < 445 then
                  if b < 444 then
                    [4, 1, 4, 7, 1, 1, 1, 19]
                  else
                    [1, 4, 7, 1, 19, 7, 12, 1]
                else
                  if b < 446 then
                    [1, 1, 1, 1, 2, 4, 1, 4]
                  else
                    [7, 1, 4, 7, 1, 1, 1, 19]
          else
            if b < 454 then
              if b < 450 then
                if b < 448 then
                  [1, 4, 7, 1, 19, 7, 12, 1]
                else
                  if b < 449 then
                    [19, 7, 12, 1, 1, 1, 2, 4]
                  else
                    [4, 3, 5, 6, 1, 4, 7, 7]
              else
                if b < 452 then
                  if b < 451 then
                    [5, 9, 10, 1, 4, 7, 6, 10]
                  else
                    [11, 1, 1, 1, 19, 1, 19, 1]
                else
                  if b < 453 then
                    [4, 7, 4, 7, 1, 5, 8, 6]
                  else
                    [10, 1, 19, 7, 12, 7, 12, 19]
            else
              if b < 458 then
                if b < 456 then
                  if b < 455 then
                    [9, 14, 10, 16, 1, 19, 7, 12]
                  else
                    [20, 10, 15, 11, 17, 1, 1, 1]
                else
                  if b < 457 then
                    [1, 19, 19, 1, 19, 20, 1, 4]
                  else
                    [7, 7, 4, 7, 21, 1, 4, 7]
              else
                if b < 460 then
                  if b < 459 then
                    [6, 10, 11, 1, 19, 7, 12, 12]
                  else
                    [7, 12, 22, 19, 7, 12, 10, 16]
                else
                  if b < 461 then
                    [17, 1, 19, 7, 12, 20, 21, 22]
                  else
                    [11, 17, 18]

def vectorClass (i : Fin 3691) : ℕ :=
  (vectorClassBlock (i.val / 8)).getD (i.val % 8) 0
def vectorValue (j : ℕ) : List ℕ :=
  (if j<11 then (if j<5 then (if j<2 then (if j<1 then [1, 46, 548, 3096, 12467, 41012, 116692, 296646, 688533, 1482310, 2995516, 5735542, 10482777] else [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) else (if j<3 then [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] else (if j<4 then [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91] else [1, 4, 9, 16, 25, 36, 49, 64, 81, 100, 121, 144, 169]))) else (if j<8 then (if j<6 then [1, 6, 18, 40, 75, 126, 196, 288, 405, 550, 726, 936, 1183] else (if j<7 then [1, 9, 36, 100, 225, 441, 784, 1296, 2025, 3025, 4356, 6084, 8281] else [1, 7, 20, 44, 83, 141, 222, 330, 469, 643, 856, 1112, 1415])) else (if j<9 then [1, 10, 37, 100, 224, 441, 790, 1317, 2075, 3124, 4531, 6370, 8722] else (if j<10 then [1, 11, 46, 132, 305, 611, 1106, 1856, 2937, 4435, 6446, 9076, 12441] else [1, 16, 88, 312, 858, 1994, 4109, 7736, 13575, 22516, 35662, 54352, 80184])))) else (if j<17 then (if j<14 then (if j<12 then [1, 22, 142, 582, 1833, 4828, 11160, 23346, 45137, 81874, 140890, 231958, 367785] else (if j<13 then [1, 11, 38, 96, 209, 409, 736, 1238, 1971, 2999, 4394, 6236, 8613] else [1, 15, 67, 204, 517, 1154, 2335, 4367, 7659, 12737, 20259, 31030, 46017])) else (if j<15 then [1, 17, 85, 285, 769, 1785, 3702, 7035, 12470, 20889, 33395, 51337, 76335] else (if j<16 then [1, 24, 157, 641, 2033, 5424, 12722, 26998, 52895, 97100, 168879, 280675, 448769] else [1, 27, 200, 886, 2939, 8041, 19138, 40972, 80709, 148663, 259116, 431234, 690079]))) else (if j<20 then (if j<18 then [1, 36, 307, 1545, 5808, 17898, 47602, 112964, 244793, 492612, 932253, 1675303, 2880606] else (if j<19 then [1, 46, 430, 2326, 9559, 32524, 95662, 250334, 595345, 1307778, 2687208, 5216776, 9645013] else [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2])) else (if j<21 then [1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] else (if j<22 then [1, 10, 32, 74, 144, 250, 400, 602, 864, 1194, 1600, 2090, 2672] else [1, 15, 59, 157, 352, 704, 1289, 2199, 3542, 5442, 8039, 11489, 15964])))))
def vectors (i : Fin 3691) : List ℕ := vectorValue (vectorClass i)
def v (k : Fin 13) (i : Fin 3691) : ℕ := (vectors i)[k.val]!
def accepted (_ : Fin 3691) : ℕ := 1
end A224258Table

namespace A224258Certificate
open A224258Proof A224258Table A224258Count

def tableIndex (n : ℕ) : Fin 3691 := ⟨n % 3691, Nat.mod_lt _ (by decide)⟩
def LocalCheck (i : Fin 3691) : Prop :=
  allCols.filterMap (step (state i)) = (succ i).map state
def NumericCheck (s : Fin 3691) : Prop :=
  v 0 s = 1 ∧ (∀ k : Fin 12, ((succ s).map (v k.castSucc)).sum = v k.succ s) ∧
  v 12 s + 36 * v 10 s + 126 * v 8 s + 84 * v 6 s + 9 * v 4 s =
      9 * v 11 s + 84 * v 9 s + 126 * v 7 s + 36 * v 5 s + v 3 s
instance (i : Fin 3691) : Decidable (LocalCheck i) := inferInstanceAs
  (Decidable (allCols.filterMap (step (state i)) = (succ i).map state))
instance (i : Fin 3691) : Decidable (NumericCheck i) := by unfold NumericCheck; infer_instance

def LocalBlock (b : ℕ) : Prop := ∀ j : Fin 32, LocalCheck (tableIndex (32 * b + j.val))
def NumericBlock (b : ℕ) : Prop := ∀ j : Fin 32, NumericCheck (tableIndex (32 * b + j.val))
instance (b : ℕ) : Decidable (LocalBlock b) := inferInstanceAs
  (Decidable (∀ j : Fin 32, LocalCheck (tableIndex (32 * b + j.val))))
instance (b : ℕ) : Decidable (NumericBlock b) := inferInstanceAs
  (Decidable (∀ j : Fin 32, NumericCheck (tableIndex (32 * b + j.val))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_0 : PLift (NumericBlock 0) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_1 : PLift (NumericBlock 1) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_2 : PLift (NumericBlock 2) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_3 : PLift (NumericBlock 3) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_4 : PLift (NumericBlock 4) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_5 : PLift (NumericBlock 5) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_6 : PLift (NumericBlock 6) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_7 : PLift (NumericBlock 7) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_8 : PLift (NumericBlock 8) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_9 : PLift (NumericBlock 9) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_10 : PLift (NumericBlock 10) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_11 : PLift (NumericBlock 11) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_12 : PLift (NumericBlock 12) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_13 : PLift (NumericBlock 13) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_14 : PLift (NumericBlock 14) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_15 : PLift (NumericBlock 15) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_16 : PLift (NumericBlock 16) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_17 : PLift (NumericBlock 17) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_18 : PLift (NumericBlock 18) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_19 : PLift (NumericBlock 19) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_20 : PLift (NumericBlock 20) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_21 : PLift (NumericBlock 21) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_22 : PLift (NumericBlock 22) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_23 : PLift (NumericBlock 23) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_24 : PLift (NumericBlock 24) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_25 : PLift (NumericBlock 25) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_26 : PLift (NumericBlock 26) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_27 : PLift (NumericBlock 27) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_28 : PLift (NumericBlock 28) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_29 : PLift (NumericBlock 29) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_30 : PLift (NumericBlock 30) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_31 : PLift (NumericBlock 31) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_32 : PLift (NumericBlock 32) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_33 : PLift (NumericBlock 33) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_34 : PLift (NumericBlock 34) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_35 : PLift (NumericBlock 35) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_36 : PLift (NumericBlock 36) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_37 : PLift (NumericBlock 37) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_38 : PLift (NumericBlock 38) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_39 : PLift (NumericBlock 39) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_40 : PLift (NumericBlock 40) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_41 : PLift (NumericBlock 41) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_42 : PLift (NumericBlock 42) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_43 : PLift (NumericBlock 43) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_44 : PLift (NumericBlock 44) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_45 : PLift (NumericBlock 45) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_46 : PLift (NumericBlock 46) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_47 : PLift (NumericBlock 47) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_48 : PLift (NumericBlock 48) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_49 : PLift (NumericBlock 49) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_50 : PLift (NumericBlock 50) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_51 : PLift (NumericBlock 51) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_52 : PLift (NumericBlock 52) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_53 : PLift (NumericBlock 53) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_54 : PLift (NumericBlock 54) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_55 : PLift (NumericBlock 55) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_56 : PLift (NumericBlock 56) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_57 : PLift (NumericBlock 57) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_58 : PLift (NumericBlock 58) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_59 : PLift (NumericBlock 59) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_60 : PLift (NumericBlock 60) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_61 : PLift (NumericBlock 61) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_62 : PLift (NumericBlock 62) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_63 : PLift (NumericBlock 63) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_64 : PLift (NumericBlock 64) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_65 : PLift (NumericBlock 65) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_66 : PLift (NumericBlock 66) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_67 : PLift (NumericBlock 67) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_68 : PLift (NumericBlock 68) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_69 : PLift (NumericBlock 69) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_70 : PLift (NumericBlock 70) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_71 : PLift (NumericBlock 71) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_72 : PLift (NumericBlock 72) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_73 : PLift (NumericBlock 73) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_74 : PLift (NumericBlock 74) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_75 : PLift (NumericBlock 75) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_76 : PLift (NumericBlock 76) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_77 : PLift (NumericBlock 77) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_78 : PLift (NumericBlock 78) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_79 : PLift (NumericBlock 79) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_80 : PLift (NumericBlock 80) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_81 : PLift (NumericBlock 81) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_82 : PLift (NumericBlock 82) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_83 : PLift (NumericBlock 83) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_84 : PLift (NumericBlock 84) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_85 : PLift (NumericBlock 85) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_86 : PLift (NumericBlock 86) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_87 : PLift (NumericBlock 87) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_88 : PLift (NumericBlock 88) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_89 : PLift (NumericBlock 89) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_90 : PLift (NumericBlock 90) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_91 : PLift (NumericBlock 91) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_92 : PLift (NumericBlock 92) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_93 : PLift (NumericBlock 93) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_94 : PLift (NumericBlock 94) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_95 : PLift (NumericBlock 95) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_96 : PLift (NumericBlock 96) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_97 : PLift (NumericBlock 97) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_98 : PLift (NumericBlock 98) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_99 : PLift (NumericBlock 99) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_100 : PLift (NumericBlock 100) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_101 : PLift (NumericBlock 101) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_102 : PLift (NumericBlock 102) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_103 : PLift (NumericBlock 103) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_104 : PLift (NumericBlock 104) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_105 : PLift (NumericBlock 105) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_106 : PLift (NumericBlock 106) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_107 : PLift (NumericBlock 107) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_108 : PLift (NumericBlock 108) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_109 : PLift (NumericBlock 109) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_110 : PLift (NumericBlock 110) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_111 : PLift (NumericBlock 111) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_112 : PLift (NumericBlock 112) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_113 : PLift (NumericBlock 113) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_114 : PLift (NumericBlock 114) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_115 : PLift (NumericBlock 115) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
theorem numeric_blocks : ∀ b : Fin 116, NumericBlock b.val := by
  intro b
  fin_cases b

  · exact numeric_blocks_0.down

  · exact numeric_blocks_1.down

  · exact numeric_blocks_2.down

  · exact numeric_blocks_3.down

  · exact numeric_blocks_4.down

  · exact numeric_blocks_5.down

  · exact numeric_blocks_6.down

  · exact numeric_blocks_7.down

  · exact numeric_blocks_8.down

  · exact numeric_blocks_9.down

  · exact numeric_blocks_10.down

  · exact numeric_blocks_11.down

  · exact numeric_blocks_12.down

  · exact numeric_blocks_13.down

  · exact numeric_blocks_14.down

  · exact numeric_blocks_15.down

  · exact numeric_blocks_16.down

  · exact numeric_blocks_17.down

  · exact numeric_blocks_18.down

  · exact numeric_blocks_19.down

  · exact numeric_blocks_20.down

  · exact numeric_blocks_21.down

  · exact numeric_blocks_22.down

  · exact numeric_blocks_23.down

  · exact numeric_blocks_24.down

  · exact numeric_blocks_25.down

  · exact numeric_blocks_26.down

  · exact numeric_blocks_27.down

  · exact numeric_blocks_28.down

  · exact numeric_blocks_29.down

  · exact numeric_blocks_30.down

  · exact numeric_blocks_31.down

  · exact numeric_blocks_32.down

  · exact numeric_blocks_33.down

  · exact numeric_blocks_34.down

  · exact numeric_blocks_35.down

  · exact numeric_blocks_36.down

  · exact numeric_blocks_37.down

  · exact numeric_blocks_38.down

  · exact numeric_blocks_39.down

  · exact numeric_blocks_40.down

  · exact numeric_blocks_41.down

  · exact numeric_blocks_42.down

  · exact numeric_blocks_43.down

  · exact numeric_blocks_44.down

  · exact numeric_blocks_45.down

  · exact numeric_blocks_46.down

  · exact numeric_blocks_47.down

  · exact numeric_blocks_48.down

  · exact numeric_blocks_49.down

  · exact numeric_blocks_50.down

  · exact numeric_blocks_51.down

  · exact numeric_blocks_52.down

  · exact numeric_blocks_53.down

  · exact numeric_blocks_54.down

  · exact numeric_blocks_55.down

  · exact numeric_blocks_56.down

  · exact numeric_blocks_57.down

  · exact numeric_blocks_58.down

  · exact numeric_blocks_59.down

  · exact numeric_blocks_60.down

  · exact numeric_blocks_61.down

  · exact numeric_blocks_62.down

  · exact numeric_blocks_63.down

  · exact numeric_blocks_64.down

  · exact numeric_blocks_65.down

  · exact numeric_blocks_66.down

  · exact numeric_blocks_67.down

  · exact numeric_blocks_68.down

  · exact numeric_blocks_69.down

  · exact numeric_blocks_70.down

  · exact numeric_blocks_71.down

  · exact numeric_blocks_72.down

  · exact numeric_blocks_73.down

  · exact numeric_blocks_74.down

  · exact numeric_blocks_75.down

  · exact numeric_blocks_76.down

  · exact numeric_blocks_77.down

  · exact numeric_blocks_78.down

  · exact numeric_blocks_79.down

  · exact numeric_blocks_80.down

  · exact numeric_blocks_81.down

  · exact numeric_blocks_82.down

  · exact numeric_blocks_83.down

  · exact numeric_blocks_84.down

  · exact numeric_blocks_85.down

  · exact numeric_blocks_86.down

  · exact numeric_blocks_87.down

  · exact numeric_blocks_88.down

  · exact numeric_blocks_89.down

  · exact numeric_blocks_90.down

  · exact numeric_blocks_91.down

  · exact numeric_blocks_92.down

  · exact numeric_blocks_93.down

  · exact numeric_blocks_94.down

  · exact numeric_blocks_95.down

  · exact numeric_blocks_96.down

  · exact numeric_blocks_97.down

  · exact numeric_blocks_98.down

  · exact numeric_blocks_99.down

  · exact numeric_blocks_100.down

  · exact numeric_blocks_101.down

  · exact numeric_blocks_102.down

  · exact numeric_blocks_103.down

  · exact numeric_blocks_104.down

  · exact numeric_blocks_105.down

  · exact numeric_blocks_106.down

  · exact numeric_blocks_107.down

  · exact numeric_blocks_108.down

  · exact numeric_blocks_109.down

  · exact numeric_blocks_110.down

  · exact numeric_blocks_111.down

  · exact numeric_blocks_112.down

  · exact numeric_blocks_113.down

  · exact numeric_blocks_114.down

  · exact numeric_blocks_115.down


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_0 : PLift (LocalBlock 0) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_1 : PLift (LocalBlock 1) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_2 : PLift (LocalBlock 2) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_3 : PLift (LocalBlock 3) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_4 : PLift (LocalBlock 4) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_5 : PLift (LocalBlock 5) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_6 : PLift (LocalBlock 6) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_7 : PLift (LocalBlock 7) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_8 : PLift (LocalBlock 8) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_9 : PLift (LocalBlock 9) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_10 : PLift (LocalBlock 10) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_11 : PLift (LocalBlock 11) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_12 : PLift (LocalBlock 12) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_13 : PLift (LocalBlock 13) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_14 : PLift (LocalBlock 14) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_15 : PLift (LocalBlock 15) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_16 : PLift (LocalBlock 16) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_17 : PLift (LocalBlock 17) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_18 : PLift (LocalBlock 18) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_19 : PLift (LocalBlock 19) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_20 : PLift (LocalBlock 20) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_21 : PLift (LocalBlock 21) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_22 : PLift (LocalBlock 22) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_23 : PLift (LocalBlock 23) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_24 : PLift (LocalBlock 24) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_25 : PLift (LocalBlock 25) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_26 : PLift (LocalBlock 26) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_27 : PLift (LocalBlock 27) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_28 : PLift (LocalBlock 28) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_29 : PLift (LocalBlock 29) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_30 : PLift (LocalBlock 30) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_31 : PLift (LocalBlock 31) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_32 : PLift (LocalBlock 32) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_33 : PLift (LocalBlock 33) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_34 : PLift (LocalBlock 34) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_35 : PLift (LocalBlock 35) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_36 : PLift (LocalBlock 36) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_37 : PLift (LocalBlock 37) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_38 : PLift (LocalBlock 38) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_39 : PLift (LocalBlock 39) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_40 : PLift (LocalBlock 40) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_41 : PLift (LocalBlock 41) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_42 : PLift (LocalBlock 42) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_43 : PLift (LocalBlock 43) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_44 : PLift (LocalBlock 44) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_45 : PLift (LocalBlock 45) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_46 : PLift (LocalBlock 46) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_47 : PLift (LocalBlock 47) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_48 : PLift (LocalBlock 48) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_49 : PLift (LocalBlock 49) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_50 : PLift (LocalBlock 50) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_51 : PLift (LocalBlock 51) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_52 : PLift (LocalBlock 52) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_53 : PLift (LocalBlock 53) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_54 : PLift (LocalBlock 54) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_55 : PLift (LocalBlock 55) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_56 : PLift (LocalBlock 56) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_57 : PLift (LocalBlock 57) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_58 : PLift (LocalBlock 58) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_59 : PLift (LocalBlock 59) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_60 : PLift (LocalBlock 60) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_61 : PLift (LocalBlock 61) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_62 : PLift (LocalBlock 62) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_63 : PLift (LocalBlock 63) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_64 : PLift (LocalBlock 64) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_65 : PLift (LocalBlock 65) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_66 : PLift (LocalBlock 66) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_67 : PLift (LocalBlock 67) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_68 : PLift (LocalBlock 68) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_69 : PLift (LocalBlock 69) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_70 : PLift (LocalBlock 70) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_71 : PLift (LocalBlock 71) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_72 : PLift (LocalBlock 72) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_73 : PLift (LocalBlock 73) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_74 : PLift (LocalBlock 74) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_75 : PLift (LocalBlock 75) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_76 : PLift (LocalBlock 76) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_77 : PLift (LocalBlock 77) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_78 : PLift (LocalBlock 78) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_79 : PLift (LocalBlock 79) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_80 : PLift (LocalBlock 80) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_81 : PLift (LocalBlock 81) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_82 : PLift (LocalBlock 82) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_83 : PLift (LocalBlock 83) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_84 : PLift (LocalBlock 84) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_85 : PLift (LocalBlock 85) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_86 : PLift (LocalBlock 86) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_87 : PLift (LocalBlock 87) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_88 : PLift (LocalBlock 88) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_89 : PLift (LocalBlock 89) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_90 : PLift (LocalBlock 90) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_91 : PLift (LocalBlock 91) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_92 : PLift (LocalBlock 92) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_93 : PLift (LocalBlock 93) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_94 : PLift (LocalBlock 94) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_95 : PLift (LocalBlock 95) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_96 : PLift (LocalBlock 96) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_97 : PLift (LocalBlock 97) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_98 : PLift (LocalBlock 98) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_99 : PLift (LocalBlock 99) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_100 : PLift (LocalBlock 100) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_101 : PLift (LocalBlock 101) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_102 : PLift (LocalBlock 102) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_103 : PLift (LocalBlock 103) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_104 : PLift (LocalBlock 104) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_105 : PLift (LocalBlock 105) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_106 : PLift (LocalBlock 106) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_107 : PLift (LocalBlock 107) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_108 : PLift (LocalBlock 108) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_109 : PLift (LocalBlock 109) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_110 : PLift (LocalBlock 110) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_111 : PLift (LocalBlock 111) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_112 : PLift (LocalBlock 112) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_113 : PLift (LocalBlock 113) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_114 : PLift (LocalBlock 114) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_115 : PLift (LocalBlock 115) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
theorem local_blocks : ∀ b : Fin 116, LocalBlock b.val := by
  intro b
  fin_cases b

  · exact local_blocks_0.down

  · exact local_blocks_1.down

  · exact local_blocks_2.down

  · exact local_blocks_3.down

  · exact local_blocks_4.down

  · exact local_blocks_5.down

  · exact local_blocks_6.down

  · exact local_blocks_7.down

  · exact local_blocks_8.down

  · exact local_blocks_9.down

  · exact local_blocks_10.down

  · exact local_blocks_11.down

  · exact local_blocks_12.down

  · exact local_blocks_13.down

  · exact local_blocks_14.down

  · exact local_blocks_15.down

  · exact local_blocks_16.down

  · exact local_blocks_17.down

  · exact local_blocks_18.down

  · exact local_blocks_19.down

  · exact local_blocks_20.down

  · exact local_blocks_21.down

  · exact local_blocks_22.down

  · exact local_blocks_23.down

  · exact local_blocks_24.down

  · exact local_blocks_25.down

  · exact local_blocks_26.down

  · exact local_blocks_27.down

  · exact local_blocks_28.down

  · exact local_blocks_29.down

  · exact local_blocks_30.down

  · exact local_blocks_31.down

  · exact local_blocks_32.down

  · exact local_blocks_33.down

  · exact local_blocks_34.down

  · exact local_blocks_35.down

  · exact local_blocks_36.down

  · exact local_blocks_37.down

  · exact local_blocks_38.down

  · exact local_blocks_39.down

  · exact local_blocks_40.down

  · exact local_blocks_41.down

  · exact local_blocks_42.down

  · exact local_blocks_43.down

  · exact local_blocks_44.down

  · exact local_blocks_45.down

  · exact local_blocks_46.down

  · exact local_blocks_47.down

  · exact local_blocks_48.down

  · exact local_blocks_49.down

  · exact local_blocks_50.down

  · exact local_blocks_51.down

  · exact local_blocks_52.down

  · exact local_blocks_53.down

  · exact local_blocks_54.down

  · exact local_blocks_55.down

  · exact local_blocks_56.down

  · exact local_blocks_57.down

  · exact local_blocks_58.down

  · exact local_blocks_59.down

  · exact local_blocks_60.down

  · exact local_blocks_61.down

  · exact local_blocks_62.down

  · exact local_blocks_63.down

  · exact local_blocks_64.down

  · exact local_blocks_65.down

  · exact local_blocks_66.down

  · exact local_blocks_67.down

  · exact local_blocks_68.down

  · exact local_blocks_69.down

  · exact local_blocks_70.down

  · exact local_blocks_71.down

  · exact local_blocks_72.down

  · exact local_blocks_73.down

  · exact local_blocks_74.down

  · exact local_blocks_75.down

  · exact local_blocks_76.down

  · exact local_blocks_77.down

  · exact local_blocks_78.down

  · exact local_blocks_79.down

  · exact local_blocks_80.down

  · exact local_blocks_81.down

  · exact local_blocks_82.down

  · exact local_blocks_83.down

  · exact local_blocks_84.down

  · exact local_blocks_85.down

  · exact local_blocks_86.down

  · exact local_blocks_87.down

  · exact local_blocks_88.down

  · exact local_blocks_89.down

  · exact local_blocks_90.down

  · exact local_blocks_91.down

  · exact local_blocks_92.down

  · exact local_blocks_93.down

  · exact local_blocks_94.down

  · exact local_blocks_95.down

  · exact local_blocks_96.down

  · exact local_blocks_97.down

  · exact local_blocks_98.down

  · exact local_blocks_99.down

  · exact local_blocks_100.down

  · exact local_blocks_101.down

  · exact local_blocks_102.down

  · exact local_blocks_103.down

  · exact local_blocks_104.down

  · exact local_blocks_105.down

  · exact local_blocks_106.down

  · exact local_blocks_107.down

  · exact local_blocks_108.down

  · exact local_blocks_109.down

  · exact local_blocks_110.down

  · exact local_blocks_111.down

  · exact local_blocks_112.down

  · exact local_blocks_113.down

  · exact local_blocks_114.down

  · exact local_blocks_115.down


theorem covered (P : Fin 3691 → Prop)
    (h : ∀ b : Fin 116, ∀ j : Fin 32, P (tableIndex (32 * b.val + j.val))) :
    ∀ i, P i := by
  intro i
  let b : Fin 116 := ⟨i.val / 32, by omega⟩
  let j : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have he : tableIndex (32 * b.val + j.val) = i := by
    apply Fin.ext
    simp only [tableIndex, b, j]
    omega
  simpa only [he] using h b j

theorem local_table (i : Fin 3691) :
    allCols.filterMap (step (state i)) = (succ i).map state :=
  covered LocalCheck local_blocks i

theorem numeric_table (i : Fin 3691) : NumericCheck i :=
  covered NumericCheck numeric_blocks i

theorem state_zero : state 0 = start := by decide +kernel

theorem paths_vectors (k : Fin 13) (i : Fin 3691) :
    paths succ accepted k.val i = v k i :=
  paths_eq_vectors succ accepted v (fun s => (numeric_table s).1)
    (fun k s => (numeric_table s).2.1 k) k i

theorem recurrence_base (s : Fin 3691) :
    paths succ accepted 12 s + 36 * paths succ accepted 10 s + 126 * paths succ accepted 8 s + 84 * paths succ accepted 6 s + 9 * paths succ accepted 4 s =
      9 * paths succ accepted 11 s + 84 * paths succ accepted 9 s + 126 * paths succ accepted 7 s + 36 * paths succ accepted 5 s + paths succ accepted 3 s := by
  have hv (n : Fin 13) := paths_vectors n s
  change paths succ accepted (12 : Fin 13).val s + 36 * paths succ accepted (10 : Fin 13).val s + 126 * paths succ accepted (8 : Fin 13).val s + 84 * paths succ accepted (6 : Fin 13).val s + 9 * paths succ accepted (4 : Fin 13).val s =
      9 * paths succ accepted (11 : Fin 13).val s + 84 * paths succ accepted (9 : Fin 13).val s + 126 * paths succ accepted (7 : Fin 13).val s + 36 * paths succ accepted (5 : Fin 13).val s + paths succ accepted (3 : Fin 13).val s
  simp only [hv]
  exact (numeric_table s).2.2
end A224258Certificate

namespace A224258Table
open A224258Count A224258Certificate

def indexedCount (n : ℕ) : ℕ := paths succ accepted n 0

theorem indexed_vector (k : Fin 13) : indexedCount k.val = v k 0 := paths_vectors k 0

theorem initial_1 : indexedCount 1 = 46 := by
  have h := indexed_vector (1 : Fin 13)
  have hv : v 1 0 = 46 := by decide +kernel
  exact h.trans hv

theorem initial_2 : indexedCount 2 = 548 := by
  have h := indexed_vector (2 : Fin 13)
  have hv : v 2 0 = 548 := by decide +kernel
  exact h.trans hv

theorem initial_3 : indexedCount 3 = 3096 := by
  have h := indexed_vector (3 : Fin 13)
  have hv : v 3 0 = 3096 := by decide +kernel
  exact h.trans hv

theorem initial_4 : indexedCount 4 = 12467 := by
  have h := indexed_vector (4 : Fin 13)
  have hv : v 4 0 = 12467 := by decide +kernel
  exact h.trans hv

theorem initial_5 : indexedCount 5 = 41012 := by
  have h := indexed_vector (5 : Fin 13)
  have hv : v 5 0 = 41012 := by decide +kernel
  exact h.trans hv

theorem initial_6 : indexedCount 6 = 116692 := by
  have h := indexed_vector (6 : Fin 13)
  have hv : v 6 0 = 116692 := by decide +kernel
  exact h.trans hv

theorem initial_7 : indexedCount 7 = 296646 := by
  have h := indexed_vector (7 : Fin 13)
  have hv : v 7 0 = 296646 := by decide +kernel
  exact h.trans hv

theorem initial_8 : indexedCount 8 = 688533 := by
  have h := indexed_vector (8 : Fin 13)
  have hv : v 8 0 = 688533 := by decide +kernel
  exact h.trans hv

theorem initial_9 : indexedCount 9 = 1482310 := by
  have h := indexed_vector (9 : Fin 13)
  have hv : v 9 0 = 1482310 := by decide +kernel
  exact h.trans hv

theorem initial_10 : indexedCount 10 = 2995516 := by
  have h := indexed_vector (10 : Fin 13)
  have hv : v 10 0 = 2995516 := by decide +kernel
  exact h.trans hv

theorem initial_11 : indexedCount 11 = 5735542 := by
  have h := indexed_vector (11 : Fin 13)
  have hv : v 11 0 = 5735542 := by decide +kernel
  exact h.trans hv

theorem initial_12 : indexedCount 12 = 10482777 := by
  have h := indexed_vector (12 : Fin 13)
  have hv : v 12 0 = 10482777 := by decide +kernel
  exact h.trans hv

theorem indexed_recurrence (n : ℕ) :
    indexedCount (n + 12) + 36 * indexedCount (n + 10) + 126 * indexedCount (n + 8) + 84 * indexedCount (n + 6) + 9 * indexedCount (n + 4) =
      9 * indexedCount (n + 11) + 84 * indexedCount (n + 9) + 126 * indexedCount (n + 7) + 36 * indexedCount (n + 5) + indexedCount (n + 3) :=
  paths_recurrence succ accepted recurrence_base n 0
end A224258Table

namespace A224258Formula
open PowerSeries

noncomputable def closed (n : ℕ) : ℚ :=
  41 / 4032 * n ^ 8 + 9 / 112 * n ^ 7 + 349 / 480 * n ^ 6 + 69 / 20 * n ^ 5 +
    1325 / 192 * n ^ 4 + 1571 / 48 * n ^ 3 + 87503 / 5040 * n ^ 2 - 21949 / 420 * n + 43

private theorem closed_recurrence (n : ℕ) :
    closed (n + 12) + 36 * closed (n + 10) + 126 * closed (n + 8) + 84 * closed (n + 6) + 9 * closed (n + 4) =
      9 * closed (n + 11) + 84 * closed (n + 9) + 126 * closed (n + 7) + 36 * closed (n + 5) + closed (n + 3) := by
  simp only [closed, Nat.cast_add, Nat.cast_ofNat]
  ring

theorem closed_formula (a : ℕ → ℕ)
    (h3 : a 3 = 3096) (h4 : a 4 = 12467) (h5 : a 5 = 41012)
    (h6 : a 6 = 116692) (h7 : a 7 = 296646) (h8 : a 8 = 688533)
    (h9 : a 9 = 1482310) (h10 : a 10 = 2995516) (h11 : a 11 = 5735542)
    (hs : ∀ n, a (n + 12) + 36 * a (n + 10) + 126 * a (n + 8) + 84 * a (n + 6) + 9 * a (n + 4) =
      9 * a (n + 11) + 84 * a (n + 9) + 126 * a (n + 7) + 36 * a (n + 5) + a (n + 3))
    (n : ℕ) (hn : 2 < n) : (a n : ℚ) = closed n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn11 : n ≤ 11
    · have hn3 : 3 ≤ n := by omega
      interval_cases n <;> norm_num [h3, h4, h5, h6, h7, h8, h9, h10, h11, closed]
    · let m := n - 12
      have heq : n = m + 12 := by dsimp [m]; omega
      have hi (k : ℕ) (hk3 : 3 ≤ k) (hk : k < 12) :
          (a (m + k) : ℚ) = closed (m + k) :=
        ih (m + k) (by dsimp [m]; omega) (by omega)
      have hq : (a (m + 12) : ℚ) + 36 * a (m + 10) + 126 * a (m + 8) + 84 * a (m + 6) + 9 * a (m + 4) =
          9 * a (m + 11) + 84 * a (m + 9) + 126 * a (m + 7) + 36 * a (m + 5) + a (m + 3) := by exact_mod_cast hs m
      rw [hi 10 (by decide) (by decide), hi 8 (by decide) (by decide), hi 6 (by decide) (by decide), hi 4 (by decide) (by decide), hi 11 (by decide) (by decide), hi 9 (by decide) (by decide), hi 7 (by decide) (by decide), hi 5 (by decide) (by decide), hi 3 (by decide) (by decide)] at hq
      rw [heq]
      linarith [closed_recurrence m]

theorem integer_recurrence (a : ℕ → ℕ)
    (hs : ∀ n, a (n + 12) + 36 * a (n + 10) + 126 * a (n + 8) + 84 * a (n + 6) + 9 * a (n + 4) =
      9 * a (n + 11) + 84 * a (n + 9) + 126 * a (n + 7) + 36 * a (n + 5) + a (n + 3))
    (n : ℕ) (hn : 11 < n) :
    (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) -
      126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) +
      36 * a (n - 7) - 9 * a (n - 8) + a (n - 9) := by
  have h := hs (n - 12)
  have heq (k : ℕ) (hk : k ≤ 12) : n - 12 + k = n - (12 - k) := by omega
  rw [heq 12 (by omega), heq 10 (by omega), heq 8 (by omega), heq 6 (by omega), heq 4 (by omega), heq 11 (by omega), heq 9 (by omega), heq 7 (by omega), heq 5 (by omega), heq 3 (by omega)] at h
  norm_num only [Nat.sub_self, Nat.sub_zero, Nat.reduceSub] at h
  have hz : (a n : ℤ) + 36 * a (n - 2) + 126 * a (n - 4) + 84 * a (n - 6) + 9 * a (n - 8) =
      9 * a (n - 1) + 84 * a (n - 3) + 126 * a (n - 5) + 36 * a (n - 7) + a (n - 9) := by exact_mod_cast h
  linarith

theorem generating_function (a : ℕ → ℕ)
    (h1 : a 1 = 46) (h2 : a 2 = 548) (h3 : a 3 = 3096)
    (h4 : a 4 = 12467) (h5 : a 5 = 41012) (h6 : a 6 = 116692)
    (h7 : a 7 = 296646) (h8 : a 8 = 688533) (h9 : a 9 = 1482310)
    (h10 : a 10 = 2995516) (h11 : a 11 = 5735542)
    (hs : ∀ n, a (n + 12) + 36 * a (n + 10) + 126 * a (n + 8) + 84 * a (n + 6) + 9 * a (n + 4) =
      9 * a (n + 11) + 84 * a (n + 9) + 126 * a (n + 7) + 36 * a (n + 5) + a (n + 3)) :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 9 =
      X * (46 + 134 * X - 180 * X ^ 2 + 467 * X ^ 3 + 29 * X ^ 4 - 416 * X ^ 5 +
        534 * X ^ 6 - 255 * X ^ 7 + 61 * X ^ 8 - 12 * X ^ 9 + 2 * X ^ 10) := by
  let g : PowerSeries ℚ := PowerSeries.mk fun n => if n = 0 then 0 else (a n : ℚ)
  change g * (1 - X) ^ 9 = _
  have hl : g * (1 - X) ^ 9 =
      g * X ^ 0 - 9 • (g * X ^ 1) + 36 • (g * X ^ 2) - 84 • (g * X ^ 3) +
      126 • (g * X ^ 4) - 126 • (g * X ^ 5) + 84 • (g * X ^ 6) -
      36 • (g * X ^ 7) + 9 • (g * X ^ 8) - g * X ^ 9 := by
    simp only [nsmul_eq_mul]
    ring
  have hr : ((X : PowerSeries ℚ) * (46 + 134 * X - 180 * X ^ 2 + 467 * X ^ 3 + 29 * X ^ 4 - 416 * X ^ 5 +
        534 * X ^ 6 - 255 * X ^ 7 + 61 * X ^ 8 - 12 * X ^ 9 + 2 * X ^ 10)) =
      46 • X ^ 1 + 134 • X ^ 2 - 180 • X ^ 3 + 467 • X ^ 4 + 29 • X ^ 5 -
        416 • X ^ 6 + 534 • X ^ 7 - 255 • X ^ 8 + 61 • X ^ 9 - 12 • X ^ 10 + 2 • X ^ 11 := by
    simp only [nsmul_eq_mul]
    ring
  rw [hl, hr]
  ext n
  simp only [map_sub, map_add, map_nsmul]
  by_cases hn : n ≤ 11
  · interval_cases n <;>
      norm_num [coeff_mul_X_pow', coeff_X_pow, coeff_X, g, coeff_mk,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  · have hc (k : ℕ) (hk : k < n) : coeff n (g * X ^ k) = (a (n - k) : ℚ) := by
      rw [coeff_mul_X_pow', if_pos (by omega)]
      simp only [g, coeff_mk, if_neg (by omega : n - k ≠ 0)]
    have hx (k : ℕ) (hk : k < n) : coeff n (X ^ k : PowerSeries ℚ) = 0 := by
      rw [coeff_X_pow, if_neg (by omega)]
    simp (disch := omega) only [hc, hx, nsmul_eq_mul, mul_zero, add_zero,
      sub_zero, Nat.sub_zero]
    norm_num only [Nat.cast_ofNat]
    have hrec := hs (n - 12)
    have heq (k : ℕ) (hk : k ≤ 12) : n - 12 + k = n - (12 - k) := by omega
    rw [heq 12 (by omega), heq 10 (by omega), heq 8 (by omega), heq 6 (by omega), heq 4 (by omega), heq 11 (by omega), heq 9 (by omega), heq 7 (by omega), heq 5 (by omega), heq 3 (by omega)] at hrec
    norm_num only [Nat.sub_self, Nat.sub_zero, Nat.reduceSub] at hrec
    have hq : (a n : ℚ) + 36 * a (n - 2) + 126 * a (n - 4) + 84 * a (n - 6) + 9 * a (n - 8) =
      9 * a (n - 1) + 84 * a (n - 3) + 126 * a (n - 5) + 36 * a (n - 7) + a (n - 9) := by exact_mod_cast hrec
    linarith

theorem of_recurrence (a : ℕ → ℕ)
    (h1 : a 1 = 46) (h2 : a 2 = 548) (h3 : a 3 = 3096)
    (h4 : a 4 = 12467) (h5 : a 5 = 41012) (h6 : a 6 = 116692)
    (h7 : a 7 = 296646) (h8 : a 8 = 688533) (h9 : a 9 = 1482310)
    (h10 : a 10 = 2995516) (h11 : a 11 = 5735542)
    (hs : ∀ n, a (n + 12) + 36 * a (n + 10) + 126 * a (n + 8) + 84 * a (n + 6) + 9 * a (n + 4) =
      9 * a (n + 11) + 84 * a (n + 9) + 126 * a (n + 7) + 36 * a (n + 5) + a (n + 3)) :
    (∀ n : ℕ, 2 < n → (a n : ℚ) = 41 / 4032 * n ^ 8 + 9 / 112 * n ^ 7 + 349 / 480 * n ^ 6 + 69 / 20 * n ^ 5 +
    1325 / 192 * n ^ 4 + 1571 / 48 * n ^ 3 + 87503 / 5040 * n ^ 2 - 21949 / 420 * n + 43) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 9 =
      X * (46 + 134 * X - 180 * X ^ 2 + 467 * X ^ 3 + 29 * X ^ 4 - 416 * X ^ 5 +
        534 * X ^ 6 - 255 * X ^ 7 + 61 * X ^ 8 - 12 * X ^ 9 + 2 * X ^ 10) ∧
    (∀ n : ℕ, 11 < n → (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) -
      126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) +
      36 * a (n - 7) - 9 * a (n - 8) + a (n - 9)) := by
  exact ⟨closed_formula a h3 h4 h5 h6 h7 h8 h9 h10 h11 hs,
    generating_function a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hs, integer_recurrence a hs⟩

end A224258Formula

namespace A224258Proof
open OMA.S_oeis_a224258 A224258Table A224258Certificate PowerSeries

theorem a_eq_indexed (n : ℕ) : a n = indexedCount n :=
  a_eq_paths run_correct state succ accepted 0 local_table (fun _ => rfl) state_zero n

theorem result :
    (∀ n : ℕ, 2 < n → (a n : ℚ) = 41 / 4032 * n ^ 8 + 9 / 112 * n ^ 7 + 349 / 480 * n ^ 6 + 69 / 20 * n ^ 5 +
    1325 / 192 * n ^ 4 + 1571 / 48 * n ^ 3 + 87503 / 5040 * n ^ 2 - 21949 / 420 * n + 43) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 9 =
      X * (46 + 134 * X - 180 * X ^ 2 + 467 * X ^ 3 + 29 * X ^ 4 - 416 * X ^ 5 +
        534 * X ^ 6 - 255 * X ^ 7 + 61 * X ^ 8 - 12 * X ^ 9 + 2 * X ^ 10) ∧
    (∀ n : ℕ, 11 < n → (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) -
      126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) +
      36 * a (n - 7) - 9 * a (n - 8) + a (n - 9)) := by
  have ha : a = indexedCount := funext a_eq_indexed
  rw [ha]
  exact A224258Formula.of_recurrence indexedCount initial_1 initial_2 initial_3
    initial_4 initial_5 initial_6 initial_7 initial_8 initial_9 initial_10 initial_11 indexed_recurrence

end A224258Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a224258.main := by
  exact A224258Proof.result
