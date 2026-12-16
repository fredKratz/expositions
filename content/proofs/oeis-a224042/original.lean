import OMAStatements.S_oeis_a224042
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.List.Pairwise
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
A224042: exact enumeration of six-row binary arrays with nondecreasing
rows and diagonals and unimodal antidiagonals.

A five-column history checks every new antidiagonal valley. An exact
matrix-to-column-list equivalence and a reversal bijection identify the
canonical finite-set cardinality with paths in a closed 4861-state table.
Kernel checks certify all transitions and thirteen count vectors. The seventh
finite difference vanishes from suffix length five, and linear induction
propagates it to all lengths. This proves the polynomial, generating
function, and recurrence in the existing statement without changing it.

Source: https://oeis.org/A224042
Array definition: R. H. Hardin (2013).
Generating-function and recurrence conjectures: Colin Barker (2018).
Canonical matrix statement: PR35321.
Generic counting infrastructure is adapted from our independent proofs
of A223840 (PR40005), A224040 (PR40465), and A224041 (PR41111).
-/

namespace A224042Proof
open OMA.S_oeis_a224042
abbrev Col := Fin 6 → Fin 2

def adjacent (u v : Col) : Prop :=
  (∀ i : Fin 6, u i ≤ v i) ∧ (∀ i : Fin 5, u i.castSucc ≤ v i.succ)
instance (u v : Col) : Decidable (adjacent u v) := inferInstanceAs
  (Decidable ((∀ i : Fin 6, u i ≤ v i) ∧ (∀ i : Fin 5, u i.castSucc ≤ v i.succ)))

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
  ∀ i1 i2 i3 : Fin 6, i1 < i2 → i2 < i3 → i3.val - i1.val < l.length →
    ¬ ((l.getD (i3.val - i2.val) zeroCol) i2 <
          (l.getD (i3.val - i1.val) zeroCol) i1 ∧
       (l.getD (i3.val - i2.val) zeroCol) i2 < (l.getD 0 zeroCol) i3)

def triples : List (Fin 6 × Fin 6 × Fin 6) :=
  [(0,1,2), (0,1,3), (0,1,4), (0,1,5), (0,2,3), (0,2,4), (0,2,5), (0,3,4), (0,3,5), (0,4,5), (1,2,3), (1,2,4), (1,2,5), (1,3,4), (1,3,5), (1,4,5), (2,3,4), (2,3,5), (2,4,5), (3,4,5)]

theorem mem_triples (i1 i2 i3 : Fin 6) :
    (i1,i2,i3) ∈ triples ↔ i1 < i2 ∧ i2 < i3 := by
  have h : ∀ i1 i2 i3 : Fin 6, (i1,i2,i3) ∈ triples ↔ i1 < i2 ∧ i2 < i3 := by
    decide +kernel
  exact h i1 i2 i3

def tripleOK (l : List Col) (t : Fin 6 × Fin 6 × Fin 6) : Prop :=
  t.2.2.val - t.1.val < l.length →
    ¬ ((l.getD (t.2.2.val - t.2.1.val) zeroCol) t.2.1 <
          (l.getD (t.2.2.val - t.1.val) zeroCol) t.1 ∧
       (l.getD (t.2.2.val - t.2.1.val) zeroCol) t.2.1 <
          (l.getD 0 zeroCol) t.2.2)
instance (l : List Col) (t : Fin 6 × Fin 6 × Fin 6) : Decidable (tripleOK l t) := by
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

def localOK (s : State) (c : Col) : Prop :=
  headOK s c ∧ valleyCheck (c :: s.history) = true
instance (s : State) (c : Col) : Decidable (localOK s c) := inferInstanceAs
  (Decidable (headOK s c ∧ valleyCheck (c :: s.history) = true))

def nextState (s : State) (c : Col) : State := ⟨(c :: s.history).take 5⟩
def step (s : State) (c : Col) : Option State :=
  if localOK s c then some (nextState s c) else none

def decode (c : Fin 64) (i : Fin 6) : Fin 2 :=
  ⟨c.val / 2 ^ i.val % 2, Nat.mod_lt _ (by decide)⟩
def allCols : List Col := List.ofFn decode
theorem decode_injective : Function.Injective decode := by decide +kernel
noncomputable def colEquiv : Fin 64 ≃ Col :=
  Equiv.ofBijective decode
    ((Fintype.bijective_iff_injective_and_card decode).mpr
      ⟨decode_injective, by simp⟩)
theorem sum_allCols (f : Col → ℕ) :
    (allCols.map f).sum = ∑ c : Col, f c := by
  rw [allCols, List.map_ofFn, List.sum_ofFn]
  exact colEquiv.sum_comp f

def successors (s : State) : List State := allCols.filterMap (step s)
end A224042Proof

namespace A224042Proof
open OMA.S_oeis_a224042

def arrayOf (l : List Col) : Fin 6 → Fin l.length → Fin 2 := fun i j => l.get j i

def GoodList (l : List Col) : Prop := Good (arrayOf l)

def Spec (l : List Col) : Prop :=
  l.IsChain adjacent ∧
  ∀ i₁ i₂ i₃ : Fin 6, ∀ j₁ j₂ j₃ : ℕ,
    j₁ < l.length → j₂ < l.length → j₃ < l.length →
    i₁ < i₂ → i₂ < i₃ →
    i₁.val + j₁ = i₂.val + j₂ → i₂.val + j₂ = i₃.val + j₃ →
    ¬ ((l.getD j₂ zeroCol) i₂ < (l.getD j₁ zeroCol) i₁ ∧
      (l.getD j₂ zeroCol) i₂ < (l.getD j₃ zeroCol) i₃)

end A224042Proof

namespace A224042Proof
open OMA.S_oeis_a224042

theorem goodList_iff_spec (l : List Col) : GoodList l ↔ Spec l := by
  constructor
  · intro h
    rcases h with ⟨hr, hd, hv⟩
    refine ⟨List.isChain_iff_getElem.mpr ?_, ?_⟩
    · intro j hj
      constructor
      · intro i
        exact hr i ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl
      · intro i
        exact hd i.castSucc i.succ ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl rfl
    · intro i₁ i₂ i₃ j₁ j₂ j₃ hj₁ hj₂ hj₃ hi₁ hi₂ he₁ he₂
      rw [List.getD_eq_getElem l zeroCol hj₁,
        List.getD_eq_getElem l zeroCol hj₂, List.getD_eq_getElem l zeroCol hj₃]
      exact hv i₁ i₂ i₃ ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ ⟨j₃, hj₃⟩ hi₁ hi₂ he₁ he₂
  · rintro ⟨hc, hv⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j j' he
      rcases j with ⟨j, hj⟩
      rcases j' with ⟨j', hj'⟩
      change j' = j + 1 at he
      subst j'
      exact ((List.isChain_iff_getElem.mp hc) j hj').1 i
    · intro i i' j j' hi hj
      rcases i with ⟨i, hi₀⟩
      rcases i' with ⟨i', hi'⟩
      rcases j with ⟨j, hj₀⟩
      rcases j' with ⟨j', hj'⟩
      change i' = i + 1 at hi
      change j' = j + 1 at hj
      subst i'
      subst j'
      exact ((List.isChain_iff_getElem.mp hc) j hj').2 ⟨i, by omega⟩
    · intro i₁ i₂ i₃ j₁ j₂ j₃ hi₁ hi₂ he₁ he₂
      have h := hv i₁ i₂ i₃ j₁.val j₂.val j₃.val j₁.isLt j₂.isLt j₃.isLt
        hi₁ hi₂ he₁ he₂
      rw [List.getD_eq_getElem l zeroCol j₁.isLt,
        List.getD_eq_getElem l zeroCol j₂.isLt, List.getD_eq_getElem l zeroCol j₃.isLt] at h
      exact h

theorem goodList_ofFn {n : ℕ} (w : Fin n → Col) :
    GoodList (List.ofFn w) ↔ Good (fun i j => w j i) := by
  constructor
  · rintro ⟨hr, hd, hv⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j j' h
      simpa [arrayOf, List.get_eq_getElem] using
        hr i ⟨j.val, by rw [List.length_ofFn]; exact j.isLt⟩ ⟨j'.val, by rw [List.length_ofFn]; exact j'.isLt⟩ h
    · intro i i' j j' hi hj
      simpa [arrayOf, List.get_eq_getElem] using
        hd i i' ⟨j.val, by rw [List.length_ofFn]; exact j.isLt⟩ ⟨j'.val, by rw [List.length_ofFn]; exact j'.isLt⟩ hi hj
    · intro i₁ i₂ i₃ j₁ j₂ j₃ hi₁ hi₂ he₁ he₂
      simpa [arrayOf, List.get_eq_getElem] using
        hv i₁ i₂ i₃ ⟨j₁.val, by rw [List.length_ofFn]; exact j₁.isLt⟩
          ⟨j₂.val, by rw [List.length_ofFn]; exact j₂.isLt⟩ ⟨j₃.val, by rw [List.length_ofFn]; exact j₃.isLt⟩ hi₁ hi₂ he₁ he₂
  · rintro ⟨hr, hd, hv⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j j' h
      simpa [arrayOf, List.get_eq_getElem] using
        hr i ⟨j.val, by simpa using j.isLt⟩ ⟨j'.val, by simpa using j'.isLt⟩ h
    · intro i i' j j' hi hj
      simpa [arrayOf, List.get_eq_getElem] using
        hd i i' ⟨j.val, by simpa using j.isLt⟩ ⟨j'.val, by simpa using j'.isLt⟩ hi hj
    · intro i₁ i₂ i₃ j₁ j₂ j₃ hi₁ hi₂ he₁ he₂
      simpa [arrayOf, List.get_eq_getElem] using
        hv i₁ i₂ i₃ ⟨j₁.val, by simpa using j₁.isLt⟩
          ⟨j₂.val, by simpa using j₂.isLt⟩ ⟨j₃.val, by simpa using j₃.isLt⟩ hi₁ hi₂ he₁ he₂

theorem a_eq_card_words (n : ℕ) :
    a n = Nat.card {w : Fin n → Col // GoodList (List.ofFn w)} := by
  classical
  let e : (Fin 6 → Fin n → Fin 2) ≃ (Fin n → Col) := {
    toFun := fun x j i => x i j
    invFun := fun w i j => w j i
    left_inv := by intro x; rfl
    right_inv := by intro w; rfl }
  calc
    a n = Nat.card {x : Fin 6 → Fin n → Fin 2 // Good x} := by
      simp [a, Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ = _ := Nat.card_congr (e.subtypeEquiv (by
      intro x
      exact (goodList_ofFn (e x)).symm))

end A224042Proof

namespace A224042Proof
open OMA.S_oeis_a224042

theorem spec_nil : Spec [] := by
  simp [Spec]

theorem spec_tail {c : Col} {l : List Col} (h : Spec (c :: l)) : Spec l := by
  refine ⟨h.1.tail, ?_⟩
  intro i₁ i₂ i₃ j₁ j₂ j₃ h₁ h₂ h₃ hi₁ hi₂ he₁ he₂
  have hh := h.2 i₁ i₂ i₃ (j₁ + 1) (j₂ + 1) (j₃ + 1)
    (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)
    hi₁ hi₂ (by omega) (by omega)
  simpa only [List.getD_cons_succ] using hh

theorem spec_cons_iff (c : Col) (l : List Col) :
    Spec (c :: l) ↔
      (∀ d ∈ l.head?, adjacent c d) ∧ valleyOK (c :: l) ∧ Spec l := by
  constructor
  · intro h
    refine ⟨(List.isChain_cons.mp h.1).1, ?_, spec_tail h⟩
    intro i₁ i₂ i₃ hi₁ hi₂ hj
    exact h.2 i₁ i₂ i₃ (i₃.val - i₁.val) (i₃.val - i₂.val) 0
      hj (by omega) (by simp) hi₁ hi₂ (by omega) (by omega)
  · rintro ⟨hc, hv, hl⟩
    refine ⟨List.isChain_cons.mpr ⟨hc, hl.1⟩, ?_⟩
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
                have hh := hl.2 i₁ i₂ i₃ j₁ j₂ j₃
                  (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)
                  hi₁ hi₂ (by omega) (by omega)
                simpa only [List.getD_cons_succ] using hh

theorem getD_take_of_lt {A : Type*} (l : List A) (k j : ℕ) (a : A)
    (hj : j < k) : (l.take k).getD j a = l.getD j a := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]

theorem valleyOK_take (l : List Col) : valleyOK (l.take 6) ↔ valleyOK l := by
  constructor
  · intro h i₁ i₂ i₃ hi₁ hi₂ hj
    have hb : i₃.val - i₁.val < 6 := by omega
    have hm : i₃.val - i₂.val < 6 := by omega
    have hh := h i₁ i₂ i₃ hi₁ hi₂ (by simpa only [List.length_take, Nat.lt_min] using And.intro hb hj)
    simpa only [getD_take_of_lt l 6 _ zeroCol hb,
      getD_take_of_lt l 6 _ zeroCol hm, getD_take_of_lt l 6 0 zeroCol (by decide)] using hh
  · intro h i₁ i₂ i₃ hi₁ hi₂ hj
    have hb : i₃.val - i₁.val < 6 := by omega
    have hm : i₃.val - i₂.val < 6 := by omega
    have hj' : i₃.val - i₁.val < l.length := by
      simp only [List.length_take, Nat.lt_min] at hj
      exact hj.2
    have hh := h i₁ i₂ i₃ hi₁ hi₂ hj'
    simpa only [getD_take_of_lt l 6 _ zeroCol hb,
      getD_take_of_lt l 6 _ zeroCol hm, getD_take_of_lt l 6 0 zeroCol (by decide)] using hh

theorem valleyOK_cons_take (c : Col) (l : List Col) :
    valleyOK (c :: l.take 5) ↔ valleyOK (c :: l) := by
  simpa only [List.take_succ_cons] using valleyOK_take (c :: l)

end A224042Proof

namespace A224042Proof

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

end A224042Proof

namespace A224042Proof

theorem run_tracks {l : List Col} {s : State} (h : run l = some s) :
    s.history = l.take 5 := by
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
    (ht : s.history = l.take 5) (c : Col) :
    localOK s c ↔ (∀ d ∈ l.head?, adjacent c d) ∧ valleyOK (c :: l) := by
  simp only [localOK, ht, valleyCheck_iff, valleyOK_cons_take]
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

end A224042Proof

namespace A224042Count
variable {S : Type*}
def paths (succ : S → List S) (accepted : S → ℕ) : ℕ → S → ℕ
  | 0, s => accepted s
  | n + 1, s => ((succ s).map (paths succ accepted n)).sum

lemma sum_balance (L : List S) (f : Fin 13 → S → ℕ)
    (h : ∀ s, f 12 s + 21 * f 10 s + 35 * f 8 s + 7 * f 6 s =
      7 * f 11 s + 35 * f 9 s + 21 * f 7 s + f 5 s) :
    (L.map (f 12)).sum + 21 * (L.map (f 10)).sum + 35 * (L.map (f 8)).sum + 7 * (L.map (f 6)).sum =
      7 * (L.map (f 11)).sum + 35 * (L.map (f 9)).sum + 21 * (L.map (f 7)).sum + (L.map (f 5)).sum := by
  induction L with
  | nil => simp
  | cons s L ih =>
    simp only [List.map_cons, List.sum_cons]
    have hs := h s
    omega

theorem paths_recurrence (succ : S → List S) (accepted : S → ℕ)
    (hbase : ∀ s, paths succ accepted 12 s + 21 * paths succ accepted 10 s + 35 * paths succ accepted 8 s + 7 * paths succ accepted 6 s =
      7 * paths succ accepted 11 s + 35 * paths succ accepted 9 s + 21 * paths succ accepted 7 s + paths succ accepted 5 s) :
    ∀ n s, paths succ accepted (n + 12) s + 21 * paths succ accepted (n + 10) s + 35 * paths succ accepted (n + 8) s + 7 * paths succ accepted (n + 6) s =
      7 * paths succ accepted (n + 11) s + 35 * paths succ accepted (n + 9) s + 21 * paths succ accepted (n + 7) s + paths succ accepted (n + 5) s := by
  intro n
  induction n with
  | zero => simpa using hbase
  | succ n ih =>
    intro s
    change ((succ s).map (paths succ accepted (n + 12))).sum + 21 * ((succ s).map (paths succ accepted (n + 10))).sum + 35 * ((succ s).map (paths succ accepted (n + 8))).sum + 7 * ((succ s).map (paths succ accepted (n + 6))).sum =
      7 * ((succ s).map (paths succ accepted (n + 11))).sum + 35 * ((succ s).map (paths succ accepted (n + 9))).sum + 21 * ((succ s).map (paths succ accepted (n + 7))).sum + ((succ s).map (paths succ accepted (n + 5))).sum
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
end A224042Count

namespace A224042Proof
open OMA.S_oeis_a224042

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
    ∀ n i, suffixCount (state i) n = A224042Count.paths succ accepted n i := by
  intro n
  induction n with
  | zero => intro i; exact (suffixCount_zero _).trans (haccept i)
  | succ n ih =>
    intro i
    rw [suffixCount_succ, ← sum_allCols, ← sum_filterMap, hstep, List.map_map]
    change ((succ i).map (fun j => suffixCount (state j) n)).sum = _
    rw [show (fun j => suffixCount (state j) n) =
      A224042Count.paths succ accepted n from funext ih]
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
    a n = A224042Count.paths succ accepted n initial := by
  rw [a_eq_suffix hcorrect, ← hstart]
  exact suffixCount_eq_paths state succ accepted hstep haccept n initial

end A224042Proof

namespace A224042Table
open A224042Proof
set_option maxHeartbeats 0 in
def codes (i : Fin 4861) : List ℕ :=
  let j := i.val
  (if j<2430 then (if j<1215 then (if j<607 then (if j<303 then (if j<151 then (if j<75 then (if j<37 then (if j<18 then (if j<9 then (if j<4 then (if j<2 then (if j<1 then [] else [0]) else (if j<3 then [1] else [2])) else (if j<6 then (if j<5 then [3] else [4]) else (if j<7 then [5] else (if j<8 then [6] else [7])))) else (if j<13 then (if j<11 then (if j<10 then [8] else [9]) else (if j<12 then [10] else [11])) else (if j<15 then (if j<14 then [12] else [13]) else (if j<16 then [14] else (if j<17 then [15] else [16]))))) else (if j<27 then (if j<22 then (if j<20 then (if j<19 then [17] else [18]) else (if j<21 then [19] else [20])) else (if j<24 then (if j<23 then [21] else [22]) else (if j<25 then [23] else (if j<26 then [24] else [25])))) else (if j<32 then (if j<29 then (if j<28 then [26] else [27]) else (if j<30 then [28] else (if j<31 then [29] else [30]))) else (if j<34 then (if j<33 then [31] else [32]) else (if j<35 then [33] else (if j<36 then [34] else [35])))))) else (if j<56 then (if j<46 then (if j<41 then (if j<39 then (if j<38 then [36] else [37]) else (if j<40 then [38] else [39])) else (if j<43 then (if j<42 then [40] else [41]) else (if j<44 then [42] else (if j<45 then [43] else [44])))) else (if j<51 then (if j<48 then (if j<47 then [45] else [46]) else (if j<49 then [47] else (if j<50 then [48] else [49]))) else (if j<53 then (if j<52 then [50] else [51]) else (if j<54 then [52] else (if j<55 then [53] else [54]))))) else (if j<65 then (if j<60 then (if j<58 then (if j<57 then [55] else [56]) else (if j<59 then [57] else [58])) else (if j<62 then (if j<61 then [59] else [60]) else (if j<63 then [61] else (if j<64 then [62] else [63])))) else (if j<70 then (if j<67 then (if j<66 then [0, 0] else [0, 1]) else (if j<68 then [0, 2] else (if j<69 then [0, 3] else [1, 3]))) else (if j<72 then (if j<71 then [0, 4] else [0, 5]) else (if j<73 then [0, 6] else (if j<74 then [2, 6] else [0, 7]))))))) else (if j<113 then (if j<94 then (if j<84 then (if j<79 then (if j<77 then (if j<76 then [1, 7] else [2, 7]) else (if j<78 then [3, 7] else [0, 8])) else (if j<81 then (if j<80 then [0, 9] else [0, 10]) else (if j<82 then [0, 11] else (if j<83 then [1, 11] else [0, 12])))) else (if j<89 then (if j<86 then (if j<85 then [4, 12] else [0, 13]) else (if j<87 then [4, 13] else (if j<88 then [0, 14] else [2, 14]))) else (if j<91 then (if j<90 then [4, 14] else [6, 14]) else (if j<92 then [0, 15] else (if j<93 then [1, 15] else [2, 15]))))) else (if j<103 then (if j<98 then (if j<96 then (if j<95 then [3, 15] else [4, 15]) else (if j<97 then [5, 15] else [6, 15])) else (if j<100 then (if j<99 then [7, 15] else [0, 16]) else (if j<101 then [0, 17] else (if j<102 then [0, 18] else [0, 19])))) else (if j<108 then (if j<105 then (if j<104 then [1, 19] else [0, 20]) else (if j<106 then [0, 21] else (if j<107 then [0, 22] else [2, 22]))) else (if j<110 then (if j<109 then [0, 23] else [1, 23]) else (if j<111 then [2, 23] else (if j<112 then [3, 23] else [0, 24])))))) else (if j<132 then (if j<122 then (if j<117 then (if j<115 then (if j<114 then [8, 24] else [0, 25]) else (if j<116 then [8, 25] else [0, 26])) else (if j<119 then (if j<118 then [8, 26] else [0, 27]) else (if j<120 then [1, 27] else (if j<121 then [8, 27] else [9, 27])))) else (if j<127 then (if j<124 then (if j<123 then [0, 28] else [4, 28]) else (if j<125 then [8, 28] else (if j<126 then [12, 28] else [0, 29]))) else (if j<129 then (if j<128 then [4, 29] else [8, 29]) else (if j<130 then [12, 29] else (if j<131 then [0, 30] else [2, 30]))))) else (if j<141 then (if j<136 then (if j<134 then (if j<133 then [4, 30] else [6, 30]) else (if j<135 then [8, 30] else [10, 30])) else (if j<138 then (if j<137 then [12, 30] else [14, 30]) else (if j<139 then [0, 31] else (if j<140 then [1, 31] else [2, 31])))) else (if j<146 then (if j<143 then (if j<142 then [3, 31] else [4, 31]) else (if j<144 then [5, 31] else (if j<145 then [6, 31] else [7, 31]))) else (if j<148 then (if j<147 then [8, 31] else [9, 31]) else (if j<149 then [10, 31] else (if j<150 then [11, 31] else [12, 31])))))))) else (if j<227 then (if j<189 then (if j<170 then (if j<160 then (if j<155 then (if j<153 then (if j<152 then [13, 31] else [14, 31]) else (if j<154 then [15, 31] else [0, 32])) else (if j<157 then (if j<156 then [32, 32] else [0, 33]) else (if j<158 then [32, 33] else (if j<159 then [0, 34] else [32, 34])))) else (if j<165 then (if j<162 then (if j<161 then [0, 35] else [1, 35]) else (if j<163 then [32, 35] else (if j<164 then [33, 35] else [0, 36]))) else (if j<167 then (if j<166 then [32, 36] else [0, 37]) else (if j<168 then [32, 37] else (if j<169 then [0, 38] else [2, 38]))))) else (if j<179 then (if j<174 then (if j<172 then (if j<171 then [32, 38] else [34, 38]) else (if j<173 then [0, 39] else [1, 39])) else (if j<176 then (if j<175 then [2, 39] else [3, 39]) else (if j<177 then [32, 39] else (if j<178 then [33, 39] else [34, 39])))) else (if j<184 then (if j<181 then (if j<180 then [35, 39] else [0, 40]) else (if j<182 then [32, 40] else (if j<183 then [0, 41] else [32, 41]))) else (if j<186 then (if j<185 then [0, 42] else [32, 42]) else (if j<187 then [0, 43] else (if j<188 then [1, 43] else [32, 43])))))) else (if j<208 then (if j<198 then (if j<193 then (if j<191 then (if j<190 then [33, 43] else [0, 44]) else (if j<192 then [4, 44] else [32, 44])) else (if j<195 then (if j<194 then [36, 44] else [0, 45]) else (if j<196 then [4, 45] else (if j<197 then [32, 45] else [36, 45])))) else (if j<203 then (if j<200 then (if j<199 then [0, 46] else [2, 46]) else (if j<201 then [4, 46] else (if j<202 then [6, 46] else [32, 46]))) else (if j<205 then (if j<204 then [34, 46] else [36, 46]) else (if j<206 then [38, 46] else (if j<207 then [0, 47] else [1, 47]))))) else (if j<217 then (if j<212 then (if j<210 then (if j<209 then [2, 47] else [3, 47]) else (if j<211 then [4, 47] else [5, 47])) else (if j<214 then (if j<213 then [6, 47] else [7, 47]) else (if j<215 then [32, 47] else (if j<216 then [33, 47] else [34, 47])))) else (if j<222 then (if j<219 then (if j<218 then [35, 47] else [36, 47]) else (if j<220 then [37, 47] else (if j<221 then [38, 47] else [39, 47]))) else (if j<224 then (if j<223 then [0, 48] else [16, 48]) else (if j<225 then [32, 48] else (if j<226 then [48, 48] else [0, 49]))))))) else (if j<265 then (if j<246 then (if j<236 then (if j<231 then (if j<229 then (if j<228 then [16, 49] else [32, 49]) else (if j<230 then [48, 49] else [0, 50])) else (if j<233 then (if j<232 then [16, 50] else [32, 50]) else (if j<234 then [48, 50] else (if j<235 then [0, 51] else [1, 51])))) else (if j<241 then (if j<238 then (if j<237 then [16, 51] else [17, 51]) else (if j<239 then [32, 51] else (if j<240 then [33, 51] else [48, 51]))) else (if j<243 then (if j<242 then [49, 51] else [0, 52]) else (if j<244 then [16, 52] else (if j<245 then [32, 52] else [48, 52]))))) else (if j<255 then (if j<250 then (if j<248 then (if j<247 then [0, 53] else [16, 53]) else (if j<249 then [32, 53] else [48, 53])) else (if j<252 then (if j<251 then [0, 54] else [2, 54]) else (if j<253 then [16, 54] else (if j<254 then [18, 54] else [32, 54])))) else (if j<260 then (if j<257 then (if j<256 then [34, 54] else [48, 54]) else (if j<258 then [50, 54] else (if j<259 then [0, 55] else [1, 55]))) else (if j<262 then (if j<261 then [2, 55] else [3, 55]) else (if j<263 then [16, 55] else (if j<264 then [17, 55] else [18, 55])))))) else (if j<284 then (if j<274 then (if j<269 then (if j<267 then (if j<266 then [19, 55] else [32, 55]) else (if j<268 then [33, 55] else [34, 55])) else (if j<271 then (if j<270 then [35, 55] else [48, 55]) else (if j<272 then [49, 55] else (if j<273 then [50, 55] else [51, 55])))) else (if j<279 then (if j<276 then (if j<275 then [0, 56] else [8, 56]) else (if j<277 then [16, 56] else (if j<278 then [24, 56] else [32, 56]))) else (if j<281 then (if j<280 then [40, 56] else [48, 56]) else (if j<282 then [56, 56] else (if j<283 then [0, 57] else [8, 57]))))) else (if j<293 then (if j<288 then (if j<286 then (if j<285 then [16, 57] else [24, 57]) else (if j<287 then [32, 57] else [40, 57])) else (if j<290 then (if j<289 then [48, 57] else [56, 57]) else (if j<291 then [0, 58] else (if j<292 then [8, 58] else [16, 58])))) else (if j<298 then (if j<295 then (if j<294 then [24, 58] else [32, 58]) else (if j<296 then [40, 58] else (if j<297 then [48, 58] else [56, 58]))) else (if j<300 then (if j<299 then [0, 59] else [1, 59]) else (if j<301 then [8, 59] else (if j<302 then [9, 59] else [16, 59]))))))))) else (if j<455 then (if j<379 then (if j<341 then (if j<322 then (if j<312 then (if j<307 then (if j<305 then (if j<304 then [17, 59] else [24, 59]) else (if j<306 then [25, 59] else [32, 59])) else (if j<309 then (if j<308 then [33, 59] else [40, 59]) else (if j<310 then [41, 59] else (if j<311 then [48, 59] else [49, 59])))) else (if j<317 then (if j<314 then (if j<313 then [56, 59] else [57, 59]) else (if j<315 then [0, 60] else (if j<316 then [4, 60] else [8, 60]))) else (if j<319 then (if j<318 then [12, 60] else [16, 60]) else (if j<320 then [20, 60] else (if j<321 then [24, 60] else [28, 60]))))) else (if j<331 then (if j<326 then (if j<324 then (if j<323 then [32, 60] else [36, 60]) else (if j<325 then [40, 60] else [44, 60])) else (if j<328 then (if j<327 then [48, 60] else [52, 60]) else (if j<329 then [56, 60] else (if j<330 then [60, 60] else [0, 61])))) else (if j<336 then (if j<333 then (if j<332 then [4, 61] else [8, 61]) else (if j<334 then [12, 61] else (if j<335 then [16, 61] else [20, 61]))) else (if j<338 then (if j<337 then [24, 61] else [28, 61]) else (if j<339 then [32, 61] else (if j<340 then [36, 61] else [40, 61])))))) else (if j<360 then (if j<350 then (if j<345 then (if j<343 then (if j<342 then [44, 61] else [48, 61]) else (if j<344 then [52, 61] else [56, 61])) else (if j<347 then (if j<346 then [60, 61] else [0, 62]) else (if j<348 then [2, 62] else (if j<349 then [4, 62] else [6, 62])))) else (if j<355 then (if j<352 then (if j<351 then [8, 62] else [10, 62]) else (if j<353 then [12, 62] else (if j<354 then [14, 62] else [16, 62]))) else (if j<357 then (if j<356 then [18, 62] else [20, 62]) else (if j<358 then [22, 62] else (if j<359 then [24, 62] else [26, 62]))))) else (if j<369 then (if j<364 then (if j<362 then (if j<361 then [28, 62] else [30, 62]) else (if j<363 then [32, 62] else [34, 62])) else (if j<366 then (if j<365 then [36, 62] else [38, 62]) else (if j<367 then [40, 62] else (if j<368 then [42, 62] else [44, 62])))) else (if j<374 then (if j<371 then (if j<370 then [46, 62] else [48, 62]) else (if j<372 then [50, 62] else (if j<373 then [52, 62] else [54, 62]))) else (if j<376 then (if j<375 then [56, 62] else [58, 62]) else (if j<377 then [60, 62] else (if j<378 then [62, 62] else [0, 63]))))))) else (if j<417 then (if j<398 then (if j<388 then (if j<383 then (if j<381 then (if j<380 then [1, 63] else [2, 63]) else (if j<382 then [3, 63] else [4, 63])) else (if j<385 then (if j<384 then [5, 63] else [6, 63]) else (if j<386 then [7, 63] else (if j<387 then [8, 63] else [9, 63])))) else (if j<393 then (if j<390 then (if j<389 then [10, 63] else [11, 63]) else (if j<391 then [12, 63] else (if j<392 then [13, 63] else [14, 63]))) else (if j<395 then (if j<394 then [15, 63] else [16, 63]) else (if j<396 then [17, 63] else (if j<397 then [18, 63] else [19, 63]))))) else (if j<407 then (if j<402 then (if j<400 then (if j<399 then [20, 63] else [21, 63]) else (if j<401 then [22, 63] else [23, 63])) else (if j<404 then (if j<403 then [24, 63] else [25, 63]) else (if j<405 then [26, 63] else (if j<406 then [27, 63] else [28, 63])))) else (if j<412 then (if j<409 then (if j<408 then [29, 63] else [30, 63]) else (if j<410 then [31, 63] else (if j<411 then [32, 63] else [33, 63]))) else (if j<414 then (if j<413 then [34, 63] else [35, 63]) else (if j<415 then [36, 63] else (if j<416 then [37, 63] else [38, 63])))))) else (if j<436 then (if j<426 then (if j<421 then (if j<419 then (if j<418 then [39, 63] else [40, 63]) else (if j<420 then [41, 63] else [42, 63])) else (if j<423 then (if j<422 then [43, 63] else [44, 63]) else (if j<424 then [45, 63] else (if j<425 then [46, 63] else [47, 63])))) else (if j<431 then (if j<428 then (if j<427 then [48, 63] else [49, 63]) else (if j<429 then [50, 63] else (if j<430 then [51, 63] else [52, 63]))) else (if j<433 then (if j<432 then [53, 63] else [54, 63]) else (if j<434 then [55, 63] else (if j<435 then [56, 63] else [57, 63]))))) else (if j<445 then (if j<440 then (if j<438 then (if j<437 then [58, 63] else [59, 63]) else (if j<439 then [60, 63] else [61, 63])) else (if j<442 then (if j<441 then [62, 63] else [63, 63]) else (if j<443 then [0, 0, 0] else (if j<444 then [0, 0, 1] else [0, 0, 2])))) else (if j<450 then (if j<447 then (if j<446 then [0, 0, 3] else [0, 1, 3]) else (if j<448 then [0, 0, 4] else (if j<449 then [0, 0, 5] else [0, 0, 6]))) else (if j<452 then (if j<451 then [0, 2, 6] else [0, 0, 7]) else (if j<453 then [0, 1, 7] else (if j<454 then [0, 2, 7] else [0, 3, 7])))))))) else (if j<531 then (if j<493 then (if j<474 then (if j<464 then (if j<459 then (if j<457 then (if j<456 then [1, 3, 7] else [0, 0, 8]) else (if j<458 then [0, 0, 9] else [0, 0, 10])) else (if j<461 then (if j<460 then [0, 0, 11] else [0, 1, 11]) else (if j<462 then [0, 0, 12] else (if j<463 then [0, 4, 12] else [0, 0, 13])))) else (if j<469 then (if j<466 then (if j<465 then [0, 4, 13] else [0, 0, 14]) else (if j<467 then [0, 2, 14] else (if j<468 then [0, 4, 14] else [0, 6, 14]))) else (if j<471 then (if j<470 then [2, 6, 14] else [0, 0, 15]) else (if j<472 then [0, 1, 15] else (if j<473 then [0, 2, 15] else [0, 3, 15]))))) else (if j<483 then (if j<478 then (if j<476 then (if j<475 then [1, 3, 15] else [0, 4, 15]) else (if j<477 then [0, 5, 15] else [0, 6, 15])) else (if j<480 then (if j<479 then [2, 6, 15] else [0, 7, 15]) else (if j<481 then [1, 7, 15] else (if j<482 then [2, 7, 15] else [3, 7, 15])))) else (if j<488 then (if j<485 then (if j<484 then [0, 0, 16] else [0, 0, 17]) else (if j<486 then [0, 0, 18] else (if j<487 then [0, 0, 19] else [0, 1, 19]))) else (if j<490 then (if j<489 then [0, 0, 20] else [0, 0, 21]) else (if j<491 then [0, 0, 22] else (if j<492 then [0, 2, 22] else [0, 0, 23])))))) else (if j<512 then (if j<502 then (if j<497 then (if j<495 then (if j<494 then [0, 1, 23] else [0, 2, 23]) else (if j<496 then [0, 3, 23] else [1, 3, 23])) else (if j<499 then (if j<498 then [0, 0, 24] else [0, 8, 24]) else (if j<500 then [0, 0, 25] else (if j<501 then [0, 8, 25] else [0, 0, 26])))) else (if j<507 then (if j<504 then (if j<503 then [0, 8, 26] else [0, 0, 27]) else (if j<505 then [0, 1, 27] else (if j<506 then [0, 8, 27] else [0, 9, 27]))) else (if j<509 then (if j<508 then [0, 0, 28] else [0, 4, 28]) else (if j<510 then [0, 8, 28] else (if j<511 then [0, 12, 28] else [4, 12, 28]))))) else (if j<521 then (if j<516 then (if j<514 then (if j<513 then [0, 0, 29] else [0, 4, 29]) else (if j<515 then [0, 8, 29] else [0, 12, 29])) else (if j<518 then (if j<517 then [0, 0, 30] else [0, 2, 30]) else (if j<519 then [0, 4, 30] else (if j<520 then [0, 6, 30] else [2, 6, 30])))) else (if j<526 then (if j<523 then (if j<522 then [0, 8, 30] else [0, 10, 30]) else (if j<524 then [0, 12, 30] else (if j<525 then [4, 12, 30] else [0, 14, 30]))) else (if j<528 then (if j<527 then [2, 14, 30] else [4, 14, 30]) else (if j<529 then [6, 14, 30] else (if j<530 then [0, 0, 31] else [0, 1, 31]))))))) else (if j<569 then (if j<550 then (if j<540 then (if j<535 then (if j<533 then (if j<532 then [0, 2, 31] else [0, 3, 31]) else (if j<534 then [1, 3, 31] else [0, 4, 31])) else (if j<537 then (if j<536 then [0, 5, 31] else [0, 6, 31]) else (if j<538 then [2, 6, 31] else (if j<539 then [0, 7, 31] else [1, 7, 31])))) else (if j<545 then (if j<542 then (if j<541 then [2, 7, 31] else [3, 7, 31]) else (if j<543 then [0, 8, 31] else (if j<544 then [0, 9, 31] else [0, 10, 31]))) else (if j<547 then (if j<546 then [0, 11, 31] else [1, 11, 31]) else (if j<548 then [0, 12, 31] else (if j<549 then [0, 13, 31] else [0, 14, 31]))))) else (if j<559 then (if j<554 then (if j<552 then (if j<551 then [2, 14, 31] else [4, 14, 31]) else (if j<553 then [6, 14, 31] else [0, 15, 31])) else (if j<556 then (if j<555 then [1, 15, 31] else [2, 15, 31]) else (if j<557 then [3, 15, 31] else (if j<558 then [4, 15, 31] else [5, 15, 31])))) else (if j<564 then (if j<561 then (if j<560 then [6, 15, 31] else [7, 15, 31]) else (if j<562 then [0, 0, 32] else (if j<563 then [0, 32, 32] else [32, 32, 32]))) else (if j<566 then (if j<565 then [0, 0, 33] else [0, 32, 33]) else (if j<567 then [32, 32, 33] else (if j<568 then [0, 0, 34] else [0, 32, 34])))))) else (if j<588 then (if j<578 then (if j<573 then (if j<571 then (if j<570 then [32, 32, 34] else [0, 0, 35]) else (if j<572 then [0, 1, 35] else [0, 32, 35])) else (if j<575 then (if j<574 then [32, 32, 35] else [0, 33, 35]) else (if j<576 then [32, 33, 35] else (if j<577 then [0, 0, 36] else [0, 32, 36])))) else (if j<583 then (if j<580 then (if j<579 then [32, 32, 36] else [0, 0, 37]) else (if j<581 then [0, 32, 37] else (if j<582 then [32, 32, 37] else [0, 0, 38]))) else (if j<585 then (if j<584 then [0, 2, 38] else [0, 32, 38]) else (if j<586 then [32, 32, 38] else (if j<587 then [0, 34, 38] else [32, 34, 38]))))) else (if j<597 then (if j<592 then (if j<590 then (if j<589 then [0, 0, 39] else [0, 1, 39]) else (if j<591 then [0, 2, 39] else [0, 3, 39])) else (if j<594 then (if j<593 then [1, 3, 39] else [0, 32, 39]) else (if j<595 then [32, 32, 39] else (if j<596 then [0, 33, 39] else [32, 33, 39])))) else (if j<602 then (if j<599 then (if j<598 then [0, 34, 39] else [32, 34, 39]) else (if j<600 then [0, 35, 39] else (if j<601 then [1, 35, 39] else [32, 35, 39]))) else (if j<604 then (if j<603 then [33, 35, 39] else [0, 0, 40]) else (if j<605 then [0, 32, 40] else (if j<606 then [0, 0, 41] else [0, 32, 41])))))))))) else (if j<911 then (if j<759 then (if j<683 then (if j<645 then (if j<626 then (if j<616 then (if j<611 then (if j<609 then (if j<608 then [0, 0, 42] else [0, 32, 42]) else (if j<610 then [0, 0, 43] else [0, 1, 43])) else (if j<613 then (if j<612 then [0, 32, 43] else [0, 33, 43]) else (if j<614 then [0, 0, 44] else (if j<615 then [0, 4, 44] else [0, 32, 44])))) else (if j<621 then (if j<618 then (if j<617 then [0, 36, 44] else [0, 0, 45]) else (if j<619 then [0, 4, 45] else (if j<620 then [0, 32, 45] else [0, 36, 45]))) else (if j<623 then (if j<622 then [0, 0, 46] else [0, 2, 46]) else (if j<624 then [0, 4, 46] else (if j<625 then [0, 6, 46] else [2, 6, 46]))))) else (if j<635 then (if j<630 then (if j<628 then (if j<627 then [0, 32, 46] else [0, 34, 46]) else (if j<629 then [0, 36, 46] else [0, 38, 46])) else (if j<632 then (if j<631 then [2, 38, 46] else [0, 0, 47]) else (if j<633 then [0, 1, 47] else (if j<634 then [0, 2, 47] else [0, 3, 47])))) else (if j<640 then (if j<637 then (if j<636 then [1, 3, 47] else [0, 4, 47]) else (if j<638 then [0, 5, 47] else (if j<639 then [0, 6, 47] else [2, 6, 47]))) else (if j<642 then (if j<641 then [0, 7, 47] else [1, 7, 47]) else (if j<643 then [2, 7, 47] else (if j<644 then [3, 7, 47] else [0, 32, 47])))))) else (if j<664 then (if j<654 then (if j<649 then (if j<647 then (if j<646 then [0, 33, 47] else [0, 34, 47]) else (if j<648 then [0, 35, 47] else [1, 35, 47])) else (if j<651 then (if j<650 then [0, 36, 47] else [0, 37, 47]) else (if j<652 then [0, 38, 47] else (if j<653 then [2, 38, 47] else [0, 39, 47])))) else (if j<659 then (if j<656 then (if j<655 then [1, 39, 47] else [2, 39, 47]) else (if j<657 then [3, 39, 47] else (if j<658 then [0, 0, 48] else [0, 16, 48]))) else (if j<661 then (if j<660 then [0, 32, 48] else [32, 32, 48]) else (if j<662 then [0, 48, 48] else (if j<663 then [16, 48, 48] else [32, 48, 48]))))) else (if j<673 then (if j<668 then (if j<666 then (if j<665 then [48, 48, 48] else [0, 0, 49]) else (if j<667 then [0, 16, 49] else [0, 32, 49])) else (if j<670 then (if j<669 then [32, 32, 49] else [0, 48, 49]) else (if j<671 then [16, 48, 49] else (if j<672 then [32, 48, 49] else [48, 48, 49])))) else (if j<678 then (if j<675 then (if j<674 then [0, 0, 50] else [0, 16, 50]) else (if j<676 then [0, 32, 50] else (if j<677 then [32, 32, 50] else [0, 48, 50]))) else (if j<680 then (if j<679 then [16, 48, 50] else [32, 48, 50]) else (if j<681 then [48, 48, 50] else (if j<682 then [0, 0, 51] else [0, 1, 51]))))))) else (if j<721 then (if j<702 then (if j<692 then (if j<687 then (if j<685 then (if j<684 then [0, 16, 51] else [0, 17, 51]) else (if j<686 then [0, 32, 51] else [32, 32, 51])) else (if j<689 then (if j<688 then [0, 33, 51] else [32, 33, 51]) else (if j<690 then [0, 48, 51] else (if j<691 then [16, 48, 51] else [32, 48, 51])))) else (if j<697 then (if j<694 then (if j<693 then [48, 48, 51] else [0, 49, 51]) else (if j<695 then [16, 49, 51] else (if j<696 then [32, 49, 51] else [48, 49, 51]))) else (if j<699 then (if j<698 then [0, 0, 52] else [0, 16, 52]) else (if j<700 then [0, 32, 52] else (if j<701 then [32, 32, 52] else [0, 48, 52]))))) else (if j<711 then (if j<706 then (if j<704 then (if j<703 then [32, 48, 52] else [0, 0, 53]) else (if j<705 then [0, 16, 53] else [0, 32, 53])) else (if j<708 then (if j<707 then [32, 32, 53] else [0, 48, 53]) else (if j<709 then [32, 48, 53] else (if j<710 then [0, 0, 54] else [0, 2, 54])))) else (if j<716 then (if j<713 then (if j<712 then [0, 16, 54] else [0, 18, 54]) else (if j<714 then [0, 32, 54] else (if j<715 then [32, 32, 54] else [0, 34, 54]))) else (if j<718 then (if j<717 then [32, 34, 54] else [0, 48, 54]) else (if j<719 then [32, 48, 54] else (if j<720 then [0, 50, 54] else [32, 50, 54])))))) else (if j<740 then (if j<730 then (if j<725 then (if j<723 then (if j<722 then [0, 0, 55] else [0, 1, 55]) else (if j<724 then [0, 2, 55] else [0, 3, 55])) else (if j<727 then (if j<726 then [1, 3, 55] else [0, 16, 55]) else (if j<728 then [0, 17, 55] else (if j<729 then [0, 18, 55] else [0, 19, 55])))) else (if j<735 then (if j<732 then (if j<731 then [1, 19, 55] else [0, 32, 55]) else (if j<733 then [32, 32, 55] else (if j<734 then [0, 33, 55] else [32, 33, 55]))) else (if j<737 then (if j<736 then [0, 34, 55] else [32, 34, 55]) else (if j<738 then [0, 35, 55] else (if j<739 then [1, 35, 55] else [32, 35, 55]))))) else (if j<749 then (if j<744 then (if j<742 then (if j<741 then [33, 35, 55] else [0, 48, 55]) else (if j<743 then [32, 48, 55] else [0, 49, 55])) else (if j<746 then (if j<745 then [32, 49, 55] else [0, 50, 55]) else (if j<747 then [32, 50, 55] else (if j<748 then [0, 51, 55] else [1, 51, 55])))) else (if j<754 then (if j<751 then (if j<750 then [32, 51, 55] else [33, 51, 55]) else (if j<752 then [0, 0, 56] else (if j<753 then [0, 8, 56] else [0, 16, 56]))) else (if j<756 then (if j<755 then [0, 24, 56] else [8, 24, 56]) else (if j<757 then [0, 32, 56] else (if j<758 then [0, 40, 56] else [0, 48, 56])))))))) else (if j<835 then (if j<797 then (if j<778 then (if j<768 then (if j<763 then (if j<761 then (if j<760 then [16, 48, 56] else [32, 48, 56]) else (if j<762 then [48, 48, 56] else [0, 56, 56])) else (if j<765 then (if j<764 then [8, 56, 56] else [16, 56, 56]) else (if j<766 then [24, 56, 56] else (if j<767 then [32, 56, 56] else [40, 56, 56])))) else (if j<773 then (if j<770 then (if j<769 then [48, 56, 56] else [56, 56, 56]) else (if j<771 then [0, 0, 57] else (if j<772 then [0, 8, 57] else [0, 16, 57]))) else (if j<775 then (if j<774 then [0, 24, 57] else [8, 24, 57]) else (if j<776 then [0, 32, 57] else (if j<777 then [0, 40, 57] else [0, 48, 57]))))) else (if j<787 then (if j<782 then (if j<780 then (if j<779 then [16, 48, 57] else [32, 48, 57]) else (if j<781 then [48, 48, 57] else [0, 56, 57])) else (if j<784 then (if j<783 then [8, 56, 57] else [16, 56, 57]) else (if j<785 then [24, 56, 57] else (if j<786 then [32, 56, 57] else [40, 56, 57])))) else (if j<792 then (if j<789 then (if j<788 then [48, 56, 57] else [56, 56, 57]) else (if j<790 then [0, 0, 58] else (if j<791 then [0, 8, 58] else [0, 16, 58]))) else (if j<794 then (if j<793 then [0, 24, 58] else [0, 32, 58]) else (if j<795 then [0, 40, 58] else (if j<796 then [0, 48, 58] else [16, 48, 58])))))) else (if j<816 then (if j<806 then (if j<801 then (if j<799 then (if j<798 then [32, 48, 58] else [48, 48, 58]) else (if j<800 then [0, 56, 58] else [16, 56, 58])) else (if j<803 then (if j<802 then [32, 56, 58] else [48, 56, 58]) else (if j<804 then [0, 0, 59] else (if j<805 then [0, 1, 59] else [0, 8, 59])))) else (if j<811 then (if j<808 then (if j<807 then [0, 9, 59] else [0, 16, 59]) else (if j<809 then [0, 17, 59] else (if j<810 then [0, 24, 59] else [0, 25, 59]))) else (if j<813 then (if j<812 then [0, 32, 59] else [0, 33, 59]) else (if j<814 then [0, 40, 59] else (if j<815 then [0, 41, 59] else [0, 48, 59]))))) else (if j<825 then (if j<820 then (if j<818 then (if j<817 then [16, 48, 59] else [32, 48, 59]) else (if j<819 then [48, 48, 59] else [0, 49, 59])) else (if j<822 then (if j<821 then [16, 49, 59] else [32, 49, 59]) else (if j<823 then [48, 49, 59] else (if j<824 then [0, 56, 59] else [16, 56, 59])))) else (if j<830 then (if j<827 then (if j<826 then [32, 56, 59] else [48, 56, 59]) else (if j<828 then [0, 57, 59] else (if j<829 then [16, 57, 59] else [32, 57, 59]))) else (if j<832 then (if j<831 then [48, 57, 59] else [0, 0, 60]) else (if j<833 then [0, 4, 60] else (if j<834 then [0, 8, 60] else [0, 12, 60]))))))) else (if j<873 then (if j<854 then (if j<844 then (if j<839 then (if j<837 then (if j<836 then [4, 12, 60] else [0, 16, 60]) else (if j<838 then [0, 20, 60] else [0, 24, 60])) else (if j<841 then (if j<840 then [8, 24, 60] else [0, 28, 60]) else (if j<842 then [4, 28, 60] else (if j<843 then [8, 28, 60] else [12, 28, 60])))) else (if j<849 then (if j<846 then (if j<845 then [0, 32, 60] else [0, 36, 60]) else (if j<847 then [0, 40, 60] else (if j<848 then [0, 44, 60] else [4, 44, 60]))) else (if j<851 then (if j<850 then [0, 48, 60] else [32, 48, 60]) else (if j<852 then [0, 52, 60] else (if j<853 then [32, 52, 60] else [0, 56, 60]))))) else (if j<863 then (if j<858 then (if j<856 then (if j<855 then [8, 56, 60] else [16, 56, 60]) else (if j<857 then [24, 56, 60] else [32, 56, 60])) else (if j<860 then (if j<859 then [40, 56, 60] else [48, 56, 60]) else (if j<861 then [56, 56, 60] else (if j<862 then [0, 60, 60] else [4, 60, 60])))) else (if j<868 then (if j<865 then (if j<864 then [8, 60, 60] else [12, 60, 60]) else (if j<866 then [16, 60, 60] else (if j<867 then [20, 60, 60] else [24, 60, 60]))) else (if j<870 then (if j<869 then [28, 60, 60] else [32, 60, 60]) else (if j<871 then [36, 60, 60] else (if j<872 then [40, 60, 60] else [44, 60, 60])))))) else (if j<892 then (if j<882 then (if j<877 then (if j<875 then (if j<874 then [48, 60, 60] else [52, 60, 60]) else (if j<876 then [56, 60, 60] else [60, 60, 60])) else (if j<879 then (if j<878 then [0, 0, 61] else [0, 4, 61]) else (if j<880 then [0, 8, 61] else (if j<881 then [0, 12, 61] else [0, 16, 61])))) else (if j<887 then (if j<884 then (if j<883 then [0, 20, 61] else [0, 24, 61]) else (if j<885 then [8, 24, 61] else (if j<886 then [0, 28, 61] else [8, 28, 61]))) else (if j<889 then (if j<888 then [0, 32, 61] else [0, 36, 61]) else (if j<890 then [0, 40, 61] else (if j<891 then [0, 44, 61] else [0, 48, 61]))))) else (if j<901 then (if j<896 then (if j<894 then (if j<893 then [32, 48, 61] else [0, 52, 61]) else (if j<895 then [32, 52, 61] else [0, 56, 61])) else (if j<898 then (if j<897 then [8, 56, 61] else [16, 56, 61]) else (if j<899 then [24, 56, 61] else (if j<900 then [32, 56, 61] else [40, 56, 61])))) else (if j<906 then (if j<903 then (if j<902 then [48, 56, 61] else [56, 56, 61]) else (if j<904 then [0, 60, 61] else (if j<905 then [8, 60, 61] else [16, 60, 61]))) else (if j<908 then (if j<907 then [24, 60, 61] else [32, 60, 61]) else (if j<909 then [40, 60, 61] else (if j<910 then [48, 60, 61] else [56, 60, 61]))))))))) else (if j<1063 then (if j<987 then (if j<949 then (if j<930 then (if j<920 then (if j<915 then (if j<913 then (if j<912 then [0, 0, 62] else [0, 2, 62]) else (if j<914 then [0, 4, 62] else [0, 6, 62])) else (if j<917 then (if j<916 then [2, 6, 62] else [0, 8, 62]) else (if j<918 then [0, 10, 62] else (if j<919 then [0, 12, 62] else [4, 12, 62])))) else (if j<925 then (if j<922 then (if j<921 then [0, 14, 62] else [2, 14, 62]) else (if j<923 then [4, 14, 62] else (if j<924 then [6, 14, 62] else [0, 16, 62]))) else (if j<927 then (if j<926 then [0, 18, 62] else [0, 20, 62]) else (if j<928 then [0, 22, 62] else (if j<929 then [2, 22, 62] else [0, 24, 62]))))) else (if j<939 then (if j<934 then (if j<932 then (if j<931 then [0, 26, 62] else [0, 28, 62]) else (if j<933 then [4, 28, 62] else [8, 28, 62])) else (if j<936 then (if j<935 then [12, 28, 62] else [0, 30, 62]) else (if j<937 then [2, 30, 62] else (if j<938 then [4, 30, 62] else [6, 30, 62])))) else (if j<944 then (if j<941 then (if j<940 then [8, 30, 62] else [10, 30, 62]) else (if j<942 then [12, 30, 62] else (if j<943 then [14, 30, 62] else [0, 32, 62]))) else (if j<946 then (if j<945 then [0, 34, 62] else [0, 36, 62]) else (if j<947 then [0, 38, 62] else (if j<948 then [2, 38, 62] else [0, 40, 62])))))) else (if j<968 then (if j<958 then (if j<953 then (if j<951 then (if j<950 then [0, 42, 62] else [0, 44, 62]) else (if j<952 then [4, 44, 62] else [0, 46, 62])) else (if j<955 then (if j<954 then [2, 46, 62] else [4, 46, 62]) else (if j<956 then [6, 46, 62] else (if j<957 then [0, 48, 62] else [32, 48, 62])))) else (if j<963 then (if j<960 then (if j<959 then [0, 50, 62] else [32, 50, 62]) else (if j<961 then [0, 52, 62] else (if j<962 then [32, 52, 62] else [0, 54, 62]))) else (if j<965 then (if j<964 then [2, 54, 62] else [32, 54, 62]) else (if j<966 then [34, 54, 62] else (if j<967 then [0, 56, 62] else [16, 56, 62]))))) else (if j<977 then (if j<972 then (if j<970 then (if j<969 then [32, 56, 62] else [48, 56, 62]) else (if j<971 then [0, 58, 62] else [16, 58, 62])) else (if j<974 then (if j<973 then [32, 58, 62] else [48, 58, 62]) else (if j<975 then [0, 60, 62] else (if j<976 then [4, 60, 62] else [8, 60, 62])))) else (if j<982 then (if j<979 then (if j<978 then [12, 60, 62] else [16, 60, 62]) else (if j<980 then [20, 60, 62] else (if j<981 then [24, 60, 62] else [28, 60, 62]))) else (if j<984 then (if j<983 then [32, 60, 62] else [36, 60, 62]) else (if j<985 then [40, 60, 62] else (if j<986 then [44, 60, 62] else [48, 60, 62]))))))) else (if j<1025 then (if j<1006 then (if j<996 then (if j<991 then (if j<989 then (if j<988 then [52, 60, 62] else [56, 60, 62]) else (if j<990 then [60, 60, 62] else [0, 62, 62])) else (if j<993 then (if j<992 then [2, 62, 62] else [4, 62, 62]) else (if j<994 then [6, 62, 62] else (if j<995 then [8, 62, 62] else [10, 62, 62])))) else (if j<1001 then (if j<998 then (if j<997 then [12, 62, 62] else [14, 62, 62]) else (if j<999 then [16, 62, 62] else (if j<1000 then [18, 62, 62] else [20, 62, 62]))) else (if j<1003 then (if j<1002 then [22, 62, 62] else [24, 62, 62]) else (if j<1004 then [26, 62, 62] else (if j<1005 then [28, 62, 62] else [30, 62, 62]))))) else (if j<1015 then (if j<1010 then (if j<1008 then (if j<1007 then [32, 62, 62] else [34, 62, 62]) else (if j<1009 then [36, 62, 62] else [38, 62, 62])) else (if j<1012 then (if j<1011 then [40, 62, 62] else [42, 62, 62]) else (if j<1013 then [44, 62, 62] else (if j<1014 then [46, 62, 62] else [48, 62, 62])))) else (if j<1020 then (if j<1017 then (if j<1016 then [50, 62, 62] else [52, 62, 62]) else (if j<1018 then [54, 62, 62] else (if j<1019 then [56, 62, 62] else [58, 62, 62]))) else (if j<1022 then (if j<1021 then [60, 62, 62] else [62, 62, 62]) else (if j<1023 then [0, 0, 63] else (if j<1024 then [0, 1, 63] else [0, 2, 63])))))) else (if j<1044 then (if j<1034 then (if j<1029 then (if j<1027 then (if j<1026 then [0, 3, 63] else [1, 3, 63]) else (if j<1028 then [0, 4, 63] else [0, 5, 63])) else (if j<1031 then (if j<1030 then [0, 6, 63] else [2, 6, 63]) else (if j<1032 then [0, 7, 63] else (if j<1033 then [1, 7, 63] else [2, 7, 63])))) else (if j<1039 then (if j<1036 then (if j<1035 then [3, 7, 63] else [0, 8, 63]) else (if j<1037 then [0, 9, 63] else (if j<1038 then [0, 10, 63] else [0, 11, 63]))) else (if j<1041 then (if j<1040 then [1, 11, 63] else [0, 12, 63]) else (if j<1042 then [0, 13, 63] else (if j<1043 then [0, 14, 63] else [2, 14, 63]))))) else (if j<1053 then (if j<1048 then (if j<1046 then (if j<1045 then [4, 14, 63] else [6, 14, 63]) else (if j<1047 then [0, 15, 63] else [1, 15, 63])) else (if j<1050 then (if j<1049 then [2, 15, 63] else [3, 15, 63]) else (if j<1051 then [4, 15, 63] else (if j<1052 then [5, 15, 63] else [6, 15, 63])))) else (if j<1058 then (if j<1055 then (if j<1054 then [7, 15, 63] else [0, 16, 63]) else (if j<1056 then [0, 17, 63] else (if j<1057 then [0, 18, 63] else [0, 19, 63]))) else (if j<1060 then (if j<1059 then [1, 19, 63] else [0, 20, 63]) else (if j<1061 then [0, 21, 63] else (if j<1062 then [0, 22, 63] else [2, 22, 63])))))))) else (if j<1139 then (if j<1101 then (if j<1082 then (if j<1072 then (if j<1067 then (if j<1065 then (if j<1064 then [0, 23, 63] else [1, 23, 63]) else (if j<1066 then [2, 23, 63] else [3, 23, 63])) else (if j<1069 then (if j<1068 then [0, 24, 63] else [0, 25, 63]) else (if j<1070 then [0, 26, 63] else (if j<1071 then [0, 27, 63] else [1, 27, 63])))) else (if j<1077 then (if j<1074 then (if j<1073 then [0, 28, 63] else [8, 28, 63]) else (if j<1075 then [0, 29, 63] else (if j<1076 then [8, 29, 63] else [0, 30, 63]))) else (if j<1079 then (if j<1078 then [2, 30, 63] else [4, 30, 63]) else (if j<1080 then [6, 30, 63] else (if j<1081 then [8, 30, 63] else [10, 30, 63]))))) else (if j<1091 then (if j<1086 then (if j<1084 then (if j<1083 then [12, 30, 63] else [14, 30, 63]) else (if j<1085 then [0, 31, 63] else [1, 31, 63])) else (if j<1088 then (if j<1087 then [2, 31, 63] else [3, 31, 63]) else (if j<1089 then [4, 31, 63] else (if j<1090 then [5, 31, 63] else [6, 31, 63])))) else (if j<1096 then (if j<1093 then (if j<1092 then [7, 31, 63] else [8, 31, 63]) else (if j<1094 then [9, 31, 63] else (if j<1095 then [10, 31, 63] else [11, 31, 63]))) else (if j<1098 then (if j<1097 then [12, 31, 63] else [13, 31, 63]) else (if j<1099 then [14, 31, 63] else (if j<1100 then [15, 31, 63] else [0, 32, 63])))))) else (if j<1120 then (if j<1110 then (if j<1105 then (if j<1103 then (if j<1102 then [0, 33, 63] else [0, 34, 63]) else (if j<1104 then [0, 35, 63] else [1, 35, 63])) else (if j<1107 then (if j<1106 then [0, 36, 63] else [0, 37, 63]) else (if j<1108 then [0, 38, 63] else (if j<1109 then [2, 38, 63] else [0, 39, 63])))) else (if j<1115 then (if j<1112 then (if j<1111 then [1, 39, 63] else [2, 39, 63]) else (if j<1113 then [3, 39, 63] else (if j<1114 then [0, 40, 63] else [0, 41, 63]))) else (if j<1117 then (if j<1116 then [0, 42, 63] else [0, 43, 63]) else (if j<1118 then [1, 43, 63] else (if j<1119 then [0, 44, 63] else [0, 45, 63]))))) else (if j<1129 then (if j<1124 then (if j<1122 then (if j<1121 then [0, 46, 63] else [2, 46, 63]) else (if j<1123 then [4, 46, 63] else [6, 46, 63])) else (if j<1126 then (if j<1125 then [0, 47, 63] else [1, 47, 63]) else (if j<1127 then [2, 47, 63] else (if j<1128 then [3, 47, 63] else [4, 47, 63])))) else (if j<1134 then (if j<1131 then (if j<1130 then [5, 47, 63] else [6, 47, 63]) else (if j<1132 then [7, 47, 63] else (if j<1133 then [0, 48, 63] else [32, 48, 63]))) else (if j<1136 then (if j<1135 then [0, 49, 63] else [32, 49, 63]) else (if j<1137 then [0, 50, 63] else (if j<1138 then [32, 50, 63] else [0, 51, 63]))))))) else (if j<1177 then (if j<1158 then (if j<1148 then (if j<1143 then (if j<1141 then (if j<1140 then [1, 51, 63] else [32, 51, 63]) else (if j<1142 then [33, 51, 63] else [0, 52, 63])) else (if j<1145 then (if j<1144 then [32, 52, 63] else [0, 53, 63]) else (if j<1146 then [32, 53, 63] else (if j<1147 then [0, 54, 63] else [2, 54, 63])))) else (if j<1153 then (if j<1150 then (if j<1149 then [32, 54, 63] else [34, 54, 63]) else (if j<1151 then [0, 55, 63] else (if j<1152 then [1, 55, 63] else [2, 55, 63]))) else (if j<1155 then (if j<1154 then [3, 55, 63] else [32, 55, 63]) else (if j<1156 then [33, 55, 63] else (if j<1157 then [34, 55, 63] else [35, 55, 63]))))) else (if j<1167 then (if j<1162 then (if j<1160 then (if j<1159 then [0, 56, 63] else [16, 56, 63]) else (if j<1161 then [32, 56, 63] else [48, 56, 63])) else (if j<1164 then (if j<1163 then [0, 57, 63] else [16, 57, 63]) else (if j<1165 then [32, 57, 63] else (if j<1166 then [48, 57, 63] else [0, 58, 63])))) else (if j<1172 then (if j<1169 then (if j<1168 then [16, 58, 63] else [32, 58, 63]) else (if j<1170 then [48, 58, 63] else (if j<1171 then [0, 59, 63] else [1, 59, 63]))) else (if j<1174 then (if j<1173 then [16, 59, 63] else [17, 59, 63]) else (if j<1175 then [32, 59, 63] else (if j<1176 then [33, 59, 63] else [48, 59, 63])))))) else (if j<1196 then (if j<1186 then (if j<1181 then (if j<1179 then (if j<1178 then [49, 59, 63] else [0, 60, 63]) else (if j<1180 then [8, 60, 63] else [16, 60, 63])) else (if j<1183 then (if j<1182 then [24, 60, 63] else [32, 60, 63]) else (if j<1184 then [40, 60, 63] else (if j<1185 then [48, 60, 63] else [56, 60, 63])))) else (if j<1191 then (if j<1188 then (if j<1187 then [0, 61, 63] else [8, 61, 63]) else (if j<1189 then [16, 61, 63] else (if j<1190 then [24, 61, 63] else [32, 61, 63]))) else (if j<1193 then (if j<1192 then [40, 61, 63] else [48, 61, 63]) else (if j<1194 then [56, 61, 63] else (if j<1195 then [0, 62, 63] else [2, 62, 63]))))) else (if j<1205 then (if j<1200 then (if j<1198 then (if j<1197 then [4, 62, 63] else [6, 62, 63]) else (if j<1199 then [8, 62, 63] else [10, 62, 63])) else (if j<1202 then (if j<1201 then [12, 62, 63] else [14, 62, 63]) else (if j<1203 then [16, 62, 63] else (if j<1204 then [18, 62, 63] else [20, 62, 63])))) else (if j<1210 then (if j<1207 then (if j<1206 then [22, 62, 63] else [24, 62, 63]) else (if j<1208 then [26, 62, 63] else (if j<1209 then [28, 62, 63] else [30, 62, 63]))) else (if j<1212 then (if j<1211 then [32, 62, 63] else [34, 62, 63]) else (if j<1213 then [36, 62, 63] else (if j<1214 then [38, 62, 63] else [40, 62, 63]))))))))))) else (if j<1822 then (if j<1518 then (if j<1366 then (if j<1290 then (if j<1252 then (if j<1233 then (if j<1224 then (if j<1219 then (if j<1217 then (if j<1216 then [42, 62, 63] else [44, 62, 63]) else (if j<1218 then [46, 62, 63] else [48, 62, 63])) else (if j<1221 then (if j<1220 then [50, 62, 63] else [52, 62, 63]) else (if j<1222 then [54, 62, 63] else (if j<1223 then [56, 62, 63] else [58, 62, 63])))) else (if j<1228 then (if j<1226 then (if j<1225 then [60, 62, 63] else [62, 62, 63]) else (if j<1227 then [0, 63, 63] else [1, 63, 63])) else (if j<1230 then (if j<1229 then [2, 63, 63] else [3, 63, 63]) else (if j<1231 then [4, 63, 63] else (if j<1232 then [5, 63, 63] else [6, 63, 63]))))) else (if j<1242 then (if j<1237 then (if j<1235 then (if j<1234 then [7, 63, 63] else [8, 63, 63]) else (if j<1236 then [9, 63, 63] else [10, 63, 63])) else (if j<1239 then (if j<1238 then [11, 63, 63] else [12, 63, 63]) else (if j<1240 then [13, 63, 63] else (if j<1241 then [14, 63, 63] else [15, 63, 63])))) else (if j<1247 then (if j<1244 then (if j<1243 then [16, 63, 63] else [17, 63, 63]) else (if j<1245 then [18, 63, 63] else (if j<1246 then [19, 63, 63] else [20, 63, 63]))) else (if j<1249 then (if j<1248 then [21, 63, 63] else [22, 63, 63]) else (if j<1250 then [23, 63, 63] else (if j<1251 then [24, 63, 63] else [25, 63, 63])))))) else (if j<1271 then (if j<1261 then (if j<1256 then (if j<1254 then (if j<1253 then [26, 63, 63] else [27, 63, 63]) else (if j<1255 then [28, 63, 63] else [29, 63, 63])) else (if j<1258 then (if j<1257 then [30, 63, 63] else [31, 63, 63]) else (if j<1259 then [32, 63, 63] else (if j<1260 then [33, 63, 63] else [34, 63, 63])))) else (if j<1266 then (if j<1263 then (if j<1262 then [35, 63, 63] else [36, 63, 63]) else (if j<1264 then [37, 63, 63] else (if j<1265 then [38, 63, 63] else [39, 63, 63]))) else (if j<1268 then (if j<1267 then [40, 63, 63] else [41, 63, 63]) else (if j<1269 then [42, 63, 63] else (if j<1270 then [43, 63, 63] else [44, 63, 63]))))) else (if j<1280 then (if j<1275 then (if j<1273 then (if j<1272 then [45, 63, 63] else [46, 63, 63]) else (if j<1274 then [47, 63, 63] else [48, 63, 63])) else (if j<1277 then (if j<1276 then [49, 63, 63] else [50, 63, 63]) else (if j<1278 then [51, 63, 63] else (if j<1279 then [52, 63, 63] else [53, 63, 63])))) else (if j<1285 then (if j<1282 then (if j<1281 then [54, 63, 63] else [55, 63, 63]) else (if j<1283 then [56, 63, 63] else (if j<1284 then [57, 63, 63] else [58, 63, 63]))) else (if j<1287 then (if j<1286 then [59, 63, 63] else [60, 63, 63]) else (if j<1288 then [61, 63, 63] else (if j<1289 then [62, 63, 63] else [63, 63, 63]))))))) else (if j<1328 then (if j<1309 then (if j<1299 then (if j<1294 then (if j<1292 then (if j<1291 then [0, 0, 0, 0] else [0, 0, 0, 1]) else (if j<1293 then [0, 0, 0, 2] else [0, 0, 0, 3])) else (if j<1296 then (if j<1295 then [0, 0, 1, 3] else [0, 0, 0, 4]) else (if j<1297 then [0, 0, 0, 5] else (if j<1298 then [0, 0, 0, 6] else [0, 0, 2, 6])))) else (if j<1304 then (if j<1301 then (if j<1300 then [0, 0, 0, 7] else [0, 0, 1, 7]) else (if j<1302 then [0, 0, 2, 7] else (if j<1303 then [0, 0, 3, 7] else [0, 1, 3, 7]))) else (if j<1306 then (if j<1305 then [0, 0, 0, 8] else [0, 0, 0, 9]) else (if j<1307 then [0, 0, 0, 10] else (if j<1308 then [0, 0, 0, 11] else [0, 0, 1, 11]))))) else (if j<1318 then (if j<1313 then (if j<1311 then (if j<1310 then [0, 0, 0, 12] else [0, 0, 4, 12]) else (if j<1312 then [0, 0, 0, 13] else [0, 0, 4, 13])) else (if j<1315 then (if j<1314 then [0, 0, 0, 14] else [0, 0, 2, 14]) else (if j<1316 then [0, 0, 4, 14] else (if j<1317 then [0, 0, 6, 14] else [0, 2, 6, 14])))) else (if j<1323 then (if j<1320 then (if j<1319 then [0, 0, 0, 15] else [0, 0, 1, 15]) else (if j<1321 then [0, 0, 2, 15] else (if j<1322 then [0, 0, 3, 15] else [0, 1, 3, 15]))) else (if j<1325 then (if j<1324 then [0, 0, 4, 15] else [0, 0, 5, 15]) else (if j<1326 then [0, 0, 6, 15] else (if j<1327 then [0, 2, 6, 15] else [0, 0, 7, 15])))))) else (if j<1347 then (if j<1337 then (if j<1332 then (if j<1330 then (if j<1329 then [0, 1, 7, 15] else [0, 2, 7, 15]) else (if j<1331 then [0, 3, 7, 15] else [1, 3, 7, 15])) else (if j<1334 then (if j<1333 then [0, 0, 0, 16] else [0, 0, 0, 17]) else (if j<1335 then [0, 0, 0, 18] else (if j<1336 then [0, 0, 0, 19] else [0, 0, 1, 19])))) else (if j<1342 then (if j<1339 then (if j<1338 then [0, 0, 0, 20] else [0, 0, 0, 21]) else (if j<1340 then [0, 0, 0, 22] else (if j<1341 then [0, 0, 2, 22] else [0, 0, 0, 23]))) else (if j<1344 then (if j<1343 then [0, 0, 1, 23] else [0, 0, 2, 23]) else (if j<1345 then [0, 0, 3, 23] else (if j<1346 then [0, 1, 3, 23] else [0, 0, 0, 24]))))) else (if j<1356 then (if j<1351 then (if j<1349 then (if j<1348 then [0, 0, 8, 24] else [0, 0, 0, 25]) else (if j<1350 then [0, 0, 8, 25] else [0, 0, 0, 26])) else (if j<1353 then (if j<1352 then [0, 0, 8, 26] else [0, 0, 0, 27]) else (if j<1354 then [0, 0, 1, 27] else (if j<1355 then [0, 0, 8, 27] else [0, 0, 9, 27])))) else (if j<1361 then (if j<1358 then (if j<1357 then [0, 0, 0, 28] else [0, 0, 4, 28]) else (if j<1359 then [0, 0, 8, 28] else (if j<1360 then [0, 0, 12, 28] else [0, 4, 12, 28]))) else (if j<1363 then (if j<1362 then [0, 0, 0, 29] else [0, 0, 4, 29]) else (if j<1364 then [0, 0, 8, 29] else (if j<1365 then [0, 0, 12, 29] else [0, 0, 0, 30])))))))) else (if j<1442 then (if j<1404 then (if j<1385 then (if j<1375 then (if j<1370 then (if j<1368 then (if j<1367 then [0, 0, 2, 30] else [0, 0, 4, 30]) else (if j<1369 then [0, 0, 6, 30] else [0, 2, 6, 30])) else (if j<1372 then (if j<1371 then [0, 0, 8, 30] else [0, 0, 10, 30]) else (if j<1373 then [0, 0, 12, 30] else (if j<1374 then [0, 4, 12, 30] else [0, 0, 14, 30])))) else (if j<1380 then (if j<1377 then (if j<1376 then [0, 2, 14, 30] else [0, 4, 14, 30]) else (if j<1378 then [0, 6, 14, 30] else (if j<1379 then [2, 6, 14, 30] else [0, 0, 0, 31]))) else (if j<1382 then (if j<1381 then [0, 0, 1, 31] else [0, 0, 2, 31]) else (if j<1383 then [0, 0, 3, 31] else (if j<1384 then [0, 1, 3, 31] else [0, 0, 4, 31]))))) else (if j<1394 then (if j<1389 then (if j<1387 then (if j<1386 then [0, 0, 5, 31] else [0, 0, 6, 31]) else (if j<1388 then [0, 2, 6, 31] else [0, 0, 7, 31])) else (if j<1391 then (if j<1390 then [0, 1, 7, 31] else [0, 2, 7, 31]) else (if j<1392 then [0, 3, 7, 31] else (if j<1393 then [1, 3, 7, 31] else [0, 0, 8, 31])))) else (if j<1399 then (if j<1396 then (if j<1395 then [0, 0, 9, 31] else [0, 0, 10, 31]) else (if j<1397 then [0, 0, 11, 31] else (if j<1398 then [0, 1, 11, 31] else [0, 0, 12, 31]))) else (if j<1401 then (if j<1400 then [0, 0, 13, 31] else [0, 0, 14, 31]) else (if j<1402 then [0, 2, 14, 31] else (if j<1403 then [0, 4, 14, 31] else [0, 6, 14, 31])))))) else (if j<1423 then (if j<1413 then (if j<1408 then (if j<1406 then (if j<1405 then [2, 6, 14, 31] else [0, 0, 15, 31]) else (if j<1407 then [0, 1, 15, 31] else [0, 2, 15, 31])) else (if j<1410 then (if j<1409 then [0, 3, 15, 31] else [1, 3, 15, 31]) else (if j<1411 then [0, 4, 15, 31] else (if j<1412 then [0, 5, 15, 31] else [0, 6, 15, 31])))) else (if j<1418 then (if j<1415 then (if j<1414 then [2, 6, 15, 31] else [0, 7, 15, 31]) else (if j<1416 then [1, 7, 15, 31] else (if j<1417 then [2, 7, 15, 31] else [3, 7, 15, 31]))) else (if j<1420 then (if j<1419 then [0, 0, 0, 32] else [0, 0, 32, 32]) else (if j<1421 then [0, 32, 32, 32] else (if j<1422 then [32, 32, 32, 32] else [0, 0, 0, 33]))))) else (if j<1432 then (if j<1427 then (if j<1425 then (if j<1424 then [0, 0, 32, 33] else [0, 32, 32, 33]) else (if j<1426 then [32, 32, 32, 33] else [0, 0, 0, 34])) else (if j<1429 then (if j<1428 then [0, 0, 32, 34] else [0, 32, 32, 34]) else (if j<1430 then [32, 32, 32, 34] else (if j<1431 then [0, 0, 0, 35] else [0, 0, 1, 35])))) else (if j<1437 then (if j<1434 then (if j<1433 then [0, 0, 32, 35] else [0, 32, 32, 35]) else (if j<1435 then [32, 32, 32, 35] else (if j<1436 then [0, 0, 33, 35] else [0, 32, 33, 35]))) else (if j<1439 then (if j<1438 then [32, 32, 33, 35] else [0, 0, 0, 36]) else (if j<1440 then [0, 0, 32, 36] else (if j<1441 then [0, 32, 32, 36] else [0, 0, 0, 37]))))))) else (if j<1480 then (if j<1461 then (if j<1451 then (if j<1446 then (if j<1444 then (if j<1443 then [0, 0, 32, 37] else [0, 32, 32, 37]) else (if j<1445 then [0, 0, 0, 38] else [0, 0, 2, 38])) else (if j<1448 then (if j<1447 then [0, 0, 32, 38] else [0, 32, 32, 38]) else (if j<1449 then [0, 0, 34, 38] else (if j<1450 then [0, 32, 34, 38] else [0, 0, 0, 39])))) else (if j<1456 then (if j<1453 then (if j<1452 then [0, 0, 1, 39] else [0, 0, 2, 39]) else (if j<1454 then [0, 0, 3, 39] else (if j<1455 then [0, 1, 3, 39] else [0, 0, 32, 39]))) else (if j<1458 then (if j<1457 then [0, 32, 32, 39] else [0, 0, 33, 39]) else (if j<1459 then [0, 32, 33, 39] else (if j<1460 then [0, 0, 34, 39] else [0, 32, 34, 39]))))) else (if j<1470 then (if j<1465 then (if j<1463 then (if j<1462 then [0, 0, 35, 39] else [0, 1, 35, 39]) else (if j<1464 then [0, 32, 35, 39] else [0, 33, 35, 39])) else (if j<1467 then (if j<1466 then [0, 0, 0, 40] else [0, 0, 32, 40]) else (if j<1468 then [0, 0, 0, 41] else (if j<1469 then [0, 0, 32, 41] else [0, 0, 0, 42])))) else (if j<1475 then (if j<1472 then (if j<1471 then [0, 0, 32, 42] else [0, 0, 0, 43]) else (if j<1473 then [0, 0, 1, 43] else (if j<1474 then [0, 0, 32, 43] else [0, 0, 33, 43]))) else (if j<1477 then (if j<1476 then [0, 0, 0, 44] else [0, 0, 4, 44]) else (if j<1478 then [0, 0, 32, 44] else (if j<1479 then [0, 0, 36, 44] else [0, 0, 0, 45])))))) else (if j<1499 then (if j<1489 then (if j<1484 then (if j<1482 then (if j<1481 then [0, 0, 4, 45] else [0, 0, 32, 45]) else (if j<1483 then [0, 0, 36, 45] else [0, 0, 0, 46])) else (if j<1486 then (if j<1485 then [0, 0, 2, 46] else [0, 0, 4, 46]) else (if j<1487 then [0, 0, 6, 46] else (if j<1488 then [0, 2, 6, 46] else [0, 0, 32, 46])))) else (if j<1494 then (if j<1491 then (if j<1490 then [0, 0, 34, 46] else [0, 0, 36, 46]) else (if j<1492 then [0, 0, 38, 46] else (if j<1493 then [0, 2, 38, 46] else [0, 0, 0, 47]))) else (if j<1496 then (if j<1495 then [0, 0, 1, 47] else [0, 0, 2, 47]) else (if j<1497 then [0, 0, 3, 47] else (if j<1498 then [0, 1, 3, 47] else [0, 0, 4, 47]))))) else (if j<1508 then (if j<1503 then (if j<1501 then (if j<1500 then [0, 0, 5, 47] else [0, 0, 6, 47]) else (if j<1502 then [0, 2, 6, 47] else [0, 0, 7, 47])) else (if j<1505 then (if j<1504 then [0, 1, 7, 47] else [0, 2, 7, 47]) else (if j<1506 then [0, 3, 7, 47] else (if j<1507 then [1, 3, 7, 47] else [0, 0, 32, 47])))) else (if j<1513 then (if j<1510 then (if j<1509 then [0, 0, 33, 47] else [0, 0, 34, 47]) else (if j<1511 then [0, 0, 35, 47] else (if j<1512 then [0, 1, 35, 47] else [0, 0, 36, 47]))) else (if j<1515 then (if j<1514 then [0, 0, 37, 47] else [0, 0, 38, 47]) else (if j<1516 then [0, 2, 38, 47] else (if j<1517 then [0, 0, 39, 47] else [0, 1, 39, 47]))))))))) else (if j<1670 then (if j<1594 then (if j<1556 then (if j<1537 then (if j<1527 then (if j<1522 then (if j<1520 then (if j<1519 then [0, 2, 39, 47] else [0, 3, 39, 47]) else (if j<1521 then [1, 3, 39, 47] else [0, 0, 0, 48])) else (if j<1524 then (if j<1523 then [0, 0, 16, 48] else [0, 0, 32, 48]) else (if j<1525 then [0, 32, 32, 48] else (if j<1526 then [32, 32, 32, 48] else [0, 0, 48, 48])))) else (if j<1532 then (if j<1529 then (if j<1528 then [0, 16, 48, 48] else [0, 32, 48, 48]) else (if j<1530 then [32, 32, 48, 48] else (if j<1531 then [0, 48, 48, 48] else [16, 48, 48, 48]))) else (if j<1534 then (if j<1533 then [32, 48, 48, 48] else [48, 48, 48, 48]) else (if j<1535 then [0, 0, 0, 49] else (if j<1536 then [0, 0, 16, 49] else [0, 0, 32, 49]))))) else (if j<1546 then (if j<1541 then (if j<1539 then (if j<1538 then [0, 32, 32, 49] else [32, 32, 32, 49]) else (if j<1540 then [0, 0, 48, 49] else [0, 16, 48, 49])) else (if j<1543 then (if j<1542 then [0, 32, 48, 49] else [32, 32, 48, 49]) else (if j<1544 then [0, 48, 48, 49] else (if j<1545 then [16, 48, 48, 49] else [32, 48, 48, 49])))) else (if j<1551 then (if j<1548 then (if j<1547 then [48, 48, 48, 49] else [0, 0, 0, 50]) else (if j<1549 then [0, 0, 16, 50] else (if j<1550 then [0, 0, 32, 50] else [0, 32, 32, 50]))) else (if j<1553 then (if j<1552 then [32, 32, 32, 50] else [0, 0, 48, 50]) else (if j<1554 then [0, 16, 48, 50] else (if j<1555 then [0, 32, 48, 50] else [32, 32, 48, 50])))))) else (if j<1575 then (if j<1565 then (if j<1560 then (if j<1558 then (if j<1557 then [0, 48, 48, 50] else [32, 48, 48, 50]) else (if j<1559 then [0, 0, 0, 51] else [0, 0, 1, 51])) else (if j<1562 then (if j<1561 then [0, 0, 16, 51] else [0, 0, 17, 51]) else (if j<1563 then [0, 0, 32, 51] else (if j<1564 then [0, 32, 32, 51] else [32, 32, 32, 51])))) else (if j<1570 then (if j<1567 then (if j<1566 then [0, 0, 33, 51] else [0, 32, 33, 51]) else (if j<1568 then [32, 32, 33, 51] else (if j<1569 then [0, 0, 48, 51] else [0, 16, 48, 51]))) else (if j<1572 then (if j<1571 then [0, 32, 48, 51] else [32, 32, 48, 51]) else (if j<1573 then [0, 48, 48, 51] else (if j<1574 then [32, 48, 48, 51] else [0, 0, 49, 51]))))) else (if j<1584 then (if j<1579 then (if j<1577 then (if j<1576 then [0, 16, 49, 51] else [0, 32, 49, 51]) else (if j<1578 then [32, 32, 49, 51] else [0, 48, 49, 51])) else (if j<1581 then (if j<1580 then [32, 48, 49, 51] else [0, 0, 0, 52]) else (if j<1582 then [0, 0, 16, 52] else (if j<1583 then [0, 0, 32, 52] else [0, 32, 32, 52])))) else (if j<1589 then (if j<1586 then (if j<1585 then [0, 0, 48, 52] else [0, 32, 48, 52]) else (if j<1587 then [0, 0, 0, 53] else (if j<1588 then [0, 0, 16, 53] else [0, 0, 32, 53]))) else (if j<1591 then (if j<1590 then [0, 32, 32, 53] else [0, 0, 48, 53]) else (if j<1592 then [0, 32, 48, 53] else (if j<1593 then [0, 0, 0, 54] else [0, 0, 2, 54]))))))) else (if j<1632 then (if j<1613 then (if j<1603 then (if j<1598 then (if j<1596 then (if j<1595 then [0, 0, 16, 54] else [0, 0, 18, 54]) else (if j<1597 then [0, 0, 32, 54] else [0, 32, 32, 54])) else (if j<1600 then (if j<1599 then [0, 0, 34, 54] else [0, 32, 34, 54]) else (if j<1601 then [0, 0, 48, 54] else (if j<1602 then [0, 32, 48, 54] else [0, 0, 50, 54])))) else (if j<1608 then (if j<1605 then (if j<1604 then [0, 32, 50, 54] else [0, 0, 0, 55]) else (if j<1606 then [0, 0, 1, 55] else (if j<1607 then [0, 0, 2, 55] else [0, 0, 3, 55]))) else (if j<1610 then (if j<1609 then [0, 1, 3, 55] else [0, 0, 16, 55]) else (if j<1611 then [0, 0, 17, 55] else (if j<1612 then [0, 0, 18, 55] else [0, 0, 19, 55]))))) else (if j<1622 then (if j<1617 then (if j<1615 then (if j<1614 then [0, 1, 19, 55] else [0, 0, 32, 55]) else (if j<1616 then [0, 32, 32, 55] else [0, 0, 33, 55])) else (if j<1619 then (if j<1618 then [0, 32, 33, 55] else [0, 0, 34, 55]) else (if j<1620 then [0, 32, 34, 55] else (if j<1621 then [0, 0, 35, 55] else [0, 1, 35, 55])))) else (if j<1627 then (if j<1624 then (if j<1623 then [0, 32, 35, 55] else [0, 33, 35, 55]) else (if j<1625 then [0, 0, 48, 55] else (if j<1626 then [0, 32, 48, 55] else [0, 0, 49, 55]))) else (if j<1629 then (if j<1628 then [0, 32, 49, 55] else [0, 0, 50, 55]) else (if j<1630 then [0, 32, 50, 55] else (if j<1631 then [0, 0, 51, 55] else [0, 1, 51, 55])))))) else (if j<1651 then (if j<1641 then (if j<1636 then (if j<1634 then (if j<1633 then [0, 32, 51, 55] else [0, 33, 51, 55]) else (if j<1635 then [0, 0, 0, 56] else [0, 0, 8, 56])) else (if j<1638 then (if j<1637 then [0, 0, 16, 56] else [0, 0, 24, 56]) else (if j<1639 then [0, 8, 24, 56] else (if j<1640 then [0, 0, 32, 56] else [0, 0, 40, 56])))) else (if j<1646 then (if j<1643 then (if j<1642 then [0, 0, 48, 56] else [0, 16, 48, 56]) else (if j<1644 then [0, 32, 48, 56] else (if j<1645 then [32, 32, 48, 56] else [0, 48, 48, 56]))) else (if j<1648 then (if j<1647 then [16, 48, 48, 56] else [32, 48, 48, 56]) else (if j<1649 then [48, 48, 48, 56] else (if j<1650 then [0, 0, 56, 56] else [0, 8, 56, 56]))))) else (if j<1660 then (if j<1655 then (if j<1653 then (if j<1652 then [0, 16, 56, 56] else [0, 24, 56, 56]) else (if j<1654 then [8, 24, 56, 56] else [0, 32, 56, 56])) else (if j<1657 then (if j<1656 then [0, 40, 56, 56] else [0, 48, 56, 56]) else (if j<1658 then [16, 48, 56, 56] else (if j<1659 then [32, 48, 56, 56] else [48, 48, 56, 56])))) else (if j<1665 then (if j<1662 then (if j<1661 then [0, 56, 56, 56] else [8, 56, 56, 56]) else (if j<1663 then [16, 56, 56, 56] else (if j<1664 then [24, 56, 56, 56] else [32, 56, 56, 56]))) else (if j<1667 then (if j<1666 then [40, 56, 56, 56] else [48, 56, 56, 56]) else (if j<1668 then [56, 56, 56, 56] else (if j<1669 then [0, 0, 0, 57] else [0, 0, 8, 57])))))))) else (if j<1746 then (if j<1708 then (if j<1689 then (if j<1679 then (if j<1674 then (if j<1672 then (if j<1671 then [0, 0, 16, 57] else [0, 0, 24, 57]) else (if j<1673 then [0, 8, 24, 57] else [0, 0, 32, 57])) else (if j<1676 then (if j<1675 then [0, 0, 40, 57] else [0, 0, 48, 57]) else (if j<1677 then [0, 16, 48, 57] else (if j<1678 then [0, 32, 48, 57] else [32, 32, 48, 57])))) else (if j<1684 then (if j<1681 then (if j<1680 then [0, 48, 48, 57] else [16, 48, 48, 57]) else (if j<1682 then [32, 48, 48, 57] else (if j<1683 then [48, 48, 48, 57] else [0, 0, 56, 57]))) else (if j<1686 then (if j<1685 then [0, 8, 56, 57] else [0, 16, 56, 57]) else (if j<1687 then [0, 24, 56, 57] else (if j<1688 then [0, 32, 56, 57] else [0, 40, 56, 57]))))) else (if j<1698 then (if j<1693 then (if j<1691 then (if j<1690 then [0, 48, 56, 57] else [16, 48, 56, 57]) else (if j<1692 then [32, 48, 56, 57] else [48, 48, 56, 57])) else (if j<1695 then (if j<1694 then [0, 56, 56, 57] else [16, 56, 56, 57]) else (if j<1696 then [32, 56, 56, 57] else (if j<1697 then [48, 56, 56, 57] else [0, 0, 0, 58])))) else (if j<1703 then (if j<1700 then (if j<1699 then [0, 0, 8, 58] else [0, 0, 16, 58]) else (if j<1701 then [0, 0, 24, 58] else (if j<1702 then [0, 0, 32, 58] else [0, 0, 40, 58]))) else (if j<1705 then (if j<1704 then [0, 0, 48, 58] else [0, 16, 48, 58]) else (if j<1706 then [0, 32, 48, 58] else (if j<1707 then [32, 32, 48, 58] else [0, 48, 48, 58])))))) else (if j<1727 then (if j<1717 then (if j<1712 then (if j<1710 then (if j<1709 then [32, 48, 48, 58] else [0, 0, 56, 58]) else (if j<1711 then [0, 16, 56, 58] else [0, 32, 56, 58])) else (if j<1714 then (if j<1713 then [0, 48, 56, 58] else [32, 48, 56, 58]) else (if j<1715 then [0, 0, 0, 59] else (if j<1716 then [0, 0, 1, 59] else [0, 0, 8, 59])))) else (if j<1722 then (if j<1719 then (if j<1718 then [0, 0, 9, 59] else [0, 0, 16, 59]) else (if j<1720 then [0, 0, 17, 59] else (if j<1721 then [0, 0, 24, 59] else [0, 0, 25, 59]))) else (if j<1724 then (if j<1723 then [0, 0, 32, 59] else [0, 0, 33, 59]) else (if j<1725 then [0, 0, 40, 59] else (if j<1726 then [0, 0, 41, 59] else [0, 0, 48, 59]))))) else (if j<1736 then (if j<1731 then (if j<1729 then (if j<1728 then [0, 16, 48, 59] else [0, 32, 48, 59]) else (if j<1730 then [32, 32, 48, 59] else [0, 48, 48, 59])) else (if j<1733 then (if j<1732 then [32, 48, 48, 59] else [0, 0, 49, 59]) else (if j<1734 then [0, 16, 49, 59] else (if j<1735 then [0, 32, 49, 59] else [32, 32, 49, 59])))) else (if j<1741 then (if j<1738 then (if j<1737 then [0, 48, 49, 59] else [32, 48, 49, 59]) else (if j<1739 then [0, 0, 56, 59] else (if j<1740 then [0, 16, 56, 59] else [0, 32, 56, 59]))) else (if j<1743 then (if j<1742 then [0, 48, 56, 59] else [32, 48, 56, 59]) else (if j<1744 then [0, 0, 57, 59] else (if j<1745 then [0, 16, 57, 59] else [0, 32, 57, 59]))))))) else (if j<1784 then (if j<1765 then (if j<1755 then (if j<1750 then (if j<1748 then (if j<1747 then [0, 48, 57, 59] else [32, 48, 57, 59]) else (if j<1749 then [0, 0, 0, 60] else [0, 0, 4, 60])) else (if j<1752 then (if j<1751 then [0, 0, 8, 60] else [0, 0, 12, 60]) else (if j<1753 then [0, 4, 12, 60] else (if j<1754 then [0, 0, 16, 60] else [0, 0, 20, 60])))) else (if j<1760 then (if j<1757 then (if j<1756 then [0, 0, 24, 60] else [0, 8, 24, 60]) else (if j<1758 then [0, 0, 28, 60] else (if j<1759 then [0, 4, 28, 60] else [0, 8, 28, 60]))) else (if j<1762 then (if j<1761 then [0, 12, 28, 60] else [4, 12, 28, 60]) else (if j<1763 then [0, 0, 32, 60] else (if j<1764 then [0, 0, 36, 60] else [0, 0, 40, 60]))))) else (if j<1774 then (if j<1769 then (if j<1767 then (if j<1766 then [0, 0, 44, 60] else [0, 4, 44, 60]) else (if j<1768 then [0, 0, 48, 60] else [0, 32, 48, 60])) else (if j<1771 then (if j<1770 then [0, 0, 52, 60] else [0, 32, 52, 60]) else (if j<1772 then [0, 0, 56, 60] else (if j<1773 then [0, 8, 56, 60] else [0, 16, 56, 60])))) else (if j<1779 then (if j<1776 then (if j<1775 then [0, 24, 56, 60] else [8, 24, 56, 60]) else (if j<1777 then [0, 32, 56, 60] else (if j<1778 then [0, 40, 56, 60] else [0, 48, 56, 60]))) else (if j<1781 then (if j<1780 then [16, 48, 56, 60] else [32, 48, 56, 60]) else (if j<1782 then [48, 48, 56, 60] else (if j<1783 then [0, 56, 56, 60] else [8, 56, 56, 60])))))) else (if j<1803 then (if j<1793 then (if j<1788 then (if j<1786 then (if j<1785 then [16, 56, 56, 60] else [24, 56, 56, 60]) else (if j<1787 then [32, 56, 56, 60] else [40, 56, 56, 60])) else (if j<1790 then (if j<1789 then [48, 56, 56, 60] else [56, 56, 56, 60]) else (if j<1791 then [0, 0, 60, 60] else (if j<1792 then [0, 4, 60, 60] else [0, 8, 60, 60])))) else (if j<1798 then (if j<1795 then (if j<1794 then [0, 12, 60, 60] else [4, 12, 60, 60]) else (if j<1796 then [0, 16, 60, 60] else (if j<1797 then [0, 20, 60, 60] else [0, 24, 60, 60]))) else (if j<1800 then (if j<1799 then [8, 24, 60, 60] else [0, 28, 60, 60]) else (if j<1801 then [4, 28, 60, 60] else (if j<1802 then [8, 28, 60, 60] else [12, 28, 60, 60]))))) else (if j<1812 then (if j<1807 then (if j<1805 then (if j<1804 then [0, 32, 60, 60] else [0, 36, 60, 60]) else (if j<1806 then [0, 40, 60, 60] else [0, 44, 60, 60])) else (if j<1809 then (if j<1808 then [4, 44, 60, 60] else [0, 48, 60, 60]) else (if j<1810 then [32, 48, 60, 60] else (if j<1811 then [0, 52, 60, 60] else [32, 52, 60, 60])))) else (if j<1817 then (if j<1814 then (if j<1813 then [0, 56, 60, 60] else [8, 56, 60, 60]) else (if j<1815 then [16, 56, 60, 60] else (if j<1816 then [24, 56, 60, 60] else [32, 56, 60, 60]))) else (if j<1819 then (if j<1818 then [40, 56, 60, 60] else [48, 56, 60, 60]) else (if j<1820 then [56, 56, 60, 60] else (if j<1821 then [0, 60, 60, 60] else [4, 60, 60, 60])))))))))) else (if j<2126 then (if j<1974 then (if j<1898 then (if j<1860 then (if j<1841 then (if j<1831 then (if j<1826 then (if j<1824 then (if j<1823 then [8, 60, 60, 60] else [12, 60, 60, 60]) else (if j<1825 then [16, 60, 60, 60] else [20, 60, 60, 60])) else (if j<1828 then (if j<1827 then [24, 60, 60, 60] else [28, 60, 60, 60]) else (if j<1829 then [32, 60, 60, 60] else (if j<1830 then [36, 60, 60, 60] else [40, 60, 60, 60])))) else (if j<1836 then (if j<1833 then (if j<1832 then [44, 60, 60, 60] else [48, 60, 60, 60]) else (if j<1834 then [52, 60, 60, 60] else (if j<1835 then [56, 60, 60, 60] else [60, 60, 60, 60]))) else (if j<1838 then (if j<1837 then [0, 0, 0, 61] else [0, 0, 4, 61]) else (if j<1839 then [0, 0, 8, 61] else (if j<1840 then [0, 0, 12, 61] else [0, 0, 16, 61]))))) else (if j<1850 then (if j<1845 then (if j<1843 then (if j<1842 then [0, 0, 20, 61] else [0, 0, 24, 61]) else (if j<1844 then [0, 8, 24, 61] else [0, 0, 28, 61])) else (if j<1847 then (if j<1846 then [0, 8, 28, 61] else [0, 0, 32, 61]) else (if j<1848 then [0, 0, 36, 61] else (if j<1849 then [0, 0, 40, 61] else [0, 0, 44, 61])))) else (if j<1855 then (if j<1852 then (if j<1851 then [0, 0, 48, 61] else [0, 32, 48, 61]) else (if j<1853 then [0, 0, 52, 61] else (if j<1854 then [0, 32, 52, 61] else [0, 0, 56, 61]))) else (if j<1857 then (if j<1856 then [0, 8, 56, 61] else [0, 16, 56, 61]) else (if j<1858 then [0, 24, 56, 61] else (if j<1859 then [0, 32, 56, 61] else [0, 40, 56, 61])))))) else (if j<1879 then (if j<1869 then (if j<1864 then (if j<1862 then (if j<1861 then [0, 48, 56, 61] else [16, 48, 56, 61]) else (if j<1863 then [32, 48, 56, 61] else [48, 48, 56, 61])) else (if j<1866 then (if j<1865 then [0, 56, 56, 61] else [16, 56, 56, 61]) else (if j<1867 then [32, 56, 56, 61] else (if j<1868 then [48, 56, 56, 61] else [0, 0, 60, 61])))) else (if j<1874 then (if j<1871 then (if j<1870 then [0, 8, 60, 61] else [0, 16, 60, 61]) else (if j<1872 then [0, 24, 60, 61] else (if j<1873 then [0, 32, 60, 61] else [0, 40, 60, 61]))) else (if j<1876 then (if j<1875 then [0, 48, 60, 61] else [32, 48, 60, 61]) else (if j<1877 then [0, 56, 60, 61] else (if j<1878 then [16, 56, 60, 61] else [32, 56, 60, 61]))))) else (if j<1888 then (if j<1883 then (if j<1881 then (if j<1880 then [48, 56, 60, 61] else [0, 0, 0, 62]) else (if j<1882 then [0, 0, 2, 62] else [0, 0, 4, 62])) else (if j<1885 then (if j<1884 then [0, 0, 6, 62] else [0, 2, 6, 62]) else (if j<1886 then [0, 0, 8, 62] else (if j<1887 then [0, 0, 10, 62] else [0, 0, 12, 62])))) else (if j<1893 then (if j<1890 then (if j<1889 then [0, 4, 12, 62] else [0, 0, 14, 62]) else (if j<1891 then [0, 2, 14, 62] else (if j<1892 then [0, 4, 14, 62] else [0, 6, 14, 62]))) else (if j<1895 then (if j<1894 then [2, 6, 14, 62] else [0, 0, 16, 62]) else (if j<1896 then [0, 0, 18, 62] else (if j<1897 then [0, 0, 20, 62] else [0, 0, 22, 62]))))))) else (if j<1936 then (if j<1917 then (if j<1907 then (if j<1902 then (if j<1900 then (if j<1899 then [0, 2, 22, 62] else [0, 0, 24, 62]) else (if j<1901 then [0, 0, 26, 62] else [0, 0, 28, 62])) else (if j<1904 then (if j<1903 then [0, 4, 28, 62] else [0, 8, 28, 62]) else (if j<1905 then [0, 12, 28, 62] else (if j<1906 then [4, 12, 28, 62] else [0, 0, 30, 62])))) else (if j<1912 then (if j<1909 then (if j<1908 then [0, 2, 30, 62] else [0, 4, 30, 62]) else (if j<1910 then [0, 6, 30, 62] else (if j<1911 then [2, 6, 30, 62] else [0, 8, 30, 62]))) else (if j<1914 then (if j<1913 then [0, 10, 30, 62] else [0, 12, 30, 62]) else (if j<1915 then [4, 12, 30, 62] else (if j<1916 then [0, 14, 30, 62] else [2, 14, 30, 62]))))) else (if j<1926 then (if j<1921 then (if j<1919 then (if j<1918 then [4, 14, 30, 62] else [6, 14, 30, 62]) else (if j<1920 then [0, 0, 32, 62] else [0, 0, 34, 62])) else (if j<1923 then (if j<1922 then [0, 0, 36, 62] else [0, 0, 38, 62]) else (if j<1924 then [0, 2, 38, 62] else (if j<1925 then [0, 0, 40, 62] else [0, 0, 42, 62])))) else (if j<1931 then (if j<1928 then (if j<1927 then [0, 0, 44, 62] else [0, 4, 44, 62]) else (if j<1929 then [0, 0, 46, 62] else (if j<1930 then [0, 2, 46, 62] else [0, 4, 46, 62]))) else (if j<1933 then (if j<1932 then [0, 6, 46, 62] else [2, 6, 46, 62]) else (if j<1934 then [0, 0, 48, 62] else (if j<1935 then [0, 32, 48, 62] else [0, 0, 50, 62])))))) else (if j<1955 then (if j<1945 then (if j<1940 then (if j<1938 then (if j<1937 then [0, 32, 50, 62] else [0, 0, 52, 62]) else (if j<1939 then [0, 32, 52, 62] else [0, 0, 54, 62])) else (if j<1942 then (if j<1941 then [0, 2, 54, 62] else [0, 32, 54, 62]) else (if j<1943 then [0, 34, 54, 62] else (if j<1944 then [0, 0, 56, 62] else [0, 16, 56, 62])))) else (if j<1950 then (if j<1947 then (if j<1946 then [0, 32, 56, 62] else [0, 48, 56, 62]) else (if j<1948 then [32, 48, 56, 62] else (if j<1949 then [0, 0, 58, 62] else [0, 16, 58, 62]))) else (if j<1952 then (if j<1951 then [0, 32, 58, 62] else [0, 48, 58, 62]) else (if j<1953 then [32, 48, 58, 62] else (if j<1954 then [0, 0, 60, 62] else [0, 4, 60, 62]))))) else (if j<1964 then (if j<1959 then (if j<1957 then (if j<1956 then [0, 8, 60, 62] else [0, 12, 60, 62]) else (if j<1958 then [4, 12, 60, 62] else [0, 16, 60, 62])) else (if j<1961 then (if j<1960 then [0, 20, 60, 62] else [0, 24, 60, 62]) else (if j<1962 then [8, 24, 60, 62] else (if j<1963 then [0, 28, 60, 62] else [4, 28, 60, 62])))) else (if j<1969 then (if j<1966 then (if j<1965 then [8, 28, 60, 62] else [12, 28, 60, 62]) else (if j<1967 then [0, 32, 60, 62] else (if j<1968 then [0, 36, 60, 62] else [0, 40, 60, 62]))) else (if j<1971 then (if j<1970 then [0, 44, 60, 62] else [4, 44, 60, 62]) else (if j<1972 then [0, 48, 60, 62] else (if j<1973 then [32, 48, 60, 62] else [0, 52, 60, 62])))))))) else (if j<2050 then (if j<2012 then (if j<1993 then (if j<1983 then (if j<1978 then (if j<1976 then (if j<1975 then [32, 52, 60, 62] else [0, 56, 60, 62]) else (if j<1977 then [8, 56, 60, 62] else [16, 56, 60, 62])) else (if j<1980 then (if j<1979 then [24, 56, 60, 62] else [32, 56, 60, 62]) else (if j<1981 then [40, 56, 60, 62] else (if j<1982 then [48, 56, 60, 62] else [56, 56, 60, 62])))) else (if j<1988 then (if j<1985 then (if j<1984 then [0, 60, 60, 62] else [4, 60, 60, 62]) else (if j<1986 then [8, 60, 60, 62] else (if j<1987 then [12, 60, 60, 62] else [16, 60, 60, 62]))) else (if j<1990 then (if j<1989 then [20, 60, 60, 62] else [24, 60, 60, 62]) else (if j<1991 then [28, 60, 60, 62] else (if j<1992 then [32, 60, 60, 62] else [36, 60, 60, 62]))))) else (if j<2002 then (if j<1997 then (if j<1995 then (if j<1994 then [40, 60, 60, 62] else [44, 60, 60, 62]) else (if j<1996 then [48, 60, 60, 62] else [52, 60, 60, 62])) else (if j<1999 then (if j<1998 then [56, 60, 60, 62] else [60, 60, 60, 62]) else (if j<2000 then [0, 0, 62, 62] else (if j<2001 then [0, 2, 62, 62] else [0, 4, 62, 62])))) else (if j<2007 then (if j<2004 then (if j<2003 then [0, 6, 62, 62] else [2, 6, 62, 62]) else (if j<2005 then [0, 8, 62, 62] else (if j<2006 then [0, 10, 62, 62] else [0, 12, 62, 62]))) else (if j<2009 then (if j<2008 then [4, 12, 62, 62] else [0, 14, 62, 62]) else (if j<2010 then [2, 14, 62, 62] else (if j<2011 then [4, 14, 62, 62] else [6, 14, 62, 62])))))) else (if j<2031 then (if j<2021 then (if j<2016 then (if j<2014 then (if j<2013 then [0, 16, 62, 62] else [0, 18, 62, 62]) else (if j<2015 then [0, 20, 62, 62] else [0, 22, 62, 62])) else (if j<2018 then (if j<2017 then [2, 22, 62, 62] else [0, 24, 62, 62]) else (if j<2019 then [0, 26, 62, 62] else (if j<2020 then [0, 28, 62, 62] else [4, 28, 62, 62])))) else (if j<2026 then (if j<2023 then (if j<2022 then [8, 28, 62, 62] else [12, 28, 62, 62]) else (if j<2024 then [0, 30, 62, 62] else (if j<2025 then [2, 30, 62, 62] else [4, 30, 62, 62]))) else (if j<2028 then (if j<2027 then [6, 30, 62, 62] else [8, 30, 62, 62]) else (if j<2029 then [10, 30, 62, 62] else (if j<2030 then [12, 30, 62, 62] else [14, 30, 62, 62]))))) else (if j<2040 then (if j<2035 then (if j<2033 then (if j<2032 then [0, 32, 62, 62] else [0, 34, 62, 62]) else (if j<2034 then [0, 36, 62, 62] else [0, 38, 62, 62])) else (if j<2037 then (if j<2036 then [2, 38, 62, 62] else [0, 40, 62, 62]) else (if j<2038 then [0, 42, 62, 62] else (if j<2039 then [0, 44, 62, 62] else [4, 44, 62, 62])))) else (if j<2045 then (if j<2042 then (if j<2041 then [0, 46, 62, 62] else [2, 46, 62, 62]) else (if j<2043 then [4, 46, 62, 62] else (if j<2044 then [6, 46, 62, 62] else [0, 48, 62, 62]))) else (if j<2047 then (if j<2046 then [32, 48, 62, 62] else [0, 50, 62, 62]) else (if j<2048 then [32, 50, 62, 62] else (if j<2049 then [0, 52, 62, 62] else [32, 52, 62, 62]))))))) else (if j<2088 then (if j<2069 then (if j<2059 then (if j<2054 then (if j<2052 then (if j<2051 then [0, 54, 62, 62] else [2, 54, 62, 62]) else (if j<2053 then [32, 54, 62, 62] else [34, 54, 62, 62])) else (if j<2056 then (if j<2055 then [0, 56, 62, 62] else [16, 56, 62, 62]) else (if j<2057 then [32, 56, 62, 62] else (if j<2058 then [48, 56, 62, 62] else [0, 58, 62, 62])))) else (if j<2064 then (if j<2061 then (if j<2060 then [16, 58, 62, 62] else [32, 58, 62, 62]) else (if j<2062 then [48, 58, 62, 62] else (if j<2063 then [0, 60, 62, 62] else [4, 60, 62, 62]))) else (if j<2066 then (if j<2065 then [8, 60, 62, 62] else [12, 60, 62, 62]) else (if j<2067 then [16, 60, 62, 62] else (if j<2068 then [20, 60, 62, 62] else [24, 60, 62, 62]))))) else (if j<2078 then (if j<2073 then (if j<2071 then (if j<2070 then [28, 60, 62, 62] else [32, 60, 62, 62]) else (if j<2072 then [36, 60, 62, 62] else [40, 60, 62, 62])) else (if j<2075 then (if j<2074 then [44, 60, 62, 62] else [48, 60, 62, 62]) else (if j<2076 then [52, 60, 62, 62] else (if j<2077 then [56, 60, 62, 62] else [60, 60, 62, 62])))) else (if j<2083 then (if j<2080 then (if j<2079 then [0, 62, 62, 62] else [2, 62, 62, 62]) else (if j<2081 then [4, 62, 62, 62] else (if j<2082 then [6, 62, 62, 62] else [8, 62, 62, 62]))) else (if j<2085 then (if j<2084 then [10, 62, 62, 62] else [12, 62, 62, 62]) else (if j<2086 then [14, 62, 62, 62] else (if j<2087 then [16, 62, 62, 62] else [18, 62, 62, 62])))))) else (if j<2107 then (if j<2097 then (if j<2092 then (if j<2090 then (if j<2089 then [20, 62, 62, 62] else [22, 62, 62, 62]) else (if j<2091 then [24, 62, 62, 62] else [26, 62, 62, 62])) else (if j<2094 then (if j<2093 then [28, 62, 62, 62] else [30, 62, 62, 62]) else (if j<2095 then [32, 62, 62, 62] else (if j<2096 then [34, 62, 62, 62] else [36, 62, 62, 62])))) else (if j<2102 then (if j<2099 then (if j<2098 then [38, 62, 62, 62] else [40, 62, 62, 62]) else (if j<2100 then [42, 62, 62, 62] else (if j<2101 then [44, 62, 62, 62] else [46, 62, 62, 62]))) else (if j<2104 then (if j<2103 then [48, 62, 62, 62] else [50, 62, 62, 62]) else (if j<2105 then [52, 62, 62, 62] else (if j<2106 then [54, 62, 62, 62] else [56, 62, 62, 62]))))) else (if j<2116 then (if j<2111 then (if j<2109 then (if j<2108 then [58, 62, 62, 62] else [60, 62, 62, 62]) else (if j<2110 then [62, 62, 62, 62] else [0, 0, 0, 63])) else (if j<2113 then (if j<2112 then [0, 0, 1, 63] else [0, 0, 2, 63]) else (if j<2114 then [0, 0, 3, 63] else (if j<2115 then [0, 1, 3, 63] else [0, 0, 4, 63])))) else (if j<2121 then (if j<2118 then (if j<2117 then [0, 0, 5, 63] else [0, 0, 6, 63]) else (if j<2119 then [0, 2, 6, 63] else (if j<2120 then [0, 0, 7, 63] else [0, 1, 7, 63]))) else (if j<2123 then (if j<2122 then [0, 2, 7, 63] else [0, 3, 7, 63]) else (if j<2124 then [1, 3, 7, 63] else (if j<2125 then [0, 0, 8, 63] else [0, 0, 9, 63]))))))))) else (if j<2278 then (if j<2202 then (if j<2164 then (if j<2145 then (if j<2135 then (if j<2130 then (if j<2128 then (if j<2127 then [0, 0, 10, 63] else [0, 0, 11, 63]) else (if j<2129 then [0, 1, 11, 63] else [0, 0, 12, 63])) else (if j<2132 then (if j<2131 then [0, 0, 13, 63] else [0, 0, 14, 63]) else (if j<2133 then [0, 2, 14, 63] else (if j<2134 then [0, 4, 14, 63] else [0, 6, 14, 63])))) else (if j<2140 then (if j<2137 then (if j<2136 then [2, 6, 14, 63] else [0, 0, 15, 63]) else (if j<2138 then [0, 1, 15, 63] else (if j<2139 then [0, 2, 15, 63] else [0, 3, 15, 63]))) else (if j<2142 then (if j<2141 then [1, 3, 15, 63] else [0, 4, 15, 63]) else (if j<2143 then [0, 5, 15, 63] else (if j<2144 then [0, 6, 15, 63] else [2, 6, 15, 63]))))) else (if j<2154 then (if j<2149 then (if j<2147 then (if j<2146 then [0, 7, 15, 63] else [1, 7, 15, 63]) else (if j<2148 then [2, 7, 15, 63] else [3, 7, 15, 63])) else (if j<2151 then (if j<2150 then [0, 0, 16, 63] else [0, 0, 17, 63]) else (if j<2152 then [0, 0, 18, 63] else (if j<2153 then [0, 0, 19, 63] else [0, 1, 19, 63])))) else (if j<2159 then (if j<2156 then (if j<2155 then [0, 0, 20, 63] else [0, 0, 21, 63]) else (if j<2157 then [0, 0, 22, 63] else (if j<2158 then [0, 2, 22, 63] else [0, 0, 23, 63]))) else (if j<2161 then (if j<2160 then [0, 1, 23, 63] else [0, 2, 23, 63]) else (if j<2162 then [0, 3, 23, 63] else (if j<2163 then [1, 3, 23, 63] else [0, 0, 24, 63])))))) else (if j<2183 then (if j<2173 then (if j<2168 then (if j<2166 then (if j<2165 then [0, 0, 25, 63] else [0, 0, 26, 63]) else (if j<2167 then [0, 0, 27, 63] else [0, 1, 27, 63])) else (if j<2170 then (if j<2169 then [0, 0, 28, 63] else [0, 8, 28, 63]) else (if j<2171 then [0, 0, 29, 63] else (if j<2172 then [0, 8, 29, 63] else [0, 0, 30, 63])))) else (if j<2178 then (if j<2175 then (if j<2174 then [0, 2, 30, 63] else [0, 4, 30, 63]) else (if j<2176 then [0, 6, 30, 63] else (if j<2177 then [2, 6, 30, 63] else [0, 8, 30, 63]))) else (if j<2180 then (if j<2179 then [0, 10, 30, 63] else [0, 12, 30, 63]) else (if j<2181 then [4, 12, 30, 63] else (if j<2182 then [0, 14, 30, 63] else [2, 14, 30, 63]))))) else (if j<2192 then (if j<2187 then (if j<2185 then (if j<2184 then [4, 14, 30, 63] else [6, 14, 30, 63]) else (if j<2186 then [0, 0, 31, 63] else [0, 1, 31, 63])) else (if j<2189 then (if j<2188 then [0, 2, 31, 63] else [0, 3, 31, 63]) else (if j<2190 then [1, 3, 31, 63] else (if j<2191 then [0, 4, 31, 63] else [0, 5, 31, 63])))) else (if j<2197 then (if j<2194 then (if j<2193 then [0, 6, 31, 63] else [2, 6, 31, 63]) else (if j<2195 then [0, 7, 31, 63] else (if j<2196 then [1, 7, 31, 63] else [2, 7, 31, 63]))) else (if j<2199 then (if j<2198 then [3, 7, 31, 63] else [0, 8, 31, 63]) else (if j<2200 then [0, 9, 31, 63] else (if j<2201 then [0, 10, 31, 63] else [0, 11, 31, 63]))))))) else (if j<2240 then (if j<2221 then (if j<2211 then (if j<2206 then (if j<2204 then (if j<2203 then [1, 11, 31, 63] else [0, 12, 31, 63]) else (if j<2205 then [0, 13, 31, 63] else [0, 14, 31, 63])) else (if j<2208 then (if j<2207 then [2, 14, 31, 63] else [4, 14, 31, 63]) else (if j<2209 then [6, 14, 31, 63] else (if j<2210 then [0, 15, 31, 63] else [1, 15, 31, 63])))) else (if j<2216 then (if j<2213 then (if j<2212 then [2, 15, 31, 63] else [3, 15, 31, 63]) else (if j<2214 then [4, 15, 31, 63] else (if j<2215 then [5, 15, 31, 63] else [6, 15, 31, 63]))) else (if j<2218 then (if j<2217 then [7, 15, 31, 63] else [0, 0, 32, 63]) else (if j<2219 then [0, 0, 33, 63] else (if j<2220 then [0, 0, 34, 63] else [0, 0, 35, 63]))))) else (if j<2230 then (if j<2225 then (if j<2223 then (if j<2222 then [0, 1, 35, 63] else [0, 0, 36, 63]) else (if j<2224 then [0, 0, 37, 63] else [0, 0, 38, 63])) else (if j<2227 then (if j<2226 then [0, 2, 38, 63] else [0, 0, 39, 63]) else (if j<2228 then [0, 1, 39, 63] else (if j<2229 then [0, 2, 39, 63] else [0, 3, 39, 63])))) else (if j<2235 then (if j<2232 then (if j<2231 then [1, 3, 39, 63] else [0, 0, 40, 63]) else (if j<2233 then [0, 0, 41, 63] else (if j<2234 then [0, 0, 42, 63] else [0, 0, 43, 63]))) else (if j<2237 then (if j<2236 then [0, 1, 43, 63] else [0, 0, 44, 63]) else (if j<2238 then [0, 0, 45, 63] else (if j<2239 then [0, 0, 46, 63] else [0, 2, 46, 63])))))) else (if j<2259 then (if j<2249 then (if j<2244 then (if j<2242 then (if j<2241 then [0, 4, 46, 63] else [0, 6, 46, 63]) else (if j<2243 then [2, 6, 46, 63] else [0, 0, 47, 63])) else (if j<2246 then (if j<2245 then [0, 1, 47, 63] else [0, 2, 47, 63]) else (if j<2247 then [0, 3, 47, 63] else (if j<2248 then [1, 3, 47, 63] else [0, 4, 47, 63])))) else (if j<2254 then (if j<2251 then (if j<2250 then [0, 5, 47, 63] else [0, 6, 47, 63]) else (if j<2252 then [2, 6, 47, 63] else (if j<2253 then [0, 7, 47, 63] else [1, 7, 47, 63]))) else (if j<2256 then (if j<2255 then [2, 7, 47, 63] else [3, 7, 47, 63]) else (if j<2257 then [0, 0, 48, 63] else (if j<2258 then [0, 32, 48, 63] else [0, 0, 49, 63]))))) else (if j<2268 then (if j<2263 then (if j<2261 then (if j<2260 then [0, 32, 49, 63] else [0, 0, 50, 63]) else (if j<2262 then [0, 32, 50, 63] else [0, 0, 51, 63])) else (if j<2265 then (if j<2264 then [0, 1, 51, 63] else [0, 32, 51, 63]) else (if j<2266 then [0, 33, 51, 63] else (if j<2267 then [0, 0, 52, 63] else [0, 32, 52, 63])))) else (if j<2273 then (if j<2270 then (if j<2269 then [0, 0, 53, 63] else [0, 32, 53, 63]) else (if j<2271 then [0, 0, 54, 63] else (if j<2272 then [0, 2, 54, 63] else [0, 32, 54, 63]))) else (if j<2275 then (if j<2274 then [0, 34, 54, 63] else [0, 0, 55, 63]) else (if j<2276 then [0, 1, 55, 63] else (if j<2277 then [0, 2, 55, 63] else [0, 3, 55, 63])))))))) else (if j<2354 then (if j<2316 then (if j<2297 then (if j<2287 then (if j<2282 then (if j<2280 then (if j<2279 then [1, 3, 55, 63] else [0, 32, 55, 63]) else (if j<2281 then [0, 33, 55, 63] else [0, 34, 55, 63])) else (if j<2284 then (if j<2283 then [0, 35, 55, 63] else [1, 35, 55, 63]) else (if j<2285 then [0, 0, 56, 63] else (if j<2286 then [0, 16, 56, 63] else [0, 32, 56, 63])))) else (if j<2292 then (if j<2289 then (if j<2288 then [0, 48, 56, 63] else [32, 48, 56, 63]) else (if j<2290 then [0, 0, 57, 63] else (if j<2291 then [0, 16, 57, 63] else [0, 32, 57, 63]))) else (if j<2294 then (if j<2293 then [0, 48, 57, 63] else [32, 48, 57, 63]) else (if j<2295 then [0, 0, 58, 63] else (if j<2296 then [0, 16, 58, 63] else [0, 32, 58, 63]))))) else (if j<2306 then (if j<2301 then (if j<2299 then (if j<2298 then [0, 48, 58, 63] else [32, 48, 58, 63]) else (if j<2300 then [0, 0, 59, 63] else [0, 1, 59, 63])) else (if j<2303 then (if j<2302 then [0, 16, 59, 63] else [0, 17, 59, 63]) else (if j<2304 then [0, 32, 59, 63] else (if j<2305 then [0, 33, 59, 63] else [0, 48, 59, 63])))) else (if j<2311 then (if j<2308 then (if j<2307 then [32, 48, 59, 63] else [0, 49, 59, 63]) else (if j<2309 then [32, 49, 59, 63] else (if j<2310 then [0, 0, 60, 63] else [0, 8, 60, 63]))) else (if j<2313 then (if j<2312 then [0, 16, 60, 63] else [0, 24, 60, 63]) else (if j<2314 then [0, 32, 60, 63] else (if j<2315 then [0, 40, 60, 63] else [0, 48, 60, 63])))))) else (if j<2335 then (if j<2325 then (if j<2320 then (if j<2318 then (if j<2317 then [32, 48, 60, 63] else [0, 56, 60, 63]) else (if j<2319 then [16, 56, 60, 63] else [32, 56, 60, 63])) else (if j<2322 then (if j<2321 then [48, 56, 60, 63] else [0, 0, 61, 63]) else (if j<2323 then [0, 8, 61, 63] else (if j<2324 then [0, 16, 61, 63] else [0, 24, 61, 63])))) else (if j<2330 then (if j<2327 then (if j<2326 then [0, 32, 61, 63] else [0, 40, 61, 63]) else (if j<2328 then [0, 48, 61, 63] else (if j<2329 then [32, 48, 61, 63] else [0, 56, 61, 63]))) else (if j<2332 then (if j<2331 then [16, 56, 61, 63] else [32, 56, 61, 63]) else (if j<2333 then [48, 56, 61, 63] else (if j<2334 then [0, 0, 62, 63] else [0, 2, 62, 63]))))) else (if j<2344 then (if j<2339 then (if j<2337 then (if j<2336 then [0, 4, 62, 63] else [0, 6, 62, 63]) else (if j<2338 then [2, 6, 62, 63] else [0, 8, 62, 63])) else (if j<2341 then (if j<2340 then [0, 10, 62, 63] else [0, 12, 62, 63]) else (if j<2342 then [4, 12, 62, 63] else (if j<2343 then [0, 14, 62, 63] else [2, 14, 62, 63])))) else (if j<2349 then (if j<2346 then (if j<2345 then [4, 14, 62, 63] else [6, 14, 62, 63]) else (if j<2347 then [0, 16, 62, 63] else (if j<2348 then [0, 18, 62, 63] else [0, 20, 62, 63]))) else (if j<2351 then (if j<2350 then [0, 22, 62, 63] else [2, 22, 62, 63]) else (if j<2352 then [0, 24, 62, 63] else (if j<2353 then [0, 26, 62, 63] else [0, 28, 62, 63]))))))) else (if j<2392 then (if j<2373 then (if j<2363 then (if j<2358 then (if j<2356 then (if j<2355 then [4, 28, 62, 63] else [8, 28, 62, 63]) else (if j<2357 then [12, 28, 62, 63] else [0, 30, 62, 63])) else (if j<2360 then (if j<2359 then [2, 30, 62, 63] else [4, 30, 62, 63]) else (if j<2361 then [6, 30, 62, 63] else (if j<2362 then [8, 30, 62, 63] else [10, 30, 62, 63])))) else (if j<2368 then (if j<2365 then (if j<2364 then [12, 30, 62, 63] else [14, 30, 62, 63]) else (if j<2366 then [0, 32, 62, 63] else (if j<2367 then [0, 34, 62, 63] else [0, 36, 62, 63]))) else (if j<2370 then (if j<2369 then [0, 38, 62, 63] else [2, 38, 62, 63]) else (if j<2371 then [0, 40, 62, 63] else (if j<2372 then [0, 42, 62, 63] else [0, 44, 62, 63]))))) else (if j<2382 then (if j<2377 then (if j<2375 then (if j<2374 then [4, 44, 62, 63] else [0, 46, 62, 63]) else (if j<2376 then [2, 46, 62, 63] else [4, 46, 62, 63])) else (if j<2379 then (if j<2378 then [6, 46, 62, 63] else [0, 48, 62, 63]) else (if j<2380 then [32, 48, 62, 63] else (if j<2381 then [0, 50, 62, 63] else [32, 50, 62, 63])))) else (if j<2387 then (if j<2384 then (if j<2383 then [0, 52, 62, 63] else [32, 52, 62, 63]) else (if j<2385 then [0, 54, 62, 63] else (if j<2386 then [2, 54, 62, 63] else [32, 54, 62, 63]))) else (if j<2389 then (if j<2388 then [34, 54, 62, 63] else [0, 56, 62, 63]) else (if j<2390 then [16, 56, 62, 63] else (if j<2391 then [32, 56, 62, 63] else [48, 56, 62, 63])))))) else (if j<2411 then (if j<2401 then (if j<2396 then (if j<2394 then (if j<2393 then [0, 58, 62, 63] else [16, 58, 62, 63]) else (if j<2395 then [32, 58, 62, 63] else [48, 58, 62, 63])) else (if j<2398 then (if j<2397 then [0, 60, 62, 63] else [4, 60, 62, 63]) else (if j<2399 then [8, 60, 62, 63] else (if j<2400 then [12, 60, 62, 63] else [16, 60, 62, 63])))) else (if j<2406 then (if j<2403 then (if j<2402 then [20, 60, 62, 63] else [24, 60, 62, 63]) else (if j<2404 then [28, 60, 62, 63] else (if j<2405 then [32, 60, 62, 63] else [36, 60, 62, 63]))) else (if j<2408 then (if j<2407 then [40, 60, 62, 63] else [44, 60, 62, 63]) else (if j<2409 then [48, 60, 62, 63] else (if j<2410 then [52, 60, 62, 63] else [56, 60, 62, 63]))))) else (if j<2420 then (if j<2415 then (if j<2413 then (if j<2412 then [60, 60, 62, 63] else [0, 62, 62, 63]) else (if j<2414 then [2, 62, 62, 63] else [4, 62, 62, 63])) else (if j<2417 then (if j<2416 then [6, 62, 62, 63] else [8, 62, 62, 63]) else (if j<2418 then [10, 62, 62, 63] else (if j<2419 then [12, 62, 62, 63] else [14, 62, 62, 63])))) else (if j<2425 then (if j<2422 then (if j<2421 then [16, 62, 62, 63] else [18, 62, 62, 63]) else (if j<2423 then [20, 62, 62, 63] else (if j<2424 then [22, 62, 62, 63] else [24, 62, 62, 63]))) else (if j<2427 then (if j<2426 then [26, 62, 62, 63] else [28, 62, 62, 63]) else (if j<2428 then [30, 62, 62, 63] else (if j<2429 then [32, 62, 62, 63] else [34, 62, 62, 63])))))))))))) else (if j<3645 then (if j<3037 then (if j<2733 then (if j<2581 then (if j<2505 then (if j<2467 then (if j<2448 then (if j<2439 then (if j<2434 then (if j<2432 then (if j<2431 then [36, 62, 62, 63] else [38, 62, 62, 63]) else (if j<2433 then [40, 62, 62, 63] else [42, 62, 62, 63])) else (if j<2436 then (if j<2435 then [44, 62, 62, 63] else [46, 62, 62, 63]) else (if j<2437 then [48, 62, 62, 63] else (if j<2438 then [50, 62, 62, 63] else [52, 62, 62, 63])))) else (if j<2443 then (if j<2441 then (if j<2440 then [54, 62, 62, 63] else [56, 62, 62, 63]) else (if j<2442 then [58, 62, 62, 63] else [60, 62, 62, 63])) else (if j<2445 then (if j<2444 then [62, 62, 62, 63] else [0, 0, 63, 63]) else (if j<2446 then [0, 1, 63, 63] else (if j<2447 then [0, 2, 63, 63] else [0, 3, 63, 63]))))) else (if j<2457 then (if j<2452 then (if j<2450 then (if j<2449 then [1, 3, 63, 63] else [0, 4, 63, 63]) else (if j<2451 then [0, 5, 63, 63] else [0, 6, 63, 63])) else (if j<2454 then (if j<2453 then [2, 6, 63, 63] else [0, 7, 63, 63]) else (if j<2455 then [1, 7, 63, 63] else (if j<2456 then [2, 7, 63, 63] else [3, 7, 63, 63])))) else (if j<2462 then (if j<2459 then (if j<2458 then [0, 8, 63, 63] else [0, 9, 63, 63]) else (if j<2460 then [0, 10, 63, 63] else (if j<2461 then [0, 11, 63, 63] else [1, 11, 63, 63]))) else (if j<2464 then (if j<2463 then [0, 12, 63, 63] else [0, 13, 63, 63]) else (if j<2465 then [0, 14, 63, 63] else (if j<2466 then [2, 14, 63, 63] else [4, 14, 63, 63])))))) else (if j<2486 then (if j<2476 then (if j<2471 then (if j<2469 then (if j<2468 then [6, 14, 63, 63] else [0, 15, 63, 63]) else (if j<2470 then [1, 15, 63, 63] else [2, 15, 63, 63])) else (if j<2473 then (if j<2472 then [3, 15, 63, 63] else [4, 15, 63, 63]) else (if j<2474 then [5, 15, 63, 63] else (if j<2475 then [6, 15, 63, 63] else [7, 15, 63, 63])))) else (if j<2481 then (if j<2478 then (if j<2477 then [0, 16, 63, 63] else [0, 17, 63, 63]) else (if j<2479 then [0, 18, 63, 63] else (if j<2480 then [0, 19, 63, 63] else [1, 19, 63, 63]))) else (if j<2483 then (if j<2482 then [0, 20, 63, 63] else [0, 21, 63, 63]) else (if j<2484 then [0, 22, 63, 63] else (if j<2485 then [2, 22, 63, 63] else [0, 23, 63, 63]))))) else (if j<2495 then (if j<2490 then (if j<2488 then (if j<2487 then [1, 23, 63, 63] else [2, 23, 63, 63]) else (if j<2489 then [3, 23, 63, 63] else [0, 24, 63, 63])) else (if j<2492 then (if j<2491 then [0, 25, 63, 63] else [0, 26, 63, 63]) else (if j<2493 then [0, 27, 63, 63] else (if j<2494 then [1, 27, 63, 63] else [0, 28, 63, 63])))) else (if j<2500 then (if j<2497 then (if j<2496 then [8, 28, 63, 63] else [0, 29, 63, 63]) else (if j<2498 then [8, 29, 63, 63] else (if j<2499 then [0, 30, 63, 63] else [2, 30, 63, 63]))) else (if j<2502 then (if j<2501 then [4, 30, 63, 63] else [6, 30, 63, 63]) else (if j<2503 then [8, 30, 63, 63] else (if j<2504 then [10, 30, 63, 63] else [12, 30, 63, 63]))))))) else (if j<2543 then (if j<2524 then (if j<2514 then (if j<2509 then (if j<2507 then (if j<2506 then [14, 30, 63, 63] else [0, 31, 63, 63]) else (if j<2508 then [1, 31, 63, 63] else [2, 31, 63, 63])) else (if j<2511 then (if j<2510 then [3, 31, 63, 63] else [4, 31, 63, 63]) else (if j<2512 then [5, 31, 63, 63] else (if j<2513 then [6, 31, 63, 63] else [7, 31, 63, 63])))) else (if j<2519 then (if j<2516 then (if j<2515 then [8, 31, 63, 63] else [9, 31, 63, 63]) else (if j<2517 then [10, 31, 63, 63] else (if j<2518 then [11, 31, 63, 63] else [12, 31, 63, 63]))) else (if j<2521 then (if j<2520 then [13, 31, 63, 63] else [14, 31, 63, 63]) else (if j<2522 then [15, 31, 63, 63] else (if j<2523 then [0, 32, 63, 63] else [0, 33, 63, 63]))))) else (if j<2533 then (if j<2528 then (if j<2526 then (if j<2525 then [0, 34, 63, 63] else [0, 35, 63, 63]) else (if j<2527 then [1, 35, 63, 63] else [0, 36, 63, 63])) else (if j<2530 then (if j<2529 then [0, 37, 63, 63] else [0, 38, 63, 63]) else (if j<2531 then [2, 38, 63, 63] else (if j<2532 then [0, 39, 63, 63] else [1, 39, 63, 63])))) else (if j<2538 then (if j<2535 then (if j<2534 then [2, 39, 63, 63] else [3, 39, 63, 63]) else (if j<2536 then [0, 40, 63, 63] else (if j<2537 then [0, 41, 63, 63] else [0, 42, 63, 63]))) else (if j<2540 then (if j<2539 then [0, 43, 63, 63] else [1, 43, 63, 63]) else (if j<2541 then [0, 44, 63, 63] else (if j<2542 then [0, 45, 63, 63] else [0, 46, 63, 63])))))) else (if j<2562 then (if j<2552 then (if j<2547 then (if j<2545 then (if j<2544 then [2, 46, 63, 63] else [4, 46, 63, 63]) else (if j<2546 then [6, 46, 63, 63] else [0, 47, 63, 63])) else (if j<2549 then (if j<2548 then [1, 47, 63, 63] else [2, 47, 63, 63]) else (if j<2550 then [3, 47, 63, 63] else (if j<2551 then [4, 47, 63, 63] else [5, 47, 63, 63])))) else (if j<2557 then (if j<2554 then (if j<2553 then [6, 47, 63, 63] else [7, 47, 63, 63]) else (if j<2555 then [0, 48, 63, 63] else (if j<2556 then [32, 48, 63, 63] else [0, 49, 63, 63]))) else (if j<2559 then (if j<2558 then [32, 49, 63, 63] else [0, 50, 63, 63]) else (if j<2560 then [32, 50, 63, 63] else (if j<2561 then [0, 51, 63, 63] else [1, 51, 63, 63]))))) else (if j<2571 then (if j<2566 then (if j<2564 then (if j<2563 then [32, 51, 63, 63] else [33, 51, 63, 63]) else (if j<2565 then [0, 52, 63, 63] else [32, 52, 63, 63])) else (if j<2568 then (if j<2567 then [0, 53, 63, 63] else [32, 53, 63, 63]) else (if j<2569 then [0, 54, 63, 63] else (if j<2570 then [2, 54, 63, 63] else [32, 54, 63, 63])))) else (if j<2576 then (if j<2573 then (if j<2572 then [34, 54, 63, 63] else [0, 55, 63, 63]) else (if j<2574 then [1, 55, 63, 63] else (if j<2575 then [2, 55, 63, 63] else [3, 55, 63, 63]))) else (if j<2578 then (if j<2577 then [32, 55, 63, 63] else [33, 55, 63, 63]) else (if j<2579 then [34, 55, 63, 63] else (if j<2580 then [35, 55, 63, 63] else [0, 56, 63, 63])))))))) else (if j<2657 then (if j<2619 then (if j<2600 then (if j<2590 then (if j<2585 then (if j<2583 then (if j<2582 then [16, 56, 63, 63] else [32, 56, 63, 63]) else (if j<2584 then [48, 56, 63, 63] else [0, 57, 63, 63])) else (if j<2587 then (if j<2586 then [16, 57, 63, 63] else [32, 57, 63, 63]) else (if j<2588 then [48, 57, 63, 63] else (if j<2589 then [0, 58, 63, 63] else [16, 58, 63, 63])))) else (if j<2595 then (if j<2592 then (if j<2591 then [32, 58, 63, 63] else [48, 58, 63, 63]) else (if j<2593 then [0, 59, 63, 63] else (if j<2594 then [1, 59, 63, 63] else [16, 59, 63, 63]))) else (if j<2597 then (if j<2596 then [17, 59, 63, 63] else [32, 59, 63, 63]) else (if j<2598 then [33, 59, 63, 63] else (if j<2599 then [48, 59, 63, 63] else [49, 59, 63, 63]))))) else (if j<2609 then (if j<2604 then (if j<2602 then (if j<2601 then [0, 60, 63, 63] else [8, 60, 63, 63]) else (if j<2603 then [16, 60, 63, 63] else [24, 60, 63, 63])) else (if j<2606 then (if j<2605 then [32, 60, 63, 63] else [40, 60, 63, 63]) else (if j<2607 then [48, 60, 63, 63] else (if j<2608 then [56, 60, 63, 63] else [0, 61, 63, 63])))) else (if j<2614 then (if j<2611 then (if j<2610 then [8, 61, 63, 63] else [16, 61, 63, 63]) else (if j<2612 then [24, 61, 63, 63] else (if j<2613 then [32, 61, 63, 63] else [40, 61, 63, 63]))) else (if j<2616 then (if j<2615 then [48, 61, 63, 63] else [56, 61, 63, 63]) else (if j<2617 then [0, 62, 63, 63] else (if j<2618 then [2, 62, 63, 63] else [4, 62, 63, 63])))))) else (if j<2638 then (if j<2628 then (if j<2623 then (if j<2621 then (if j<2620 then [6, 62, 63, 63] else [8, 62, 63, 63]) else (if j<2622 then [10, 62, 63, 63] else [12, 62, 63, 63])) else (if j<2625 then (if j<2624 then [14, 62, 63, 63] else [16, 62, 63, 63]) else (if j<2626 then [18, 62, 63, 63] else (if j<2627 then [20, 62, 63, 63] else [22, 62, 63, 63])))) else (if j<2633 then (if j<2630 then (if j<2629 then [24, 62, 63, 63] else [26, 62, 63, 63]) else (if j<2631 then [28, 62, 63, 63] else (if j<2632 then [30, 62, 63, 63] else [32, 62, 63, 63]))) else (if j<2635 then (if j<2634 then [34, 62, 63, 63] else [36, 62, 63, 63]) else (if j<2636 then [38, 62, 63, 63] else (if j<2637 then [40, 62, 63, 63] else [42, 62, 63, 63]))))) else (if j<2647 then (if j<2642 then (if j<2640 then (if j<2639 then [44, 62, 63, 63] else [46, 62, 63, 63]) else (if j<2641 then [48, 62, 63, 63] else [50, 62, 63, 63])) else (if j<2644 then (if j<2643 then [52, 62, 63, 63] else [54, 62, 63, 63]) else (if j<2645 then [56, 62, 63, 63] else (if j<2646 then [58, 62, 63, 63] else [60, 62, 63, 63])))) else (if j<2652 then (if j<2649 then (if j<2648 then [62, 62, 63, 63] else [0, 63, 63, 63]) else (if j<2650 then [1, 63, 63, 63] else (if j<2651 then [2, 63, 63, 63] else [3, 63, 63, 63]))) else (if j<2654 then (if j<2653 then [4, 63, 63, 63] else [5, 63, 63, 63]) else (if j<2655 then [6, 63, 63, 63] else (if j<2656 then [7, 63, 63, 63] else [8, 63, 63, 63]))))))) else (if j<2695 then (if j<2676 then (if j<2666 then (if j<2661 then (if j<2659 then (if j<2658 then [9, 63, 63, 63] else [10, 63, 63, 63]) else (if j<2660 then [11, 63, 63, 63] else [12, 63, 63, 63])) else (if j<2663 then (if j<2662 then [13, 63, 63, 63] else [14, 63, 63, 63]) else (if j<2664 then [15, 63, 63, 63] else (if j<2665 then [16, 63, 63, 63] else [17, 63, 63, 63])))) else (if j<2671 then (if j<2668 then (if j<2667 then [18, 63, 63, 63] else [19, 63, 63, 63]) else (if j<2669 then [20, 63, 63, 63] else (if j<2670 then [21, 63, 63, 63] else [22, 63, 63, 63]))) else (if j<2673 then (if j<2672 then [23, 63, 63, 63] else [24, 63, 63, 63]) else (if j<2674 then [25, 63, 63, 63] else (if j<2675 then [26, 63, 63, 63] else [27, 63, 63, 63]))))) else (if j<2685 then (if j<2680 then (if j<2678 then (if j<2677 then [28, 63, 63, 63] else [29, 63, 63, 63]) else (if j<2679 then [30, 63, 63, 63] else [31, 63, 63, 63])) else (if j<2682 then (if j<2681 then [32, 63, 63, 63] else [33, 63, 63, 63]) else (if j<2683 then [34, 63, 63, 63] else (if j<2684 then [35, 63, 63, 63] else [36, 63, 63, 63])))) else (if j<2690 then (if j<2687 then (if j<2686 then [37, 63, 63, 63] else [38, 63, 63, 63]) else (if j<2688 then [39, 63, 63, 63] else (if j<2689 then [40, 63, 63, 63] else [41, 63, 63, 63]))) else (if j<2692 then (if j<2691 then [42, 63, 63, 63] else [43, 63, 63, 63]) else (if j<2693 then [44, 63, 63, 63] else (if j<2694 then [45, 63, 63, 63] else [46, 63, 63, 63])))))) else (if j<2714 then (if j<2704 then (if j<2699 then (if j<2697 then (if j<2696 then [47, 63, 63, 63] else [48, 63, 63, 63]) else (if j<2698 then [49, 63, 63, 63] else [50, 63, 63, 63])) else (if j<2701 then (if j<2700 then [51, 63, 63, 63] else [52, 63, 63, 63]) else (if j<2702 then [53, 63, 63, 63] else (if j<2703 then [54, 63, 63, 63] else [55, 63, 63, 63])))) else (if j<2709 then (if j<2706 then (if j<2705 then [56, 63, 63, 63] else [57, 63, 63, 63]) else (if j<2707 then [58, 63, 63, 63] else (if j<2708 then [59, 63, 63, 63] else [60, 63, 63, 63]))) else (if j<2711 then (if j<2710 then [61, 63, 63, 63] else [62, 63, 63, 63]) else (if j<2712 then [63, 63, 63, 63] else (if j<2713 then [0, 0, 0, 0, 0] else [0, 0, 0, 0, 1]))))) else (if j<2723 then (if j<2718 then (if j<2716 then (if j<2715 then [0, 0, 0, 0, 2] else [0, 0, 0, 0, 3]) else (if j<2717 then [0, 0, 0, 1, 3] else [0, 0, 0, 0, 4])) else (if j<2720 then (if j<2719 then [0, 0, 0, 0, 5] else [0, 0, 0, 0, 6]) else (if j<2721 then [0, 0, 0, 2, 6] else (if j<2722 then [0, 0, 0, 0, 7] else [0, 0, 0, 1, 7])))) else (if j<2728 then (if j<2725 then (if j<2724 then [0, 0, 0, 2, 7] else [0, 0, 0, 3, 7]) else (if j<2726 then [0, 0, 1, 3, 7] else (if j<2727 then [0, 0, 0, 0, 8] else [0, 0, 0, 0, 9]))) else (if j<2730 then (if j<2729 then [0, 0, 0, 0, 10] else [0, 0, 0, 0, 11]) else (if j<2731 then [0, 0, 0, 1, 11] else (if j<2732 then [0, 0, 0, 0, 12] else [0, 0, 0, 4, 12]))))))))) else (if j<2885 then (if j<2809 then (if j<2771 then (if j<2752 then (if j<2742 then (if j<2737 then (if j<2735 then (if j<2734 then [0, 0, 0, 0, 13] else [0, 0, 0, 4, 13]) else (if j<2736 then [0, 0, 0, 0, 14] else [0, 0, 0, 2, 14])) else (if j<2739 then (if j<2738 then [0, 0, 0, 4, 14] else [0, 0, 0, 6, 14]) else (if j<2740 then [0, 0, 2, 6, 14] else (if j<2741 then [0, 0, 0, 0, 15] else [0, 0, 0, 1, 15])))) else (if j<2747 then (if j<2744 then (if j<2743 then [0, 0, 0, 2, 15] else [0, 0, 0, 3, 15]) else (if j<2745 then [0, 0, 1, 3, 15] else (if j<2746 then [0, 0, 0, 4, 15] else [0, 0, 0, 5, 15]))) else (if j<2749 then (if j<2748 then [0, 0, 0, 6, 15] else [0, 0, 2, 6, 15]) else (if j<2750 then [0, 0, 0, 7, 15] else (if j<2751 then [0, 0, 1, 7, 15] else [0, 0, 2, 7, 15]))))) else (if j<2761 then (if j<2756 then (if j<2754 then (if j<2753 then [0, 0, 3, 7, 15] else [0, 1, 3, 7, 15]) else (if j<2755 then [0, 0, 0, 0, 16] else [0, 0, 0, 0, 17])) else (if j<2758 then (if j<2757 then [0, 0, 0, 0, 18] else [0, 0, 0, 0, 19]) else (if j<2759 then [0, 0, 0, 1, 19] else (if j<2760 then [0, 0, 0, 0, 20] else [0, 0, 0, 0, 21])))) else (if j<2766 then (if j<2763 then (if j<2762 then [0, 0, 0, 0, 22] else [0, 0, 0, 2, 22]) else (if j<2764 then [0, 0, 0, 0, 23] else (if j<2765 then [0, 0, 0, 1, 23] else [0, 0, 0, 2, 23]))) else (if j<2768 then (if j<2767 then [0, 0, 0, 3, 23] else [0, 0, 1, 3, 23]) else (if j<2769 then [0, 0, 0, 0, 24] else (if j<2770 then [0, 0, 0, 8, 24] else [0, 0, 0, 0, 25])))))) else (if j<2790 then (if j<2780 then (if j<2775 then (if j<2773 then (if j<2772 then [0, 0, 0, 8, 25] else [0, 0, 0, 0, 26]) else (if j<2774 then [0, 0, 0, 8, 26] else [0, 0, 0, 0, 27])) else (if j<2777 then (if j<2776 then [0, 0, 0, 1, 27] else [0, 0, 0, 8, 27]) else (if j<2778 then [0, 0, 0, 9, 27] else (if j<2779 then [0, 0, 0, 0, 28] else [0, 0, 0, 4, 28])))) else (if j<2785 then (if j<2782 then (if j<2781 then [0, 0, 0, 8, 28] else [0, 0, 0, 12, 28]) else (if j<2783 then [0, 0, 4, 12, 28] else (if j<2784 then [0, 0, 0, 0, 29] else [0, 0, 0, 4, 29]))) else (if j<2787 then (if j<2786 then [0, 0, 0, 8, 29] else [0, 0, 0, 12, 29]) else (if j<2788 then [0, 0, 0, 0, 30] else (if j<2789 then [0, 0, 0, 2, 30] else [0, 0, 0, 4, 30]))))) else (if j<2799 then (if j<2794 then (if j<2792 then (if j<2791 then [0, 0, 0, 6, 30] else [0, 0, 2, 6, 30]) else (if j<2793 then [0, 0, 0, 8, 30] else [0, 0, 0, 10, 30])) else (if j<2796 then (if j<2795 then [0, 0, 0, 12, 30] else [0, 0, 4, 12, 30]) else (if j<2797 then [0, 0, 0, 14, 30] else (if j<2798 then [0, 0, 2, 14, 30] else [0, 0, 4, 14, 30])))) else (if j<2804 then (if j<2801 then (if j<2800 then [0, 0, 6, 14, 30] else [0, 2, 6, 14, 30]) else (if j<2802 then [0, 0, 0, 0, 31] else (if j<2803 then [0, 0, 0, 1, 31] else [0, 0, 0, 2, 31]))) else (if j<2806 then (if j<2805 then [0, 0, 0, 3, 31] else [0, 0, 1, 3, 31]) else (if j<2807 then [0, 0, 0, 4, 31] else (if j<2808 then [0, 0, 0, 5, 31] else [0, 0, 0, 6, 31]))))))) else (if j<2847 then (if j<2828 then (if j<2818 then (if j<2813 then (if j<2811 then (if j<2810 then [0, 0, 2, 6, 31] else [0, 0, 0, 7, 31]) else (if j<2812 then [0, 0, 1, 7, 31] else [0, 0, 2, 7, 31])) else (if j<2815 then (if j<2814 then [0, 0, 3, 7, 31] else [0, 1, 3, 7, 31]) else (if j<2816 then [0, 0, 0, 8, 31] else (if j<2817 then [0, 0, 0, 9, 31] else [0, 0, 0, 10, 31])))) else (if j<2823 then (if j<2820 then (if j<2819 then [0, 0, 0, 11, 31] else [0, 0, 1, 11, 31]) else (if j<2821 then [0, 0, 0, 12, 31] else (if j<2822 then [0, 0, 0, 13, 31] else [0, 0, 0, 14, 31]))) else (if j<2825 then (if j<2824 then [0, 0, 2, 14, 31] else [0, 0, 4, 14, 31]) else (if j<2826 then [0, 0, 6, 14, 31] else (if j<2827 then [0, 2, 6, 14, 31] else [0, 0, 0, 15, 31]))))) else (if j<2837 then (if j<2832 then (if j<2830 then (if j<2829 then [0, 0, 1, 15, 31] else [0, 0, 2, 15, 31]) else (if j<2831 then [0, 0, 3, 15, 31] else [0, 1, 3, 15, 31])) else (if j<2834 then (if j<2833 then [0, 0, 4, 15, 31] else [0, 0, 5, 15, 31]) else (if j<2835 then [0, 0, 6, 15, 31] else (if j<2836 then [0, 2, 6, 15, 31] else [0, 0, 7, 15, 31])))) else (if j<2842 then (if j<2839 then (if j<2838 then [0, 1, 7, 15, 31] else [0, 2, 7, 15, 31]) else (if j<2840 then [0, 3, 7, 15, 31] else (if j<2841 then [1, 3, 7, 15, 31] else [0, 0, 0, 0, 32]))) else (if j<2844 then (if j<2843 then [0, 0, 0, 32, 32] else [0, 0, 32, 32, 32]) else (if j<2845 then [0, 32, 32, 32, 32] else (if j<2846 then [32, 32, 32, 32, 32] else [0, 0, 0, 0, 33])))))) else (if j<2866 then (if j<2856 then (if j<2851 then (if j<2849 then (if j<2848 then [0, 0, 0, 32, 33] else [0, 0, 32, 32, 33]) else (if j<2850 then [0, 32, 32, 32, 33] else [32, 32, 32, 32, 33])) else (if j<2853 then (if j<2852 then [0, 0, 0, 0, 34] else [0, 0, 0, 32, 34]) else (if j<2854 then [0, 0, 32, 32, 34] else (if j<2855 then [0, 32, 32, 32, 34] else [0, 0, 0, 0, 35])))) else (if j<2861 then (if j<2858 then (if j<2857 then [0, 0, 0, 1, 35] else [0, 0, 0, 32, 35]) else (if j<2859 then [0, 0, 32, 32, 35] else (if j<2860 then [0, 32, 32, 32, 35] else [0, 0, 0, 33, 35]))) else (if j<2863 then (if j<2862 then [0, 0, 32, 33, 35] else [0, 32, 32, 33, 35]) else (if j<2864 then [0, 0, 0, 0, 36] else (if j<2865 then [0, 0, 0, 32, 36] else [0, 0, 32, 32, 36]))))) else (if j<2875 then (if j<2870 then (if j<2868 then (if j<2867 then [0, 0, 0, 0, 37] else [0, 0, 0, 32, 37]) else (if j<2869 then [0, 0, 32, 32, 37] else [0, 0, 0, 0, 38])) else (if j<2872 then (if j<2871 then [0, 0, 0, 2, 38] else [0, 0, 0, 32, 38]) else (if j<2873 then [0, 0, 32, 32, 38] else (if j<2874 then [0, 0, 0, 34, 38] else [0, 0, 32, 34, 38])))) else (if j<2880 then (if j<2877 then (if j<2876 then [0, 0, 0, 0, 39] else [0, 0, 0, 1, 39]) else (if j<2878 then [0, 0, 0, 2, 39] else (if j<2879 then [0, 0, 0, 3, 39] else [0, 0, 1, 3, 39]))) else (if j<2882 then (if j<2881 then [0, 0, 0, 32, 39] else [0, 0, 32, 32, 39]) else (if j<2883 then [0, 0, 0, 33, 39] else (if j<2884 then [0, 0, 32, 33, 39] else [0, 0, 0, 34, 39])))))))) else (if j<2961 then (if j<2923 then (if j<2904 then (if j<2894 then (if j<2889 then (if j<2887 then (if j<2886 then [0, 0, 32, 34, 39] else [0, 0, 0, 35, 39]) else (if j<2888 then [0, 0, 1, 35, 39] else [0, 0, 32, 35, 39])) else (if j<2891 then (if j<2890 then [0, 0, 33, 35, 39] else [0, 0, 0, 0, 40]) else (if j<2892 then [0, 0, 0, 32, 40] else (if j<2893 then [0, 0, 0, 0, 41] else [0, 0, 0, 32, 41])))) else (if j<2899 then (if j<2896 then (if j<2895 then [0, 0, 0, 0, 42] else [0, 0, 0, 32, 42]) else (if j<2897 then [0, 0, 0, 0, 43] else (if j<2898 then [0, 0, 0, 1, 43] else [0, 0, 0, 32, 43]))) else (if j<2901 then (if j<2900 then [0, 0, 0, 33, 43] else [0, 0, 0, 0, 44]) else (if j<2902 then [0, 0, 0, 4, 44] else (if j<2903 then [0, 0, 0, 32, 44] else [0, 0, 0, 36, 44]))))) else (if j<2913 then (if j<2908 then (if j<2906 then (if j<2905 then [0, 0, 0, 0, 45] else [0, 0, 0, 4, 45]) else (if j<2907 then [0, 0, 0, 32, 45] else [0, 0, 0, 36, 45])) else (if j<2910 then (if j<2909 then [0, 0, 0, 0, 46] else [0, 0, 0, 2, 46]) else (if j<2911 then [0, 0, 0, 4, 46] else (if j<2912 then [0, 0, 0, 6, 46] else [0, 0, 2, 6, 46])))) else (if j<2918 then (if j<2915 then (if j<2914 then [0, 0, 0, 32, 46] else [0, 0, 0, 34, 46]) else (if j<2916 then [0, 0, 0, 36, 46] else (if j<2917 then [0, 0, 0, 38, 46] else [0, 0, 2, 38, 46]))) else (if j<2920 then (if j<2919 then [0, 0, 0, 0, 47] else [0, 0, 0, 1, 47]) else (if j<2921 then [0, 0, 0, 2, 47] else (if j<2922 then [0, 0, 0, 3, 47] else [0, 0, 1, 3, 47])))))) else (if j<2942 then (if j<2932 then (if j<2927 then (if j<2925 then (if j<2924 then [0, 0, 0, 4, 47] else [0, 0, 0, 5, 47]) else (if j<2926 then [0, 0, 0, 6, 47] else [0, 0, 2, 6, 47])) else (if j<2929 then (if j<2928 then [0, 0, 0, 7, 47] else [0, 0, 1, 7, 47]) else (if j<2930 then [0, 0, 2, 7, 47] else (if j<2931 then [0, 0, 3, 7, 47] else [0, 1, 3, 7, 47])))) else (if j<2937 then (if j<2934 then (if j<2933 then [0, 0, 0, 32, 47] else [0, 0, 0, 33, 47]) else (if j<2935 then [0, 0, 0, 34, 47] else (if j<2936 then [0, 0, 0, 35, 47] else [0, 0, 1, 35, 47]))) else (if j<2939 then (if j<2938 then [0, 0, 0, 36, 47] else [0, 0, 0, 37, 47]) else (if j<2940 then [0, 0, 0, 38, 47] else (if j<2941 then [0, 0, 2, 38, 47] else [0, 0, 0, 39, 47]))))) else (if j<2951 then (if j<2946 then (if j<2944 then (if j<2943 then [0, 0, 1, 39, 47] else [0, 0, 2, 39, 47]) else (if j<2945 then [0, 0, 3, 39, 47] else [0, 1, 3, 39, 47])) else (if j<2948 then (if j<2947 then [0, 0, 0, 0, 48] else [0, 0, 0, 16, 48]) else (if j<2949 then [0, 0, 0, 32, 48] else (if j<2950 then [0, 0, 32, 32, 48] else [0, 32, 32, 32, 48])))) else (if j<2956 then (if j<2953 then (if j<2952 then [32, 32, 32, 32, 48] else [0, 0, 0, 48, 48]) else (if j<2954 then [0, 0, 16, 48, 48] else (if j<2955 then [0, 0, 32, 48, 48] else [0, 32, 32, 48, 48]))) else (if j<2958 then (if j<2957 then [32, 32, 32, 48, 48] else [0, 0, 48, 48, 48]) else (if j<2959 then [0, 16, 48, 48, 48] else (if j<2960 then [0, 32, 48, 48, 48] else [32, 32, 48, 48, 48]))))))) else (if j<2999 then (if j<2980 then (if j<2970 then (if j<2965 then (if j<2963 then (if j<2962 then [0, 48, 48, 48, 48] else [16, 48, 48, 48, 48]) else (if j<2964 then [32, 48, 48, 48, 48] else [48, 48, 48, 48, 48])) else (if j<2967 then (if j<2966 then [0, 0, 0, 0, 49] else [0, 0, 0, 16, 49]) else (if j<2968 then [0, 0, 0, 32, 49] else (if j<2969 then [0, 0, 32, 32, 49] else [0, 32, 32, 32, 49])))) else (if j<2975 then (if j<2972 then (if j<2971 then [32, 32, 32, 32, 49] else [0, 0, 0, 48, 49]) else (if j<2973 then [0, 0, 16, 48, 49] else (if j<2974 then [0, 0, 32, 48, 49] else [0, 32, 32, 48, 49]))) else (if j<2977 then (if j<2976 then [32, 32, 32, 48, 49] else [0, 0, 48, 48, 49]) else (if j<2978 then [0, 16, 48, 48, 49] else (if j<2979 then [0, 32, 48, 48, 49] else [32, 32, 48, 48, 49]))))) else (if j<2989 then (if j<2984 then (if j<2982 then (if j<2981 then [0, 48, 48, 48, 49] else [32, 48, 48, 48, 49]) else (if j<2983 then [0, 0, 0, 0, 50] else [0, 0, 0, 16, 50])) else (if j<2986 then (if j<2985 then [0, 0, 0, 32, 50] else [0, 0, 32, 32, 50]) else (if j<2987 then [0, 32, 32, 32, 50] else (if j<2988 then [0, 0, 0, 48, 50] else [0, 0, 16, 48, 50])))) else (if j<2994 then (if j<2991 then (if j<2990 then [0, 0, 32, 48, 50] else [0, 32, 32, 48, 50]) else (if j<2992 then [0, 0, 48, 48, 50] else (if j<2993 then [0, 32, 48, 48, 50] else [0, 0, 0, 0, 51]))) else (if j<2996 then (if j<2995 then [0, 0, 0, 1, 51] else [0, 0, 0, 16, 51]) else (if j<2997 then [0, 0, 0, 17, 51] else (if j<2998 then [0, 0, 0, 32, 51] else [0, 0, 32, 32, 51])))))) else (if j<3018 then (if j<3008 then (if j<3003 then (if j<3001 then (if j<3000 then [0, 32, 32, 32, 51] else [0, 0, 0, 33, 51]) else (if j<3002 then [0, 0, 32, 33, 51] else [0, 32, 32, 33, 51])) else (if j<3005 then (if j<3004 then [0, 0, 0, 48, 51] else [0, 0, 16, 48, 51]) else (if j<3006 then [0, 0, 32, 48, 51] else (if j<3007 then [0, 32, 32, 48, 51] else [0, 0, 48, 48, 51])))) else (if j<3013 then (if j<3010 then (if j<3009 then [0, 32, 48, 48, 51] else [0, 0, 0, 49, 51]) else (if j<3011 then [0, 0, 16, 49, 51] else (if j<3012 then [0, 0, 32, 49, 51] else [0, 32, 32, 49, 51]))) else (if j<3015 then (if j<3014 then [0, 0, 48, 49, 51] else [0, 32, 48, 49, 51]) else (if j<3016 then [0, 0, 0, 0, 52] else (if j<3017 then [0, 0, 0, 16, 52] else [0, 0, 0, 32, 52]))))) else (if j<3027 then (if j<3022 then (if j<3020 then (if j<3019 then [0, 0, 32, 32, 52] else [0, 0, 0, 48, 52]) else (if j<3021 then [0, 0, 32, 48, 52] else [0, 0, 0, 0, 53])) else (if j<3024 then (if j<3023 then [0, 0, 0, 16, 53] else [0, 0, 0, 32, 53]) else (if j<3025 then [0, 0, 32, 32, 53] else (if j<3026 then [0, 0, 0, 48, 53] else [0, 0, 32, 48, 53])))) else (if j<3032 then (if j<3029 then (if j<3028 then [0, 0, 0, 0, 54] else [0, 0, 0, 2, 54]) else (if j<3030 then [0, 0, 0, 16, 54] else (if j<3031 then [0, 0, 0, 18, 54] else [0, 0, 0, 32, 54]))) else (if j<3034 then (if j<3033 then [0, 0, 32, 32, 54] else [0, 0, 0, 34, 54]) else (if j<3035 then [0, 0, 32, 34, 54] else (if j<3036 then [0, 0, 0, 48, 54] else [0, 0, 32, 48, 54])))))))))) else (if j<3341 then (if j<3189 then (if j<3113 then (if j<3075 then (if j<3056 then (if j<3046 then (if j<3041 then (if j<3039 then (if j<3038 then [0, 0, 0, 50, 54] else [0, 0, 32, 50, 54]) else (if j<3040 then [0, 0, 0, 0, 55] else [0, 0, 0, 1, 55])) else (if j<3043 then (if j<3042 then [0, 0, 0, 2, 55] else [0, 0, 0, 3, 55]) else (if j<3044 then [0, 0, 1, 3, 55] else (if j<3045 then [0, 0, 0, 16, 55] else [0, 0, 0, 17, 55])))) else (if j<3051 then (if j<3048 then (if j<3047 then [0, 0, 0, 18, 55] else [0, 0, 0, 19, 55]) else (if j<3049 then [0, 0, 1, 19, 55] else (if j<3050 then [0, 0, 0, 32, 55] else [0, 0, 32, 32, 55]))) else (if j<3053 then (if j<3052 then [0, 0, 0, 33, 55] else [0, 0, 32, 33, 55]) else (if j<3054 then [0, 0, 0, 34, 55] else (if j<3055 then [0, 0, 32, 34, 55] else [0, 0, 0, 35, 55]))))) else (if j<3065 then (if j<3060 then (if j<3058 then (if j<3057 then [0, 0, 1, 35, 55] else [0, 0, 32, 35, 55]) else (if j<3059 then [0, 0, 33, 35, 55] else [0, 0, 0, 48, 55])) else (if j<3062 then (if j<3061 then [0, 0, 32, 48, 55] else [0, 0, 0, 49, 55]) else (if j<3063 then [0, 0, 32, 49, 55] else (if j<3064 then [0, 0, 0, 50, 55] else [0, 0, 32, 50, 55])))) else (if j<3070 then (if j<3067 then (if j<3066 then [0, 0, 0, 51, 55] else [0, 0, 1, 51, 55]) else (if j<3068 then [0, 0, 32, 51, 55] else (if j<3069 then [0, 0, 33, 51, 55] else [0, 0, 0, 0, 56]))) else (if j<3072 then (if j<3071 then [0, 0, 0, 8, 56] else [0, 0, 0, 16, 56]) else (if j<3073 then [0, 0, 0, 24, 56] else (if j<3074 then [0, 0, 8, 24, 56] else [0, 0, 0, 32, 56])))))) else (if j<3094 then (if j<3084 then (if j<3079 then (if j<3077 then (if j<3076 then [0, 0, 0, 40, 56] else [0, 0, 0, 48, 56]) else (if j<3078 then [0, 0, 16, 48, 56] else [0, 0, 32, 48, 56])) else (if j<3081 then (if j<3080 then [0, 32, 32, 48, 56] else [32, 32, 32, 48, 56]) else (if j<3082 then [0, 0, 48, 48, 56] else (if j<3083 then [0, 16, 48, 48, 56] else [0, 32, 48, 48, 56])))) else (if j<3089 then (if j<3086 then (if j<3085 then [32, 32, 48, 48, 56] else [0, 48, 48, 48, 56]) else (if j<3087 then [16, 48, 48, 48, 56] else (if j<3088 then [32, 48, 48, 48, 56] else [48, 48, 48, 48, 56]))) else (if j<3091 then (if j<3090 then [0, 0, 0, 56, 56] else [0, 0, 8, 56, 56]) else (if j<3092 then [0, 0, 16, 56, 56] else (if j<3093 then [0, 0, 24, 56, 56] else [0, 8, 24, 56, 56]))))) else (if j<3103 then (if j<3098 then (if j<3096 then (if j<3095 then [0, 0, 32, 56, 56] else [0, 0, 40, 56, 56]) else (if j<3097 then [0, 0, 48, 56, 56] else [0, 16, 48, 56, 56])) else (if j<3100 then (if j<3099 then [0, 32, 48, 56, 56] else [32, 32, 48, 56, 56]) else (if j<3101 then [0, 48, 48, 56, 56] else (if j<3102 then [16, 48, 48, 56, 56] else [32, 48, 48, 56, 56])))) else (if j<3108 then (if j<3105 then (if j<3104 then [48, 48, 48, 56, 56] else [0, 0, 56, 56, 56]) else (if j<3106 then [0, 8, 56, 56, 56] else (if j<3107 then [0, 16, 56, 56, 56] else [0, 24, 56, 56, 56]))) else (if j<3110 then (if j<3109 then [8, 24, 56, 56, 56] else [0, 32, 56, 56, 56]) else (if j<3111 then [0, 40, 56, 56, 56] else (if j<3112 then [0, 48, 56, 56, 56] else [16, 48, 56, 56, 56]))))))) else (if j<3151 then (if j<3132 then (if j<3122 then (if j<3117 then (if j<3115 then (if j<3114 then [32, 48, 56, 56, 56] else [48, 48, 56, 56, 56]) else (if j<3116 then [0, 56, 56, 56, 56] else [8, 56, 56, 56, 56])) else (if j<3119 then (if j<3118 then [16, 56, 56, 56, 56] else [24, 56, 56, 56, 56]) else (if j<3120 then [32, 56, 56, 56, 56] else (if j<3121 then [40, 56, 56, 56, 56] else [48, 56, 56, 56, 56])))) else (if j<3127 then (if j<3124 then (if j<3123 then [56, 56, 56, 56, 56] else [0, 0, 0, 0, 57]) else (if j<3125 then [0, 0, 0, 8, 57] else (if j<3126 then [0, 0, 0, 16, 57] else [0, 0, 0, 24, 57]))) else (if j<3129 then (if j<3128 then [0, 0, 8, 24, 57] else [0, 0, 0, 32, 57]) else (if j<3130 then [0, 0, 0, 40, 57] else (if j<3131 then [0, 0, 0, 48, 57] else [0, 0, 16, 48, 57]))))) else (if j<3141 then (if j<3136 then (if j<3134 then (if j<3133 then [0, 0, 32, 48, 57] else [0, 32, 32, 48, 57]) else (if j<3135 then [32, 32, 32, 48, 57] else [0, 0, 48, 48, 57])) else (if j<3138 then (if j<3137 then [0, 16, 48, 48, 57] else [0, 32, 48, 48, 57]) else (if j<3139 then [32, 32, 48, 48, 57] else (if j<3140 then [0, 48, 48, 48, 57] else [32, 48, 48, 48, 57])))) else (if j<3146 then (if j<3143 then (if j<3142 then [0, 0, 0, 56, 57] else [0, 0, 8, 56, 57]) else (if j<3144 then [0, 0, 16, 56, 57] else (if j<3145 then [0, 0, 24, 56, 57] else [0, 0, 32, 56, 57]))) else (if j<3148 then (if j<3147 then [0, 0, 40, 56, 57] else [0, 0, 48, 56, 57]) else (if j<3149 then [0, 16, 48, 56, 57] else (if j<3150 then [0, 32, 48, 56, 57] else [32, 32, 48, 56, 57])))))) else (if j<3170 then (if j<3160 then (if j<3155 then (if j<3153 then (if j<3152 then [0, 48, 48, 56, 57] else [32, 48, 48, 56, 57]) else (if j<3154 then [0, 0, 56, 56, 57] else [0, 16, 56, 56, 57])) else (if j<3157 then (if j<3156 then [0, 32, 56, 56, 57] else [0, 48, 56, 56, 57]) else (if j<3158 then [32, 48, 56, 56, 57] else (if j<3159 then [0, 0, 0, 0, 58] else [0, 0, 0, 8, 58])))) else (if j<3165 then (if j<3162 then (if j<3161 then [0, 0, 0, 16, 58] else [0, 0, 0, 24, 58]) else (if j<3163 then [0, 0, 0, 32, 58] else (if j<3164 then [0, 0, 0, 40, 58] else [0, 0, 0, 48, 58]))) else (if j<3167 then (if j<3166 then [0, 0, 16, 48, 58] else [0, 0, 32, 48, 58]) else (if j<3168 then [0, 32, 32, 48, 58] else (if j<3169 then [0, 0, 48, 48, 58] else [0, 32, 48, 48, 58]))))) else (if j<3179 then (if j<3174 then (if j<3172 then (if j<3171 then [0, 0, 0, 56, 58] else [0, 0, 16, 56, 58]) else (if j<3173 then [0, 0, 32, 56, 58] else [0, 0, 48, 56, 58])) else (if j<3176 then (if j<3175 then [0, 32, 48, 56, 58] else [0, 0, 0, 0, 59]) else (if j<3177 then [0, 0, 0, 1, 59] else (if j<3178 then [0, 0, 0, 8, 59] else [0, 0, 0, 9, 59])))) else (if j<3184 then (if j<3181 then (if j<3180 then [0, 0, 0, 16, 59] else [0, 0, 0, 17, 59]) else (if j<3182 then [0, 0, 0, 24, 59] else (if j<3183 then [0, 0, 0, 25, 59] else [0, 0, 0, 32, 59]))) else (if j<3186 then (if j<3185 then [0, 0, 0, 33, 59] else [0, 0, 0, 40, 59]) else (if j<3187 then [0, 0, 0, 41, 59] else (if j<3188 then [0, 0, 0, 48, 59] else [0, 0, 16, 48, 59])))))))) else (if j<3265 then (if j<3227 then (if j<3208 then (if j<3198 then (if j<3193 then (if j<3191 then (if j<3190 then [0, 0, 32, 48, 59] else [0, 32, 32, 48, 59]) else (if j<3192 then [0, 0, 48, 48, 59] else [0, 32, 48, 48, 59])) else (if j<3195 then (if j<3194 then [0, 0, 0, 49, 59] else [0, 0, 16, 49, 59]) else (if j<3196 then [0, 0, 32, 49, 59] else (if j<3197 then [0, 32, 32, 49, 59] else [0, 0, 48, 49, 59])))) else (if j<3203 then (if j<3200 then (if j<3199 then [0, 32, 48, 49, 59] else [0, 0, 0, 56, 59]) else (if j<3201 then [0, 0, 16, 56, 59] else (if j<3202 then [0, 0, 32, 56, 59] else [0, 0, 48, 56, 59]))) else (if j<3205 then (if j<3204 then [0, 32, 48, 56, 59] else [0, 0, 0, 57, 59]) else (if j<3206 then [0, 0, 16, 57, 59] else (if j<3207 then [0, 0, 32, 57, 59] else [0, 0, 48, 57, 59]))))) else (if j<3217 then (if j<3212 then (if j<3210 then (if j<3209 then [0, 32, 48, 57, 59] else [0, 0, 0, 0, 60]) else (if j<3211 then [0, 0, 0, 4, 60] else [0, 0, 0, 8, 60])) else (if j<3214 then (if j<3213 then [0, 0, 0, 12, 60] else [0, 0, 4, 12, 60]) else (if j<3215 then [0, 0, 0, 16, 60] else (if j<3216 then [0, 0, 0, 20, 60] else [0, 0, 0, 24, 60])))) else (if j<3222 then (if j<3219 then (if j<3218 then [0, 0, 8, 24, 60] else [0, 0, 0, 28, 60]) else (if j<3220 then [0, 0, 4, 28, 60] else (if j<3221 then [0, 0, 8, 28, 60] else [0, 0, 12, 28, 60]))) else (if j<3224 then (if j<3223 then [0, 4, 12, 28, 60] else [0, 0, 0, 32, 60]) else (if j<3225 then [0, 0, 0, 36, 60] else (if j<3226 then [0, 0, 0, 40, 60] else [0, 0, 0, 44, 60])))))) else (if j<3246 then (if j<3236 then (if j<3231 then (if j<3229 then (if j<3228 then [0, 0, 4, 44, 60] else [0, 0, 0, 48, 60]) else (if j<3230 then [0, 0, 32, 48, 60] else [0, 0, 0, 52, 60])) else (if j<3233 then (if j<3232 then [0, 0, 32, 52, 60] else [0, 0, 0, 56, 60]) else (if j<3234 then [0, 0, 8, 56, 60] else (if j<3235 then [0, 0, 16, 56, 60] else [0, 0, 24, 56, 60])))) else (if j<3241 then (if j<3238 then (if j<3237 then [0, 8, 24, 56, 60] else [0, 0, 32, 56, 60]) else (if j<3239 then [0, 0, 40, 56, 60] else (if j<3240 then [0, 0, 48, 56, 60] else [0, 16, 48, 56, 60]))) else (if j<3243 then (if j<3242 then [0, 32, 48, 56, 60] else [32, 32, 48, 56, 60]) else (if j<3244 then [0, 48, 48, 56, 60] else (if j<3245 then [16, 48, 48, 56, 60] else [32, 48, 48, 56, 60]))))) else (if j<3255 then (if j<3250 then (if j<3248 then (if j<3247 then [48, 48, 48, 56, 60] else [0, 0, 56, 56, 60]) else (if j<3249 then [0, 8, 56, 56, 60] else [0, 16, 56, 56, 60])) else (if j<3252 then (if j<3251 then [0, 24, 56, 56, 60] else [8, 24, 56, 56, 60]) else (if j<3253 then [0, 32, 56, 56, 60] else (if j<3254 then [0, 40, 56, 56, 60] else [0, 48, 56, 56, 60])))) else (if j<3260 then (if j<3257 then (if j<3256 then [16, 48, 56, 56, 60] else [32, 48, 56, 56, 60]) else (if j<3258 then [48, 48, 56, 56, 60] else (if j<3259 then [0, 56, 56, 56, 60] else [8, 56, 56, 56, 60]))) else (if j<3262 then (if j<3261 then [16, 56, 56, 56, 60] else [24, 56, 56, 56, 60]) else (if j<3263 then [32, 56, 56, 56, 60] else (if j<3264 then [40, 56, 56, 56, 60] else [48, 56, 56, 56, 60]))))))) else (if j<3303 then (if j<3284 then (if j<3274 then (if j<3269 then (if j<3267 then (if j<3266 then [56, 56, 56, 56, 60] else [0, 0, 0, 60, 60]) else (if j<3268 then [0, 0, 4, 60, 60] else [0, 0, 8, 60, 60])) else (if j<3271 then (if j<3270 then [0, 0, 12, 60, 60] else [0, 4, 12, 60, 60]) else (if j<3272 then [0, 0, 16, 60, 60] else (if j<3273 then [0, 0, 20, 60, 60] else [0, 0, 24, 60, 60])))) else (if j<3279 then (if j<3276 then (if j<3275 then [0, 8, 24, 60, 60] else [0, 0, 28, 60, 60]) else (if j<3277 then [0, 4, 28, 60, 60] else (if j<3278 then [0, 8, 28, 60, 60] else [0, 12, 28, 60, 60]))) else (if j<3281 then (if j<3280 then [4, 12, 28, 60, 60] else [0, 0, 32, 60, 60]) else (if j<3282 then [0, 0, 36, 60, 60] else (if j<3283 then [0, 0, 40, 60, 60] else [0, 0, 44, 60, 60]))))) else (if j<3293 then (if j<3288 then (if j<3286 then (if j<3285 then [0, 4, 44, 60, 60] else [0, 0, 48, 60, 60]) else (if j<3287 then [0, 32, 48, 60, 60] else [0, 0, 52, 60, 60])) else (if j<3290 then (if j<3289 then [0, 32, 52, 60, 60] else [0, 0, 56, 60, 60]) else (if j<3291 then [0, 8, 56, 60, 60] else (if j<3292 then [0, 16, 56, 60, 60] else [0, 24, 56, 60, 60])))) else (if j<3298 then (if j<3295 then (if j<3294 then [8, 24, 56, 60, 60] else [0, 32, 56, 60, 60]) else (if j<3296 then [0, 40, 56, 60, 60] else (if j<3297 then [0, 48, 56, 60, 60] else [16, 48, 56, 60, 60]))) else (if j<3300 then (if j<3299 then [32, 48, 56, 60, 60] else [48, 48, 56, 60, 60]) else (if j<3301 then [0, 56, 56, 60, 60] else (if j<3302 then [8, 56, 56, 60, 60] else [16, 56, 56, 60, 60])))))) else (if j<3322 then (if j<3312 then (if j<3307 then (if j<3305 then (if j<3304 then [24, 56, 56, 60, 60] else [32, 56, 56, 60, 60]) else (if j<3306 then [40, 56, 56, 60, 60] else [48, 56, 56, 60, 60])) else (if j<3309 then (if j<3308 then [56, 56, 56, 60, 60] else [0, 0, 60, 60, 60]) else (if j<3310 then [0, 4, 60, 60, 60] else (if j<3311 then [0, 8, 60, 60, 60] else [0, 12, 60, 60, 60])))) else (if j<3317 then (if j<3314 then (if j<3313 then [4, 12, 60, 60, 60] else [0, 16, 60, 60, 60]) else (if j<3315 then [0, 20, 60, 60, 60] else (if j<3316 then [0, 24, 60, 60, 60] else [8, 24, 60, 60, 60]))) else (if j<3319 then (if j<3318 then [0, 28, 60, 60, 60] else [4, 28, 60, 60, 60]) else (if j<3320 then [8, 28, 60, 60, 60] else (if j<3321 then [12, 28, 60, 60, 60] else [0, 32, 60, 60, 60]))))) else (if j<3331 then (if j<3326 then (if j<3324 then (if j<3323 then [0, 36, 60, 60, 60] else [0, 40, 60, 60, 60]) else (if j<3325 then [0, 44, 60, 60, 60] else [4, 44, 60, 60, 60])) else (if j<3328 then (if j<3327 then [0, 48, 60, 60, 60] else [32, 48, 60, 60, 60]) else (if j<3329 then [0, 52, 60, 60, 60] else (if j<3330 then [32, 52, 60, 60, 60] else [0, 56, 60, 60, 60])))) else (if j<3336 then (if j<3333 then (if j<3332 then [8, 56, 60, 60, 60] else [16, 56, 60, 60, 60]) else (if j<3334 then [24, 56, 60, 60, 60] else (if j<3335 then [32, 56, 60, 60, 60] else [40, 56, 60, 60, 60]))) else (if j<3338 then (if j<3337 then [48, 56, 60, 60, 60] else [56, 56, 60, 60, 60]) else (if j<3339 then [0, 60, 60, 60, 60] else (if j<3340 then [4, 60, 60, 60, 60] else [8, 60, 60, 60, 60]))))))))) else (if j<3493 then (if j<3417 then (if j<3379 then (if j<3360 then (if j<3350 then (if j<3345 then (if j<3343 then (if j<3342 then [12, 60, 60, 60, 60] else [16, 60, 60, 60, 60]) else (if j<3344 then [20, 60, 60, 60, 60] else [24, 60, 60, 60, 60])) else (if j<3347 then (if j<3346 then [28, 60, 60, 60, 60] else [32, 60, 60, 60, 60]) else (if j<3348 then [36, 60, 60, 60, 60] else (if j<3349 then [40, 60, 60, 60, 60] else [44, 60, 60, 60, 60])))) else (if j<3355 then (if j<3352 then (if j<3351 then [48, 60, 60, 60, 60] else [52, 60, 60, 60, 60]) else (if j<3353 then [56, 60, 60, 60, 60] else (if j<3354 then [60, 60, 60, 60, 60] else [0, 0, 0, 0, 61]))) else (if j<3357 then (if j<3356 then [0, 0, 0, 4, 61] else [0, 0, 0, 8, 61]) else (if j<3358 then [0, 0, 0, 12, 61] else (if j<3359 then [0, 0, 0, 16, 61] else [0, 0, 0, 20, 61]))))) else (if j<3369 then (if j<3364 then (if j<3362 then (if j<3361 then [0, 0, 0, 24, 61] else [0, 0, 8, 24, 61]) else (if j<3363 then [0, 0, 0, 28, 61] else [0, 0, 8, 28, 61])) else (if j<3366 then (if j<3365 then [0, 0, 0, 32, 61] else [0, 0, 0, 36, 61]) else (if j<3367 then [0, 0, 0, 40, 61] else (if j<3368 then [0, 0, 0, 44, 61] else [0, 0, 0, 48, 61])))) else (if j<3374 then (if j<3371 then (if j<3370 then [0, 0, 32, 48, 61] else [0, 0, 0, 52, 61]) else (if j<3372 then [0, 0, 32, 52, 61] else (if j<3373 then [0, 0, 0, 56, 61] else [0, 0, 8, 56, 61]))) else (if j<3376 then (if j<3375 then [0, 0, 16, 56, 61] else [0, 0, 24, 56, 61]) else (if j<3377 then [0, 0, 32, 56, 61] else (if j<3378 then [0, 0, 40, 56, 61] else [0, 0, 48, 56, 61])))))) else (if j<3398 then (if j<3388 then (if j<3383 then (if j<3381 then (if j<3380 then [0, 16, 48, 56, 61] else [0, 32, 48, 56, 61]) else (if j<3382 then [32, 32, 48, 56, 61] else [0, 48, 48, 56, 61])) else (if j<3385 then (if j<3384 then [32, 48, 48, 56, 61] else [0, 0, 56, 56, 61]) else (if j<3386 then [0, 16, 56, 56, 61] else (if j<3387 then [0, 32, 56, 56, 61] else [0, 48, 56, 56, 61])))) else (if j<3393 then (if j<3390 then (if j<3389 then [32, 48, 56, 56, 61] else [0, 0, 0, 60, 61]) else (if j<3391 then [0, 0, 8, 60, 61] else (if j<3392 then [0, 0, 16, 60, 61] else [0, 0, 24, 60, 61]))) else (if j<3395 then (if j<3394 then [0, 0, 32, 60, 61] else [0, 0, 40, 60, 61]) else (if j<3396 then [0, 0, 48, 60, 61] else (if j<3397 then [0, 32, 48, 60, 61] else [0, 0, 56, 60, 61]))))) else (if j<3407 then (if j<3402 then (if j<3400 then (if j<3399 then [0, 16, 56, 60, 61] else [0, 32, 56, 60, 61]) else (if j<3401 then [0, 48, 56, 60, 61] else [32, 48, 56, 60, 61])) else (if j<3404 then (if j<3403 then [0, 0, 0, 0, 62] else [0, 0, 0, 2, 62]) else (if j<3405 then [0, 0, 0, 4, 62] else (if j<3406 then [0, 0, 0, 6, 62] else [0, 0, 2, 6, 62])))) else (if j<3412 then (if j<3409 then (if j<3408 then [0, 0, 0, 8, 62] else [0, 0, 0, 10, 62]) else (if j<3410 then [0, 0, 0, 12, 62] else (if j<3411 then [0, 0, 4, 12, 62] else [0, 0, 0, 14, 62]))) else (if j<3414 then (if j<3413 then [0, 0, 2, 14, 62] else [0, 0, 4, 14, 62]) else (if j<3415 then [0, 0, 6, 14, 62] else (if j<3416 then [0, 2, 6, 14, 62] else [0, 0, 0, 16, 62]))))))) else (if j<3455 then (if j<3436 then (if j<3426 then (if j<3421 then (if j<3419 then (if j<3418 then [0, 0, 0, 18, 62] else [0, 0, 0, 20, 62]) else (if j<3420 then [0, 0, 0, 22, 62] else [0, 0, 2, 22, 62])) else (if j<3423 then (if j<3422 then [0, 0, 0, 24, 62] else [0, 0, 0, 26, 62]) else (if j<3424 then [0, 0, 0, 28, 62] else (if j<3425 then [0, 0, 4, 28, 62] else [0, 0, 8, 28, 62])))) else (if j<3431 then (if j<3428 then (if j<3427 then [0, 0, 12, 28, 62] else [0, 4, 12, 28, 62]) else (if j<3429 then [0, 0, 0, 30, 62] else (if j<3430 then [0, 0, 2, 30, 62] else [0, 0, 4, 30, 62]))) else (if j<3433 then (if j<3432 then [0, 0, 6, 30, 62] else [0, 2, 6, 30, 62]) else (if j<3434 then [0, 0, 8, 30, 62] else (if j<3435 then [0, 0, 10, 30, 62] else [0, 0, 12, 30, 62]))))) else (if j<3445 then (if j<3440 then (if j<3438 then (if j<3437 then [0, 4, 12, 30, 62] else [0, 0, 14, 30, 62]) else (if j<3439 then [0, 2, 14, 30, 62] else [0, 4, 14, 30, 62])) else (if j<3442 then (if j<3441 then [0, 6, 14, 30, 62] else [2, 6, 14, 30, 62]) else (if j<3443 then [0, 0, 0, 32, 62] else (if j<3444 then [0, 0, 0, 34, 62] else [0, 0, 0, 36, 62])))) else (if j<3450 then (if j<3447 then (if j<3446 then [0, 0, 0, 38, 62] else [0, 0, 2, 38, 62]) else (if j<3448 then [0, 0, 0, 40, 62] else (if j<3449 then [0, 0, 0, 42, 62] else [0, 0, 0, 44, 62]))) else (if j<3452 then (if j<3451 then [0, 0, 4, 44, 62] else [0, 0, 0, 46, 62]) else (if j<3453 then [0, 0, 2, 46, 62] else (if j<3454 then [0, 0, 4, 46, 62] else [0, 0, 6, 46, 62])))))) else (if j<3474 then (if j<3464 then (if j<3459 then (if j<3457 then (if j<3456 then [0, 2, 6, 46, 62] else [0, 0, 0, 48, 62]) else (if j<3458 then [0, 0, 32, 48, 62] else [0, 0, 0, 50, 62])) else (if j<3461 then (if j<3460 then [0, 0, 32, 50, 62] else [0, 0, 0, 52, 62]) else (if j<3462 then [0, 0, 32, 52, 62] else (if j<3463 then [0, 0, 0, 54, 62] else [0, 0, 2, 54, 62])))) else (if j<3469 then (if j<3466 then (if j<3465 then [0, 0, 32, 54, 62] else [0, 0, 34, 54, 62]) else (if j<3467 then [0, 0, 0, 56, 62] else (if j<3468 then [0, 0, 16, 56, 62] else [0, 0, 32, 56, 62]))) else (if j<3471 then (if j<3470 then [0, 0, 48, 56, 62] else [0, 32, 48, 56, 62]) else (if j<3472 then [0, 0, 0, 58, 62] else (if j<3473 then [0, 0, 16, 58, 62] else [0, 0, 32, 58, 62]))))) else (if j<3483 then (if j<3478 then (if j<3476 then (if j<3475 then [0, 0, 48, 58, 62] else [0, 32, 48, 58, 62]) else (if j<3477 then [0, 0, 0, 60, 62] else [0, 0, 4, 60, 62])) else (if j<3480 then (if j<3479 then [0, 0, 8, 60, 62] else [0, 0, 12, 60, 62]) else (if j<3481 then [0, 4, 12, 60, 62] else (if j<3482 then [0, 0, 16, 60, 62] else [0, 0, 20, 60, 62])))) else (if j<3488 then (if j<3485 then (if j<3484 then [0, 0, 24, 60, 62] else [0, 8, 24, 60, 62]) else (if j<3486 then [0, 0, 28, 60, 62] else (if j<3487 then [0, 4, 28, 60, 62] else [0, 8, 28, 60, 62]))) else (if j<3490 then (if j<3489 then [0, 12, 28, 60, 62] else [4, 12, 28, 60, 62]) else (if j<3491 then [0, 0, 32, 60, 62] else (if j<3492 then [0, 0, 36, 60, 62] else [0, 0, 40, 60, 62])))))))) else (if j<3569 then (if j<3531 then (if j<3512 then (if j<3502 then (if j<3497 then (if j<3495 then (if j<3494 then [0, 0, 44, 60, 62] else [0, 4, 44, 60, 62]) else (if j<3496 then [0, 0, 48, 60, 62] else [0, 32, 48, 60, 62])) else (if j<3499 then (if j<3498 then [0, 0, 52, 60, 62] else [0, 32, 52, 60, 62]) else (if j<3500 then [0, 0, 56, 60, 62] else (if j<3501 then [0, 8, 56, 60, 62] else [0, 16, 56, 60, 62])))) else (if j<3507 then (if j<3504 then (if j<3503 then [0, 24, 56, 60, 62] else [8, 24, 56, 60, 62]) else (if j<3505 then [0, 32, 56, 60, 62] else (if j<3506 then [0, 40, 56, 60, 62] else [0, 48, 56, 60, 62]))) else (if j<3509 then (if j<3508 then [16, 48, 56, 60, 62] else [32, 48, 56, 60, 62]) else (if j<3510 then [48, 48, 56, 60, 62] else (if j<3511 then [0, 56, 56, 60, 62] else [8, 56, 56, 60, 62]))))) else (if j<3521 then (if j<3516 then (if j<3514 then (if j<3513 then [16, 56, 56, 60, 62] else [24, 56, 56, 60, 62]) else (if j<3515 then [32, 56, 56, 60, 62] else [40, 56, 56, 60, 62])) else (if j<3518 then (if j<3517 then [48, 56, 56, 60, 62] else [56, 56, 56, 60, 62]) else (if j<3519 then [0, 0, 60, 60, 62] else (if j<3520 then [0, 4, 60, 60, 62] else [0, 8, 60, 60, 62])))) else (if j<3526 then (if j<3523 then (if j<3522 then [0, 12, 60, 60, 62] else [4, 12, 60, 60, 62]) else (if j<3524 then [0, 16, 60, 60, 62] else (if j<3525 then [0, 20, 60, 60, 62] else [0, 24, 60, 60, 62]))) else (if j<3528 then (if j<3527 then [8, 24, 60, 60, 62] else [0, 28, 60, 60, 62]) else (if j<3529 then [4, 28, 60, 60, 62] else (if j<3530 then [8, 28, 60, 60, 62] else [12, 28, 60, 60, 62])))))) else (if j<3550 then (if j<3540 then (if j<3535 then (if j<3533 then (if j<3532 then [0, 32, 60, 60, 62] else [0, 36, 60, 60, 62]) else (if j<3534 then [0, 40, 60, 60, 62] else [0, 44, 60, 60, 62])) else (if j<3537 then (if j<3536 then [4, 44, 60, 60, 62] else [0, 48, 60, 60, 62]) else (if j<3538 then [32, 48, 60, 60, 62] else (if j<3539 then [0, 52, 60, 60, 62] else [32, 52, 60, 60, 62])))) else (if j<3545 then (if j<3542 then (if j<3541 then [0, 56, 60, 60, 62] else [8, 56, 60, 60, 62]) else (if j<3543 then [16, 56, 60, 60, 62] else (if j<3544 then [24, 56, 60, 60, 62] else [32, 56, 60, 60, 62]))) else (if j<3547 then (if j<3546 then [40, 56, 60, 60, 62] else [48, 56, 60, 60, 62]) else (if j<3548 then [56, 56, 60, 60, 62] else (if j<3549 then [0, 60, 60, 60, 62] else [4, 60, 60, 60, 62]))))) else (if j<3559 then (if j<3554 then (if j<3552 then (if j<3551 then [8, 60, 60, 60, 62] else [12, 60, 60, 60, 62]) else (if j<3553 then [16, 60, 60, 60, 62] else [20, 60, 60, 60, 62])) else (if j<3556 then (if j<3555 then [24, 60, 60, 60, 62] else [28, 60, 60, 60, 62]) else (if j<3557 then [32, 60, 60, 60, 62] else (if j<3558 then [36, 60, 60, 60, 62] else [40, 60, 60, 60, 62])))) else (if j<3564 then (if j<3561 then (if j<3560 then [44, 60, 60, 60, 62] else [48, 60, 60, 60, 62]) else (if j<3562 then [52, 60, 60, 60, 62] else (if j<3563 then [56, 60, 60, 60, 62] else [60, 60, 60, 60, 62]))) else (if j<3566 then (if j<3565 then [0, 0, 0, 62, 62] else [0, 0, 2, 62, 62]) else (if j<3567 then [0, 0, 4, 62, 62] else (if j<3568 then [0, 0, 6, 62, 62] else [0, 2, 6, 62, 62]))))))) else (if j<3607 then (if j<3588 then (if j<3578 then (if j<3573 then (if j<3571 then (if j<3570 then [0, 0, 8, 62, 62] else [0, 0, 10, 62, 62]) else (if j<3572 then [0, 0, 12, 62, 62] else [0, 4, 12, 62, 62])) else (if j<3575 then (if j<3574 then [0, 0, 14, 62, 62] else [0, 2, 14, 62, 62]) else (if j<3576 then [0, 4, 14, 62, 62] else (if j<3577 then [0, 6, 14, 62, 62] else [2, 6, 14, 62, 62])))) else (if j<3583 then (if j<3580 then (if j<3579 then [0, 0, 16, 62, 62] else [0, 0, 18, 62, 62]) else (if j<3581 then [0, 0, 20, 62, 62] else (if j<3582 then [0, 0, 22, 62, 62] else [0, 2, 22, 62, 62]))) else (if j<3585 then (if j<3584 then [0, 0, 24, 62, 62] else [0, 0, 26, 62, 62]) else (if j<3586 then [0, 0, 28, 62, 62] else (if j<3587 then [0, 4, 28, 62, 62] else [0, 8, 28, 62, 62]))))) else (if j<3597 then (if j<3592 then (if j<3590 then (if j<3589 then [0, 12, 28, 62, 62] else [4, 12, 28, 62, 62]) else (if j<3591 then [0, 0, 30, 62, 62] else [0, 2, 30, 62, 62])) else (if j<3594 then (if j<3593 then [0, 4, 30, 62, 62] else [0, 6, 30, 62, 62]) else (if j<3595 then [2, 6, 30, 62, 62] else (if j<3596 then [0, 8, 30, 62, 62] else [0, 10, 30, 62, 62])))) else (if j<3602 then (if j<3599 then (if j<3598 then [0, 12, 30, 62, 62] else [4, 12, 30, 62, 62]) else (if j<3600 then [0, 14, 30, 62, 62] else (if j<3601 then [2, 14, 30, 62, 62] else [4, 14, 30, 62, 62]))) else (if j<3604 then (if j<3603 then [6, 14, 30, 62, 62] else [0, 0, 32, 62, 62]) else (if j<3605 then [0, 0, 34, 62, 62] else (if j<3606 then [0, 0, 36, 62, 62] else [0, 0, 38, 62, 62])))))) else (if j<3626 then (if j<3616 then (if j<3611 then (if j<3609 then (if j<3608 then [0, 2, 38, 62, 62] else [0, 0, 40, 62, 62]) else (if j<3610 then [0, 0, 42, 62, 62] else [0, 0, 44, 62, 62])) else (if j<3613 then (if j<3612 then [0, 4, 44, 62, 62] else [0, 0, 46, 62, 62]) else (if j<3614 then [0, 2, 46, 62, 62] else (if j<3615 then [0, 4, 46, 62, 62] else [0, 6, 46, 62, 62])))) else (if j<3621 then (if j<3618 then (if j<3617 then [2, 6, 46, 62, 62] else [0, 0, 48, 62, 62]) else (if j<3619 then [0, 32, 48, 62, 62] else (if j<3620 then [0, 0, 50, 62, 62] else [0, 32, 50, 62, 62]))) else (if j<3623 then (if j<3622 then [0, 0, 52, 62, 62] else [0, 32, 52, 62, 62]) else (if j<3624 then [0, 0, 54, 62, 62] else (if j<3625 then [0, 2, 54, 62, 62] else [0, 32, 54, 62, 62]))))) else (if j<3635 then (if j<3630 then (if j<3628 then (if j<3627 then [0, 34, 54, 62, 62] else [0, 0, 56, 62, 62]) else (if j<3629 then [0, 16, 56, 62, 62] else [0, 32, 56, 62, 62])) else (if j<3632 then (if j<3631 then [0, 48, 56, 62, 62] else [32, 48, 56, 62, 62]) else (if j<3633 then [0, 0, 58, 62, 62] else (if j<3634 then [0, 16, 58, 62, 62] else [0, 32, 58, 62, 62])))) else (if j<3640 then (if j<3637 then (if j<3636 then [0, 48, 58, 62, 62] else [32, 48, 58, 62, 62]) else (if j<3638 then [0, 0, 60, 62, 62] else (if j<3639 then [0, 4, 60, 62, 62] else [0, 8, 60, 62, 62]))) else (if j<3642 then (if j<3641 then [0, 12, 60, 62, 62] else [4, 12, 60, 62, 62]) else (if j<3643 then [0, 16, 60, 62, 62] else (if j<3644 then [0, 20, 60, 62, 62] else [0, 24, 60, 62, 62]))))))))))) else (if j<4253 then (if j<3949 then (if j<3797 then (if j<3721 then (if j<3683 then (if j<3664 then (if j<3654 then (if j<3649 then (if j<3647 then (if j<3646 then [8, 24, 60, 62, 62] else [0, 28, 60, 62, 62]) else (if j<3648 then [4, 28, 60, 62, 62] else [8, 28, 60, 62, 62])) else (if j<3651 then (if j<3650 then [12, 28, 60, 62, 62] else [0, 32, 60, 62, 62]) else (if j<3652 then [0, 36, 60, 62, 62] else (if j<3653 then [0, 40, 60, 62, 62] else [0, 44, 60, 62, 62])))) else (if j<3659 then (if j<3656 then (if j<3655 then [4, 44, 60, 62, 62] else [0, 48, 60, 62, 62]) else (if j<3657 then [32, 48, 60, 62, 62] else (if j<3658 then [0, 52, 60, 62, 62] else [32, 52, 60, 62, 62]))) else (if j<3661 then (if j<3660 then [0, 56, 60, 62, 62] else [8, 56, 60, 62, 62]) else (if j<3662 then [16, 56, 60, 62, 62] else (if j<3663 then [24, 56, 60, 62, 62] else [32, 56, 60, 62, 62]))))) else (if j<3673 then (if j<3668 then (if j<3666 then (if j<3665 then [40, 56, 60, 62, 62] else [48, 56, 60, 62, 62]) else (if j<3667 then [56, 56, 60, 62, 62] else [0, 60, 60, 62, 62])) else (if j<3670 then (if j<3669 then [4, 60, 60, 62, 62] else [8, 60, 60, 62, 62]) else (if j<3671 then [12, 60, 60, 62, 62] else (if j<3672 then [16, 60, 60, 62, 62] else [20, 60, 60, 62, 62])))) else (if j<3678 then (if j<3675 then (if j<3674 then [24, 60, 60, 62, 62] else [28, 60, 60, 62, 62]) else (if j<3676 then [32, 60, 60, 62, 62] else (if j<3677 then [36, 60, 60, 62, 62] else [40, 60, 60, 62, 62]))) else (if j<3680 then (if j<3679 then [44, 60, 60, 62, 62] else [48, 60, 60, 62, 62]) else (if j<3681 then [52, 60, 60, 62, 62] else (if j<3682 then [56, 60, 60, 62, 62] else [60, 60, 60, 62, 62])))))) else (if j<3702 then (if j<3692 then (if j<3687 then (if j<3685 then (if j<3684 then [0, 0, 62, 62, 62] else [0, 2, 62, 62, 62]) else (if j<3686 then [0, 4, 62, 62, 62] else [0, 6, 62, 62, 62])) else (if j<3689 then (if j<3688 then [2, 6, 62, 62, 62] else [0, 8, 62, 62, 62]) else (if j<3690 then [0, 10, 62, 62, 62] else (if j<3691 then [0, 12, 62, 62, 62] else [4, 12, 62, 62, 62])))) else (if j<3697 then (if j<3694 then (if j<3693 then [0, 14, 62, 62, 62] else [2, 14, 62, 62, 62]) else (if j<3695 then [4, 14, 62, 62, 62] else (if j<3696 then [6, 14, 62, 62, 62] else [0, 16, 62, 62, 62]))) else (if j<3699 then (if j<3698 then [0, 18, 62, 62, 62] else [0, 20, 62, 62, 62]) else (if j<3700 then [0, 22, 62, 62, 62] else (if j<3701 then [2, 22, 62, 62, 62] else [0, 24, 62, 62, 62]))))) else (if j<3711 then (if j<3706 then (if j<3704 then (if j<3703 then [0, 26, 62, 62, 62] else [0, 28, 62, 62, 62]) else (if j<3705 then [4, 28, 62, 62, 62] else [8, 28, 62, 62, 62])) else (if j<3708 then (if j<3707 then [12, 28, 62, 62, 62] else [0, 30, 62, 62, 62]) else (if j<3709 then [2, 30, 62, 62, 62] else (if j<3710 then [4, 30, 62, 62, 62] else [6, 30, 62, 62, 62])))) else (if j<3716 then (if j<3713 then (if j<3712 then [8, 30, 62, 62, 62] else [10, 30, 62, 62, 62]) else (if j<3714 then [12, 30, 62, 62, 62] else (if j<3715 then [14, 30, 62, 62, 62] else [0, 32, 62, 62, 62]))) else (if j<3718 then (if j<3717 then [0, 34, 62, 62, 62] else [0, 36, 62, 62, 62]) else (if j<3719 then [0, 38, 62, 62, 62] else (if j<3720 then [2, 38, 62, 62, 62] else [0, 40, 62, 62, 62]))))))) else (if j<3759 then (if j<3740 then (if j<3730 then (if j<3725 then (if j<3723 then (if j<3722 then [0, 42, 62, 62, 62] else [0, 44, 62, 62, 62]) else (if j<3724 then [4, 44, 62, 62, 62] else [0, 46, 62, 62, 62])) else (if j<3727 then (if j<3726 then [2, 46, 62, 62, 62] else [4, 46, 62, 62, 62]) else (if j<3728 then [6, 46, 62, 62, 62] else (if j<3729 then [0, 48, 62, 62, 62] else [32, 48, 62, 62, 62])))) else (if j<3735 then (if j<3732 then (if j<3731 then [0, 50, 62, 62, 62] else [32, 50, 62, 62, 62]) else (if j<3733 then [0, 52, 62, 62, 62] else (if j<3734 then [32, 52, 62, 62, 62] else [0, 54, 62, 62, 62]))) else (if j<3737 then (if j<3736 then [2, 54, 62, 62, 62] else [32, 54, 62, 62, 62]) else (if j<3738 then [34, 54, 62, 62, 62] else (if j<3739 then [0, 56, 62, 62, 62] else [16, 56, 62, 62, 62]))))) else (if j<3749 then (if j<3744 then (if j<3742 then (if j<3741 then [32, 56, 62, 62, 62] else [48, 56, 62, 62, 62]) else (if j<3743 then [0, 58, 62, 62, 62] else [16, 58, 62, 62, 62])) else (if j<3746 then (if j<3745 then [32, 58, 62, 62, 62] else [48, 58, 62, 62, 62]) else (if j<3747 then [0, 60, 62, 62, 62] else (if j<3748 then [4, 60, 62, 62, 62] else [8, 60, 62, 62, 62])))) else (if j<3754 then (if j<3751 then (if j<3750 then [12, 60, 62, 62, 62] else [16, 60, 62, 62, 62]) else (if j<3752 then [20, 60, 62, 62, 62] else (if j<3753 then [24, 60, 62, 62, 62] else [28, 60, 62, 62, 62]))) else (if j<3756 then (if j<3755 then [32, 60, 62, 62, 62] else [36, 60, 62, 62, 62]) else (if j<3757 then [40, 60, 62, 62, 62] else (if j<3758 then [44, 60, 62, 62, 62] else [48, 60, 62, 62, 62])))))) else (if j<3778 then (if j<3768 then (if j<3763 then (if j<3761 then (if j<3760 then [52, 60, 62, 62, 62] else [56, 60, 62, 62, 62]) else (if j<3762 then [60, 60, 62, 62, 62] else [0, 62, 62, 62, 62])) else (if j<3765 then (if j<3764 then [2, 62, 62, 62, 62] else [4, 62, 62, 62, 62]) else (if j<3766 then [6, 62, 62, 62, 62] else (if j<3767 then [8, 62, 62, 62, 62] else [10, 62, 62, 62, 62])))) else (if j<3773 then (if j<3770 then (if j<3769 then [12, 62, 62, 62, 62] else [14, 62, 62, 62, 62]) else (if j<3771 then [16, 62, 62, 62, 62] else (if j<3772 then [18, 62, 62, 62, 62] else [20, 62, 62, 62, 62]))) else (if j<3775 then (if j<3774 then [22, 62, 62, 62, 62] else [24, 62, 62, 62, 62]) else (if j<3776 then [26, 62, 62, 62, 62] else (if j<3777 then [28, 62, 62, 62, 62] else [30, 62, 62, 62, 62]))))) else (if j<3787 then (if j<3782 then (if j<3780 then (if j<3779 then [32, 62, 62, 62, 62] else [34, 62, 62, 62, 62]) else (if j<3781 then [36, 62, 62, 62, 62] else [38, 62, 62, 62, 62])) else (if j<3784 then (if j<3783 then [40, 62, 62, 62, 62] else [42, 62, 62, 62, 62]) else (if j<3785 then [44, 62, 62, 62, 62] else (if j<3786 then [46, 62, 62, 62, 62] else [48, 62, 62, 62, 62])))) else (if j<3792 then (if j<3789 then (if j<3788 then [50, 62, 62, 62, 62] else [52, 62, 62, 62, 62]) else (if j<3790 then [54, 62, 62, 62, 62] else (if j<3791 then [56, 62, 62, 62, 62] else [58, 62, 62, 62, 62]))) else (if j<3794 then (if j<3793 then [60, 62, 62, 62, 62] else [62, 62, 62, 62, 62]) else (if j<3795 then [0, 0, 0, 0, 63] else (if j<3796 then [0, 0, 0, 1, 63] else [0, 0, 0, 2, 63])))))))) else (if j<3873 then (if j<3835 then (if j<3816 then (if j<3806 then (if j<3801 then (if j<3799 then (if j<3798 then [0, 0, 0, 3, 63] else [0, 0, 1, 3, 63]) else (if j<3800 then [0, 0, 0, 4, 63] else [0, 0, 0, 5, 63])) else (if j<3803 then (if j<3802 then [0, 0, 0, 6, 63] else [0, 0, 2, 6, 63]) else (if j<3804 then [0, 0, 0, 7, 63] else (if j<3805 then [0, 0, 1, 7, 63] else [0, 0, 2, 7, 63])))) else (if j<3811 then (if j<3808 then (if j<3807 then [0, 0, 3, 7, 63] else [0, 1, 3, 7, 63]) else (if j<3809 then [0, 0, 0, 8, 63] else (if j<3810 then [0, 0, 0, 9, 63] else [0, 0, 0, 10, 63]))) else (if j<3813 then (if j<3812 then [0, 0, 0, 11, 63] else [0, 0, 1, 11, 63]) else (if j<3814 then [0, 0, 0, 12, 63] else (if j<3815 then [0, 0, 0, 13, 63] else [0, 0, 0, 14, 63]))))) else (if j<3825 then (if j<3820 then (if j<3818 then (if j<3817 then [0, 0, 2, 14, 63] else [0, 0, 4, 14, 63]) else (if j<3819 then [0, 0, 6, 14, 63] else [0, 2, 6, 14, 63])) else (if j<3822 then (if j<3821 then [0, 0, 0, 15, 63] else [0, 0, 1, 15, 63]) else (if j<3823 then [0, 0, 2, 15, 63] else (if j<3824 then [0, 0, 3, 15, 63] else [0, 1, 3, 15, 63])))) else (if j<3830 then (if j<3827 then (if j<3826 then [0, 0, 4, 15, 63] else [0, 0, 5, 15, 63]) else (if j<3828 then [0, 0, 6, 15, 63] else (if j<3829 then [0, 2, 6, 15, 63] else [0, 0, 7, 15, 63]))) else (if j<3832 then (if j<3831 then [0, 1, 7, 15, 63] else [0, 2, 7, 15, 63]) else (if j<3833 then [0, 3, 7, 15, 63] else (if j<3834 then [1, 3, 7, 15, 63] else [0, 0, 0, 16, 63])))))) else (if j<3854 then (if j<3844 then (if j<3839 then (if j<3837 then (if j<3836 then [0, 0, 0, 17, 63] else [0, 0, 0, 18, 63]) else (if j<3838 then [0, 0, 0, 19, 63] else [0, 0, 1, 19, 63])) else (if j<3841 then (if j<3840 then [0, 0, 0, 20, 63] else [0, 0, 0, 21, 63]) else (if j<3842 then [0, 0, 0, 22, 63] else (if j<3843 then [0, 0, 2, 22, 63] else [0, 0, 0, 23, 63])))) else (if j<3849 then (if j<3846 then (if j<3845 then [0, 0, 1, 23, 63] else [0, 0, 2, 23, 63]) else (if j<3847 then [0, 0, 3, 23, 63] else (if j<3848 then [0, 1, 3, 23, 63] else [0, 0, 0, 24, 63]))) else (if j<3851 then (if j<3850 then [0, 0, 0, 25, 63] else [0, 0, 0, 26, 63]) else (if j<3852 then [0, 0, 0, 27, 63] else (if j<3853 then [0, 0, 1, 27, 63] else [0, 0, 0, 28, 63]))))) else (if j<3863 then (if j<3858 then (if j<3856 then (if j<3855 then [0, 0, 8, 28, 63] else [0, 0, 0, 29, 63]) else (if j<3857 then [0, 0, 8, 29, 63] else [0, 0, 0, 30, 63])) else (if j<3860 then (if j<3859 then [0, 0, 2, 30, 63] else [0, 0, 4, 30, 63]) else (if j<3861 then [0, 0, 6, 30, 63] else (if j<3862 then [0, 2, 6, 30, 63] else [0, 0, 8, 30, 63])))) else (if j<3868 then (if j<3865 then (if j<3864 then [0, 0, 10, 30, 63] else [0, 0, 12, 30, 63]) else (if j<3866 then [0, 4, 12, 30, 63] else (if j<3867 then [0, 0, 14, 30, 63] else [0, 2, 14, 30, 63]))) else (if j<3870 then (if j<3869 then [0, 4, 14, 30, 63] else [0, 6, 14, 30, 63]) else (if j<3871 then [2, 6, 14, 30, 63] else (if j<3872 then [0, 0, 0, 31, 63] else [0, 0, 1, 31, 63]))))))) else (if j<3911 then (if j<3892 then (if j<3882 then (if j<3877 then (if j<3875 then (if j<3874 then [0, 0, 2, 31, 63] else [0, 0, 3, 31, 63]) else (if j<3876 then [0, 1, 3, 31, 63] else [0, 0, 4, 31, 63])) else (if j<3879 then (if j<3878 then [0, 0, 5, 31, 63] else [0, 0, 6, 31, 63]) else (if j<3880 then [0, 2, 6, 31, 63] else (if j<3881 then [0, 0, 7, 31, 63] else [0, 1, 7, 31, 63])))) else (if j<3887 then (if j<3884 then (if j<3883 then [0, 2, 7, 31, 63] else [0, 3, 7, 31, 63]) else (if j<3885 then [1, 3, 7, 31, 63] else (if j<3886 then [0, 0, 8, 31, 63] else [0, 0, 9, 31, 63]))) else (if j<3889 then (if j<3888 then [0, 0, 10, 31, 63] else [0, 0, 11, 31, 63]) else (if j<3890 then [0, 1, 11, 31, 63] else (if j<3891 then [0, 0, 12, 31, 63] else [0, 0, 13, 31, 63]))))) else (if j<3901 then (if j<3896 then (if j<3894 then (if j<3893 then [0, 0, 14, 31, 63] else [0, 2, 14, 31, 63]) else (if j<3895 then [0, 4, 14, 31, 63] else [0, 6, 14, 31, 63])) else (if j<3898 then (if j<3897 then [2, 6, 14, 31, 63] else [0, 0, 15, 31, 63]) else (if j<3899 then [0, 1, 15, 31, 63] else (if j<3900 then [0, 2, 15, 31, 63] else [0, 3, 15, 31, 63])))) else (if j<3906 then (if j<3903 then (if j<3902 then [1, 3, 15, 31, 63] else [0, 4, 15, 31, 63]) else (if j<3904 then [0, 5, 15, 31, 63] else (if j<3905 then [0, 6, 15, 31, 63] else [2, 6, 15, 31, 63]))) else (if j<3908 then (if j<3907 then [0, 7, 15, 31, 63] else [1, 7, 15, 31, 63]) else (if j<3909 then [2, 7, 15, 31, 63] else (if j<3910 then [3, 7, 15, 31, 63] else [0, 0, 0, 32, 63])))))) else (if j<3930 then (if j<3920 then (if j<3915 then (if j<3913 then (if j<3912 then [0, 0, 0, 33, 63] else [0, 0, 0, 34, 63]) else (if j<3914 then [0, 0, 0, 35, 63] else [0, 0, 1, 35, 63])) else (if j<3917 then (if j<3916 then [0, 0, 0, 36, 63] else [0, 0, 0, 37, 63]) else (if j<3918 then [0, 0, 0, 38, 63] else (if j<3919 then [0, 0, 2, 38, 63] else [0, 0, 0, 39, 63])))) else (if j<3925 then (if j<3922 then (if j<3921 then [0, 0, 1, 39, 63] else [0, 0, 2, 39, 63]) else (if j<3923 then [0, 0, 3, 39, 63] else (if j<3924 then [0, 1, 3, 39, 63] else [0, 0, 0, 40, 63]))) else (if j<3927 then (if j<3926 then [0, 0, 0, 41, 63] else [0, 0, 0, 42, 63]) else (if j<3928 then [0, 0, 0, 43, 63] else (if j<3929 then [0, 0, 1, 43, 63] else [0, 0, 0, 44, 63]))))) else (if j<3939 then (if j<3934 then (if j<3932 then (if j<3931 then [0, 0, 0, 45, 63] else [0, 0, 0, 46, 63]) else (if j<3933 then [0, 0, 2, 46, 63] else [0, 0, 4, 46, 63])) else (if j<3936 then (if j<3935 then [0, 0, 6, 46, 63] else [0, 2, 6, 46, 63]) else (if j<3937 then [0, 0, 0, 47, 63] else (if j<3938 then [0, 0, 1, 47, 63] else [0, 0, 2, 47, 63])))) else (if j<3944 then (if j<3941 then (if j<3940 then [0, 0, 3, 47, 63] else [0, 1, 3, 47, 63]) else (if j<3942 then [0, 0, 4, 47, 63] else (if j<3943 then [0, 0, 5, 47, 63] else [0, 0, 6, 47, 63]))) else (if j<3946 then (if j<3945 then [0, 2, 6, 47, 63] else [0, 0, 7, 47, 63]) else (if j<3947 then [0, 1, 7, 47, 63] else (if j<3948 then [0, 2, 7, 47, 63] else [0, 3, 7, 47, 63]))))))))) else (if j<4101 then (if j<4025 then (if j<3987 then (if j<3968 then (if j<3958 then (if j<3953 then (if j<3951 then (if j<3950 then [1, 3, 7, 47, 63] else [0, 0, 0, 48, 63]) else (if j<3952 then [0, 0, 32, 48, 63] else [0, 0, 0, 49, 63])) else (if j<3955 then (if j<3954 then [0, 0, 32, 49, 63] else [0, 0, 0, 50, 63]) else (if j<3956 then [0, 0, 32, 50, 63] else (if j<3957 then [0, 0, 0, 51, 63] else [0, 0, 1, 51, 63])))) else (if j<3963 then (if j<3960 then (if j<3959 then [0, 0, 32, 51, 63] else [0, 0, 33, 51, 63]) else (if j<3961 then [0, 0, 0, 52, 63] else (if j<3962 then [0, 0, 32, 52, 63] else [0, 0, 0, 53, 63]))) else (if j<3965 then (if j<3964 then [0, 0, 32, 53, 63] else [0, 0, 0, 54, 63]) else (if j<3966 then [0, 0, 2, 54, 63] else (if j<3967 then [0, 0, 32, 54, 63] else [0, 0, 34, 54, 63]))))) else (if j<3977 then (if j<3972 then (if j<3970 then (if j<3969 then [0, 0, 0, 55, 63] else [0, 0, 1, 55, 63]) else (if j<3971 then [0, 0, 2, 55, 63] else [0, 0, 3, 55, 63])) else (if j<3974 then (if j<3973 then [0, 1, 3, 55, 63] else [0, 0, 32, 55, 63]) else (if j<3975 then [0, 0, 33, 55, 63] else (if j<3976 then [0, 0, 34, 55, 63] else [0, 0, 35, 55, 63])))) else (if j<3982 then (if j<3979 then (if j<3978 then [0, 1, 35, 55, 63] else [0, 0, 0, 56, 63]) else (if j<3980 then [0, 0, 16, 56, 63] else (if j<3981 then [0, 0, 32, 56, 63] else [0, 0, 48, 56, 63]))) else (if j<3984 then (if j<3983 then [0, 32, 48, 56, 63] else [0, 0, 0, 57, 63]) else (if j<3985 then [0, 0, 16, 57, 63] else (if j<3986 then [0, 0, 32, 57, 63] else [0, 0, 48, 57, 63])))))) else (if j<4006 then (if j<3996 then (if j<3991 then (if j<3989 then (if j<3988 then [0, 32, 48, 57, 63] else [0, 0, 0, 58, 63]) else (if j<3990 then [0, 0, 16, 58, 63] else [0, 0, 32, 58, 63])) else (if j<3993 then (if j<3992 then [0, 0, 48, 58, 63] else [0, 32, 48, 58, 63]) else (if j<3994 then [0, 0, 0, 59, 63] else (if j<3995 then [0, 0, 1, 59, 63] else [0, 0, 16, 59, 63])))) else (if j<4001 then (if j<3998 then (if j<3997 then [0, 0, 17, 59, 63] else [0, 0, 32, 59, 63]) else (if j<3999 then [0, 0, 33, 59, 63] else (if j<4000 then [0, 0, 48, 59, 63] else [0, 32, 48, 59, 63]))) else (if j<4003 then (if j<4002 then [0, 0, 49, 59, 63] else [0, 32, 49, 59, 63]) else (if j<4004 then [0, 0, 0, 60, 63] else (if j<4005 then [0, 0, 8, 60, 63] else [0, 0, 16, 60, 63]))))) else (if j<4015 then (if j<4010 then (if j<4008 then (if j<4007 then [0, 0, 24, 60, 63] else [0, 0, 32, 60, 63]) else (if j<4009 then [0, 0, 40, 60, 63] else [0, 0, 48, 60, 63])) else (if j<4012 then (if j<4011 then [0, 32, 48, 60, 63] else [0, 0, 56, 60, 63]) else (if j<4013 then [0, 16, 56, 60, 63] else (if j<4014 then [0, 32, 56, 60, 63] else [0, 48, 56, 60, 63])))) else (if j<4020 then (if j<4017 then (if j<4016 then [32, 48, 56, 60, 63] else [0, 0, 0, 61, 63]) else (if j<4018 then [0, 0, 8, 61, 63] else (if j<4019 then [0, 0, 16, 61, 63] else [0, 0, 24, 61, 63]))) else (if j<4022 then (if j<4021 then [0, 0, 32, 61, 63] else [0, 0, 40, 61, 63]) else (if j<4023 then [0, 0, 48, 61, 63] else (if j<4024 then [0, 32, 48, 61, 63] else [0, 0, 56, 61, 63]))))))) else (if j<4063 then (if j<4044 then (if j<4034 then (if j<4029 then (if j<4027 then (if j<4026 then [0, 16, 56, 61, 63] else [0, 32, 56, 61, 63]) else (if j<4028 then [0, 48, 56, 61, 63] else [32, 48, 56, 61, 63])) else (if j<4031 then (if j<4030 then [0, 0, 0, 62, 63] else [0, 0, 2, 62, 63]) else (if j<4032 then [0, 0, 4, 62, 63] else (if j<4033 then [0, 0, 6, 62, 63] else [0, 2, 6, 62, 63])))) else (if j<4039 then (if j<4036 then (if j<4035 then [0, 0, 8, 62, 63] else [0, 0, 10, 62, 63]) else (if j<4037 then [0, 0, 12, 62, 63] else (if j<4038 then [0, 4, 12, 62, 63] else [0, 0, 14, 62, 63]))) else (if j<4041 then (if j<4040 then [0, 2, 14, 62, 63] else [0, 4, 14, 62, 63]) else (if j<4042 then [0, 6, 14, 62, 63] else (if j<4043 then [2, 6, 14, 62, 63] else [0, 0, 16, 62, 63]))))) else (if j<4053 then (if j<4048 then (if j<4046 then (if j<4045 then [0, 0, 18, 62, 63] else [0, 0, 20, 62, 63]) else (if j<4047 then [0, 0, 22, 62, 63] else [0, 2, 22, 62, 63])) else (if j<4050 then (if j<4049 then [0, 0, 24, 62, 63] else [0, 0, 26, 62, 63]) else (if j<4051 then [0, 0, 28, 62, 63] else (if j<4052 then [0, 4, 28, 62, 63] else [0, 8, 28, 62, 63])))) else (if j<4058 then (if j<4055 then (if j<4054 then [0, 12, 28, 62, 63] else [4, 12, 28, 62, 63]) else (if j<4056 then [0, 0, 30, 62, 63] else (if j<4057 then [0, 2, 30, 62, 63] else [0, 4, 30, 62, 63]))) else (if j<4060 then (if j<4059 then [0, 6, 30, 62, 63] else [2, 6, 30, 62, 63]) else (if j<4061 then [0, 8, 30, 62, 63] else (if j<4062 then [0, 10, 30, 62, 63] else [0, 12, 30, 62, 63])))))) else (if j<4082 then (if j<4072 then (if j<4067 then (if j<4065 then (if j<4064 then [4, 12, 30, 62, 63] else [0, 14, 30, 62, 63]) else (if j<4066 then [2, 14, 30, 62, 63] else [4, 14, 30, 62, 63])) else (if j<4069 then (if j<4068 then [6, 14, 30, 62, 63] else [0, 0, 32, 62, 63]) else (if j<4070 then [0, 0, 34, 62, 63] else (if j<4071 then [0, 0, 36, 62, 63] else [0, 0, 38, 62, 63])))) else (if j<4077 then (if j<4074 then (if j<4073 then [0, 2, 38, 62, 63] else [0, 0, 40, 62, 63]) else (if j<4075 then [0, 0, 42, 62, 63] else (if j<4076 then [0, 0, 44, 62, 63] else [0, 4, 44, 62, 63]))) else (if j<4079 then (if j<4078 then [0, 0, 46, 62, 63] else [0, 2, 46, 62, 63]) else (if j<4080 then [0, 4, 46, 62, 63] else (if j<4081 then [0, 6, 46, 62, 63] else [2, 6, 46, 62, 63]))))) else (if j<4091 then (if j<4086 then (if j<4084 then (if j<4083 then [0, 0, 48, 62, 63] else [0, 32, 48, 62, 63]) else (if j<4085 then [0, 0, 50, 62, 63] else [0, 32, 50, 62, 63])) else (if j<4088 then (if j<4087 then [0, 0, 52, 62, 63] else [0, 32, 52, 62, 63]) else (if j<4089 then [0, 0, 54, 62, 63] else (if j<4090 then [0, 2, 54, 62, 63] else [0, 32, 54, 62, 63])))) else (if j<4096 then (if j<4093 then (if j<4092 then [0, 34, 54, 62, 63] else [0, 0, 56, 62, 63]) else (if j<4094 then [0, 16, 56, 62, 63] else (if j<4095 then [0, 32, 56, 62, 63] else [0, 48, 56, 62, 63]))) else (if j<4098 then (if j<4097 then [32, 48, 56, 62, 63] else [0, 0, 58, 62, 63]) else (if j<4099 then [0, 16, 58, 62, 63] else (if j<4100 then [0, 32, 58, 62, 63] else [0, 48, 58, 62, 63])))))))) else (if j<4177 then (if j<4139 then (if j<4120 then (if j<4110 then (if j<4105 then (if j<4103 then (if j<4102 then [32, 48, 58, 62, 63] else [0, 0, 60, 62, 63]) else (if j<4104 then [0, 4, 60, 62, 63] else [0, 8, 60, 62, 63])) else (if j<4107 then (if j<4106 then [0, 12, 60, 62, 63] else [4, 12, 60, 62, 63]) else (if j<4108 then [0, 16, 60, 62, 63] else (if j<4109 then [0, 20, 60, 62, 63] else [0, 24, 60, 62, 63])))) else (if j<4115 then (if j<4112 then (if j<4111 then [8, 24, 60, 62, 63] else [0, 28, 60, 62, 63]) else (if j<4113 then [4, 28, 60, 62, 63] else (if j<4114 then [8, 28, 60, 62, 63] else [12, 28, 60, 62, 63]))) else (if j<4117 then (if j<4116 then [0, 32, 60, 62, 63] else [0, 36, 60, 62, 63]) else (if j<4118 then [0, 40, 60, 62, 63] else (if j<4119 then [0, 44, 60, 62, 63] else [4, 44, 60, 62, 63]))))) else (if j<4129 then (if j<4124 then (if j<4122 then (if j<4121 then [0, 48, 60, 62, 63] else [32, 48, 60, 62, 63]) else (if j<4123 then [0, 52, 60, 62, 63] else [32, 52, 60, 62, 63])) else (if j<4126 then (if j<4125 then [0, 56, 60, 62, 63] else [8, 56, 60, 62, 63]) else (if j<4127 then [16, 56, 60, 62, 63] else (if j<4128 then [24, 56, 60, 62, 63] else [32, 56, 60, 62, 63])))) else (if j<4134 then (if j<4131 then (if j<4130 then [40, 56, 60, 62, 63] else [48, 56, 60, 62, 63]) else (if j<4132 then [56, 56, 60, 62, 63] else (if j<4133 then [0, 60, 60, 62, 63] else [4, 60, 60, 62, 63]))) else (if j<4136 then (if j<4135 then [8, 60, 60, 62, 63] else [12, 60, 60, 62, 63]) else (if j<4137 then [16, 60, 60, 62, 63] else (if j<4138 then [20, 60, 60, 62, 63] else [24, 60, 60, 62, 63])))))) else (if j<4158 then (if j<4148 then (if j<4143 then (if j<4141 then (if j<4140 then [28, 60, 60, 62, 63] else [32, 60, 60, 62, 63]) else (if j<4142 then [36, 60, 60, 62, 63] else [40, 60, 60, 62, 63])) else (if j<4145 then (if j<4144 then [44, 60, 60, 62, 63] else [48, 60, 60, 62, 63]) else (if j<4146 then [52, 60, 60, 62, 63] else (if j<4147 then [56, 60, 60, 62, 63] else [60, 60, 60, 62, 63])))) else (if j<4153 then (if j<4150 then (if j<4149 then [0, 0, 62, 62, 63] else [0, 2, 62, 62, 63]) else (if j<4151 then [0, 4, 62, 62, 63] else (if j<4152 then [0, 6, 62, 62, 63] else [2, 6, 62, 62, 63]))) else (if j<4155 then (if j<4154 then [0, 8, 62, 62, 63] else [0, 10, 62, 62, 63]) else (if j<4156 then [0, 12, 62, 62, 63] else (if j<4157 then [4, 12, 62, 62, 63] else [0, 14, 62, 62, 63]))))) else (if j<4167 then (if j<4162 then (if j<4160 then (if j<4159 then [2, 14, 62, 62, 63] else [4, 14, 62, 62, 63]) else (if j<4161 then [6, 14, 62, 62, 63] else [0, 16, 62, 62, 63])) else (if j<4164 then (if j<4163 then [0, 18, 62, 62, 63] else [0, 20, 62, 62, 63]) else (if j<4165 then [0, 22, 62, 62, 63] else (if j<4166 then [2, 22, 62, 62, 63] else [0, 24, 62, 62, 63])))) else (if j<4172 then (if j<4169 then (if j<4168 then [0, 26, 62, 62, 63] else [0, 28, 62, 62, 63]) else (if j<4170 then [4, 28, 62, 62, 63] else (if j<4171 then [8, 28, 62, 62, 63] else [12, 28, 62, 62, 63]))) else (if j<4174 then (if j<4173 then [0, 30, 62, 62, 63] else [2, 30, 62, 62, 63]) else (if j<4175 then [4, 30, 62, 62, 63] else (if j<4176 then [6, 30, 62, 62, 63] else [8, 30, 62, 62, 63]))))))) else (if j<4215 then (if j<4196 then (if j<4186 then (if j<4181 then (if j<4179 then (if j<4178 then [10, 30, 62, 62, 63] else [12, 30, 62, 62, 63]) else (if j<4180 then [14, 30, 62, 62, 63] else [0, 32, 62, 62, 63])) else (if j<4183 then (if j<4182 then [0, 34, 62, 62, 63] else [0, 36, 62, 62, 63]) else (if j<4184 then [0, 38, 62, 62, 63] else (if j<4185 then [2, 38, 62, 62, 63] else [0, 40, 62, 62, 63])))) else (if j<4191 then (if j<4188 then (if j<4187 then [0, 42, 62, 62, 63] else [0, 44, 62, 62, 63]) else (if j<4189 then [4, 44, 62, 62, 63] else (if j<4190 then [0, 46, 62, 62, 63] else [2, 46, 62, 62, 63]))) else (if j<4193 then (if j<4192 then [4, 46, 62, 62, 63] else [6, 46, 62, 62, 63]) else (if j<4194 then [0, 48, 62, 62, 63] else (if j<4195 then [32, 48, 62, 62, 63] else [0, 50, 62, 62, 63]))))) else (if j<4205 then (if j<4200 then (if j<4198 then (if j<4197 then [32, 50, 62, 62, 63] else [0, 52, 62, 62, 63]) else (if j<4199 then [32, 52, 62, 62, 63] else [0, 54, 62, 62, 63])) else (if j<4202 then (if j<4201 then [2, 54, 62, 62, 63] else [32, 54, 62, 62, 63]) else (if j<4203 then [34, 54, 62, 62, 63] else (if j<4204 then [0, 56, 62, 62, 63] else [16, 56, 62, 62, 63])))) else (if j<4210 then (if j<4207 then (if j<4206 then [32, 56, 62, 62, 63] else [48, 56, 62, 62, 63]) else (if j<4208 then [0, 58, 62, 62, 63] else (if j<4209 then [16, 58, 62, 62, 63] else [32, 58, 62, 62, 63]))) else (if j<4212 then (if j<4211 then [48, 58, 62, 62, 63] else [0, 60, 62, 62, 63]) else (if j<4213 then [4, 60, 62, 62, 63] else (if j<4214 then [8, 60, 62, 62, 63] else [12, 60, 62, 62, 63])))))) else (if j<4234 then (if j<4224 then (if j<4219 then (if j<4217 then (if j<4216 then [16, 60, 62, 62, 63] else [20, 60, 62, 62, 63]) else (if j<4218 then [24, 60, 62, 62, 63] else [28, 60, 62, 62, 63])) else (if j<4221 then (if j<4220 then [32, 60, 62, 62, 63] else [36, 60, 62, 62, 63]) else (if j<4222 then [40, 60, 62, 62, 63] else (if j<4223 then [44, 60, 62, 62, 63] else [48, 60, 62, 62, 63])))) else (if j<4229 then (if j<4226 then (if j<4225 then [52, 60, 62, 62, 63] else [56, 60, 62, 62, 63]) else (if j<4227 then [60, 60, 62, 62, 63] else (if j<4228 then [0, 62, 62, 62, 63] else [2, 62, 62, 62, 63]))) else (if j<4231 then (if j<4230 then [4, 62, 62, 62, 63] else [6, 62, 62, 62, 63]) else (if j<4232 then [8, 62, 62, 62, 63] else (if j<4233 then [10, 62, 62, 62, 63] else [12, 62, 62, 62, 63]))))) else (if j<4243 then (if j<4238 then (if j<4236 then (if j<4235 then [14, 62, 62, 62, 63] else [16, 62, 62, 62, 63]) else (if j<4237 then [18, 62, 62, 62, 63] else [20, 62, 62, 62, 63])) else (if j<4240 then (if j<4239 then [22, 62, 62, 62, 63] else [24, 62, 62, 62, 63]) else (if j<4241 then [26, 62, 62, 62, 63] else (if j<4242 then [28, 62, 62, 62, 63] else [30, 62, 62, 62, 63])))) else (if j<4248 then (if j<4245 then (if j<4244 then [32, 62, 62, 62, 63] else [34, 62, 62, 62, 63]) else (if j<4246 then [36, 62, 62, 62, 63] else (if j<4247 then [38, 62, 62, 62, 63] else [40, 62, 62, 62, 63]))) else (if j<4250 then (if j<4249 then [42, 62, 62, 62, 63] else [44, 62, 62, 62, 63]) else (if j<4251 then [46, 62, 62, 62, 63] else (if j<4252 then [48, 62, 62, 62, 63] else [50, 62, 62, 62, 63])))))))))) else (if j<4557 then (if j<4405 then (if j<4329 then (if j<4291 then (if j<4272 then (if j<4262 then (if j<4257 then (if j<4255 then (if j<4254 then [52, 62, 62, 62, 63] else [54, 62, 62, 62, 63]) else (if j<4256 then [56, 62, 62, 62, 63] else [58, 62, 62, 62, 63])) else (if j<4259 then (if j<4258 then [60, 62, 62, 62, 63] else [62, 62, 62, 62, 63]) else (if j<4260 then [0, 0, 0, 63, 63] else (if j<4261 then [0, 0, 1, 63, 63] else [0, 0, 2, 63, 63])))) else (if j<4267 then (if j<4264 then (if j<4263 then [0, 0, 3, 63, 63] else [0, 1, 3, 63, 63]) else (if j<4265 then [0, 0, 4, 63, 63] else (if j<4266 then [0, 0, 5, 63, 63] else [0, 0, 6, 63, 63]))) else (if j<4269 then (if j<4268 then [0, 2, 6, 63, 63] else [0, 0, 7, 63, 63]) else (if j<4270 then [0, 1, 7, 63, 63] else (if j<4271 then [0, 2, 7, 63, 63] else [0, 3, 7, 63, 63]))))) else (if j<4281 then (if j<4276 then (if j<4274 then (if j<4273 then [1, 3, 7, 63, 63] else [0, 0, 8, 63, 63]) else (if j<4275 then [0, 0, 9, 63, 63] else [0, 0, 10, 63, 63])) else (if j<4278 then (if j<4277 then [0, 0, 11, 63, 63] else [0, 1, 11, 63, 63]) else (if j<4279 then [0, 0, 12, 63, 63] else (if j<4280 then [0, 0, 13, 63, 63] else [0, 0, 14, 63, 63])))) else (if j<4286 then (if j<4283 then (if j<4282 then [0, 2, 14, 63, 63] else [0, 4, 14, 63, 63]) else (if j<4284 then [0, 6, 14, 63, 63] else (if j<4285 then [2, 6, 14, 63, 63] else [0, 0, 15, 63, 63]))) else (if j<4288 then (if j<4287 then [0, 1, 15, 63, 63] else [0, 2, 15, 63, 63]) else (if j<4289 then [0, 3, 15, 63, 63] else (if j<4290 then [1, 3, 15, 63, 63] else [0, 4, 15, 63, 63])))))) else (if j<4310 then (if j<4300 then (if j<4295 then (if j<4293 then (if j<4292 then [0, 5, 15, 63, 63] else [0, 6, 15, 63, 63]) else (if j<4294 then [2, 6, 15, 63, 63] else [0, 7, 15, 63, 63])) else (if j<4297 then (if j<4296 then [1, 7, 15, 63, 63] else [2, 7, 15, 63, 63]) else (if j<4298 then [3, 7, 15, 63, 63] else (if j<4299 then [0, 0, 16, 63, 63] else [0, 0, 17, 63, 63])))) else (if j<4305 then (if j<4302 then (if j<4301 then [0, 0, 18, 63, 63] else [0, 0, 19, 63, 63]) else (if j<4303 then [0, 1, 19, 63, 63] else (if j<4304 then [0, 0, 20, 63, 63] else [0, 0, 21, 63, 63]))) else (if j<4307 then (if j<4306 then [0, 0, 22, 63, 63] else [0, 2, 22, 63, 63]) else (if j<4308 then [0, 0, 23, 63, 63] else (if j<4309 then [0, 1, 23, 63, 63] else [0, 2, 23, 63, 63]))))) else (if j<4319 then (if j<4314 then (if j<4312 then (if j<4311 then [0, 3, 23, 63, 63] else [1, 3, 23, 63, 63]) else (if j<4313 then [0, 0, 24, 63, 63] else [0, 0, 25, 63, 63])) else (if j<4316 then (if j<4315 then [0, 0, 26, 63, 63] else [0, 0, 27, 63, 63]) else (if j<4317 then [0, 1, 27, 63, 63] else (if j<4318 then [0, 0, 28, 63, 63] else [0, 8, 28, 63, 63])))) else (if j<4324 then (if j<4321 then (if j<4320 then [0, 0, 29, 63, 63] else [0, 8, 29, 63, 63]) else (if j<4322 then [0, 0, 30, 63, 63] else (if j<4323 then [0, 2, 30, 63, 63] else [0, 4, 30, 63, 63]))) else (if j<4326 then (if j<4325 then [0, 6, 30, 63, 63] else [2, 6, 30, 63, 63]) else (if j<4327 then [0, 8, 30, 63, 63] else (if j<4328 then [0, 10, 30, 63, 63] else [0, 12, 30, 63, 63]))))))) else (if j<4367 then (if j<4348 then (if j<4338 then (if j<4333 then (if j<4331 then (if j<4330 then [4, 12, 30, 63, 63] else [0, 14, 30, 63, 63]) else (if j<4332 then [2, 14, 30, 63, 63] else [4, 14, 30, 63, 63])) else (if j<4335 then (if j<4334 then [6, 14, 30, 63, 63] else [0, 0, 31, 63, 63]) else (if j<4336 then [0, 1, 31, 63, 63] else (if j<4337 then [0, 2, 31, 63, 63] else [0, 3, 31, 63, 63])))) else (if j<4343 then (if j<4340 then (if j<4339 then [1, 3, 31, 63, 63] else [0, 4, 31, 63, 63]) else (if j<4341 then [0, 5, 31, 63, 63] else (if j<4342 then [0, 6, 31, 63, 63] else [2, 6, 31, 63, 63]))) else (if j<4345 then (if j<4344 then [0, 7, 31, 63, 63] else [1, 7, 31, 63, 63]) else (if j<4346 then [2, 7, 31, 63, 63] else (if j<4347 then [3, 7, 31, 63, 63] else [0, 8, 31, 63, 63]))))) else (if j<4357 then (if j<4352 then (if j<4350 then (if j<4349 then [0, 9, 31, 63, 63] else [0, 10, 31, 63, 63]) else (if j<4351 then [0, 11, 31, 63, 63] else [1, 11, 31, 63, 63])) else (if j<4354 then (if j<4353 then [0, 12, 31, 63, 63] else [0, 13, 31, 63, 63]) else (if j<4355 then [0, 14, 31, 63, 63] else (if j<4356 then [2, 14, 31, 63, 63] else [4, 14, 31, 63, 63])))) else (if j<4362 then (if j<4359 then (if j<4358 then [6, 14, 31, 63, 63] else [0, 15, 31, 63, 63]) else (if j<4360 then [1, 15, 31, 63, 63] else (if j<4361 then [2, 15, 31, 63, 63] else [3, 15, 31, 63, 63]))) else (if j<4364 then (if j<4363 then [4, 15, 31, 63, 63] else [5, 15, 31, 63, 63]) else (if j<4365 then [6, 15, 31, 63, 63] else (if j<4366 then [7, 15, 31, 63, 63] else [0, 0, 32, 63, 63])))))) else (if j<4386 then (if j<4376 then (if j<4371 then (if j<4369 then (if j<4368 then [0, 0, 33, 63, 63] else [0, 0, 34, 63, 63]) else (if j<4370 then [0, 0, 35, 63, 63] else [0, 1, 35, 63, 63])) else (if j<4373 then (if j<4372 then [0, 0, 36, 63, 63] else [0, 0, 37, 63, 63]) else (if j<4374 then [0, 0, 38, 63, 63] else (if j<4375 then [0, 2, 38, 63, 63] else [0, 0, 39, 63, 63])))) else (if j<4381 then (if j<4378 then (if j<4377 then [0, 1, 39, 63, 63] else [0, 2, 39, 63, 63]) else (if j<4379 then [0, 3, 39, 63, 63] else (if j<4380 then [1, 3, 39, 63, 63] else [0, 0, 40, 63, 63]))) else (if j<4383 then (if j<4382 then [0, 0, 41, 63, 63] else [0, 0, 42, 63, 63]) else (if j<4384 then [0, 0, 43, 63, 63] else (if j<4385 then [0, 1, 43, 63, 63] else [0, 0, 44, 63, 63]))))) else (if j<4395 then (if j<4390 then (if j<4388 then (if j<4387 then [0, 0, 45, 63, 63] else [0, 0, 46, 63, 63]) else (if j<4389 then [0, 2, 46, 63, 63] else [0, 4, 46, 63, 63])) else (if j<4392 then (if j<4391 then [0, 6, 46, 63, 63] else [2, 6, 46, 63, 63]) else (if j<4393 then [0, 0, 47, 63, 63] else (if j<4394 then [0, 1, 47, 63, 63] else [0, 2, 47, 63, 63])))) else (if j<4400 then (if j<4397 then (if j<4396 then [0, 3, 47, 63, 63] else [1, 3, 47, 63, 63]) else (if j<4398 then [0, 4, 47, 63, 63] else (if j<4399 then [0, 5, 47, 63, 63] else [0, 6, 47, 63, 63]))) else (if j<4402 then (if j<4401 then [2, 6, 47, 63, 63] else [0, 7, 47, 63, 63]) else (if j<4403 then [1, 7, 47, 63, 63] else (if j<4404 then [2, 7, 47, 63, 63] else [3, 7, 47, 63, 63])))))))) else (if j<4481 then (if j<4443 then (if j<4424 then (if j<4414 then (if j<4409 then (if j<4407 then (if j<4406 then [0, 0, 48, 63, 63] else [0, 32, 48, 63, 63]) else (if j<4408 then [0, 0, 49, 63, 63] else [0, 32, 49, 63, 63])) else (if j<4411 then (if j<4410 then [0, 0, 50, 63, 63] else [0, 32, 50, 63, 63]) else (if j<4412 then [0, 0, 51, 63, 63] else (if j<4413 then [0, 1, 51, 63, 63] else [0, 32, 51, 63, 63])))) else (if j<4419 then (if j<4416 then (if j<4415 then [0, 33, 51, 63, 63] else [0, 0, 52, 63, 63]) else (if j<4417 then [0, 32, 52, 63, 63] else (if j<4418 then [0, 0, 53, 63, 63] else [0, 32, 53, 63, 63]))) else (if j<4421 then (if j<4420 then [0, 0, 54, 63, 63] else [0, 2, 54, 63, 63]) else (if j<4422 then [0, 32, 54, 63, 63] else (if j<4423 then [0, 34, 54, 63, 63] else [0, 0, 55, 63, 63]))))) else (if j<4433 then (if j<4428 then (if j<4426 then (if j<4425 then [0, 1, 55, 63, 63] else [0, 2, 55, 63, 63]) else (if j<4427 then [0, 3, 55, 63, 63] else [1, 3, 55, 63, 63])) else (if j<4430 then (if j<4429 then [0, 32, 55, 63, 63] else [0, 33, 55, 63, 63]) else (if j<4431 then [0, 34, 55, 63, 63] else (if j<4432 then [0, 35, 55, 63, 63] else [1, 35, 55, 63, 63])))) else (if j<4438 then (if j<4435 then (if j<4434 then [0, 0, 56, 63, 63] else [0, 16, 56, 63, 63]) else (if j<4436 then [0, 32, 56, 63, 63] else (if j<4437 then [0, 48, 56, 63, 63] else [32, 48, 56, 63, 63]))) else (if j<4440 then (if j<4439 then [0, 0, 57, 63, 63] else [0, 16, 57, 63, 63]) else (if j<4441 then [0, 32, 57, 63, 63] else (if j<4442 then [0, 48, 57, 63, 63] else [32, 48, 57, 63, 63])))))) else (if j<4462 then (if j<4452 then (if j<4447 then (if j<4445 then (if j<4444 then [0, 0, 58, 63, 63] else [0, 16, 58, 63, 63]) else (if j<4446 then [0, 32, 58, 63, 63] else [0, 48, 58, 63, 63])) else (if j<4449 then (if j<4448 then [32, 48, 58, 63, 63] else [0, 0, 59, 63, 63]) else (if j<4450 then [0, 1, 59, 63, 63] else (if j<4451 then [0, 16, 59, 63, 63] else [0, 17, 59, 63, 63])))) else (if j<4457 then (if j<4454 then (if j<4453 then [0, 32, 59, 63, 63] else [0, 33, 59, 63, 63]) else (if j<4455 then [0, 48, 59, 63, 63] else (if j<4456 then [32, 48, 59, 63, 63] else [0, 49, 59, 63, 63]))) else (if j<4459 then (if j<4458 then [32, 49, 59, 63, 63] else [0, 0, 60, 63, 63]) else (if j<4460 then [0, 8, 60, 63, 63] else (if j<4461 then [0, 16, 60, 63, 63] else [0, 24, 60, 63, 63]))))) else (if j<4471 then (if j<4466 then (if j<4464 then (if j<4463 then [0, 32, 60, 63, 63] else [0, 40, 60, 63, 63]) else (if j<4465 then [0, 48, 60, 63, 63] else [32, 48, 60, 63, 63])) else (if j<4468 then (if j<4467 then [0, 56, 60, 63, 63] else [16, 56, 60, 63, 63]) else (if j<4469 then [32, 56, 60, 63, 63] else (if j<4470 then [48, 56, 60, 63, 63] else [0, 0, 61, 63, 63])))) else (if j<4476 then (if j<4473 then (if j<4472 then [0, 8, 61, 63, 63] else [0, 16, 61, 63, 63]) else (if j<4474 then [0, 24, 61, 63, 63] else (if j<4475 then [0, 32, 61, 63, 63] else [0, 40, 61, 63, 63]))) else (if j<4478 then (if j<4477 then [0, 48, 61, 63, 63] else [32, 48, 61, 63, 63]) else (if j<4479 then [0, 56, 61, 63, 63] else (if j<4480 then [16, 56, 61, 63, 63] else [32, 56, 61, 63, 63]))))))) else (if j<4519 then (if j<4500 then (if j<4490 then (if j<4485 then (if j<4483 then (if j<4482 then [48, 56, 61, 63, 63] else [0, 0, 62, 63, 63]) else (if j<4484 then [0, 2, 62, 63, 63] else [0, 4, 62, 63, 63])) else (if j<4487 then (if j<4486 then [0, 6, 62, 63, 63] else [2, 6, 62, 63, 63]) else (if j<4488 then [0, 8, 62, 63, 63] else (if j<4489 then [0, 10, 62, 63, 63] else [0, 12, 62, 63, 63])))) else (if j<4495 then (if j<4492 then (if j<4491 then [4, 12, 62, 63, 63] else [0, 14, 62, 63, 63]) else (if j<4493 then [2, 14, 62, 63, 63] else (if j<4494 then [4, 14, 62, 63, 63] else [6, 14, 62, 63, 63]))) else (if j<4497 then (if j<4496 then [0, 16, 62, 63, 63] else [0, 18, 62, 63, 63]) else (if j<4498 then [0, 20, 62, 63, 63] else (if j<4499 then [0, 22, 62, 63, 63] else [2, 22, 62, 63, 63]))))) else (if j<4509 then (if j<4504 then (if j<4502 then (if j<4501 then [0, 24, 62, 63, 63] else [0, 26, 62, 63, 63]) else (if j<4503 then [0, 28, 62, 63, 63] else [4, 28, 62, 63, 63])) else (if j<4506 then (if j<4505 then [8, 28, 62, 63, 63] else [12, 28, 62, 63, 63]) else (if j<4507 then [0, 30, 62, 63, 63] else (if j<4508 then [2, 30, 62, 63, 63] else [4, 30, 62, 63, 63])))) else (if j<4514 then (if j<4511 then (if j<4510 then [6, 30, 62, 63, 63] else [8, 30, 62, 63, 63]) else (if j<4512 then [10, 30, 62, 63, 63] else (if j<4513 then [12, 30, 62, 63, 63] else [14, 30, 62, 63, 63]))) else (if j<4516 then (if j<4515 then [0, 32, 62, 63, 63] else [0, 34, 62, 63, 63]) else (if j<4517 then [0, 36, 62, 63, 63] else (if j<4518 then [0, 38, 62, 63, 63] else [2, 38, 62, 63, 63])))))) else (if j<4538 then (if j<4528 then (if j<4523 then (if j<4521 then (if j<4520 then [0, 40, 62, 63, 63] else [0, 42, 62, 63, 63]) else (if j<4522 then [0, 44, 62, 63, 63] else [4, 44, 62, 63, 63])) else (if j<4525 then (if j<4524 then [0, 46, 62, 63, 63] else [2, 46, 62, 63, 63]) else (if j<4526 then [4, 46, 62, 63, 63] else (if j<4527 then [6, 46, 62, 63, 63] else [0, 48, 62, 63, 63])))) else (if j<4533 then (if j<4530 then (if j<4529 then [32, 48, 62, 63, 63] else [0, 50, 62, 63, 63]) else (if j<4531 then [32, 50, 62, 63, 63] else (if j<4532 then [0, 52, 62, 63, 63] else [32, 52, 62, 63, 63]))) else (if j<4535 then (if j<4534 then [0, 54, 62, 63, 63] else [2, 54, 62, 63, 63]) else (if j<4536 then [32, 54, 62, 63, 63] else (if j<4537 then [34, 54, 62, 63, 63] else [0, 56, 62, 63, 63]))))) else (if j<4547 then (if j<4542 then (if j<4540 then (if j<4539 then [16, 56, 62, 63, 63] else [32, 56, 62, 63, 63]) else (if j<4541 then [48, 56, 62, 63, 63] else [0, 58, 62, 63, 63])) else (if j<4544 then (if j<4543 then [16, 58, 62, 63, 63] else [32, 58, 62, 63, 63]) else (if j<4545 then [48, 58, 62, 63, 63] else (if j<4546 then [0, 60, 62, 63, 63] else [4, 60, 62, 63, 63])))) else (if j<4552 then (if j<4549 then (if j<4548 then [8, 60, 62, 63, 63] else [12, 60, 62, 63, 63]) else (if j<4550 then [16, 60, 62, 63, 63] else (if j<4551 then [20, 60, 62, 63, 63] else [24, 60, 62, 63, 63]))) else (if j<4554 then (if j<4553 then [28, 60, 62, 63, 63] else [32, 60, 62, 63, 63]) else (if j<4555 then [36, 60, 62, 63, 63] else (if j<4556 then [40, 60, 62, 63, 63] else [44, 60, 62, 63, 63]))))))))) else (if j<4709 then (if j<4633 then (if j<4595 then (if j<4576 then (if j<4566 then (if j<4561 then (if j<4559 then (if j<4558 then [48, 60, 62, 63, 63] else [52, 60, 62, 63, 63]) else (if j<4560 then [56, 60, 62, 63, 63] else [60, 60, 62, 63, 63])) else (if j<4563 then (if j<4562 then [0, 62, 62, 63, 63] else [2, 62, 62, 63, 63]) else (if j<4564 then [4, 62, 62, 63, 63] else (if j<4565 then [6, 62, 62, 63, 63] else [8, 62, 62, 63, 63])))) else (if j<4571 then (if j<4568 then (if j<4567 then [10, 62, 62, 63, 63] else [12, 62, 62, 63, 63]) else (if j<4569 then [14, 62, 62, 63, 63] else (if j<4570 then [16, 62, 62, 63, 63] else [18, 62, 62, 63, 63]))) else (if j<4573 then (if j<4572 then [20, 62, 62, 63, 63] else [22, 62, 62, 63, 63]) else (if j<4574 then [24, 62, 62, 63, 63] else (if j<4575 then [26, 62, 62, 63, 63] else [28, 62, 62, 63, 63]))))) else (if j<4585 then (if j<4580 then (if j<4578 then (if j<4577 then [30, 62, 62, 63, 63] else [32, 62, 62, 63, 63]) else (if j<4579 then [34, 62, 62, 63, 63] else [36, 62, 62, 63, 63])) else (if j<4582 then (if j<4581 then [38, 62, 62, 63, 63] else [40, 62, 62, 63, 63]) else (if j<4583 then [42, 62, 62, 63, 63] else (if j<4584 then [44, 62, 62, 63, 63] else [46, 62, 62, 63, 63])))) else (if j<4590 then (if j<4587 then (if j<4586 then [48, 62, 62, 63, 63] else [50, 62, 62, 63, 63]) else (if j<4588 then [52, 62, 62, 63, 63] else (if j<4589 then [54, 62, 62, 63, 63] else [56, 62, 62, 63, 63]))) else (if j<4592 then (if j<4591 then [58, 62, 62, 63, 63] else [60, 62, 62, 63, 63]) else (if j<4593 then [62, 62, 62, 63, 63] else (if j<4594 then [0, 0, 63, 63, 63] else [0, 1, 63, 63, 63])))))) else (if j<4614 then (if j<4604 then (if j<4599 then (if j<4597 then (if j<4596 then [0, 2, 63, 63, 63] else [0, 3, 63, 63, 63]) else (if j<4598 then [1, 3, 63, 63, 63] else [0, 4, 63, 63, 63])) else (if j<4601 then (if j<4600 then [0, 5, 63, 63, 63] else [0, 6, 63, 63, 63]) else (if j<4602 then [2, 6, 63, 63, 63] else (if j<4603 then [0, 7, 63, 63, 63] else [1, 7, 63, 63, 63])))) else (if j<4609 then (if j<4606 then (if j<4605 then [2, 7, 63, 63, 63] else [3, 7, 63, 63, 63]) else (if j<4607 then [0, 8, 63, 63, 63] else (if j<4608 then [0, 9, 63, 63, 63] else [0, 10, 63, 63, 63]))) else (if j<4611 then (if j<4610 then [0, 11, 63, 63, 63] else [1, 11, 63, 63, 63]) else (if j<4612 then [0, 12, 63, 63, 63] else (if j<4613 then [0, 13, 63, 63, 63] else [0, 14, 63, 63, 63]))))) else (if j<4623 then (if j<4618 then (if j<4616 then (if j<4615 then [2, 14, 63, 63, 63] else [4, 14, 63, 63, 63]) else (if j<4617 then [6, 14, 63, 63, 63] else [0, 15, 63, 63, 63])) else (if j<4620 then (if j<4619 then [1, 15, 63, 63, 63] else [2, 15, 63, 63, 63]) else (if j<4621 then [3, 15, 63, 63, 63] else (if j<4622 then [4, 15, 63, 63, 63] else [5, 15, 63, 63, 63])))) else (if j<4628 then (if j<4625 then (if j<4624 then [6, 15, 63, 63, 63] else [7, 15, 63, 63, 63]) else (if j<4626 then [0, 16, 63, 63, 63] else (if j<4627 then [0, 17, 63, 63, 63] else [0, 18, 63, 63, 63]))) else (if j<4630 then (if j<4629 then [0, 19, 63, 63, 63] else [1, 19, 63, 63, 63]) else (if j<4631 then [0, 20, 63, 63, 63] else (if j<4632 then [0, 21, 63, 63, 63] else [0, 22, 63, 63, 63]))))))) else (if j<4671 then (if j<4652 then (if j<4642 then (if j<4637 then (if j<4635 then (if j<4634 then [2, 22, 63, 63, 63] else [0, 23, 63, 63, 63]) else (if j<4636 then [1, 23, 63, 63, 63] else [2, 23, 63, 63, 63])) else (if j<4639 then (if j<4638 then [3, 23, 63, 63, 63] else [0, 24, 63, 63, 63]) else (if j<4640 then [0, 25, 63, 63, 63] else (if j<4641 then [0, 26, 63, 63, 63] else [0, 27, 63, 63, 63])))) else (if j<4647 then (if j<4644 then (if j<4643 then [1, 27, 63, 63, 63] else [0, 28, 63, 63, 63]) else (if j<4645 then [8, 28, 63, 63, 63] else (if j<4646 then [0, 29, 63, 63, 63] else [8, 29, 63, 63, 63]))) else (if j<4649 then (if j<4648 then [0, 30, 63, 63, 63] else [2, 30, 63, 63, 63]) else (if j<4650 then [4, 30, 63, 63, 63] else (if j<4651 then [6, 30, 63, 63, 63] else [8, 30, 63, 63, 63]))))) else (if j<4661 then (if j<4656 then (if j<4654 then (if j<4653 then [10, 30, 63, 63, 63] else [12, 30, 63, 63, 63]) else (if j<4655 then [14, 30, 63, 63, 63] else [0, 31, 63, 63, 63])) else (if j<4658 then (if j<4657 then [1, 31, 63, 63, 63] else [2, 31, 63, 63, 63]) else (if j<4659 then [3, 31, 63, 63, 63] else (if j<4660 then [4, 31, 63, 63, 63] else [5, 31, 63, 63, 63])))) else (if j<4666 then (if j<4663 then (if j<4662 then [6, 31, 63, 63, 63] else [7, 31, 63, 63, 63]) else (if j<4664 then [8, 31, 63, 63, 63] else (if j<4665 then [9, 31, 63, 63, 63] else [10, 31, 63, 63, 63]))) else (if j<4668 then (if j<4667 then [11, 31, 63, 63, 63] else [12, 31, 63, 63, 63]) else (if j<4669 then [13, 31, 63, 63, 63] else (if j<4670 then [14, 31, 63, 63, 63] else [15, 31, 63, 63, 63])))))) else (if j<4690 then (if j<4680 then (if j<4675 then (if j<4673 then (if j<4672 then [0, 32, 63, 63, 63] else [0, 33, 63, 63, 63]) else (if j<4674 then [0, 34, 63, 63, 63] else [0, 35, 63, 63, 63])) else (if j<4677 then (if j<4676 then [1, 35, 63, 63, 63] else [0, 36, 63, 63, 63]) else (if j<4678 then [0, 37, 63, 63, 63] else (if j<4679 then [0, 38, 63, 63, 63] else [2, 38, 63, 63, 63])))) else (if j<4685 then (if j<4682 then (if j<4681 then [0, 39, 63, 63, 63] else [1, 39, 63, 63, 63]) else (if j<4683 then [2, 39, 63, 63, 63] else (if j<4684 then [3, 39, 63, 63, 63] else [0, 40, 63, 63, 63]))) else (if j<4687 then (if j<4686 then [0, 41, 63, 63, 63] else [0, 42, 63, 63, 63]) else (if j<4688 then [0, 43, 63, 63, 63] else (if j<4689 then [1, 43, 63, 63, 63] else [0, 44, 63, 63, 63]))))) else (if j<4699 then (if j<4694 then (if j<4692 then (if j<4691 then [0, 45, 63, 63, 63] else [0, 46, 63, 63, 63]) else (if j<4693 then [2, 46, 63, 63, 63] else [4, 46, 63, 63, 63])) else (if j<4696 then (if j<4695 then [6, 46, 63, 63, 63] else [0, 47, 63, 63, 63]) else (if j<4697 then [1, 47, 63, 63, 63] else (if j<4698 then [2, 47, 63, 63, 63] else [3, 47, 63, 63, 63])))) else (if j<4704 then (if j<4701 then (if j<4700 then [4, 47, 63, 63, 63] else [5, 47, 63, 63, 63]) else (if j<4702 then [6, 47, 63, 63, 63] else (if j<4703 then [7, 47, 63, 63, 63] else [0, 48, 63, 63, 63]))) else (if j<4706 then (if j<4705 then [32, 48, 63, 63, 63] else [0, 49, 63, 63, 63]) else (if j<4707 then [32, 49, 63, 63, 63] else (if j<4708 then [0, 50, 63, 63, 63] else [32, 50, 63, 63, 63])))))))) else (if j<4785 then (if j<4747 then (if j<4728 then (if j<4718 then (if j<4713 then (if j<4711 then (if j<4710 then [0, 51, 63, 63, 63] else [1, 51, 63, 63, 63]) else (if j<4712 then [32, 51, 63, 63, 63] else [33, 51, 63, 63, 63])) else (if j<4715 then (if j<4714 then [0, 52, 63, 63, 63] else [32, 52, 63, 63, 63]) else (if j<4716 then [0, 53, 63, 63, 63] else (if j<4717 then [32, 53, 63, 63, 63] else [0, 54, 63, 63, 63])))) else (if j<4723 then (if j<4720 then (if j<4719 then [2, 54, 63, 63, 63] else [32, 54, 63, 63, 63]) else (if j<4721 then [34, 54, 63, 63, 63] else (if j<4722 then [0, 55, 63, 63, 63] else [1, 55, 63, 63, 63]))) else (if j<4725 then (if j<4724 then [2, 55, 63, 63, 63] else [3, 55, 63, 63, 63]) else (if j<4726 then [32, 55, 63, 63, 63] else (if j<4727 then [33, 55, 63, 63, 63] else [34, 55, 63, 63, 63]))))) else (if j<4737 then (if j<4732 then (if j<4730 then (if j<4729 then [35, 55, 63, 63, 63] else [0, 56, 63, 63, 63]) else (if j<4731 then [16, 56, 63, 63, 63] else [32, 56, 63, 63, 63])) else (if j<4734 then (if j<4733 then [48, 56, 63, 63, 63] else [0, 57, 63, 63, 63]) else (if j<4735 then [16, 57, 63, 63, 63] else (if j<4736 then [32, 57, 63, 63, 63] else [48, 57, 63, 63, 63])))) else (if j<4742 then (if j<4739 then (if j<4738 then [0, 58, 63, 63, 63] else [16, 58, 63, 63, 63]) else (if j<4740 then [32, 58, 63, 63, 63] else (if j<4741 then [48, 58, 63, 63, 63] else [0, 59, 63, 63, 63]))) else (if j<4744 then (if j<4743 then [1, 59, 63, 63, 63] else [16, 59, 63, 63, 63]) else (if j<4745 then [17, 59, 63, 63, 63] else (if j<4746 then [32, 59, 63, 63, 63] else [33, 59, 63, 63, 63])))))) else (if j<4766 then (if j<4756 then (if j<4751 then (if j<4749 then (if j<4748 then [48, 59, 63, 63, 63] else [49, 59, 63, 63, 63]) else (if j<4750 then [0, 60, 63, 63, 63] else [8, 60, 63, 63, 63])) else (if j<4753 then (if j<4752 then [16, 60, 63, 63, 63] else [24, 60, 63, 63, 63]) else (if j<4754 then [32, 60, 63, 63, 63] else (if j<4755 then [40, 60, 63, 63, 63] else [48, 60, 63, 63, 63])))) else (if j<4761 then (if j<4758 then (if j<4757 then [56, 60, 63, 63, 63] else [0, 61, 63, 63, 63]) else (if j<4759 then [8, 61, 63, 63, 63] else (if j<4760 then [16, 61, 63, 63, 63] else [24, 61, 63, 63, 63]))) else (if j<4763 then (if j<4762 then [32, 61, 63, 63, 63] else [40, 61, 63, 63, 63]) else (if j<4764 then [48, 61, 63, 63, 63] else (if j<4765 then [56, 61, 63, 63, 63] else [0, 62, 63, 63, 63]))))) else (if j<4775 then (if j<4770 then (if j<4768 then (if j<4767 then [2, 62, 63, 63, 63] else [4, 62, 63, 63, 63]) else (if j<4769 then [6, 62, 63, 63, 63] else [8, 62, 63, 63, 63])) else (if j<4772 then (if j<4771 then [10, 62, 63, 63, 63] else [12, 62, 63, 63, 63]) else (if j<4773 then [14, 62, 63, 63, 63] else (if j<4774 then [16, 62, 63, 63, 63] else [18, 62, 63, 63, 63])))) else (if j<4780 then (if j<4777 then (if j<4776 then [20, 62, 63, 63, 63] else [22, 62, 63, 63, 63]) else (if j<4778 then [24, 62, 63, 63, 63] else (if j<4779 then [26, 62, 63, 63, 63] else [28, 62, 63, 63, 63]))) else (if j<4782 then (if j<4781 then [30, 62, 63, 63, 63] else [32, 62, 63, 63, 63]) else (if j<4783 then [34, 62, 63, 63, 63] else (if j<4784 then [36, 62, 63, 63, 63] else [38, 62, 63, 63, 63]))))))) else (if j<4823 then (if j<4804 then (if j<4794 then (if j<4789 then (if j<4787 then (if j<4786 then [40, 62, 63, 63, 63] else [42, 62, 63, 63, 63]) else (if j<4788 then [44, 62, 63, 63, 63] else [46, 62, 63, 63, 63])) else (if j<4791 then (if j<4790 then [48, 62, 63, 63, 63] else [50, 62, 63, 63, 63]) else (if j<4792 then [52, 62, 63, 63, 63] else (if j<4793 then [54, 62, 63, 63, 63] else [56, 62, 63, 63, 63])))) else (if j<4799 then (if j<4796 then (if j<4795 then [58, 62, 63, 63, 63] else [60, 62, 63, 63, 63]) else (if j<4797 then [62, 62, 63, 63, 63] else (if j<4798 then [0, 63, 63, 63, 63] else [1, 63, 63, 63, 63]))) else (if j<4801 then (if j<4800 then [2, 63, 63, 63, 63] else [3, 63, 63, 63, 63]) else (if j<4802 then [4, 63, 63, 63, 63] else (if j<4803 then [5, 63, 63, 63, 63] else [6, 63, 63, 63, 63]))))) else (if j<4813 then (if j<4808 then (if j<4806 then (if j<4805 then [7, 63, 63, 63, 63] else [8, 63, 63, 63, 63]) else (if j<4807 then [9, 63, 63, 63, 63] else [10, 63, 63, 63, 63])) else (if j<4810 then (if j<4809 then [11, 63, 63, 63, 63] else [12, 63, 63, 63, 63]) else (if j<4811 then [13, 63, 63, 63, 63] else (if j<4812 then [14, 63, 63, 63, 63] else [15, 63, 63, 63, 63])))) else (if j<4818 then (if j<4815 then (if j<4814 then [16, 63, 63, 63, 63] else [17, 63, 63, 63, 63]) else (if j<4816 then [18, 63, 63, 63, 63] else (if j<4817 then [19, 63, 63, 63, 63] else [20, 63, 63, 63, 63]))) else (if j<4820 then (if j<4819 then [21, 63, 63, 63, 63] else [22, 63, 63, 63, 63]) else (if j<4821 then [23, 63, 63, 63, 63] else (if j<4822 then [24, 63, 63, 63, 63] else [25, 63, 63, 63, 63])))))) else (if j<4842 then (if j<4832 then (if j<4827 then (if j<4825 then (if j<4824 then [26, 63, 63, 63, 63] else [27, 63, 63, 63, 63]) else (if j<4826 then [28, 63, 63, 63, 63] else [29, 63, 63, 63, 63])) else (if j<4829 then (if j<4828 then [30, 63, 63, 63, 63] else [31, 63, 63, 63, 63]) else (if j<4830 then [32, 63, 63, 63, 63] else (if j<4831 then [33, 63, 63, 63, 63] else [34, 63, 63, 63, 63])))) else (if j<4837 then (if j<4834 then (if j<4833 then [35, 63, 63, 63, 63] else [36, 63, 63, 63, 63]) else (if j<4835 then [37, 63, 63, 63, 63] else (if j<4836 then [38, 63, 63, 63, 63] else [39, 63, 63, 63, 63]))) else (if j<4839 then (if j<4838 then [40, 63, 63, 63, 63] else [41, 63, 63, 63, 63]) else (if j<4840 then [42, 63, 63, 63, 63] else (if j<4841 then [43, 63, 63, 63, 63] else [44, 63, 63, 63, 63]))))) else (if j<4851 then (if j<4846 then (if j<4844 then (if j<4843 then [45, 63, 63, 63, 63] else [46, 63, 63, 63, 63]) else (if j<4845 then [47, 63, 63, 63, 63] else [48, 63, 63, 63, 63])) else (if j<4848 then (if j<4847 then [49, 63, 63, 63, 63] else [50, 63, 63, 63, 63]) else (if j<4849 then [51, 63, 63, 63, 63] else (if j<4850 then [52, 63, 63, 63, 63] else [53, 63, 63, 63, 63])))) else (if j<4856 then (if j<4853 then (if j<4852 then [54, 63, 63, 63, 63] else [55, 63, 63, 63, 63]) else (if j<4854 then [56, 63, 63, 63, 63] else (if j<4855 then [57, 63, 63, 63, 63] else [58, 63, 63, 63, 63]))) else (if j<4858 then (if j<4857 then [59, 63, 63, 63, 63] else [60, 63, 63, 63, 63]) else (if j<4859 then [61, 63, 63, 63, 63] else (if j<4860 then [62, 63, 63, 63, 63] else [63, 63, 63, 63, 63])))))))))))))
def state (i : Fin 4861) : State :=
  ⟨(codes i).map (fun c => decode ⟨c % 64, Nat.mod_lt _ (by decide)⟩)⟩
set_option maxHeartbeats 0 in
def succ (i : Fin 4861) : List (Fin 4861) :=
  let j := i.val
  (if j<2430 then (if j<1215 then (if j<607 then (if j<303 then (if j<151 then (if j<75 then (if j<37 then (if j<18 then (if j<9 then (if j<4 then (if j<2 then (if j<1 then [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64] else [65]) else (if j<3 then [66] else [67])) else (if j<6 then (if j<5 then [68, 69] else [70]) else (if j<7 then [71] else (if j<8 then [72, 73] else [74, 75, 76, 77])))) else (if j<13 then (if j<11 then (if j<10 then [78] else [79]) else (if j<12 then [80] else [81, 82])) else (if j<15 then (if j<14 then [83, 84] else [85, 86]) else (if j<16 then [87, 88, 89, 90] else (if j<17 then [91, 92, 93, 94, 95, 96, 97, 98] else [99]))))) else (if j<27 then (if j<22 then (if j<20 then (if j<19 then [100] else [101]) else (if j<21 then [102, 103] else [104])) else (if j<24 then (if j<23 then [105] else [106, 107]) else (if j<25 then [108, 109, 110, 111] else (if j<26 then [112, 113] else [114, 115])))) else (if j<32 then (if j<29 then (if j<28 then [116, 117] else [118, 119, 120, 121]) else (if j<30 then [122, 123, 124, 125] else (if j<31 then [126, 127, 128, 129] else [130, 131, 132, 133, 134, 135, 136, 137]))) else (if j<34 then (if j<33 then [138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153] else [154, 155]) else (if j<35 then [156, 157] else (if j<36 then [158, 159] else [160, 161, 162, 163])))))) else (if j<56 then (if j<46 then (if j<41 then (if j<39 then (if j<38 then [164, 165] else [166, 167]) else (if j<40 then [168, 169, 170, 171] else [172, 173, 174, 175, 176, 177, 178, 179])) else (if j<43 then (if j<42 then [180, 181] else [182, 183]) else (if j<44 then [184, 185] else (if j<45 then [186, 187, 188, 189] else [190, 191, 192, 193])))) else (if j<51 then (if j<48 then (if j<47 then [194, 195, 196, 197] else [198, 199, 200, 201, 202, 203, 204, 205]) else (if j<49 then [206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221] else (if j<50 then [222, 223, 224, 225] else [226, 227, 228, 229]))) else (if j<53 then (if j<52 then [230, 231, 232, 233] else [234, 235, 236, 237, 238, 239, 240, 241]) else (if j<54 then [242, 243, 244, 245] else (if j<55 then [246, 247, 248, 249] else [250, 251, 252, 253, 254, 255, 256, 257]))))) else (if j<65 then (if j<60 then (if j<58 then (if j<57 then [258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273] else [274, 275, 276, 277, 278, 279, 280, 281]) else (if j<59 then [282, 283, 284, 285, 286, 287, 288, 289] else [290, 291, 292, 293, 294, 295, 296, 297])) else (if j<62 then (if j<61 then [298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313] else [314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329]) else (if j<63 then [330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345] else (if j<64 then [346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377] else [378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441])))) else (if j<70 then (if j<67 then (if j<66 then [442] else [443]) else (if j<68 then [444] else (if j<69 then [445] else [446]))) else (if j<72 then (if j<71 then [447] else [448]) else (if j<73 then [449] else (if j<74 then [450] else [451]))))))) else (if j<113 then (if j<94 then (if j<84 then (if j<79 then (if j<77 then (if j<76 then [452] else [453]) else (if j<78 then [454, 455] else [456])) else (if j<81 then (if j<80 then [457] else [458]) else (if j<82 then [459] else (if j<83 then [460] else [461])))) else (if j<89 then (if j<86 then (if j<85 then [462] else [463]) else (if j<87 then [464] else (if j<88 then [465] else [466]))) else (if j<91 then (if j<90 then [467] else [468, 469]) else (if j<92 then [470] else (if j<93 then [471] else [472]))))) else (if j<103 then (if j<98 then (if j<96 then (if j<95 then [473, 474] else [475]) else (if j<97 then [476] else [477, 478])) else (if j<100 then (if j<99 then [479, 480, 481, 482] else [483]) else (if j<101 then [484] else (if j<102 then [485] else [486])))) else (if j<108 then (if j<105 then (if j<104 then [487] else [488]) else (if j<106 then [489] else (if j<107 then [490] else [491]))) else (if j<110 then (if j<109 then [492] else [493]) else (if j<111 then [494] else (if j<112 then [495, 496] else [497])))))) else (if j<132 then (if j<122 then (if j<117 then (if j<115 then (if j<114 then [498] else [499]) else (if j<116 then [500] else [501])) else (if j<119 then (if j<118 then [502] else [503]) else (if j<120 then [504] else (if j<121 then [505] else [506])))) else (if j<127 then (if j<124 then (if j<123 then [507] else [508]) else (if j<125 then [509] else (if j<126 then [510, 511] else [512]))) else (if j<129 then (if j<128 then [513] else [514]) else (if j<130 then [515] else (if j<131 then [516] else [517]))))) else (if j<141 then (if j<136 then (if j<134 then (if j<133 then [518] else [519, 520]) else (if j<135 then [521] else [522])) else (if j<138 then (if j<137 then [523, 524] else [525, 526, 527, 528]) else (if j<139 then [529] else (if j<140 then [530] else [531])))) else (if j<146 then (if j<143 then (if j<142 then [532, 533] else [534]) else (if j<144 then [535] else (if j<145 then [536, 537] else [538, 539, 540, 541]))) else (if j<148 then (if j<147 then [542] else [543]) else (if j<149 then [544] else (if j<150 then [545, 546] else [547])))))))) else (if j<227 then (if j<189 then (if j<170 then (if j<160 then (if j<155 then (if j<153 then (if j<152 then [548] else [549, 550, 551, 552]) else (if j<154 then [553, 554, 555, 556, 557, 558, 559, 560] else [561])) else (if j<157 then (if j<156 then [562, 563] else [564]) else (if j<158 then [565, 566] else (if j<159 then [567] else [568, 569])))) else (if j<165 then (if j<162 then (if j<161 then [570] else [571]) else (if j<163 then [572, 573] else (if j<164 then [574, 575] else [576]))) else (if j<167 then (if j<166 then [577, 578] else [579]) else (if j<168 then [580, 581] else (if j<169 then [582] else [583]))))) else (if j<179 then (if j<174 then (if j<172 then (if j<171 then [584, 585] else [586, 587]) else (if j<173 then [588] else [589])) else (if j<176 then (if j<175 then [590] else [591, 592]) else (if j<177 then [593, 594] else (if j<178 then [595, 596] else [597, 598])))) else (if j<184 then (if j<181 then (if j<180 then [599, 600, 601, 602] else [603]) else (if j<182 then [604] else (if j<183 then [605] else [606]))) else (if j<186 then (if j<185 then [607] else [608]) else (if j<187 then [609] else (if j<188 then [610] else [611])))))) else (if j<208 then (if j<198 then (if j<193 then (if j<191 then (if j<190 then [612] else [613]) else (if j<192 then [614] else [615])) else (if j<195 then (if j<194 then [616] else [617]) else (if j<196 then [618] else (if j<197 then [619] else [620])))) else (if j<203 then (if j<200 then (if j<199 then [621] else [622]) else (if j<201 then [623] else (if j<202 then [624, 625] else [626]))) else (if j<205 then (if j<204 then [627] else [628]) else (if j<206 then [629, 630] else (if j<207 then [631] else [632]))))) else (if j<217 then (if j<212 then (if j<210 then (if j<209 then [633] else [634, 635]) else (if j<211 then [636] else [637])) else (if j<214 then (if j<213 then [638, 639] else [640, 641, 642, 643]) else (if j<215 then [644] else (if j<216 then [645] else [646])))) else (if j<222 then (if j<219 then (if j<218 then [647, 648] else [649]) else (if j<220 then [650] else (if j<221 then [651, 652] else [653, 654, 655, 656]))) else (if j<224 then (if j<223 then [657] else [658]) else (if j<225 then [659, 660] else (if j<226 then [661, 662, 663, 664] else [665]))))))) else (if j<265 then (if j<246 then (if j<236 then (if j<231 then (if j<229 then (if j<228 then [666] else [667, 668]) else (if j<230 then [669, 670, 671, 672] else [673])) else (if j<233 then (if j<232 then [674] else [675, 676]) else (if j<234 then [677, 678, 679, 680] else (if j<235 then [681] else [682])))) else (if j<241 then (if j<238 then (if j<237 then [683] else [684]) else (if j<239 then [685, 686] else (if j<240 then [687, 688] else [689, 690, 691, 692]))) else (if j<243 then (if j<242 then [693, 694, 695, 696] else [697]) else (if j<244 then [698] else (if j<245 then [699, 700] else [701, 702]))))) else (if j<255 then (if j<250 then (if j<248 then (if j<247 then [703] else [704]) else (if j<249 then [705, 706] else [707, 708])) else (if j<252 then (if j<251 then [709] else [710]) else (if j<253 then [711] else (if j<254 then [712] else [713, 714])))) else (if j<260 then (if j<257 then (if j<256 then [715, 716] else [717, 718]) else (if j<258 then [719, 720] else (if j<259 then [721] else [722]))) else (if j<262 then (if j<261 then [723] else [724, 725]) else (if j<263 then [726] else (if j<264 then [727] else [728])))))) else (if j<284 then (if j<274 then (if j<269 then (if j<267 then (if j<266 then [729, 730] else [731, 732]) else (if j<268 then [733, 734] else [735, 736])) else (if j<271 then (if j<270 then [737, 738, 739, 740] else [741, 742]) else (if j<272 then [743, 744] else (if j<273 then [745, 746] else [747, 748, 749, 750])))) else (if j<279 then (if j<276 then (if j<275 then [751] else [752]) else (if j<277 then [753] else (if j<278 then [754, 755] else [756]))) else (if j<281 then (if j<280 then [757] else [758, 759, 760, 761]) else (if j<282 then [762, 763, 764, 765, 766, 767, 768, 769] else (if j<283 then [770] else [771]))))) else (if j<293 then (if j<288 then (if j<286 then (if j<285 then [772] else [773, 774]) else (if j<287 then [775] else [776])) else (if j<290 then (if j<289 then [777, 778, 779, 780] else [781, 782, 783, 784, 785, 786, 787, 788]) else (if j<291 then [789] else (if j<292 then [790] else [791])))) else (if j<298 then (if j<295 then (if j<294 then [792] else [793]) else (if j<296 then [794] else (if j<297 then [795, 796, 797, 798] else [799, 800, 801, 802]))) else (if j<300 then (if j<299 then [803] else [804]) else (if j<301 then [805] else (if j<302 then [806] else [807]))))))))) else (if j<455 then (if j<379 then (if j<341 then (if j<322 then (if j<312 then (if j<307 then (if j<305 then (if j<304 then [808] else [809]) else (if j<306 then [810] else [811])) else (if j<309 then (if j<308 then [812] else [813]) else (if j<310 then [814] else (if j<311 then [815, 816, 817, 818] else [819, 820, 821, 822])))) else (if j<317 then (if j<314 then (if j<313 then [823, 824, 825, 826] else [827, 828, 829, 830]) else (if j<315 then [831] else (if j<316 then [832] else [833]))) else (if j<319 then (if j<318 then [834, 835] else [836]) else (if j<320 then [837] else (if j<321 then [838, 839] else [840, 841, 842, 843]))))) else (if j<331 then (if j<326 then (if j<324 then (if j<323 then [844] else [845]) else (if j<325 then [846] else [847, 848])) else (if j<328 then (if j<327 then [849, 850] else [851, 852]) else (if j<329 then [853, 854, 855, 856, 857, 858, 859, 860] else (if j<330 then [861, 862, 863, 864, 865, 866, 867, 868, 869, 870, 871, 872, 873, 874, 875, 876] else [877])))) else (if j<336 then (if j<333 then (if j<332 then [878] else [879]) else (if j<334 then [880] else (if j<335 then [881] else [882]))) else (if j<338 then (if j<337 then [883, 884] else [885, 886]) else (if j<339 then [887] else (if j<340 then [888] else [889])))))) else (if j<360 then (if j<350 then (if j<345 then (if j<343 then (if j<342 then [890] else [891, 892]) else (if j<344 then [893, 894] else [895, 896, 897, 898, 899, 900, 901, 902])) else (if j<347 then (if j<346 then [903, 904, 905, 906, 907, 908, 909, 910] else [911]) else (if j<348 then [912] else (if j<349 then [913] else [914, 915])))) else (if j<355 then (if j<352 then (if j<351 then [916] else [917]) else (if j<353 then [918, 919] else (if j<354 then [920, 921, 922, 923] else [924]))) else (if j<357 then (if j<356 then [925] else [926]) else (if j<358 then [927, 928] else (if j<359 then [929] else [930]))))) else (if j<369 then (if j<364 then (if j<362 then (if j<361 then [931, 932, 933, 934] else [935, 936, 937, 938, 939, 940, 941, 942]) else (if j<363 then [943] else [944])) else (if j<366 then (if j<365 then [945] else [946, 947]) else (if j<367 then [948] else (if j<368 then [949] else [950, 951])))) else (if j<374 then (if j<371 then (if j<370 then [952, 953, 954, 955] else [956, 957]) else (if j<372 then [958, 959] else (if j<373 then [960, 961] else [962, 963, 964, 965]))) else (if j<376 then (if j<375 then [966, 967, 968, 969] else [970, 971, 972, 973]) else (if j<377 then [974, 975, 976, 977, 978, 979, 980, 981, 982, 983, 984, 985, 986, 987, 988, 989] else (if j<378 then [990, 991, 992, 993, 994, 995, 996, 997, 998, 999, 1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021] else [1022]))))))) else (if j<417 then (if j<398 then (if j<388 then (if j<383 then (if j<381 then (if j<380 then [1023] else [1024]) else (if j<382 then [1025, 1026] else [1027])) else (if j<385 then (if j<384 then [1028] else [1029, 1030]) else (if j<386 then [1031, 1032, 1033, 1034] else (if j<387 then [1035] else [1036])))) else (if j<393 then (if j<390 then (if j<389 then [1037] else [1038, 1039]) else (if j<391 then [1040] else (if j<392 then [1041] else [1042, 1043, 1044, 1045]))) else (if j<395 then (if j<394 then [1046, 1047, 1048, 1049, 1050, 1051, 1052, 1053] else [1054]) else (if j<396 then [1055] else (if j<397 then [1056] else [1057, 1058]))))) else (if j<407 then (if j<402 then (if j<400 then (if j<399 then [1059] else [1060]) else (if j<401 then [1061, 1062] else [1063, 1064, 1065, 1066])) else (if j<404 then (if j<403 then [1067] else [1068]) else (if j<405 then [1069] else (if j<406 then [1070, 1071] else [1072, 1073])))) else (if j<412 then (if j<409 then (if j<408 then [1074, 1075] else [1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083]) else (if j<410 then [1084, 1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099] else (if j<411 then [1100] else [1101]))) else (if j<414 then (if j<413 then [1102] else [1103, 1104]) else (if j<415 then [1105] else (if j<416 then [1106] else [1107, 1108])))))) else (if j<436 then (if j<426 then (if j<421 then (if j<419 then (if j<418 then [1109, 1110, 1111, 1112] else [1113]) else (if j<420 then [1114] else [1115])) else (if j<423 then (if j<422 then [1116, 1117] else [1118]) else (if j<424 then [1119] else (if j<425 then [1120, 1121, 1122, 1123] else [1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131])))) else (if j<431 then (if j<428 then (if j<427 then [1132, 1133] else [1134, 1135]) else (if j<429 then [1136, 1137] else (if j<430 then [1138, 1139, 1140, 1141] else [1142, 1143]))) else (if j<433 then (if j<432 then [1144, 1145] else [1146, 1147, 1148, 1149]) else (if j<434 then [1150, 1151, 1152, 1153, 1154, 1155, 1156, 1157] else (if j<435 then [1158, 1159, 1160, 1161] else [1162, 1163, 1164, 1165]))))) else (if j<445 then (if j<440 then (if j<438 then (if j<437 then [1166, 1167, 1168, 1169] else [1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177]) else (if j<439 then [1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185] else [1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193])) else (if j<442 then (if j<441 then [1194, 1195, 1196, 1197, 1198, 1199, 1200, 1201, 1202, 1203, 1204, 1205, 1206, 1207, 1208, 1209, 1210, 1211, 1212, 1213, 1214, 1215, 1216, 1217, 1218, 1219, 1220, 1221, 1222, 1223, 1224, 1225] else [1226, 1227, 1228, 1229, 1230, 1231, 1232, 1233, 1234, 1235, 1236, 1237, 1238, 1239, 1240, 1241, 1242, 1243, 1244, 1245, 1246, 1247, 1248, 1249, 1250, 1251, 1252, 1253, 1254, 1255, 1256, 1257, 1258, 1259, 1260, 1261, 1262, 1263, 1264, 1265, 1266, 1267, 1268, 1269, 1270, 1271, 1272, 1273, 1274, 1275, 1276, 1277, 1278, 1279, 1280, 1281, 1282, 1283, 1284, 1285, 1286, 1287, 1288, 1289]) else (if j<443 then [1290] else (if j<444 then [1291] else [1292])))) else (if j<450 then (if j<447 then (if j<446 then [1293] else [1294]) else (if j<448 then [1295] else (if j<449 then [1296] else [1297]))) else (if j<452 then (if j<451 then [1298] else [1299]) else (if j<453 then [1300] else (if j<454 then [1301] else [1302])))))))) else (if j<531 then (if j<493 then (if j<474 then (if j<464 then (if j<459 then (if j<457 then (if j<456 then [1303] else [1304]) else (if j<458 then [1305] else [1306])) else (if j<461 then (if j<460 then [1307] else [1308]) else (if j<462 then [1309] else (if j<463 then [1310] else [1311])))) else (if j<469 then (if j<466 then (if j<465 then [1312] else [1313]) else (if j<467 then [1314] else (if j<468 then [1315] else [1316]))) else (if j<471 then (if j<470 then [1317] else [1318]) else (if j<472 then [1319] else (if j<473 then [1320] else [1321]))))) else (if j<483 then (if j<478 then (if j<476 then (if j<475 then [1322] else [1323]) else (if j<477 then [1324] else [1325])) else (if j<480 then (if j<479 then [1326] else [1327]) else (if j<481 then [1328] else (if j<482 then [1329] else [1330, 1331])))) else (if j<488 then (if j<485 then (if j<484 then [1332] else [1333]) else (if j<486 then [1334] else (if j<487 then [1335] else [1336]))) else (if j<490 then (if j<489 then [1337] else [1338]) else (if j<491 then [1339] else (if j<492 then [1340] else [1341])))))) else (if j<512 then (if j<502 then (if j<497 then (if j<495 then (if j<494 then [1342] else [1343]) else (if j<496 then [1344] else [1345])) else (if j<499 then (if j<498 then [1346] else [1347]) else (if j<500 then [1348] else (if j<501 then [1349] else [1350])))) else (if j<507 then (if j<504 then (if j<503 then [1351] else [1352]) else (if j<505 then [1353] else (if j<506 then [1354] else [1355]))) else (if j<509 then (if j<508 then [1356] else [1357]) else (if j<510 then [1358] else (if j<511 then [1359] else [1360]))))) else (if j<521 then (if j<516 then (if j<514 then (if j<513 then [1361] else [1362]) else (if j<515 then [1363] else [1364])) else (if j<518 then (if j<517 then [1365] else [1366]) else (if j<519 then [1367] else (if j<520 then [1368] else [1369])))) else (if j<526 then (if j<523 then (if j<522 then [1370] else [1371]) else (if j<524 then [1372] else (if j<525 then [1373] else [1374]))) else (if j<528 then (if j<527 then [1375] else [1376]) else (if j<529 then [1377, 1378] else (if j<530 then [1379] else [1380]))))))) else (if j<569 then (if j<550 then (if j<540 then (if j<535 then (if j<533 then (if j<532 then [1381] else [1382]) else (if j<534 then [1383] else [1384])) else (if j<537 then (if j<536 then [1385] else [1386]) else (if j<538 then [1387] else (if j<539 then [1388] else [1389])))) else (if j<545 then (if j<542 then (if j<541 then [1390] else [1391, 1392]) else (if j<543 then [1393] else (if j<544 then [1394] else [1395]))) else (if j<547 then (if j<546 then [1396] else [1397]) else (if j<548 then [1398] else (if j<549 then [1399] else [1400]))))) else (if j<559 then (if j<554 then (if j<552 then (if j<551 then [1401] else [1402]) else (if j<553 then [1403, 1404] else [1405])) else (if j<556 then (if j<555 then [1406] else [1407]) else (if j<557 then [1408, 1409] else (if j<558 then [1410] else [1411])))) else (if j<564 then (if j<561 then (if j<560 then [1412, 1413] else [1414, 1415, 1416, 1417]) else (if j<562 then [1418] else (if j<563 then [1419] else [1420, 1421]))) else (if j<566 then (if j<565 then [1422] else [1423]) else (if j<567 then [1424, 1425] else (if j<568 then [1426] else [1427])))))) else (if j<588 then (if j<578 then (if j<573 then (if j<571 then (if j<570 then [1428, 1429] else [1430]) else (if j<572 then [1431] else [1432])) else (if j<575 then (if j<574 then [1433, 1434] else [1435]) else (if j<576 then [1436, 1437] else (if j<577 then [1438] else [1439])))) else (if j<583 then (if j<580 then (if j<579 then [1440] else [1441]) else (if j<581 then [1442] else (if j<582 then [1443] else [1444]))) else (if j<585 then (if j<584 then [1445] else [1446]) else (if j<586 then [1447] else (if j<587 then [1448] else [1449]))))) else (if j<597 then (if j<592 then (if j<590 then (if j<589 then [1450] else [1451]) else (if j<591 then [1452] else [1453])) else (if j<594 then (if j<593 then [1454] else [1455]) else (if j<595 then [1456] else (if j<596 then [1457] else [1458])))) else (if j<602 then (if j<599 then (if j<598 then [1459] else [1460]) else (if j<600 then [1461] else (if j<601 then [1462] else [1463]))) else (if j<604 then (if j<603 then [1464] else [1465]) else (if j<605 then [1466] else (if j<606 then [1467] else [1468])))))))))) else (if j<911 then (if j<759 then (if j<683 then (if j<645 then (if j<626 then (if j<616 then (if j<611 then (if j<609 then (if j<608 then [1469] else [1470]) else (if j<610 then [1471] else [1472])) else (if j<613 then (if j<612 then [1473] else [1474]) else (if j<614 then [1475] else (if j<615 then [1476] else [1477])))) else (if j<621 then (if j<618 then (if j<617 then [1478] else [1479]) else (if j<619 then [1480] else (if j<620 then [1481] else [1482]))) else (if j<623 then (if j<622 then [1483] else [1484]) else (if j<624 then [1485] else (if j<625 then [1486] else [1487]))))) else (if j<635 then (if j<630 then (if j<628 then (if j<627 then [1488] else [1489]) else (if j<629 then [1490] else [1491])) else (if j<632 then (if j<631 then [1492] else [1493]) else (if j<633 then [1494] else (if j<634 then [1495] else [1496])))) else (if j<640 then (if j<637 then (if j<636 then [1497] else [1498]) else (if j<638 then [1499] else (if j<639 then [1500] else [1501]))) else (if j<642 then (if j<641 then [1502] else [1503]) else (if j<643 then [1504] else (if j<644 then [1505, 1506] else [1507])))))) else (if j<664 then (if j<654 then (if j<649 then (if j<647 then (if j<646 then [1508] else [1509]) else (if j<648 then [1510] else [1511])) else (if j<651 then (if j<650 then [1512] else [1513]) else (if j<652 then [1514] else (if j<653 then [1515] else [1516])))) else (if j<659 then (if j<656 then (if j<655 then [1517] else [1518]) else (if j<657 then [1519, 1520] else (if j<658 then [1521] else [1522]))) else (if j<661 then (if j<660 then [1523] else [1524, 1525]) else (if j<662 then [1526] else (if j<663 then [1527] else [1528, 1529]))))) else (if j<673 then (if j<668 then (if j<666 then (if j<665 then [1530, 1531, 1532, 1533] else [1534]) else (if j<667 then [1535] else [1536])) else (if j<670 then (if j<669 then [1537, 1538] else [1539]) else (if j<671 then [1540] else (if j<672 then [1541, 1542] else [1543, 1544, 1545, 1546])))) else (if j<678 then (if j<675 then (if j<674 then [1547] else [1548]) else (if j<676 then [1549] else (if j<677 then [1550, 1551] else [1552]))) else (if j<680 then (if j<679 then [1553] else [1554, 1555]) else (if j<681 then [1556, 1557] else (if j<682 then [1558] else [1559]))))))) else (if j<721 then (if j<702 then (if j<692 then (if j<687 then (if j<685 then (if j<684 then [1560] else [1561]) else (if j<686 then [1562] else [1563, 1564])) else (if j<689 then (if j<688 then [1565] else [1566, 1567]) else (if j<690 then [1568] else (if j<691 then [1569] else [1570, 1571])))) else (if j<697 then (if j<694 then (if j<693 then [1572, 1573] else [1574]) else (if j<695 then [1575] else (if j<696 then [1576, 1577] else [1578, 1579]))) else (if j<699 then (if j<698 then [1580] else [1581]) else (if j<700 then [1582] else (if j<701 then [1583] else [1584]))))) else (if j<711 then (if j<706 then (if j<704 then (if j<703 then [1585] else [1586]) else (if j<705 then [1587] else [1588])) else (if j<708 then (if j<707 then [1589] else [1590]) else (if j<709 then [1591] else (if j<710 then [1592] else [1593])))) else (if j<716 then (if j<713 then (if j<712 then [1594] else [1595]) else (if j<714 then [1596] else (if j<715 then [1597] else [1598]))) else (if j<718 then (if j<717 then [1599] else [1600]) else (if j<719 then [1601] else (if j<720 then [1602] else [1603])))))) else (if j<740 then (if j<730 then (if j<725 then (if j<723 then (if j<722 then [1604] else [1605]) else (if j<724 then [1606] else [1607])) else (if j<727 then (if j<726 then [1608] else [1609]) else (if j<728 then [1610] else (if j<729 then [1611] else [1612])))) else (if j<735 then (if j<732 then (if j<731 then [1613] else [1614]) else (if j<733 then [1615] else (if j<734 then [1616] else [1617]))) else (if j<737 then (if j<736 then [1618] else [1619]) else (if j<738 then [1620] else (if j<739 then [1621] else [1622]))))) else (if j<749 then (if j<744 then (if j<742 then (if j<741 then [1623] else [1624]) else (if j<743 then [1625] else [1626])) else (if j<746 then (if j<745 then [1627] else [1628]) else (if j<747 then [1629] else (if j<748 then [1630] else [1631])))) else (if j<754 then (if j<751 then (if j<750 then [1632] else [1633]) else (if j<752 then [1634] else (if j<753 then [1635] else [1636]))) else (if j<756 then (if j<755 then [1637] else [1638]) else (if j<757 then [1639] else (if j<758 then [1640] else [1641])))))))) else (if j<835 then (if j<797 then (if j<778 then (if j<768 then (if j<763 then (if j<761 then (if j<760 then [1642] else [1643, 1644]) else (if j<762 then [1645, 1646, 1647, 1648] else [1649])) else (if j<765 then (if j<764 then [1650] else [1651]) else (if j<766 then [1652, 1653] else (if j<767 then [1654] else [1655])))) else (if j<773 then (if j<770 then (if j<769 then [1656, 1657, 1658, 1659] else [1660, 1661, 1662, 1663, 1664, 1665, 1666, 1667]) else (if j<771 then [1668] else (if j<772 then [1669] else [1670]))) else (if j<775 then (if j<774 then [1671] else [1672]) else (if j<776 then [1673] else (if j<777 then [1674] else [1675]))))) else (if j<787 then (if j<782 then (if j<780 then (if j<779 then [1676] else [1677, 1678]) else (if j<781 then [1679, 1680, 1681, 1682] else [1683])) else (if j<784 then (if j<783 then [1684] else [1685]) else (if j<785 then [1686] else (if j<786 then [1687] else [1688])))) else (if j<792 then (if j<789 then (if j<788 then [1689, 1690, 1691, 1692] else [1693, 1694, 1695, 1696]) else (if j<790 then [1697] else (if j<791 then [1698] else [1699]))) else (if j<794 then (if j<793 then [1700] else [1701]) else (if j<795 then [1702] else (if j<796 then [1703] else [1704])))))) else (if j<816 then (if j<806 then (if j<801 then (if j<799 then (if j<798 then [1705, 1706] else [1707, 1708]) else (if j<800 then [1709] else [1710])) else (if j<803 then (if j<802 then [1711] else [1712, 1713]) else (if j<804 then [1714] else (if j<805 then [1715] else [1716])))) else (if j<811 then (if j<808 then (if j<807 then [1717] else [1718]) else (if j<809 then [1719] else (if j<810 then [1720] else [1721]))) else (if j<813 then (if j<812 then [1722] else [1723]) else (if j<814 then [1724] else (if j<815 then [1725] else [1726]))))) else (if j<825 then (if j<820 then (if j<818 then (if j<817 then [1727] else [1728, 1729]) else (if j<819 then [1730, 1731] else [1732])) else (if j<822 then (if j<821 then [1733] else [1734, 1735]) else (if j<823 then [1736, 1737] else (if j<824 then [1738] else [1739])))) else (if j<830 then (if j<827 then (if j<826 then [1740] else [1741, 1742]) else (if j<828 then [1743] else (if j<829 then [1744] else [1745]))) else (if j<832 then (if j<831 then [1746, 1747] else [1748]) else (if j<833 then [1749] else (if j<834 then [1750] else [1751]))))))) else (if j<873 then (if j<854 then (if j<844 then (if j<839 then (if j<837 then (if j<836 then [1752] else [1753]) else (if j<838 then [1754] else [1755])) else (if j<841 then (if j<840 then [1756] else [1757]) else (if j<842 then [1758] else (if j<843 then [1759] else [1760, 1761])))) else (if j<849 then (if j<846 then (if j<845 then [1762] else [1763]) else (if j<847 then [1764] else (if j<848 then [1765] else [1766]))) else (if j<851 then (if j<850 then [1767] else [1768]) else (if j<852 then [1769] else (if j<853 then [1770] else [1771]))))) else (if j<863 then (if j<858 then (if j<856 then (if j<855 then [1772] else [1773]) else (if j<857 then [1774, 1775] else [1776])) else (if j<860 then (if j<859 then [1777] else [1778, 1779, 1780, 1781]) else (if j<861 then [1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789] else (if j<862 then [1790] else [1791])))) else (if j<868 then (if j<865 then (if j<864 then [1792] else [1793, 1794]) else (if j<866 then [1795] else (if j<867 then [1796] else [1797, 1798]))) else (if j<870 then (if j<869 then [1799, 1800, 1801, 1802] else [1803]) else (if j<871 then [1804] else (if j<872 then [1805] else [1806, 1807])))))) else (if j<892 then (if j<882 then (if j<877 then (if j<875 then (if j<874 then [1808, 1809] else [1810, 1811]) else (if j<876 then [1812, 1813, 1814, 1815, 1816, 1817, 1818, 1819] else [1820, 1821, 1822, 1823, 1824, 1825, 1826, 1827, 1828, 1829, 1830, 1831, 1832, 1833, 1834, 1835])) else (if j<879 then (if j<878 then [1836] else [1837]) else (if j<880 then [1838] else (if j<881 then [1839] else [1840])))) else (if j<887 then (if j<884 then (if j<883 then [1841] else [1842]) else (if j<885 then [1843] else (if j<886 then [1844] else [1845]))) else (if j<889 then (if j<888 then [1846] else [1847]) else (if j<890 then [1848] else (if j<891 then [1849] else [1850]))))) else (if j<901 then (if j<896 then (if j<894 then (if j<893 then [1851] else [1852]) else (if j<895 then [1853] else [1854])) else (if j<898 then (if j<897 then [1855] else [1856]) else (if j<899 then [1857] else (if j<900 then [1858] else [1859])))) else (if j<906 then (if j<903 then (if j<902 then [1860, 1861, 1862, 1863] else [1864, 1865, 1866, 1867]) else (if j<904 then [1868] else (if j<905 then [1869] else [1870]))) else (if j<908 then (if j<907 then [1871] else [1872]) else (if j<909 then [1873] else (if j<910 then [1874, 1875] else [1876, 1877, 1878, 1879]))))))))) else (if j<1063 then (if j<987 then (if j<949 then (if j<930 then (if j<920 then (if j<915 then (if j<913 then (if j<912 then [1880] else [1881]) else (if j<914 then [1882] else [1883])) else (if j<917 then (if j<916 then [1884] else [1885]) else (if j<918 then [1886] else (if j<919 then [1887] else [1888])))) else (if j<925 then (if j<922 then (if j<921 then [1889] else [1890]) else (if j<923 then [1891] else (if j<924 then [1892, 1893] else [1894]))) else (if j<927 then (if j<926 then [1895] else [1896]) else (if j<928 then [1897] else (if j<929 then [1898] else [1899]))))) else (if j<939 then (if j<934 then (if j<932 then (if j<931 then [1900] else [1901]) else (if j<933 then [1902] else [1903])) else (if j<936 then (if j<935 then [1904, 1905] else [1906]) else (if j<937 then [1907] else (if j<938 then [1908] else [1909, 1910])))) else (if j<944 then (if j<941 then (if j<940 then [1911] else [1912]) else (if j<942 then [1913, 1914] else (if j<943 then [1915, 1916, 1917, 1918] else [1919]))) else (if j<946 then (if j<945 then [1920] else [1921]) else (if j<947 then [1922] else (if j<948 then [1923] else [1924])))))) else (if j<968 then (if j<958 then (if j<953 then (if j<951 then (if j<950 then [1925] else [1926]) else (if j<952 then [1927] else [1928])) else (if j<955 then (if j<954 then [1929] else [1930]) else (if j<956 then [1931, 1932] else (if j<957 then [1933] else [1934])))) else (if j<963 then (if j<960 then (if j<959 then [1935] else [1936]) else (if j<961 then [1937] else (if j<962 then [1938] else [1939]))) else (if j<965 then (if j<964 then [1940] else [1941]) else (if j<966 then [1942] else (if j<967 then [1943] else [1944]))))) else (if j<977 then (if j<972 then (if j<970 then (if j<969 then [1945] else [1946, 1947]) else (if j<971 then [1948] else [1949])) else (if j<974 then (if j<973 then [1950] else [1951, 1952]) else (if j<975 then [1953] else (if j<976 then [1954] else [1955])))) else (if j<982 then (if j<979 then (if j<978 then [1956, 1957] else [1958]) else (if j<980 then [1959] else (if j<981 then [1960, 1961] else [1962, 1963, 1964, 1965]))) else (if j<984 then (if j<983 then [1966] else [1967]) else (if j<985 then [1968] else (if j<986 then [1969, 1970] else [1971, 1972]))))))) else (if j<1025 then (if j<1006 then (if j<996 then (if j<991 then (if j<989 then (if j<988 then [1973, 1974] else [1975, 1976, 1977, 1978, 1979, 1980, 1981, 1982]) else (if j<990 then [1983, 1984, 1985, 1986, 1987, 1988, 1989, 1990, 1991, 1992, 1993, 1994, 1995, 1996, 1997, 1998] else [1999])) else (if j<993 then (if j<992 then [2000] else [2001]) else (if j<994 then [2002, 2003] else (if j<995 then [2004] else [2005])))) else (if j<1001 then (if j<998 then (if j<997 then [2006, 2007] else [2008, 2009, 2010, 2011]) else (if j<999 then [2012] else (if j<1000 then [2013] else [2014]))) else (if j<1003 then (if j<1002 then [2015, 2016] else [2017]) else (if j<1004 then [2018] else (if j<1005 then [2019, 2020, 2021, 2022] else [2023, 2024, 2025, 2026, 2027, 2028, 2029, 2030]))))) else (if j<1015 then (if j<1010 then (if j<1008 then (if j<1007 then [2031] else [2032]) else (if j<1009 then [2033] else [2034, 2035])) else (if j<1012 then (if j<1011 then [2036] else [2037]) else (if j<1013 then [2038, 2039] else (if j<1014 then [2040, 2041, 2042, 2043] else [2044, 2045])))) else (if j<1020 then (if j<1017 then (if j<1016 then [2046, 2047] else [2048, 2049]) else (if j<1018 then [2050, 2051, 2052, 2053] else (if j<1019 then [2054, 2055, 2056, 2057] else [2058, 2059, 2060, 2061]))) else (if j<1022 then (if j<1021 then [2062, 2063, 2064, 2065, 2066, 2067, 2068, 2069, 2070, 2071, 2072, 2073, 2074, 2075, 2076, 2077] else [2078, 2079, 2080, 2081, 2082, 2083, 2084, 2085, 2086, 2087, 2088, 2089, 2090, 2091, 2092, 2093, 2094, 2095, 2096, 2097, 2098, 2099, 2100, 2101, 2102, 2103, 2104, 2105, 2106, 2107, 2108, 2109]) else (if j<1023 then [2110] else (if j<1024 then [2111] else [2112])))))) else (if j<1044 then (if j<1034 then (if j<1029 then (if j<1027 then (if j<1026 then [2113] else [2114]) else (if j<1028 then [2115] else [2116])) else (if j<1031 then (if j<1030 then [2117] else [2118]) else (if j<1032 then [2119] else (if j<1033 then [2120] else [2121])))) else (if j<1039 then (if j<1036 then (if j<1035 then [2122, 2123] else [2124]) else (if j<1037 then [2125] else (if j<1038 then [2126] else [2127]))) else (if j<1041 then (if j<1040 then [2128] else [2129]) else (if j<1042 then [2130] else (if j<1043 then [2131] else [2132]))))) else (if j<1053 then (if j<1048 then (if j<1046 then (if j<1045 then [2133] else [2134, 2135]) else (if j<1047 then [2136] else [2137])) else (if j<1050 then (if j<1049 then [2138] else [2139, 2140]) else (if j<1051 then [2141] else (if j<1052 then [2142] else [2143, 2144])))) else (if j<1058 then (if j<1055 then (if j<1054 then [2145, 2146, 2147, 2148] else [2149]) else (if j<1056 then [2150] else (if j<1057 then [2151] else [2152]))) else (if j<1060 then (if j<1059 then [2153] else [2154]) else (if j<1061 then [2155] else (if j<1062 then [2156] else [2157])))))))) else (if j<1139 then (if j<1101 then (if j<1082 then (if j<1072 then (if j<1067 then (if j<1065 then (if j<1064 then [2158] else [2159]) else (if j<1066 then [2160] else [2161, 2162])) else (if j<1069 then (if j<1068 then [2163] else [2164]) else (if j<1070 then [2165] else (if j<1071 then [2166] else [2167])))) else (if j<1077 then (if j<1074 then (if j<1073 then [2168] else [2169]) else (if j<1075 then [2170] else (if j<1076 then [2171] else [2172]))) else (if j<1079 then (if j<1078 then [2173] else [2174]) else (if j<1080 then [2175, 2176] else (if j<1081 then [2177] else [2178]))))) else (if j<1091 then (if j<1086 then (if j<1084 then (if j<1083 then [2179, 2180] else [2181, 2182, 2183, 2184]) else (if j<1085 then [2185] else [2186])) else (if j<1088 then (if j<1087 then [2187] else [2188, 2189]) else (if j<1089 then [2190] else (if j<1090 then [2191] else [2192, 2193])))) else (if j<1096 then (if j<1093 then (if j<1092 then [2194, 2195, 2196, 2197] else [2198]) else (if j<1094 then [2199] else (if j<1095 then [2200] else [2201, 2202]))) else (if j<1098 then (if j<1097 then [2203] else [2204]) else (if j<1099 then [2205, 2206, 2207, 2208] else (if j<1100 then [2209, 2210, 2211, 2212, 2213, 2214, 2215, 2216] else [2217])))))) else (if j<1120 then (if j<1110 then (if j<1105 then (if j<1103 then (if j<1102 then [2218] else [2219]) else (if j<1104 then [2220] else [2221])) else (if j<1107 then (if j<1106 then [2222] else [2223]) else (if j<1108 then [2224] else (if j<1109 then [2225] else [2226])))) else (if j<1115 then (if j<1112 then (if j<1111 then [2227] else [2228]) else (if j<1113 then [2229, 2230] else (if j<1114 then [2231] else [2232]))) else (if j<1117 then (if j<1116 then [2233] else [2234]) else (if j<1118 then [2235] else (if j<1119 then [2236] else [2237]))))) else (if j<1129 then (if j<1124 then (if j<1122 then (if j<1121 then [2238] else [2239]) else (if j<1123 then [2240] else [2241, 2242])) else (if j<1126 then (if j<1125 then [2243] else [2244]) else (if j<1127 then [2245] else (if j<1128 then [2246, 2247] else [2248])))) else (if j<1134 then (if j<1131 then (if j<1130 then [2249] else [2250, 2251]) else (if j<1132 then [2252, 2253, 2254, 2255] else (if j<1133 then [2256] else [2257]))) else (if j<1136 then (if j<1135 then [2258] else [2259]) else (if j<1137 then [2260] else (if j<1138 then [2261] else [2262]))))))) else (if j<1177 then (if j<1158 then (if j<1148 then (if j<1143 then (if j<1141 then (if j<1140 then [2263] else [2264]) else (if j<1142 then [2265] else [2266])) else (if j<1145 then (if j<1144 then [2267] else [2268]) else (if j<1146 then [2269] else (if j<1147 then [2270] else [2271])))) else (if j<1153 then (if j<1150 then (if j<1149 then [2272] else [2273]) else (if j<1151 then [2274] else (if j<1152 then [2275] else [2276]))) else (if j<1155 then (if j<1154 then [2277, 2278] else [2279]) else (if j<1156 then [2280] else (if j<1157 then [2281] else [2282, 2283]))))) else (if j<1167 then (if j<1162 then (if j<1160 then (if j<1159 then [2284] else [2285]) else (if j<1161 then [2286] else [2287, 2288])) else (if j<1164 then (if j<1163 then [2289] else [2290]) else (if j<1165 then [2291] else (if j<1166 then [2292, 2293] else [2294])))) else (if j<1172 then (if j<1169 then (if j<1168 then [2295] else [2296]) else (if j<1170 then [2297, 2298] else (if j<1171 then [2299] else [2300]))) else (if j<1174 then (if j<1173 then [2301] else [2302]) else (if j<1175 then [2303] else (if j<1176 then [2304] else [2305, 2306])))))) else (if j<1196 then (if j<1186 then (if j<1181 then (if j<1179 then (if j<1178 then [2307, 2308] else [2309]) else (if j<1180 then [2310] else [2311])) else (if j<1183 then (if j<1182 then [2312] else [2313]) else (if j<1184 then [2314] else (if j<1185 then [2315, 2316] else [2317, 2318, 2319, 2320])))) else (if j<1191 then (if j<1188 then (if j<1187 then [2321] else [2322]) else (if j<1189 then [2323] else (if j<1190 then [2324] else [2325]))) else (if j<1193 then (if j<1192 then [2326] else [2327, 2328]) else (if j<1194 then [2329, 2330, 2331, 2332] else (if j<1195 then [2333] else [2334]))))) else (if j<1205 then (if j<1200 then (if j<1198 then (if j<1197 then [2335] else [2336, 2337]) else (if j<1199 then [2338] else [2339])) else (if j<1202 then (if j<1201 then [2340, 2341] else [2342, 2343, 2344, 2345]) else (if j<1203 then [2346] else (if j<1204 then [2347] else [2348])))) else (if j<1210 then (if j<1207 then (if j<1206 then [2349, 2350] else [2351]) else (if j<1208 then [2352] else (if j<1209 then [2353, 2354, 2355, 2356] else [2357, 2358, 2359, 2360, 2361, 2362, 2363, 2364]))) else (if j<1212 then (if j<1211 then [2365] else [2366]) else (if j<1213 then [2367] else (if j<1214 then [2368, 2369] else [2370]))))))))))) else (if j<1822 then (if j<1518 then (if j<1366 then (if j<1290 then (if j<1252 then (if j<1233 then (if j<1224 then (if j<1219 then (if j<1217 then (if j<1216 then [2371] else [2372, 2373]) else (if j<1218 then [2374, 2375, 2376, 2377] else [2378, 2379])) else (if j<1221 then (if j<1220 then [2380, 2381] else [2382, 2383]) else (if j<1222 then [2384, 2385, 2386, 2387] else (if j<1223 then [2388, 2389, 2390, 2391] else [2392, 2393, 2394, 2395])))) else (if j<1228 then (if j<1226 then (if j<1225 then [2396, 2397, 2398, 2399, 2400, 2401, 2402, 2403, 2404, 2405, 2406, 2407, 2408, 2409, 2410, 2411] else [2412, 2413, 2414, 2415, 2416, 2417, 2418, 2419, 2420, 2421, 2422, 2423, 2424, 2425, 2426, 2427, 2428, 2429, 2430, 2431, 2432, 2433, 2434, 2435, 2436, 2437, 2438, 2439, 2440, 2441, 2442, 2443]) else (if j<1227 then [2444] else [2445])) else (if j<1230 then (if j<1229 then [2446] else [2447, 2448]) else (if j<1231 then [2449] else (if j<1232 then [2450] else [2451, 2452]))))) else (if j<1242 then (if j<1237 then (if j<1235 then (if j<1234 then [2453, 2454, 2455, 2456] else [2457]) else (if j<1236 then [2458] else [2459])) else (if j<1239 then (if j<1238 then [2460, 2461] else [2462]) else (if j<1240 then [2463] else (if j<1241 then [2464, 2465, 2466, 2467] else [2468, 2469, 2470, 2471, 2472, 2473, 2474, 2475])))) else (if j<1247 then (if j<1244 then (if j<1243 then [2476] else [2477]) else (if j<1245 then [2478] else (if j<1246 then [2479, 2480] else [2481]))) else (if j<1249 then (if j<1248 then [2482] else [2483, 2484]) else (if j<1250 then [2485, 2486, 2487, 2488] else (if j<1251 then [2489] else [2490])))))) else (if j<1271 then (if j<1261 then (if j<1256 then (if j<1254 then (if j<1253 then [2491] else [2492, 2493]) else (if j<1255 then [2494, 2495] else [2496, 2497])) else (if j<1258 then (if j<1257 then [2498, 2499, 2500, 2501, 2502, 2503, 2504, 2505] else [2506, 2507, 2508, 2509, 2510, 2511, 2512, 2513, 2514, 2515, 2516, 2517, 2518, 2519, 2520, 2521]) else (if j<1259 then [2522] else (if j<1260 then [2523] else [2524])))) else (if j<1266 then (if j<1263 then (if j<1262 then [2525, 2526] else [2527]) else (if j<1264 then [2528] else (if j<1265 then [2529, 2530] else [2531, 2532, 2533, 2534]))) else (if j<1268 then (if j<1267 then [2535] else [2536]) else (if j<1269 then [2537] else (if j<1270 then [2538, 2539] else [2540]))))) else (if j<1280 then (if j<1275 then (if j<1273 then (if j<1272 then [2541] else [2542, 2543, 2544, 2545]) else (if j<1274 then [2546, 2547, 2548, 2549, 2550, 2551, 2552, 2553] else [2554, 2555])) else (if j<1277 then (if j<1276 then [2556, 2557] else [2558, 2559]) else (if j<1278 then [2560, 2561, 2562, 2563] else (if j<1279 then [2564, 2565] else [2566, 2567])))) else (if j<1285 then (if j<1282 then (if j<1281 then [2568, 2569, 2570, 2571] else [2572, 2573, 2574, 2575, 2576, 2577, 2578, 2579]) else (if j<1283 then [2580, 2581, 2582, 2583] else (if j<1284 then [2584, 2585, 2586, 2587] else [2588, 2589, 2590, 2591]))) else (if j<1287 then (if j<1286 then [2592, 2593, 2594, 2595, 2596, 2597, 2598, 2599] else [2600, 2601, 2602, 2603, 2604, 2605, 2606, 2607]) else (if j<1288 then [2608, 2609, 2610, 2611, 2612, 2613, 2614, 2615] else (if j<1289 then [2616, 2617, 2618, 2619, 2620, 2621, 2622, 2623, 2624, 2625, 2626, 2627, 2628, 2629, 2630, 2631, 2632, 2633, 2634, 2635, 2636, 2637, 2638, 2639, 2640, 2641, 2642, 2643, 2644, 2645, 2646, 2647] else [2648, 2649, 2650, 2651, 2652, 2653, 2654, 2655, 2656, 2657, 2658, 2659, 2660, 2661, 2662, 2663, 2664, 2665, 2666, 2667, 2668, 2669, 2670, 2671, 2672, 2673, 2674, 2675, 2676, 2677, 2678, 2679, 2680, 2681, 2682, 2683, 2684, 2685, 2686, 2687, 2688, 2689, 2690, 2691, 2692, 2693, 2694, 2695, 2696, 2697, 2698, 2699, 2700, 2701, 2702, 2703, 2704, 2705, 2706, 2707, 2708, 2709, 2710, 2711]))))))) else (if j<1328 then (if j<1309 then (if j<1299 then (if j<1294 then (if j<1292 then (if j<1291 then [2712] else [2713]) else (if j<1293 then [2714] else [2715])) else (if j<1296 then (if j<1295 then [2716] else [2717]) else (if j<1297 then [2718] else (if j<1298 then [2719] else [2720])))) else (if j<1304 then (if j<1301 then (if j<1300 then [2721] else [2722]) else (if j<1302 then [2723] else (if j<1303 then [2724] else [2725]))) else (if j<1306 then (if j<1305 then [2726] else [2727]) else (if j<1307 then [2728] else (if j<1308 then [2729] else [2730]))))) else (if j<1318 then (if j<1313 then (if j<1311 then (if j<1310 then [2731] else [2732]) else (if j<1312 then [2733] else [2734])) else (if j<1315 then (if j<1314 then [2735] else [2736]) else (if j<1316 then [2737] else (if j<1317 then [2738] else [2739])))) else (if j<1323 then (if j<1320 then (if j<1319 then [2740] else [2741]) else (if j<1321 then [2742] else (if j<1322 then [2743] else [2744]))) else (if j<1325 then (if j<1324 then [2745] else [2746]) else (if j<1326 then [2747] else (if j<1327 then [2748] else [2749])))))) else (if j<1347 then (if j<1337 then (if j<1332 then (if j<1330 then (if j<1329 then [2750] else [2751]) else (if j<1331 then [2752] else [2753])) else (if j<1334 then (if j<1333 then [2754] else [2755]) else (if j<1335 then [2756] else (if j<1336 then [2757] else [2758])))) else (if j<1342 then (if j<1339 then (if j<1338 then [2759] else [2760]) else (if j<1340 then [2761] else (if j<1341 then [2762] else [2763]))) else (if j<1344 then (if j<1343 then [2764] else [2765]) else (if j<1345 then [2766] else (if j<1346 then [2767] else [2768]))))) else (if j<1356 then (if j<1351 then (if j<1349 then (if j<1348 then [2769] else [2770]) else (if j<1350 then [2771] else [2772])) else (if j<1353 then (if j<1352 then [2773] else [2774]) else (if j<1354 then [2775] else (if j<1355 then [2776] else [2777])))) else (if j<1361 then (if j<1358 then (if j<1357 then [2778] else [2779]) else (if j<1359 then [2780] else (if j<1360 then [2781] else [2782]))) else (if j<1363 then (if j<1362 then [2783] else [2784]) else (if j<1364 then [2785] else (if j<1365 then [2786] else [2787])))))))) else (if j<1442 then (if j<1404 then (if j<1385 then (if j<1375 then (if j<1370 then (if j<1368 then (if j<1367 then [2788] else [2789]) else (if j<1369 then [2790] else [2791])) else (if j<1372 then (if j<1371 then [2792] else [2793]) else (if j<1373 then [2794] else (if j<1374 then [2795] else [2796])))) else (if j<1380 then (if j<1377 then (if j<1376 then [2797] else [2798]) else (if j<1378 then [2799] else (if j<1379 then [2800] else [2801]))) else (if j<1382 then (if j<1381 then [2802] else [2803]) else (if j<1383 then [2804] else (if j<1384 then [2805] else [2806]))))) else (if j<1394 then (if j<1389 then (if j<1387 then (if j<1386 then [2807] else [2808]) else (if j<1388 then [2809] else [2810])) else (if j<1391 then (if j<1390 then [2811] else [2812]) else (if j<1392 then [2813] else (if j<1393 then [2814] else [2815])))) else (if j<1399 then (if j<1396 then (if j<1395 then [2816] else [2817]) else (if j<1397 then [2818] else (if j<1398 then [2819] else [2820]))) else (if j<1401 then (if j<1400 then [2821] else [2822]) else (if j<1402 then [2823] else (if j<1403 then [2824] else [2825])))))) else (if j<1423 then (if j<1413 then (if j<1408 then (if j<1406 then (if j<1405 then [2826] else [2827]) else (if j<1407 then [2828] else [2829])) else (if j<1410 then (if j<1409 then [2830] else [2831]) else (if j<1411 then [2832] else (if j<1412 then [2833] else [2834])))) else (if j<1418 then (if j<1415 then (if j<1414 then [2835] else [2836]) else (if j<1416 then [2837] else (if j<1417 then [2838] else [2839, 2840]))) else (if j<1420 then (if j<1419 then [2841] else [2842]) else (if j<1421 then [2843] else (if j<1422 then [2844, 2845] else [2846]))))) else (if j<1432 then (if j<1427 then (if j<1425 then (if j<1424 then [2847] else [2848]) else (if j<1426 then [2849, 2850] else [2851])) else (if j<1429 then (if j<1428 then [2852] else [2853]) else (if j<1430 then [2854] else (if j<1431 then [2855] else [2856])))) else (if j<1437 then (if j<1434 then (if j<1433 then [2857] else [2858]) else (if j<1435 then [2859] else (if j<1436 then [2860] else [2861]))) else (if j<1439 then (if j<1438 then [2862] else [2863]) else (if j<1440 then [2864] else (if j<1441 then [2865] else [2866]))))))) else (if j<1480 then (if j<1461 then (if j<1451 then (if j<1446 then (if j<1444 then (if j<1443 then [2867] else [2868]) else (if j<1445 then [2869] else [2870])) else (if j<1448 then (if j<1447 then [2871] else [2872]) else (if j<1449 then [2873] else (if j<1450 then [2874] else [2875])))) else (if j<1456 then (if j<1453 then (if j<1452 then [2876] else [2877]) else (if j<1454 then [2878] else (if j<1455 then [2879] else [2880]))) else (if j<1458 then (if j<1457 then [2881] else [2882]) else (if j<1459 then [2883] else (if j<1460 then [2884] else [2885]))))) else (if j<1470 then (if j<1465 then (if j<1463 then (if j<1462 then [2886] else [2887]) else (if j<1464 then [2888] else [2889])) else (if j<1467 then (if j<1466 then [2890] else [2891]) else (if j<1468 then [2892] else (if j<1469 then [2893] else [2894])))) else (if j<1475 then (if j<1472 then (if j<1471 then [2895] else [2896]) else (if j<1473 then [2897] else (if j<1474 then [2898] else [2899]))) else (if j<1477 then (if j<1476 then [2900] else [2901]) else (if j<1478 then [2902] else (if j<1479 then [2903] else [2904])))))) else (if j<1499 then (if j<1489 then (if j<1484 then (if j<1482 then (if j<1481 then [2905] else [2906]) else (if j<1483 then [2907] else [2908])) else (if j<1486 then (if j<1485 then [2909] else [2910]) else (if j<1487 then [2911] else (if j<1488 then [2912] else [2913])))) else (if j<1494 then (if j<1491 then (if j<1490 then [2914] else [2915]) else (if j<1492 then [2916] else (if j<1493 then [2917] else [2918]))) else (if j<1496 then (if j<1495 then [2919] else [2920]) else (if j<1497 then [2921] else (if j<1498 then [2922] else [2923]))))) else (if j<1508 then (if j<1503 then (if j<1501 then (if j<1500 then [2924] else [2925]) else (if j<1502 then [2926] else [2927])) else (if j<1505 then (if j<1504 then [2928] else [2929]) else (if j<1506 then [2930] else (if j<1507 then [2931] else [2932])))) else (if j<1513 then (if j<1510 then (if j<1509 then [2933] else [2934]) else (if j<1511 then [2935] else (if j<1512 then [2936] else [2937]))) else (if j<1515 then (if j<1514 then [2938] else [2939]) else (if j<1516 then [2940] else (if j<1517 then [2941] else [2942]))))))))) else (if j<1670 then (if j<1594 then (if j<1556 then (if j<1537 then (if j<1527 then (if j<1522 then (if j<1520 then (if j<1519 then [2943] else [2944]) else (if j<1521 then [2945] else [2946])) else (if j<1524 then (if j<1523 then [2947] else [2948]) else (if j<1525 then [2949] else (if j<1526 then [2950, 2951] else [2952])))) else (if j<1532 then (if j<1529 then (if j<1528 then [2953] else [2954]) else (if j<1530 then [2955, 2956] else (if j<1531 then [2957] else [2958]))) else (if j<1534 then (if j<1533 then [2959, 2960] else [2961, 2962, 2963, 2964]) else (if j<1535 then [2965] else (if j<1536 then [2966] else [2967]))))) else (if j<1546 then (if j<1541 then (if j<1539 then (if j<1538 then [2968] else [2969, 2970]) else (if j<1540 then [2971] else [2972])) else (if j<1543 then (if j<1542 then [2973] else [2974, 2975]) else (if j<1544 then [2976] else (if j<1545 then [2977] else [2978, 2979])))) else (if j<1551 then (if j<1548 then (if j<1547 then [2980, 2981] else [2982]) else (if j<1549 then [2983] else (if j<1550 then [2984] else [2985]))) else (if j<1553 then (if j<1552 then [2986] else [2987]) else (if j<1554 then [2988] else (if j<1555 then [2989] else [2990])))))) else (if j<1575 then (if j<1565 then (if j<1560 then (if j<1558 then (if j<1557 then [2991] else [2992]) else (if j<1559 then [2993] else [2994])) else (if j<1562 then (if j<1561 then [2995] else [2996]) else (if j<1563 then [2997] else (if j<1564 then [2998] else [2999])))) else (if j<1570 then (if j<1567 then (if j<1566 then [3000] else [3001]) else (if j<1568 then [3002] else (if j<1569 then [3003] else [3004]))) else (if j<1572 then (if j<1571 then [3005] else [3006]) else (if j<1573 then [3007] else (if j<1574 then [3008] else [3009]))))) else (if j<1584 then (if j<1579 then (if j<1577 then (if j<1576 then [3010] else [3011]) else (if j<1578 then [3012] else [3013])) else (if j<1581 then (if j<1580 then [3014] else [3015]) else (if j<1582 then [3016] else (if j<1583 then [3017] else [3018])))) else (if j<1589 then (if j<1586 then (if j<1585 then [3019] else [3020]) else (if j<1587 then [3021] else (if j<1588 then [3022] else [3023]))) else (if j<1591 then (if j<1590 then [3024] else [3025]) else (if j<1592 then [3026] else (if j<1593 then [3027] else [3028]))))))) else (if j<1632 then (if j<1613 then (if j<1603 then (if j<1598 then (if j<1596 then (if j<1595 then [3029] else [3030]) else (if j<1597 then [3031] else [3032])) else (if j<1600 then (if j<1599 then [3033] else [3034]) else (if j<1601 then [3035] else (if j<1602 then [3036] else [3037])))) else (if j<1608 then (if j<1605 then (if j<1604 then [3038] else [3039]) else (if j<1606 then [3040] else (if j<1607 then [3041] else [3042]))) else (if j<1610 then (if j<1609 then [3043] else [3044]) else (if j<1611 then [3045] else (if j<1612 then [3046] else [3047]))))) else (if j<1622 then (if j<1617 then (if j<1615 then (if j<1614 then [3048] else [3049]) else (if j<1616 then [3050] else [3051])) else (if j<1619 then (if j<1618 then [3052] else [3053]) else (if j<1620 then [3054] else (if j<1621 then [3055] else [3056])))) else (if j<1627 then (if j<1624 then (if j<1623 then [3057] else [3058]) else (if j<1625 then [3059] else (if j<1626 then [3060] else [3061]))) else (if j<1629 then (if j<1628 then [3062] else [3063]) else (if j<1630 then [3064] else (if j<1631 then [3065] else [3066])))))) else (if j<1651 then (if j<1641 then (if j<1636 then (if j<1634 then (if j<1633 then [3067] else [3068]) else (if j<1635 then [3069] else [3070])) else (if j<1638 then (if j<1637 then [3071] else [3072]) else (if j<1639 then [3073] else (if j<1640 then [3074] else [3075])))) else (if j<1646 then (if j<1643 then (if j<1642 then [3076] else [3077]) else (if j<1644 then [3078] else (if j<1645 then [3079, 3080] else [3081]))) else (if j<1648 then (if j<1647 then [3082] else [3083, 3084]) else (if j<1649 then [3085, 3086, 3087, 3088] else (if j<1650 then [3089] else [3090]))))) else (if j<1660 then (if j<1655 then (if j<1653 then (if j<1652 then [3091] else [3092]) else (if j<1654 then [3093] else [3094])) else (if j<1657 then (if j<1656 then [3095] else [3096]) else (if j<1658 then [3097] else (if j<1659 then [3098, 3099] else [3100, 3101, 3102, 3103])))) else (if j<1665 then (if j<1662 then (if j<1661 then [3104] else [3105]) else (if j<1663 then [3106] else (if j<1664 then [3107, 3108] else [3109]))) else (if j<1667 then (if j<1666 then [3110] else [3111, 3112, 3113, 3114]) else (if j<1668 then [3115, 3116, 3117, 3118, 3119, 3120, 3121, 3122] else (if j<1669 then [3123] else [3124])))))))) else (if j<1746 then (if j<1708 then (if j<1689 then (if j<1679 then (if j<1674 then (if j<1672 then (if j<1671 then [3125] else [3126]) else (if j<1673 then [3127] else [3128])) else (if j<1676 then (if j<1675 then [3129] else [3130]) else (if j<1677 then [3131] else (if j<1678 then [3132] else [3133, 3134])))) else (if j<1684 then (if j<1681 then (if j<1680 then [3135] else [3136]) else (if j<1682 then [3137, 3138] else (if j<1683 then [3139, 3140] else [3141]))) else (if j<1686 then (if j<1685 then [3142] else [3143]) else (if j<1687 then [3144] else (if j<1688 then [3145] else [3146]))))) else (if j<1698 then (if j<1693 then (if j<1691 then (if j<1690 then [3147] else [3148]) else (if j<1692 then [3149, 3150] else [3151, 3152])) else (if j<1695 then (if j<1694 then [3153] else [3154]) else (if j<1696 then [3155] else (if j<1697 then [3156, 3157] else [3158])))) else (if j<1703 then (if j<1700 then (if j<1699 then [3159] else [3160]) else (if j<1701 then [3161] else (if j<1702 then [3162] else [3163]))) else (if j<1705 then (if j<1704 then [3164] else [3165]) else (if j<1706 then [3166] else (if j<1707 then [3167] else [3168])))))) else (if j<1727 then (if j<1717 then (if j<1712 then (if j<1710 then (if j<1709 then [3169] else [3170]) else (if j<1711 then [3171] else [3172])) else (if j<1714 then (if j<1713 then [3173] else [3174]) else (if j<1715 then [3175] else (if j<1716 then [3176] else [3177])))) else (if j<1722 then (if j<1719 then (if j<1718 then [3178] else [3179]) else (if j<1720 then [3180] else (if j<1721 then [3181] else [3182]))) else (if j<1724 then (if j<1723 then [3183] else [3184]) else (if j<1725 then [3185] else (if j<1726 then [3186] else [3187]))))) else (if j<1736 then (if j<1731 then (if j<1729 then (if j<1728 then [3188] else [3189]) else (if j<1730 then [3190] else [3191])) else (if j<1733 then (if j<1732 then [3192] else [3193]) else (if j<1734 then [3194] else (if j<1735 then [3195] else [3196])))) else (if j<1741 then (if j<1738 then (if j<1737 then [3197] else [3198]) else (if j<1739 then [3199] else (if j<1740 then [3200] else [3201]))) else (if j<1743 then (if j<1742 then [3202] else [3203]) else (if j<1744 then [3204] else (if j<1745 then [3205] else [3206]))))))) else (if j<1784 then (if j<1765 then (if j<1755 then (if j<1750 then (if j<1748 then (if j<1747 then [3207] else [3208]) else (if j<1749 then [3209] else [3210])) else (if j<1752 then (if j<1751 then [3211] else [3212]) else (if j<1753 then [3213] else (if j<1754 then [3214] else [3215])))) else (if j<1760 then (if j<1757 then (if j<1756 then [3216] else [3217]) else (if j<1758 then [3218] else (if j<1759 then [3219] else [3220]))) else (if j<1762 then (if j<1761 then [3221] else [3222]) else (if j<1763 then [3223] else (if j<1764 then [3224] else [3225]))))) else (if j<1774 then (if j<1769 then (if j<1767 then (if j<1766 then [3226] else [3227]) else (if j<1768 then [3228] else [3229])) else (if j<1771 then (if j<1770 then [3230] else [3231]) else (if j<1772 then [3232] else (if j<1773 then [3233] else [3234])))) else (if j<1779 then (if j<1776 then (if j<1775 then [3235] else [3236]) else (if j<1777 then [3237] else (if j<1778 then [3238] else [3239]))) else (if j<1781 then (if j<1780 then [3240] else [3241, 3242]) else (if j<1782 then [3243, 3244, 3245, 3246] else (if j<1783 then [3247] else [3248])))))) else (if j<1803 then (if j<1793 then (if j<1788 then (if j<1786 then (if j<1785 then [3249] else [3250, 3251]) else (if j<1787 then [3252] else [3253])) else (if j<1790 then (if j<1789 then [3254, 3255, 3256, 3257] else [3258, 3259, 3260, 3261, 3262, 3263, 3264, 3265]) else (if j<1791 then [3266] else (if j<1792 then [3267] else [3268])))) else (if j<1798 then (if j<1795 then (if j<1794 then [3269] else [3270]) else (if j<1796 then [3271] else (if j<1797 then [3272] else [3273]))) else (if j<1800 then (if j<1799 then [3274] else [3275]) else (if j<1801 then [3276] else (if j<1802 then [3277] else [3278, 3279]))))) else (if j<1812 then (if j<1807 then (if j<1805 then (if j<1804 then [3280] else [3281]) else (if j<1806 then [3282] else [3283])) else (if j<1809 then (if j<1808 then [3284] else [3285]) else (if j<1810 then [3286] else (if j<1811 then [3287] else [3288])))) else (if j<1817 then (if j<1814 then (if j<1813 then [3289] else [3290]) else (if j<1815 then [3291] else (if j<1816 then [3292, 3293] else [3294]))) else (if j<1819 then (if j<1818 then [3295] else [3296, 3297, 3298, 3299]) else (if j<1820 then [3300, 3301, 3302, 3303, 3304, 3305, 3306, 3307] else (if j<1821 then [3308] else [3309])))))))))) else (if j<2126 then (if j<1974 then (if j<1898 then (if j<1860 then (if j<1841 then (if j<1831 then (if j<1826 then (if j<1824 then (if j<1823 then [3310] else [3311, 3312]) else (if j<1825 then [3313] else [3314])) else (if j<1828 then (if j<1827 then [3315, 3316] else [3317, 3318, 3319, 3320]) else (if j<1829 then [3321] else (if j<1830 then [3322] else [3323])))) else (if j<1836 then (if j<1833 then (if j<1832 then [3324, 3325] else [3326, 3327]) else (if j<1834 then [3328, 3329] else (if j<1835 then [3330, 3331, 3332, 3333, 3334, 3335, 3336, 3337] else [3338, 3339, 3340, 3341, 3342, 3343, 3344, 3345, 3346, 3347, 3348, 3349, 3350, 3351, 3352, 3353]))) else (if j<1838 then (if j<1837 then [3354] else [3355]) else (if j<1839 then [3356] else (if j<1840 then [3357] else [3358]))))) else (if j<1850 then (if j<1845 then (if j<1843 then (if j<1842 then [3359] else [3360]) else (if j<1844 then [3361] else [3362])) else (if j<1847 then (if j<1846 then [3363] else [3364]) else (if j<1848 then [3365] else (if j<1849 then [3366] else [3367])))) else (if j<1855 then (if j<1852 then (if j<1851 then [3368] else [3369]) else (if j<1853 then [3370] else (if j<1854 then [3371] else [3372]))) else (if j<1857 then (if j<1856 then [3373] else [3374]) else (if j<1858 then [3375] else (if j<1859 then [3376] else [3377])))))) else (if j<1879 then (if j<1869 then (if j<1864 then (if j<1862 then (if j<1861 then [3378] else [3379]) else (if j<1863 then [3380, 3381] else [3382, 3383])) else (if j<1866 then (if j<1865 then [3384] else [3385]) else (if j<1867 then [3386] else (if j<1868 then [3387, 3388] else [3389])))) else (if j<1874 then (if j<1871 then (if j<1870 then [3390] else [3391]) else (if j<1872 then [3392] else (if j<1873 then [3393] else [3394]))) else (if j<1876 then (if j<1875 then [3395] else [3396]) else (if j<1877 then [3397] else (if j<1878 then [3398] else [3399]))))) else (if j<1888 then (if j<1883 then (if j<1881 then (if j<1880 then [3400, 3401] else [3402]) else (if j<1882 then [3403] else [3404])) else (if j<1885 then (if j<1884 then [3405] else [3406]) else (if j<1886 then [3407] else (if j<1887 then [3408] else [3409])))) else (if j<1893 then (if j<1890 then (if j<1889 then [3410] else [3411]) else (if j<1891 then [3412] else (if j<1892 then [3413] else [3414]))) else (if j<1895 then (if j<1894 then [3415] else [3416]) else (if j<1896 then [3417] else (if j<1897 then [3418] else [3419]))))))) else (if j<1936 then (if j<1917 then (if j<1907 then (if j<1902 then (if j<1900 then (if j<1899 then [3420] else [3421]) else (if j<1901 then [3422] else [3423])) else (if j<1904 then (if j<1903 then [3424] else [3425]) else (if j<1905 then [3426] else (if j<1906 then [3427] else [3428])))) else (if j<1912 then (if j<1909 then (if j<1908 then [3429] else [3430]) else (if j<1910 then [3431] else (if j<1911 then [3432] else [3433]))) else (if j<1914 then (if j<1913 then [3434] else [3435]) else (if j<1915 then [3436] else (if j<1916 then [3437] else [3438]))))) else (if j<1926 then (if j<1921 then (if j<1919 then (if j<1918 then [3439] else [3440, 3441]) else (if j<1920 then [3442] else [3443])) else (if j<1923 then (if j<1922 then [3444] else [3445]) else (if j<1924 then [3446] else (if j<1925 then [3447] else [3448])))) else (if j<1931 then (if j<1928 then (if j<1927 then [3449] else [3450]) else (if j<1929 then [3451] else (if j<1930 then [3452] else [3453]))) else (if j<1933 then (if j<1932 then [3454] else [3455]) else (if j<1934 then [3456] else (if j<1935 then [3457] else [3458])))))) else (if j<1955 then (if j<1945 then (if j<1940 then (if j<1938 then (if j<1937 then [3459] else [3460]) else (if j<1939 then [3461] else [3462])) else (if j<1942 then (if j<1941 then [3463] else [3464]) else (if j<1943 then [3465] else (if j<1944 then [3466] else [3467])))) else (if j<1950 then (if j<1947 then (if j<1946 then [3468] else [3469]) else (if j<1948 then [3470] else (if j<1949 then [3471] else [3472]))) else (if j<1952 then (if j<1951 then [3473] else [3474]) else (if j<1953 then [3475] else (if j<1954 then [3476] else [3477]))))) else (if j<1964 then (if j<1959 then (if j<1957 then (if j<1956 then [3478] else [3479]) else (if j<1958 then [3480] else [3481])) else (if j<1961 then (if j<1960 then [3482] else [3483]) else (if j<1962 then [3484] else (if j<1963 then [3485] else [3486])))) else (if j<1969 then (if j<1966 then (if j<1965 then [3487] else [3488, 3489]) else (if j<1967 then [3490] else (if j<1968 then [3491] else [3492]))) else (if j<1971 then (if j<1970 then [3493] else [3494]) else (if j<1972 then [3495] else (if j<1973 then [3496] else [3497])))))))) else (if j<2050 then (if j<2012 then (if j<1993 then (if j<1983 then (if j<1978 then (if j<1976 then (if j<1975 then [3498] else [3499]) else (if j<1977 then [3500] else [3501])) else (if j<1980 then (if j<1979 then [3502, 3503] else [3504]) else (if j<1981 then [3505] else (if j<1982 then [3506, 3507, 3508, 3509] else [3510, 3511, 3512, 3513, 3514, 3515, 3516, 3517])))) else (if j<1988 then (if j<1985 then (if j<1984 then [3518] else [3519]) else (if j<1986 then [3520] else (if j<1987 then [3521, 3522] else [3523]))) else (if j<1990 then (if j<1989 then [3524] else [3525, 3526]) else (if j<1991 then [3527, 3528, 3529, 3530] else (if j<1992 then [3531] else [3532]))))) else (if j<2002 then (if j<1997 then (if j<1995 then (if j<1994 then [3533] else [3534, 3535]) else (if j<1996 then [3536, 3537] else [3538, 3539])) else (if j<1999 then (if j<1998 then [3540, 3541, 3542, 3543, 3544, 3545, 3546, 3547] else [3548, 3549, 3550, 3551, 3552, 3553, 3554, 3555, 3556, 3557, 3558, 3559, 3560, 3561, 3562, 3563]) else (if j<2000 then [3564] else (if j<2001 then [3565] else [3566])))) else (if j<2007 then (if j<2004 then (if j<2003 then [3567] else [3568]) else (if j<2005 then [3569] else (if j<2006 then [3570] else [3571]))) else (if j<2009 then (if j<2008 then [3572] else [3573]) else (if j<2010 then [3574] else (if j<2011 then [3575] else [3576, 3577])))))) else (if j<2031 then (if j<2021 then (if j<2016 then (if j<2014 then (if j<2013 then [3578] else [3579]) else (if j<2015 then [3580] else [3581])) else (if j<2018 then (if j<2017 then [3582] else [3583]) else (if j<2019 then [3584] else (if j<2020 then [3585] else [3586])))) else (if j<2026 then (if j<2023 then (if j<2022 then [3587] else [3588, 3589]) else (if j<2024 then [3590] else (if j<2025 then [3591] else [3592]))) else (if j<2028 then (if j<2027 then [3593, 3594] else [3595]) else (if j<2029 then [3596] else (if j<2030 then [3597, 3598] else [3599, 3600, 3601, 3602]))))) else (if j<2040 then (if j<2035 then (if j<2033 then (if j<2032 then [3603] else [3604]) else (if j<2034 then [3605] else [3606])) else (if j<2037 then (if j<2036 then [3607] else [3608]) else (if j<2038 then [3609] else (if j<2039 then [3610] else [3611])))) else (if j<2045 then (if j<2042 then (if j<2041 then [3612] else [3613]) else (if j<2043 then [3614] else (if j<2044 then [3615, 3616] else [3617]))) else (if j<2047 then (if j<2046 then [3618] else [3619]) else (if j<2048 then [3620] else (if j<2049 then [3621] else [3622]))))))) else (if j<2088 then (if j<2069 then (if j<2059 then (if j<2054 then (if j<2052 then (if j<2051 then [3623] else [3624]) else (if j<2053 then [3625] else [3626])) else (if j<2056 then (if j<2055 then [3627] else [3628]) else (if j<2057 then [3629] else (if j<2058 then [3630, 3631] else [3632])))) else (if j<2064 then (if j<2061 then (if j<2060 then [3633] else [3634]) else (if j<2062 then [3635, 3636] else (if j<2063 then [3637] else [3638]))) else (if j<2066 then (if j<2065 then [3639] else [3640, 3641]) else (if j<2067 then [3642] else (if j<2068 then [3643] else [3644, 3645]))))) else (if j<2078 then (if j<2073 then (if j<2071 then (if j<2070 then [3646, 3647, 3648, 3649] else [3650]) else (if j<2072 then [3651] else [3652])) else (if j<2075 then (if j<2074 then [3653, 3654] else [3655, 3656]) else (if j<2076 then [3657, 3658] else (if j<2077 then [3659, 3660, 3661, 3662, 3663, 3664, 3665, 3666] else [3667, 3668, 3669, 3670, 3671, 3672, 3673, 3674, 3675, 3676, 3677, 3678, 3679, 3680, 3681, 3682])))) else (if j<2083 then (if j<2080 then (if j<2079 then [3683] else [3684]) else (if j<2081 then [3685] else (if j<2082 then [3686, 3687] else [3688]))) else (if j<2085 then (if j<2084 then [3689] else [3690, 3691]) else (if j<2086 then [3692, 3693, 3694, 3695] else (if j<2087 then [3696] else [3697])))))) else (if j<2107 then (if j<2097 then (if j<2092 then (if j<2090 then (if j<2089 then [3698] else [3699, 3700]) else (if j<2091 then [3701] else [3702])) else (if j<2094 then (if j<2093 then [3703, 3704, 3705, 3706] else [3707, 3708, 3709, 3710, 3711, 3712, 3713, 3714]) else (if j<2095 then [3715] else (if j<2096 then [3716] else [3717])))) else (if j<2102 then (if j<2099 then (if j<2098 then [3718, 3719] else [3720]) else (if j<2100 then [3721] else (if j<2101 then [3722, 3723] else [3724, 3725, 3726, 3727]))) else (if j<2104 then (if j<2103 then [3728, 3729] else [3730, 3731]) else (if j<2105 then [3732, 3733] else (if j<2106 then [3734, 3735, 3736, 3737] else [3738, 3739, 3740, 3741]))))) else (if j<2116 then (if j<2111 then (if j<2109 then (if j<2108 then [3742, 3743, 3744, 3745] else [3746, 3747, 3748, 3749, 3750, 3751, 3752, 3753, 3754, 3755, 3756, 3757, 3758, 3759, 3760, 3761]) else (if j<2110 then [3762, 3763, 3764, 3765, 3766, 3767, 3768, 3769, 3770, 3771, 3772, 3773, 3774, 3775, 3776, 3777, 3778, 3779, 3780, 3781, 3782, 3783, 3784, 3785, 3786, 3787, 3788, 3789, 3790, 3791, 3792, 3793] else [3794])) else (if j<2113 then (if j<2112 then [3795] else [3796]) else (if j<2114 then [3797] else (if j<2115 then [3798] else [3799])))) else (if j<2121 then (if j<2118 then (if j<2117 then [3800] else [3801]) else (if j<2119 then [3802] else (if j<2120 then [3803] else [3804]))) else (if j<2123 then (if j<2122 then [3805] else [3806]) else (if j<2124 then [3807] else (if j<2125 then [3808] else [3809]))))))))) else (if j<2278 then (if j<2202 then (if j<2164 then (if j<2145 then (if j<2135 then (if j<2130 then (if j<2128 then (if j<2127 then [3810] else [3811]) else (if j<2129 then [3812] else [3813])) else (if j<2132 then (if j<2131 then [3814] else [3815]) else (if j<2133 then [3816] else (if j<2134 then [3817] else [3818])))) else (if j<2140 then (if j<2137 then (if j<2136 then [3819] else [3820]) else (if j<2138 then [3821] else (if j<2139 then [3822] else [3823]))) else (if j<2142 then (if j<2141 then [3824] else [3825]) else (if j<2143 then [3826] else (if j<2144 then [3827] else [3828]))))) else (if j<2154 then (if j<2149 then (if j<2147 then (if j<2146 then [3829] else [3830]) else (if j<2148 then [3831] else [3832, 3833])) else (if j<2151 then (if j<2150 then [3834] else [3835]) else (if j<2152 then [3836] else (if j<2153 then [3837] else [3838])))) else (if j<2159 then (if j<2156 then (if j<2155 then [3839] else [3840]) else (if j<2157 then [3841] else (if j<2158 then [3842] else [3843]))) else (if j<2161 then (if j<2160 then [3844] else [3845]) else (if j<2162 then [3846] else (if j<2163 then [3847] else [3848])))))) else (if j<2183 then (if j<2173 then (if j<2168 then (if j<2166 then (if j<2165 then [3849] else [3850]) else (if j<2167 then [3851] else [3852])) else (if j<2170 then (if j<2169 then [3853] else [3854]) else (if j<2171 then [3855] else (if j<2172 then [3856] else [3857])))) else (if j<2178 then (if j<2175 then (if j<2174 then [3858] else [3859]) else (if j<2176 then [3860] else (if j<2177 then [3861] else [3862]))) else (if j<2180 then (if j<2179 then [3863] else [3864]) else (if j<2181 then [3865] else (if j<2182 then [3866] else [3867]))))) else (if j<2192 then (if j<2187 then (if j<2185 then (if j<2184 then [3868] else [3869, 3870]) else (if j<2186 then [3871] else [3872])) else (if j<2189 then (if j<2188 then [3873] else [3874]) else (if j<2190 then [3875] else (if j<2191 then [3876] else [3877])))) else (if j<2197 then (if j<2194 then (if j<2193 then [3878] else [3879]) else (if j<2195 then [3880] else (if j<2196 then [3881] else [3882]))) else (if j<2199 then (if j<2198 then [3883, 3884] else [3885]) else (if j<2200 then [3886] else (if j<2201 then [3887] else [3888]))))))) else (if j<2240 then (if j<2221 then (if j<2211 then (if j<2206 then (if j<2204 then (if j<2203 then [3889] else [3890]) else (if j<2205 then [3891] else [3892])) else (if j<2208 then (if j<2207 then [3893] else [3894]) else (if j<2209 then [3895, 3896] else (if j<2210 then [3897] else [3898])))) else (if j<2216 then (if j<2213 then (if j<2212 then [3899] else [3900, 3901]) else (if j<2214 then [3902] else (if j<2215 then [3903] else [3904, 3905]))) else (if j<2218 then (if j<2217 then [3906, 3907, 3908, 3909] else [3910]) else (if j<2219 then [3911] else (if j<2220 then [3912] else [3913]))))) else (if j<2230 then (if j<2225 then (if j<2223 then (if j<2222 then [3914] else [3915]) else (if j<2224 then [3916] else [3917])) else (if j<2227 then (if j<2226 then [3918] else [3919]) else (if j<2228 then [3920] else (if j<2229 then [3921] else [3922])))) else (if j<2235 then (if j<2232 then (if j<2231 then [3923] else [3924]) else (if j<2233 then [3925] else (if j<2234 then [3926] else [3927]))) else (if j<2237 then (if j<2236 then [3928] else [3929]) else (if j<2238 then [3930] else (if j<2239 then [3931] else [3932])))))) else (if j<2259 then (if j<2249 then (if j<2244 then (if j<2242 then (if j<2241 then [3933] else [3934]) else (if j<2243 then [3935] else [3936])) else (if j<2246 then (if j<2245 then [3937] else [3938]) else (if j<2247 then [3939] else (if j<2248 then [3940] else [3941])))) else (if j<2254 then (if j<2251 then (if j<2250 then [3942] else [3943]) else (if j<2252 then [3944] else (if j<2253 then [3945] else [3946]))) else (if j<2256 then (if j<2255 then [3947] else [3948, 3949]) else (if j<2257 then [3950] else (if j<2258 then [3951] else [3952]))))) else (if j<2268 then (if j<2263 then (if j<2261 then (if j<2260 then [3953] else [3954]) else (if j<2262 then [3955] else [3956])) else (if j<2265 then (if j<2264 then [3957] else [3958]) else (if j<2266 then [3959] else (if j<2267 then [3960] else [3961])))) else (if j<2273 then (if j<2270 then (if j<2269 then [3962] else [3963]) else (if j<2271 then [3964] else (if j<2272 then [3965] else [3966]))) else (if j<2275 then (if j<2274 then [3967] else [3968]) else (if j<2276 then [3969] else (if j<2277 then [3970] else [3971])))))))) else (if j<2354 then (if j<2316 then (if j<2297 then (if j<2287 then (if j<2282 then (if j<2280 then (if j<2279 then [3972] else [3973]) else (if j<2281 then [3974] else [3975])) else (if j<2284 then (if j<2283 then [3976] else [3977]) else (if j<2285 then [3978] else (if j<2286 then [3979] else [3980])))) else (if j<2292 then (if j<2289 then (if j<2288 then [3981] else [3982]) else (if j<2290 then [3983] else (if j<2291 then [3984] else [3985]))) else (if j<2294 then (if j<2293 then [3986] else [3987]) else (if j<2295 then [3988] else (if j<2296 then [3989] else [3990]))))) else (if j<2306 then (if j<2301 then (if j<2299 then (if j<2298 then [3991] else [3992]) else (if j<2300 then [3993] else [3994])) else (if j<2303 then (if j<2302 then [3995] else [3996]) else (if j<2304 then [3997] else (if j<2305 then [3998] else [3999])))) else (if j<2311 then (if j<2308 then (if j<2307 then [4000] else [4001]) else (if j<2309 then [4002] else (if j<2310 then [4003] else [4004]))) else (if j<2313 then (if j<2312 then [4005] else [4006]) else (if j<2314 then [4007] else (if j<2315 then [4008] else [4009])))))) else (if j<2335 then (if j<2325 then (if j<2320 then (if j<2318 then (if j<2317 then [4010] else [4011]) else (if j<2319 then [4012] else [4013])) else (if j<2322 then (if j<2321 then [4014, 4015] else [4016]) else (if j<2323 then [4017] else (if j<2324 then [4018] else [4019])))) else (if j<2330 then (if j<2327 then (if j<2326 then [4020] else [4021]) else (if j<2328 then [4022] else (if j<2329 then [4023] else [4024]))) else (if j<2332 then (if j<2331 then [4025] else [4026]) else (if j<2333 then [4027, 4028] else (if j<2334 then [4029] else [4030]))))) else (if j<2344 then (if j<2339 then (if j<2337 then (if j<2336 then [4031] else [4032]) else (if j<2338 then [4033] else [4034])) else (if j<2341 then (if j<2340 then [4035] else [4036]) else (if j<2342 then [4037] else (if j<2343 then [4038] else [4039])))) else (if j<2349 then (if j<2346 then (if j<2345 then [4040] else [4041, 4042]) else (if j<2347 then [4043] else (if j<2348 then [4044] else [4045]))) else (if j<2351 then (if j<2350 then [4046] else [4047]) else (if j<2352 then [4048] else (if j<2353 then [4049] else [4050]))))))) else (if j<2392 then (if j<2373 then (if j<2363 then (if j<2358 then (if j<2356 then (if j<2355 then [4051] else [4052]) else (if j<2357 then [4053, 4054] else [4055])) else (if j<2360 then (if j<2359 then [4056] else [4057]) else (if j<2361 then [4058, 4059] else (if j<2362 then [4060] else [4061])))) else (if j<2368 then (if j<2365 then (if j<2364 then [4062, 4063] else [4064, 4065, 4066, 4067]) else (if j<2366 then [4068] else (if j<2367 then [4069] else [4070]))) else (if j<2370 then (if j<2369 then [4071] else [4072]) else (if j<2371 then [4073] else (if j<2372 then [4074] else [4075]))))) else (if j<2382 then (if j<2377 then (if j<2375 then (if j<2374 then [4076] else [4077]) else (if j<2376 then [4078] else [4079])) else (if j<2379 then (if j<2378 then [4080, 4081] else [4082]) else (if j<2380 then [4083] else (if j<2381 then [4084] else [4085])))) else (if j<2387 then (if j<2384 then (if j<2383 then [4086] else [4087]) else (if j<2385 then [4088] else (if j<2386 then [4089] else [4090]))) else (if j<2389 then (if j<2388 then [4091] else [4092]) else (if j<2390 then [4093] else (if j<2391 then [4094] else [4095, 4096])))))) else (if j<2411 then (if j<2401 then (if j<2396 then (if j<2394 then (if j<2393 then [4097] else [4098]) else (if j<2395 then [4099] else [4100, 4101])) else (if j<2398 then (if j<2397 then [4102] else [4103]) else (if j<2399 then [4104] else (if j<2400 then [4105, 4106] else [4107])))) else (if j<2406 then (if j<2403 then (if j<2402 then [4108] else [4109, 4110]) else (if j<2404 then [4111, 4112, 4113, 4114] else (if j<2405 then [4115] else [4116]))) else (if j<2408 then (if j<2407 then [4117] else [4118, 4119]) else (if j<2409 then [4120, 4121] else (if j<2410 then [4122, 4123] else [4124, 4125, 4126, 4127, 4128, 4129, 4130, 4131]))))) else (if j<2420 then (if j<2415 then (if j<2413 then (if j<2412 then [4132, 4133, 4134, 4135, 4136, 4137, 4138, 4139, 4140, 4141, 4142, 4143, 4144, 4145, 4146, 4147] else [4148]) else (if j<2414 then [4149] else [4150])) else (if j<2417 then (if j<2416 then [4151, 4152] else [4153]) else (if j<2418 then [4154] else (if j<2419 then [4155, 4156] else [4157, 4158, 4159, 4160])))) else (if j<2425 then (if j<2422 then (if j<2421 then [4161] else [4162]) else (if j<2423 then [4163] else (if j<2424 then [4164, 4165] else [4166]))) else (if j<2427 then (if j<2426 then [4167] else [4168, 4169, 4170, 4171]) else (if j<2428 then [4172, 4173, 4174, 4175, 4176, 4177, 4178, 4179] else (if j<2429 then [4180] else [4181])))))))))))) else (if j<3645 then (if j<3037 then (if j<2733 then (if j<2581 then (if j<2505 then (if j<2467 then (if j<2448 then (if j<2439 then (if j<2434 then (if j<2432 then (if j<2431 then [4182] else [4183, 4184]) else (if j<2433 then [4185] else [4186])) else (if j<2436 then (if j<2435 then [4187, 4188] else [4189, 4190, 4191, 4192]) else (if j<2437 then [4193, 4194] else (if j<2438 then [4195, 4196] else [4197, 4198])))) else (if j<2443 then (if j<2441 then (if j<2440 then [4199, 4200, 4201, 4202] else [4203, 4204, 4205, 4206]) else (if j<2442 then [4207, 4208, 4209, 4210] else [4211, 4212, 4213, 4214, 4215, 4216, 4217, 4218, 4219, 4220, 4221, 4222, 4223, 4224, 4225, 4226])) else (if j<2445 then (if j<2444 then [4227, 4228, 4229, 4230, 4231, 4232, 4233, 4234, 4235, 4236, 4237, 4238, 4239, 4240, 4241, 4242, 4243, 4244, 4245, 4246, 4247, 4248, 4249, 4250, 4251, 4252, 4253, 4254, 4255, 4256, 4257, 4258] else [4259]) else (if j<2446 then [4260] else (if j<2447 then [4261] else [4262]))))) else (if j<2457 then (if j<2452 then (if j<2450 then (if j<2449 then [4263] else [4264]) else (if j<2451 then [4265] else [4266])) else (if j<2454 then (if j<2453 then [4267] else [4268]) else (if j<2455 then [4269] else (if j<2456 then [4270] else [4271, 4272])))) else (if j<2462 then (if j<2459 then (if j<2458 then [4273] else [4274]) else (if j<2460 then [4275] else (if j<2461 then [4276] else [4277]))) else (if j<2464 then (if j<2463 then [4278] else [4279]) else (if j<2465 then [4280] else (if j<2466 then [4281] else [4282])))))) else (if j<2486 then (if j<2476 then (if j<2471 then (if j<2469 then (if j<2468 then [4283, 4284] else [4285]) else (if j<2470 then [4286] else [4287])) else (if j<2473 then (if j<2472 then [4288, 4289] else [4290]) else (if j<2474 then [4291] else (if j<2475 then [4292, 4293] else [4294, 4295, 4296, 4297])))) else (if j<2481 then (if j<2478 then (if j<2477 then [4298] else [4299]) else (if j<2479 then [4300] else (if j<2480 then [4301] else [4302]))) else (if j<2483 then (if j<2482 then [4303] else [4304]) else (if j<2484 then [4305] else (if j<2485 then [4306] else [4307]))))) else (if j<2495 then (if j<2490 then (if j<2488 then (if j<2487 then [4308] else [4309]) else (if j<2489 then [4310, 4311] else [4312])) else (if j<2492 then (if j<2491 then [4313] else [4314]) else (if j<2493 then [4315] else (if j<2494 then [4316] else [4317])))) else (if j<2500 then (if j<2497 then (if j<2496 then [4318] else [4319]) else (if j<2498 then [4320] else (if j<2499 then [4321] else [4322]))) else (if j<2502 then (if j<2501 then [4323] else [4324, 4325]) else (if j<2503 then [4326] else (if j<2504 then [4327] else [4328, 4329]))))))) else (if j<2543 then (if j<2524 then (if j<2514 then (if j<2509 then (if j<2507 then (if j<2506 then [4330, 4331, 4332, 4333] else [4334]) else (if j<2508 then [4335] else [4336])) else (if j<2511 then (if j<2510 then [4337, 4338] else [4339]) else (if j<2512 then [4340] else (if j<2513 then [4341, 4342] else [4343, 4344, 4345, 4346])))) else (if j<2519 then (if j<2516 then (if j<2515 then [4347] else [4348]) else (if j<2517 then [4349] else (if j<2518 then [4350, 4351] else [4352]))) else (if j<2521 then (if j<2520 then [4353] else [4354, 4355, 4356, 4357]) else (if j<2522 then [4358, 4359, 4360, 4361, 4362, 4363, 4364, 4365] else (if j<2523 then [4366] else [4367]))))) else (if j<2533 then (if j<2528 then (if j<2526 then (if j<2525 then [4368] else [4369]) else (if j<2527 then [4370] else [4371])) else (if j<2530 then (if j<2529 then [4372] else [4373]) else (if j<2531 then [4374] else (if j<2532 then [4375] else [4376])))) else (if j<2538 then (if j<2535 then (if j<2534 then [4377] else [4378, 4379]) else (if j<2536 then [4380] else (if j<2537 then [4381] else [4382]))) else (if j<2540 then (if j<2539 then [4383] else [4384]) else (if j<2541 then [4385] else (if j<2542 then [4386] else [4387])))))) else (if j<2562 then (if j<2552 then (if j<2547 then (if j<2545 then (if j<2544 then [4388] else [4389]) else (if j<2546 then [4390, 4391] else [4392])) else (if j<2549 then (if j<2548 then [4393] else [4394]) else (if j<2550 then [4395, 4396] else (if j<2551 then [4397] else [4398])))) else (if j<2557 then (if j<2554 then (if j<2553 then [4399, 4400] else [4401, 4402, 4403, 4404]) else (if j<2555 then [4405] else (if j<2556 then [4406] else [4407]))) else (if j<2559 then (if j<2558 then [4408] else [4409]) else (if j<2560 then [4410] else (if j<2561 then [4411] else [4412]))))) else (if j<2571 then (if j<2566 then (if j<2564 then (if j<2563 then [4413] else [4414]) else (if j<2565 then [4415] else [4416])) else (if j<2568 then (if j<2567 then [4417] else [4418]) else (if j<2569 then [4419] else (if j<2570 then [4420] else [4421])))) else (if j<2576 then (if j<2573 then (if j<2572 then [4422] else [4423]) else (if j<2574 then [4424] else (if j<2575 then [4425] else [4426, 4427]))) else (if j<2578 then (if j<2577 then [4428] else [4429]) else (if j<2579 then [4430] else (if j<2580 then [4431, 4432] else [4433])))))))) else (if j<2657 then (if j<2619 then (if j<2600 then (if j<2590 then (if j<2585 then (if j<2583 then (if j<2582 then [4434] else [4435]) else (if j<2584 then [4436, 4437] else [4438])) else (if j<2587 then (if j<2586 then [4439] else [4440]) else (if j<2588 then [4441, 4442] else (if j<2589 then [4443] else [4444])))) else (if j<2595 then (if j<2592 then (if j<2591 then [4445] else [4446, 4447]) else (if j<2593 then [4448] else (if j<2594 then [4449] else [4450]))) else (if j<2597 then (if j<2596 then [4451] else [4452]) else (if j<2598 then [4453] else (if j<2599 then [4454, 4455] else [4456, 4457]))))) else (if j<2609 then (if j<2604 then (if j<2602 then (if j<2601 then [4458] else [4459]) else (if j<2603 then [4460] else [4461])) else (if j<2606 then (if j<2605 then [4462] else [4463]) else (if j<2607 then [4464, 4465] else (if j<2608 then [4466, 4467, 4468, 4469] else [4470])))) else (if j<2614 then (if j<2611 then (if j<2610 then [4471] else [4472]) else (if j<2612 then [4473] else (if j<2613 then [4474] else [4475]))) else (if j<2616 then (if j<2615 then [4476, 4477] else [4478, 4479, 4480, 4481]) else (if j<2617 then [4482] else (if j<2618 then [4483] else [4484])))))) else (if j<2638 then (if j<2628 then (if j<2623 then (if j<2621 then (if j<2620 then [4485, 4486] else [4487]) else (if j<2622 then [4488] else [4489, 4490])) else (if j<2625 then (if j<2624 then [4491, 4492, 4493, 4494] else [4495]) else (if j<2626 then [4496] else (if j<2627 then [4497] else [4498, 4499])))) else (if j<2633 then (if j<2630 then (if j<2629 then [4500] else [4501]) else (if j<2631 then [4502, 4503, 4504, 4505] else (if j<2632 then [4506, 4507, 4508, 4509, 4510, 4511, 4512, 4513] else [4514]))) else (if j<2635 then (if j<2634 then [4515] else [4516]) else (if j<2636 then [4517, 4518] else (if j<2637 then [4519] else [4520]))))) else (if j<2647 then (if j<2642 then (if j<2640 then (if j<2639 then [4521, 4522] else [4523, 4524, 4525, 4526]) else (if j<2641 then [4527, 4528] else [4529, 4530])) else (if j<2644 then (if j<2643 then [4531, 4532] else [4533, 4534, 4535, 4536]) else (if j<2645 then [4537, 4538, 4539, 4540] else (if j<2646 then [4541, 4542, 4543, 4544] else [4545, 4546, 4547, 4548, 4549, 4550, 4551, 4552, 4553, 4554, 4555, 4556, 4557, 4558, 4559, 4560])))) else (if j<2652 then (if j<2649 then (if j<2648 then [4561, 4562, 4563, 4564, 4565, 4566, 4567, 4568, 4569, 4570, 4571, 4572, 4573, 4574, 4575, 4576, 4577, 4578, 4579, 4580, 4581, 4582, 4583, 4584, 4585, 4586, 4587, 4588, 4589, 4590, 4591, 4592] else [4593]) else (if j<2650 then [4594] else (if j<2651 then [4595] else [4596, 4597]))) else (if j<2654 then (if j<2653 then [4598] else [4599]) else (if j<2655 then [4600, 4601] else (if j<2656 then [4602, 4603, 4604, 4605] else [4606]))))))) else (if j<2695 then (if j<2676 then (if j<2666 then (if j<2661 then (if j<2659 then (if j<2658 then [4607] else [4608]) else (if j<2660 then [4609, 4610] else [4611])) else (if j<2663 then (if j<2662 then [4612] else [4613, 4614, 4615, 4616]) else (if j<2664 then [4617, 4618, 4619, 4620, 4621, 4622, 4623, 4624] else (if j<2665 then [4625] else [4626])))) else (if j<2671 then (if j<2668 then (if j<2667 then [4627] else [4628, 4629]) else (if j<2669 then [4630] else (if j<2670 then [4631] else [4632, 4633]))) else (if j<2673 then (if j<2672 then [4634, 4635, 4636, 4637] else [4638]) else (if j<2674 then [4639] else (if j<2675 then [4640] else [4641, 4642]))))) else (if j<2685 then (if j<2680 then (if j<2678 then (if j<2677 then [4643, 4644] else [4645, 4646]) else (if j<2679 then [4647, 4648, 4649, 4650, 4651, 4652, 4653, 4654] else [4655, 4656, 4657, 4658, 4659, 4660, 4661, 4662, 4663, 4664, 4665, 4666, 4667, 4668, 4669, 4670])) else (if j<2682 then (if j<2681 then [4671] else [4672]) else (if j<2683 then [4673] else (if j<2684 then [4674, 4675] else [4676])))) else (if j<2690 then (if j<2687 then (if j<2686 then [4677] else [4678, 4679]) else (if j<2688 then [4680, 4681, 4682, 4683] else (if j<2689 then [4684] else [4685]))) else (if j<2692 then (if j<2691 then [4686] else [4687, 4688]) else (if j<2693 then [4689] else (if j<2694 then [4690] else [4691, 4692, 4693, 4694])))))) else (if j<2714 then (if j<2704 then (if j<2699 then (if j<2697 then (if j<2696 then [4695, 4696, 4697, 4698, 4699, 4700, 4701, 4702] else [4703, 4704]) else (if j<2698 then [4705, 4706] else [4707, 4708])) else (if j<2701 then (if j<2700 then [4709, 4710, 4711, 4712] else [4713, 4714]) else (if j<2702 then [4715, 4716] else (if j<2703 then [4717, 4718, 4719, 4720] else [4721, 4722, 4723, 4724, 4725, 4726, 4727, 4728])))) else (if j<2709 then (if j<2706 then (if j<2705 then [4729, 4730, 4731, 4732] else [4733, 4734, 4735, 4736]) else (if j<2707 then [4737, 4738, 4739, 4740] else (if j<2708 then [4741, 4742, 4743, 4744, 4745, 4746, 4747, 4748] else [4749, 4750, 4751, 4752, 4753, 4754, 4755, 4756]))) else (if j<2711 then (if j<2710 then [4757, 4758, 4759, 4760, 4761, 4762, 4763, 4764] else [4765, 4766, 4767, 4768, 4769, 4770, 4771, 4772, 4773, 4774, 4775, 4776, 4777, 4778, 4779, 4780, 4781, 4782, 4783, 4784, 4785, 4786, 4787, 4788, 4789, 4790, 4791, 4792, 4793, 4794, 4795, 4796]) else (if j<2712 then [4797, 4798, 4799, 4800, 4801, 4802, 4803, 4804, 4805, 4806, 4807, 4808, 4809, 4810, 4811, 4812, 4813, 4814, 4815, 4816, 4817, 4818, 4819, 4820, 4821, 4822, 4823, 4824, 4825, 4826, 4827, 4828, 4829, 4830, 4831, 4832, 4833, 4834, 4835, 4836, 4837, 4838, 4839, 4840, 4841, 4842, 4843, 4844, 4845, 4846, 4847, 4848, 4849, 4850, 4851, 4852, 4853, 4854, 4855, 4856, 4857, 4858, 4859, 4860] else [2712])))) else (if j<2723 then (if j<2718 then (if j<2716 then [2712] else (if j<2717 then [2713] else [2712])) else (if j<2720 then [2712] else (if j<2721 then [2714] else (if j<2722 then [2712] else [2713])))) else (if j<2728 then (if j<2725 then (if j<2724 then [2714] else [2715]) else (if j<2726 then [2716] else [2712])) else (if j<2730 then [2712] else (if j<2731 then [2713] else (if j<2732 then [2712] else [2717]))))))))) else (if j<2885 then (if j<2809 then (if j<2771 then (if j<2752 then (if j<2742 then (if j<2737 then (if j<2735 then (if j<2734 then [2712] else [2717]) else (if j<2736 then [2712] else [2714])) else (if j<2739 then (if j<2738 then [2717] else [2719]) else (if j<2740 then [2720] else (if j<2741 then [2712] else [2713])))) else (if j<2747 then (if j<2744 then (if j<2743 then [2714] else [2715]) else (if j<2745 then [2716] else (if j<2746 then [2717] else [2718]))) else (if j<2749 then (if j<2748 then [2719] else [2720]) else (if j<2750 then [2721] else (if j<2751 then [2722] else [2723]))))) else (if j<2761 then (if j<2756 then (if j<2754 then (if j<2753 then [2724] else [2725]) else [2712]) else (if j<2758 then [2712] else (if j<2759 then [2713] else [2712]))) else (if j<2766 then (if j<2763 then (if j<2762 then [2712] else [2714]) else (if j<2764 then [2712] else (if j<2765 then [2713] else [2714]))) else (if j<2768 then (if j<2767 then [2715] else [2716]) else (if j<2769 then [2712] else (if j<2770 then [2726] else [2712])))))) else (if j<2790 then (if j<2780 then (if j<2775 then (if j<2773 then (if j<2772 then [2726] else [2712]) else (if j<2774 then [2726] else [2712])) else (if j<2777 then (if j<2776 then [2713] else [2726]) else (if j<2778 then [2727] else (if j<2779 then [2712] else [2717])))) else (if j<2785 then (if j<2782 then (if j<2781 then [2726] else [2731]) else (if j<2783 then [2732] else (if j<2784 then [2712] else [2717]))) else (if j<2787 then (if j<2786 then [2726] else [2731]) else (if j<2788 then [2712] else (if j<2789 then [2714] else [2717]))))) else (if j<2799 then (if j<2794 then (if j<2792 then (if j<2791 then [2719] else [2720]) else (if j<2793 then [2726] else [2728])) else (if j<2796 then (if j<2795 then [2731] else [2732]) else (if j<2797 then [2735] else (if j<2798 then [2736] else [2737])))) else (if j<2804 then (if j<2801 then (if j<2800 then [2738] else [2739]) else (if j<2802 then [2712] else (if j<2803 then [2713] else [2714]))) else (if j<2806 then (if j<2805 then [2715] else [2716]) else (if j<2807 then [2717] else (if j<2808 then [2718] else [2719]))))))) else (if j<2847 then (if j<2828 then (if j<2818 then (if j<2813 then (if j<2811 then (if j<2810 then [2720] else [2721]) else (if j<2812 then [2722] else [2723])) else (if j<2815 then (if j<2814 then [2724] else [2725]) else (if j<2816 then [2726] else (if j<2817 then [2727] else [2728])))) else (if j<2823 then (if j<2820 then (if j<2819 then [2729] else [2730]) else (if j<2821 then [2731] else (if j<2822 then [2733] else [2735]))) else (if j<2825 then (if j<2824 then [2736] else [2737]) else (if j<2826 then [2738] else (if j<2827 then [2739] else [2740]))))) else (if j<2837 then (if j<2832 then (if j<2830 then (if j<2829 then [2741] else [2742]) else (if j<2831 then [2743] else [2744])) else (if j<2834 then (if j<2833 then [2745] else [2746]) else (if j<2835 then [2747] else (if j<2836 then [2748] else [2749])))) else (if j<2842 then (if j<2839 then (if j<2838 then [2750] else [2751]) else (if j<2840 then [2752] else (if j<2841 then [2753] else [2712]))) else (if j<2844 then (if j<2843 then [2841] else [2842]) else (if j<2845 then [2843] else (if j<2846 then [2844, 2845] else [2712])))))) else (if j<2866 then (if j<2856 then (if j<2851 then (if j<2849 then (if j<2848 then [2841] else [2842]) else (if j<2850 then [2843] else [2844])) else (if j<2853 then (if j<2852 then [2712] else [2841]) else (if j<2854 then [2842] else (if j<2855 then [2843] else [2712])))) else (if j<2861 then (if j<2858 then (if j<2857 then [2713] else [2841]) else (if j<2859 then [2842] else (if j<2860 then [2843] else [2846]))) else (if j<2863 then (if j<2862 then [2847] else [2848]) else (if j<2864 then [2712] else (if j<2865 then [2841] else [2842]))))) else (if j<2875 then (if j<2870 then (if j<2868 then (if j<2867 then [2712] else [2841]) else (if j<2869 then [2842] else [2712])) else (if j<2872 then (if j<2871 then [2714] else [2841]) else (if j<2873 then [2842] else (if j<2874 then [2851] else [2852])))) else (if j<2880 then (if j<2877 then (if j<2876 then [2712] else [2713]) else (if j<2878 then [2714] else (if j<2879 then [2715] else [2716]))) else (if j<2882 then (if j<2881 then [2841] else [2842]) else (if j<2883 then [2846] else (if j<2884 then [2847] else [2851])))))))) else (if j<2961 then (if j<2923 then (if j<2904 then (if j<2894 then (if j<2889 then (if j<2887 then (if j<2886 then [2852] else [2855]) else (if j<2888 then [2856] else [2857])) else (if j<2891 then (if j<2890 then [2860] else [2712]) else (if j<2892 then [2841] else (if j<2893 then [2712] else [2841])))) else (if j<2899 then (if j<2896 then (if j<2895 then [2712] else [2841]) else (if j<2897 then [2712] else (if j<2898 then [2713] else [2841]))) else (if j<2901 then (if j<2900 then [2846] else [2712]) else (if j<2902 then [2717] else (if j<2903 then [2841] else [2863]))))) else (if j<2913 then (if j<2908 then (if j<2906 then (if j<2905 then [2712] else [2717]) else (if j<2907 then [2841] else [2863])) else (if j<2910 then (if j<2909 then [2712] else [2714]) else (if j<2911 then [2717] else (if j<2912 then [2719] else [2720])))) else (if j<2918 then (if j<2915 then (if j<2914 then [2841] else [2851]) else (if j<2916 then [2863] else (if j<2917 then [2869] else [2870]))) else (if j<2920 then (if j<2919 then [2712] else [2713]) else (if j<2921 then [2714] else (if j<2922 then [2715] else [2716])))))) else (if j<2942 then (if j<2932 then (if j<2927 then (if j<2925 then (if j<2924 then [2717] else [2718]) else (if j<2926 then [2719] else [2720])) else (if j<2929 then (if j<2928 then [2721] else [2722]) else (if j<2930 then [2723] else (if j<2931 then [2724] else [2725])))) else (if j<2937 then (if j<2934 then (if j<2933 then [2841] else [2846]) else (if j<2935 then [2851] else (if j<2936 then [2855] else [2856]))) else (if j<2939 then (if j<2938 then [2863] else [2866]) else (if j<2940 then [2869] else (if j<2941 then [2870] else [2875]))))) else (if j<2951 then (if j<2946 then (if j<2944 then (if j<2943 then [2876] else [2877]) else (if j<2945 then [2878] else [2879])) else (if j<2948 then (if j<2947 then [2712] else [2754]) else (if j<2949 then [2841] else (if j<2950 then [2842] else [2843])))) else (if j<2956 then (if j<2953 then (if j<2952 then [2844, 2845] else [2946]) else (if j<2954 then [2947] else (if j<2955 then [2948] else [2949]))) else (if j<2958 then (if j<2957 then [2950, 2951] else [2952]) else (if j<2959 then [2953] else (if j<2960 then [2954] else [2955, 2956]))))))) else (if j<2999 then (if j<2980 then (if j<2970 then (if j<2965 then (if j<2963 then (if j<2962 then [2957] else [2958]) else (if j<2964 then [2959, 2960] else [2961, 2962, 2963, 2964])) else (if j<2967 then (if j<2966 then [2712] else [2754]) else (if j<2968 then [2841] else (if j<2969 then [2842] else [2843])))) else (if j<2975 then (if j<2972 then (if j<2971 then [2844] else [2946]) else (if j<2973 then [2947] else (if j<2974 then [2948] else [2949]))) else (if j<2977 then (if j<2976 then [2950] else [2952]) else (if j<2978 then [2953] else (if j<2979 then [2954] else [2955]))))) else (if j<2989 then (if j<2984 then (if j<2982 then (if j<2981 then [2957] else [2959]) else (if j<2983 then [2712] else [2754])) else (if j<2986 then (if j<2985 then [2841] else [2842]) else (if j<2987 then [2843] else (if j<2988 then [2946] else [2947])))) else (if j<2994 then (if j<2991 then (if j<2990 then [2948] else [2949]) else (if j<2992 then [2952] else (if j<2993 then [2954] else [2712]))) else (if j<2996 then (if j<2995 then [2713] else [2754]) else (if j<2997 then [2755] else (if j<2998 then [2841] else [2842])))))) else (if j<3018 then (if j<3008 then (if j<3003 then (if j<3001 then (if j<3000 then [2843] else [2846]) else (if j<3002 then [2847] else [2848])) else (if j<3005 then (if j<3004 then [2946] else [2947]) else (if j<3006 then [2948] else (if j<3007 then [2949] else [2952])))) else (if j<3013 then (if j<3010 then (if j<3009 then [2954] else [2965]) else (if j<3011 then [2966] else (if j<3012 then [2967] else [2968]))) else (if j<3015 then (if j<3014 then [2971] else [2973]) else (if j<3016 then [2712] else (if j<3017 then [2754] else [2841]))))) else (if j<3027 then (if j<3022 then (if j<3020 then (if j<3019 then [2842] else [2946]) else (if j<3021 then [2948] else [2712])) else (if j<3024 then (if j<3023 then [2754] else [2841]) else (if j<3025 then [2842] else (if j<3026 then [2946] else [2948])))) else (if j<3032 then (if j<3029 then (if j<3028 then [2712] else [2714]) else (if j<3030 then [2754] else (if j<3031 then [2756] else [2841]))) else (if j<3034 then (if j<3033 then [2842] else [2851]) else (if j<3035 then [2852] else (if j<3036 then [2946] else [2948])))))))))) else (if j<3341 then (if j<3189 then (if j<3113 then (if j<3075 then (if j<3056 then (if j<3046 then (if j<3041 then (if j<3039 then (if j<3038 then [2982] else [2984]) else (if j<3040 then [2712] else [2713])) else (if j<3043 then (if j<3042 then [2714] else [2715]) else (if j<3044 then [2716] else (if j<3045 then [2754] else [2755])))) else (if j<3051 then (if j<3048 then (if j<3047 then [2756] else [2757]) else (if j<3049 then [2758] else (if j<3050 then [2841] else [2842]))) else (if j<3053 then (if j<3052 then [2846] else [2847]) else (if j<3054 then [2851] else (if j<3055 then [2852] else [2855]))))) else (if j<3065 then (if j<3060 then (if j<3058 then (if j<3057 then [2856] else [2857]) else (if j<3059 then [2860] else [2946])) else (if j<3062 then (if j<3061 then [2948] else [2965]) else (if j<3063 then [2967] else (if j<3064 then [2982] else [2984])))) else (if j<3070 then (if j<3067 then (if j<3066 then [2993] else [2994]) else (if j<3068 then [2997] else (if j<3069 then [3000] else [2712]))) else (if j<3072 then (if j<3071 then [2726] else [2754]) else (if j<3073 then [2768] else (if j<3074 then [2769] else [2841])))))) else (if j<3094 then (if j<3084 then (if j<3079 then (if j<3077 then (if j<3076 then [2890] else [2946]) else (if j<3078 then [2947] else [2948])) else (if j<3081 then (if j<3080 then [2949] else [2950, 2951]) else (if j<3082 then [2952] else (if j<3083 then [2953] else [2954])))) else (if j<3089 then (if j<3086 then (if j<3085 then [2955, 2956] else [2957]) else (if j<3087 then [2958] else (if j<3088 then [2959, 2960] else [2961, 2962, 2963, 2964]))) else (if j<3091 then (if j<3090 then [3069] else [3070]) else (if j<3092 then [3071] else (if j<3093 then [3072] else [3073]))))) else (if j<3103 then (if j<3098 then (if j<3096 then (if j<3095 then [3074] else [3075]) else (if j<3097 then [3076] else [3077])) else (if j<3100 then (if j<3099 then [3078] else [3079, 3080]) else (if j<3101 then [3081] else (if j<3102 then [3082] else [3083, 3084])))) else (if j<3108 then (if j<3105 then (if j<3104 then [3085, 3086, 3087, 3088] else [3089]) else (if j<3106 then [3090] else (if j<3107 then [3091] else [3092]))) else (if j<3110 then (if j<3109 then [3093] else [3094]) else (if j<3111 then [3095] else (if j<3112 then [3096] else [3097]))))))) else (if j<3151 then (if j<3132 then (if j<3122 then (if j<3117 then (if j<3115 then (if j<3114 then [3098, 3099] else [3100, 3101, 3102, 3103]) else (if j<3116 then [3104] else [3105])) else (if j<3119 then (if j<3118 then [3106] else [3107, 3108]) else (if j<3120 then [3109] else (if j<3121 then [3110] else [3111, 3112, 3113, 3114])))) else (if j<3127 then (if j<3124 then (if j<3123 then [3115, 3116, 3117, 3118, 3119, 3120, 3121, 3122] else [2712]) else (if j<3125 then [2726] else (if j<3126 then [2754] else [2768]))) else (if j<3129 then (if j<3128 then [2769] else [2841]) else (if j<3130 then [2890] else (if j<3131 then [2946] else [2947]))))) else (if j<3141 then (if j<3136 then (if j<3134 then (if j<3133 then [2948] else [2949]) else (if j<3135 then [2950] else [2952])) else (if j<3138 then (if j<3137 then [2953] else [2954]) else (if j<3139 then [2955] else (if j<3140 then [2957] else [2959])))) else (if j<3146 then (if j<3143 then (if j<3142 then [3069] else [3070]) else (if j<3144 then [3071] else (if j<3145 then [3072] else [3074]))) else (if j<3148 then (if j<3147 then [3075] else [3076]) else (if j<3149 then [3077] else (if j<3150 then [3078] else [3079])))))) else (if j<3170 then (if j<3160 then (if j<3155 then (if j<3153 then (if j<3152 then [3081] else [3083]) else (if j<3154 then [3089] else [3091])) else (if j<3157 then (if j<3156 then [3094] else [3096]) else (if j<3158 then [3098] else (if j<3159 then [2712] else [2726])))) else (if j<3165 then (if j<3162 then (if j<3161 then [2754] else [2768]) else (if j<3163 then [2841] else (if j<3164 then [2890] else [2946]))) else (if j<3167 then (if j<3166 then [2947] else [2948]) else (if j<3168 then [2949] else (if j<3169 then [2952] else [2954]))))) else (if j<3179 then (if j<3174 then (if j<3172 then (if j<3171 then [3069] else [3071]) else (if j<3173 then [3074] else [3076])) else (if j<3176 then (if j<3175 then [3078] else [2712]) else (if j<3177 then [2713] else (if j<3178 then [2726] else [2727])))) else (if j<3184 then (if j<3181 then (if j<3180 then [2754] else [2755]) else (if j<3182 then [2768] else (if j<3183 then [2770] else [2841]))) else (if j<3186 then (if j<3185 then [2846] else [2890]) else (if j<3187 then [2892] else (if j<3188 then [2946] else [2947])))))))) else (if j<3265 then (if j<3227 then (if j<3208 then (if j<3198 then (if j<3193 then (if j<3191 then (if j<3190 then [2948] else [2949]) else (if j<3192 then [2952] else [2954])) else (if j<3195 then (if j<3194 then [2965] else [2966]) else (if j<3196 then [2967] else (if j<3197 then [2968] else [2971])))) else (if j<3203 then (if j<3200 then (if j<3199 then [2973] else [3069]) else (if j<3201 then [3071] else (if j<3202 then [3074] else [3076]))) else (if j<3205 then (if j<3204 then [3078] else [3123]) else (if j<3206 then [3125] else (if j<3207 then [3128] else [3130]))))) else (if j<3217 then (if j<3212 then (if j<3210 then (if j<3209 then [3132] else [2712]) else (if j<3211 then [2717] else [2726])) else (if j<3214 then (if j<3213 then [2731] else [2732]) else (if j<3215 then [2754] else (if j<3216 then [2759] else [2768])))) else (if j<3222 then (if j<3219 then (if j<3218 then [2769] else [2778]) else (if j<3220 then [2779] else (if j<3221 then [2780] else [2781]))) else (if j<3224 then (if j<3223 then [2782] else [2841]) else (if j<3225 then [2863] else (if j<3226 then [2890] else [2900])))))) else (if j<3246 then (if j<3236 then (if j<3231 then (if j<3229 then (if j<3228 then [2901] else [2946]) else (if j<3230 then [2948] else [3015])) else (if j<3233 then (if j<3232 then [3017] else [3069]) else (if j<3234 then [3070] else (if j<3235 then [3071] else [3072])))) else (if j<3241 then (if j<3238 then (if j<3237 then [3073] else [3074]) else (if j<3239 then [3075] else (if j<3240 then [3076] else [3077]))) else (if j<3243 then (if j<3242 then [3078] else [3079, 3080]) else (if j<3244 then [3081] else (if j<3245 then [3082] else [3083, 3084]))))) else (if j<3255 then (if j<3250 then (if j<3248 then (if j<3247 then [3085, 3086, 3087, 3088] else [3089]) else (if j<3249 then [3090] else [3091])) else (if j<3252 then (if j<3251 then [3092] else [3093]) else (if j<3253 then [3094] else (if j<3254 then [3095] else [3096])))) else (if j<3260 then (if j<3257 then (if j<3256 then [3097] else [3098, 3099]) else (if j<3258 then [3100, 3101, 3102, 3103] else (if j<3259 then [3104] else [3105]))) else (if j<3262 then (if j<3261 then [3106] else [3107, 3108]) else (if j<3263 then [3109] else (if j<3264 then [3110] else [3111, 3112, 3113, 3114]))))))) else (if j<3303 then (if j<3284 then (if j<3274 then (if j<3269 then (if j<3267 then (if j<3266 then [3115, 3116, 3117, 3118, 3119, 3120, 3121, 3122] else [3209]) else (if j<3268 then [3210] else [3211])) else (if j<3271 then (if j<3270 then [3212] else [3213]) else (if j<3272 then [3214] else (if j<3273 then [3215] else [3216])))) else (if j<3279 then (if j<3276 then (if j<3275 then [3217] else [3218]) else (if j<3277 then [3219] else (if j<3278 then [3220] else [3221]))) else (if j<3281 then (if j<3280 then [3222] else [3223]) else (if j<3282 then [3224] else (if j<3283 then [3225] else [3226]))))) else (if j<3293 then (if j<3288 then (if j<3286 then (if j<3285 then [3227] else [3228]) else (if j<3287 then [3229] else [3230])) else (if j<3290 then (if j<3289 then [3231] else [3232]) else (if j<3291 then [3233] else (if j<3292 then [3234] else [3235])))) else (if j<3298 then (if j<3295 then (if j<3294 then [3236] else [3237]) else (if j<3296 then [3238] else (if j<3297 then [3239] else [3240]))) else (if j<3300 then (if j<3299 then [3241, 3242] else [3243, 3244, 3245, 3246]) else (if j<3301 then [3247] else (if j<3302 then [3248] else [3249])))))) else (if j<3322 then (if j<3312 then (if j<3307 then (if j<3305 then (if j<3304 then [3250, 3251] else [3252]) else (if j<3306 then [3253] else [3254, 3255, 3256, 3257])) else (if j<3309 then (if j<3308 then [3258, 3259, 3260, 3261, 3262, 3263, 3264, 3265] else [3266]) else (if j<3310 then [3267] else (if j<3311 then [3268] else [3269])))) else (if j<3317 then (if j<3314 then (if j<3313 then [3270] else [3271]) else (if j<3315 then [3272] else (if j<3316 then [3273] else [3274]))) else (if j<3319 then (if j<3318 then [3275] else [3276]) else (if j<3320 then [3277] else (if j<3321 then [3278, 3279] else [3280]))))) else (if j<3331 then (if j<3326 then (if j<3324 then (if j<3323 then [3281] else [3282]) else (if j<3325 then [3283] else [3284])) else (if j<3328 then (if j<3327 then [3285] else [3286]) else (if j<3329 then [3287] else (if j<3330 then [3288] else [3289])))) else (if j<3336 then (if j<3333 then (if j<3332 then [3290] else [3291]) else (if j<3334 then [3292, 3293] else (if j<3335 then [3294] else [3295]))) else (if j<3338 then (if j<3337 then [3296, 3297, 3298, 3299] else [3300, 3301, 3302, 3303, 3304, 3305, 3306, 3307]) else (if j<3339 then [3308] else (if j<3340 then [3309] else [3310]))))))))) else (if j<3493 then (if j<3417 then (if j<3379 then (if j<3360 then (if j<3350 then (if j<3345 then (if j<3343 then (if j<3342 then [3311, 3312] else [3313]) else (if j<3344 then [3314] else [3315, 3316])) else (if j<3347 then (if j<3346 then [3317, 3318, 3319, 3320] else [3321]) else (if j<3348 then [3322] else (if j<3349 then [3323] else [3324, 3325])))) else (if j<3355 then (if j<3352 then (if j<3351 then [3326, 3327] else [3328, 3329]) else (if j<3353 then [3330, 3331, 3332, 3333, 3334, 3335, 3336, 3337] else (if j<3354 then [3338, 3339, 3340, 3341, 3342, 3343, 3344, 3345, 3346, 3347, 3348, 3349, 3350, 3351, 3352, 3353] else [2712]))) else (if j<3357 then (if j<3356 then [2717] else [2726]) else (if j<3358 then [2731] else (if j<3359 then [2754] else [2759]))))) else (if j<3369 then (if j<3364 then (if j<3362 then (if j<3361 then [2768] else [2769]) else (if j<3363 then [2778] else [2780])) else (if j<3366 then (if j<3365 then [2841] else [2863]) else (if j<3367 then [2890] else (if j<3368 then [2900] else [2946])))) else (if j<3374 then (if j<3371 then (if j<3370 then [2948] else [3015]) else (if j<3372 then [3017] else (if j<3373 then [3069] else [3070]))) else (if j<3376 then (if j<3375 then [3071] else [3072]) else (if j<3377 then [3074] else (if j<3378 then [3075] else [3076])))))) else (if j<3398 then (if j<3388 then (if j<3383 then (if j<3381 then (if j<3380 then [3077] else [3078]) else (if j<3382 then [3079] else [3081])) else (if j<3385 then (if j<3384 then [3083] else [3089]) else (if j<3386 then [3091] else (if j<3387 then [3094] else [3096])))) else (if j<3393 then (if j<3390 then (if j<3389 then [3098] else [3209]) else (if j<3391 then [3211] else (if j<3392 then [3214] else [3216]))) else (if j<3395 then (if j<3394 then [3223] else [3225]) else (if j<3396 then [3228] else (if j<3397 then [3229] else [3232]))))) else (if j<3407 then (if j<3402 then (if j<3400 then (if j<3399 then [3234] else [3237]) else (if j<3401 then [3239] else [3241])) else (if j<3404 then (if j<3403 then [2712] else [2714]) else (if j<3405 then [2717] else (if j<3406 then [2719] else [2720])))) else (if j<3412 then (if j<3409 then (if j<3408 then [2726] else [2728]) else (if j<3410 then [2731] else (if j<3411 then [2732] else [2735]))) else (if j<3414 then (if j<3413 then [2736] else [2737]) else (if j<3415 then [2738] else (if j<3416 then [2739] else [2754]))))))) else (if j<3455 then (if j<3436 then (if j<3426 then (if j<3421 then (if j<3419 then (if j<3418 then [2756] else [2759]) else (if j<3420 then [2761] else [2762])) else (if j<3423 then (if j<3422 then [2768] else [2772]) else (if j<3424 then [2778] else (if j<3425 then [2779] else [2780])))) else (if j<3431 then (if j<3428 then (if j<3427 then [2781] else [2782]) else (if j<3429 then [2787] else (if j<3430 then [2788] else [2789]))) else (if j<3433 then (if j<3432 then [2790] else [2791]) else (if j<3434 then [2792] else (if j<3435 then [2793] else [2794]))))) else (if j<3445 then (if j<3440 then (if j<3438 then (if j<3437 then [2795] else [2796]) else (if j<3439 then [2797] else [2798])) else (if j<3442 then (if j<3441 then [2799] else [2800]) else (if j<3443 then [2841] else (if j<3444 then [2851] else [2863])))) else (if j<3450 then (if j<3447 then (if j<3446 then [2869] else [2870]) else (if j<3448 then [2890] else (if j<3449 then [2894] else [2900]))) else (if j<3452 then (if j<3451 then [2901] else [2908]) else (if j<3453 then [2909] else (if j<3454 then [2910] else [2911])))))) else (if j<3474 then (if j<3464 then (if j<3459 then (if j<3457 then (if j<3456 then [2912] else [2946]) else (if j<3458 then [2948] else [2982])) else (if j<3461 then (if j<3460 then [2984] else [3015]) else (if j<3462 then [3017] else (if j<3463 then [3027] else [3028])))) else (if j<3469 then (if j<3466 then (if j<3465 then [3031] else [3033]) else (if j<3467 then [3069] else (if j<3468 then [3071] else [3074]))) else (if j<3471 then (if j<3470 then [3076] else [3078]) else (if j<3472 then [3158] else (if j<3473 then [3160] else [3162]))))) else (if j<3483 then (if j<3478 then (if j<3476 then (if j<3475 then [3164] else [3166]) else (if j<3477 then [3209] else [3210])) else (if j<3480 then (if j<3479 then [3211] else [3212]) else (if j<3481 then [3213] else (if j<3482 then [3214] else [3215])))) else (if j<3488 then (if j<3485 then (if j<3484 then [3216] else [3217]) else (if j<3486 then [3218] else (if j<3487 then [3219] else [3220]))) else (if j<3490 then (if j<3489 then [3221] else [3222]) else (if j<3491 then [3223] else (if j<3492 then [3224] else [3225])))))))) else (if j<3569 then (if j<3531 then (if j<3512 then (if j<3502 then (if j<3497 then (if j<3495 then (if j<3494 then [3226] else [3227]) else (if j<3496 then [3228] else [3229])) else (if j<3499 then (if j<3498 then [3230] else [3231]) else (if j<3500 then [3232] else (if j<3501 then [3233] else [3234])))) else (if j<3507 then (if j<3504 then (if j<3503 then [3235] else [3236]) else (if j<3505 then [3237] else (if j<3506 then [3238] else [3239]))) else (if j<3509 then (if j<3508 then [3240] else [3241, 3242]) else (if j<3510 then [3243, 3244, 3245, 3246] else (if j<3511 then [3247] else [3248]))))) else (if j<3521 then (if j<3516 then (if j<3514 then (if j<3513 then [3249] else [3250, 3251]) else (if j<3515 then [3252] else [3253])) else (if j<3518 then (if j<3517 then [3254, 3255, 3256, 3257] else [3258, 3259, 3260, 3261, 3262, 3263, 3264, 3265]) else (if j<3519 then [3266] else (if j<3520 then [3267] else [3268])))) else (if j<3526 then (if j<3523 then (if j<3522 then [3269] else [3270]) else (if j<3524 then [3271] else (if j<3525 then [3272] else [3273]))) else (if j<3528 then (if j<3527 then [3274] else [3275]) else (if j<3529 then [3276] else (if j<3530 then [3277] else [3278, 3279])))))) else (if j<3550 then (if j<3540 then (if j<3535 then (if j<3533 then (if j<3532 then [3280] else [3281]) else (if j<3534 then [3282] else [3283])) else (if j<3537 then (if j<3536 then [3284] else [3285]) else (if j<3538 then [3286] else (if j<3539 then [3287] else [3288])))) else (if j<3545 then (if j<3542 then (if j<3541 then [3289] else [3290]) else (if j<3543 then [3291] else (if j<3544 then [3292, 3293] else [3294]))) else (if j<3547 then (if j<3546 then [3295] else [3296, 3297, 3298, 3299]) else (if j<3548 then [3300, 3301, 3302, 3303, 3304, 3305, 3306, 3307] else (if j<3549 then [3308] else [3309]))))) else (if j<3559 then (if j<3554 then (if j<3552 then (if j<3551 then [3310] else [3311, 3312]) else (if j<3553 then [3313] else [3314])) else (if j<3556 then (if j<3555 then [3315, 3316] else [3317, 3318, 3319, 3320]) else (if j<3557 then [3321] else (if j<3558 then [3322] else [3323])))) else (if j<3564 then (if j<3561 then (if j<3560 then [3324, 3325] else [3326, 3327]) else (if j<3562 then [3328, 3329] else (if j<3563 then [3330, 3331, 3332, 3333, 3334, 3335, 3336, 3337] else [3338, 3339, 3340, 3341, 3342, 3343, 3344, 3345, 3346, 3347, 3348, 3349, 3350, 3351, 3352, 3353]))) else (if j<3566 then (if j<3565 then [3402] else [3403]) else (if j<3567 then [3404] else (if j<3568 then [3405] else [3406]))))))) else (if j<3607 then (if j<3588 then (if j<3578 then (if j<3573 then (if j<3571 then (if j<3570 then [3407] else [3408]) else (if j<3572 then [3409] else [3410])) else (if j<3575 then (if j<3574 then [3411] else [3412]) else (if j<3576 then [3413] else (if j<3577 then [3414] else [3415])))) else (if j<3583 then (if j<3580 then (if j<3579 then [3416] else [3417]) else (if j<3581 then [3418] else (if j<3582 then [3419] else [3420]))) else (if j<3585 then (if j<3584 then [3421] else [3422]) else (if j<3586 then [3423] else (if j<3587 then [3424] else [3425]))))) else (if j<3597 then (if j<3592 then (if j<3590 then (if j<3589 then [3426] else [3427]) else (if j<3591 then [3428] else [3429])) else (if j<3594 then (if j<3593 then [3430] else [3431]) else (if j<3595 then [3432] else (if j<3596 then [3433] else [3434])))) else (if j<3602 then (if j<3599 then (if j<3598 then [3435] else [3436]) else (if j<3600 then [3437] else (if j<3601 then [3438] else [3439]))) else (if j<3604 then (if j<3603 then [3440, 3441] else [3442]) else (if j<3605 then [3443] else (if j<3606 then [3444] else [3445])))))) else (if j<3626 then (if j<3616 then (if j<3611 then (if j<3609 then (if j<3608 then [3446] else [3447]) else (if j<3610 then [3448] else [3449])) else (if j<3613 then (if j<3612 then [3450] else [3451]) else (if j<3614 then [3452] else (if j<3615 then [3453] else [3454])))) else (if j<3621 then (if j<3618 then (if j<3617 then [3455] else [3456]) else (if j<3619 then [3457] else (if j<3620 then [3458] else [3459]))) else (if j<3623 then (if j<3622 then [3460] else [3461]) else (if j<3624 then [3462] else (if j<3625 then [3463] else [3464]))))) else (if j<3635 then (if j<3630 then (if j<3628 then (if j<3627 then [3465] else [3466]) else (if j<3629 then [3467] else [3468])) else (if j<3632 then (if j<3631 then [3469] else [3470]) else (if j<3633 then [3471] else (if j<3634 then [3472] else [3473])))) else (if j<3640 then (if j<3637 then (if j<3636 then [3474] else [3475]) else (if j<3638 then [3476] else (if j<3639 then [3477] else [3478]))) else (if j<3642 then (if j<3641 then [3479] else [3480]) else (if j<3643 then [3481] else (if j<3644 then [3482] else [3483]))))))))))) else (if j<4253 then (if j<3949 then (if j<3797 then (if j<3721 then (if j<3683 then (if j<3664 then (if j<3654 then (if j<3649 then (if j<3647 then (if j<3646 then [3484] else [3485]) else (if j<3648 then [3486] else [3487])) else (if j<3651 then (if j<3650 then [3488, 3489] else [3490]) else (if j<3652 then [3491] else (if j<3653 then [3492] else [3493])))) else (if j<3659 then (if j<3656 then (if j<3655 then [3494] else [3495]) else (if j<3657 then [3496] else (if j<3658 then [3497] else [3498]))) else (if j<3661 then (if j<3660 then [3499] else [3500]) else (if j<3662 then [3501] else (if j<3663 then [3502, 3503] else [3504]))))) else (if j<3673 then (if j<3668 then (if j<3666 then (if j<3665 then [3505] else [3506, 3507, 3508, 3509]) else (if j<3667 then [3510, 3511, 3512, 3513, 3514, 3515, 3516, 3517] else [3518])) else (if j<3670 then (if j<3669 then [3519] else [3520]) else (if j<3671 then [3521, 3522] else (if j<3672 then [3523] else [3524])))) else (if j<3678 then (if j<3675 then (if j<3674 then [3525, 3526] else [3527, 3528, 3529, 3530]) else (if j<3676 then [3531] else (if j<3677 then [3532] else [3533]))) else (if j<3680 then (if j<3679 then [3534, 3535] else [3536, 3537]) else (if j<3681 then [3538, 3539] else (if j<3682 then [3540, 3541, 3542, 3543, 3544, 3545, 3546, 3547] else [3548, 3549, 3550, 3551, 3552, 3553, 3554, 3555, 3556, 3557, 3558, 3559, 3560, 3561, 3562, 3563])))))) else (if j<3702 then (if j<3692 then (if j<3687 then (if j<3685 then (if j<3684 then [3564] else [3565]) else (if j<3686 then [3566] else [3567])) else (if j<3689 then (if j<3688 then [3568] else [3569]) else (if j<3690 then [3570] else (if j<3691 then [3571] else [3572])))) else (if j<3697 then (if j<3694 then (if j<3693 then [3573] else [3574]) else (if j<3695 then [3575] else (if j<3696 then [3576, 3577] else [3578]))) else (if j<3699 then (if j<3698 then [3579] else [3580]) else (if j<3700 then [3581] else (if j<3701 then [3582] else [3583]))))) else (if j<3711 then (if j<3706 then (if j<3704 then (if j<3703 then [3584] else [3585]) else (if j<3705 then [3586] else [3587])) else (if j<3708 then (if j<3707 then [3588, 3589] else [3590]) else (if j<3709 then [3591] else (if j<3710 then [3592] else [3593, 3594])))) else (if j<3716 then (if j<3713 then (if j<3712 then [3595] else [3596]) else (if j<3714 then [3597, 3598] else (if j<3715 then [3599, 3600, 3601, 3602] else [3603]))) else (if j<3718 then (if j<3717 then [3604] else [3605]) else (if j<3719 then [3606] else (if j<3720 then [3607] else [3608]))))))) else (if j<3759 then (if j<3740 then (if j<3730 then (if j<3725 then (if j<3723 then (if j<3722 then [3609] else [3610]) else (if j<3724 then [3611] else [3612])) else (if j<3727 then (if j<3726 then [3613] else [3614]) else (if j<3728 then [3615, 3616] else (if j<3729 then [3617] else [3618])))) else (if j<3735 then (if j<3732 then (if j<3731 then [3619] else [3620]) else (if j<3733 then [3621] else (if j<3734 then [3622] else [3623]))) else (if j<3737 then (if j<3736 then [3624] else [3625]) else (if j<3738 then [3626] else (if j<3739 then [3627] else [3628]))))) else (if j<3749 then (if j<3744 then (if j<3742 then (if j<3741 then [3629] else [3630, 3631]) else (if j<3743 then [3632] else [3633])) else (if j<3746 then (if j<3745 then [3634] else [3635, 3636]) else (if j<3747 then [3637] else (if j<3748 then [3638] else [3639])))) else (if j<3754 then (if j<3751 then (if j<3750 then [3640, 3641] else [3642]) else (if j<3752 then [3643] else (if j<3753 then [3644, 3645] else [3646, 3647, 3648, 3649]))) else (if j<3756 then (if j<3755 then [3650] else [3651]) else (if j<3757 then [3652] else (if j<3758 then [3653, 3654] else [3655, 3656])))))) else (if j<3778 then (if j<3768 then (if j<3763 then (if j<3761 then (if j<3760 then [3657, 3658] else [3659, 3660, 3661, 3662, 3663, 3664, 3665, 3666]) else (if j<3762 then [3667, 3668, 3669, 3670, 3671, 3672, 3673, 3674, 3675, 3676, 3677, 3678, 3679, 3680, 3681, 3682] else [3683])) else (if j<3765 then (if j<3764 then [3684] else [3685]) else (if j<3766 then [3686, 3687] else (if j<3767 then [3688] else [3689])))) else (if j<3773 then (if j<3770 then (if j<3769 then [3690, 3691] else [3692, 3693, 3694, 3695]) else (if j<3771 then [3696] else (if j<3772 then [3697] else [3698]))) else (if j<3775 then (if j<3774 then [3699, 3700] else [3701]) else (if j<3776 then [3702] else (if j<3777 then [3703, 3704, 3705, 3706] else [3707, 3708, 3709, 3710, 3711, 3712, 3713, 3714]))))) else (if j<3787 then (if j<3782 then (if j<3780 then (if j<3779 then [3715] else [3716]) else (if j<3781 then [3717] else [3718, 3719])) else (if j<3784 then (if j<3783 then [3720] else [3721]) else (if j<3785 then [3722, 3723] else (if j<3786 then [3724, 3725, 3726, 3727] else [3728, 3729])))) else (if j<3792 then (if j<3789 then (if j<3788 then [3730, 3731] else [3732, 3733]) else (if j<3790 then [3734, 3735, 3736, 3737] else (if j<3791 then [3738, 3739, 3740, 3741] else [3742, 3743, 3744, 3745]))) else (if j<3794 then (if j<3793 then [3746, 3747, 3748, 3749, 3750, 3751, 3752, 3753, 3754, 3755, 3756, 3757, 3758, 3759, 3760, 3761] else [3762, 3763, 3764, 3765, 3766, 3767, 3768, 3769, 3770, 3771, 3772, 3773, 3774, 3775, 3776, 3777, 3778, 3779, 3780, 3781, 3782, 3783, 3784, 3785, 3786, 3787, 3788, 3789, 3790, 3791, 3792, 3793]) else (if j<3795 then [2712] else (if j<3796 then [2713] else [2714])))))))) else (if j<3873 then (if j<3835 then (if j<3816 then (if j<3806 then (if j<3801 then (if j<3799 then (if j<3798 then [2715] else [2716]) else (if j<3800 then [2717] else [2718])) else (if j<3803 then (if j<3802 then [2719] else [2720]) else (if j<3804 then [2721] else (if j<3805 then [2722] else [2723])))) else (if j<3811 then (if j<3808 then (if j<3807 then [2724] else [2725]) else (if j<3809 then [2726] else (if j<3810 then [2727] else [2728]))) else (if j<3813 then (if j<3812 then [2729] else [2730]) else (if j<3814 then [2731] else (if j<3815 then [2733] else [2735]))))) else (if j<3825 then (if j<3820 then (if j<3818 then (if j<3817 then [2736] else [2737]) else (if j<3819 then [2738] else [2739])) else (if j<3822 then (if j<3821 then [2740] else [2741]) else (if j<3823 then [2742] else (if j<3824 then [2743] else [2744])))) else (if j<3830 then (if j<3827 then (if j<3826 then [2745] else [2746]) else (if j<3828 then [2747] else (if j<3829 then [2748] else [2749]))) else (if j<3832 then (if j<3831 then [2750] else [2751]) else (if j<3833 then [2752] else (if j<3834 then [2753] else [2754])))))) else (if j<3854 then (if j<3844 then (if j<3839 then (if j<3837 then (if j<3836 then [2755] else [2756]) else (if j<3838 then [2757] else [2758])) else (if j<3841 then (if j<3840 then [2759] else [2760]) else (if j<3842 then [2761] else (if j<3843 then [2762] else [2763])))) else (if j<3849 then (if j<3846 then (if j<3845 then [2764] else [2765]) else (if j<3847 then [2766] else (if j<3848 then [2767] else [2768]))) else (if j<3851 then (if j<3850 then [2770] else [2772]) else (if j<3852 then [2774] else (if j<3853 then [2775] else [2778]))))) else (if j<3863 then (if j<3858 then (if j<3856 then (if j<3855 then [2780] else [2783]) else (if j<3857 then [2785] else [2787])) else (if j<3860 then (if j<3859 then [2788] else [2789]) else (if j<3861 then [2790] else (if j<3862 then [2791] else [2792])))) else (if j<3868 then (if j<3865 then (if j<3864 then [2793] else [2794]) else (if j<3866 then [2795] else (if j<3867 then [2796] else [2797]))) else (if j<3870 then (if j<3869 then [2798] else [2799]) else (if j<3871 then [2800] else (if j<3872 then [2801] else [2802]))))))) else (if j<3911 then (if j<3892 then (if j<3882 then (if j<3877 then (if j<3875 then (if j<3874 then [2803] else [2804]) else (if j<3876 then [2805] else [2806])) else (if j<3879 then (if j<3878 then [2807] else [2808]) else (if j<3880 then [2809] else (if j<3881 then [2810] else [2811])))) else (if j<3887 then (if j<3884 then (if j<3883 then [2812] else [2813]) else (if j<3885 then [2814] else (if j<3886 then [2815] else [2816]))) else (if j<3889 then (if j<3888 then [2817] else [2818]) else (if j<3890 then [2819] else (if j<3891 then [2820] else [2821]))))) else (if j<3901 then (if j<3896 then (if j<3894 then (if j<3893 then [2822] else [2823]) else (if j<3895 then [2824] else [2825])) else (if j<3898 then (if j<3897 then [2826] else [2827]) else (if j<3899 then [2828] else (if j<3900 then [2829] else [2830])))) else (if j<3906 then (if j<3903 then (if j<3902 then [2831] else [2832]) else (if j<3904 then [2833] else (if j<3905 then [2834] else [2835]))) else (if j<3908 then (if j<3907 then [2836] else [2837]) else (if j<3909 then [2838] else (if j<3910 then [2839, 2840] else [2841])))))) else (if j<3930 then (if j<3920 then (if j<3915 then (if j<3913 then (if j<3912 then [2846] else [2851]) else (if j<3914 then [2855] else [2856])) else (if j<3917 then (if j<3916 then [2863] else [2866]) else (if j<3918 then [2869] else (if j<3919 then [2870] else [2875])))) else (if j<3925 then (if j<3922 then (if j<3921 then [2876] else [2877]) else (if j<3923 then [2878] else (if j<3924 then [2879] else [2890]))) else (if j<3927 then (if j<3926 then [2892] else [2894]) else (if j<3928 then [2896] else (if j<3929 then [2897] else [2900]))))) else (if j<3939 then (if j<3934 then (if j<3932 then (if j<3931 then [2904] else [2908]) else (if j<3933 then [2909] else [2910])) else (if j<3936 then (if j<3935 then [2911] else [2912]) else (if j<3937 then [2918] else (if j<3938 then [2919] else [2920])))) else (if j<3944 then (if j<3941 then (if j<3940 then [2921] else [2922]) else (if j<3942 then [2923] else (if j<3943 then [2924] else [2925]))) else (if j<3946 then (if j<3945 then [2926] else [2927]) else (if j<3947 then [2928] else (if j<3948 then [2929] else [2930]))))))))) else (if j<4101 then (if j<4025 then (if j<3987 then (if j<3968 then (if j<3958 then (if j<3953 then (if j<3951 then (if j<3950 then [2931] else [2946]) else (if j<3952 then [2948] else [2965])) else (if j<3955 then (if j<3954 then [2967] else [2982]) else (if j<3956 then [2984] else (if j<3957 then [2993] else [2994])))) else (if j<3963 then (if j<3960 then (if j<3959 then [2997] else [3000]) else (if j<3961 then [3015] else (if j<3962 then [3017] else [3021]))) else (if j<3965 then (if j<3964 then [3023] else [3027]) else (if j<3966 then [3028] else (if j<3967 then [3031] else [3033]))))) else (if j<3977 then (if j<3972 then (if j<3970 then (if j<3969 then [3039] else [3040]) else (if j<3971 then [3041] else [3042])) else (if j<3974 then (if j<3973 then [3043] else [3049]) else (if j<3975 then [3051] else (if j<3976 then [3053] else [3055])))) else (if j<3982 then (if j<3979 then (if j<3978 then [3056] else [3069]) else (if j<3980 then [3071] else (if j<3981 then [3074] else [3076]))) else (if j<3984 then (if j<3983 then [3078] else [3123]) else (if j<3985 then [3125] else (if j<3986 then [3128] else [3130])))))) else (if j<4006 then (if j<3996 then (if j<3991 then (if j<3989 then (if j<3988 then [3132] else [3158]) else (if j<3990 then [3160] else [3162])) else (if j<3993 then (if j<3992 then [3164] else [3166]) else (if j<3994 then [3175] else (if j<3995 then [3176] else [3179])))) else (if j<4001 then (if j<3998 then (if j<3997 then [3180] else [3183]) else (if j<3999 then [3184] else (if j<4000 then [3187] else [3189]))) else (if j<4003 then (if j<4002 then [3193] else [3195]) else (if j<4004 then [3209] else (if j<4005 then [3211] else [3214]))))) else (if j<4015 then (if j<4010 then (if j<4008 then (if j<4007 then [3216] else [3223]) else (if j<4009 then [3225] else [3228])) else (if j<4012 then (if j<4011 then [3229] else [3232]) else (if j<4013 then [3234] else (if j<4014 then [3237] else [3239])))) else (if j<4020 then (if j<4017 then (if j<4016 then [3241] else [3354]) else (if j<4018 then [3356] else (if j<4019 then [3358] else [3360]))) else (if j<4022 then (if j<4021 then [3364] else [3366]) else (if j<4023 then [3368] else (if j<4024 then [3369] else [3372]))))))) else (if j<4063 then (if j<4044 then (if j<4034 then (if j<4029 then (if j<4027 then (if j<4026 then [3374] else [3376]) else (if j<4028 then [3378] else [3380])) else (if j<4031 then (if j<4030 then [3402] else [3403]) else (if j<4032 then [3404] else (if j<4033 then [3405] else [3406])))) else (if j<4039 then (if j<4036 then (if j<4035 then [3407] else [3408]) else (if j<4037 then [3409] else (if j<4038 then [3410] else [3411]))) else (if j<4041 then (if j<4040 then [3412] else [3413]) else (if j<4042 then [3414] else (if j<4043 then [3415] else [3416]))))) else (if j<4053 then (if j<4048 then (if j<4046 then (if j<4045 then [3417] else [3418]) else (if j<4047 then [3419] else [3420])) else (if j<4050 then (if j<4049 then [3421] else [3422]) else (if j<4051 then [3423] else (if j<4052 then [3424] else [3425])))) else (if j<4058 then (if j<4055 then (if j<4054 then [3426] else [3427]) else (if j<4056 then [3428] else (if j<4057 then [3429] else [3430]))) else (if j<4060 then (if j<4059 then [3431] else [3432]) else (if j<4061 then [3433] else (if j<4062 then [3434] else [3435])))))) else (if j<4082 then (if j<4072 then (if j<4067 then (if j<4065 then (if j<4064 then [3436] else [3437]) else (if j<4066 then [3438] else [3439])) else (if j<4069 then (if j<4068 then [3440, 3441] else [3442]) else (if j<4070 then [3443] else (if j<4071 then [3444] else [3445])))) else (if j<4077 then (if j<4074 then (if j<4073 then [3446] else [3447]) else (if j<4075 then [3448] else (if j<4076 then [3449] else [3450]))) else (if j<4079 then (if j<4078 then [3451] else [3452]) else (if j<4080 then [3453] else (if j<4081 then [3454] else [3455]))))) else (if j<4091 then (if j<4086 then (if j<4084 then (if j<4083 then [3456] else [3457]) else (if j<4085 then [3458] else [3459])) else (if j<4088 then (if j<4087 then [3460] else [3461]) else (if j<4089 then [3462] else (if j<4090 then [3463] else [3464])))) else (if j<4096 then (if j<4093 then (if j<4092 then [3465] else [3466]) else (if j<4094 then [3467] else (if j<4095 then [3468] else [3469]))) else (if j<4098 then (if j<4097 then [3470] else [3471]) else (if j<4099 then [3472] else (if j<4100 then [3473] else [3474])))))))) else (if j<4177 then (if j<4139 then (if j<4120 then (if j<4110 then (if j<4105 then (if j<4103 then (if j<4102 then [3475] else [3476]) else (if j<4104 then [3477] else [3478])) else (if j<4107 then (if j<4106 then [3479] else [3480]) else (if j<4108 then [3481] else (if j<4109 then [3482] else [3483])))) else (if j<4115 then (if j<4112 then (if j<4111 then [3484] else [3485]) else (if j<4113 then [3486] else (if j<4114 then [3487] else [3488, 3489]))) else (if j<4117 then (if j<4116 then [3490] else [3491]) else (if j<4118 then [3492] else (if j<4119 then [3493] else [3494]))))) else (if j<4129 then (if j<4124 then (if j<4122 then (if j<4121 then [3495] else [3496]) else (if j<4123 then [3497] else [3498])) else (if j<4126 then (if j<4125 then [3499] else [3500]) else (if j<4127 then [3501] else (if j<4128 then [3502, 3503] else [3504])))) else (if j<4134 then (if j<4131 then (if j<4130 then [3505] else [3506, 3507, 3508, 3509]) else (if j<4132 then [3510, 3511, 3512, 3513, 3514, 3515, 3516, 3517] else (if j<4133 then [3518] else [3519]))) else (if j<4136 then (if j<4135 then [3520] else [3521, 3522]) else (if j<4137 then [3523] else (if j<4138 then [3524] else [3525, 3526])))))) else (if j<4158 then (if j<4148 then (if j<4143 then (if j<4141 then (if j<4140 then [3527, 3528, 3529, 3530] else [3531]) else (if j<4142 then [3532] else [3533])) else (if j<4145 then (if j<4144 then [3534, 3535] else [3536, 3537]) else (if j<4146 then [3538, 3539] else (if j<4147 then [3540, 3541, 3542, 3543, 3544, 3545, 3546, 3547] else [3548, 3549, 3550, 3551, 3552, 3553, 3554, 3555, 3556, 3557, 3558, 3559, 3560, 3561, 3562, 3563])))) else (if j<4153 then (if j<4150 then (if j<4149 then [3564] else [3565]) else (if j<4151 then [3566] else (if j<4152 then [3567] else [3568]))) else (if j<4155 then (if j<4154 then [3569] else [3570]) else (if j<4156 then [3571] else (if j<4157 then [3572] else [3573]))))) else (if j<4167 then (if j<4162 then (if j<4160 then (if j<4159 then [3574] else [3575]) else (if j<4161 then [3576, 3577] else [3578])) else (if j<4164 then (if j<4163 then [3579] else [3580]) else (if j<4165 then [3581] else (if j<4166 then [3582] else [3583])))) else (if j<4172 then (if j<4169 then (if j<4168 then [3584] else [3585]) else (if j<4170 then [3586] else (if j<4171 then [3587] else [3588, 3589]))) else (if j<4174 then (if j<4173 then [3590] else [3591]) else (if j<4175 then [3592] else (if j<4176 then [3593, 3594] else [3595]))))))) else (if j<4215 then (if j<4196 then (if j<4186 then (if j<4181 then (if j<4179 then (if j<4178 then [3596] else [3597, 3598]) else (if j<4180 then [3599, 3600, 3601, 3602] else [3603])) else (if j<4183 then (if j<4182 then [3604] else [3605]) else (if j<4184 then [3606] else (if j<4185 then [3607] else [3608])))) else (if j<4191 then (if j<4188 then (if j<4187 then [3609] else [3610]) else (if j<4189 then [3611] else (if j<4190 then [3612] else [3613]))) else (if j<4193 then (if j<4192 then [3614] else [3615, 3616]) else (if j<4194 then [3617] else (if j<4195 then [3618] else [3619]))))) else (if j<4205 then (if j<4200 then (if j<4198 then (if j<4197 then [3620] else [3621]) else (if j<4199 then [3622] else [3623])) else (if j<4202 then (if j<4201 then [3624] else [3625]) else (if j<4203 then [3626] else (if j<4204 then [3627] else [3628])))) else (if j<4210 then (if j<4207 then (if j<4206 then [3629] else [3630, 3631]) else (if j<4208 then [3632] else (if j<4209 then [3633] else [3634]))) else (if j<4212 then (if j<4211 then [3635, 3636] else [3637]) else (if j<4213 then [3638] else (if j<4214 then [3639] else [3640, 3641])))))) else (if j<4234 then (if j<4224 then (if j<4219 then (if j<4217 then (if j<4216 then [3642] else [3643]) else (if j<4218 then [3644, 3645] else [3646, 3647, 3648, 3649])) else (if j<4221 then (if j<4220 then [3650] else [3651]) else (if j<4222 then [3652] else (if j<4223 then [3653, 3654] else [3655, 3656])))) else (if j<4229 then (if j<4226 then (if j<4225 then [3657, 3658] else [3659, 3660, 3661, 3662, 3663, 3664, 3665, 3666]) else (if j<4227 then [3667, 3668, 3669, 3670, 3671, 3672, 3673, 3674, 3675, 3676, 3677, 3678, 3679, 3680, 3681, 3682] else (if j<4228 then [3683] else [3684]))) else (if j<4231 then (if j<4230 then [3685] else [3686, 3687]) else (if j<4232 then [3688] else (if j<4233 then [3689] else [3690, 3691]))))) else (if j<4243 then (if j<4238 then (if j<4236 then (if j<4235 then [3692, 3693, 3694, 3695] else [3696]) else (if j<4237 then [3697] else [3698])) else (if j<4240 then (if j<4239 then [3699, 3700] else [3701]) else (if j<4241 then [3702] else (if j<4242 then [3703, 3704, 3705, 3706] else [3707, 3708, 3709, 3710, 3711, 3712, 3713, 3714])))) else (if j<4248 then (if j<4245 then (if j<4244 then [3715] else [3716]) else (if j<4246 then [3717] else (if j<4247 then [3718, 3719] else [3720]))) else (if j<4250 then (if j<4249 then [3721] else [3722, 3723]) else (if j<4251 then [3724, 3725, 3726, 3727] else (if j<4252 then [3728, 3729] else [3730, 3731])))))))))) else (if j<4557 then (if j<4405 then (if j<4329 then (if j<4291 then (if j<4272 then (if j<4262 then (if j<4257 then (if j<4255 then (if j<4254 then [3732, 3733] else [3734, 3735, 3736, 3737]) else (if j<4256 then [3738, 3739, 3740, 3741] else [3742, 3743, 3744, 3745])) else (if j<4259 then (if j<4258 then [3746, 3747, 3748, 3749, 3750, 3751, 3752, 3753, 3754, 3755, 3756, 3757, 3758, 3759, 3760, 3761] else [3762, 3763, 3764, 3765, 3766, 3767, 3768, 3769, 3770, 3771, 3772, 3773, 3774, 3775, 3776, 3777, 3778, 3779, 3780, 3781, 3782, 3783, 3784, 3785, 3786, 3787, 3788, 3789, 3790, 3791, 3792, 3793]) else (if j<4260 then [3794] else (if j<4261 then [3795] else [3796])))) else (if j<4267 then (if j<4264 then (if j<4263 then [3797] else [3798]) else (if j<4265 then [3799] else (if j<4266 then [3800] else [3801]))) else (if j<4269 then (if j<4268 then [3802] else [3803]) else (if j<4270 then [3804] else (if j<4271 then [3805] else [3806]))))) else (if j<4281 then (if j<4276 then (if j<4274 then (if j<4273 then [3807] else [3808]) else (if j<4275 then [3809] else [3810])) else (if j<4278 then (if j<4277 then [3811] else [3812]) else (if j<4279 then [3813] else (if j<4280 then [3814] else [3815])))) else (if j<4286 then (if j<4283 then (if j<4282 then [3816] else [3817]) else (if j<4284 then [3818] else (if j<4285 then [3819] else [3820]))) else (if j<4288 then (if j<4287 then [3821] else [3822]) else (if j<4289 then [3823] else (if j<4290 then [3824] else [3825])))))) else (if j<4310 then (if j<4300 then (if j<4295 then (if j<4293 then (if j<4292 then [3826] else [3827]) else (if j<4294 then [3828] else [3829])) else (if j<4297 then (if j<4296 then [3830] else [3831]) else (if j<4298 then [3832, 3833] else (if j<4299 then [3834] else [3835])))) else (if j<4305 then (if j<4302 then (if j<4301 then [3836] else [3837]) else (if j<4303 then [3838] else (if j<4304 then [3839] else [3840]))) else (if j<4307 then (if j<4306 then [3841] else [3842]) else (if j<4308 then [3843] else (if j<4309 then [3844] else [3845]))))) else (if j<4319 then (if j<4314 then (if j<4312 then (if j<4311 then [3846] else [3847]) else (if j<4313 then [3848] else [3849])) else (if j<4316 then (if j<4315 then [3850] else [3851]) else (if j<4317 then [3852] else (if j<4318 then [3853] else [3854])))) else (if j<4324 then (if j<4321 then (if j<4320 then [3855] else [3856]) else (if j<4322 then [3857] else (if j<4323 then [3858] else [3859]))) else (if j<4326 then (if j<4325 then [3860] else [3861]) else (if j<4327 then [3862] else (if j<4328 then [3863] else [3864]))))))) else (if j<4367 then (if j<4348 then (if j<4338 then (if j<4333 then (if j<4331 then (if j<4330 then [3865] else [3866]) else (if j<4332 then [3867] else [3868])) else (if j<4335 then (if j<4334 then [3869, 3870] else [3871]) else (if j<4336 then [3872] else (if j<4337 then [3873] else [3874])))) else (if j<4343 then (if j<4340 then (if j<4339 then [3875] else [3876]) else (if j<4341 then [3877] else (if j<4342 then [3878] else [3879]))) else (if j<4345 then (if j<4344 then [3880] else [3881]) else (if j<4346 then [3882] else (if j<4347 then [3883, 3884] else [3885]))))) else (if j<4357 then (if j<4352 then (if j<4350 then (if j<4349 then [3886] else [3887]) else (if j<4351 then [3888] else [3889])) else (if j<4354 then (if j<4353 then [3890] else [3891]) else (if j<4355 then [3892] else (if j<4356 then [3893] else [3894])))) else (if j<4362 then (if j<4359 then (if j<4358 then [3895, 3896] else [3897]) else (if j<4360 then [3898] else (if j<4361 then [3899] else [3900, 3901]))) else (if j<4364 then (if j<4363 then [3902] else [3903]) else (if j<4365 then [3904, 3905] else (if j<4366 then [3906, 3907, 3908, 3909] else [3910])))))) else (if j<4386 then (if j<4376 then (if j<4371 then (if j<4369 then (if j<4368 then [3911] else [3912]) else (if j<4370 then [3913] else [3914])) else (if j<4373 then (if j<4372 then [3915] else [3916]) else (if j<4374 then [3917] else (if j<4375 then [3918] else [3919])))) else (if j<4381 then (if j<4378 then (if j<4377 then [3920] else [3921]) else (if j<4379 then [3922] else (if j<4380 then [3923] else [3924]))) else (if j<4383 then (if j<4382 then [3925] else [3926]) else (if j<4384 then [3927] else (if j<4385 then [3928] else [3929]))))) else (if j<4395 then (if j<4390 then (if j<4388 then (if j<4387 then [3930] else [3931]) else (if j<4389 then [3932] else [3933])) else (if j<4392 then (if j<4391 then [3934] else [3935]) else (if j<4393 then [3936] else (if j<4394 then [3937] else [3938])))) else (if j<4400 then (if j<4397 then (if j<4396 then [3939] else [3940]) else (if j<4398 then [3941] else (if j<4399 then [3942] else [3943]))) else (if j<4402 then (if j<4401 then [3944] else [3945]) else (if j<4403 then [3946] else (if j<4404 then [3947] else [3948, 3949])))))))) else (if j<4481 then (if j<4443 then (if j<4424 then (if j<4414 then (if j<4409 then (if j<4407 then (if j<4406 then [3950] else [3951]) else (if j<4408 then [3952] else [3953])) else (if j<4411 then (if j<4410 then [3954] else [3955]) else (if j<4412 then [3956] else (if j<4413 then [3957] else [3958])))) else (if j<4419 then (if j<4416 then (if j<4415 then [3959] else [3960]) else (if j<4417 then [3961] else (if j<4418 then [3962] else [3963]))) else (if j<4421 then (if j<4420 then [3964] else [3965]) else (if j<4422 then [3966] else (if j<4423 then [3967] else [3968]))))) else (if j<4433 then (if j<4428 then (if j<4426 then (if j<4425 then [3969] else [3970]) else (if j<4427 then [3971] else [3972])) else (if j<4430 then (if j<4429 then [3973] else [3974]) else (if j<4431 then [3975] else (if j<4432 then [3976] else [3977])))) else (if j<4438 then (if j<4435 then (if j<4434 then [3978] else [3979]) else (if j<4436 then [3980] else (if j<4437 then [3981] else [3982]))) else (if j<4440 then (if j<4439 then [3983] else [3984]) else (if j<4441 then [3985] else (if j<4442 then [3986] else [3987])))))) else (if j<4462 then (if j<4452 then (if j<4447 then (if j<4445 then (if j<4444 then [3988] else [3989]) else (if j<4446 then [3990] else [3991])) else (if j<4449 then (if j<4448 then [3992] else [3993]) else (if j<4450 then [3994] else (if j<4451 then [3995] else [3996])))) else (if j<4457 then (if j<4454 then (if j<4453 then [3997] else [3998]) else (if j<4455 then [3999] else (if j<4456 then [4000] else [4001]))) else (if j<4459 then (if j<4458 then [4002] else [4003]) else (if j<4460 then [4004] else (if j<4461 then [4005] else [4006]))))) else (if j<4471 then (if j<4466 then (if j<4464 then (if j<4463 then [4007] else [4008]) else (if j<4465 then [4009] else [4010])) else (if j<4468 then (if j<4467 then [4011] else [4012]) else (if j<4469 then [4013] else (if j<4470 then [4014, 4015] else [4016])))) else (if j<4476 then (if j<4473 then (if j<4472 then [4017] else [4018]) else (if j<4474 then [4019] else (if j<4475 then [4020] else [4021]))) else (if j<4478 then (if j<4477 then [4022] else [4023]) else (if j<4479 then [4024] else (if j<4480 then [4025] else [4026]))))))) else (if j<4519 then (if j<4500 then (if j<4490 then (if j<4485 then (if j<4483 then (if j<4482 then [4027, 4028] else [4029]) else (if j<4484 then [4030] else [4031])) else (if j<4487 then (if j<4486 then [4032] else [4033]) else (if j<4488 then [4034] else (if j<4489 then [4035] else [4036])))) else (if j<4495 then (if j<4492 then (if j<4491 then [4037] else [4038]) else (if j<4493 then [4039] else (if j<4494 then [4040] else [4041, 4042]))) else (if j<4497 then (if j<4496 then [4043] else [4044]) else (if j<4498 then [4045] else (if j<4499 then [4046] else [4047]))))) else (if j<4509 then (if j<4504 then (if j<4502 then (if j<4501 then [4048] else [4049]) else (if j<4503 then [4050] else [4051])) else (if j<4506 then (if j<4505 then [4052] else [4053, 4054]) else (if j<4507 then [4055] else (if j<4508 then [4056] else [4057])))) else (if j<4514 then (if j<4511 then (if j<4510 then [4058, 4059] else [4060]) else (if j<4512 then [4061] else (if j<4513 then [4062, 4063] else [4064, 4065, 4066, 4067]))) else (if j<4516 then (if j<4515 then [4068] else [4069]) else (if j<4517 then [4070] else (if j<4518 then [4071] else [4072])))))) else (if j<4538 then (if j<4528 then (if j<4523 then (if j<4521 then (if j<4520 then [4073] else [4074]) else (if j<4522 then [4075] else [4076])) else (if j<4525 then (if j<4524 then [4077] else [4078]) else (if j<4526 then [4079] else (if j<4527 then [4080, 4081] else [4082])))) else (if j<4533 then (if j<4530 then (if j<4529 then [4083] else [4084]) else (if j<4531 then [4085] else (if j<4532 then [4086] else [4087]))) else (if j<4535 then (if j<4534 then [4088] else [4089]) else (if j<4536 then [4090] else (if j<4537 then [4091] else [4092]))))) else (if j<4547 then (if j<4542 then (if j<4540 then (if j<4539 then [4093] else [4094]) else (if j<4541 then [4095, 4096] else [4097])) else (if j<4544 then (if j<4543 then [4098] else [4099]) else (if j<4545 then [4100, 4101] else (if j<4546 then [4102] else [4103])))) else (if j<4552 then (if j<4549 then (if j<4548 then [4104] else [4105, 4106]) else (if j<4550 then [4107] else (if j<4551 then [4108] else [4109, 4110]))) else (if j<4554 then (if j<4553 then [4111, 4112, 4113, 4114] else [4115]) else (if j<4555 then [4116] else (if j<4556 then [4117] else [4118, 4119]))))))))) else (if j<4709 then (if j<4633 then (if j<4595 then (if j<4576 then (if j<4566 then (if j<4561 then (if j<4559 then (if j<4558 then [4120, 4121] else [4122, 4123]) else (if j<4560 then [4124, 4125, 4126, 4127, 4128, 4129, 4130, 4131] else [4132, 4133, 4134, 4135, 4136, 4137, 4138, 4139, 4140, 4141, 4142, 4143, 4144, 4145, 4146, 4147])) else (if j<4563 then (if j<4562 then [4148] else [4149]) else (if j<4564 then [4150] else (if j<4565 then [4151, 4152] else [4153])))) else (if j<4571 then (if j<4568 then (if j<4567 then [4154] else [4155, 4156]) else (if j<4569 then [4157, 4158, 4159, 4160] else (if j<4570 then [4161] else [4162]))) else (if j<4573 then (if j<4572 then [4163] else [4164, 4165]) else (if j<4574 then [4166] else (if j<4575 then [4167] else [4168, 4169, 4170, 4171]))))) else (if j<4585 then (if j<4580 then (if j<4578 then (if j<4577 then [4172, 4173, 4174, 4175, 4176, 4177, 4178, 4179] else [4180]) else (if j<4579 then [4181] else [4182])) else (if j<4582 then (if j<4581 then [4183, 4184] else [4185]) else (if j<4583 then [4186] else (if j<4584 then [4187, 4188] else [4189, 4190, 4191, 4192])))) else (if j<4590 then (if j<4587 then (if j<4586 then [4193, 4194] else [4195, 4196]) else (if j<4588 then [4197, 4198] else (if j<4589 then [4199, 4200, 4201, 4202] else [4203, 4204, 4205, 4206]))) else (if j<4592 then (if j<4591 then [4207, 4208, 4209, 4210] else [4211, 4212, 4213, 4214, 4215, 4216, 4217, 4218, 4219, 4220, 4221, 4222, 4223, 4224, 4225, 4226]) else (if j<4593 then [4227, 4228, 4229, 4230, 4231, 4232, 4233, 4234, 4235, 4236, 4237, 4238, 4239, 4240, 4241, 4242, 4243, 4244, 4245, 4246, 4247, 4248, 4249, 4250, 4251, 4252, 4253, 4254, 4255, 4256, 4257, 4258] else (if j<4594 then [4259] else [4260])))))) else (if j<4614 then (if j<4604 then (if j<4599 then (if j<4597 then (if j<4596 then [4261] else [4262]) else (if j<4598 then [4263] else [4264])) else (if j<4601 then (if j<4600 then [4265] else [4266]) else (if j<4602 then [4267] else (if j<4603 then [4268] else [4269])))) else (if j<4609 then (if j<4606 then (if j<4605 then [4270] else [4271, 4272]) else (if j<4607 then [4273] else (if j<4608 then [4274] else [4275]))) else (if j<4611 then (if j<4610 then [4276] else [4277]) else (if j<4612 then [4278] else (if j<4613 then [4279] else [4280]))))) else (if j<4623 then (if j<4618 then (if j<4616 then (if j<4615 then [4281] else [4282]) else (if j<4617 then [4283, 4284] else [4285])) else (if j<4620 then (if j<4619 then [4286] else [4287]) else (if j<4621 then [4288, 4289] else (if j<4622 then [4290] else [4291])))) else (if j<4628 then (if j<4625 then (if j<4624 then [4292, 4293] else [4294, 4295, 4296, 4297]) else (if j<4626 then [4298] else (if j<4627 then [4299] else [4300]))) else (if j<4630 then (if j<4629 then [4301] else [4302]) else (if j<4631 then [4303] else (if j<4632 then [4304] else [4305]))))))) else (if j<4671 then (if j<4652 then (if j<4642 then (if j<4637 then (if j<4635 then (if j<4634 then [4306] else [4307]) else (if j<4636 then [4308] else [4309])) else (if j<4639 then (if j<4638 then [4310, 4311] else [4312]) else (if j<4640 then [4313] else (if j<4641 then [4314] else [4315])))) else (if j<4647 then (if j<4644 then (if j<4643 then [4316] else [4317]) else (if j<4645 then [4318] else (if j<4646 then [4319] else [4320]))) else (if j<4649 then (if j<4648 then [4321] else [4322]) else (if j<4650 then [4323] else (if j<4651 then [4324, 4325] else [4326]))))) else (if j<4661 then (if j<4656 then (if j<4654 then (if j<4653 then [4327] else [4328, 4329]) else (if j<4655 then [4330, 4331, 4332, 4333] else [4334])) else (if j<4658 then (if j<4657 then [4335] else [4336]) else (if j<4659 then [4337, 4338] else (if j<4660 then [4339] else [4340])))) else (if j<4666 then (if j<4663 then (if j<4662 then [4341, 4342] else [4343, 4344, 4345, 4346]) else (if j<4664 then [4347] else (if j<4665 then [4348] else [4349]))) else (if j<4668 then (if j<4667 then [4350, 4351] else [4352]) else (if j<4669 then [4353] else (if j<4670 then [4354, 4355, 4356, 4357] else [4358, 4359, 4360, 4361, 4362, 4363, 4364, 4365])))))) else (if j<4690 then (if j<4680 then (if j<4675 then (if j<4673 then (if j<4672 then [4366] else [4367]) else (if j<4674 then [4368] else [4369])) else (if j<4677 then (if j<4676 then [4370] else [4371]) else (if j<4678 then [4372] else (if j<4679 then [4373] else [4374])))) else (if j<4685 then (if j<4682 then (if j<4681 then [4375] else [4376]) else (if j<4683 then [4377] else (if j<4684 then [4378, 4379] else [4380]))) else (if j<4687 then (if j<4686 then [4381] else [4382]) else (if j<4688 then [4383] else (if j<4689 then [4384] else [4385]))))) else (if j<4699 then (if j<4694 then (if j<4692 then (if j<4691 then [4386] else [4387]) else (if j<4693 then [4388] else [4389])) else (if j<4696 then (if j<4695 then [4390, 4391] else [4392]) else (if j<4697 then [4393] else (if j<4698 then [4394] else [4395, 4396])))) else (if j<4704 then (if j<4701 then (if j<4700 then [4397] else [4398]) else (if j<4702 then [4399, 4400] else (if j<4703 then [4401, 4402, 4403, 4404] else [4405]))) else (if j<4706 then (if j<4705 then [4406] else [4407]) else (if j<4707 then [4408] else (if j<4708 then [4409] else [4410])))))))) else (if j<4785 then (if j<4747 then (if j<4728 then (if j<4718 then (if j<4713 then (if j<4711 then (if j<4710 then [4411] else [4412]) else (if j<4712 then [4413] else [4414])) else (if j<4715 then (if j<4714 then [4415] else [4416]) else (if j<4716 then [4417] else (if j<4717 then [4418] else [4419])))) else (if j<4723 then (if j<4720 then (if j<4719 then [4420] else [4421]) else (if j<4721 then [4422] else (if j<4722 then [4423] else [4424]))) else (if j<4725 then (if j<4724 then [4425] else [4426, 4427]) else (if j<4726 then [4428] else (if j<4727 then [4429] else [4430]))))) else (if j<4737 then (if j<4732 then (if j<4730 then (if j<4729 then [4431, 4432] else [4433]) else (if j<4731 then [4434] else [4435])) else (if j<4734 then (if j<4733 then [4436, 4437] else [4438]) else (if j<4735 then [4439] else (if j<4736 then [4440] else [4441, 4442])))) else (if j<4742 then (if j<4739 then (if j<4738 then [4443] else [4444]) else (if j<4740 then [4445] else (if j<4741 then [4446, 4447] else [4448]))) else (if j<4744 then (if j<4743 then [4449] else [4450]) else (if j<4745 then [4451] else (if j<4746 then [4452] else [4453])))))) else (if j<4766 then (if j<4756 then (if j<4751 then (if j<4749 then (if j<4748 then [4454, 4455] else [4456, 4457]) else (if j<4750 then [4458] else [4459])) else (if j<4753 then (if j<4752 then [4460] else [4461]) else (if j<4754 then [4462] else (if j<4755 then [4463] else [4464, 4465])))) else (if j<4761 then (if j<4758 then (if j<4757 then [4466, 4467, 4468, 4469] else [4470]) else (if j<4759 then [4471] else (if j<4760 then [4472] else [4473]))) else (if j<4763 then (if j<4762 then [4474] else [4475]) else (if j<4764 then [4476, 4477] else (if j<4765 then [4478, 4479, 4480, 4481] else [4482]))))) else (if j<4775 then (if j<4770 then (if j<4768 then (if j<4767 then [4483] else [4484]) else (if j<4769 then [4485, 4486] else [4487])) else (if j<4772 then (if j<4771 then [4488] else [4489, 4490]) else (if j<4773 then [4491, 4492, 4493, 4494] else (if j<4774 then [4495] else [4496])))) else (if j<4780 then (if j<4777 then (if j<4776 then [4497] else [4498, 4499]) else (if j<4778 then [4500] else (if j<4779 then [4501] else [4502, 4503, 4504, 4505]))) else (if j<4782 then (if j<4781 then [4506, 4507, 4508, 4509, 4510, 4511, 4512, 4513] else [4514]) else (if j<4783 then [4515] else (if j<4784 then [4516] else [4517, 4518]))))))) else (if j<4823 then (if j<4804 then (if j<4794 then (if j<4789 then (if j<4787 then (if j<4786 then [4519] else [4520]) else (if j<4788 then [4521, 4522] else [4523, 4524, 4525, 4526])) else (if j<4791 then (if j<4790 then [4527, 4528] else [4529, 4530]) else (if j<4792 then [4531, 4532] else (if j<4793 then [4533, 4534, 4535, 4536] else [4537, 4538, 4539, 4540])))) else (if j<4799 then (if j<4796 then (if j<4795 then [4541, 4542, 4543, 4544] else [4545, 4546, 4547, 4548, 4549, 4550, 4551, 4552, 4553, 4554, 4555, 4556, 4557, 4558, 4559, 4560]) else (if j<4797 then [4561, 4562, 4563, 4564, 4565, 4566, 4567, 4568, 4569, 4570, 4571, 4572, 4573, 4574, 4575, 4576, 4577, 4578, 4579, 4580, 4581, 4582, 4583, 4584, 4585, 4586, 4587, 4588, 4589, 4590, 4591, 4592] else (if j<4798 then [4593] else [4594]))) else (if j<4801 then (if j<4800 then [4595] else [4596, 4597]) else (if j<4802 then [4598] else (if j<4803 then [4599] else [4600, 4601]))))) else (if j<4813 then (if j<4808 then (if j<4806 then (if j<4805 then [4602, 4603, 4604, 4605] else [4606]) else (if j<4807 then [4607] else [4608])) else (if j<4810 then (if j<4809 then [4609, 4610] else [4611]) else (if j<4811 then [4612] else (if j<4812 then [4613, 4614, 4615, 4616] else [4617, 4618, 4619, 4620, 4621, 4622, 4623, 4624])))) else (if j<4818 then (if j<4815 then (if j<4814 then [4625] else [4626]) else (if j<4816 then [4627] else (if j<4817 then [4628, 4629] else [4630]))) else (if j<4820 then (if j<4819 then [4631] else [4632, 4633]) else (if j<4821 then [4634, 4635, 4636, 4637] else (if j<4822 then [4638] else [4639])))))) else (if j<4842 then (if j<4832 then (if j<4827 then (if j<4825 then (if j<4824 then [4640] else [4641, 4642]) else (if j<4826 then [4643, 4644] else [4645, 4646])) else (if j<4829 then (if j<4828 then [4647, 4648, 4649, 4650, 4651, 4652, 4653, 4654] else [4655, 4656, 4657, 4658, 4659, 4660, 4661, 4662, 4663, 4664, 4665, 4666, 4667, 4668, 4669, 4670]) else (if j<4830 then [4671] else (if j<4831 then [4672] else [4673])))) else (if j<4837 then (if j<4834 then (if j<4833 then [4674, 4675] else [4676]) else (if j<4835 then [4677] else (if j<4836 then [4678, 4679] else [4680, 4681, 4682, 4683]))) else (if j<4839 then (if j<4838 then [4684] else [4685]) else (if j<4840 then [4686] else (if j<4841 then [4687, 4688] else [4689]))))) else (if j<4851 then (if j<4846 then (if j<4844 then (if j<4843 then [4690] else [4691, 4692, 4693, 4694]) else (if j<4845 then [4695, 4696, 4697, 4698, 4699, 4700, 4701, 4702] else [4703, 4704])) else (if j<4848 then (if j<4847 then [4705, 4706] else [4707, 4708]) else (if j<4849 then [4709, 4710, 4711, 4712] else (if j<4850 then [4713, 4714] else [4715, 4716])))) else (if j<4856 then (if j<4853 then (if j<4852 then [4717, 4718, 4719, 4720] else [4721, 4722, 4723, 4724, 4725, 4726, 4727, 4728]) else (if j<4854 then [4729, 4730, 4731, 4732] else (if j<4855 then [4733, 4734, 4735, 4736] else [4737, 4738, 4739, 4740]))) else (if j<4858 then (if j<4857 then [4741, 4742, 4743, 4744, 4745, 4746, 4747, 4748] else [4749, 4750, 4751, 4752, 4753, 4754, 4755, 4756]) else (if j<4859 then [4757, 4758, 4759, 4760, 4761, 4762, 4763, 4764] else (if j<4860 then [4765, 4766, 4767, 4768, 4769, 4770, 4771, 4772, 4773, 4774, 4775, 4776, 4777, 4778, 4779, 4780, 4781, 4782, 4783, 4784, 4785, 4786, 4787, 4788, 4789, 4790, 4791, 4792, 4793, 4794, 4795, 4796] else [4797, 4798, 4799, 4800, 4801, 4802, 4803, 4804, 4805, 4806, 4807, 4808, 4809, 4810, 4811, 4812, 4813, 4814, 4815, 4816, 4817, 4818, 4819, 4820, 4821, 4822, 4823, 4824, 4825, 4826, 4827, 4828, 4829, 4830, 4831, 4832, 4833, 4834, 4835, 4836, 4837, 4838, 4839, 4840, 4841, 4842, 4843, 4844, 4845, 4846, 4847, 4848, 4849, 4850, 4851, 4852, 4853, 4854, 4855, 4856, 4857, 4858, 4859, 4860])))))))))))))
def vectorClass (i : Fin 4861) : ℕ :=
  let j := i.val
  (if j<2430 then (if j<1215 then (if j<607 then (if j<303 then (if j<151 then (if j<75 then (if j<37 then (if j<18 then (if j<9 then (if j<4 then (if j<2 then (if j<1 then 0 else 1) else 1) else (if j<6 then (if j<5 then 2 else 1) else (if j<7 then 1 else (if j<8 then 2 else 3)))) else (if j<13 then (if j<11 then 1 else (if j<12 then 1 else 2)) else (if j<15 then 2 else (if j<16 then 3 else (if j<17 then 4 else 1))))) else (if j<27 then (if j<22 then (if j<20 then 1 else (if j<21 then 2 else 1)) else (if j<24 then (if j<23 then 1 else 2) else (if j<25 then 3 else 2))) else (if j<32 then (if j<29 then (if j<28 then 2 else 5) else (if j<30 then 3 else (if j<31 then 5 else 4))) else (if j<34 then (if j<33 then 6 else 7) else (if j<35 then 8 else (if j<36 then 9 else 10)))))) else (if j<56 then (if j<46 then (if j<41 then (if j<39 then 11 else (if j<40 then 12 else 13)) else (if j<43 then 2 else (if j<44 then 2 else 5))) else (if j<51 then (if j<48 then (if j<47 then 5 else 14) else (if j<49 then 15 else (if j<50 then 16 else 17))) else (if j<53 then (if j<52 then 18 else 19) else (if j<54 then 12 else (if j<55 then 12 else 20))))) else (if j<65 then (if j<60 then (if j<58 then (if j<57 then 21 else 22) else (if j<59 then 23 else 24)) else (if j<62 then (if j<61 then 25 else 26) else (if j<63 then 27 else (if j<64 then 28 else 29)))) else 1))) else (if j<113 then (if j<94 then (if j<84 then (if j<79 then (if j<77 then 1 else (if j<78 then 2 else 1)) else 1) else (if j<89 then 1 else (if j<91 then (if j<90 then 1 else 2) else 1))) else (if j<103 then (if j<98 then (if j<96 then (if j<95 then 2 else 1) else (if j<97 then 1 else 2)) else (if j<100 then (if j<99 then 3 else 1) else 1)) else (if j<108 then 1 else (if j<110 then 1 else (if j<111 then 1 else (if j<112 then 2 else 1)))))) else (if j<132 then (if j<122 then 1 else (if j<127 then (if j<124 then 1 else (if j<125 then 1 else (if j<126 then 2 else 1))) else 1)) else (if j<141 then (if j<136 then (if j<134 then (if j<133 then 1 else 2) else 1) else (if j<138 then (if j<137 then 2 else 3) else 1)) else (if j<146 then (if j<143 then (if j<142 then 2 else 1) else (if j<144 then 1 else (if j<145 then 2 else 3))) else (if j<148 then 1 else (if j<149 then 1 else (if j<150 then 2 else 1)))))))) else (if j<227 then (if j<189 then (if j<170 then (if j<160 then (if j<155 then (if j<153 then (if j<152 then 1 else 3) else (if j<154 then 4 else 1)) else (if j<157 then (if j<156 then 7 else 1) else (if j<158 then 9 else (if j<159 then 1 else 11)))) else (if j<165 then (if j<162 then 1 else (if j<163 then 11 else (if j<164 then 11 else 1))) else (if j<167 then (if j<166 then 2 else 1) else (if j<168 then 2 else 1)))) else (if j<179 then (if j<174 then (if j<172 then 2 else 1) else (if j<176 then (if j<175 then 1 else 2) else 2)) else (if j<184 then (if j<181 then (if j<180 then 5 else 1) else 1) else 1))) else (if j<208 then (if j<198 then 1 else (if j<203 then (if j<200 then 1 else (if j<201 then 1 else (if j<202 then 2 else 1))) else (if j<205 then 1 else (if j<206 then 2 else 1)))) else (if j<217 then (if j<212 then (if j<210 then (if j<209 then 1 else 2) else 1) else (if j<214 then (if j<213 then 2 else 3) else 1)) else (if j<222 then (if j<219 then (if j<218 then 2 else 1) else (if j<220 then 1 else (if j<221 then 2 else 3))) else (if j<224 then 1 else (if j<225 then 7 else (if j<226 then 16 else 1))))))) else (if j<265 then (if j<246 then (if j<236 then (if j<231 then (if j<229 then (if j<228 then 1 else 9) else (if j<230 then 18 else 1)) else (if j<233 then (if j<232 then 1 else 11) else (if j<234 then 12 else 1))) else (if j<241 then (if j<238 then 1 else (if j<239 then 11 else (if j<240 then 11 else 12))) else (if j<243 then (if j<242 then 12 else 1) else (if j<244 then 1 else 2)))) else (if j<255 then (if j<250 then (if j<248 then 1 else 2) else (if j<252 then 1 else (if j<253 then 1 else (if j<254 then 1 else 2)))) else (if j<260 then (if j<257 then 2 else (if j<258 then 2 else 1)) else (if j<262 then (if j<261 then 1 else 2) else 1)))) else (if j<284 then (if j<274 then (if j<269 then 2 else (if j<271 then (if j<270 then 5 else 2) else (if j<272 then 2 else (if j<273 then 2 else 5)))) else (if j<279 then (if j<276 then 1 else (if j<277 then 1 else (if j<278 then 2 else 1))) else (if j<281 then (if j<280 then 1 else 16) else (if j<282 then 22 else 1)))) else (if j<293 then (if j<288 then (if j<286 then (if j<285 then 1 else 2) else 1) else (if j<290 then (if j<289 then 18 else 24) else 1)) else (if j<298 then (if j<295 then 1 else (if j<296 then 1 else (if j<297 then 12 else 3))) else 1)))))) else (if j<455 then (if j<379 then (if j<341 then (if j<322 then (if j<312 then (if j<307 then 1 else (if j<309 then 1 else (if j<310 then 1 else 12))) else (if j<317 then (if j<314 then 3 else 1) else (if j<319 then (if j<318 then 2 else 1) else (if j<320 then 1 else (if j<321 then 2 else 3))))) else (if j<331 then (if j<326 then (if j<324 then 1 else (if j<325 then 1 else 2)) else (if j<328 then 2 else (if j<329 then 22 else (if j<330 then 26 else 1)))) else (if j<336 then 1 else (if j<338 then 2 else 1)))) else (if j<360 then (if j<350 then (if j<345 then (if j<343 then (if j<342 then 1 else 2) else (if j<344 then 2 else 24)) else (if j<347 then (if j<346 then 30 else 1) else (if j<348 then 1 else (if j<349 then 1 else 2)))) else (if j<355 then (if j<352 then 1 else (if j<353 then 2 else (if j<354 then 3 else 1))) else (if j<357 then 1 else (if j<358 then 2 else 1)))) else (if j<369 then (if j<364 then (if j<362 then (if j<361 then 3 else 4) else 1) else (if j<366 then (if j<365 then 1 else 2) else (if j<367 then 1 else (if j<368 then 1 else 2)))) else (if j<374 then (if j<371 then (if j<370 then 3 else 2) else (if j<372 then 2 else (if j<373 then 2 else 5))) else (if j<376 then 3 else (if j<377 then 26 else (if j<378 then 28 else 1))))))) else (if j<417 then (if j<398 then (if j<388 then (if j<383 then (if j<381 then 1 else (if j<382 then 2 else 1)) else (if j<385 then (if j<384 then 1 else 2) else (if j<386 then 3 else 1))) else (if j<393 then (if j<390 then (if j<389 then 1 else 2) else (if j<391 then 1 else (if j<392 then 1 else 3))) else (if j<395 then (if j<394 then 4 else 1) else (if j<396 then 1 else (if j<397 then 1 else 2))))) else (if j<407 then (if j<402 then (if j<400 then 1 else (if j<401 then 2 else 3)) else (if j<404 then 1 else (if j<405 then 1 else 2))) else (if j<412 then (if j<409 then (if j<408 then 2 else 4) else (if j<410 then 6 else 1)) else (if j<414 then (if j<413 then 1 else 2) else (if j<415 then 1 else (if j<416 then 1 else 2)))))) else (if j<436 then (if j<426 then (if j<421 then (if j<419 then (if j<418 then 3 else 1) else 1) else (if j<423 then (if j<422 then 2 else 1) else (if j<424 then 1 else (if j<425 then 3 else 4)))) else (if j<431 then (if j<428 then 2 else (if j<429 then 2 else (if j<430 then 5 else 2))) else (if j<433 then (if j<432 then 2 else 5) else (if j<434 then 14 else 3)))) else (if j<445 then (if j<440 then (if j<438 then (if j<437 then 3 else 14) else 30) else (if j<442 then (if j<441 then 28 else 29) else 1)) else 1)))) else (if j<531 then (if j<493 then (if j<474 then 1 else (if j<483 then (if j<478 then 1 else (if j<480 then 1 else (if j<481 then 1 else (if j<482 then 1 else 2)))) else 1)) else (if j<512 then 1 else (if j<521 then 1 else (if j<526 then 1 else (if j<528 then 1 else (if j<529 then 2 else 1)))))) else (if j<569 then (if j<550 then (if j<540 then 1 else (if j<545 then (if j<542 then (if j<541 then 1 else 2) else 1) else 1)) else (if j<559 then (if j<554 then (if j<552 then 1 else (if j<553 then 2 else 1)) else (if j<556 then 1 else (if j<557 then 2 else 1))) else (if j<564 then (if j<561 then (if j<560 then 2 else 3) else (if j<562 then 1 else (if j<563 then 1 else 7))) else (if j<566 then 1 else (if j<567 then 11 else 1))))) else (if j<588 then (if j<578 then (if j<573 then (if j<571 then (if j<570 then 2 else 1) else 1) else (if j<575 then (if j<574 then 2 else 1) else (if j<576 then 2 else 1))) else 1) else 1))))) else (if j<911 then (if j<759 then (if j<683 then (if j<645 then (if j<626 then 1 else (if j<635 then 1 else (if j<640 then 1 else (if j<642 then 1 else (if j<643 then 1 else (if j<644 then 2 else 1)))))) else (if j<664 then (if j<654 then 1 else (if j<659 then (if j<656 then 1 else (if j<657 then 2 else 1)) else (if j<661 then (if j<660 then 1 else 7) else (if j<662 then 1 else (if j<663 then 1 else 7))))) else (if j<673 then (if j<668 then (if j<666 then (if j<665 then 16 else 1) else 1) else (if j<670 then (if j<669 then 11 else 1) else (if j<671 then 1 else (if j<672 then 11 else 12)))) else (if j<678 then (if j<675 then 1 else (if j<676 then 1 else (if j<677 then 2 else 1))) else (if j<680 then (if j<679 then 1 else 2) else (if j<681 then 2 else 1)))))) else (if j<721 then (if j<702 then (if j<692 then (if j<687 then (if j<685 then 1 else (if j<686 then 1 else 2)) else (if j<689 then (if j<688 then 1 else 2) else (if j<690 then 1 else (if j<691 then 1 else 2)))) else (if j<697 then (if j<694 then (if j<693 then 2 else 1) else (if j<695 then 1 else 2)) else 1)) else 1) else 1)) else (if j<835 then (if j<797 then (if j<778 then (if j<768 then (if j<763 then (if j<761 then (if j<760 then 1 else 7) else (if j<762 then 16 else 1)) else (if j<765 then 1 else (if j<766 then 2 else 1))) else (if j<773 then (if j<770 then (if j<769 then 16 else 22) else 1) else 1)) else (if j<787 then (if j<782 then (if j<780 then (if j<779 then 1 else 11) else (if j<781 then 12 else 1)) else 1) else (if j<792 then (if j<789 then (if j<788 then 12 else 3) else 1) else 1))) else (if j<816 then (if j<806 then (if j<801 then (if j<799 then 2 else 1) else (if j<803 then (if j<802 then 1 else 2) else 1)) else 1) else (if j<825 then (if j<820 then (if j<818 then (if j<817 then 1 else 2) else (if j<819 then 2 else 1)) else (if j<822 then (if j<821 then 1 else 2) else (if j<823 then 2 else 1))) else (if j<830 then (if j<827 then (if j<826 then 1 else 2) else 1) else (if j<832 then (if j<831 then 2 else 1) else 1))))) else (if j<873 then (if j<854 then (if j<844 then (if j<839 then 1 else (if j<841 then 1 else (if j<842 then 1 else (if j<843 then 1 else 2)))) else 1) else (if j<863 then (if j<858 then (if j<856 then 1 else (if j<857 then 2 else 1)) else (if j<860 then (if j<859 then 1 else 16) else (if j<861 then 22 else 1))) else (if j<868 then (if j<865 then (if j<864 then 1 else 2) else (if j<866 then 1 else (if j<867 then 1 else 2))) else (if j<870 then (if j<869 then 3 else 1) else (if j<871 then 1 else (if j<872 then 1 else 2)))))) else (if j<892 then (if j<882 then (if j<877 then (if j<875 then 2 else (if j<876 then 22 else 26)) else 1) else 1) else (if j<901 then 1 else (if j<906 then (if j<903 then (if j<902 then 12 else 3) else 1) else (if j<908 then 1 else (if j<909 then 1 else (if j<910 then 2 else 3))))))))) else (if j<1063 then (if j<987 then (if j<949 then (if j<930 then (if j<920 then 1 else (if j<925 then (if j<922 then 1 else (if j<923 then 1 else (if j<924 then 2 else 1))) else 1)) else (if j<939 then (if j<934 then 1 else (if j<936 then (if j<935 then 2 else 1) else (if j<937 then 1 else (if j<938 then 1 else 2)))) else (if j<944 then (if j<941 then 1 else (if j<942 then 2 else (if j<943 then 3 else 1))) else 1))) else (if j<968 then (if j<958 then (if j<953 then 1 else (if j<955 then 1 else (if j<956 then 2 else 1))) else 1) else (if j<977 then (if j<972 then (if j<970 then (if j<969 then 1 else 2) else 1) else (if j<974 then (if j<973 then 1 else 2) else 1)) else (if j<982 then (if j<979 then (if j<978 then 2 else 1) else (if j<980 then 1 else (if j<981 then 2 else 3))) else (if j<984 then 1 else (if j<985 then 1 else 2)))))) else (if j<1025 then (if j<1006 then (if j<996 then (if j<991 then (if j<989 then (if j<988 then 2 else 22) else (if j<990 then 26 else 1)) else (if j<993 then 1 else (if j<994 then 2 else 1))) else (if j<1001 then (if j<998 then (if j<997 then 2 else 3) else 1) else (if j<1003 then (if j<1002 then 2 else 1) else (if j<1004 then 1 else (if j<1005 then 3 else 4))))) else (if j<1015 then (if j<1010 then (if j<1008 then 1 else (if j<1009 then 1 else 2)) else (if j<1012 then 1 else (if j<1013 then 2 else (if j<1014 then 3 else 2)))) else (if j<1020 then (if j<1017 then 2 else (if j<1018 then 5 else 3)) else (if j<1022 then (if j<1021 then 26 else 28) else 1)))) else (if j<1044 then (if j<1034 then 1 else (if j<1039 then (if j<1036 then (if j<1035 then 2 else 1) else 1) else 1)) else (if j<1053 then (if j<1048 then (if j<1046 then (if j<1045 then 1 else 2) else 1) else (if j<1050 then (if j<1049 then 1 else 2) else (if j<1051 then 1 else (if j<1052 then 1 else 2)))) else (if j<1058 then (if j<1055 then (if j<1054 then 3 else 1) else 1) else 1))))) else (if j<1139 then (if j<1101 then (if j<1082 then (if j<1072 then (if j<1067 then (if j<1065 then 1 else (if j<1066 then 1 else 2)) else 1) else (if j<1077 then 1 else (if j<1079 then 1 else (if j<1080 then 2 else 1)))) else (if j<1091 then (if j<1086 then (if j<1084 then (if j<1083 then 2 else 3) else 1) else (if j<1088 then (if j<1087 then 1 else 2) else (if j<1089 then 1 else (if j<1090 then 1 else 2)))) else (if j<1096 then (if j<1093 then (if j<1092 then 3 else 1) else (if j<1094 then 1 else (if j<1095 then 1 else 2))) else (if j<1098 then 1 else (if j<1099 then 3 else (if j<1100 then 4 else 1)))))) else (if j<1120 then (if j<1110 then 1 else (if j<1115 then (if j<1112 then 1 else (if j<1113 then 2 else 1)) else 1)) else (if j<1129 then (if j<1124 then (if j<1122 then 1 else (if j<1123 then 1 else 2)) else (if j<1126 then 1 else (if j<1127 then 1 else (if j<1128 then 2 else 1)))) else (if j<1134 then (if j<1131 then (if j<1130 then 1 else 2) else (if j<1132 then 3 else 1)) else 1)))) else (if j<1177 then (if j<1158 then (if j<1148 then 1 else (if j<1153 then 1 else (if j<1155 then (if j<1154 then 2 else 1) else (if j<1156 then 1 else (if j<1157 then 1 else 2))))) else (if j<1167 then (if j<1162 then (if j<1160 then 1 else (if j<1161 then 1 else 2)) else (if j<1164 then 1 else (if j<1165 then 1 else (if j<1166 then 2 else 1)))) else (if j<1172 then (if j<1169 then 1 else (if j<1170 then 2 else 1)) else (if j<1174 then 1 else (if j<1175 then 1 else (if j<1176 then 1 else 2)))))) else (if j<1196 then (if j<1186 then (if j<1181 then (if j<1179 then (if j<1178 then 2 else 1) else 1) else (if j<1183 then 1 else (if j<1184 then 1 else (if j<1185 then 2 else 3)))) else (if j<1191 then 1 else (if j<1193 then (if j<1192 then 1 else 2) else (if j<1194 then 3 else 1)))) else (if j<1205 then (if j<1200 then (if j<1198 then (if j<1197 then 1 else 2) else 1) else (if j<1202 then (if j<1201 then 2 else 3) else 1)) else (if j<1210 then (if j<1207 then (if j<1206 then 2 else 1) else (if j<1208 then 1 else (if j<1209 then 3 else 4))) else (if j<1212 then 1 else (if j<1213 then 1 else (if j<1214 then 2 else 1))))))))))) else (if j<1822 then (if j<1518 then (if j<1366 then (if j<1290 then (if j<1252 then (if j<1233 then (if j<1224 then (if j<1219 then (if j<1217 then (if j<1216 then 1 else 2) else (if j<1218 then 3 else 2)) else (if j<1221 then 2 else (if j<1222 then 5 else 3))) else (if j<1228 then (if j<1226 then (if j<1225 then 26 else 28) else 1) else (if j<1230 then (if j<1229 then 1 else 2) else (if j<1231 then 1 else (if j<1232 then 1 else 2))))) else (if j<1242 then (if j<1237 then (if j<1235 then (if j<1234 then 3 else 1) else 1) else (if j<1239 then (if j<1238 then 2 else 1) else (if j<1240 then 1 else (if j<1241 then 3 else 4)))) else (if j<1247 then (if j<1244 then 1 else (if j<1245 then 1 else (if j<1246 then 2 else 1))) else (if j<1249 then (if j<1248 then 1 else 2) else (if j<1250 then 3 else 1))))) else (if j<1271 then (if j<1261 then (if j<1256 then (if j<1254 then (if j<1253 then 1 else 2) else 2) else (if j<1258 then (if j<1257 then 4 else 6) else 1)) else (if j<1266 then (if j<1263 then (if j<1262 then 2 else 1) else (if j<1264 then 1 else (if j<1265 then 2 else 3))) else (if j<1268 then 1 else (if j<1269 then 1 else (if j<1270 then 2 else 1))))) else (if j<1280 then (if j<1275 then (if j<1273 then (if j<1272 then 1 else 3) else (if j<1274 then 4 else 2)) else (if j<1277 then 2 else (if j<1278 then 5 else 2))) else (if j<1285 then (if j<1282 then (if j<1281 then 5 else 14) else 3) else (if j<1287 then (if j<1286 then 14 else 30) else (if j<1288 then 30 else (if j<1289 then 28 else 29))))))) else 1) else (if j<1442 then (if j<1404 then 1 else (if j<1423 then (if j<1413 then 1 else (if j<1418 then (if j<1415 then 1 else (if j<1416 then 1 else (if j<1417 then 1 else 2))) else (if j<1420 then 1 else (if j<1421 then 1 else (if j<1422 then 7 else 1))))) else (if j<1432 then (if j<1427 then (if j<1425 then 1 else (if j<1426 then 2 else 1)) else 1) else 1))) else 1)) else (if j<1670 then (if j<1594 then (if j<1556 then (if j<1537 then (if j<1527 then (if j<1522 then 1 else (if j<1524 then 1 else (if j<1525 then 1 else (if j<1526 then 7 else 1)))) else (if j<1532 then (if j<1529 then 1 else (if j<1530 then 7 else 1)) else (if j<1534 then (if j<1533 then 7 else 16) else 1))) else (if j<1546 then (if j<1541 then (if j<1539 then (if j<1538 then 1 else 2) else 1) else (if j<1543 then (if j<1542 then 1 else 2) else (if j<1544 then 1 else (if j<1545 then 1 else 2)))) else (if j<1551 then (if j<1548 then (if j<1547 then 2 else 1) else 1) else 1))) else 1) else (if j<1632 then 1 else (if j<1651 then (if j<1641 then 1 else (if j<1646 then (if j<1643 then 1 else (if j<1644 then 1 else (if j<1645 then 7 else 1))) else (if j<1648 then (if j<1647 then 1 else 7) else (if j<1649 then 16 else 1)))) else (if j<1660 then (if j<1655 then 1 else (if j<1657 then 1 else (if j<1658 then 1 else (if j<1659 then 7 else 16)))) else (if j<1665 then (if j<1662 then 1 else (if j<1663 then 1 else (if j<1664 then 2 else 1))) else (if j<1667 then (if j<1666 then 1 else 16) else (if j<1668 then 22 else 1))))))) else (if j<1746 then (if j<1708 then (if j<1689 then (if j<1679 then (if j<1674 then 1 else (if j<1676 then 1 else (if j<1677 then 1 else (if j<1678 then 1 else 2)))) else (if j<1684 then (if j<1681 then 1 else (if j<1682 then 2 else (if j<1683 then 2 else 1))) else 1)) else (if j<1698 then (if j<1693 then (if j<1691 then 1 else 2) else (if j<1695 then 1 else (if j<1696 then 1 else (if j<1697 then 2 else 1)))) else 1)) else 1) else (if j<1784 then (if j<1765 then 1 else (if j<1774 then 1 else (if j<1779 then 1 else (if j<1781 then (if j<1780 then 1 else 7) else (if j<1782 then 16 else 1))))) else (if j<1803 then (if j<1793 then (if j<1788 then (if j<1786 then (if j<1785 then 1 else 2) else 1) else (if j<1790 then (if j<1789 then 16 else 22) else 1)) else (if j<1798 then 1 else (if j<1800 then 1 else (if j<1801 then 1 else (if j<1802 then 1 else 2))))) else (if j<1812 then 1 else (if j<1817 then (if j<1814 then 1 else (if j<1815 then 1 else (if j<1816 then 2 else 1))) else (if j<1819 then (if j<1818 then 1 else 16) else (if j<1820 then 22 else 1))))))))) else (if j<2126 then (if j<1974 then (if j<1898 then (if j<1860 then (if j<1841 then (if j<1831 then (if j<1826 then (if j<1824 then (if j<1823 then 1 else 2) else 1) else (if j<1828 then (if j<1827 then 2 else 3) else 1)) else (if j<1836 then (if j<1833 then 2 else (if j<1834 then 2 else (if j<1835 then 22 else 26))) else 1)) else 1) else (if j<1879 then (if j<1869 then (if j<1864 then (if j<1862 then 1 else 2) else (if j<1866 then 1 else (if j<1867 then 1 else (if j<1868 then 2 else 1)))) else 1) else (if j<1888 then (if j<1883 then (if j<1881 then (if j<1880 then 2 else 1) else 1) else 1) else 1))) else (if j<1936 then (if j<1917 then 1 else (if j<1926 then (if j<1921 then (if j<1919 then (if j<1918 then 1 else 2) else 1) else 1) else 1)) else (if j<1955 then 1 else (if j<1964 then 1 else (if j<1969 then (if j<1966 then (if j<1965 then 1 else 2) else 1) else 1))))) else (if j<2050 then (if j<2012 then (if j<1993 then (if j<1983 then (if j<1978 then 1 else (if j<1980 then (if j<1979 then 2 else 1) else (if j<1981 then 1 else (if j<1982 then 16 else 22)))) else (if j<1988 then (if j<1985 then 1 else (if j<1986 then 1 else (if j<1987 then 2 else 1))) else (if j<1990 then (if j<1989 then 1 else 2) else (if j<1991 then 3 else 1)))) else (if j<2002 then (if j<1997 then (if j<1995 then (if j<1994 then 1 else 2) else 2) else (if j<1999 then (if j<1998 then 22 else 26) else 1)) else (if j<2007 then 1 else (if j<2009 then 1 else (if j<2010 then 1 else (if j<2011 then 1 else 2)))))) else (if j<2031 then (if j<2021 then 1 else (if j<2026 then (if j<2023 then (if j<2022 then 1 else 2) else 1) else (if j<2028 then (if j<2027 then 2 else 1) else (if j<2029 then 1 else (if j<2030 then 2 else 3))))) else (if j<2040 then 1 else (if j<2045 then (if j<2042 then 1 else (if j<2043 then 1 else (if j<2044 then 2 else 1))) else 1)))) else (if j<2088 then (if j<2069 then (if j<2059 then (if j<2054 then 1 else (if j<2056 then 1 else (if j<2057 then 1 else (if j<2058 then 2 else 1)))) else (if j<2064 then (if j<2061 then 1 else (if j<2062 then 2 else 1)) else (if j<2066 then (if j<2065 then 1 else 2) else (if j<2067 then 1 else (if j<2068 then 1 else 2))))) else (if j<2078 then (if j<2073 then (if j<2071 then (if j<2070 then 3 else 1) else 1) else (if j<2075 then 2 else (if j<2076 then 2 else (if j<2077 then 22 else 26)))) else (if j<2083 then (if j<2080 then 1 else (if j<2081 then 1 else (if j<2082 then 2 else 1))) else (if j<2085 then (if j<2084 then 1 else 2) else (if j<2086 then 3 else 1))))) else (if j<2107 then (if j<2097 then (if j<2092 then (if j<2090 then (if j<2089 then 1 else 2) else 1) else (if j<2094 then (if j<2093 then 3 else 4) else 1)) else (if j<2102 then (if j<2099 then (if j<2098 then 2 else 1) else (if j<2100 then 1 else (if j<2101 then 2 else 3))) else (if j<2104 then 2 else (if j<2105 then 2 else (if j<2106 then 5 else 3))))) else (if j<2116 then (if j<2111 then (if j<2109 then (if j<2108 then 3 else 26) else (if j<2110 then 28 else 1)) else 1) else 1))))) else (if j<2278 then (if j<2202 then (if j<2164 then (if j<2145 then 1 else (if j<2154 then (if j<2149 then (if j<2147 then 1 else (if j<2148 then 1 else 2)) else 1) else 1)) else (if j<2183 then 1 else (if j<2192 then (if j<2187 then (if j<2185 then (if j<2184 then 1 else 2) else 1) else 1) else (if j<2197 then 1 else (if j<2199 then (if j<2198 then 2 else 1) else 1))))) else (if j<2240 then (if j<2221 then (if j<2211 then (if j<2206 then 1 else (if j<2208 then 1 else (if j<2209 then 2 else 1))) else (if j<2216 then (if j<2213 then (if j<2212 then 1 else 2) else (if j<2214 then 1 else (if j<2215 then 1 else 2))) else (if j<2218 then (if j<2217 then 3 else 1) else 1))) else 1) else (if j<2259 then (if j<2249 then 1 else (if j<2254 then 1 else (if j<2256 then (if j<2255 then 1 else 2) else 1))) else 1))) else (if j<2354 then (if j<2316 then 1 else (if j<2335 then (if j<2325 then (if j<2320 then 1 else (if j<2322 then (if j<2321 then 2 else 1) else 1)) else (if j<2330 then 1 else (if j<2332 then 1 else (if j<2333 then 2 else 1)))) else (if j<2344 then 1 else (if j<2349 then (if j<2346 then (if j<2345 then 1 else 2) else 1) else 1)))) else (if j<2392 then (if j<2373 then (if j<2363 then (if j<2358 then (if j<2356 then 1 else (if j<2357 then 2 else 1)) else (if j<2360 then 1 else (if j<2361 then 2 else 1))) else (if j<2368 then (if j<2365 then (if j<2364 then 2 else 3) else 1) else 1)) else (if j<2382 then (if j<2377 then 1 else (if j<2379 then (if j<2378 then 2 else 1) else 1)) else (if j<2387 then 1 else (if j<2389 then 1 else (if j<2390 then 1 else (if j<2391 then 1 else 2)))))) else (if j<2411 then (if j<2401 then (if j<2396 then (if j<2394 then 1 else (if j<2395 then 1 else 2)) else (if j<2398 then 1 else (if j<2399 then 1 else (if j<2400 then 2 else 1)))) else (if j<2406 then (if j<2403 then (if j<2402 then 1 else 2) else (if j<2404 then 3 else 1)) else (if j<2408 then (if j<2407 then 1 else 2) else (if j<2409 then 2 else (if j<2410 then 2 else 22))))) else (if j<2420 then (if j<2415 then (if j<2413 then (if j<2412 then 26 else 1) else 1) else (if j<2417 then (if j<2416 then 2 else 1) else (if j<2418 then 1 else (if j<2419 then 2 else 3)))) else (if j<2425 then (if j<2422 then 1 else (if j<2423 then 1 else (if j<2424 then 2 else 1))) else (if j<2427 then (if j<2426 then 1 else 3) else (if j<2428 then 4 else 1))))))))))) else (if j<3645 then (if j<3037 then (if j<2733 then (if j<2581 then (if j<2505 then (if j<2467 then (if j<2448 then (if j<2439 then (if j<2434 then (if j<2432 then (if j<2431 then 1 else 2) else 1) else (if j<2436 then (if j<2435 then 2 else 3) else 2)) else (if j<2443 then (if j<2441 then (if j<2440 then 5 else 3) else (if j<2442 then 3 else 26)) else (if j<2445 then (if j<2444 then 28 else 1) else 1))) else (if j<2457 then (if j<2452 then 1 else (if j<2454 then 1 else (if j<2455 then 1 else (if j<2456 then 1 else 2)))) else 1)) else (if j<2486 then (if j<2476 then (if j<2471 then (if j<2469 then (if j<2468 then 2 else 1) else 1) else (if j<2473 then (if j<2472 then 2 else 1) else (if j<2474 then 1 else (if j<2475 then 2 else 3)))) else 1) else (if j<2495 then (if j<2490 then (if j<2488 then 1 else (if j<2489 then 2 else 1)) else 1) else (if j<2500 then 1 else (if j<2502 then (if j<2501 then 1 else 2) else (if j<2503 then 1 else (if j<2504 then 1 else 2))))))) else (if j<2543 then (if j<2524 then (if j<2514 then (if j<2509 then (if j<2507 then (if j<2506 then 3 else 1) else 1) else (if j<2511 then (if j<2510 then 2 else 1) else (if j<2512 then 1 else (if j<2513 then 2 else 3)))) else (if j<2519 then (if j<2516 then 1 else (if j<2517 then 1 else (if j<2518 then 2 else 1))) else (if j<2521 then (if j<2520 then 1 else 3) else (if j<2522 then 4 else 1)))) else (if j<2533 then 1 else (if j<2538 then (if j<2535 then (if j<2534 then 1 else 2) else 1) else 1))) else (if j<2562 then (if j<2552 then (if j<2547 then (if j<2545 then 1 else (if j<2546 then 2 else 1)) else (if j<2549 then 1 else (if j<2550 then 2 else 1))) else (if j<2557 then (if j<2554 then (if j<2553 then 2 else 3) else 1) else 1)) else (if j<2571 then 1 else (if j<2576 then (if j<2573 then 1 else (if j<2574 then 1 else (if j<2575 then 1 else 2))) else (if j<2578 then 1 else (if j<2579 then 1 else (if j<2580 then 2 else 1)))))))) else (if j<2657 then (if j<2619 then (if j<2600 then (if j<2590 then (if j<2585 then (if j<2583 then 1 else (if j<2584 then 2 else 1)) else (if j<2587 then 1 else (if j<2588 then 2 else 1))) else (if j<2595 then (if j<2592 then (if j<2591 then 1 else 2) else 1) else (if j<2597 then 1 else (if j<2598 then 1 else 2)))) else (if j<2609 then (if j<2604 then 1 else (if j<2606 then 1 else (if j<2607 then 2 else (if j<2608 then 3 else 1)))) else (if j<2614 then 1 else (if j<2616 then (if j<2615 then 2 else 3) else 1)))) else (if j<2638 then (if j<2628 then (if j<2623 then (if j<2621 then (if j<2620 then 2 else 1) else (if j<2622 then 1 else 2)) else (if j<2625 then (if j<2624 then 3 else 1) else (if j<2626 then 1 else (if j<2627 then 1 else 2)))) else (if j<2633 then (if j<2630 then 1 else (if j<2631 then 3 else (if j<2632 then 4 else 1))) else (if j<2635 then 1 else (if j<2636 then 2 else 1)))) else (if j<2647 then (if j<2642 then (if j<2640 then (if j<2639 then 2 else 3) else 2) else (if j<2644 then (if j<2643 then 2 else 5) else (if j<2645 then 3 else (if j<2646 then 3 else 26)))) else (if j<2652 then (if j<2649 then (if j<2648 then 28 else 1) else (if j<2650 then 1 else (if j<2651 then 1 else 2))) else (if j<2654 then 1 else (if j<2655 then 2 else (if j<2656 then 3 else 1))))))) else (if j<2695 then (if j<2676 then (if j<2666 then (if j<2661 then (if j<2659 then 1 else (if j<2660 then 2 else 1)) else (if j<2663 then (if j<2662 then 1 else 3) else (if j<2664 then 4 else 1))) else (if j<2671 then (if j<2668 then (if j<2667 then 1 else 2) else (if j<2669 then 1 else (if j<2670 then 1 else 2))) else (if j<2673 then (if j<2672 then 3 else 1) else (if j<2674 then 1 else (if j<2675 then 1 else 2))))) else (if j<2685 then (if j<2680 then (if j<2678 then 2 else (if j<2679 then 4 else 6)) else (if j<2682 then 1 else (if j<2683 then 1 else (if j<2684 then 2 else 1)))) else (if j<2690 then (if j<2687 then (if j<2686 then 1 else 2) else (if j<2688 then 3 else 1)) else (if j<2692 then (if j<2691 then 1 else 2) else (if j<2693 then 1 else (if j<2694 then 1 else 3)))))) else (if j<2714 then (if j<2704 then (if j<2699 then (if j<2697 then (if j<2696 then 4 else 2) else 2) else (if j<2701 then (if j<2700 then 5 else 2) else (if j<2702 then 2 else (if j<2703 then 5 else 14)))) else (if j<2709 then (if j<2706 then 3 else (if j<2707 then 3 else (if j<2708 then 14 else 30))) else (if j<2711 then (if j<2710 then 30 else 28) else (if j<2712 then 29 else 1)))) else 1)))) else (if j<2885 then (if j<2809 then 1 else (if j<2847 then (if j<2828 then 1 else (if j<2837 then 1 else (if j<2842 then 1 else (if j<2844 then 1 else (if j<2845 then 1 else (if j<2846 then 7 else 1)))))) else 1)) else (if j<2961 then (if j<2923 then 1 else (if j<2942 then 1 else (if j<2951 then 1 else (if j<2956 then (if j<2953 then (if j<2952 then 7 else 1) else 1) else (if j<2958 then (if j<2957 then 7 else 1) else (if j<2959 then 1 else (if j<2960 then 1 else 7))))))) else (if j<2999 then (if j<2980 then (if j<2970 then (if j<2965 then (if j<2963 then 1 else (if j<2964 then 7 else 16)) else 1) else 1) else 1) else 1)))) else (if j<3341 then (if j<3189 then (if j<3113 then (if j<3075 then 1 else (if j<3094 then (if j<3084 then (if j<3079 then 1 else (if j<3081 then (if j<3080 then 1 else 7) else 1)) else (if j<3089 then (if j<3086 then (if j<3085 then 7 else 1) else (if j<3087 then 1 else (if j<3088 then 7 else 16))) else 1)) else (if j<3103 then (if j<3098 then 1 else (if j<3100 then (if j<3099 then 1 else 7) else (if j<3101 then 1 else (if j<3102 then 1 else 7)))) else (if j<3108 then (if j<3105 then (if j<3104 then 16 else 1) else 1) else 1)))) else (if j<3151 then (if j<3132 then (if j<3122 then (if j<3117 then (if j<3115 then (if j<3114 then 7 else 16) else 1) else (if j<3119 then (if j<3118 then 1 else 2) else (if j<3120 then 1 else (if j<3121 then 1 else 16)))) else (if j<3127 then (if j<3124 then (if j<3123 then 22 else 1) else 1) else 1)) else 1) else 1)) else (if j<3265 then (if j<3227 then 1 else (if j<3246 then (if j<3236 then 1 else (if j<3241 then 1 else (if j<3243 then (if j<3242 then 1 else 7) else (if j<3244 then 1 else (if j<3245 then 1 else 7))))) else (if j<3255 then (if j<3250 then (if j<3248 then (if j<3247 then 16 else 1) else 1) else 1) else (if j<3260 then (if j<3257 then (if j<3256 then 1 else 7) else (if j<3258 then 16 else 1)) else (if j<3262 then (if j<3261 then 1 else 2) else (if j<3263 then 1 else (if j<3264 then 1 else 16))))))) else (if j<3303 then (if j<3284 then (if j<3274 then (if j<3269 then (if j<3267 then (if j<3266 then 22 else 1) else 1) else 1) else 1) else (if j<3293 then 1 else (if j<3298 then 1 else (if j<3300 then (if j<3299 then 7 else 16) else 1)))) else (if j<3322 then (if j<3312 then (if j<3307 then (if j<3305 then (if j<3304 then 2 else 1) else (if j<3306 then 1 else 16)) else (if j<3309 then (if j<3308 then 22 else 1) else 1)) else (if j<3317 then 1 else (if j<3319 then 1 else (if j<3320 then 1 else (if j<3321 then 2 else 1))))) else (if j<3331 then 1 else (if j<3336 then (if j<3333 then 1 else (if j<3334 then 2 else 1)) else (if j<3338 then (if j<3337 then 16 else 22) else 1))))))) else (if j<3493 then (if j<3417 then (if j<3379 then (if j<3360 then (if j<3350 then (if j<3345 then (if j<3343 then (if j<3342 then 2 else 1) else (if j<3344 then 1 else 2)) else (if j<3347 then (if j<3346 then 3 else 1) else (if j<3348 then 1 else (if j<3349 then 1 else 2)))) else (if j<3355 then (if j<3352 then 2 else (if j<3353 then 22 else (if j<3354 then 26 else 1))) else 1)) else 1) else 1) else 1) else (if j<3569 then (if j<3531 then (if j<3512 then (if j<3502 then 1 else (if j<3507 then 1 else (if j<3509 then (if j<3508 then 1 else 7) else (if j<3510 then 16 else 1)))) else (if j<3521 then (if j<3516 then (if j<3514 then (if j<3513 then 1 else 2) else 1) else (if j<3518 then (if j<3517 then 16 else 22) else 1)) else (if j<3526 then 1 else (if j<3528 then 1 else (if j<3529 then 1 else (if j<3530 then 1 else 2)))))) else (if j<3550 then (if j<3540 then 1 else (if j<3545 then (if j<3542 then 1 else (if j<3543 then 1 else (if j<3544 then 2 else 1))) else (if j<3547 then (if j<3546 then 1 else 16) else (if j<3548 then 22 else 1)))) else (if j<3559 then (if j<3554 then (if j<3552 then (if j<3551 then 1 else 2) else 1) else (if j<3556 then (if j<3555 then 2 else 3) else 1)) else (if j<3564 then (if j<3561 then 2 else (if j<3562 then 2 else (if j<3563 then 22 else 26))) else 1)))) else (if j<3607 then (if j<3588 then 1 else (if j<3597 then 1 else (if j<3602 then 1 else (if j<3604 then (if j<3603 then 2 else 1) else 1)))) else 1))))) else (if j<4253 then (if j<3949 then (if j<3797 then (if j<3721 then (if j<3683 then (if j<3664 then (if j<3654 then (if j<3649 then 1 else (if j<3651 then (if j<3650 then 2 else 1) else 1)) else (if j<3659 then 1 else (if j<3661 then 1 else (if j<3662 then 1 else (if j<3663 then 2 else 1))))) else (if j<3673 then (if j<3668 then (if j<3666 then (if j<3665 then 1 else 16) else (if j<3667 then 22 else 1)) else (if j<3670 then 1 else (if j<3671 then 2 else 1))) else (if j<3678 then (if j<3675 then (if j<3674 then 2 else 3) else 1) else (if j<3680 then 2 else (if j<3681 then 2 else (if j<3682 then 22 else 26)))))) else (if j<3702 then (if j<3692 then 1 else (if j<3697 then (if j<3694 then 1 else (if j<3695 then 1 else (if j<3696 then 2 else 1))) else 1)) else (if j<3711 then (if j<3706 then 1 else (if j<3708 then (if j<3707 then 2 else 1) else (if j<3709 then 1 else (if j<3710 then 1 else 2)))) else (if j<3716 then (if j<3713 then 1 else (if j<3714 then 2 else (if j<3715 then 3 else 1))) else 1)))) else (if j<3759 then (if j<3740 then (if j<3730 then (if j<3725 then 1 else (if j<3727 then 1 else (if j<3728 then 2 else 1))) else 1) else (if j<3749 then (if j<3744 then (if j<3742 then (if j<3741 then 1 else 2) else 1) else (if j<3746 then (if j<3745 then 1 else 2) else 1)) else (if j<3754 then (if j<3751 then (if j<3750 then 2 else 1) else (if j<3752 then 1 else (if j<3753 then 2 else 3))) else (if j<3756 then 1 else (if j<3757 then 1 else 2))))) else (if j<3778 then (if j<3768 then (if j<3763 then (if j<3761 then (if j<3760 then 2 else 22) else (if j<3762 then 26 else 1)) else (if j<3765 then 1 else (if j<3766 then 2 else 1))) else (if j<3773 then (if j<3770 then (if j<3769 then 2 else 3) else 1) else (if j<3775 then (if j<3774 then 2 else 1) else (if j<3776 then 1 else (if j<3777 then 3 else 4))))) else (if j<3787 then (if j<3782 then (if j<3780 then 1 else (if j<3781 then 1 else 2)) else (if j<3784 then 1 else (if j<3785 then 2 else (if j<3786 then 3 else 2)))) else (if j<3792 then (if j<3789 then 2 else (if j<3790 then 5 else 3)) else (if j<3794 then (if j<3793 then 26 else 28) else 1)))))) else (if j<3873 then 1 else (if j<3911 then (if j<3892 then 1 else (if j<3901 then 1 else (if j<3906 then 1 else (if j<3908 then 1 else (if j<3909 then 1 else (if j<3910 then 2 else 1)))))) else 1))) else (if j<4101 then (if j<4025 then 1 else (if j<4063 then 1 else (if j<4082 then (if j<4072 then (if j<4067 then 1 else (if j<4069 then (if j<4068 then 2 else 1) else 1)) else 1) else 1))) else (if j<4177 then (if j<4139 then (if j<4120 then (if j<4110 then 1 else (if j<4115 then (if j<4112 then 1 else (if j<4113 then 1 else (if j<4114 then 1 else 2))) else 1)) else (if j<4129 then (if j<4124 then 1 else (if j<4126 then 1 else (if j<4127 then 1 else (if j<4128 then 2 else 1)))) else (if j<4134 then (if j<4131 then (if j<4130 then 1 else 16) else (if j<4132 then 22 else 1)) else (if j<4136 then (if j<4135 then 1 else 2) else (if j<4137 then 1 else (if j<4138 then 1 else 2)))))) else (if j<4158 then (if j<4148 then (if j<4143 then (if j<4141 then (if j<4140 then 3 else 1) else 1) else (if j<4145 then 2 else (if j<4146 then 2 else (if j<4147 then 22 else 26)))) else 1) else (if j<4167 then (if j<4162 then (if j<4160 then 1 else (if j<4161 then 2 else 1)) else 1) else (if j<4172 then (if j<4169 then 1 else (if j<4170 then 1 else (if j<4171 then 1 else 2))) else (if j<4174 then 1 else (if j<4175 then 1 else (if j<4176 then 2 else 1))))))) else (if j<4215 then (if j<4196 then (if j<4186 then (if j<4181 then (if j<4179 then (if j<4178 then 1 else 2) else (if j<4180 then 3 else 1)) else 1) else (if j<4191 then 1 else (if j<4193 then (if j<4192 then 1 else 2) else 1))) else (if j<4205 then 1 else (if j<4210 then (if j<4207 then (if j<4206 then 1 else 2) else 1) else (if j<4212 then (if j<4211 then 2 else 1) else (if j<4213 then 1 else (if j<4214 then 1 else 2)))))) else (if j<4234 then (if j<4224 then (if j<4219 then (if j<4217 then 1 else (if j<4218 then 2 else 3)) else (if j<4221 then 1 else (if j<4222 then 1 else 2))) else (if j<4229 then (if j<4226 then (if j<4225 then 2 else 22) else (if j<4227 then 26 else 1)) else (if j<4231 then (if j<4230 then 1 else 2) else (if j<4232 then 1 else (if j<4233 then 1 else 2))))) else (if j<4243 then (if j<4238 then (if j<4236 then (if j<4235 then 3 else 1) else 1) else (if j<4240 then (if j<4239 then 2 else 1) else (if j<4241 then 1 else (if j<4242 then 3 else 4)))) else (if j<4248 then (if j<4245 then 1 else (if j<4246 then 1 else (if j<4247 then 2 else 1))) else (if j<4250 then (if j<4249 then 1 else 2) else (if j<4251 then 3 else 2))))))))) else (if j<4557 then (if j<4405 then (if j<4329 then (if j<4291 then (if j<4272 then (if j<4262 then (if j<4257 then (if j<4255 then (if j<4254 then 2 else 5) else 3) else (if j<4259 then (if j<4258 then 26 else 28) else 1)) else 1) else 1) else (if j<4310 then (if j<4300 then (if j<4295 then 1 else (if j<4297 then 1 else (if j<4298 then 2 else 1))) else 1) else 1)) else (if j<4367 then (if j<4348 then (if j<4338 then (if j<4333 then 1 else (if j<4335 then (if j<4334 then 2 else 1) else 1)) else (if j<4343 then 1 else (if j<4345 then 1 else (if j<4346 then 1 else (if j<4347 then 2 else 1))))) else (if j<4357 then 1 else (if j<4362 then (if j<4359 then (if j<4358 then 2 else 1) else (if j<4360 then 1 else (if j<4361 then 1 else 2))) else (if j<4364 then 1 else (if j<4365 then 2 else (if j<4366 then 3 else 1)))))) else (if j<4386 then 1 else (if j<4395 then 1 else (if j<4400 then 1 else (if j<4402 then 1 else (if j<4403 then 1 else (if j<4404 then 1 else 2)))))))) else (if j<4481 then (if j<4443 then 1 else (if j<4462 then 1 else (if j<4471 then (if j<4466 then 1 else (if j<4468 then 1 else (if j<4469 then 1 else (if j<4470 then 2 else 1)))) else 1))) else (if j<4519 then (if j<4500 then (if j<4490 then (if j<4485 then (if j<4483 then (if j<4482 then 2 else 1) else 1) else 1) else (if j<4495 then (if j<4492 then 1 else (if j<4493 then 1 else (if j<4494 then 1 else 2))) else 1)) else (if j<4509 then (if j<4504 then 1 else (if j<4506 then (if j<4505 then 1 else 2) else 1)) else (if j<4514 then (if j<4511 then (if j<4510 then 2 else 1) else (if j<4512 then 1 else (if j<4513 then 2 else 3))) else 1))) else (if j<4538 then (if j<4528 then (if j<4523 then 1 else (if j<4525 then 1 else (if j<4526 then 1 else (if j<4527 then 2 else 1)))) else 1) else (if j<4547 then (if j<4542 then (if j<4540 then 1 else (if j<4541 then 2 else 1)) else (if j<4544 then 1 else (if j<4545 then 2 else 1))) else (if j<4552 then (if j<4549 then (if j<4548 then 1 else 2) else (if j<4550 then 1 else (if j<4551 then 1 else 2))) else (if j<4554 then (if j<4553 then 3 else 1) else (if j<4555 then 1 else (if j<4556 then 1 else 2))))))))) else (if j<4709 then (if j<4633 then (if j<4595 then (if j<4576 then (if j<4566 then (if j<4561 then (if j<4559 then 2 else (if j<4560 then 22 else 26)) else (if j<4563 then 1 else (if j<4564 then 1 else (if j<4565 then 2 else 1)))) else (if j<4571 then (if j<4568 then (if j<4567 then 1 else 2) else (if j<4569 then 3 else 1)) else (if j<4573 then (if j<4572 then 1 else 2) else (if j<4574 then 1 else (if j<4575 then 1 else 3))))) else (if j<4585 then (if j<4580 then (if j<4578 then (if j<4577 then 4 else 1) else 1) else (if j<4582 then (if j<4581 then 2 else 1) else (if j<4583 then 1 else (if j<4584 then 2 else 3)))) else (if j<4590 then (if j<4587 then 2 else (if j<4588 then 2 else (if j<4589 then 5 else 3))) else (if j<4592 then (if j<4591 then 3 else 26) else (if j<4593 then 28 else 1))))) else (if j<4614 then (if j<4604 then 1 else (if j<4609 then (if j<4606 then (if j<4605 then 1 else 2) else 1) else 1)) else (if j<4623 then (if j<4618 then (if j<4616 then 1 else (if j<4617 then 2 else 1)) else (if j<4620 then 1 else (if j<4621 then 2 else 1))) else (if j<4628 then (if j<4625 then (if j<4624 then 2 else 3) else 1) else 1)))) else (if j<4671 then (if j<4652 then (if j<4642 then (if j<4637 then 1 else (if j<4639 then (if j<4638 then 2 else 1) else 1)) else (if j<4647 then 1 else (if j<4649 then 1 else (if j<4650 then 1 else (if j<4651 then 2 else 1))))) else (if j<4661 then (if j<4656 then (if j<4654 then (if j<4653 then 1 else 2) else (if j<4655 then 3 else 1)) else (if j<4658 then 1 else (if j<4659 then 2 else 1))) else (if j<4666 then (if j<4663 then (if j<4662 then 2 else 3) else 1) else (if j<4668 then (if j<4667 then 2 else 1) else (if j<4669 then 1 else (if j<4670 then 3 else 4)))))) else (if j<4690 then (if j<4680 then 1 else (if j<4685 then (if j<4682 then 1 else (if j<4683 then 1 else (if j<4684 then 2 else 1))) else 1)) else (if j<4699 then (if j<4694 then 1 else (if j<4696 then (if j<4695 then 2 else 1) else (if j<4697 then 1 else (if j<4698 then 1 else 2)))) else (if j<4704 then (if j<4701 then 1 else (if j<4702 then 2 else (if j<4703 then 3 else 1))) else 1))))) else (if j<4785 then (if j<4747 then (if j<4728 then (if j<4718 then 1 else (if j<4723 then 1 else (if j<4725 then (if j<4724 then 1 else 2) else 1))) else (if j<4737 then (if j<4732 then (if j<4730 then (if j<4729 then 2 else 1) else 1) else (if j<4734 then (if j<4733 then 2 else 1) else (if j<4735 then 1 else (if j<4736 then 1 else 2)))) else (if j<4742 then (if j<4739 then 1 else (if j<4740 then 1 else (if j<4741 then 2 else 1))) else 1))) else (if j<4766 then (if j<4756 then (if j<4751 then (if j<4749 then 2 else 1) else (if j<4753 then 1 else (if j<4754 then 1 else (if j<4755 then 1 else 2)))) else (if j<4761 then (if j<4758 then (if j<4757 then 3 else 1) else 1) else (if j<4763 then 1 else (if j<4764 then 2 else (if j<4765 then 3 else 1))))) else (if j<4775 then (if j<4770 then (if j<4768 then 1 else (if j<4769 then 2 else 1)) else (if j<4772 then (if j<4771 then 1 else 2) else (if j<4773 then 3 else 1))) else (if j<4780 then (if j<4777 then (if j<4776 then 1 else 2) else (if j<4778 then 1 else (if j<4779 then 1 else 3))) else (if j<4782 then (if j<4781 then 4 else 1) else (if j<4783 then 1 else (if j<4784 then 1 else 2))))))) else (if j<4823 then (if j<4804 then (if j<4794 then (if j<4789 then (if j<4787 then 1 else (if j<4788 then 2 else 3)) else (if j<4791 then 2 else (if j<4792 then 2 else (if j<4793 then 5 else 3)))) else (if j<4799 then (if j<4796 then (if j<4795 then 3 else 26) else (if j<4797 then 28 else 1)) else (if j<4801 then (if j<4800 then 1 else 2) else (if j<4802 then 1 else (if j<4803 then 1 else 2))))) else (if j<4813 then (if j<4808 then (if j<4806 then (if j<4805 then 3 else 1) else 1) else (if j<4810 then (if j<4809 then 2 else 1) else (if j<4811 then 1 else (if j<4812 then 3 else 4)))) else (if j<4818 then (if j<4815 then 1 else (if j<4816 then 1 else (if j<4817 then 2 else 1))) else (if j<4820 then (if j<4819 then 1 else 2) else (if j<4821 then 3 else 1))))) else (if j<4842 then (if j<4832 then (if j<4827 then (if j<4825 then (if j<4824 then 1 else 2) else 2) else (if j<4829 then (if j<4828 then 4 else 6) else 1)) else (if j<4837 then (if j<4834 then (if j<4833 then 2 else 1) else (if j<4835 then 1 else (if j<4836 then 2 else 3))) else (if j<4839 then 1 else (if j<4840 then 1 else (if j<4841 then 2 else 1))))) else (if j<4851 then (if j<4846 then (if j<4844 then (if j<4843 then 1 else 3) else (if j<4845 then 4 else 2)) else (if j<4848 then 2 else (if j<4849 then 5 else 2))) else (if j<4856 then (if j<4853 then (if j<4852 then 5 else 14) else 3) else (if j<4858 then (if j<4857 then 14 else 30) else (if j<4859 then 30 else (if j<4860 then 28 else 29)))))))))))))
def vectorValue (j : ℕ) : List ℕ :=
  (if j<15 then (if j<7 then (if j<3 then (if j<1 then [1, 64, 377, 848, 1422, 2149, 3107, 4395, 6124, 8439, 11527, 15626, 21035] else (if j<2 then [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] else [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2])) else (if j<5 then (if j<4 then [1, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] else [1, 8, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14]) else (if j<6 then [1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] else [1, 16, 32, 39, 40, 40, 40, 40, 40, 40, 40, 40, 40]))) else (if j<11 then (if j<9 then (if j<8 then [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] else [1, 2, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5]) else (if j<10 then [1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] else [1, 4, 6, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8])) else (if j<13 then (if j<12 then [1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] else [1, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]) else (if j<14 then [1, 8, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] else [1, 8, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10])))) else (if j<23 then (if j<19 then (if j<17 then (if j<16 then [1, 16, 26, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28] else [1, 4, 8, 13, 19, 26, 34, 43, 53, 64, 76, 89, 103]) else (if j<18 then [1, 4, 8, 13, 17, 17, 17, 17, 17, 17, 17, 17, 17] else [1, 4, 8, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11])) else (if j<21 then (if j<20 then [1, 8, 16, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22] else [1, 8, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12]) else (if j<22 then [1, 16, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30] else [1, 8, 19, 34, 54, 80, 113, 154, 204, 264, 335, 418, 514]))) else (if j<27 then (if j<25 then (if j<24 then [1, 8, 19, 29, 35, 35, 35, 35, 35, 35, 35, 35, 35] else [1, 8, 14, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17]) else (if j<26 then [1, 16, 28, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34] else [1, 16, 46, 88, 145, 222, 325, 461, 638, 865, 1152, 1510, 1951])) else (if j<29 then (if j<28 then [1, 16, 34, 44, 48, 48, 48, 48, 48, 48, 48, 48, 48] else [1, 32, 111, 230, 392, 611, 907, 1306, 1841, 2553, 3492, 4718, 6302]) else (if j<30 then [1, 64, 268, 602, 1067, 1695, 2542, 3685, 5227, 7304, 10093, 13821, 18775] else [1, 8, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13])))))
def vectors (i : Fin 4861) : List ℕ := vectorValue (vectorClass i)
def v (k : Fin 13) (i : Fin 4861) : ℕ := (vectors i)[k.val]!
def accepted (_ : Fin 4861) : ℕ := 1
end A224042Table

namespace A224042Certificate
open A224042Proof A224042Table A224042Count

def tableIndex (n : ℕ) : Fin 4861 := ⟨n % 4861, Nat.mod_lt _ (by decide)⟩
def LocalCheck (i : Fin 4861) : Prop :=
  allCols.filterMap (step (state i)) = (succ i).map state
def NumericCheck (s : Fin 4861) : Prop :=
  v 0 s = 1 ∧ (∀ k : Fin 12, ((succ s).map (v k.castSucc)).sum = v k.succ s) ∧
  v 12 s + 21 * v 10 s + 35 * v 8 s + 7 * v 6 s =
    7 * v 11 s + 35 * v 9 s + 21 * v 7 s + v 5 s
instance (i : Fin 4861) : Decidable (LocalCheck i) := inferInstanceAs
  (Decidable (allCols.filterMap (step (state i)) = (succ i).map state))
instance (i : Fin 4861) : Decidable (NumericCheck i) := by unfold NumericCheck; infer_instance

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
set_option maxRecDepth 100000 in
def numeric_blocks_116 : PLift (NumericBlock 116) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_117 : PLift (NumericBlock 117) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_118 : PLift (NumericBlock 118) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_119 : PLift (NumericBlock 119) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_120 : PLift (NumericBlock 120) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_121 : PLift (NumericBlock 121) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_122 : PLift (NumericBlock 122) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_123 : PLift (NumericBlock 123) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_124 : PLift (NumericBlock 124) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_125 : PLift (NumericBlock 125) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_126 : PLift (NumericBlock 126) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_127 : PLift (NumericBlock 127) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_128 : PLift (NumericBlock 128) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_129 : PLift (NumericBlock 129) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_130 : PLift (NumericBlock 130) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_131 : PLift (NumericBlock 131) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_132 : PLift (NumericBlock 132) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_133 : PLift (NumericBlock 133) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_134 : PLift (NumericBlock 134) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_135 : PLift (NumericBlock 135) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_136 : PLift (NumericBlock 136) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_137 : PLift (NumericBlock 137) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_138 : PLift (NumericBlock 138) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_139 : PLift (NumericBlock 139) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_140 : PLift (NumericBlock 140) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_141 : PLift (NumericBlock 141) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_142 : PLift (NumericBlock 142) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_143 : PLift (NumericBlock 143) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_144 : PLift (NumericBlock 144) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_145 : PLift (NumericBlock 145) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_146 : PLift (NumericBlock 146) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_147 : PLift (NumericBlock 147) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_148 : PLift (NumericBlock 148) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_149 : PLift (NumericBlock 149) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_150 : PLift (NumericBlock 150) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numeric_blocks_151 : PLift (NumericBlock 151) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
theorem numeric_blocks : ∀ b : Fin 152, NumericBlock b.val := by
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

  · exact numeric_blocks_116.down

  · exact numeric_blocks_117.down

  · exact numeric_blocks_118.down

  · exact numeric_blocks_119.down

  · exact numeric_blocks_120.down

  · exact numeric_blocks_121.down

  · exact numeric_blocks_122.down

  · exact numeric_blocks_123.down

  · exact numeric_blocks_124.down

  · exact numeric_blocks_125.down

  · exact numeric_blocks_126.down

  · exact numeric_blocks_127.down

  · exact numeric_blocks_128.down

  · exact numeric_blocks_129.down

  · exact numeric_blocks_130.down

  · exact numeric_blocks_131.down

  · exact numeric_blocks_132.down

  · exact numeric_blocks_133.down

  · exact numeric_blocks_134.down

  · exact numeric_blocks_135.down

  · exact numeric_blocks_136.down

  · exact numeric_blocks_137.down

  · exact numeric_blocks_138.down

  · exact numeric_blocks_139.down

  · exact numeric_blocks_140.down

  · exact numeric_blocks_141.down

  · exact numeric_blocks_142.down

  · exact numeric_blocks_143.down

  · exact numeric_blocks_144.down

  · exact numeric_blocks_145.down

  · exact numeric_blocks_146.down

  · exact numeric_blocks_147.down

  · exact numeric_blocks_148.down

  · exact numeric_blocks_149.down

  · exact numeric_blocks_150.down

  · exact numeric_blocks_151.down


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
set_option maxRecDepth 100000 in
def local_blocks_116 : PLift (LocalBlock 116) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_117 : PLift (LocalBlock 117) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_118 : PLift (LocalBlock 118) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_119 : PLift (LocalBlock 119) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_120 : PLift (LocalBlock 120) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_121 : PLift (LocalBlock 121) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_122 : PLift (LocalBlock 122) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_123 : PLift (LocalBlock 123) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_124 : PLift (LocalBlock 124) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_125 : PLift (LocalBlock 125) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_126 : PLift (LocalBlock 126) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_127 : PLift (LocalBlock 127) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_128 : PLift (LocalBlock 128) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_129 : PLift (LocalBlock 129) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_130 : PLift (LocalBlock 130) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_131 : PLift (LocalBlock 131) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_132 : PLift (LocalBlock 132) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_133 : PLift (LocalBlock 133) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_134 : PLift (LocalBlock 134) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_135 : PLift (LocalBlock 135) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_136 : PLift (LocalBlock 136) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_137 : PLift (LocalBlock 137) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_138 : PLift (LocalBlock 138) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_139 : PLift (LocalBlock 139) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_140 : PLift (LocalBlock 140) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_141 : PLift (LocalBlock 141) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_142 : PLift (LocalBlock 142) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_143 : PLift (LocalBlock 143) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_144 : PLift (LocalBlock 144) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_145 : PLift (LocalBlock 145) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_146 : PLift (LocalBlock 146) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_147 : PLift (LocalBlock 147) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_148 : PLift (LocalBlock 148) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_149 : PLift (LocalBlock 149) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_150 : PLift (LocalBlock 150) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def local_blocks_151 : PLift (LocalBlock 151) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
theorem local_blocks : ∀ b : Fin 152, LocalBlock b.val := by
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

  · exact local_blocks_116.down

  · exact local_blocks_117.down

  · exact local_blocks_118.down

  · exact local_blocks_119.down

  · exact local_blocks_120.down

  · exact local_blocks_121.down

  · exact local_blocks_122.down

  · exact local_blocks_123.down

  · exact local_blocks_124.down

  · exact local_blocks_125.down

  · exact local_blocks_126.down

  · exact local_blocks_127.down

  · exact local_blocks_128.down

  · exact local_blocks_129.down

  · exact local_blocks_130.down

  · exact local_blocks_131.down

  · exact local_blocks_132.down

  · exact local_blocks_133.down

  · exact local_blocks_134.down

  · exact local_blocks_135.down

  · exact local_blocks_136.down

  · exact local_blocks_137.down

  · exact local_blocks_138.down

  · exact local_blocks_139.down

  · exact local_blocks_140.down

  · exact local_blocks_141.down

  · exact local_blocks_142.down

  · exact local_blocks_143.down

  · exact local_blocks_144.down

  · exact local_blocks_145.down

  · exact local_blocks_146.down

  · exact local_blocks_147.down

  · exact local_blocks_148.down

  · exact local_blocks_149.down

  · exact local_blocks_150.down

  · exact local_blocks_151.down


theorem covered (P : Fin 4861 → Prop)
    (h : ∀ b : Fin 152, ∀ j : Fin 32, P (tableIndex (32 * b.val + j.val))) :
    ∀ i, P i := by
  intro i
  let b : Fin 152 := ⟨i.val / 32, by omega⟩
  let j : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  have he : tableIndex (32 * b.val + j.val) = i := by
    apply Fin.ext
    simp only [tableIndex, b, j]
    omega
  simpa only [he] using h b j

theorem local_table (i : Fin 4861) :
    allCols.filterMap (step (state i)) = (succ i).map state :=
  covered LocalCheck local_blocks i

theorem numeric_table (i : Fin 4861) : NumericCheck i :=
  covered NumericCheck numeric_blocks i

theorem state_zero : state 0 = start := by decide +kernel

theorem paths_vectors (k : Fin 13) (i : Fin 4861) :
    paths succ accepted k.val i = v k i :=
  paths_eq_vectors succ accepted v (fun s => (numeric_table s).1)
    (fun k s => (numeric_table s).2.1 k) k i

theorem recurrence_base (s : Fin 4861) :
    paths succ accepted 12 s + 21 * paths succ accepted 10 s + 35 * paths succ accepted 8 s +
      7 * paths succ accepted 6 s =
      7 * paths succ accepted 11 s + 35 * paths succ accepted 9 s + 21 * paths succ accepted 7 s +
      paths succ accepted 5 s := by
  have hv (n : Fin 13) := paths_vectors n s
  change paths succ accepted (12 : Fin 13).val s + 21 * paths succ accepted (10 : Fin 13).val s +
      35 * paths succ accepted (8 : Fin 13).val s + 7 * paths succ accepted (6 : Fin 13).val s =
      7 * paths succ accepted (11 : Fin 13).val s + 35 * paths succ accepted (9 : Fin 13).val s +
      21 * paths succ accepted (7 : Fin 13).val s + paths succ accepted (5 : Fin 13).val s
  simp only [hv]
  exact (numeric_table s).2.2
end A224042Certificate

namespace A224042Table
open A224042Count A224042Certificate

def indexedCount (n : ℕ) : ℕ := paths succ accepted n 0

theorem indexed_vector (k : Fin 13) : indexedCount k.val = v k 0 := paths_vectors k 0

theorem initial_1 : indexedCount 1 = 64 := by
  have h := indexed_vector (1 : Fin 13)
  have hv : v 1 0 = 64 := by decide +kernel
  exact h.trans hv

theorem initial_2 : indexedCount 2 = 377 := by
  have h := indexed_vector (2 : Fin 13)
  have hv : v 2 0 = 377 := by decide +kernel
  exact h.trans hv

theorem initial_3 : indexedCount 3 = 848 := by
  have h := indexed_vector (3 : Fin 13)
  have hv : v 3 0 = 848 := by decide +kernel
  exact h.trans hv

theorem initial_4 : indexedCount 4 = 1422 := by
  have h := indexed_vector (4 : Fin 13)
  have hv : v 4 0 = 1422 := by decide +kernel
  exact h.trans hv

theorem initial_5 : indexedCount 5 = 2149 := by
  have h := indexed_vector (5 : Fin 13)
  have hv : v 5 0 = 2149 := by decide +kernel
  exact h.trans hv

theorem initial_6 : indexedCount 6 = 3107 := by
  have h := indexed_vector (6 : Fin 13)
  have hv : v 6 0 = 3107 := by decide +kernel
  exact h.trans hv

theorem initial_7 : indexedCount 7 = 4395 := by
  have h := indexed_vector (7 : Fin 13)
  have hv : v 7 0 = 4395 := by decide +kernel
  exact h.trans hv

theorem initial_8 : indexedCount 8 = 6124 := by
  have h := indexed_vector (8 : Fin 13)
  have hv : v 8 0 = 6124 := by decide +kernel
  exact h.trans hv

theorem initial_9 : indexedCount 9 = 8439 := by
  have h := indexed_vector (9 : Fin 13)
  have hv : v 9 0 = 8439 := by decide +kernel
  exact h.trans hv

theorem initial_10 : indexedCount 10 = 11527 := by
  have h := indexed_vector (10 : Fin 13)
  have hv : v 10 0 = 11527 := by decide +kernel
  exact h.trans hv

theorem initial_11 : indexedCount 11 = 15626 := by
  have h := indexed_vector (11 : Fin 13)
  have hv : v 11 0 = 15626 := by decide +kernel
  exact h.trans hv

theorem initial_12 : indexedCount 12 = 21035 := by
  have h := indexed_vector (12 : Fin 13)
  have hv : v 12 0 = 21035 := by decide +kernel
  exact h.trans hv

theorem indexed_recurrence (n : ℕ) :
    indexedCount (n + 12) + 21 * indexedCount (n + 10) + 35 * indexedCount (n + 8) + 7 * indexedCount (n + 6) =
      7 * indexedCount (n + 11) + 35 * indexedCount (n + 9) + 21 * indexedCount (n + 7) + indexedCount (n + 5) :=
  paths_recurrence succ accepted recurrence_base n 0
end A224042Table

namespace A224042Formula
open PowerSeries

noncomputable def closed (n : ℕ) : ℚ :=
  1 / 720 * n ^ 6 + 1 / 240 * n ^ 5 + 35 / 144 * n ^ 4 +
    127 / 48 * n ^ 3 + 1249 / 45 * n ^ 2 + 3727 / 20 * n + 6

private theorem closed_recurrence (n : ℕ) :
    closed (n + 12) + 21 * closed (n + 10) + 35 * closed (n + 8) + 7 * closed (n + 6) =
      7 * closed (n + 11) + 35 * closed (n + 9) + 21 * closed (n + 7) + closed (n + 5) := by
  simp only [closed, Nat.cast_add, Nat.cast_ofNat]
  ring

theorem closed_formula (a : ℕ → ℕ)
    (h5 : a 5 = 2149) (h6 : a 6 = 3107) (h7 : a 7 = 4395)
    (h8 : a 8 = 6124) (h9 : a 9 = 8439) (h10 : a 10 = 11527) (h11 : a 11 = 15626)
    (hs : ∀ n, a (n + 12) + 21 * a (n + 10) + 35 * a (n + 8) + 7 * a (n + 6) =
      7 * a (n + 11) + 35 * a (n + 9) + 21 * a (n + 7) + a (n + 5))
    (n : ℕ) (hn : 4 < n) : (a n : ℚ) = closed n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn11 : n ≤ 11
    · have hn5 : 5 ≤ n := by omega
      interval_cases n <;> norm_num [h5, h6, h7, h8, h9, h10, h11, closed]
    · let m := n - 12
      have heq : n = m + 12 := by dsimp [m]; omega
      have hi (k : ℕ) (hk5 : 5 ≤ k) (hk : k < 12) :
          (a (m + k) : ℚ) = closed (m + k) :=
        ih (m + k) (by dsimp [m]; omega) (by omega)
      have hq : (a (m + 12) : ℚ) + 21 * a (m + 10) + 35 * a (m + 8) + 7 * a (m + 6) =
          7 * a (m + 11) + 35 * a (m + 9) + 21 * a (m + 7) + a (m + 5) := by exact_mod_cast hs m
      rw [hi 10 (by decide) (by decide), hi 8 (by decide) (by decide),
        hi 6 (by decide) (by decide), hi 11 (by decide) (by decide),
        hi 9 (by decide) (by decide), hi 7 (by decide) (by decide),
        hi 5 (by decide) (by decide)] at hq
      rw [heq]
      linarith [closed_recurrence m]

theorem integer_recurrence (a : ℕ → ℕ)
    (hs : ∀ n, a (n + 12) + 21 * a (n + 10) + 35 * a (n + 8) + 7 * a (n + 6) =
      7 * a (n + 11) + 35 * a (n + 9) + 21 * a (n + 7) + a (n + 5))
    (n : ℕ) (hn : 11 < n) :
    (a n : ℤ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) -
      35 * a (n - 4) + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7) := by
  have h := hs (n - 12)
  have heq (k : ℕ) (hk : k ≤ 12) : n - 12 + k = n - (12 - k) := by omega
  rw [heq 12 (by decide), heq 10 (by decide), heq 8 (by decide),
    heq 6 (by decide), heq 11 (by decide), heq 9 (by decide),
    heq 7 (by decide), heq 5 (by decide)] at h
  norm_num only [Nat.sub_self, Nat.sub_zero, Nat.reduceSub] at h
  have hz : (a n : ℤ) + 21 * a (n - 2) + 35 * a (n - 4) + 7 * a (n - 6) =
      7 * a (n - 1) + 35 * a (n - 3) + 21 * a (n - 5) + a (n - 7) := by exact_mod_cast h
  linarith

theorem generating_function (a : ℕ → ℕ)
    (h1 : a 1 = 64) (h2 : a 2 = 377) (h3 : a 3 = 848) (h4 : a 4 = 1422)
    (h5 : a 5 = 2149) (h6 : a 6 = 3107) (h7 : a 7 = 4395)
    (h8 : a 8 = 6124) (h9 : a 9 = 8439) (h10 : a 10 = 11527) (h11 : a 11 = 15626)
    (hs : ∀ n, a (n + 12) + 21 * a (n + 10) + 35 * a (n + 8) + 7 * a (n + 6) =
      7 * a (n + 11) + 35 * a (n + 9) + 21 * a (n + 7) + a (n + 5)) :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 7 =
      X * (64 - 71 * X - 447 * X ^ 2 + 1163 * X ^ 3 - 952 * X ^ 4 + 97 * X ^ 5 +
        216 * X ^ 6 - 72 * X ^ 7 + 33 * X ^ 8 - 45 * X ^ 9 + 15 * X ^ 10) := by
  let g : PowerSeries ℚ := PowerSeries.mk fun n => if n = 0 then 0 else (a n : ℚ)
  change g * (1 - X) ^ 7 = _
  have hl : g * (1 - X) ^ 7 =
      g * X ^ 0 - 7 • (g * X ^ 1) + 21 • (g * X ^ 2) - 35 • (g * X ^ 3) +
      35 • (g * X ^ 4) - 21 • (g * X ^ 5) + 7 • (g * X ^ 6) - g * X ^ 7 := by
    simp only [nsmul_eq_mul]
    ring
  have hr : ((X : PowerSeries ℚ) * (64 - 71 * X - 447 * X ^ 2 + 1163 * X ^ 3 -
      952 * X ^ 4 + 97 * X ^ 5 + 216 * X ^ 6 - 72 * X ^ 7 + 33 * X ^ 8 -
      45 * X ^ 9 + 15 * X ^ 10)) =
      64 • X ^ 1 - 71 • X ^ 2 - 447 • X ^ 3 + 1163 • X ^ 4 - 952 • X ^ 5 +
        97 • X ^ 6 + 216 • X ^ 7 - 72 • X ^ 8 + 33 • X ^ 9 - 45 • X ^ 10 +
        15 • X ^ 11 := by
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
    rw [heq 12 (by omega), heq 10 (by omega), heq 8 (by omega), heq 6 (by omega),
      heq 11 (by omega), heq 9 (by omega), heq 7 (by omega), heq 5 (by omega)] at hrec
    norm_num only [Nat.sub_self, Nat.sub_zero, Nat.reduceSub] at hrec
    have hq : (a n : ℚ) + 21 * a (n - 2) + 35 * a (n - 4) + 7 * a (n - 6) =
      7 * a (n - 1) + 35 * a (n - 3) + 21 * a (n - 5) + a (n - 7) := by exact_mod_cast hrec
    linarith

theorem of_recurrence (a : ℕ → ℕ)
    (h1 : a 1 = 64) (h2 : a 2 = 377) (h3 : a 3 = 848) (h4 : a 4 = 1422)
    (h5 : a 5 = 2149) (h6 : a 6 = 3107) (h7 : a 7 = 4395)
    (h8 : a 8 = 6124) (h9 : a 9 = 8439) (h10 : a 10 = 11527) (h11 : a 11 = 15626)
    (hs : ∀ n, a (n + 12) + 21 * a (n + 10) + 35 * a (n + 8) + 7 * a (n + 6) =
      7 * a (n + 11) + 35 * a (n + 9) + 21 * a (n + 7) + a (n + 5)) :
    (∀ n : ℕ, 4 < n → (a n : ℚ) = 1 / 720 * n ^ 6 + 1 / 240 * n ^ 5 +
      35 / 144 * n ^ 4 + 127 / 48 * n ^ 3 + 1249 / 45 * n ^ 2 + 3727 / 20 * n + 6) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 7 =
      X * (64 - 71 * X - 447 * X ^ 2 + 1163 * X ^ 3 - 952 * X ^ 4 + 97 * X ^ 5 +
        216 * X ^ 6 - 72 * X ^ 7 + 33 * X ^ 8 - 45 * X ^ 9 + 15 * X ^ 10) ∧
    (∀ n : ℕ, 11 < n → (a n : ℤ) = 7 * a (n - 1) - 21 * a (n - 2) +
      35 * a (n - 3) - 35 * a (n - 4) + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7)) := by
  exact ⟨closed_formula a h5 h6 h7 h8 h9 h10 h11 hs,
    generating_function a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hs, integer_recurrence a hs⟩

end A224042Formula

namespace A224042Proof
open OMA.S_oeis_a224042 A224042Table A224042Certificate PowerSeries

theorem a_eq_indexed (n : ℕ) : a n = indexedCount n :=
  a_eq_paths run_correct state succ accepted 0 local_table (fun _ => rfl) state_zero n

theorem result :
    (∀ n : ℕ, 4 < n → (a n : ℚ) = 1 / 720 * n ^ 6 + 1 / 240 * n ^ 5 +
      35 / 144 * n ^ 4 + 127 / 48 * n ^ 3 + 1249 / 45 * n ^ 2 + 3727 / 20 * n + 6) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 7 =
      X * (64 - 71 * X - 447 * X ^ 2 + 1163 * X ^ 3 - 952 * X ^ 4 + 97 * X ^ 5 +
        216 * X ^ 6 - 72 * X ^ 7 + 33 * X ^ 8 - 45 * X ^ 9 + 15 * X ^ 10) ∧
    (∀ n : ℕ, 11 < n → (a n : ℤ) = 7 * a (n - 1) - 21 * a (n - 2) +
      35 * a (n - 3) - 35 * a (n - 4) + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7)) := by
  have ha : a = indexedCount := funext a_eq_indexed
  rw [ha]
  exact A224042Formula.of_recurrence indexedCount initial_1 initial_2 initial_3
    initial_4 initial_5 initial_6 initial_7 initial_8 initial_9 initial_10 initial_11 indexed_recurrence

end A224042Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a224042.main := by
  exact A224042Proof.result
