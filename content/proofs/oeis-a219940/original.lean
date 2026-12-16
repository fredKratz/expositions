import OMAStatements.S_oeis_a219940
import Mathlib

namespace OMA.S_oeis_a219940
namespace K54
open Finset

abbrev CD (q Rp : ℕ) := Fin (q ^ (Rp + 1))

variable {q Rp : ℕ}

def col (c : CD q Rp) : Fin (Rp + 1) → Fin q := finFunctionFinEquiv.symm c

def LexOK {α : Type} (x y : α → Fin q) : List α → Prop
  | [] => True
  | c :: t => x c < y c ∨ (x c = y c ∧ LexOK x y t)

theorem cons_lt_cons' {α : Type} [LinearOrder α] (a b : α) (l m : List α) :
    a :: l < b :: m ↔ a < b ∨ (a = b ∧ l < m) := by
  show List.Lex (· < ·) (a :: l) (b :: m) ↔ _
  constructor
  · intro h
    cases h with
    | cons h => exact Or.inr ⟨rfl, h⟩
    | rel h => exact Or.inl h
  · rintro (h | ⟨rfl, h⟩)
    · exact .rel h
    · exact .cons h

theorem cons_le_cons' {α : Type} [LinearOrder α] (a b : α) (l m : List α) :
    a :: l ≤ b :: m ↔ a < b ∨ (a = b ∧ l ≤ m) := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq (a := l), cons_lt_cons']
  simp only [List.cons.injEq]
  constructor
  · rintro ((h | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, Or.inl h2⟩
    · exact Or.inr ⟨h1, Or.inr h2⟩
  · rintro (h | ⟨h1, h2 | h2⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr ⟨h1, h2⟩

theorem lexok_iff {α : Type} (x y : α → Fin q) (l : List α) :
    (l.map x ≤ l.map y) ↔ LexOK x y l := by
  induction l with
  | nil => simp [LexOK]
  | cons c t ih =>
    simp only [List.map_cons, LexOK]
    rw [cons_le_cons', ih]

def lo (rd : Bool) (i : Fin Rp) : Fin (Rp + 1) := if rd then i.castSucc else i.succ
def hi (rd : Bool) (i : Fin Rp) : Fin (Rp + 1) := if rd then i.succ else i.castSucc

theorem rows_iff (rd : Bool) {L : ℕ} (B : Fin (Rp + 1) → Fin L → Fin q) :
    (if rd then Monotone (fun i => List.ofFn (B i)) else Antitone (fun i => List.ofFn (B i))) ↔
    ∀ i : Fin Rp, List.ofFn (B (lo rd i)) ≤ List.ofFn (B (hi rd i)) := by
  cases rd
  · simp only [Bool.false_eq_true, if_false, lo, hi]
    rw [Fin.antitone_iff_succ_le]
  · simp only [if_true, lo, hi]
    rw [Fin.monotone_iff_le_succ]

theorem ofFn_col {L : ℕ} (s : Fin L → CD q Rp) (B : Fin (Rp + 1) → Fin L → Fin q)
    (hB : ∀ i j, B i j = col (s j) i) (x : Fin (Rp + 1)) :
    List.ofFn (B x) = (List.ofFn s).map (fun c => col c x) := by
  rw [List.map_ofFn]
  congr 1
  funext j
  exact hB x j

def colrel (cd : Bool) (c c' : CD q Rp) : Prop :=
  if cd then List.ofFn (col c) ≤ List.ofFn (col c') else List.ofFn (col c') ≤ List.ofFn (col c)

theorem cols_iff (cd : Bool) {L : ℕ} (s : Fin L → CD q Rp) (B : Fin (Rp + 1) → Fin L → Fin q)
    (hB : ∀ i j, B i j = col (s j) i) :
    (if cd then Monotone (fun j => List.ofFn (fun i => B i j))
      else Antitone (fun j => List.ofFn (fun i => B i j))) ↔
    List.IsChain (colrel cd) (List.ofFn s) := by
  have e : (fun j => List.ofFn (fun i => B i j)) = fun j => List.ofFn (col (s j)) := by
    funext j; congr 1; funext i; exact hB i j
  rw [e]
  have e2 : List.ofFn (fun j => List.ofFn (col (s j))) = (List.ofFn s).map (fun c => List.ofFn (col c)) := by
    rw [List.map_ofFn]; rfl
  cases cd
  · simp only [Bool.false_eq_true, if_false]
    rw [← List.sortedGE_ofFn_iff (f := fun j : Fin L => List.ofFn (col (s j))), List.sortedGE_iff_isChain, e2,
      List.isChain_map]
    rfl
  · simp only [if_true]
    rw [← List.sortedLE_ofFn_iff (f := fun j : Fin L => List.ofFn (col (s j))), List.sortedLE_iff_isChain, e2,
      List.isChain_map]
    rfl

-- masks
def bitsOfList (l : List ℕ) : ℕ := l.foldr (fun k a => 2 ^ k ||| a) 0

theorem testBit_bitsOfList (l : List ℕ) (j : ℕ) : (bitsOfList l).testBit j = true ↔ j ∈ l := by
  induction l with
  | nil => simp [bitsOfList]
  | cons k l ih =>
    simp only [bitsOfList, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow]
    simp [eq_comm]

def eqmask (rd : Bool) (c : CD q Rp) : ℕ :=
  bitsOfList (((List.finRange Rp).filter (fun i => col c (lo rd i) = col c (hi rd i))).map Fin.val)

def badmask (rd : Bool) (c : CD q Rp) : ℕ :=
  bitsOfList (((List.finRange Rp).filter (fun i => col c (hi rd i) < col c (lo rd i))).map Fin.val)

theorem testBit_eqmask (rd : Bool) (c : CD q Rp) (j : ℕ) :
    (eqmask rd c).testBit j = true ↔ ∃ i : Fin Rp, i.val = j ∧ col c (lo rd i) = col c (hi rd i) := by
  unfold eqmask
  rw [testBit_bitsOfList]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨a, h1, h2⟩; exact ⟨a, h2, h1⟩
  · rintro ⟨a, h1, h2⟩; exact ⟨a, h2, h1⟩

theorem testBit_badmask (rd : Bool) (c : CD q Rp) (j : ℕ) :
    (badmask rd c).testBit j = true ↔ ∃ i : Fin Rp, i.val = j ∧ col c (hi rd i) < col c (lo rd i) := by
  unfold badmask
  rw [testBit_bitsOfList]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨a, h1, h2⟩; exact ⟨a, h2, h1⟩
  · rintro ⟨a, h1, h2⟩; exact ⟨a, h2, h1⟩

def okfl (rd : Bool) (fl : ℕ) (c : CD q Rp) : Prop := (fl &&& badmask rd c) = 0
instance (rd : Bool) (fl : ℕ) (c : CD q Rp) : Decidable (okfl rd fl c) := by unfold okfl; infer_instance

def flnext (rd : Bool) (fl : ℕ) (c : CD q Rp) : ℕ := fl &&& eqmask rd c

theorem okfl_iff (rd : Bool) (fl : ℕ) (c : CD q Rp) :
    okfl rd fl c ↔ ∀ i : Fin Rp, fl.testBit i.val = true → ¬ (col c (hi rd i) < col c (lo rd i)) := by
  unfold okfl
  constructor
  · intro h i hf hlt
    have : (fl &&& badmask rd c).testBit i.val = true := by
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hf, (testBit_badmask rd c i.val).2 ⟨i, rfl, hlt⟩⟩
    rw [h] at this
    simp at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_contra hne
    simp only [Bool.and_eq_true, ne_eq, Bool.not_eq_false] at hne
    obtain ⟨hj1, hj2⟩ := hne
    obtain ⟨i, rfl, hlt⟩ := (testBit_badmask rd c j).1 hj2
    exact h i hj1 hlt

theorem testBit_flnext (rd : Bool) (fl : ℕ) (c : CD q Rp) (j : ℕ) :
    (flnext rd fl c).testBit j = true ↔
      (fl.testBit j = true ∧ ∃ i : Fin Rp, i.val = j ∧ col c (lo rd i) = col c (hi rd i)) := by
  unfold flnext
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_eqmask]

def LexRest (rd : Bool) (fl : ℕ) (u : List (CD q Rp)) : Prop :=
  ∀ i : Fin Rp, fl.testBit i.val = true → LexOK (fun c => col c (lo rd i)) (fun c => col c (hi rd i)) u

theorem lexrest_cons (rd : Bool) (fl : ℕ) (c : CD q Rp) (u : List (CD q Rp)) :
    LexRest rd fl (c :: u) ↔ okfl rd fl c ∧ LexRest rd (flnext rd fl c) u := by
  rw [okfl_iff]
  unfold LexRest
  constructor
  · intro h
    refine ⟨fun i hf hlt => ?_, fun i hf => ?_⟩
    · have := h i hf
      simp only [LexOK] at this
      rcases this with h1 | ⟨h1, _⟩
      · exact absurd h1 (not_lt.2 hlt.le)
      · rw [h1] at hlt; exact lt_irrefl _ hlt
    · rw [testBit_flnext] at hf
      obtain ⟨h1, i', hi', h2⟩ := hf
      have hii : i' = i := Fin.ext hi'
      subst hii
      have := h i' h1
      simp only [LexOK] at this
      rcases this with h3 | ⟨_, h3⟩
      · exact absurd h3 (by rw [h2]; exact lt_irrefl _)
      · exact h3
  · rintro ⟨h1, h2⟩ i hf
    simp only [LexOK]
    by_cases hlt : col c (lo rd i) < col c (hi rd i)
    · exact Or.inl hlt
    · have hle := h1 i hf
      have heq : col c (lo rd i) = col c (hi rd i) := le_antisymm (not_lt.1 hle) (not_lt.1 hlt)
      refine Or.inr ⟨heq, h2 i ?_⟩
      rw [testBit_flnext]
      exact ⟨hf, i, rfl, heq⟩

-- windows
def Wn (p c n : Option (CD q Rp)) (k : ℤ) : Option (CD q Rp) :=
  if k = -1 then p else if k = 0 then c else if k = 1 then n else none

def nbv (p c n : Option (CD q Rp)) (i : Fin (Rp + 1)) (d : ℤ × ℤ) : Option (Fin q) :=
  (Wn p c n d.2).bind (fun c' =>
    if h : 0 ≤ (i : ℤ) + d.1 ∧ ((i : ℤ) + d.1).toNat < Rp + 1 then
      some (col c' ⟨((i : ℤ) + d.1).toNat, h.2⟩) else none)

variable [NeZero q]

def rowmin (offs : List (ℤ × ℤ)) (p : Option (CD q Rp)) (c : CD q Rp) (n : Option (CD q Rp))
    (i : Fin (Rp + 1)) : Fin q :=
  ((offs.filterMap (nbv p (some c) n i)).foldl min (col c i))

instance : NeZero (q ^ (Rp + 1)) := ⟨pow_ne_zero _ (NeZero.ne q)⟩

def wm (offs : List (ℤ × ℤ)) (p : Option (CD q Rp)) (c : CD q Rp) (n : Option (CD q Rp)) : CD q Rp :=
  finFunctionFinEquiv (fun i : Fin (Rp + 1) => rowmin offs p c n i)

def outAux (offs : List (ℤ × ℤ)) : Option (CD q Rp) → List (CD q Rp) → List (CD q Rp)
  | _, [] => []
  | p, c :: u => wm offs p c u.head? :: outAux offs (some c) u

abbrev ST (q Rp : ℕ) := Option (CD q Rp) × CD q Rp × ℕ

def nxt (rd : Bool) (t : ST q Rp) (c' : CD q Rp) : ST q Rp := (some t.2.1, c', flnext rd t.2.2 c')

def ContU (rd cd : Bool) (offs : List (ℤ × ℤ)) : ST q Rp → List (CD q Rp) → List (CD q Rp) → Prop
  | t, [], m => m = [wm offs t.1 t.2.1 none]
  | _, _ :: _, [] => False
  | t, c' :: u, g :: m' =>
      (colrel cd t.2.1 c' ∧ okfl rd t.2.2 c' ∧ wm offs t.1 t.2.1 (some c') = g) ∧
        ContU rd cd offs (nxt rd t c') u m'

theorem contU_iff (rd cd : Bool) (offs : List (ℤ × ℤ)) (u : List (CD q Rp)) :
    ∀ (t : ST q Rp) (m : List (CD q Rp)), ContU rd cd offs t u m ↔
      (List.IsChain (colrel cd) (t.2.1 :: u) ∧ LexRest rd t.2.2 u ∧ outAux offs t.1 (t.2.1 :: u) = m) := by
  induction u with
  | nil =>
    intro t m
    have h0 : LexRest rd t.2.2 ([] : List (CD q Rp)) := fun i _ => trivial
    simp only [ContU, outAux, List.head?_nil, List.isChain_singleton, true_and, h0]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  | cons c' u ih =>
    intro t m
    cases m with
    | nil => simp [ContU, outAux]
    | cons g m' =>
      simp only [ContU, ih, nxt, List.isChain_cons_cons, lexrest_cons, outAux, List.cons.injEq, List.head?_cons]
      tauto

def E {n : ℕ} : (Fin (Rp + 1) → Fin n → Fin q) ≃ (Fin n → CD q Rp) :=
  (Equiv.piComm (fun _ _ => Fin q)).trans (Equiv.piCongrRight (fun _ => finFunctionFinEquiv))

theorem col_E {n : ℕ} (B : Fin (Rp + 1) → Fin n → Fin q) (i : Fin (Rp + 1)) (j : Fin n) :
    col (E B j) i = B i j := by
  simp [E, col, Equiv.piCongrRight, Equiv.piComm]

def SortedG (rd cd : Bool) {n : ℕ} (B : Fin (Rp + 1) → Fin n → Fin q) : Prop :=
  (if rd then Monotone (fun i => List.ofFn (B i)) else Antitone (fun i => List.ofFn (B i))) ∧
  (if cd then Monotone (fun j => List.ofFn (fun i => B i j))
      else Antitone (fun j => List.ofFn (fun i => B i j)))

noncomputable instance (rd cd : Bool) {n : ℕ} (B : Fin (Rp + 1) → Fin n → Fin q) : Decidable (SortedG rd cd B) :=
  Classical.propDecidable _

def GoodL (rd cd : Bool) (l : List (CD q Rp)) : Prop :=
  (∀ i : Fin Rp, LexOK (fun c => col c (lo rd i)) (fun c => col c (hi rd i)) l) ∧
    List.IsChain (colrel cd) l

theorem sorted_iff (rd cd : Bool) {n : ℕ} (B : Fin (Rp + 1) → Fin n → Fin q) :
    SortedG rd cd B ↔ GoodL rd cd (List.ofFn (E B)) := by
  have hB : ∀ i j, B i j = col (E B j) i := fun i j => (col_E B i j).symm
  unfold SortedG GoodL
  rw [rows_iff, cols_iff cd (E B) B hB]
  apply and_congr_left'
  apply forall_congr'
  intro i
  rw [ofFn_col (E B) B hB, ofFn_col (E B) B hB, lexok_iff]

def colAt {n : ℕ} (s : Fin n → CD q Rp) (k : ℤ) : Option (CD q Rp) :=
  if h : 0 ≤ k ∧ k.toNat < n then some (s ⟨k.toNat, h.2⟩) else none

theorem colAt_eq_some {n : ℕ} (s : Fin n → CD q Rp) (k : ℤ) (c' : CD q Rp) :
    colAt s k = some c' ↔ ∃ j' : Fin n, (j' : ℤ) = k ∧ s j' = c' := by
  unfold colAt
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · intro e; exact ⟨⟨k.toNat, h.2⟩, by simp; omega, e⟩
    · rintro ⟨j', hj', e⟩
      have : j' = ⟨k.toNat, h.2⟩ := Fin.ext (by simp; omega)
      rw [← this]; exact e
  · simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro j' hj'
    exfalso; apply h; refine ⟨by omega, ?_⟩
    have := j'.2; omega

theorem nbv_some (p c n : Option (CD q Rp)) (i : Fin (Rp + 1)) (d : ℤ × ℤ) (x : Fin q) :
    nbv p c n i d = some x ↔
      ∃ c' : CD q Rp, Wn p c n d.2 = some c' ∧ ∃ i' : Fin (Rp + 1), (i' : ℤ) = i + d.1 ∧ x = col c' i' := by
  unfold nbv
  cases hw : Wn p c n d.2 with
  | none => simp
  | some c' =>
    simp only [Option.bind_some, Option.some.injEq]
    split_ifs with h
    · simp only [Option.some.injEq]
      constructor
      · intro e; exact ⟨c', rfl, ⟨⟨((i : ℤ) + d.1).toNat, h.2⟩, by simp; omega, e.symm⟩⟩
      · rintro ⟨c'', e1, i', hi', e2⟩
        have : c'' = c' := e1.symm
        subst this
        have : i' = ⟨((i : ℤ) + d.1).toNat, h.2⟩ := Fin.ext (by simp; omega)
        rw [← this]; exact e2.symm
    · simp only [reduceCtorEq, false_iff, not_exists, not_and]
      intro c'' e1 i' hi'
      exfalso; apply h; refine ⟨by omega, ?_⟩
      have := i'.2; omega

theorem foldl_min_le_init {α : Type} [LinearOrder α] (l : List α) (a : α) : l.foldl min a ≤ a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x l ih => exact le_trans (ih _) (min_le_left _ _)

theorem foldl_min_le_mem {α : Type} [LinearOrder α] (l : List α) (a x : α) (h : x ∈ l) :
    l.foldl min a ≤ x := by
  induction l generalizing a with
  | nil => simp at h
  | cons y l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_trans (foldl_min_le_init _ _) (min_le_right _ _)
    · exact ih _ h

theorem le_foldl_min {α : Type} [LinearOrder α] (l : List α) (a b : α) (ha : b ≤ a)
    (h : ∀ x ∈ l, b ≤ x) : b ≤ l.foldl min a := by
  induction l generalizing a with
  | nil => exact ha
  | cons y l ih =>
    simp only [List.foldl_cons]
    exact ih _ (le_min ha (h y (List.mem_cons_self))) (fun x hx => h x (List.mem_cons_of_mem _ hx))

def minNbG (nb : ℕ → ℕ → ℕ → ℕ → Prop) [∀ i j i' j', Decidable (nb i j i' j')] {r c : ℕ}
    (A : Fin r → Fin c → Fin q) : Fin r → Fin c → Fin q := fun i j =>
  ((Finset.univ : Finset (Fin r × Fin c)).filter (fun p => nb i j p.1 p.2)).inf (fun p => A p.1 p.2)

theorem Wn_eq {n : ℕ} (s : Fin n → CD q Rp) (j : Fin n) (d : ℤ × ℤ)
    (hd : d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1) :
    Wn (colAt s ((j : ℤ) - 1)) (some (s j)) (colAt s ((j : ℤ) + 1)) d.2 = colAt s ((j : ℤ) + d.2) := by
  unfold Wn
  rcases hd with h | h | h
  · rw [if_pos h, h]; rfl
  · rw [if_neg (by omega), if_pos h, h]
    simp only [add_zero, colAt]
    rw [dif_pos ⟨by omega, by have := j.2; omega⟩]
    congr 2
  · rw [if_neg (by omega), if_neg (by omega), if_pos h, h]

theorem minNb_eq (offs : List (ℤ × ℤ)) (nb : ℕ → ℕ → ℕ → ℕ → Prop)
    [∀ i j i' j', Decidable (nb i j i' j')]
    (hnb : ∀ i j i' j' : ℕ, nb i j i' j' ↔
      ((i' = i ∧ j' = j) ∨ ∃ d ∈ offs, (i' : ℤ) = i + d.1 ∧ (j' : ℤ) = j + d.2))
    (hoffs : ∀ d ∈ offs, d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1) {n : ℕ}
    (B : Fin (Rp + 1) → Fin n → Fin q) (i : Fin (Rp + 1)) (j : Fin n) :
    minNbG nb B i j = rowmin offs (colAt (E B) ((j : ℤ) - 1)) (E B j) (colAt (E B) ((j : ℤ) + 1)) i := by
  unfold minNbG rowmin
  rw [col_E]
  apply le_antisymm
  · apply le_foldl_min
    · have hm : (i, j) ∈ (Finset.univ : Finset (Fin (Rp + 1) × Fin n)).filter
          (fun p => nb (i : ℕ) (j : ℕ) p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (hnb _ _ _ _).2 (Or.inl ⟨rfl, rfl⟩)⟩
      exact Finset.inf_le (f := fun p : Fin (Rp + 1) × Fin n => B p.1 p.2) hm
    · intro x hx
      obtain ⟨d, hd, hx⟩ := List.mem_filterMap.1 hx
      obtain ⟨c', hc', i', hi', rfl⟩ := (nbv_some _ _ _ _ _ _).1 hx
      rw [Wn_eq _ _ _ (hoffs d hd)] at hc'
      obtain ⟨j', hj', rfl⟩ := (colAt_eq_some _ _ _).1 hc'
      rw [col_E]
      have hm : (i', j') ∈ (Finset.univ : Finset (Fin (Rp + 1) × Fin n)).filter
          (fun p => nb (i : ℕ) (j : ℕ) p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (hnb _ _ _ _).2 (Or.inr ⟨d, hd, by simpa using hi', by simpa using hj'⟩)⟩
      exact Finset.inf_le (f := fun p : Fin (Rp + 1) × Fin n => B p.1 p.2) hm
  · apply Finset.le_inf
    intro p hp
    have := (hnb _ _ _ _).1 (Finset.mem_filter.1 hp).2
    rcases this with ⟨h1, h2⟩ | ⟨d, hd, h1, h2⟩
    · have e1 : p.1 = i := Fin.ext h1
      have e2 : p.2 = j := Fin.ext h2
      rw [e1, e2]
      exact foldl_min_le_init _ _
    · apply foldl_min_le_mem
      apply List.mem_filterMap.2
      refine ⟨d, hd, (nbv_some _ _ _ _ _ _).2 ⟨E B p.2, ?_, p.1, by simpa using h1, (col_E B _ _).symm⟩⟩
      rw [Wn_eq _ _ _ (hoffs d hd)]
      exact (colAt_eq_some _ _ _).2 ⟨p.2, by simpa using h2, rfl⟩

-- list-level outputs
theorem outAux_length (offs : List (ℤ × ℤ)) (p : Option (CD q Rp)) (l : List (CD q Rp)) :
    (outAux offs p l).length = l.length := by
  induction l generalizing p with
  | nil => rfl
  | cons c u ih => simp [outAux, ih]

theorem outAux_getElem (offs : List (ℤ × ℤ)) (l : List (CD q Rp)) :
    ∀ (p : Option (CD q Rp)) (j : ℕ) (hj : j < (outAux offs p l).length),
      (outAux offs p l)[j] = wm offs (if j = 0 then p else l[j - 1]?)
        (l[j]'(by rwa [outAux_length] at hj)) l[j + 1]? := by
  induction l with
  | nil => intro p j hj; simp [outAux] at hj
  | cons c u ih =>
    intro p j hj
    cases j with
    | zero => cases u <;> simp [outAux]
    | succ j =>
      simp only [outAux, List.getElem_cons_succ]
      rw [ih (some c) j (by simpa [outAux] using hj)]
      cases j with
      | zero => simp
      | succ j => simp

theorem col_wm (offs : List (ℤ × ℤ)) (p : Option (CD q Rp)) (c : CD q Rp) (n : Option (CD q Rp))
    (i : Fin (Rp + 1)) : col (wm offs p c n) i = rowmin offs p c n i := by
  simp [col, wm]

theorem ofFn_getElem?_colAt {n : ℕ} (s : Fin n → CD q Rp) (k : ℕ) :
    (List.ofFn s)[k]? = colAt s (k : ℤ) := by
  unfold colAt
  by_cases h : k < n
  · rw [dif_pos ⟨by omega, by simpa using h⟩]
    simp [List.getElem?_ofFn, h]
  · rw [dif_neg (by simp; omega)]
    simp [h]

theorem outAux_ofFn_col (offs : List (ℤ × ℤ)) {n : ℕ} (s : Fin n → CD q Rp) (j : Fin n)
    (hj : (j : ℕ) < (outAux offs none (List.ofFn s)).length) (i : Fin (Rp + 1)) :
    col ((outAux offs none (List.ofFn s))[(j : ℕ)]) i =
      rowmin offs (colAt s ((j : ℤ) - 1)) (s j) (colAt s ((j : ℤ) + 1)) i := by
  rw [outAux_getElem offs _ none j hj, col_wm]
  have e1 : (if (j : ℕ) = 0 then none else (List.ofFn s)[(j : ℕ) - 1]?) = colAt s ((j : ℤ) - 1) := by
    by_cases h0 : (j : ℕ) = 0
    · rw [if_pos h0]
      unfold colAt
      rw [dif_neg (by omega)]
    · rw [if_neg h0, ofFn_getElem?_colAt]
      congr 1
      omega
  have e2 : (List.ofFn s)[(j : ℕ) + 1]? = colAt s ((j : ℤ) + 1) := by
    rw [ofFn_getElem?_colAt]
    congr 1
  have e3 : (List.ofFn s)[(j : ℕ)]'(by simpa using j.2) = s j := by simp
  rw [e1, e2, e3]

def Dec {n : ℕ} (m : List (CD q Rp)) : Fin (Rp + 1) → Fin n → Fin q :=
  fun i j => col (m.getD j 0) i

theorem minNbG_eq_Dec (offs : List (ℤ × ℤ)) (nb : ℕ → ℕ → ℕ → ℕ → Prop)
    [∀ i j i' j', Decidable (nb i j i' j')]
    (hnb : ∀ i j i' j' : ℕ, nb i j i' j' ↔
      ((i' = i ∧ j' = j) ∨ ∃ d ∈ offs, (i' : ℤ) = i + d.1 ∧ (j' : ℤ) = j + d.2))
    (hoffs : ∀ d ∈ offs, d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1) {n : ℕ}
    (B : Fin (Rp + 1) → Fin n → Fin q) :
    minNbG nb B = Dec (outAux offs none (List.ofFn (E B))) := by
  funext i j
  have hj : (j : ℕ) < (outAux offs none (List.ofFn (E B))).length := by
    rw [outAux_length]; simp
  rw [minNb_eq offs nb hnb hoffs B i j]
  unfold Dec
  rw [List.getD_eq_getElem _ _ hj, outAux_ofFn_col offs (E B) j hj]

theorem Dec_inj {n : ℕ} (m m' : List (CD q Rp)) (h1 : m.length = n) (h2 : m'.length = n)
    (h : (Dec m : Fin (Rp + 1) → Fin n → Fin q) = Dec m') : m = m' := by
  apply List.ext_getElem (by rw [h1, h2])
  intro j hj hj'
  have e : ∀ i : Fin (Rp + 1), col (m[j]) i = col (m'[j]) i := by
    intro i
    have := congrFun (congrFun h i) ⟨j, by omega⟩
    unfold Dec at this
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj'] at this
    exact this
  have : col (m[j]) = col (m'[j]) := funext e
  exact finFunctionFinEquiv.symm.injective this

theorem card_eq (rd cd : Bool) (offs : List (ℤ × ℤ)) (nb : ℕ → ℕ → ℕ → ℕ → Prop)
    [∀ i j i' j', Decidable (nb i j i' j')]
    (hnb : ∀ i j i' j' : ℕ, nb i j i' j' ↔
      ((i' = i ∧ j' = j) ∨ ∃ d ∈ offs, (i' : ℤ) = i + d.1 ∧ (j' : ℤ) = j + d.2))
    (hoffs : ∀ d ∈ offs, d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1) (n : ℕ)
    (P : (Fin (Rp + 1) → Fin n → Fin q) → Prop) [DecidablePred P]
    (hP : ∀ B, P B ↔ SortedG rd cd B) :
    (((Finset.univ : Finset (Fin (Rp + 1) → Fin n → Fin q)).filter P).image (minNbG nb)).card =
      Nat.card {m : List (CD q Rp) // m.length = n ∧
        ∃ l : List (CD q Rp), l.length = n ∧ GoodL rd cd l ∧ outAux offs none l = m} := by
  set S := (Finset.univ : Finset (Fin (Rp + 1) → Fin n → Fin q)).filter P with hS
  set g : (Fin (Rp + 1) → Fin n → Fin q) → List (CD q Rp) := fun B => outAux offs none (List.ofFn (E B)) with hg
  have h1 : S.image (minNbG nb) = (S.image g).image Dec := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro B _
    exact minNbG_eq_Dec offs nb hnb hoffs B
  rw [h1, Finset.card_image_of_injOn]
  · have : ∀ m : List (CD q Rp), (m.length = n ∧
        ∃ l : List (CD q Rp), l.length = n ∧ GoodL rd cd l ∧ outAux offs none l = m) ↔ m ∈ S.image g := by
      intro m
      rw [Finset.mem_image]
      constructor
      · rintro ⟨hm, l, hl, hgood, rfl⟩
        subst hl
        refine ⟨E.symm (fun j => l.get j), ?_, ?_⟩
        · rw [hS, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, (hP _).2 ?_⟩
          rw [sorted_iff]
          simpa using hgood
        · simp [hg]
      · rintro ⟨B, hB, rfl⟩
        refine ⟨by simp [hg, outAux_length], List.ofFn (E B), by simp, ?_, rfl⟩
        have := (hP B).1 (Finset.mem_filter.1 hB).2
        rwa [sorted_iff] at this
    rw [Nat.card_congr (Equiv.subtypeEquivRight this)]
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  · intro m hm m' hm' h
    have l1 : ∀ x ∈ S.image g, x.length = n := by
      intro x hx
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.1 hx
      simp [hg, outAux_length]
    exact Dec_inj m m' (l1 m hm) (l1 m' hm') h

instance (cd : Bool) (c c' : CD q Rp) : Decidable (colrel cd c c') := by unfold colrel; infer_instance

def Lang (rd cd : Bool) (offs : List (ℤ × ℤ)) (t : ST q Rp) (m : List (CD q Rp)) : Prop :=
  ∃ u, ContU rd cd offs t u m

theorem lang_nil (rd cd : Bool) (offs : List (ℤ × ℤ)) (t : ST q Rp) : ¬ Lang rd cd offs t [] := by
  rintro ⟨u, h⟩
  cases u with
  | nil => simp [ContU] at h
  | cons c' u => simp [ContU] at h

theorem lang_single (rd cd : Bool) (offs : List (ℤ × ℤ)) (t : ST q Rp) (g : CD q Rp) :
    Lang rd cd offs t [g] ↔ wm offs t.1 t.2.1 none = g := by
  constructor
  · rintro ⟨u, h⟩
    cases u with
    | nil => simp only [ContU, List.cons.injEq, and_true] at h; exact h.symm
    | cons c' u =>
      simp only [ContU] at h
      exact absurd ⟨u, h.2⟩ (lang_nil _ _ _ _)
  · intro h
    exact ⟨[], by simp [ContU, h]⟩

theorem lang_cons (rd cd : Bool) (offs : List (ℤ × ℤ)) (t : ST q Rp) (g h : CD q Rp) (m : List (CD q Rp)) :
    Lang rd cd offs t (g :: h :: m) ↔ ∃ c', colrel cd t.2.1 c' ∧ okfl rd t.2.2 c' ∧
      wm offs t.1 t.2.1 (some c') = g ∧ Lang rd cd offs (nxt rd t c') (h :: m) := by
  constructor
  · rintro ⟨u, hu⟩
    cases u with
    | nil => simp [ContU] at hu
    | cons c' u =>
      simp only [ContU] at hu
      exact ⟨c', hu.1.1, hu.1.2.1, hu.1.2.2, u, hu.2⟩
  · rintro ⟨c', h1, h2, h3, u, hu⟩
    exact ⟨c' :: u, by simp only [ContU]; exact ⟨⟨h1, h2, h3⟩, hu⟩⟩

def init (rd : Bool) (c0 : CD q Rp) : ST q Rp := (none, c0, flnext rd (2 ^ Rp - 1) c0)

theorem lang0_iff (rd cd : Bool) (offs : List (ℤ × ℤ)) (n : ℕ) (m : List (CD q Rp)) :
    (m.length = n + 1 ∧ ∃ l : List (CD q Rp), l.length = n + 1 ∧ GoodL rd cd l ∧ outAux offs none l = m) ↔
    (m.length = n + 1 ∧ ∃ c0, okfl rd (2 ^ Rp - 1) c0 ∧ Lang rd cd offs (init rd c0) m) := by
  apply and_congr_right
  intro hm
  constructor
  · rintro ⟨l, hl, ⟨hlex, hch⟩, hout⟩
    cases l with
    | nil => simp at hl
    | cons c0 u =>
      have hlr : LexRest rd (2 ^ Rp - 1) (c0 :: u) := by
        intro i _
        exact hlex i
      rw [lexrest_cons] at hlr
      refine ⟨c0, hlr.1, u, ?_⟩
      rw [contU_iff]
      exact ⟨hch, hlr.2, hout⟩
  · rintro ⟨c0, hok, u, hu⟩
    rw [contU_iff] at hu
    obtain ⟨hch, hlr, hout⟩ := hu
    refine ⟨c0 :: u, ?_, ⟨?_, hch⟩, hout⟩
    · rw [← hout] at hm
      simpa [outAux_length] using hm
    · have : LexRest rd (2 ^ Rp - 1) (c0 :: u) := by
        rw [lexrest_cons]; exact ⟨hok, hlr⟩
      intro i
      refine this i ?_
      rw [Nat.testBit_two_pow_sub_one]
      simp

def pidx (p : Option (CD q Rp)) : ℕ := p.elim (q ^ (Rp + 1)) Fin.val

def idx (t : ST q Rp) : ℕ := t.2.2 + 2 ^ Rp * (t.2.1.val + q ^ (Rp + 1) * pidx t.1)

theorem idx_inj (t t' : ST q Rp) (h1 : t.2.2 < 2 ^ Rp) (h2 : t'.2.2 < 2 ^ Rp)
    (h : idx t = idx t') : t = t' := by
  obtain ⟨p, c, fl⟩ := t
  obtain ⟨p', c', fl'⟩ := t'
  simp only [idx] at h h1 h2
  have hF : 0 < 2 ^ Rp := by positivity
  have hM : 0 < q ^ (Rp + 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (NeZero.ne q))
  have e1 : fl = fl' := by
    have := congrArg (· % 2 ^ Rp) h
    simp only [Nat.add_mul_mod_self_left] at this
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
  subst e1
  have h3 : c.val + q ^ (Rp + 1) * pidx p = c'.val + q ^ (Rp + 1) * pidx p' := by
    have := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_left hF this
  have e2 : c = c' := by
    have := congrArg (· % q ^ (Rp + 1)) h3
    simp only [Nat.add_mul_mod_self_left] at this
    rw [Nat.mod_eq_of_lt c.2, Nat.mod_eq_of_lt c'.2] at this
    exact Fin.ext this
  subst e2
  have h4 : pidx p = pidx p' := by
    have := Nat.add_left_cancel h3
    exact Nat.eq_of_mul_eq_mul_left hM this
  have e3 : p = p' := by
    cases p with
    | none =>
      cases p' with
      | none => rfl
      | some x => simp only [pidx, Option.elim] at h4; have := x.2; omega
    | some x =>
      cases p' with
      | none => simp only [pidx, Option.elim] at h4; have := x.2; omega
      | some y => simp only [pidx, Option.elim] at h4; exact congrArg some (Fin.ext h4)
  rw [e3]

def allST (q Rp : ℕ) : List (ST q Rp) :=
  (none :: (List.finRange (q ^ (Rp + 1))).map some).flatMap (fun p =>
    (List.finRange (q ^ (Rp + 1))).flatMap (fun c => (List.range (2 ^ Rp)).map (fun fl => (p, c, fl))))

theorem mem_allST (t : ST q Rp) (h : t.2.2 < 2 ^ Rp) : t ∈ allST q Rp := by
  obtain ⟨p, c, fl⟩ := t
  simp only [allST, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_finRange, List.mem_range,
    Prod.mk.injEq]
  refine ⟨p, ?_, c, trivial, fl, h, rfl, rfl, rfl⟩
  cases p with
  | none => exact Or.inl rfl
  | some x => exact Or.inr ⟨x, trivial, rfl⟩

theorem allST_fl (t : ST q Rp) (h : t ∈ allST q Rp) : t.2.2 < 2 ^ Rp := by
  obtain ⟨p, c, fl⟩ := t
  simp only [allST, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at h
  obtain ⟨_, _, _, _, fl', hfl, _, _, rfl⟩ := h
  exact hfl

theorem flnext_lt (rd : Bool) (fl : ℕ) (c : CD q Rp) (h : fl < 2 ^ Rp) : flnext rd fl c < 2 ^ Rp :=
  lt_of_le_of_lt Nat.and_le_left h

def pairs (q Rp : ℕ) [NeZero q] (rd cd : Bool) (offs : List (ℤ × ℤ)) (X : ℕ) : List (ℕ × ℕ) :=
  (allST q Rp).flatMap (fun t => if X.testBit (idx t) then
    (List.finRange (q ^ (Rp + 1))).filterMap (fun c' =>
      if colrel cd t.2.1 c' ∧ okfl rd t.2.2 c' then
        some ((wm offs t.1 t.2.1 (some c')).val, idx (nxt rd t c')) else none) else [])

theorem mem_pairs (rd cd : Bool) (offs : List (ℤ × ℤ)) (X g k : ℕ) :
    (g, k) ∈ pairs q Rp rd cd offs X ↔ ∃ t : ST q Rp, t.2.2 < 2 ^ Rp ∧ X.testBit (idx t) = true ∧
      ∃ c', colrel cd t.2.1 c' ∧ okfl rd t.2.2 c' ∧ (wm offs t.1 t.2.1 (some c')).val = g ∧
        idx (nxt rd t c') = k := by
  unfold pairs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨t, ht, h⟩
    split_ifs at h with hb
    · rw [List.mem_filterMap] at h
      obtain ⟨c', _, h⟩ := h
      split_ifs at h with hc
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨t, allST_fl t ht, hb, c', hc.1, hc.2, h.1, h.2⟩
    · simp at h
  · rintro ⟨t, hfl, hb, c', h1, h2, h3, h4⟩
    refine ⟨t, mem_allST t hfl, ?_⟩
    rw [if_pos hb, List.mem_filterMap]
    exact ⟨c', List.mem_finRange _, by rw [if_pos ⟨h1, h2⟩, h3, h4]⟩

def maskOf (ps : List (ℕ × ℕ)) (g : ℕ) : ℕ :=
  bitsOfList (ps.filterMap (fun x => if x.1 = g then some x.2 else none))

theorem testBit_maskOf (ps : List (ℕ × ℕ)) (g k : ℕ) :
    (maskOf ps g).testBit k = true ↔ (g, k) ∈ ps := by
  unfold maskOf
  rw [testBit_bitsOfList, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    split_ifs at h with hg
    · simp only [Option.some.injEq] at h
      obtain ⟨a, b⟩ := x
      simp only at hg h
      subst hg; subst h
      exact hx
  · intro h
    exact ⟨(g, k), h, by simp⟩

def nextMasks (q Rp : ℕ) [NeZero q] (rd cd : Bool) (offs : List (ℤ × ℤ)) (X : ℕ) : List ℕ :=
  let ps := pairs q Rp rd cd offs X
  (List.range (q ^ (Rp + 1))).map (maskOf ps)

theorem nextMasks_getD (rd cd : Bool) (offs : List (ℤ × ℤ)) (X : ℕ) (g : CD q Rp) :
    (nextMasks q Rp rd cd offs X).getD g.val 0 = maskOf (pairs q Rp rd cd offs X) g.val := by
  unfold nextMasks
  simp [List.getD_eq_getElem?_getD, List.getElem?_range, g.2]

theorem sem_step (rd cd : Bool) (offs : List (ℤ × ℤ)) (X Y : ℕ) (g : CD q Rp)
    (hY : (nextMasks q Rp rd cd offs X).getD g.val 0 = Y) (t' : ST q Rp) (ht' : t'.2.2 < 2 ^ Rp) :
    Y.testBit (idx t') = true ↔ ∃ t : ST q Rp, t.2.2 < 2 ^ Rp ∧ X.testBit (idx t) = true ∧
      ∃ c', colrel cd t.2.1 c' ∧ okfl rd t.2.2 c' ∧ wm offs t.1 t.2.1 (some c') = g ∧ t' = nxt rd t c' := by
  rw [← hY, nextMasks_getD, testBit_maskOf, mem_pairs]
  constructor
  · rintro ⟨t, h1, h2, c', h3, h4, h5, h6⟩
    refine ⟨t, h1, h2, c', h3, h4, Fin.ext h5, ?_⟩
    exact (idx_inj _ _ (flnext_lt _ _ _ h1) ht' h6).symm
  · rintro ⟨t, h1, h2, c', h3, h4, h5, h6⟩
    exact ⟨t, h1, h2, c', h3, h4, by rw [h5], by rw [h6]⟩

def finLetters (q Rp : ℕ) [NeZero q] (offs : List (ℤ × ℤ)) (X : ℕ) : List ℕ :=
  ((allST q Rp).filter (fun t => X.testBit (idx t))).map (fun t => (wm offs t.1 t.2.1 none).val)

theorem mem_finLetters (offs : List (ℤ × ℤ)) (X : ℕ) (g : CD q Rp) :
    g.val ∈ finLetters q Rp offs X ↔ ∃ t : ST q Rp, t.2.2 < 2 ^ Rp ∧ X.testBit (idx t) = true ∧
      wm offs t.1 t.2.1 none = g := by
  unfold finLetters
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ⟨ht, hb⟩, h⟩
    exact ⟨t, allST_fl t ht, hb, Fin.ext h⟩
  · rintro ⟨t, h1, h2, h3⟩
    exact ⟨t, ⟨mem_allST t h1, h2⟩, by rw [h3]⟩

def accCnt (q Rp : ℕ) [NeZero q] (offs : List (ℤ × ℤ)) (X : ℕ) : ℕ :=
  (Finset.univ.filter (fun g : CD q Rp => g.val ∈ finLetters q Rp offs X)).card

def PK (q Rp : ℕ) [NeZero q] (rd cd : Bool) (offs : List (ℤ × ℤ)) (X : ℕ) (m : List (CD q Rp)) : Prop :=
  ∃ t : ST q Rp, t.2.2 < 2 ^ Rp ∧ X.testBit (idx t) = true ∧ Lang rd cd offs t m

theorem PK_cons (rd cd : Bool) (offs : List (ℤ × ℤ)) (X Y : ℕ) (g h : CD q Rp) (m : List (CD q Rp))
    (hY : (nextMasks q Rp rd cd offs X).getD g.val 0 = Y) :
    PK q Rp rd cd offs X (g :: h :: m) ↔ PK q Rp rd cd offs Y (h :: m) := by
  constructor
  · rintro ⟨t, h1, h2, hl⟩
    rw [lang_cons] at hl
    obtain ⟨c', c1, c2, c3, hl⟩ := hl
    refine ⟨nxt rd t c', flnext_lt _ _ _ h1, ?_, hl⟩
    rw [sem_step rd cd offs X Y g hY _ (flnext_lt _ _ _ h1)]
    exact ⟨t, h1, h2, c', c1, c2, c3, rfl⟩
  · rintro ⟨t', h1, h2, hl⟩
    rw [sem_step rd cd offs X Y g hY _ h1] at h2
    obtain ⟨t, t1, t2, c', c1, c2, c3, rfl⟩ := h2
    refine ⟨t, t1, t2, ?_⟩
    rw [lang_cons]
    exact ⟨c', c1, c2, c3, hl⟩

theorem PK_single (rd cd : Bool) (offs : List (ℤ × ℤ)) (X : ℕ) (g : CD q Rp) :
    PK q Rp rd cd offs X [g] ↔ g.val ∈ finLetters q Rp offs X := by
  rw [mem_finLetters]
  constructor
  · rintro ⟨t, h1, h2, hl⟩
    exact ⟨t, h1, h2, (lang_single _ _ _ _ _).1 hl⟩
  · rintro ⟨t, h1, h2, h3⟩
    exact ⟨t, h1, h2, (lang_single _ _ _ _ _).2 h3⟩

instance finLen (C : Type) [Fintype C] (n : ℕ) (P : List C → Prop) :
    Finite {l : List C // l.length = n ∧ P l} := by
  have : Finite {l : List C // l.length = n} := inferInstanceAs (Finite (List.Vector C n))
  exact Finite.of_injective (fun x : {l : List C // l.length = n ∧ P l} =>
    (⟨x.1, x.2.1⟩ : {l : List C // l.length = n})) (fun x y h => by
    simp only [Subtype.mk.injEq] at h
    exact Subtype.ext h)

theorem card_succ {C : Type} [Fintype C] (n : ℕ) (P : List C → Prop) (Q : C → List C → Prop)
    (h : ∀ g m', m'.length = n + 1 → (P (g :: m') ↔ Q g m')) :
    Nat.card {m : List C // m.length = n + 2 ∧ P m} =
      ∑ g : C, Nat.card {m : List C // m.length = n + 1 ∧ Q g m} := by
  have e : {m : List C // m.length = n + 2 ∧ P m} ≃ Σ g : C, {m : List C // m.length = n + 1 ∧ Q g m} :=
    { toFun := fun x => match x with
        | ⟨[], hl, _⟩ => absurd hl (by simp)
        | ⟨g :: m', hl, hp⟩ => ⟨g, ⟨m', by simpa using hl, (h g m' (by simpa using hl)).1 hp⟩⟩
      invFun := fun p => ⟨p.1 :: p.2.1, by simp [p.2.2.1], (h p.1 p.2.1 p.2.2.1).2 p.2.2.2⟩
      left_inv := by
        rintro ⟨l, hl, hp⟩
        cases l with
        | nil => simp at hl
        | cons g m' => rfl
      right_inv := by
        rintro ⟨g, m', hl⟩
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]

def stepV (NX : List (List ℕ)) (v : List ℕ) : List ℕ :=
  NX.map (fun row => (row.map (fun j => v.getD j 0)).sum)

def iterV (NX : List (List ℕ)) (ac : List ℕ) : ℕ → List ℕ
  | 0 => ac
  | n + 1 => stepV NX (iterV NX ac n)

theorem sum_map_getD (f : ℕ → ℕ) (row : List ℕ) :
    (row.map f).sum = ∑ i ∈ Finset.range row.length, f (row.getD i 0) := by
  induction row with
  | nil => simp
  | cons a row ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Finset.sum_range_succ', ih]
    simp [add_comm]

theorem iterV_succ (NX : List (List ℕ)) (ac : List ℕ) (n k : ℕ) (hk : k < NX.length) :
    (iterV NX ac (n + 1)).getD k 0 = ((NX.getD k []).map (fun j => (iterV NX ac n).getD j 0)).sum := by
  simp [iterV, stepV, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]

theorem count_PK (rd cd : Bool) (offs : List (ℤ × ℤ)) (Ms : List ℕ) (NX : List (List ℕ)) (ac : List ℕ)
    (hN : NX.length = Ms.length)
    (hrow : ∀ k < Ms.length, (NX.getD k []).length = q ^ (Rp + 1) ∧ ∀ j ∈ NX.getD k [], j < Ms.length)
    (hstep : ∀ k < Ms.length, nextMasks q Rp rd cd offs (Ms.getD k 0) =
      (NX.getD k []).map (fun j => Ms.getD j 0))
    (hacc : ∀ k < Ms.length, ac.getD k 0 = accCnt q Rp offs (Ms.getD k 0)) :
    ∀ (n k : ℕ), k < Ms.length →
      Nat.card {m : List (CD q Rp) // m.length = n + 1 ∧ PK q Rp rd cd offs (Ms.getD k 0) m} =
        (iterV NX ac n).getD k 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    simp only [iterV]
    rw [hacc k hk]
    have e : {m : List (CD q Rp) // m.length = 0 + 1 ∧ PK q Rp rd cd offs (Ms.getD k 0) m} ≃
        {g : CD q Rp // g.val ∈ finLetters q Rp offs (Ms.getD k 0)} :=
      { toFun := fun x => match x with
          | ⟨[], hl, _⟩ => absurd hl (by simp)
          | ⟨[g], _, hp⟩ => ⟨g, (PK_single _ _ _ _ _).1 hp⟩
          | ⟨_ :: _ :: _, hl, _⟩ => absurd hl (by simp)
        invFun := fun g => ⟨[g.1], by simp, (PK_single _ _ _ _ _).2 g.2⟩
        left_inv := by
          rintro ⟨l, hl, hp⟩
          match l, hl, hp with
          | [], hl, _ => simp at hl
          | [g], _, _ => rfl
          | _ :: _ :: _, hl, _ => simp at hl
        right_inv := by
          rintro ⟨g, hg⟩
          rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  | succ n ih =>
    intro k hk
    have hk' : k < NX.length := by rw [hN]; exact hk
    obtain ⟨hlen, hlt⟩ := hrow k hk
    rw [card_succ n (PK q Rp rd cd offs (Ms.getD k 0))
      (fun g m' => PK q Rp rd cd offs (Ms.getD ((NX.getD k []).getD g.val 0) 0) m')]
    · rw [iterV_succ NX ac n k hk', sum_map_getD, hlen]
      rw [← Fin.sum_univ_eq_sum_range (fun i => (iterV NX ac n).getD ((NX.getD k []).getD i 0) 0)]
      apply Finset.sum_congr rfl
      intro g _
      have hj : (NX.getD k []).getD g.val 0 < Ms.length := by
        apply hlt
        have : g.val < (NX.getD k []).length := by rw [hlen]; exact g.2
        rw [List.getD_eq_getElem _ _ this]
        exact List.getElem_mem _
      exact ih _ hj
    · intro g m' hm'
      cases m' with
      | nil => simp at hm'
      | cons h m =>
        apply PK_cons rd cd offs _ _ g h m
        have hg : g.val < (NX.getD k []).length := by rw [hlen]; exact g.2
        rw [hstep k hk, List.getD_eq_getElem _ _ (by simpa using hg), List.getElem_map,
          List.getD_eq_getElem _ _ hg]

def initMask (q Rp : ℕ) [NeZero q] (rd : Bool) : ℕ :=
  bitsOfList (((List.finRange (q ^ (Rp + 1))).filter (fun c0 => decide (okfl rd (2 ^ Rp - 1) c0))).map
    (fun c0 => idx (init rd c0)))

theorem PK_init (rd cd : Bool) (offs : List (ℤ × ℤ)) (m : List (CD q Rp)) :
    PK q Rp rd cd offs (initMask q Rp rd) m ↔ ∃ c0, okfl rd (2 ^ Rp - 1) c0 ∧ Lang rd cd offs (init rd c0) m := by
  constructor
  · rintro ⟨t, h1, h2, hl⟩
    unfold initMask at h2
    rw [testBit_bitsOfList, List.mem_map] at h2
    obtain ⟨c0, hc0, he⟩ := h2
    rw [List.mem_filter] at hc0
    have := idx_inj _ _ (flnext_lt _ _ _ (by
      have : 2 ^ Rp - 1 < 2 ^ Rp := Nat.sub_lt (by positivity) one_pos
      exact this)) h1 he
    subst this
    exact ⟨c0, by simpa using hc0.2, hl⟩
  · rintro ⟨c0, hok, hl⟩
    have hlt : 2 ^ Rp - 1 < 2 ^ Rp := Nat.sub_lt (by positivity) one_pos
    refine ⟨init rd c0, flnext_lt _ _ _ hlt, ?_, hl⟩
    unfold initMask
    rw [testBit_bitsOfList, List.mem_map]
    exact ⟨c0, List.mem_filter.2 ⟨List.mem_finRange _, by simpa using hok⟩, rfl⟩

theorem a_eq (rd cd : Bool) (offs : List (ℤ × ℤ)) (nb : ℕ → ℕ → ℕ → ℕ → Prop)
    [∀ i j i' j', Decidable (nb i j i' j')]
    (hnb : ∀ i j i' j' : ℕ, nb i j i' j' ↔
      ((i' = i ∧ j' = j) ∨ ∃ d ∈ offs, (i' : ℤ) = i + d.1 ∧ (j' : ℤ) = j + d.2))
    (hoffs : ∀ d ∈ offs, d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1) (n : ℕ)
    (P : (Fin (Rp + 1) → Fin (n + 1) → Fin q) → Prop) [DecidablePred P]
    (hP : ∀ B, P B ↔ SortedG rd cd B)
    (Ms : List ℕ) (NX : List (List ℕ)) (ac : List ℕ)
    (hN : NX.length = Ms.length)
    (hrow : ∀ k < Ms.length, (NX.getD k []).length = q ^ (Rp + 1) ∧ ∀ j ∈ NX.getD k [], j < Ms.length)
    (hstep : ∀ k < Ms.length, nextMasks q Rp rd cd offs (Ms.getD k 0) =
      (NX.getD k []).map (fun j => Ms.getD j 0))
    (hacc : ∀ k < Ms.length, ac.getD k 0 = accCnt q Rp offs (Ms.getD k 0))
    (k0 : ℕ) (hk0 : k0 < Ms.length) (hinit : Ms.getD k0 0 = initMask q Rp rd) :
    (((Finset.univ : Finset (Fin (Rp + 1) → Fin (n + 1) → Fin q)).filter P).image (minNbG nb)).card =
      (iterV NX ac n).getD k0 0 := by
  rw [card_eq rd cd offs nb hnb hoffs (n + 1) P hP, ← count_PK rd cd offs Ms NX ac hN hrow hstep hacc n k0 hk0]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro m
  rw [lang0_iff, hinit, PK_init]

theorem minNbG_transpose (nb : ℕ → ℕ → ℕ → ℕ → Prop) [∀ i j i' j', Decidable (nb i j i' j')]
    {n k : ℕ} (A : Fin n → Fin k → Fin q) (i : Fin n) (j : Fin k) :
    minNbG nb A i j =
      minNbG (fun x y x' y' => nb y x y' x') (fun a b => A b a) j i := by
  unfold minNbG
  apply le_antisymm
  · apply Finset.le_inf
    intro p hp
    have hp' := (Finset.mem_filter.1 hp).2
    exact Finset.inf_le (f := fun p : Fin n × Fin k => A p.1 p.2)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp'⟩ : (p.2, p.1) ∈ _) |> fun h => by simpa using h
  · apply Finset.le_inf
    intro p hp
    have hp' := (Finset.mem_filter.1 hp).2
    exact Finset.inf_le (f := fun p : Fin k × Fin n => A p.2 p.1)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp'⟩ : (p.2, p.1) ∈ _) |> fun h => by simpa using h

theorem card_transpose (n k : ℕ) (PA : (Fin n → Fin k → Fin q) → Prop) [DecidablePred PA]
    (PB : (Fin k → Fin n → Fin q) → Prop) [DecidablePred PB]
    (hP : ∀ A, PA A ↔ PB ((Equiv.piComm (fun _ _ => Fin q)) A))
    (f : (Fin n → Fin k → Fin q) → (Fin n → Fin k → Fin q))
    (g : (Fin k → Fin n → Fin q) → (Fin k → Fin n → Fin q))
    (hf : ∀ A, f A = (Equiv.piComm (fun _ _ => Fin q)).symm (g ((Equiv.piComm (fun _ _ => Fin q)) A))) :
    (((Finset.univ : Finset (Fin n → Fin k → Fin q)).filter PA).image f).card =
      (((Finset.univ : Finset (Fin k → Fin n → Fin q)).filter PB).image g).card := by
  set T := Equiv.piComm (fun (_ : Fin n) (_ : Fin k) => Fin q) with hT
  have h1 : ((Finset.univ : Finset (Fin n → Fin k → Fin q)).filter PA).image T =
      (Finset.univ : Finset (Fin k → Fin n → Fin q)).filter PB := by
    ext B
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact (hP A).1 hA
    · intro hB
      exact ⟨T.symm B, (hP _).2 (by simpa using hB), by simp⟩
  have h2 : ((Finset.univ : Finset (Fin n → Fin k → Fin q)).filter PA).image f =
      ((((Finset.univ : Finset (Fin n → Fin k → Fin q)).filter PA).image T).image g).image T.symm := by
    rw [Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro A _
    exact hf A
  rw [h2, Finset.card_image_of_injective _ T.symm.injective, h1]

theorem rec_iterV (Ms : List ℕ) (NX : List (List ℕ)) (ac : List ℕ) (M : ℕ)
    (hN : NX.length = Ms.length)
    (hrow : ∀ k < Ms.length, (NX.getD k []).length = M ∧ ∀ j ∈ NX.getD k [], j < Ms.length)
    (m n0 : ℕ) (c : ℕ → ℤ)
    (h0 : ∀ k < Ms.length, ∑ j ∈ Finset.range (m + 1), c j * ((iterV NX ac (n0 + j)).getD k 0 : ℤ) = 0) :
    ∀ n, ∀ k < Ms.length, ∑ j ∈ Finset.range (m + 1), c j * ((iterV NX ac (n0 + n + j)).getD k 0 : ℤ) = 0 := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    intro k hk
    have hk' : k < NX.length := by rw [hN]; exact hk
    have e : ∀ j, ((iterV NX ac (n0 + (n + 1) + j)).getD k 0 : ℤ) =
        ∑ i ∈ Finset.range (NX.getD k []).length,
          ((iterV NX ac (n0 + n + j)).getD ((NX.getD k []).getD i 0) 0 : ℤ) := by
      intro j
      rw [show n0 + (n + 1) + j = (n0 + n + j) + 1 by omega, iterV_succ NX ac _ k hk', sum_map_getD]
      push_cast
      rfl
    simp only [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' : i < (NX.getD k []).length := Finset.mem_range.1 hi
    have hj : (NX.getD k []).getD i 0 < Ms.length := by
      apply (hrow k hk).2
      rw [List.getD_eq_getElem _ _ hi']
      exact List.getElem_mem _
    exact ih _ hj
end K54

open K54

def offs : List (ℤ × ℤ) := [(0, -1), (0, 1), (-1, -1), (1, 1)]
def Ms : List ℕ := [33549450369470278067177577782146660189537401544348339897078650225433581930907009282539034059054291107418587512763945700048398660605052955057000085171426799661350912, 6243497115895597673817090801213052790000137580254908821306823229508352129100125526906519386393947448941437232868791758590482787105402979247718402, 799167629066964724696687218788402114858159993622890732769051767262647877080397490444818764491275986490840637556690126100905356607976730831729197056, 6393341034768566358436310262111493419283363098581821916593474522007808302831710473088206781644033623156414689953909020202321986014979407765540175872, 204586913041142969522351928009830941403688958403295943472065819147222988031032419543544744606886142195498842308170604598315482428484206043819969347584, 818347652164571878089407712028994766102408199254560097166876431655278554713949542947223972618420602649189017316881122177899635603968532513823773425664, 6546781216554429382193369684519846065613256334705012911875003566991106344466524020495577816495961720564808690978489847616606998775366519530526510940160, 52374249738532600197722093570516720999344373342033931146869388052594963471950253542731051945276778658735197596059863224251914610291578413428369201823744, 209496998954130400790888374279422660122216498972328063355346468051066235155943889293785612600009491469995545000938696055248797301775948805613383374077952, 837987995816521603118126076849215209829533257896311970024283287161307561856182419726352494892950595672095239334144561373447531606712159101607620894523392, 6703903964971298549787012499102923063739682910296196688861780721860882015036773488400937149083451713845015929093243025426876941405973284973216824503042048, 310699045461408305446387715, 1242794632029770270178803712, 39402006196394479212279040100143613805195531359702762863371864389254409679437933164378588004034460498924505550290944, 663648305581921784528249570639039688467876107363498783458955756976303617357935172731678785600906203857422109816919557144576, 131819136453350807501867898314786788567163445471336252571648, 105725274770547830968309808439930120374662318200280318081788542976, 422926809992439622372367799692850624752419665949142063762070568960, 39402006196394479212279040100143621423388666461209892170954110080849243161689311717903896102917740273435166390616064, 663648305581921784528249570639039688467876107363498783458955756976303617357935172644566499669145957210798210314386895011840, 663638218668335507541571227204774051702741977307470699551662733779019968229057258921533903213000312571252657791860188643328, 846151640051518206658451594281946930982844610376328893895127369191973516982980803410228927950037884489382548877092565507112960, 43322963970637732180912721627235691242613578738674826103279192041992042313166651888933583726851467431072291129347675180094193664, 173291855882550928723650886508942731595656878690479266990902609268716378585408445733034804484880747502105949194882106611594166272, 2850304445556197675646609781299090047141033605421026846061988857542570067422426778519848019337671295811863380772949712376011564253184, 11401217782224790702586439125196360188530759624247843164210533216011381017899039855917569377820262658125231339876476340909937474404352, 49127701826180931895085499241899698635862204014203013708781956979911053692954732650528127999541248, 546812681195752981093125556779405341338292357723303109106442651602488249799843980805878294255763456, 35975899921230980132078916631630636217328930799331558154331074934230906930831335185180344735675189297152, 15310755073481083470607515589823349557472186016252487054980394244869670994395631462564592239161376768, 143903599684923920528315666526522544869315723197326232617324299736923627723325340740721378942700757188608, 6719234226533412631672326841705332834364936491703948604699967302891375613540482836142632479814821347328, 663648344983927980922728782918079788611482294250102952417273117342351330008823461802945989259422928102346802500389614649344, 663648305581921784528249570639039688467868489170363681951826449394057925763101690305735377845156673217431161693761624342528, 663638218668335507541571227204774051702734388757110442797479454630946438858328187019818855792995422679027115196996105797632, 661055968790248598951915308032771039828404682964281219284648795274405791236311345825189210439715284847591212025023358304256, 846151640051518206658451594281946930980357994194279960684350457951239412782478522656242189362835564604916751392029898629447680, 2850347768520168313378790694020717282815523507815642186409240047615277807882117603385453689075150863465025936605994143770995261964288, 11401391074080673253515162776082869131262094031262568745636960190461111231528470413541814756300603453860103746423976575083981047857152, 2850304445556197675646609781299090047132657313486339439275253008871830704424183140485093689475055486284118164868322871840185434243072, 11401217782224790702586439125196360188530629253945357757101012035487322817696732561940374757900221945136472659473291487360741736972288, 2839213766779714416208296124562517712318911565184836172974571090549372219192960637992933791850638927971728600024477257552869537611776, 11356855067118857664833184498250070849275646260739344691898284362197488876771842551971735167402555711886914400097909030211478150447104, 15263613210207744701535799965648095221426468574433679265911294182793425050381356389850012064989034876776012953731589736604226634200907776, 186070713419675363980626894819329160794532188335953423432061490990243657757029868371504908982723472783555205531204141550984858016925351936, 12241964377307281547013404663953304146993861734999047634442189615230110731150509099898050971791342721375664082308982880922395778649552754573312, 12194330274671844653834364178879555881830461494785043558043581873536608354764709453594945715091765512343073949692994620685343654997219864477696, 3721414268393507279612537896386583215890643766719068468641229819804873155140597367430098179654469455671104110624082831019697160338507038720, 48967857509229126188053618655813216587975446939996190537768758460920442924602036399592203887165370885502656329235931523689583114598211018293248, 48777321098687378615337456715518223527321845979140174232174327494146433419058837814379782860367062049372295798771978482741374619988879457910784, 195871430036916504752214474623252866351901787759984762151075033843681771698408145598368815548661483542010625316943726094758332458392844073172992, 195109284394749514461349826862072894109287383916560696928697309976585733676235351257519131441468248197489183195087913930965498479955517831643136, 6243497100631984462763194459586332611497196285329942301718313919250743477639531240240612206126983942319653862242813245790895951358576570612580352, 799167628880894011233688890827050574271641124522232614619944181664095165137859998750798362384253944616915694367080095461234681773897801038410285056, 204586912993508866875824356051724947013540127877691549342705710506008362275292159680204380770369009821930417757972504438076078534117837065833032974336, 52374249726338269920211035149241586435466272736689036631732661889538140742474792878132321477214466514414186946040961136147476104734166288853256441430016, 6393341031047152089869511126616404594173128996177860916959553453312761321102879990006386899074031556935325554936640763689877454191182408307282280448, 818347651974035467503297424206899788054160511510766197370822842024033449101168638720817523081476039287721671031890017752304314136471348263332131897344, 209496998905353079680844140596966345741865090946756146526930647558152562969899171512529285908857866057656747784163844544589904418936665155413025765720064, 6546781215792283740026379393655198304433284092086129578966582736192267592809349109766540184651808314301773368255120142018434513091770786106657055178752, 837987995621412318723376562387865382967460363787024586107722590232610251879596686050117143635431464230626991136655378178359617675746660621652103062880256, 663648344983927980922728782918079788611489912559030143161718620348168006612344852082499664047734271944304170647197891690499, 2850348614671808364896997352472311564770830909909688490430250183191241888440037906208863118970863330389719069722212840735279503376384, 11401391074080673253515162776082869131262224910824048236368002938096591534075317971882685469331551414124548034123960181595028255145984, 87452568298681185110087274109964430344193, 663648344983927980922728782918079788611489912559030143161718620348168006612344852082499664047733961245258709238892445302784, 39402006196394479212279040100143613805195531359702762863371864389254409679350820878446827757387836599421972888158208, 846151640051518206658451594281946930982844610376328893895127369192105336119434154217730795848352671277949712322563901759684608, 2850347768520168313378790694020717282823899927065078114101356288063978421741266854967950932867222267871923899477652499833447316979712, 11401391074080673253515162776082869131262224910824048236368002938097014460885310410008480160504399676508727185088435511531115401707520, 7618308927190744445503005816676603521390279553674788311033142911906738502830653441, 663648344983927980922728782918079788611489912559030143161718620348168006612344851995047095749052776135171435128928014958592, 72340190001102849, 2486616182048933210776911240734104200509588262173393101793338308629378900160946540380160, 8376419249435927692116240448594888584403319835298511480130002295790219570088404773439071584256, 130879561479490731042747635480302546847558340870713030947960264444287699983606511047207288832, 39402006196394479212279040100143613805195531359702762863371864389254409679350480596079906818924373224814541119946752, 2850347768520168313378790694020717282823899927065078114101356288063872696466496307136982623058782337751549237159452219515365528436736, 11401391074080673253515162776082869131262224910824048236368002938096591534075317970386107792704706825883974765422486369467353331138560, 340282366920938463463374607431768211456, 87112285931760246646623899502532662132736, 10086913586276986678343434265636765134130056028083907293023197283649128877913723032596456145644639545552522526706368512, 43322963970637732180912721627235682866321644051268039367430521302629044069528617134603721111041939685856386502507139353964183552, 173291855882550928723650886508942731465286576205072157469722085210516176278114468538414884444167758743425546010028557415856734208, 663648344983927980922728782918079788611489912559030143161718620348168006612344852082499664047733961245258709238892445302785, 846151640051518206658451594281946930982844610376328893895127369191973516982988110918415582464628902913546130292190845169827840, 2850347768520168313378790694020717282823899927065078114101356288063872696466520923220752200555280865760816156176082548544434333548544, 39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306816, 310699045461408305446387713, 10086913586276986678343434265636765134100413253239154346994763111486904773503285916522052161250538404046496765518544896, 131819136450427804227206092478379418901730879432024387485696, 422926809992436629217014546003674143605882263001517808412222554112, 43322963970637732180912721627235682866194329302747133987038743447103457934462900359999600095377180907771737671271930809827721216, 173291855882550928723650886508942731464777317210988535948154973788413831737851601439998400381508723631086950685087723239310884864, 15263613210207744701535799965648095221471324302188018377641589638622985644788013184819501773157922750540279567972983188154708838026575872, 186070713419675363980626894819329160795079001017149176413154616547023063098368160729228212091829915435157693781003985531790736311181115392, 12241964377307281547013404663953304147029837634920278614574268531861741367367838030697382529945673796309894989239814216107576123385227943870464, 3721414268393507279612537896386583215901580020342983528263092330940461261967363214584564241836598308703153875620079710635814726223622307840, 48967857509229126188053618655813216588119350539681114458297074127446965469471352122789530119782695185239579956959256864430304493540911775481856, 195871430036916504752214474623252866351904027504726939955285591285962340142686267243866050198196383531111589108814906255703713335886115680288768, 2, 115792089237316195423570985008687907853269984665640564039457584007913129639936, 29642774844752946028434172162224104410437116074403984394101141506025761187823616, 7588550360256754183279148073529370729071901715047420004889892225542594864082845696, 2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280137831435903171972747493376, 2923003274661805836407369665432566039311865085952, 24616083769577496498528009266919016630329029068805111808, 2993155353253689176481146537402947624255349848014848, 2486616182048933210776911240734104200502280753986738587202319884465797485062666877665280, 127314748520905380391777855525586135065716774604121015664758778084648831235208544136462336, 8376291934687406786735848670739362998243638034754329862615809527745215904626840535826130010112, 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849344, 130370302485407109521180524058200202307293977194619920040712988758680403184853549195737432064, 11090678776483259438313656736572334813745748301503266300681918322458485231222502492159897624416558312389564843845614287315896631296, 44362715105933037753254626946289339254982993206013065202727673289833940924890009968639590497666233249558259375382457149263586525184, 4271974071841820164790043412339104229205409044713305539894083215644439451561281100045924173873152, 4374501449566023848745004454235242730706338861786424872851541212819905998398751846447026354046107648, 4479489484355608421114884561136888556243290994469299069799978201927583742360321890761754986543214231552, 47634102635436893179040485073748265163400240214004076398607741693502376385799646303105256699577209032590132615988260237052123652332890095616, 190536410541747572716161940294993060653600960856016305594430966774009505543198585212421026798308836130360530463953040948208494609331560382464, 762145642166990290864647761179972242614403843424065222377723867096038022172794340849684107193235344521442121855812163792833978437326241529856, 39402006196394479212279040100143613805195531359702762863371864389254409679350820878446827757387836671762162889261057, 1, 663648344983927980922728782918079788611489912559030143161718620348168006612344852082499664047733961245258781579082446405633, 87452568298681185110087274109964430344192, 7307508186654514591018424163581415098279662714880, 1496577676626844588240573268701473812127674924007424, 663648344983927980922728782918079788611489912559030143161718620348168006612344852082499664047734271944304170647197891690497, 846151640051518206658451594281946930982844610376328893895127369192105336119431231214456134042516263908284279756524589894598656, 11401391074080673253515162776082869131262224910824048236368002938097014460885310407015324807250710500027580647685487887275765553692672, 7618308927190744445503005816676603521390192101106489629848032824632628538400309248, 8376419249435927692116240448594888584378703751528933983631474286523300553458075744370266472448, 130879561479490731042747635480302546847556844293036404103372023871018998509794383372283281408, 7618193135101507129307582245691594833482338831121823989283993367048620625270669312, 44855727754339111730295455829560594406656794969489708168887873764266614241393451550482203825668096, 10936253623915059621862511135588106826765847154466062182128853032049764995996879616117565885115269120, 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776, 7618308927190744445503005816676603521390279553674788311033142911906738502830653440, 0]
def NX : List (List ℕ) := [[1, 138, 138, 138, 2, 3, 138, 138, 4, 5, 6, 138, 7, 8, 9, 10], [11, 12, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [13, 138, 138, 138, 14, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [15, 138, 138, 138, 16, 17, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [18, 138, 138, 138, 19, 138, 138, 138, 20, 138, 138, 138, 138, 138, 138, 138], [21, 138, 138, 138, 22, 23, 138, 138, 24, 25, 138, 138, 138, 138, 138, 138], [26, 138, 138, 138, 27, 29, 138, 138, 28, 30, 31, 138, 138, 138, 138, 138], [32, 138, 138, 138, 33, 138, 138, 138, 34, 138, 138, 138, 35, 138, 138, 138], [36, 138, 138, 138, 37, 38, 138, 138, 39, 40, 138, 138, 41, 42, 138, 138], [43, 138, 138, 138, 44, 47, 138, 138, 45, 48, 50, 138, 46, 49, 51, 138], [52, 138, 138, 138, 53, 56, 138, 138, 54, 57, 59, 138, 55, 58, 60, 10], [61, 12, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [62, 63, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [64, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [65, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [11, 12, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [66, 138, 138, 138, 14, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [67, 138, 138, 138, 68, 69, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [70, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [65, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [71, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [72, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [66, 138, 138, 138, 14, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [73, 138, 138, 138, 74, 75, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [76, 138, 138, 138, 19, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [21, 138, 138, 138, 77, 78, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [11, 12, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [79, 138, 138, 138, 80, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [76, 138, 138, 138, 81, 138, 138, 138, 20, 138, 138, 138, 138, 138, 138, 138], [15, 138, 138, 138, 16, 17, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [21, 138, 138, 138, 82, 83, 138, 138, 24, 25, 138, 138, 138, 138, 138, 138], [26, 138, 138, 138, 27, 29, 138, 138, 28, 30, 31, 138, 138, 138, 138, 138], [84, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [65, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [71, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [32, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [72, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [66, 138, 138, 138, 14, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [85, 138, 138, 138, 86, 63, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [76, 138, 138, 138, 19, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [21, 138, 138, 138, 77, 78, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [87, 138, 138, 138, 33, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [36, 138, 138, 138, 37, 38, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [88, 12, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [79, 138, 138, 138, 80, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [76, 138, 138, 138, 81, 138, 138, 138, 20, 138, 138, 138, 138, 138, 138, 138], [87, 138, 138, 138, 89, 138, 138, 138, 34, 138, 138, 138, 138, 138, 138, 138], [90, 138, 138, 138, 16, 91, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [21, 138, 138, 138, 82, 83, 138, 138, 24, 25, 138, 138, 138, 138, 138, 138], [36, 138, 138, 138, 92, 93, 138, 138, 39, 40, 138, 138, 138, 138, 138, 138], [94, 138, 138, 138, 95, 97, 138, 138, 96, 98, 99, 138, 138, 138, 138, 138], [43, 138, 138, 138, 44, 47, 138, 138, 45, 48, 50, 138, 138, 138, 138, 138], [100, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [79, 138, 138, 138, 80, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [101, 138, 138, 138, 102, 138, 138, 138, 103, 138, 138, 138, 138, 138, 138, 138], [87, 138, 138, 138, 89, 138, 138, 138, 104, 138, 138, 138, 35, 138, 138, 138], [105, 138, 138, 138, 106, 107, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [108, 138, 138, 138, 109, 111, 138, 138, 110, 112, 138, 138, 138, 138, 138, 138], [36, 138, 138, 138, 92, 93, 138, 138, 113, 114, 138, 138, 41, 42, 138, 138], [115, 138, 138, 138, 27, 116, 138, 138, 28, 30, 117, 138, 138, 138, 138, 138], [43, 138, 138, 138, 44, 47, 138, 138, 118, 119, 120, 138, 46, 49, 51, 138], [61, 12, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [121, 138, 138, 138, 14, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [85, 138, 138, 138, 86, 63, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [64, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [84, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [122, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [11, 12, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [66, 138, 138, 138, 14, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [67, 138, 138, 138, 68, 69, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [70, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [84, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [123, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [72, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [66, 138, 138, 138, 14, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [73, 138, 138, 138, 74, 75, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [122, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [66, 138, 138, 138, 14, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [85, 138, 138, 138, 86, 63, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [122, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [124, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [124, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [79, 138, 138, 138, 80, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [125, 138, 138, 138, 106, 126, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [84, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [72, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [66, 138, 138, 138, 14, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [122, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [127, 12, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [124, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [88, 12, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [128, 138, 138, 138, 68, 129, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [79, 138, 138, 138, 80, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [125, 138, 138, 138, 106, 126, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [88, 12, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [79, 138, 138, 138, 80, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [76, 138, 138, 138, 81, 138, 138, 138, 20, 138, 138, 138, 138, 138, 138, 138], [90, 138, 138, 138, 16, 91, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [21, 138, 138, 138, 82, 83, 138, 138, 24, 25, 138, 138, 138, 138, 138, 138], [94, 138, 138, 138, 95, 97, 138, 138, 96, 98, 99, 138, 138, 138, 138, 138], [100, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [122, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [124, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [130, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [130, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [100, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [66, 138, 138, 138, 14, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [105, 138, 138, 138, 106, 107, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [72, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [79, 138, 138, 138, 80, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [76, 138, 138, 138, 19, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [125, 138, 138, 138, 106, 126, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [108, 138, 138, 138, 131, 132, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [101, 138, 138, 138, 133, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [108, 138, 138, 138, 131, 132, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [100, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [105, 138, 138, 138, 106, 107, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [115, 138, 138, 138, 27, 116, 138, 138, 28, 30, 117, 138, 138, 138, 138, 138], [101, 138, 138, 138, 102, 138, 138, 138, 103, 138, 138, 138, 138, 138, 138, 138], [108, 138, 138, 138, 109, 111, 138, 138, 110, 112, 138, 138, 138, 138, 138, 138], [134, 138, 138, 138, 27, 135, 138, 138, 28, 30, 136, 138, 138, 138, 138, 138], [123, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [122, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [123, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [64, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [72, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [125, 138, 138, 138, 106, 126, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [127, 12, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [88, 12, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [128, 138, 138, 138, 68, 129, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [70, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [66, 138, 138, 138, 14, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [73, 138, 138, 138, 74, 75, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [137, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [88, 12, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [90, 138, 138, 138, 16, 91, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [134, 138, 138, 138, 27, 135, 138, 138, 28, 30, 136, 138, 138, 138, 138, 138], [70, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138], [138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138]]
def ac : List ℕ := [10, 3, 2, 2, 3, 2, 1, 4, 3, 2, 1, 3, 1, 1, 1, 3, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 3, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 1, 1, 1, 1, 3, 1, 2, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 3, 1, 3, 2, 1, 1, 3, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 3, 3, 2, 1, 1, 1, 1, 3, 2, 1, 1, 0]

theorem hN : NX.length = Ms.length := by decide +kernel
theorem hrow : ∀ k < Ms.length, (NX.getD k []).length = 4 ^ (1 + 1) ∧ ∀ j ∈ NX.getD k [], j < Ms.length := by decide +kernel
theorem hstep : ∀ k < Ms.length, nextMasks 4 1 true false offs (Ms.getD k 0) = (NX.getD k []).map (fun j => Ms.getD j 0) := by decide +kernel
theorem hacc : ∀ k < Ms.length, ac.getD k 0 = accCnt 4 1 offs (Ms.getD k 0) := by decide +kernel
theorem hlen0 : 0 < Ms.length := by decide +kernel
theorem hinit : Ms.getD 0 0 = initMask 4 1 true := by decide +kernel

def cc : ℕ → ℤ := fun j => ([1, -6, 15, -20, 15, -6, 1] : List ℤ).getD j 0
def cr : ℕ → ℤ := fun j => cc (6 - j)
def pp : ℕ → ℚ := fun j => ([0, 10, -37, 76, -43, -67, 109, -51, 11] : List ℚ).getD j 0
theorem h0all : ∀ k < Ms.length, ∑ j ∈ Finset.range (6 + 1), cr j * ((iterV NX ac (2 + j)).getD k 0 : ℤ) = 0 := by decide +kernel
theorem hinitx : ∀ b < 0, ∑ j ∈ Finset.range (6 + 1), cr j * ((iterV NX ac (2 + b + j)).getD 0 0 : ℤ) = 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem nb_iff : ∀ i j i' j' : ℕ, nb i j i' j' ↔ ((i' = i ∧ j' = j) ∨ ∃ d ∈ offs, (i' : ℤ) = i + d.1 ∧ (j' : ℤ) = j + d.2) := by
  intro i j i' j'; unfold nb; simp only [offs, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  constructor <;> intro h <;> omega
theorem hoffs : ∀ d ∈ offs, d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1 := by
  decide
theorem ha (n : ℕ) : a (n + 1) = (iterV NX ac n).getD 0 0 := by
  unfold a
  exact a_eq (q := 4) (Rp := 1) true false offs nb nb_iff hoffs n (fun A => IsSorted A) (fun A => Iff.rfl) Ms NX ac hN hrow hstep hacc 0 hlen0 hinit
theorem hrecI : ∀ b, 2 ≤ b → ∑ j ∈ Finset.range (6 + 1), cr j * ((iterV NX ac (b + j)).getD 0 0 : ℤ) = 0 := by
  intro b hb
  by_cases h : 2 ≤ b
  · obtain ⟨n, rfl⟩ : ∃ n, b = 2 + n := ⟨b - 2, by omega⟩
    exact rec_iterV Ms NX ac (4 ^ (1 + 1)) hN hrow 6 2 cr h0all n 0 hlen0
  · have := hinitx (b - 2) (by omega)
    rwa [show 2 + (b - 2) = b by omega] at this
theorem hrecA (m : ℕ) (hm : 2 ≤ m) : ∑ j ∈ Finset.range (6 + 1), cr j * (a (m + j + 1) : ℤ) = 0 := by
  have h := hrecI m hm
  have e : ∀ j, (iterV NX ac (m + j)).getD 0 0 = a (m + j + 1) := fun j => (ha (m + j)).symm
  simpa only [e] using h
theorem hrecB (n : ℕ) (hn : 8 < n) : ∑ j ∈ Finset.range (6 + 1), cc j * (a (n - j) : ℤ) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 + 1 := ⟨n - 6 - 1, by omega⟩
  have h := hrecA m (by omega)
  rw [← h, ← Finset.sum_range_reflect (fun j => cc j * (a (m + 6 + 1 - j) : ℤ)) (6 + 1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.1 hj
  have e1 : m + 6 + 1 - (6 + 1 - 1 - j) = m + j + 1 := by omega
  have e2 : cc (6 + 1 - 1 - j) = cr j := by simp [cr]
  rw [e1, e2]
theorem v1 : a 1 = 10 := (ha 0).trans (by decide +kernel)
theorem v2 : a 2 = 23 := (ha 1).trans (by decide +kernel)
theorem v3 : a 3 = 64 := (ha 2).trans (by decide +kernel)
theorem v4 : a 4 = 196 := (ha 3).trans (by decide +kernel)
theorem v5 : a 5 = 459 := (ha 4).trans (by decide +kernel)
theorem v6 : a 6 = 918 := (ha 5).trans (by decide +kernel)
theorem v7 : a 7 = 1660 := (ha 6).trans (by decide +kernel)
theorem v8 : a 8 = 2802 := (ha 7).trans (by decide +kernel)
noncomputable def bq (n : ℕ) : ℚ := if n = 0 then 0 else (a n : ℚ)
theorem hb_all : ∀ n, ∑ j ∈ Finset.range (6 + 1), (cc j : ℚ) * (if j ≤ n then bq (n - j) else 0) = if n ≤ 8 then pp n else 0 := by
  intro n
  by_cases hn : n ≤ 8
  · interval_cases n <;> simp [Finset.sum_range_succ, bq, cc, pp, v1, v2, v3, v4, v5, v6, v7, v8] <;> norm_num
  · rw [if_neg hn]
    have h := congrArg (Int.cast : ℤ → ℚ) (hrecB n (by omega))
    push_cast at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [if_pos (by omega)]
    unfold bq
    rw [if_neg (by omega)]
open PowerSeries in
theorem gf_gen (b : ℕ → ℚ) (m q : ℕ) (d p : ℕ → ℚ) (D N : PowerSeries ℚ)
    (hD : D = ∑ j ∈ Finset.range (m + 1), C (d j) * X ^ j)
    (hN : N = ∑ j ∈ Finset.range (q + 1), C (p j) * X ^ j) (hD0 : d 0 ≠ 0) (hp : ∀ n, q < n → p n = 0)
    (hb : ∀ n, ∑ j ∈ Finset.range (m + 1), d j * (if j ≤ n then b (n - j) else 0) =
      if n ≤ q then p n else 0) :
    mk b = N * D⁻¹ := by
  have hc : constantCoeff D ≠ 0 := by
    rw [hD]
    simp only [map_sum, map_mul, map_pow, constantCoeff_C, constantCoeff_X]
    rw [Finset.sum_eq_single 0]
    · simpa using hD0
    · intro j _ hj; simp [hj]
    · intro h; exfalso; exact h (by simp)
  rw [eq_mul_inv_iff_mul_eq hc, hD, hN]
  ext n
  simp only [Finset.mul_sum, map_sum]
  have : ∀ j ∈ Finset.range (m + 1), coeff n (mk b * (C (d j) * X ^ j)) =
      d j * (if j ≤ n then b (n - j) else 0) := by
    intro j _
    rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
    simp
  rw [Finset.sum_congr rfl this, hb n]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single n]
  · by_cases h : n ≤ q
    · simp [h]
    · simp [h, hp n (by omega)]
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; simp at h; simp [hp n (by omega)]

open PowerSeries Finset in
theorem main_aux : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 6 =
      X * (10 - 37 * X + 76 * X ^ 2 - 43 * X ^ 3 - 67 * X ^ 4 + 109 * X ^ 5 - 51 * X ^ 6 + 11 * X ^ 7) ∧
    ∀ n : ℕ, 8 < n → (a n : ℤ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) - 15 * a (n - 4) + 6 * a (n - 5) - a (n - 6) := by
  constructor
  · have h : PowerSeries.mk bq = (X * (10 - 37 * X + 76 * X ^ 2 - 43 * X ^ 3 - 67 * X ^ 4 + 109 * X ^ 5 - 51 * X ^ 6 + 11 * X ^ 7)) * ((1 - X) ^ 6)⁻¹ := by
      apply gf_gen bq 6 8 (fun j => (cc j : ℚ)) pp
      · simp [Finset.sum_range_succ, cc, map_ofNat PowerSeries.C, map_neg]; ring
      · simp [Finset.sum_range_succ, pp, map_ofNat PowerSeries.C, map_neg]; ring
      · simp [cc]
      · intro n hn; unfold pp; rw [List.getD_eq_default _ _ (by simp; omega)]
      · exact hb_all
    rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)] at h
    exact h
  · intro n hn
    have h := hrecB n hn
    simp [Finset.sum_range_succ, cc] at h
    push_cast
    linarith
end OMA.S_oeis_a219940

theorem OMA.solution : type_of% @OMA.S_oeis_a219940.main := OMA.S_oeis_a219940.main_aux