import OMAStatements.S_oeis_a220030
import Mathlib

namespace OMA.S_oeis_a220030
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

def decodeST (q Rp : ℕ) [NeZero q] (k : ℕ) : ST q Rp :=
  ((if k / 2 ^ Rp / q ^ (Rp + 1) < q ^ (Rp + 1) then
      some (Fin.ofNat (q ^ (Rp + 1)) (k / 2 ^ Rp / q ^ (Rp + 1))) else none),
    Fin.ofNat (q ^ (Rp + 1)) (k / 2 ^ Rp % q ^ (Rp + 1)), k % 2 ^ Rp)

theorem decode_idx (t : ST q Rp) (h : t.2.2 < 2 ^ Rp) : decodeST q Rp (idx t) = t := by
  obtain ⟨p, c, fl⟩ := t
  simp only at h
  have hF : 0 < 2 ^ Rp := by positivity
  have hM : 0 < q ^ (Rp + 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (NeZero.ne q))
  have e1 : idx (p, c, fl) % 2 ^ Rp = fl := by
    simp only [idx, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt h
  have e2 : idx (p, c, fl) / 2 ^ Rp = c.val + q ^ (Rp + 1) * pidx p := by
    simp only [idx]
    rw [Nat.add_mul_div_left _ _ hF, Nat.div_eq_of_lt h, zero_add]
  have e3 : idx (p, c, fl) / 2 ^ Rp % q ^ (Rp + 1) = c.val := by
    rw [e2, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt c.2
  have e4 : idx (p, c, fl) / 2 ^ Rp / q ^ (Rp + 1) = pidx p := by
    rw [e2, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt c.2, zero_add]
  unfold decodeST
  rw [e1, e3, e4]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · cases p with
    | none => simp [pidx]
    | some x => simp [pidx, x.2]
  · exact Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt c.2])

theorem decode_valid (k : ℕ) (hk : k < (q ^ (Rp + 1) + 1) * q ^ (Rp + 1) * 2 ^ Rp) :
    idx (decodeST q Rp k) = k ∧ (decodeST q Rp k).2.2 < 2 ^ Rp := by
  have hF : 0 < 2 ^ Rp := by positivity
  have hM : 0 < q ^ (Rp + 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (NeZero.ne q))
  have hpa : k / 2 ^ Rp / q ^ (Rp + 1) < q ^ (Rp + 1) + 1 := by
    rw [Nat.div_lt_iff_lt_mul hM, Nat.div_lt_iff_lt_mul hF]
    nlinarith [hk]
  refine ⟨?_, Nat.mod_lt _ hF⟩
  have hp : pidx (decodeST q Rp k).1 = k / 2 ^ Rp / q ^ (Rp + 1) := by
    unfold decodeST
    simp only
    split_ifs with h
    · simp [pidx, Fin.ofNat, Nat.mod_eq_of_lt h]
    · simp only [pidx, Option.elim]
      omega
  have hc : ((decodeST q Rp k).2.1).val = k / 2 ^ Rp % q ^ (Rp + 1) := by
    simp [decodeST, Fin.ofNat, Nat.mod_mod]
  unfold idx
  rw [hp, hc]
  simp only [decodeST]
  rw [Nat.mod_add_div (k / 2 ^ Rp) (q ^ (Rp + 1)), Nat.mod_add_div k (2 ^ Rp)]

structure Orc (q Rp : ℕ) [NeZero q] (rd cd : Bool) (offs : List (ℤ × ℤ)) where
  cr : ℕ → ℕ → Bool
  bm : ℕ → ℕ
  em : ℕ → ℕ
  hcr : ∀ c c' : CD q Rp, cr c.val c'.val = true ↔ colrel cd c c'
  hbm : ∀ c : CD q Rp, bm c.val = badmask rd c
  hem : ∀ c : CD q Rp, em c.val = eqmask rd c

variable {rd cd : Bool} {offs : List (ℤ × ℤ)}

def rowOfT (o : Orc q Rp rd cd offs) (t : ST q Rp) : List (ℕ × ℕ) :=
  (List.finRange (q ^ (Rp + 1))).filterMap (fun c' =>
    if o.cr t.2.1.val c'.val = true ∧ (t.2.2 &&& o.bm c'.val) = 0 then
      some ((wm offs t.1 t.2.1 (some c')).val,
        (t.2.2 &&& o.em c'.val) + 2 ^ Rp * (c'.val + q ^ (Rp + 1) * t.2.1.val))
    else none)

theorem mem_rowOfT (o : Orc q Rp rd cd offs) (t : ST q Rp) (g k : ℕ) :
    (g, k) ∈ rowOfT o t ↔ ∃ c', colrel cd t.2.1 c' ∧ okfl rd t.2.2 c' ∧
      (wm offs t.1 t.2.1 (some c')).val = g ∧ idx (nxt rd t c') = k := by
  unfold rowOfT
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨c', _, h⟩
    split_ifs at h with hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      refine ⟨c', (o.hcr _ _).1 hc.1, ?_, h.1, ?_⟩
      · unfold okfl
        rw [← o.hbm c']
        exact hc.2
      · rw [← h.2]
        simp only [idx, nxt, flnext, pidx, Option.elim]
        rw [o.hem c']
  · rintro ⟨c', h1, h2, h3, h4⟩
    refine ⟨c', List.mem_finRange _, ?_⟩
    have e1 : o.cr t.2.1.val c'.val = true := (o.hcr _ _).2 h1
    have e2 : (t.2.2 &&& o.bm c'.val) = 0 := by
      rw [o.hbm]; exact h2
    rw [if_pos ⟨e1, e2⟩, h3, ← h4]
    simp only [idx, nxt, flnext, pidx, Option.elim]
    rw [o.hem c']

def rowMasks (o : Orc q Rp rd cd offs) (k : ℕ) : List ℕ :=
  let ps := rowOfT o (decodeST q Rp k)
  (List.range (q ^ (Rp + 1))).map (fun g =>
    bitsOfList (ps.filterMap (fun x => if x.1 = g then some x.2 else none)))

theorem rowMasks_length (o : Orc q Rp rd cd offs) (k : ℕ) :
    (rowMasks o k).length = q ^ (Rp + 1) := by
  simp [rowMasks]

theorem testBit_rowMasks (o : Orc q Rp rd cd offs) (k : ℕ) (g : CD q Rp) (j : ℕ) :
    ((rowMasks o k).getD g.val 0).testBit j = true ↔ (g.val, j) ∈ rowOfT o (decodeST q Rp k) := by
  unfold rowMasks
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, g.2, if_true,
    Option.map_some, Option.getD_some]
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
    exact ⟨(g.val, j), h, by simp⟩

def nextMasks (o : Orc q Rp rd cd offs) (X : List ℕ) : List ℕ :=
  X.foldl (fun acc k => List.zipWith (· ||| ·) acc (rowMasks o k)) (List.replicate (q ^ (Rp + 1)) 0)

theorem nextMasks_spec (o : Orc q Rp rd cd offs) (X : List ℕ) (g : CD q Rp) (j : ℕ) :
    ((nextMasks o X).getD g.val 0).testBit j = true ↔
      ∃ k ∈ X, (g.val, j) ∈ rowOfT o (decodeST q Rp k) := by
  have key : ∀ (X : List ℕ) (acc : List ℕ), acc.length = q ^ (Rp + 1) →
      (((X.foldl (fun acc k => List.zipWith (· ||| ·) acc (rowMasks o k)) acc).getD g.val 0).testBit j = true ↔
        ((acc.getD g.val 0).testBit j = true ∨ ∃ k ∈ X, (g.val, j) ∈ rowOfT o (decodeST q Rp k))) := by
    intro X
    induction X with
    | nil => intro acc _; simp
    | cons k X ih =>
      intro acc hacc
      have hlen : (List.zipWith (· ||| ·) acc (rowMasks o k)).length = q ^ (Rp + 1) := by
        simp [List.length_zipWith, hacc, rowMasks_length]
      simp only [List.foldl_cons]
      rw [ih _ hlen]
      have hg : g.val < acc.length := by rw [hacc]; exact g.2
      have hg2 : g.val < (rowMasks o k).length := by rw [rowMasks_length]; exact g.2
      have e : (List.zipWith (· ||| ·) acc (rowMasks o k)).getD g.val 0 =
          acc.getD g.val 0 ||| (rowMasks o k).getD g.val 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [List.length_zipWith]; omega),
          List.getElem_zipWith, List.getD_eq_getElem _ _ hg, List.getD_eq_getElem _ _ hg2]
      rw [e, Nat.testBit_or, Bool.or_eq_true, testBit_rowMasks]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr ⟨k, List.mem_cons_self, h⟩
        · obtain ⟨k', hk', h⟩ := h
          exact Or.inr ⟨k', List.mem_cons_of_mem _ hk', h⟩
      · rintro (h | ⟨k', hk', h⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.1 hk' with rfl | hk'
          · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨k', hk', h⟩
  unfold nextMasks
  rw [key X _ (by simp)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, g.2]

theorem sem_step (o : Orc q Rp rd cd offs) (XL : List ℕ)
    (hv : ∀ k ∈ XL, k < (q ^ (Rp + 1) + 1) * q ^ (Rp + 1) * 2 ^ Rp)
    (g : CD q Rp) (Y : ℕ) (hY : (nextMasks o XL).getD g.val 0 = Y) (t' : ST q Rp)
    (ht' : t'.2.2 < 2 ^ Rp) :
    Y.testBit (idx t') = true ↔ ∃ t : ST q Rp, t.2.2 < 2 ^ Rp ∧ idx t ∈ XL ∧
      ∃ c', colrel cd t.2.1 c' ∧ okfl rd t.2.2 c' ∧ wm offs t.1 t.2.1 (some c') = g ∧ t' = nxt rd t c' := by
  rw [← hY, nextMasks_spec]
  constructor
  · rintro ⟨k, hk, h⟩
    obtain ⟨hk1, hk2⟩ := decode_valid k (hv k hk)
    rw [mem_rowOfT] at h
    obtain ⟨c', h3, h4, h5, h6⟩ := h
    refine ⟨decodeST q Rp k, hk2, by rw [hk1]; exact hk, c', h3, h4, Fin.ext h5, ?_⟩
    exact (idx_inj _ _ (flnext_lt _ _ _ hk2) ht' h6).symm
  · rintro ⟨t, h1, h2, c', h3, h4, h5, h6⟩
    refine ⟨idx t, h2, ?_⟩
    rw [decode_idx t h1, mem_rowOfT]
    exact ⟨c', h3, h4, by rw [h5], by rw [h6]⟩

def finLetters (offs : List (ℤ × ℤ)) (XL : List ℕ) : List ℕ :=
  XL.map (fun k => (wm offs (decodeST q Rp k).1 (decodeST q Rp k).2.1 none).val)

theorem mem_finLetters (offs : List (ℤ × ℤ)) (XL : List ℕ)
    (hv : ∀ k ∈ XL, k < (q ^ (Rp + 1) + 1) * q ^ (Rp + 1) * 2 ^ Rp) (g : CD q Rp) :
    g.val ∈ finLetters (q := q) (Rp := Rp) offs XL ↔ ∃ t : ST q Rp, t.2.2 < 2 ^ Rp ∧ idx t ∈ XL ∧
      wm offs t.1 t.2.1 none = g := by
  unfold finLetters
  simp only [List.mem_map]
  constructor
  · rintro ⟨k, hk, h⟩
    obtain ⟨hk1, hk2⟩ := decode_valid k (hv k hk)
    exact ⟨decodeST q Rp k, hk2, by rw [hk1]; exact hk, Fin.ext h⟩
  · rintro ⟨t, h1, h2, h3⟩
    exact ⟨idx t, h2, by rw [decode_idx t h1, h3]⟩

def accCnt (q Rp : ℕ) [NeZero q] (offs : List (ℤ × ℤ)) (XL : List ℕ) : ℕ :=
  let fl := finLetters (q := q) (Rp := Rp) offs XL
  (Finset.univ.filter (fun g : CD q Rp => g.val ∈ fl)).card

def PK (q Rp : ℕ) [NeZero q] (rd cd : Bool) (offs : List (ℤ × ℤ)) (XL : List ℕ) (m : List (CD q Rp)) : Prop :=
  ∃ t : ST q Rp, t.2.2 < 2 ^ Rp ∧ idx t ∈ XL ∧ Lang rd cd offs t m

theorem PK_cons (o : Orc q Rp rd cd offs) (XL YL : List ℕ)
    (hv : ∀ k ∈ XL, k < (q ^ (Rp + 1) + 1) * q ^ (Rp + 1) * 2 ^ Rp) (g h : CD q Rp) (m : List (CD q Rp))
    (hY : (nextMasks o XL).getD g.val 0 = bitsOfList YL) :
    PK q Rp rd cd offs XL (g :: h :: m) ↔ PK q Rp rd cd offs YL (h :: m) := by
  constructor
  · rintro ⟨t, h1, h2, hl⟩
    rw [lang_cons] at hl
    obtain ⟨c', c1, c2, c3, hl⟩ := hl
    refine ⟨nxt rd t c', flnext_lt _ _ _ h1, ?_, hl⟩
    have := (sem_step o XL hv g _ hY (nxt rd t c') (flnext_lt _ _ _ h1)).2 ⟨t, h1, h2, c', c1, c2, c3, rfl⟩
    exact (testBit_bitsOfList YL _).1 this
  · rintro ⟨t', h1, h2, hl⟩
    have := (sem_step o XL hv g _ hY t' h1).1 ((testBit_bitsOfList YL _).2 h2)
    obtain ⟨t, t1, t2, c', c1, c2, c3, rfl⟩ := this
    refine ⟨t, t1, t2, ?_⟩
    rw [lang_cons]
    exact ⟨c', c1, c2, c3, hl⟩

theorem PK_single (XL : List ℕ) (hv : ∀ k ∈ XL, k < (q ^ (Rp + 1) + 1) * q ^ (Rp + 1) * 2 ^ Rp)
    (g : CD q Rp) :
    PK q Rp rd cd offs XL [g] ↔ g.val ∈ finLetters (q := q) (Rp := Rp) offs XL := by
  rw [mem_finLetters offs XL hv]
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

theorem count_PK (o : Orc q Rp rd cd offs) (Ms : List ℕ) (Xs : List (List ℕ)) (NX : List (List ℕ))
    (ac : List ℕ)
    (hN : NX.length = Ms.length)
    (hrow : ∀ k < Ms.length, (NX.getD k []).length = q ^ (Rp + 1) ∧ ∀ j ∈ NX.getD k [], j < Ms.length)
    (hv : ∀ k < Ms.length, ∀ j ∈ Xs.getD k [], j < (q ^ (Rp + 1) + 1) * q ^ (Rp + 1) * 2 ^ Rp)
    (hlink : ∀ k < Ms.length, Ms.getD k 0 = bitsOfList (Xs.getD k []))
    (hstep : ∀ k < Ms.length, nextMasks o (Xs.getD k []) =
      (NX.getD k []).map (fun j => Ms.getD j 0))
    (hacc : ∀ k < Ms.length, ac.getD k 0 = accCnt q Rp offs (Xs.getD k [])) :
    ∀ (n k : ℕ), k < Ms.length →
      Nat.card {m : List (CD q Rp) // m.length = n + 1 ∧ PK q Rp rd cd offs (Xs.getD k []) m} =
        (iterV NX ac n).getD k 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    simp only [iterV]
    rw [hacc k hk]
    have e : {m : List (CD q Rp) // m.length = 0 + 1 ∧ PK q Rp rd cd offs (Xs.getD k []) m} ≃
        {g : CD q Rp // g.val ∈ finLetters (q := q) (Rp := Rp) offs (Xs.getD k [])} :=
      { toFun := fun x => match x with
          | ⟨[], hl, _⟩ => absurd hl (by simp)
          | ⟨[g], _, hp⟩ => ⟨g, (PK_single _ (hv k hk) _).1 hp⟩
          | ⟨_ :: _ :: _, hl, _⟩ => absurd hl (by simp)
        invFun := fun g => ⟨[g.1], by simp, (PK_single _ (hv k hk) _).2 g.2⟩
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
    rw [card_succ n (PK q Rp rd cd offs (Xs.getD k []))
      (fun g m' => PK q Rp rd cd offs (Xs.getD ((NX.getD k []).getD g.val 0) []) m')]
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
        apply PK_cons o _ _ (hv k hk) g h m
        have hg : g.val < (NX.getD k []).length := by rw [hlen]; exact g.2
        have hj : (NX.getD k []).getD g.val 0 < Ms.length := by
          apply hlt
          rw [List.getD_eq_getElem _ _ hg]
          exact List.getElem_mem _
        rw [hstep k hk, List.getD_eq_getElem _ _ (by simpa using hg), List.getElem_map,
          List.getD_eq_getElem _ _ hg, ← List.getD_eq_getElem _ _ hg]
        exact hlink _ hj

def initMask (q Rp : ℕ) [NeZero q] (rd : Bool) : ℕ :=
  bitsOfList (((List.finRange (q ^ (Rp + 1))).filter (fun c0 => decide (okfl rd (2 ^ Rp - 1) c0))).map
    (fun c0 => idx (init rd c0)))

theorem PK_init (rd cd : Bool) (offs : List (ℤ × ℤ)) (XL : List ℕ)
    (hX : bitsOfList XL = initMask q Rp rd) (m : List (CD q Rp)) :
    PK q Rp rd cd offs XL m ↔ ∃ c0, okfl rd (2 ^ Rp - 1) c0 ∧ Lang rd cd offs (init rd c0) m := by
  have hmem : ∀ j, j ∈ XL ↔ (initMask q Rp rd).testBit j = true := by
    intro j
    rw [← hX, testBit_bitsOfList]
  constructor
  · rintro ⟨t, h1, h2, hl⟩
    have h2' := (hmem _).1 h2
    unfold initMask at h2'
    rw [testBit_bitsOfList, List.mem_map] at h2'
    obtain ⟨c0, hc0, he⟩ := h2'
    rw [List.mem_filter] at hc0
    have := idx_inj _ _ (flnext_lt _ _ _ (by
      have : 2 ^ Rp - 1 < 2 ^ Rp := Nat.sub_lt (by positivity) one_pos
      exact this)) h1 he
    subst this
    exact ⟨c0, by simpa using hc0.2, hl⟩
  · rintro ⟨c0, hok, hl⟩
    have hlt : 2 ^ Rp - 1 < 2 ^ Rp := Nat.sub_lt (by positivity) one_pos
    refine ⟨init rd c0, flnext_lt _ _ _ hlt, ?_, hl⟩
    rw [hmem]
    unfold initMask
    rw [testBit_bitsOfList, List.mem_map]
    exact ⟨c0, List.mem_filter.2 ⟨List.mem_finRange _, by simpa using hok⟩, rfl⟩

theorem a_eq (o : Orc q Rp rd cd offs) (nb : ℕ → ℕ → ℕ → ℕ → Prop)
    [∀ i j i' j', Decidable (nb i j i' j')]
    (hnb : ∀ i j i' j' : ℕ, nb i j i' j' ↔
      ((i' = i ∧ j' = j) ∨ ∃ d ∈ offs, (i' : ℤ) = i + d.1 ∧ (j' : ℤ) = j + d.2))
    (hoffs : ∀ d ∈ offs, d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1) (n : ℕ)
    (P : (Fin (Rp + 1) → Fin (n + 1) → Fin q) → Prop) [DecidablePred P]
    (hP : ∀ B, P B ↔ SortedG rd cd B)
    (Ms : List ℕ) (Xs : List (List ℕ)) (NX : List (List ℕ)) (ac : List ℕ)
    (hN : NX.length = Ms.length)
    (hrow : ∀ k < Ms.length, (NX.getD k []).length = q ^ (Rp + 1) ∧ ∀ j ∈ NX.getD k [], j < Ms.length)
    (hv : ∀ k < Ms.length, ∀ j ∈ Xs.getD k [], j < (q ^ (Rp + 1) + 1) * q ^ (Rp + 1) * 2 ^ Rp)
    (hlink : ∀ k < Ms.length, Ms.getD k 0 = bitsOfList (Xs.getD k []))
    (hstep : ∀ k < Ms.length, nextMasks o (Xs.getD k []) =
      (NX.getD k []).map (fun j => Ms.getD j 0))
    (hacc : ∀ k < Ms.length, ac.getD k 0 = accCnt q Rp offs (Xs.getD k []))
    (k0 : ℕ) (hk0 : k0 < Ms.length) (hinit : Ms.getD k0 0 = initMask q Rp rd) :
    (((Finset.univ : Finset (Fin (Rp + 1) → Fin (n + 1) → Fin q)).filter P).image (minNbG nb)).card =
      (iterV NX ac n).getD k0 0 := by
  rw [card_eq rd cd offs nb hnb hoffs (n + 1) P hP,
    ← count_PK o Ms Xs NX ac hN hrow hv hlink hstep hacc n k0 hk0]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro m
  rw [lang0_iff, PK_init rd cd offs (Xs.getD k0 []) ((hlink k0 hk0).symm.trans hinit)]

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

def unpackW (V j : ℕ) : ℕ := V / 2 ^ (256 * j) % 2 ^ 256

def packL (l : List ℕ) : ℕ := l.foldr (fun x acc => x + 2 ^ 256 * acc) 0

theorem unpack_packL (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ 256) (j : ℕ) :
    unpackW (packL l) j = l.getD j 0 := by
  induction l generalizing j with
  | nil => simp [packL, unpackW]
  | cons x l ih =>
    have hx : x < 2 ^ 256 := hl x List.mem_cons_self
    have hP : packL (x :: l) = x + 2 ^ 256 * packL l := rfl
    cases j with
    | zero =>
      simp only [hP, unpackW, mul_zero, pow_zero, Nat.div_one, List.getD_cons_zero]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    | succ j =>
      have := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) j
      simp only [List.getD_cons_succ]
      rw [← this]
      simp only [hP, unpackW]
      rw [show 256 * (j + 1) = 256 + 256 * j by ring, pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, zero_add]

def stepP (NX : List (List ℕ)) (V : ℕ) : ℕ :=
  packL (NX.map (fun row => (row.map (fun j => unpackW V j)).sum))

def iterP (NX : List (List ℕ)) (ac : List ℕ) : ℕ → ℕ
  | 0 => packL ac
  | n + 1 => stepP NX (iterP NX ac n)

theorem iterV_bound (NX : List (List ℕ)) (ac : List ℕ) (M : ℕ) (hac : ∀ x ∈ ac, x ≤ M)
    (hrowl : ∀ r ∈ NX, r.length ≤ M) :
    ∀ n, ∀ x ∈ iterV NX ac n, x ≤ M ^ (n + 1) := by
  intro n
  induction n with
  | zero => intro x hx; simpa [iterV] using hac x hx
  | succ n ih =>
    intro x hx
    simp only [iterV, stepV, List.mem_map] at hx
    obtain ⟨row, hrow, rfl⟩ := hx
    have h1 : ∀ y ∈ row.map (fun j => (iterV NX ac n).getD j 0), y ≤ M ^ (n + 1) := by
      intro y hy
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hy
      by_cases hj : j < (iterV NX ac n).length
      · rw [List.getD_eq_getElem _ _ hj]
        exact ih _ (List.getElem_mem _)
      · rw [List.getD_eq_default _ _ (by omega)]
        exact Nat.zero_le _
    calc (row.map (fun j => (iterV NX ac n).getD j 0)).sum
        ≤ (row.map (fun j => (iterV NX ac n).getD j 0)).length * M ^ (n + 1) :=
          List.sum_le_card_nsmul _ _ h1
      _ ≤ M * M ^ (n + 1) := by
          rw [List.length_map]
          exact Nat.mul_le_mul_right _ (hrowl row hrow)
      _ = M ^ (n + 1 + 1) := by ring

theorem iterV_eq_unpack (NX : List (List ℕ)) (ac : List ℕ) (M nmax : ℕ) (hM1 : 1 ≤ M)
    (hac : ∀ x ∈ ac, x ≤ M) (hrowl : ∀ r ∈ NX, r.length ≤ M) (hb : M ^ (nmax + 1) < 2 ^ 256) :
    ∀ n ≤ nmax, ∀ k, (iterV NX ac n).getD k 0 = unpackW (iterP NX ac n) k := by
  have hlt : ∀ n ≤ nmax, ∀ x ∈ iterV NX ac n, x < 2 ^ 256 := by
    intro n hn x hx
    exact lt_of_le_of_lt (le_trans (iterV_bound NX ac M hac hrowl n x hx)
      (Nat.pow_le_pow_right hM1 (by omega))) hb
  have key : ∀ n ≤ nmax, iterP NX ac n = packL (iterV NX ac n) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      simp only [iterP, stepP, iterV, stepV]
      rw [h1]
      congr 1
      apply List.map_congr_left
      intro row _
      congr 1
      apply List.map_congr_left
      intro j _
      exact unpack_packL _ (hlt n (by omega)) j
  intro n hn k
  rw [key n hn, unpack_packL _ (hlt n hn)]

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

namespace K54
open Finset

theorem toLex_lt_cons {m : ℕ} {α : Type} [LinearOrder α] (x y : Fin (m + 1) → α) :
    toLex x < toLex y ↔ x 0 < y 0 ∨ (x 0 = y 0 ∧ toLex (Fin.tail x) < toLex (Fin.tail y)) := by
  constructor
  · rintro ⟨i, hi, hlt⟩
    induction i using Fin.cases with
    | zero => exact Or.inl hlt
    | succ i' =>
      refine Or.inr ⟨hi 0 (Fin.succ_pos _), i', fun j hj => ?_, hlt⟩
      exact hi j.succ (Fin.succ_lt_succ_iff.2 hj)
  · rintro (h | ⟨h0, i', hi, hlt⟩)
    · exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero _), h⟩
    · refine ⟨i'.succ, fun j hj => ?_, hlt⟩
      induction j using Fin.cases with
      | zero => exact h0
      | succ j' => exact hi j' (Fin.succ_lt_succ_iff.1 hj)

theorem toLex_lt_ofFn {α : Type} [LinearOrder α] : ∀ {m : ℕ} (x y : Fin m → α),
    toLex x < toLex y ↔ List.ofFn x < List.ofFn y
  | 0, x, y => by
    simp only [List.ofFn_zero, lt_self_iff_false, iff_false]
    rintro ⟨i, _⟩
    exact i.elim0
  | m + 1, x, y => by
    rw [toLex_lt_cons, List.ofFn_succ, List.ofFn_succ, cons_lt_cons', toLex_lt_ofFn]
    rfl

theorem toLex_le_ofFn {α : Type} [LinearOrder α] {m : ℕ} (x y : Fin m → α) :
    toLex x ≤ toLex y ↔ List.ofFn x ≤ List.ofFn y := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq (a := List.ofFn x)]
  refine or_congr (toLex_lt_ofFn x y) ?_
  constructor
  · intro h
    have : x = y := toLex.injective h
    rw [this]
  · intro h
    exact congrArg toLex (List.ofFn_injective h)

theorem mono_toLex {α ι : Type} [LinearOrder α] [Preorder ι] {m : ℕ} (f : ι → Fin m → α) :
    Monotone (fun i => toLex (f i)) ↔ Monotone (fun i => List.ofFn (f i)) := by
  simp only [Monotone, toLex_le_ofFn]

theorem anti_toLex {α ι : Type} [LinearOrder α] [Preorder ι] {m : ℕ} (f : ι → Fin m → α) :
    Antitone (fun i => toLex (f i)) ↔ Antitone (fun i => List.ofFn (f i)) := by
  simp only [Antitone, toLex_le_ofFn]

theorem card_equiv {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (T : α ≃ β)
    (PA : α → Prop) [DecidablePred PA] (PB : β → Prop) [DecidablePred PB]
    (hP : ∀ A, PA A ↔ PB (T A)) (f : α → α) (g : β → β) (hf : ∀ A, T (f A) = g (T A)) :
    (((Finset.univ : Finset α).filter PA).image f).card =
      (((Finset.univ : Finset β).filter PB).image g).card := by
  have h1 : (((Finset.univ : Finset α).filter PA).image f).image T =
      ((Finset.univ : Finset β).filter PB).image g := by
    ext B
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨T A, (hP A).1 hA, (hf A).symm⟩
    · rintro ⟨B', hB', rfl⟩
      refine ⟨f (T.symm B'), ⟨T.symm B', (hP _).2 (by simpa using hB'), rfl⟩, ?_⟩
      rw [hf]; simp
  rw [← h1, Finset.card_image_of_injective _ T.injective]

end K54

namespace K54
open Finset

theorem poly_ind (D s0 N1 : ℕ) (c : ℕ → ℚ) (f p : ℕ → ℚ) (hs : N1 ≤ s0 + 1)
    (hf : ∀ m, N1 ≤ m → ∑ j ∈ Finset.range (D + 1), c j * f (m + j) = 0)
    (hp : ∀ m, ∑ j ∈ Finset.range (D + 1), c j * p (m + j) = 0) (hcD : c D = 1)
    (hinit : ∀ k, s0 < k → k < s0 + 1 + D → f k = p k) :
    ∀ n, s0 < n → f n = p n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : n < s0 + 1 + D
    · exact hinit n hn h
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + D := ⟨n - D, by omega⟩
      have e1 := hf m (by omega)
      have e2 := hp m
      rw [Finset.sum_range_succ, hcD] at e1 e2
      have : ∑ j ∈ Finset.range D, c j * f (m + j) = ∑ j ∈ Finset.range D, c j * p (m + j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.1 hj
        rw [ih (m + j) (by omega) (by omega)]
      linarith

end K54

open K54

def offs : List (ℤ × ℤ) := [(-1, 0), (1, 0), (-1, -1), (1, 1)]
def Xs : List (List ℕ) := [[131103, 131134, 131197, 131323, 131575, 132079, 133119], [31223, 31719, 32759], [14587, 14835, 15339, 16379], [31, 62, 125, 251, 503, 1007, 2047, 2110, 2172, 2298, 2550, 3054, 4094], [131071], [64495, 65519], [6269, 6393, 6645, 7149, 8189], [131063], [64487, 65511], [64491, 65515, 131067], [31219, 31715, 32755], [6268, 6269, 6392, 6393, 6644, 6645, 7148, 7149, 8188, 8189, 14587, 14835, 15339, 16379, 31223, 31719, 32759, 64495, 65519, 131071], [14586, 14834, 15338, 16378, 31222, 31718, 32758, 64494, 65518, 131070], [131055], [31221, 31717, 32757, 64493, 65517, 131069], [14585, 14833, 15337, 16377], [131047], [64491, 65515], [131051, 131067], [64483, 65507], [131059], [64487, 64491, 64495, 65511, 65515, 65519, 131067], [6268, 6269, 6392, 6393, 6644, 6645, 7148, 7149, 8188, 8189], [14584, 14585, 14587, 14832, 14833, 14835, 15336, 15337, 15339, 16376, 16377, 16379], [131055, 131071], [31219, 31220, 31221, 31223, 31715, 31716, 31717, 31719, 32755, 32756, 32757, 32759, 64492, 64493, 65516, 65517, 131068, 131069], [31218, 31222, 31714, 31718, 32754, 32758], [131062], [64486, 64490, 64494, 65510, 65514, 65518, 131066], [131054, 131070], [14586, 14834, 15338, 16378], [64485, 64493, 65509, 65517], [31221, 31717, 32757], [131061], [131053, 131069], [64489, 65513, 131065], [31217, 31713, 32753], [131051], [131043], [64487, 64491, 64495, 65511, 65515, 65519], [131047, 131051, 131055, 131067], [31220, 31221, 31716, 31717, 32756, 32757, 64492, 64493, 65516, 65517, 131068, 131069], [14584, 14585, 14832, 14833, 15336, 15337, 16376, 16377], [64488, 64489, 64491, 65512, 65513, 65515, 131064, 131065, 131067], [31216, 31217, 31219, 31712, 31713, 31715, 32752, 32753, 32755], [64483, 64484, 64485, 64487, 64492, 64493, 65507, 65508, 65509, 65511, 65516, 65517], [31219, 31220, 31221, 31223, 31715, 31716, 31717, 31719, 32755, 32756, 32757, 32759], [131052, 131053, 131068, 131069], [131059, 131060, 131061, 131063], [131058, 131062], [64482, 64486, 65506, 65510], [131046, 131050, 131054, 131066], [64486, 64490, 64494, 65510, 65514, 65518], [64490, 65514, 131066], [31218, 31714, 32754], [131045, 131053], [64485, 65509], [131049, 131065], [64489, 65513], [131057], [64481, 65505], [131047, 131051, 131055], [64484, 64485, 64492, 64493, 65508, 65509, 65516, 65517], [131060, 131061], [31220, 31221, 31716, 31717, 32756, 32757], [64488, 64489, 65512, 65513, 131064, 131065], [31216, 31217, 31712, 31713, 32752, 32753], [131048, 131049, 131051, 131064, 131065, 131067], [64488, 64489, 64491, 65512, 65513, 65515], [64480, 64481, 64483, 65504, 65505, 65507], [131056, 131057, 131059], [131043, 131044, 131045, 131047, 131052, 131053], [64483, 64484, 64485, 64487, 65507, 65508, 65509, 65511], [131042, 131046], [131046, 131050, 131054], [131050, 131066], [64490, 65514], [131058], [64482, 65506], [131045], [131049], [131041], [131044, 131045, 131052, 131053], [64484, 64485, 65508, 65509], [131048, 131049, 131064, 131065], [64488, 64489, 65512, 65513], [131056, 131057], [64480, 64481, 65504, 65505], [131048, 131049, 131051], [131040, 131041, 131043], [131043, 131044, 131045, 131047], [131050], [131042], [131044, 131045], [131048, 131049], [131040, 131041], []]
def Ms : List ℕ := Xs.map bitsOfList
def NX : List (List ℕ) := [[3, 6, 96, 2, 96, 96, 96, 1, 96, 96, 96, 96, 96, 96, 96, 5, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 4], [96, 96, 96, 96, 96, 96, 96, 1, 96, 96, 96, 96, 96, 96, 96, 8, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 7, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96], [96, 96, 96, 2, 96, 96, 96, 10, 96, 96, 96, 96, 96, 96, 96, 9, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96], [3, 11, 96, 12, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 4], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 5, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 13], [96, 6, 96, 15, 96, 96, 96, 14, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 7], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 8, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 16], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 17, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 18], [96, 96, 96, 96, 96, 96, 96, 10, 96, 96, 96, 96, 96, 96, 96, 19, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 20, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96], [96, 22, 96, 23, 96, 96, 96, 25, 96, 96, 96, 96, 96, 96, 96, 21, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 7, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 24], [96, 96, 96, 30, 96, 96, 96, 26, 96, 96, 96, 96, 96, 96, 96, 28, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 27, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 29], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 13], [96, 96, 96, 96, 96, 96, 96, 32, 96, 96, 96, 96, 96, 96, 96, 31, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 33, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 34], [96, 96, 96, 15, 96, 96, 96, 36, 96, 96, 96, 96, 96, 96, 96, 35, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 16], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 17, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 37], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 18], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 19, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 38], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 20], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 39, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 40], [96, 22, 96, 42, 96, 96, 96, 41, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96], [96, 96, 96, 23, 96, 96, 96, 44, 96, 96, 96, 96, 96, 96, 96, 43, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 24], [96, 96, 96, 96, 96, 96, 96, 46, 96, 96, 96, 96, 96, 96, 96, 45, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 48, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 47], [96, 96, 96, 96, 96, 96, 96, 26, 96, 96, 96, 96, 96, 96, 96, 50, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 49, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 27], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 52, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 51], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 29], [96, 96, 96, 30, 96, 96, 96, 54, 96, 96, 96, 96, 96, 96, 96, 53, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 31, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 55], [96, 96, 96, 96, 96, 96, 96, 32, 96, 96, 96, 96, 96, 96, 96, 56, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 33, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 33], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 34], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 58, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 57], [96, 96, 96, 96, 96, 96, 96, 36, 96, 96, 96, 96, 96, 96, 96, 60, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 59, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 37], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 38], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 39, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 61], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 40], [96, 96, 96, 96, 96, 96, 96, 64, 96, 96, 96, 96, 96, 96, 96, 62, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 63, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 47], [96, 96, 96, 42, 96, 96, 96, 66, 96, 96, 96, 96, 96, 96, 96, 65, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 68, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 67], [96, 96, 96, 96, 96, 96, 96, 44, 96, 96, 96, 96, 96, 96, 96, 69, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 70, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 45, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 71], [96, 96, 96, 96, 96, 96, 96, 46, 96, 96, 96, 96, 96, 96, 96, 72, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 48, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 47], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 48], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 49], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 50, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 73], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 51], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 52, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 74], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 76, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 75], [96, 96, 96, 96, 96, 96, 96, 54, 96, 96, 96, 96, 96, 96, 96, 78, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 77, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 55], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 56, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 79], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 57], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 58, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 80], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 59], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 60, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 81], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 61], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 62, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 82], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 63], [96, 96, 96, 96, 96, 96, 96, 64, 96, 96, 96, 96, 96, 96, 96, 83, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 63, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 85, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 84], [96, 96, 96, 96, 96, 96, 96, 66, 96, 96, 96, 96, 96, 96, 96, 87, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 86, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 67], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 68, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 88], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 69, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 89], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 70], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 71], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 72, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 90], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 73], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 74], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 75], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 76, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 91], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 77], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 78, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 92], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 79], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 80], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 81], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 82], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 83, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 93], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 84], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 85, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 94], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 86], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 87, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 95], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 88], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 89], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 90], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 91], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 92], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 93], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 94], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 95], [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96]]
def ac : List ℕ := [6, 3, 3, 3, 1, 2, 3, 1, 2, 2, 3, 6, 5, 1, 4, 3, 1, 2, 1, 2, 1, 2, 3, 3, 1, 4, 3, 1, 2, 1, 3, 2, 3, 1, 1, 2, 3, 1, 1, 2, 1, 4, 3, 2, 3, 2, 3, 1, 1, 1, 2, 1, 2, 2, 3, 1, 2, 1, 2, 1, 2, 1, 2, 1, 3, 2, 3, 1, 2, 2, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0]

def dg (c i : ℕ) : ℕ := c / 2 ^ i % 2
def lexAux (a b : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | i, k + 1 => if dg a i < dg b i then true else if dg a i = dg b i then lexAux a b (i + 1) k else false
def crN (a b : ℕ) : Bool := lexAux a b 0 6
def bmN (c : ℕ) : ℕ := (List.range 5).foldr (fun i acc => (if dg c (i) < dg c (i + 1) then 2 ^ i else 0) + acc) 0
def emN (c : ℕ) : ℕ := (List.range 5).foldr (fun i acc => (if dg c (i) = dg c (i + 1) then 2 ^ i else 0) + acc) 0
theorem orc_hcr : ∀ c c' : CD 2 5, crN c.val c'.val = true ↔ colrel true c c' := by decide +kernel
theorem orc_hbm : ∀ c : CD 2 5, bmN c.val = badmask false c := by decide +kernel
theorem orc_hem : ∀ c : CD 2 5, emN c.val = eqmask false c := by decide +kernel
def orc : Orc 2 5 false true offs := ⟨crN, bmN, emN, orc_hcr, orc_hbm, orc_hem⟩

def cc : ℕ → ℤ := fun j => ([1, -6, 15, -20, 15, -6, 1] : List ℤ).getD j 0
def cr : ℕ → ℤ := fun j => cc (6 - j)
def pp : ℕ → ℚ := fun j => ([0, 6, -21, 42, -52, 42, -20, 4] : List ℚ).getD j 0
theorem hall : (NX.length = Xs.length) ∧ (∀ k < Xs.length, (NX.getD k []).length = 2 ^ (5 + 1) ∧ ∀ j ∈ NX.getD k [], j < Xs.length) ∧ (∀ k < Xs.length, ∀ j ∈ Xs.getD k [], j < (2 ^ (5 + 1) + 1) * 2 ^ (5 + 1) * 2 ^ 5) ∧ (∀ k < Xs.length, nextMasks orc (Xs.getD k []) = (NX.getD k []).map (fun j => bitsOfList (Xs.getD j []))) ∧ (∀ k < Xs.length, ac.getD k 0 = accCnt 2 5 offs (Xs.getD k [])) ∧ (0 < Xs.length) ∧ (bitsOfList (Xs.getD 0 []) = initMask 2 5 false) ∧ (∀ k < Xs.length, ∑ j ∈ Finset.range (6 + 1), cr j * ((unpackW (iterP NX ac (1 + j)) k : ℕ) : ℤ) = 0) ∧ (∀ b < 0, ∑ j ∈ Finset.range (6 + 1), cr j * ((unpackW (iterP NX ac (1 + b + j)) 0 : ℕ) : ℤ) = 0) ∧ (1 ≤ 2 ^ (5 + 1)) ∧ (∀ x ∈ ac, x ≤ 2 ^ (5 + 1)) ∧ (∀ r ∈ NX, r.length ≤ 2 ^ (5 + 1)) ∧ ((2 ^ (5 + 1)) ^ (7 + 1) < 2 ^ 256) ∧ (unpackW (iterP NX ac 0) 0 = 6) ∧ (unpackW (iterP NX ac 1) 0 = 15) ∧ (unpackW (iterP NX ac 2) 0 = 42) ∧ (unpackW (iterP NX ac 3) 0 = 95) ∧ (unpackW (iterP NX ac 4) 0 = 192) ∧ (unpackW (iterP NX ac 5) 0 = 358) ∧ (unpackW (iterP NX ac 6) 0 = 626) := by decide +kernel
theorem hNK : NX.length = Xs.length := hall.1
theorem hrowK : ∀ k < Xs.length, (NX.getD k []).length = 2 ^ (5 + 1) ∧ ∀ j ∈ NX.getD k [], j < Xs.length := hall.2.1
theorem hvK : ∀ k < Xs.length, ∀ j ∈ Xs.getD k [], j < (2 ^ (5 + 1) + 1) * 2 ^ (5 + 1) * 2 ^ 5 := hall.2.2.1
theorem hstepK : ∀ k < Xs.length, nextMasks orc (Xs.getD k []) = (NX.getD k []).map (fun j => bitsOfList (Xs.getD j [])) := hall.2.2.2.1
theorem haccK : ∀ k < Xs.length, ac.getD k 0 = accCnt 2 5 offs (Xs.getD k []) := hall.2.2.2.2.1
theorem hlen0K : 0 < Xs.length := hall.2.2.2.2.2.1
theorem hinitK : bitsOfList (Xs.getD 0 []) = initMask 2 5 false := hall.2.2.2.2.2.2.1
theorem h0P : ∀ k < Xs.length, ∑ j ∈ Finset.range (6 + 1), cr j * ((unpackW (iterP NX ac (1 + j)) k : ℕ) : ℤ) = 0 := hall.2.2.2.2.2.2.2.1
theorem hinitxP : ∀ b < 0, ∑ j ∈ Finset.range (6 + 1), cr j * ((unpackW (iterP NX ac (1 + b + j)) 0 : ℕ) : ℤ) = 0 := hall.2.2.2.2.2.2.2.2.1
theorem hM1 : 1 ≤ 2 ^ (5 + 1) := hall.2.2.2.2.2.2.2.2.2.1
theorem hacM : ∀ x ∈ ac, x ≤ 2 ^ (5 + 1) := hall.2.2.2.2.2.2.2.2.2.2.1
theorem hrowM : ∀ r ∈ NX, r.length ≤ 2 ^ (5 + 1) := hall.2.2.2.2.2.2.2.2.2.2.2.1
theorem hbd : (2 ^ (5 + 1)) ^ (7 + 1) < 2 ^ 256 := hall.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem vvP1 : unpackW (iterP NX ac 0) 0 = 6 := hall.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem vvP2 : unpackW (iterP NX ac 1) 0 = 15 := hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem vvP3 : unpackW (iterP NX ac 2) 0 = 42 := hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem vvP4 : unpackW (iterP NX ac 3) 0 = 95 := hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem vvP5 : unpackW (iterP NX ac 4) 0 = 192 := hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem vvP6 : unpackW (iterP NX ac 5) 0 = 358 := hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem vvP7 : unpackW (iterP NX ac 6) 0 = 626 := hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem hMsl : Ms.length = Xs.length := by simp [Ms]
theorem hMs (k : ℕ) (hk : k < Xs.length) : Ms.getD k 0 = bitsOfList (Xs.getD k []) := by
  simp [Ms, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
theorem hN : NX.length = Ms.length := by rw [hMsl]; exact hNK
theorem hrow : ∀ k < Ms.length, (NX.getD k []).length = 2 ^ (5 + 1) ∧ ∀ j ∈ NX.getD k [], j < Ms.length := by rw [hMsl]; exact hrowK
theorem hv : ∀ k < Ms.length, ∀ j ∈ Xs.getD k [], j < (2 ^ (5 + 1) + 1) * 2 ^ (5 + 1) * 2 ^ 5 := by rw [hMsl]; exact hvK
theorem hlink : ∀ k < Ms.length, Ms.getD k 0 = bitsOfList (Xs.getD k []) := fun k hk => hMs k (by rwa [hMsl] at hk)
theorem hstep : ∀ k < Ms.length, nextMasks orc (Xs.getD k []) = (NX.getD k []).map (fun j => Ms.getD j 0) := by
  intro k hk
  rw [hMsl] at hk
  rw [hstepK k hk]
  apply List.map_congr_left
  intro j hj
  have := ((hrowK k hk).2 j hj)
  rw [hMs j this]
theorem hacc : ∀ k < Ms.length, ac.getD k 0 = accCnt 2 5 offs (Xs.getD k []) := by rw [hMsl]; exact haccK
theorem hlen0 : 0 < Ms.length := by rw [hMsl]; exact hlen0K
theorem hinit : Ms.getD 0 0 = initMask 2 5 false := by rw [hMs 0 hlen0K]; exact hinitK
theorem hiv : ∀ n ≤ 7, ∀ k, (iterV NX ac n).getD k 0 = unpackW (iterP NX ac n) k := iterV_eq_unpack NX ac (2 ^ (5 + 1)) 7 hM1 hacM hrowM hbd
theorem h0all : ∀ k < Ms.length, ∑ j ∈ Finset.range (6 + 1), cr j * ((iterV NX ac (1 + j)).getD k 0 : ℤ) = 0 := by
  intro k hk
  have h := h0P k (by rwa [hMsl] at hk)
  rw [← h]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.1 hj
  rw [hiv (1 + j) (by omega) k]
theorem hinitx : ∀ b < 0, ∑ j ∈ Finset.range (6 + 1), cr j * ((iterV NX ac (1 + b + j)).getD 0 0 : ℤ) = 0 := by
  intro b hb
  have h := hinitxP b hb
  rw [← h]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.1 hj
  rw [hiv (1 + b + j) (by omega) 0]
theorem vv1 : (iterV NX ac 0).getD 0 0 = 6 := by
  rw [hiv 0 (by omega) 0]
  exact vvP1
theorem vv2 : (iterV NX ac 1).getD 0 0 = 15 := by
  rw [hiv 1 (by omega) 0]
  exact vvP2
theorem vv3 : (iterV NX ac 2).getD 0 0 = 42 := by
  rw [hiv 2 (by omega) 0]
  exact vvP3
theorem vv4 : (iterV NX ac 3).getD 0 0 = 95 := by
  rw [hiv 3 (by omega) 0]
  exact vvP4
theorem vv5 : (iterV NX ac 4).getD 0 0 = 192 := by
  rw [hiv 4 (by omega) 0]
  exact vvP5
theorem vv6 : (iterV NX ac 5).getD 0 0 = 358 := by
  rw [hiv 5 (by omega) 0]
  exact vvP6
theorem vv7 : (iterV NX ac 6).getD 0 0 = 626 := by
  rw [hiv 6 (by omega) 0]
  exact vvP7
def nbN (i j i' j' : ℕ) : Prop :=
  ((i' : ℤ) - i, (j' : ℤ) - j) ∈ ({(0, 0), (0, 1), (0, -1), (1, 1), (-1, -1)} : Finset (ℤ × ℤ))
instance (i j i' j' : ℕ) : Decidable (nbN i j i' j') := by unfold nbN; infer_instance
set_option maxHeartbeats 4000000 in
theorem nb_iff : ∀ i j i' j' : ℕ, (fun x y x' y' => nbN y x y' x') i j i' j' ↔ ((i' = i ∧ j' = j) ∨ ∃ d ∈ offs, (i' : ℤ) = i + d.1 ∧ (j' : ℤ) = j + d.2) := by
  intro i j i' j'; unfold nbN; simp only [offs, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor <;> intro h <;> omega
theorem hoffs : ∀ d ∈ offs, d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1 := by
  decide
theorem minNbr_eq {n : ℕ} (B : Fin n → Fin 6 → Fin 2) (i : Fin n) (j : Fin 6) :
    minNbr B (i, j) = minNbG nbN B i j := by
  unfold minNbr minNbG
  apply Finset.inf_congr _ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Iff.rfl
open Classical in
theorem ha (n : ℕ) : a (n + 1) = (iterV NX ac n).getD 0 0 := by
  have h1 : (fun A : Fin (n + 1) → Fin 6 → Fin 2 => fun i j => minNbr A (i, j)) = minNbG nbN := by
    funext A i j; exact minNbr_eq A i j
  unfold a
  rw [h1]
  rw [card_transpose (q := 2) (n + 1) 6 (fun A => Sorted A) (fun B => SortedG false true B) (fun A => by
      unfold Sorted SortedG
      rw [mono_toLex (fun i => A i), anti_toLex (fun j i => A i j)]
      simp only [Bool.false_eq_true, if_false, if_true]
      exact and_comm) (minNbG nbN) (minNbG (fun x y x' y' => nbN y x y' x'))
    (fun A => by funext i j; exact minNbG_transpose nbN A i j)]
  exact a_eq orc (fun x y x' y' => nbN y x y' x') nb_iff hoffs n (fun B => SortedG false true B) (fun B => Iff.rfl) Ms Xs NX ac hN hrow hv hlink hstep hacc 0 hlen0 hinit
theorem hrecI : ∀ b, 1 ≤ b → ∑ j ∈ Finset.range (6 + 1), cr j * ((iterV NX ac (b + j)).getD 0 0 : ℤ) = 0 := by
  intro b hb
  by_cases h : 1 ≤ b
  · obtain ⟨n, rfl⟩ : ∃ n, b = 1 + n := ⟨b - 1, by omega⟩
    exact rec_iterV Ms NX ac (2 ^ (5 + 1)) hN hrow 6 1 cr h0all n 0 hlen0
  · have := hinitx (b - 1) (by omega)
    rwa [show 1 + (b - 1) = b by omega] at this
theorem hrecA (m : ℕ) (hm : 1 ≤ m) : ∑ j ∈ Finset.range (6 + 1), cr j * (a (m + j + 1) : ℤ) = 0 := by
  have h := hrecI m hm
  have e : ∀ j, (iterV NX ac (m + j)).getD 0 0 = a (m + j + 1) := fun j => (ha (m + j)).symm
  simpa only [e] using h
theorem hrecB (n : ℕ) (hn : 7 < n) : ∑ j ∈ Finset.range (6 + 1), cc j * (a (n - j) : ℤ) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 + 1 := ⟨n - 6 - 1, by omega⟩
  have h := hrecA m (by omega)
  rw [← h, ← Finset.sum_range_reflect (fun j => cc j * (a (m + 6 + 1 - j) : ℤ)) (6 + 1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.1 hj
  have e1 : m + 6 + 1 - (6 + 1 - 1 - j) = m + j + 1 := by omega
  have e2 : cc (6 + 1 - 1 - j) = cr j := by simp [cr]
  rw [e1, e2]
theorem v1 : a 1 = 6 := (ha 0).trans vv1
theorem v2 : a 2 = 15 := (ha 1).trans vv2
theorem v3 : a 3 = 42 := (ha 2).trans vv3
theorem v4 : a 4 = 95 := (ha 3).trans vv4
theorem v5 : a 5 = 192 := (ha 4).trans vv5
theorem v6 : a 6 = 358 := (ha 5).trans vv6
theorem v7 : a 7 = 626 := (ha 6).trans vv7
noncomputable def bq (n : ℕ) : ℚ := if n = 0 then 0 else (a n : ℚ)
theorem hb_all : ∀ n, ∑ j ∈ Finset.range (6 + 1), (cc j : ℚ) * (if j ≤ n then bq (n - j) else 0) = if n ≤ 7 then pp n else 0 := by
  intro n
  by_cases hn : n ≤ 7
  · interval_cases n <;> simp [Finset.sum_range_succ, bq, cc, pp, v1, v2, v3, v4, v5, v6, v7] <;> norm_num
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

theorem hrecQ : ∀ m : ℕ, 2 ≤ m → ∑ j ∈ Finset.range (6 + 1), (cr j : ℚ) * (a (m + j) : ℚ) = 0 := by
  intro m hm
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h := congrArg (Int.cast : ℤ → ℚ) (hrecA m' (by omega))
  push_cast at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  rw [show m' + 1 + j = m' + j + 1 by omega]
noncomputable def pf (n : ℕ) : ℚ := (1 / 120) * (n : ℚ) ^ 5 + (1 / 8) * (n : ℚ) ^ 4 + (5 / 24) * (n : ℚ) ^ 3 + (15 / 8) * (n : ℚ) ^ 2 + (227 / 60) * (n : ℚ) - 4
theorem hpolyrec : ∀ m : ℕ, ∑ j ∈ Finset.range (6 + 1), (cr j : ℚ) * pf (m + j) = 0 := by
  intro m
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cr, cc, pf, List.getD]
  norm_num
  push_cast
  ring
theorem hpinit : ∀ k : ℕ, 1 < k → k < 1 + 1 + 6 → (a k : ℚ) = pf k := by
  intro k h1 h2
  interval_cases k <;> simp [pf, v2, v3, v4, v5, v6, v7] <;> norm_num
theorem hpoly : ∀ n : ℕ, 1 < n → (a n : ℚ) = pf n :=
  poly_ind 6 1 2 (fun j => (cr j : ℚ)) (fun n => (a n : ℚ)) pf (by omega) hrecQ hpolyrec (by simp [cr, cc]) hpinit
open PowerSeries Finset in
theorem main_aux : (∀ n : ℕ, 1 < n →
      (a n : ℚ) = (1 / 120) * (n : ℚ) ^ 5 + (1 / 8) * (n : ℚ) ^ 4 + (5 / 24) * (n : ℚ) ^ 3 +
        (15 / 8) * (n : ℚ) ^ 2 + (227 / 60) * (n : ℚ) - 4) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 6 =
        X * (3 - 6 * X + 6 * X ^ 2 - 2 * X ^ 3) * (2 - 3 * X + 4 * X ^ 2 - 2 * X ^ 3) ∧
    (∀ n : ℕ, 7 < n → (a n : ℤ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) -
      15 * a (n - 4) + 6 * a (n - 5) - a (n - 6)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact hpoly
  · have h : PowerSeries.mk bq = (X * (3 - 6 * X + 6 * X ^ 2 - 2 * X ^ 3) * (2 - 3 * X + 4 * X ^ 2 - 2 * X ^ 3)) * ((1 - X) ^ 6)⁻¹ := by
      apply gf_gen bq 6 7 (fun j => (cc j : ℚ)) pp
      · simp [Finset.sum_range_succ, cc, map_ofNat PowerSeries.C, map_neg]; ring
      · simp [Finset.sum_range_succ, pp, map_ofNat PowerSeries.C, map_neg]; ring
      · simp [cc]
      · intro n hn; unfold pp; rw [List.getD_eq_default _ _ (by simp; omega)]
      · exact hb_all
    rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)] at h
    exact h
  · intro n hn
    have h := hrecB n (by omega)
    simp [Finset.sum_range_succ, cc] at h
    push_cast
    linarith
end OMA.S_oeis_a220030

theorem OMA.solution : type_of% @OMA.S_oeis_a220030.main := OMA.S_oeis_a220030.main_aux