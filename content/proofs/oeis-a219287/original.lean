import OMAStatements.S_oeis_a219287
import Mathlib

/-!
Proof of Barker's conjectures for OEIS A219287.

Reading the source array row by row as a word of letters (rows of the long direction), the
derived array is a sliding-window map of radius one, and the sorted words form a regular
language: adjacent letters are lexicographically ordered, and each pair of adjacent tracks
carries a three-valued lexicographic comparison status. The library below proves, for any such
window map, that the set of configurations (guessed next letter, last letter, statuses) realised
by an output prefix evolves by an explicit successor relation, and that an output word is a
derived word exactly when a configuration with no next letter is realised. A subset automaton
over configuration codes (`stT`, `nxT`, checked by `decide +kernel`) then turns the number of
derived words into a sum of state counts, which obey a linear recursion. The 9-th difference of
the count vector of every live state vanishes from length 8 on (checked on the table `vecT`
and propagated by linearity), which gives Barker's recurrence; the g.f. follows from the
recurrence and the first terms.
-/


namespace MinNbLib
open Finset

/-! ## Lexicographic order lemmas -/

theorem concat_lt {α : Type*} [LinearOrder α] (a b : α) :
    ∀ (l₁ l₂ : List α), l₁.length = l₂.length →
      (l₁ ++ [a] < l₂ ++ [b] ↔ l₁ < l₂ ∨ (l₁ = l₂ ∧ a < b))
  | [], [], _ => by simp [List.cons_lt_cons_iff]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: l₁, y :: l₂, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.cons_append, List.cons_lt_cons_iff, concat_lt a b l₁ l₂ h, List.cons.injEq]
    constructor
    · rintro (h1 | ⟨rfl, h2 | ⟨rfl, h3⟩⟩) <;> tauto
    · rintro ((h1 | ⟨rfl, h2⟩) | ⟨⟨rfl, rfl⟩, h3⟩) <;> tauto

/-- Three-valued comparison: 0 for less, 1 for equal, 2 for greater. -/
def cmp3 {α : Type*} [LinearOrder α] (a b : α) : Fin 3 :=
  if a < b then 0 else if a = b then 1 else 2

theorem cmp3_concat {α : Type*} [LinearOrder α] (a b : α) (l₁ l₂ : List α)
    (h : l₁.length = l₂.length) :
    cmp3 (l₁ ++ [a]) (l₂ ++ [b]) = if cmp3 l₁ l₂ = 1 then cmp3 a b else cmp3 l₁ l₂ := by
  have he : l₁ ++ [a] = l₂ ++ [b] ↔ l₁ = l₂ ∧ a = b := by
    constructor
    · intro h'; exact ⟨(List.append_inj h' h).1, by simpa using (List.append_inj h' h).2⟩
    · rintro ⟨rfl, rfl⟩; rfl
  unfold cmp3
  simp only [concat_lt a b l₁ l₂ h, he]
  by_cases h1 : l₁ < l₂
  · have : l₁ ≠ l₂ := ne_of_lt h1
    simp [h1, this]
  · by_cases h2 : l₁ = l₂
    · subst h2; simp
    · simp [h1, h2]

theorem cmp3_ne_two {α : Type*} [LinearOrder α] (a b : α) : cmp3 a b ≠ 2 ↔ a ≤ b := by
  unfold cmp3
  rcases lt_trichotomy a b with h | h | h
  · simp [h, h.le]
  · subst h; simp
  · simp [not_lt.2 h.le, ne_of_gt h, not_le.2 h]

theorem cmp3_ne_zero {α : Type*} [LinearOrder α] (a b : α) : cmp3 a b ≠ 0 ↔ b ≤ a := by
  unfold cmp3
  rcases lt_trichotomy a b with h | h | h
  · simp [h, not_le.2 h]
  · subst h; simp
  · simp [not_lt.2 h.le, ne_of_gt h, h.le]

/-- `rel d x y` : `x ≤ y` when `d`, else `y ≤ x`. -/
def rel {α : Type*} [LinearOrder α] (d : Bool) (x y : α) : Prop := if d then x ≤ y else y ≤ x

instance {α : Type*} [LinearOrder α] (d : Bool) (x y : α) : Decidable (rel d x y) := by
  unfold rel; split <;> infer_instance

/-- monotone when `d`, antitone otherwise -/
def ordB {α : Type*} [Preorder α] {n : ℕ} (d : Bool) (f : Fin n → α) : Prop :=
  if d then Monotone f else Antitone f

theorem ordB_iff {α : Type*} [LinearOrder α] {n : ℕ} (d : Bool) (f : Fin n → α) :
    ordB d f ↔ ∀ (i : ℕ) (h : i + 1 < n), rel d (f ⟨i, by omega⟩) (f ⟨i + 1, h⟩) := by
  rcases n with _ | n
  · simp only [ordB]; split <;> simp [Monotone, Antitone]
  · cases d
    · simp only [ordB, rel, Bool.false_eq_true, ↓reduceIte, Fin.antitone_iff_succ_le]
      constructor
      · intro h i hi; exact h ⟨i, by omega⟩
      · intro h i; exact h i.1 (by omega)
    · simp only [ordB, rel, ↓reduceIte, Fin.monotone_iff_le_succ]
      constructor
      · intro h i hi; exact h ⟨i, by omega⟩
      · intro h i; exact h i.1 (by omega)


/-! ## Words of letters -/

abbrev Ltr (w m : ℕ) := Fin w → Fin (m + 1)

variable {w m : ℕ}

def track {n : ℕ} (W : Fin n → Ltr w m) (s : Fin w) : List (Fin (m + 1)) :=
  List.ofFn (fun t => W t s)

def sortedW (dL dT : Bool) {n : ℕ} (W : Fin n → Ltr w m) : Prop :=
  ordB dL (fun t => List.ofFn (W t)) ∧ ordB dT (fun s => track W s)

def stW {n : ℕ} (W : Fin n → Ltr w m) (s : Fin w) : Fin 3 :=
  if h : s.1 + 1 < w then cmp3 (track W s) (track W ⟨s.1 + 1, h⟩) else 1

def upd (st : Fin w → Fin 3) (x : Ltr w m) (s : Fin w) : Fin 3 :=
  if h : s.1 + 1 < w then (if st s = 1 then cmp3 (x s) (x ⟨s.1 + 1, h⟩) else st s) else 1

def bad (dT : Bool) : Fin 3 := if dT then 2 else 0

def okSt (dT : Bool) (st : Fin w → Fin 3) : Prop := ∀ s : Fin w, s.1 + 1 < w → st s ≠ bad dT

instance (dT : Bool) (st : Fin w → Fin 3) : Decidable (okSt dT st) := by
  unfold okSt; infer_instance

def lastOpt {n : ℕ} (W : Fin n → Ltr w m) : Option (Ltr w m) :=
  if h : 0 < n then some (W ⟨n - 1, by omega⟩) else none

theorem snoc_lt {n : ℕ} (W : Fin n → Ltr w m) (x : Ltr w m) (k : ℕ) (hk : k < n) :
    (Fin.snoc W x : Fin (n + 1) → Ltr w m) ⟨k, by omega⟩ = W ⟨k, hk⟩ := by
  simp [Fin.snoc, hk]

theorem snoc_eq {n : ℕ} (W : Fin n → Ltr w m) (x : Ltr w m) :
    (Fin.snoc W x : Fin (n + 1) → Ltr w m) ⟨n, by omega⟩ = x := by
  simp [Fin.snoc]

theorem track_snoc {n : ℕ} (W : Fin n → Ltr w m) (x : Ltr w m) (s : Fin w) :
    track (Fin.snoc W x : Fin (n + 1) → Ltr w m) s = track W s ++ [x s] := by
  simp only [track, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]

theorem stW_snoc {n : ℕ} (W : Fin n → Ltr w m) (x : Ltr w m) :
    stW (Fin.snoc W x : Fin (n + 1) → Ltr w m) = upd (stW W) x := by
  funext s
  unfold stW upd
  split
  · rename_i h
    rw [track_snoc, track_snoc, cmp3_concat _ _ _ _ (by simp [track])]
    simp only [dif_pos h]
  · rfl

theorem stW_zero (W : Fin 0 → Ltr w m) : stW W = fun _ => 1 := by
  funext s; unfold stW; split
  · simp [track, cmp3]
  · rfl

theorem lastOpt_snoc {n : ℕ} (W : Fin n → Ltr w m) (x : Ltr w m) :
    lastOpt (Fin.snoc W x : Fin (n + 1) → Ltr w m) = some x := by
  simp only [lastOpt, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
  rw [snoc_eq]

theorem lastOpt_zero (W : Fin 0 → Ltr w m) : lastOpt W = none := by simp [lastOpt]

theorem ordB_track_iff (dT : Bool) {n : ℕ} (W : Fin n → Ltr w m) :
    ordB dT (fun s => track W s) ↔ okSt dT (stW W) := by
  rw [ordB_iff]
  constructor
  · intro h s hs
    unfold stW bad
    rw [dif_pos hs]
    · have := h s.1 hs
      cases dT
      · simp only [rel, Bool.false_eq_true, ↓reduceIte] at this ⊢
        exact (cmp3_ne_zero _ _).2 this
      · simp only [rel, ↓reduceIte] at this ⊢
        exact (cmp3_ne_two _ _).2 this
  · intro h i hi
    have := h ⟨i, by omega⟩ hi
    simp only [stW, bad, hi, ↓reduceDIte] at this
    cases dT
    · simp only [rel, Bool.false_eq_true, ↓reduceIte] at this ⊢
      exact (cmp3_ne_zero _ _).1 this
    · simp only [rel, ↓reduceIte] at this ⊢
      exact (cmp3_ne_two _ _).1 this

theorem okSt_of_upd (dT : Bool) (st : Fin w → Fin 3) (x : Ltr w m) :
    okSt dT (upd st x) → okSt dT st := by
  intro h s hs
  have := h s hs
  unfold upd at this
  rw [dif_pos hs] at this
  split at this
  · rename_i h1; rw [h1]; cases dT <;> decide
  · exact this


theorem sortedW_snoc (dL dT : Bool) {n : ℕ} (W : Fin n → Ltr w m) (x : Ltr w m) :
    sortedW dL dT (Fin.snoc W x : Fin (n + 1) → Ltr w m) ↔
      sortedW dL dT W ∧ (∀ y, lastOpt W = some y → rel dL (List.ofFn y) (List.ofFn x)) ∧
        okSt dT (upd (stW W) x) := by
  unfold sortedW
  rw [ordB_track_iff, ordB_track_iff, stW_snoc, ordB_iff, ordB_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i hi => ?_, okSt_of_upd _ _ _ h2⟩, fun y hy => ?_, h2⟩
    · have := h1 i (by omega)
      rwa [snoc_lt W x i (by omega), snoc_lt W x (i + 1) hi] at this
    · simp only [lastOpt] at hy
      split at hy
      · rename_i hn
        cases hy
        have := h1 (n - 1) (by omega)
        rw [snoc_lt W x (n - 1) (by omega)] at this
        have e : n - 1 + 1 = n := by omega
        simp only [e] at this
        rwa [snoc_eq] at this
      · cases hy
  · rintro ⟨⟨h1, _⟩, h3, h4⟩
    refine ⟨fun i hi => ?_, h4⟩
    by_cases hin : i + 1 < n
    · rw [snoc_lt W x i (by omega), snoc_lt W x (i + 1) hin]
      exact h1 i hin
    · have e : i + 1 = n := by omega
      subst e
      rw [snoc_lt W x i (by omega), snoc_eq]
      apply h3
      simp [lastOpt]

instance (dL dT : Bool) {n : ℕ} (W : Fin n → Ltr w m) : Decidable (sortedW dL dT W) := by
  unfold sortedW ordB; split <;> split <;> infer_instance

/-! ## Window outputs -/

def val (o : Option (Ltr w m)) (s : Fin w) : Fin (m + 1) :=
  match o with
  | none => ⊤
  | some y => y s

def pick (dd : Fin 3) (l : Option (Ltr w m)) (x : Ltr w m) (q : Option (Ltr w m)) :
    Option (Ltr w m) :=
  if dd.1 = 0 then l else if dd.1 = 1 then some x else q

section Window
variable (nbL : ℕ → ℕ → ℕ → ℕ → Prop) [∀ a b c d, Decidable (nbL a b c d)]

/-- Output letter at a position whose left, own and right letters are `l`, `x`, `q`. -/
def out (l : Option (Ltr w m)) (x : Ltr w m) (q : Option (Ltr w m)) : Ltr w m := fun s =>
  ((univ : Finset (Fin 3 × Fin w)).filter (fun p => nbL 1 s p.1 p.2)).inf
    (fun p => val (pick p.1 l x q) p.2)

def prevOf {n : ℕ} (W : Fin n → Ltr w m) (t : Fin n) : Option (Ltr w m) :=
  if h : t.1 = 0 then none else some (W ⟨t.1 - 1, by omega⟩)

def nextOf {n : ℕ} (q : Option (Ltr w m)) (W : Fin n → Ltr w m) (t : Fin n) :
    Option (Ltr w m) :=
  if h : t.1 + 1 < n then some (W ⟨t.1 + 1, h⟩) else q

/-- Window outputs of `W`, the letter after the end being `q`. -/
def Fs {n : ℕ} (q : Option (Ltr w m)) (W : Fin n → Ltr w m) : Fin n → Ltr w m :=
  fun t => out nbL (prevOf W t) (W t) (nextOf q W t)

/-- The neighbourhood minimum of `W` itself. -/
def Fmin {n : ℕ} (W : Fin n → Ltr w m) : Fin n → Ltr w m := fun t s =>
  ((univ : Finset (Fin n × Fin w)).filter (fun p => nbL t s p.1 p.2)).inf (fun p => W p.1 p.2)

theorem Fmin_eq (hnb : ∀ t s t' s', nbL t s t' s' ↔ (t' + 1 = t ∧ nbL 1 s 0 s') ∨
      (t' = t ∧ nbL 1 s 1 s') ∨ (t' = t + 1 ∧ nbL 1 s 2 s'))
    {n : ℕ} (W : Fin n → Ltr w m) : Fmin nbL W = Fs nbL none W := by
  funext t s
  simp only [Fmin, Fs, out]
  apply le_antisymm
  · apply Finset.le_inf
    rintro ⟨dd, s'⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [pick]
    fin_cases dd
    · simp only [Fin.zero_eta, Fin.isValue, Fin.val_zero, ↓reduceIte, prevOf]
      split
      · exact le_top
      · rename_i ht
        simp only [val]
        apply Finset.inf_le (b := ((⟨t.1 - 1, by omega⟩ : Fin n), s'))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hnb]; left; exact ⟨by omega, hp⟩
    · simp only [Fin.mk_one, Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte, val]
      apply Finset.inf_le (b := (t, s'))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hnb]; right; left; exact ⟨rfl, hp⟩
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.val_two, OfNat.ofNat_ne_zero, ↓reduceIte,
        OfNat.ofNat_ne_one, nextOf]
      split
      · rename_i ht
        simp only [val]
        apply Finset.inf_le (b := ((⟨t.1 + 1, ht⟩ : Fin n), s'))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hnb]; right; right; exact ⟨rfl, hp⟩
      · exact le_top
  · apply Finset.le_inf
    rintro ⟨t', s'⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hnb] at hp
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := Finset.inf_le (f := fun p : Fin 3 × Fin w => val (pick p.1 (prevOf W t) (W t)
        (nextOf none W t)) p.2) (s := (univ.filter (fun p : Fin 3 × Fin w => nbL 1 s p.1 p.2)))
        (b := (0, s')) (by simp [h2])
      refine le_trans this (le_of_eq ?_)
      simp only [pick, Fin.isValue, Fin.val_zero, ↓reduceIte, prevOf]
      rw [dif_neg (by omega)]
      simp only [val]
      have e : (⟨t.1 - 1, by omega⟩ : Fin n) = t' := Fin.ext (by simp; omega)
      rw [e]
    · have := Finset.inf_le (f := fun p : Fin 3 × Fin w => val (pick p.1 (prevOf W t) (W t)
        (nextOf none W t)) p.2) (s := (univ.filter (fun p : Fin 3 × Fin w => nbL 1 s p.1 p.2)))
        (b := (1, s')) (by simp [h2])
      refine le_trans this (le_of_eq ?_)
      simp only [pick, Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte, val]
      have e : t = t' := Fin.ext h1.symm
      rw [e]
    · have := Finset.inf_le (f := fun p : Fin 3 × Fin w => val (pick p.1 (prevOf W t) (W t)
        (nextOf none W t)) p.2) (s := (univ.filter (fun p : Fin 3 × Fin w => nbL 1 s p.1 p.2)))
        (b := (2, s')) (by simp [h2])
      refine le_trans this (le_of_eq ?_)
      simp only [pick, Fin.isValue, Fin.val_two, OfNat.ofNat_ne_zero, ↓reduceIte,
        OfNat.ofNat_ne_one, nextOf]
      rw [dif_pos (by omega)]
      simp only [val]
      have e : (⟨t.1 + 1, by omega⟩ : Fin n) = t' := Fin.ext (by simp; omega)
      rw [e]

theorem Fs_snoc {n : ℕ} (q : Option (Ltr w m)) (W : Fin n → Ltr w m) (x : Ltr w m) :
    Fs nbL q (Fin.snoc W x : Fin (n + 1) → Ltr w m) =
      Fin.snoc (Fs nbL (some x) W) (out nbL (lastOpt W) x q) := by
  funext t
  refine Fin.lastCases ?_ (fun i => ?_) t
  · rw [Fin.snoc_last]
    simp only [Fs, Fin.snoc_last]
    congr 1
    · simp only [prevOf, Fin.val_last, lastOpt]
      by_cases hn : n = 0
      · subst hn; simp
      · rw [dif_neg hn, dif_pos (by omega), snoc_lt W x (n - 1) (by omega)]
    · simp [nextOf]
  · rw [Fin.snoc_castSucc]
    simp only [Fs, Fin.snoc_castSucc]
    congr 1
    · simp only [prevOf, Fin.val_castSucc]
      split
      · rfl
      · rw [snoc_lt W x (i.1 - 1) (by omega)]
    · simp only [nextOf, Fin.val_castSucc]
      by_cases hi : i.1 + 1 < n
      · rw [dif_pos (by omega), dif_pos hi, snoc_lt W x (i.1 + 1) hi]
      · rw [dif_pos (by omega), dif_neg hi]
        have e : i.1 + 1 = n := by omega
        simp only [e]; rw [snoc_eq]


/-! ## Configurations -/

/-- (guessed next letter, last letter, track statuses) -/
abbrev Cfg (w m : ℕ) := Option (Ltr w m) × Option (Ltr w m) × (Fin w → Fin 3)

variable (dL dT : Bool)

def sortedSO {n : ℕ} (W : Fin n → Ltr w m) (q : Option (Ltr w m)) : Prop :=
  sortedW dL dT W ∧ ∀ x, q = some x → sortedW dL dT (Fin.snoc W x : Fin (n + 1) → Ltr w m)

/-- `c` is realized by the output prefix `B`. -/
def Rz {n : ℕ} (B : Fin n → Ltr w m) (c : Cfg w m) : Prop :=
  ∃ W : Fin n → Ltr w m, sortedSO dL dT W c.1 ∧ stW W = c.2.2 ∧ lastOpt W = c.2.1 ∧
    Fs nbL c.1 W = B

def guard (x : Ltr w m) (st' : Fin w → Fin 3) (q' : Option (Ltr w m)) : Prop :=
  ∀ y, q' = some y → rel dL (List.ofFn x) (List.ofFn y) ∧ okSt dT (upd st' y)

def stepRel (c : Cfg w m) (b : Ltr w m) (c' : Cfg w m) : Prop :=
  ∃ x, c.1 = some x ∧ c'.2.1 = some x ∧ c'.2.2 = upd c.2.2 x ∧ out nbL c.2.1 x c'.1 = b ∧
    guard dL dT x c'.2.2 c'.1

theorem snoc_inj {n : ℕ} {B B' : Fin n → Ltr w m} {b b' : Ltr w m}
    (h : (Fin.snoc B b : Fin (n + 1) → Ltr w m) = Fin.snoc B' b') : B = B' ∧ b = b' := by
  constructor
  · have := congrArg Fin.init h; simpa only [Fin.init_snoc] using this
  · have := congrFun h (Fin.last n); simpa only [Fin.snoc_last] using this

theorem Rz_snoc {n : ℕ} (B : Fin n → Ltr w m) (b : Ltr w m) (c' : Cfg w m) :
    Rz nbL dL dT (Fin.snoc B b : Fin (n + 1) → Ltr w m) c' ↔
      ∃ c, Rz nbL dL dT B c ∧ stepRel nbL dL dT c b c' := by
  constructor
  · rintro ⟨W'', ⟨hs1, hs2⟩, hst, hl, hF⟩
    rw [← Fin.snoc_init_self W''] at hs1 hs2 hst hl hF
    set W := Fin.init W''
    set x := W'' (Fin.last n)
    rw [Fs_snoc] at hF
    obtain ⟨hB, hb⟩ := snoc_inj hF
    obtain ⟨hW, _, _⟩ := (sortedW_snoc dL dT W x).1 hs1
    refine ⟨(some x, lastOpt W, stW W), ⟨W, ⟨hW, ?_⟩, rfl, rfl, hB⟩, x, rfl, ?_, ?_, hb, ?_⟩
    · rintro x' ⟨⟩; exact hs1
    · rw [← hl, lastOpt_snoc]
    · rw [← hst, stW_snoc]
    · intro y hy
      obtain ⟨_, h2, h3⟩ := (sortedW_snoc dL dT _ y).1 (hs2 y hy)
      refine ⟨h2 x (lastOpt_snoc W x), ?_⟩
      rw [← hst]; exact h3
  · rintro ⟨c, ⟨W, ⟨hs1, hs2⟩, hst, hl, hF⟩, x, hx, h1, h2, h3, h4⟩
    refine ⟨Fin.snoc W x, ⟨hs2 x hx, fun y hy => ?_⟩, ?_, ?_, ?_⟩
    · rw [sortedW_snoc]
      obtain ⟨g1, g2⟩ := h4 y hy
      refine ⟨hs2 x hx, ?_, ?_⟩
      · intro y' hy'; rw [lastOpt_snoc] at hy'; cases hy'; exact g1
      · rw [stW_snoc, hst, ← h2]; exact g2
    · rw [stW_snoc, hst, h2]
    · rw [lastOpt_snoc, h1]
    · rw [Fs_snoc, ← hx, hF, hl, h3]

def guard0 (q : Option (Ltr w m)) : Prop := ∀ y, q = some y → okSt dT (upd (fun _ => 1) y)

theorem sortedW_zero (W : Fin 0 → Ltr w m) : sortedW dL dT W := by
  refine ⟨?_, ?_⟩
  · rw [ordB_iff]; intro i hi; omega
  · rw [ordB_track_iff, stW_zero]; intro s _; cases dT <;> simp [bad]

theorem Rz_zero (B : Fin 0 → Ltr w m) (c : Cfg w m) :
    Rz nbL dL dT B c ↔ c.2.1 = none ∧ c.2.2 = (fun _ => 1) ∧ guard0 dT c.1 := by
  constructor
  · rintro ⟨W, ⟨_, hs2⟩, hst, hl, _⟩
    refine ⟨by rw [← hl, lastOpt_zero], by rw [← hst, stW_zero], fun y hy => ?_⟩
    have := (sortedW_snoc dL dT W y).1 (hs2 y hy)
    rw [stW_zero] at this; exact this.2.2
  · rintro ⟨h1, h2, h3⟩
    refine ⟨B, ⟨sortedW_zero dL dT B, fun y hy => ?_⟩, by rw [stW_zero, h2], by rw [lastOpt_zero, h1],
      funext (fun i => i.elim0)⟩
    rw [sortedW_snoc]
    refine ⟨sortedW_zero dL dT B, ⟨(fun y' hy' => by rw [lastOpt_zero] at hy'; cases hy'), ?_⟩⟩
    rw [stW_zero]; exact h3 y hy

theorem image_iff (hnb : ∀ t s t' s', nbL t s t' s' ↔ (t' + 1 = t ∧ nbL 1 s 0 s') ∨
      (t' = t ∧ nbL 1 s 1 s') ∨ (t' = t + 1 ∧ nbL 1 s 2 s'))
    {n : ℕ} (B : Fin n → Ltr w m) :
    (∃ W, sortedW dL dT W ∧ Fmin nbL W = B) ↔ ∃ c, Rz nbL dL dT B c ∧ c.1 = none := by
  constructor
  · rintro ⟨W, hW, hF⟩
    refine ⟨(none, lastOpt W, stW W), ⟨W, ⟨hW, fun x hx => by cases hx⟩, rfl, rfl, ?_⟩, rfl⟩
    rw [← hF, Fmin_eq nbL hnb]
  · rintro ⟨c, ⟨W, ⟨hW, _⟩, _, _, hF⟩, hc⟩
    refine ⟨W, hW, ?_⟩
    rw [Fmin_eq nbL hnb, ← hc, hF]


end Window

/-! ## Codes -/

def dec (x : ℕ) : Ltr w m := fun s => ⟨x / (m + 1) ^ s.1 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

def enc (f : Ltr w m) : ℕ := ∑ i, (f i : ℕ) * (m + 1) ^ (i : ℕ)

theorem enc_eq (f : Ltr w m) : enc f = (finFunctionFinEquiv f : ℕ) := by
  rw [finFunctionFinEquiv_apply]; rfl

theorem dec_enc (f : Ltr w m) : dec (enc f) = f := by
  funext s
  apply Fin.ext
  have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv f) s
  rw [Equiv.symm_apply_apply] at this
  simp only [dec, enc_eq]
  exact this.symm

theorem enc_lt (f : Ltr w m) : enc f < (m + 1) ^ w := by
  rw [enc_eq]; exact (finFunctionFinEquiv f).2

theorem enc_dec (x : ℕ) (hx : x < (m + 1) ^ w) : enc (dec x : Ltr w m) = x := by
  have h1 : (dec x : Ltr w m) = finFunctionFinEquiv.symm ⟨x, hx⟩ := by
    funext s; apply Fin.ext; rw [finFunctionFinEquiv_symm_apply_val]; rfl
  rw [h1, enc_eq, Equiv.apply_symm_apply]

def decS (z : ℕ) : Fin w → Fin 3 := fun s => ⟨z / 3 ^ s.1 % 3, Nat.mod_lt _ (by norm_num)⟩

def encS (st : Fin w → Fin 3) : ℕ := ∑ i, (st i : ℕ) * 3 ^ (i : ℕ)

theorem decS_encS (st : Fin w → Fin 3) : decS (encS st) = st := by
  funext s
  apply Fin.ext
  have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv st) s
  rw [Equiv.symm_apply_apply] at this
  simp only [decS, encS]
  rw [this, finFunctionFinEquiv_apply]

def decO (x : ℕ) : Option (Ltr w m) := if x = 0 then none else some (dec (x - 1))

def encO : Option (Ltr w m) → ℕ
  | none => 0
  | some f => enc f + 1

theorem decO_encO (o : Option (Ltr w m)) : decO (encO o) = o := by
  cases o <;> simp [decO, encO, dec_enc]

theorem encO_lt (o : Option (Ltr w m)) : encO o < (m + 1) ^ w + 1 := by
  cases o <;> simp [encO, enc_lt]

variable (w m) in
abbrev KO : ℕ := (m + 1) ^ w + 1

def decC (c : ℕ) : Cfg w m :=
  (decO (c % KO w m), decO (c / KO w m % KO w m), decS (c / KO w m / KO w m))

variable (w m) in
def mkC (q l z : ℕ) : ℕ := q + KO w m * (l + KO w m * z)

theorem decC_mkC (q l z : ℕ) (hq : q < KO w m) (hl : l < KO w m) :
    (decC (mkC w m q l z) : Cfg w m) = (decO q, decO l, decS z) := by
  have hK : 0 < KO w m := by positivity
  simp only [decC, mkC]
  have e1 : (q + KO w m * (l + KO w m * z)) % KO w m = q := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
  have e2 : (q + KO w m * (l + KO w m * z)) / KO w m = l + KO w m * z := by
    rw [Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt hq, zero_add]
  rw [e1, e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl, Nat.add_mul_div_left _ _ hK,
    Nat.div_eq_of_lt hl, zero_add]

theorem decO_ne_none {q : ℕ} : (decO q : Option (Ltr w m)) = none ↔ q = 0 := by
  unfold decO; split <;> simp_all

section CodeStep
variable (nbL : ℕ → ℕ → ℕ → ℕ → Prop) [∀ a b c d, Decidable (nbL a b c d)] (dL dT : Bool)
variable (outTab : List (List (List ℕ)))

/-- Table lookup for the output letter code of a window (l, x, q). -/
def outL (outTab : List (List (List ℕ))) (l x q : ℕ) : ℕ := ((outTab.getD l []).getD x []).getD q 0

def guardB (x : Ltr w m) (st' : Fin w → Fin 3) (q' : ℕ) : Bool :=
  q' == 0 || (decide (rel dL (List.ofFn x) (List.ofFn (dec (q' - 1) : Ltr w m))) &&
    decide (okSt dT (upd st' (dec (q' - 1) : Ltr w m))))

theorem guardB_iff (x : Ltr w m) (st' : Fin w → Fin 3) (q' : ℕ) :
    guardB dL dT x st' q' = true ↔ guard dL dT x st' (decO q') := by
  unfold guardB guard decO
  by_cases h : q' = 0
  · simp [h]
  · simp [h]

variable (w m) in
/-- Code successors of configuration code `c` on output letter code `b`. -/
def succC (c b : ℕ) : List ℕ :=
  if c % KO w m = 0 then [] else
    ((List.range (KO w m)).filter (fun q' =>
      outL outTab (c / KO w m % KO w m) (c % KO w m - 1) q' == b &&
      guardB dL dT (dec (c % KO w m - 1) : Ltr w m)
        (upd (decS (c / KO w m / KO w m)) (dec (c % KO w m - 1) : Ltr w m)) q')).map
      (fun q' => mkC w m q' (c % KO w m)
        (encS (upd (decS (c / KO w m / KO w m)) (dec (c % KO w m - 1) : Ltr w m))))

open Classical in
noncomputable def δ (b : Ltr w m) (S : Finset (Cfg w m)) : Finset (Cfg w m) :=
  univ.filter (fun c' => ∃ c ∈ S, stepRel nbL dL dT c b c')

variable {outTab} in
theorem succC_spec (hOut : ∀ l < KO w m, ∀ x < (m + 1) ^ w, ∀ q < KO w m,
      outL outTab l x q = enc (out nbL (decO l) (dec x : Ltr w m) (decO q)))
    (c b : ℕ) (hb : b < (m + 1) ^ w) (c' : Cfg w m) :
    stepRel nbL dL dT (decC c) (dec b) c' ↔ ∃ c₂ ∈ succC w m dL dT outTab c b, decC c₂ = c' := by
  obtain ⟨q', l', st'⟩ := c'
  have hq : c % KO w m < KO w m := Nat.mod_lt _ (by positivity)
  have hl : c / KO w m % KO w m < KO w m := Nat.mod_lt _ (by positivity)
  simp only [stepRel, decC, succC]
  by_cases h0 : c % KO w m = 0
  · simp [h0, decO]
  · simp only [h0, ↓reduceIte, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
      beq_iff_eq, guardB_iff]
    have hd : (decO (c % KO w m) : Option (Ltr w m)) = some (dec (c % KO w m - 1)) := by
      simp [decO, h0]
    rw [hd]
    constructor
    · rintro ⟨x, ⟨⟩, rfl, rfl, h3, h4⟩
      refine ⟨mkC w m (encO q') (c % KO w m) (encS (upd (decS (c / KO w m / KO w m))
        (dec (c % KO w m - 1)))), ⟨encO q', ⟨encO_lt q', ?_, ?_⟩, rfl⟩, ?_⟩
      · rw [hOut _ hl _ (by have := hq; simp only [KO] at this ⊢; omega) _ (encO_lt q'), decO_encO, h3, enc_dec b hb]
      · rw [decO_encO]; exact h4
      · rw [← decC, decC_mkC _ _ _ (encO_lt q') hq, decO_encO, hd, decS_encS]
    · rintro ⟨c₂, ⟨q₂, ⟨hq₂, h3, h4⟩, rfl⟩, he⟩
      rw [← decC, decC_mkC _ _ _ hq₂ hq, hd, decS_encS] at he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      refine ⟨_, rfl, rfl, rfl, ?_, h4⟩
      rw [← h3, hOut _ hl _ (by have := hq; simp only [KO] at this ⊢; omega) _ hq₂, dec_enc]

variable {outTab} in
theorem δ_code (hOut : ∀ l < KO w m, ∀ x < (m + 1) ^ w, ∀ q < KO w m,
      outL outTab l x q = enc (out nbL (decO l) (dec x : Ltr w m) (decO q)))
    (L : List ℕ) (b : ℕ) (hb : b < (m + 1) ^ w) :
    δ nbL dL dT (dec b) ((L.map (fun c => (decC c : Cfg w m))).toFinset) =
      ((L.flatMap (fun c => succC w m dL dT outTab c b)).map (fun c => (decC c : Cfg w m))).toFinset := by
  ext c'
  simp only [δ, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map,
    List.mem_flatMap]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hs⟩
    obtain ⟨c₂, h1, h2⟩ := (succC_spec nbL dL dT hOut c b hb c').1 hs
    exact ⟨c₂, ⟨c, hc, h1⟩, h2⟩
  · rintro ⟨c₂, ⟨c, hc, h1⟩, h2⟩
    exact ⟨decC c, ⟨c, hc, rfl⟩, (succC_spec nbL dL dT hOut c b hb c').2 ⟨c₂, h1, h2⟩⟩


end CodeStep

/-! ## Bit masks -/

def maskOf (L : List ℕ) : ℕ := L.foldr (fun c acc => acc ||| (1 <<< c)) 0

theorem testBit_maskOf (L : List ℕ) (j : ℕ) : (maskOf L).testBit j = true ↔ j ∈ L := by
  induction L with
  | nil => simp [maskOf]
  | cons c L ih =>
    simp only [maskOf, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq, List.mem_cons]
    tauto

theorem mem_iff_of_mask {L₁ L₂ : List ℕ} (h : maskOf L₁ = maskOf L₂) (j : ℕ) :
    j ∈ L₁ ↔ j ∈ L₂ := by
  rw [← testBit_maskOf, ← testBit_maskOf, h]

theorem toFinset_map_of_mask {α : Type*} [DecidableEq α] (f : ℕ → α) {L₁ L₂ : List ℕ}
    (h : maskOf L₁ = maskOf L₂) : (L₁.map f).toFinset = (L₂.map f).toFinset := by
  ext a; simp only [List.mem_toFinset, List.mem_map, mem_iff_of_mask h]

/-! ## The automaton tables -/

section DFA
variable (nbL : ℕ → ℕ → ℕ → ℕ → Prop) [∀ a b c d, Decidable (nbL a b c d)] (dL dT : Bool)
variable (stT nxT : List (List ℕ)) (D : ℕ) (outTab : List (List (List ℕ)))

variable (w m) in
def SD (d : ℕ) : Finset (Cfg w m) := ((stT.getD d []).map (fun c => (decC c : Cfg w m))).toFinset

def nextD (d b : ℕ) : ℕ := (nxT.getD d []).getD b 0

variable (w m) in
def initC : List ℕ :=
  ((List.range (KO w m)).filter (fun q => q == 0 ||
    decide (okSt dT (upd (fun _ => 1) (dec (q - 1) : Ltr w m))))).map
    (fun q => mkC w m q 0 (encS (fun _ : Fin w => (1 : Fin 3))))

variable (w m) in
def rowOK (d : ℕ) : Bool :=
  (List.range ((m + 1) ^ w)).all (fun b =>
    decide (nextD nxT d b < D) &&
    maskOf ((stT.getD d []).flatMap (fun c => succC w m dL dT outTab c b)) ==
      maskOf (stT.getD (nextD nxT d b) []))

variable (w m) in
def outRowOK (l : ℕ) : Bool :=
  (List.range ((m + 1) ^ w)).all (fun x => (List.range (KO w m)).all (fun q =>
    outL outTab l x q == enc (out nbL (decO l) (dec x : Ltr w m) (decO q))))

variable (w m) in
def checkT : Bool :=
  (List.range (KO w m)).all (fun l => outRowOK w m nbL outTab l) &&
  maskOf (initC w m dT) == maskOf (stT.getD 0 []) && decide (0 < D) &&
  (List.range D).all (fun d => rowOK w m dL dT stT nxT D outTab d)

variable (w m) in
def rowsOK (lo len : ℕ) : Bool :=
  (List.range' lo len).all (fun d => rowOK w m dL dT stT nxT D outTab d)

variable {nbL dL dT stT nxT D outTab} in
theorem rowsOK_spec {lo len : ℕ} (h : rowsOK w m dL dT stT nxT D outTab lo len = true) (d : ℕ)
    (h1 : lo ≤ d) (h2 : d < lo + len) : rowOK w m dL dT stT nxT D outTab d = true := by
  simp only [rowsOK, List.all_eq_true, List.mem_range'] at h
  exact h d ⟨d - lo, by omega, by omega⟩

theorem all_range'_spec {p : ℕ → Bool} {lo len : ℕ} (h : (List.range' lo len).all p = true)
    (d : ℕ) (h1 : lo ≤ d) (h2 : d < lo + len) : p d = true := by
  simp only [List.all_eq_true, List.mem_range'] at h
  exact h d ⟨d - lo, by omega, by omega⟩

variable {nbL dL dT stT nxT D outTab} in
theorem checkT_of
    (hO : ∀ l < KO w m, outRowOK w m nbL outTab l = true)
    (h0 : (maskOf (initC w m dT) == maskOf (stT.getD 0 []) && decide (0 < D)) = true)
    (hr : ∀ d < D, rowOK w m dL dT stT nxT D outTab d = true) :
    checkT w m nbL dL dT stT nxT D outTab = true := by
  have hO' : (List.range (KO w m)).all (fun l => outRowOK w m nbL outTab l) = true := by
    simp only [List.all_eq_true, List.mem_range]; exact hO
  simp only [checkT, hO', h0, Bool.true_and, List.all_eq_true, List.mem_range]
  exact hr

variable (w m) in
def run : {n : ℕ} → (Fin n → Ltr w m) → ℕ
  | 0, _ => 0
  | n + 1, B => nextD nxT (run (Fin.init B)) (enc (B (Fin.last n)))

theorem run_snoc {n : ℕ} (B : Fin n → Ltr w m) (x : Ltr w m) :
    run w m nxT (Fin.snoc B x : Fin (n + 1) → Ltr w m) = nextD nxT (run w m nxT B) (enc x) := by
  simp only [run, Fin.init_snoc, Fin.snoc_last]

variable {nbL dL dT stT nxT D outTab}

theorem checkT_spec (hT : checkT w m nbL dL dT stT nxT D outTab = true) :
    (∀ l < KO w m, ∀ x < (m + 1) ^ w, ∀ q < KO w m,
      outL outTab l x q = enc (out nbL (decO l) (dec x : Ltr w m) (decO q))) ∧
    maskOf (initC w m dT) = maskOf (stT.getD 0 []) ∧ 0 < D ∧
    ∀ d < D, ∀ b < (m + 1) ^ w, nextD nxT d b < D ∧
      maskOf ((stT.getD d []).flatMap (fun c => succC w m dL dT outTab c b)) =
        maskOf (stT.getD (nextD nxT d b) []) := by
  simp only [checkT, rowOK, outRowOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at hT
  obtain ⟨⟨⟨hO, h1⟩, h2⟩, h3⟩ := hT
  exact ⟨hO, h1, h2, fun d hd b hb => h3 d hd b hb⟩

open Classical in
theorem real_run (hT : checkT w m nbL dL dT stT nxT D outTab = true) :
    ∀ {n : ℕ} (B : Fin n → Ltr w m),
      run w m nxT B < D ∧ univ.filter (Rz nbL dL dT B) = SD w m stT (run w m nxT B)
  | 0, B => by
    obtain ⟨_, h1, h2, _⟩ := checkT_spec hT
    refine ⟨h2, ?_⟩
    simp only [run, SD]
    rw [← toFinset_map_of_mask _ h1]
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Rz_zero, List.mem_toFinset,
      List.mem_map, initC, List.mem_filter, List.mem_range, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    obtain ⟨q, l, st⟩ := c
    constructor
    · rintro ⟨rfl, rfl, hg⟩
      refine ⟨mkC w m (encO q) 0 (encS (fun _ : Fin w => (1 : Fin 3))),
        ⟨encO q, ⟨encO_lt q, ?_⟩, rfl⟩, ?_⟩
      · cases q with
        | none => left; rfl
        | some y =>
          right
          simp only [encO, Nat.add_sub_cancel, dec_enc]
          exact hg y rfl
      · rw [decC_mkC _ _ _ (encO_lt q) (by positivity), decO_encO, decS_encS]; rfl
    · rintro ⟨c₂, ⟨q₂, ⟨hq, hg⟩, rfl⟩, he⟩
      rw [decC_mkC _ _ _ hq (by positivity), decS_encS] at he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      refine ⟨by simp [decO], rfl, fun y hy => ?_⟩
      rcases hg with hg | hg
      · subst hg; simp [decO] at hy
      · have hq0 : q₂ ≠ 0 := by rintro rfl; simp [decO] at hy
        simp only [decO, hq0, ↓reduceIte, Option.some.injEq] at hy
        rw [← hy]; exact hg
  | n + 1, B => by
    obtain ⟨hOut, _, _, h3⟩ := checkT_spec hT
    obtain ⟨ih1, ih2⟩ := real_run hT (Fin.init B)
    have hB : B = Fin.snoc (Fin.init B) (B (Fin.last n)) := (Fin.snoc_init_self B).symm
    have hb := enc_lt (B (Fin.last n))
    obtain ⟨g1, g2⟩ := h3 _ ih1 _ hb
    have hrun : run w m nxT B = nextD nxT (run w m nxT (Fin.init B)) (enc (B (Fin.last n))) := rfl
    refine ⟨by rw [hrun]; exact g1, ?_⟩
    rw [hrun, SD, ← toFinset_map_of_mask _ g2, ← δ_code nbL dL dT hOut _ _ hb, dec_enc, ← SD, ← ih2]
    ext c'
    conv_lhs => rw [hB]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Rz_snoc, δ]


variable (w m stT) in
def accB (d : ℕ) : Bool := (stT.getD d []).any (fun c => c % KO w m == 0)

variable (w m nxT) in
/-- Number of output words of length `n` whose run ends in state `d`. -/
def NC (n d : ℕ) : ℕ := (univ.filter (fun B : Fin n → Ltr w m => run w m nxT B = d)).card

variable (w m nbL dL dT) in
/-- Number of distinct neighbourhood-minimum words of sorted words of length `n`. -/
def AC (n : ℕ) : ℕ := ((univ.filter (fun W : Fin n → Ltr w m => sortedW dL dT W)).image
  (Fmin nbL)).card

open Classical in
theorem AC_eq (hnb : ∀ t s t' s', nbL t s t' s' ↔ (t' + 1 = t ∧ nbL 1 s 0 s') ∨
      (t' = t ∧ nbL 1 s 1 s') ∨ (t' = t + 1 ∧ nbL 1 s 2 s'))
    (hT : checkT w m nbL dL dT stT nxT D outTab = true) (n : ℕ) :
    AC w m nbL dL dT n = ∑ d ∈ range D, if accB w m stT d then NC w m nxT n d else 0 := by
  have himg : (univ.filter (fun W : Fin n → Ltr w m => sortedW dL dT W)).image (Fmin nbL) =
      univ.filter (fun B : Fin n → Ltr w m => accB w m stT (run w m nxT B) = true) := by
    ext B
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [image_iff nbL dL dT hnb B]
    obtain ⟨_, h2⟩ := real_run hT B
    constructor
    · rintro ⟨c, hc, hc1⟩
      have : c ∈ univ.filter (Rz nbL dL dT B) := by simp [hc]
      rw [h2, SD] at this
      simp only [List.mem_toFinset, List.mem_map] at this
      obtain ⟨c₀, hc₀, rfl⟩ := this
      simp only [accB, List.any_eq_true, beq_iff_eq]
      refine ⟨c₀, hc₀, ?_⟩
      simp only [decC] at hc1
      exact decO_ne_none.1 hc1
    · intro h
      simp only [accB, List.any_eq_true, beq_iff_eq] at h
      obtain ⟨c₀, hc₀, h0⟩ := h
      have : (decC c₀ : Cfg w m) ∈ univ.filter (Rz nbL dL dT B) := by
        rw [h2, SD]; simp only [List.mem_toFinset, List.mem_map]; exact ⟨c₀, hc₀, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact ⟨_, this, by simp [decC, h0, decO]⟩
  unfold AC
  rw [himg, Finset.card_eq_sum_card_fiberwise (f := fun B => run w m nxT B) (t := range D)]
  · apply Finset.sum_congr rfl
    intro d _
    unfold NC
    split
    · congr 1; ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨by rw [h]; assumption, h⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro B hB h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      rw [h] at hB; simp_all
  · intro B _
    simp only [Finset.coe_range, Set.mem_Iio]
    exact (real_run hT B).1

theorem sum_enc (g : ℕ → ℕ) :
    ∑ x : Ltr w m, g (enc x) = ∑ b ∈ range ((m + 1) ^ w), g b := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [enc_eq]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ (fun _ => rfl)

theorem NC_zero (d : ℕ) : NC w m nxT 0 d = if d = 0 then 1 else 0 := by
  unfold NC
  split
  · rename_i h; subst h
    rw [Finset.filter_true_of_mem]
    · simp
    · intro B _; rfl
  · rename_i h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro B _; exact fun h' => h h'.symm

theorem NC_succ (hT : checkT w m nbL dL dT stT nxT D outTab = true) (n d' : ℕ) :
    NC w m nxT (n + 1) d' = ∑ d ∈ range D, ∑ b ∈ range ((m + 1) ^ w),
      if nextD nxT d b = d' then NC w m nxT n d else 0 := by
  unfold NC
  rw [Finset.card_filter, ← (Fin.snocEquiv (fun _ => Ltr w m)).sum_comp, Fintype.sum_prod_type]
  have hs : ∀ x (y : Fin n → Ltr w m),
      (Fin.snocEquiv (fun _ => Ltr w m)) (x, y) = Fin.snoc y x := fun _ _ => rfl
  simp only [hs, run_snoc]
  have key : ∀ b, ∑ y : Fin n → Ltr w m, (if nextD nxT (run w m nxT y) b = d' then 1 else 0) =
      ∑ d ∈ range D, if nextD nxT d b = d' then
        (univ.filter (fun B : Fin n → Ltr w m => run w m nxT B = d)).card else 0 := by
    intro b
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range D)
      (g := fun y => run w m nxT y) (fun y _ => by simpa using (real_run hT y).1)]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_congr rfl (g := fun _ => if nextD nxT d b = d' then 1 else 0)
      (fun y hy => by simp only [Finset.mem_filter] at hy; rw [hy.2])]
    rw [Finset.sum_const, smul_eq_mul]
    split <;> simp
  rw [Finset.sum_congr rfl (fun x _ => key (enc x)), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  exact sum_enc (fun b => if nextD nxT d b = d' then
    (univ.filter (fun B : Fin n → Ltr w m => run w m nxT B = d)).card else 0)


/-! ## Count vectors and the annihilation certificate -/


theorem sum_zip_getD {α : Type*} (f : α → ℕ → ℕ) (da : α) :
    ∀ (l1 : List α) (l2 : List ℕ), l1.length = l2.length →
      ((l1.zip l2).map (fun p => f p.1 p.2)).sum =
        ∑ i ∈ range l1.length, f (l1.getD i da) (l2.getD i 0)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l1, b :: l2, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, sum_zip_getD f da l1 l2 h,
      List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

theorem count_eq_sum (row : List ℕ) (x : ℕ) :
    row.count x = ∑ b ∈ range row.length, if row.getD b 0 = x then 1 else 0 := by
  induction row with
  | nil => simp
  | cons a row ih =>
    rw [List.count_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, beq_iff_eq]

variable (w m nxT D) in
def stepV (v : List ℕ) : List ℕ :=
  (List.range D).map (fun d' => ((nxT.zip v).map (fun p => p.1.count d' * p.2)).sum)

variable (w m nxT D) in
def stepOK (vecT : List (List ℕ)) (k : ℕ) : Bool :=
  vecT.getD (k + 1) [] == stepV nxT D (vecT.getD k [])

variable (w m nxT D) in
def checkLen (vecT : List (List ℕ)) : Bool :=
  decide (nxT.length = D) && nxT.all (fun r => r.length == (m + 1) ^ w) &&
    vecT.all (fun v => v.length == D)

variable (w m nxT D) in
def checkV (vecT : List (List ℕ)) : Bool :=
  checkLen w m nxT D vecT &&
  vecT.getD 0 [] == (List.range D).map (fun d => if d = 0 then 1 else 0) &&
  (List.range (vecT.length - 1)).all (fun k => stepOK nxT D vecT k)

theorem checkV_of (vecT : List (List ℕ)) (hl : checkLen w m nxT D vecT = true)
    (h0 : (vecT.getD 0 [] == (List.range D).map (fun d => if d = 0 then 1 else 0)) = true)
    (hs : ∀ k < vecT.length - 1, stepOK nxT D vecT k = true) :
    checkV w m nxT D vecT = true := by
  simp only [checkV, hl, h0, Bool.true_and, List.all_eq_true, List.mem_range]
  exact hs

theorem getD_map_range (f : ℕ → ℕ) (D d : ℕ) (hd : d < D) :
    ((List.range D).map f).getD d 0 = f d := by
  rw [List.getD_eq_getElem _ _ (by simpa using hd)]
  simp

theorem stepV_getD (hn : nxT.length = D) (hr : ∀ r ∈ nxT, r.length = (m + 1) ^ w)
    (v : List ℕ) (hv : v.length = D) (d' : ℕ) (hd' : d' < D) :
    (stepV nxT D v).getD d' 0 = ∑ d ∈ range D, ∑ b ∈ range ((m + 1) ^ w),
      if nextD nxT d b = d' then v.getD d 0 else 0 := by
  rw [stepV, getD_map_range _ _ _ hd',
    sum_zip_getD (fun r x => r.count d' * x) [] nxT v (by rw [hn, hv]), hn]
  apply Finset.sum_congr rfl; intro d hd
  simp only [Finset.mem_range] at hd
  have hrow : (nxT.getD d []).length = (m + 1) ^ w := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hr _ (List.getElem_mem _)
  rw [count_eq_sum, hrow, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro b _
  simp only [nextD]
  by_cases h : (nxT.getD d []).getD b 0 = d' <;> simp only [h, ↓reduceIte, one_mul, zero_mul]

theorem vec_spec (hT : checkT w m nbL dL dT stT nxT D outTab = true) (vecT : List (List ℕ))
    (hV : checkV w m nxT D vecT = true) :
    ∀ k < vecT.length, ∀ d < D, (vecT.getD k []).getD d 0 = NC w m nxT k d := by
  simp only [checkV, checkLen, stepOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at hV
  obtain ⟨⟨⟨⟨hn, hr⟩, hvl⟩, h0⟩, hs⟩ := hV
  intro k
  induction k with
  | zero =>
    intro _ d hd
    rw [h0, getD_map_range _ _ _ hd, NC_zero]
  | succ k ih =>
    intro hk d' hd'
    have hvk : (vecT.getD k []).length = D := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact hvl _ (List.getElem_mem _)
    rw [hs k (by omega), stepV_getD hn hr _ hvk d' hd', NC_succ hT]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro b _
    rw [ih (by omega) d (by simpa using hd)]

variable (stT) in
def liveB (d : ℕ) : Bool := !(stT.getD d []).isEmpty

variable (w m stT nxT D) in
def checkLive : Bool :=
  (List.range D).all (fun d => (List.range ((m + 1) ^ w)).all (fun b =>
    liveB stT d || !liveB stT (nextD nxT d b)))

variable (w m nxT) in
/-- `e`-th difference of the state counts. -/
def UC (e n d : ℕ) : ℤ :=
  ∑ i ∈ range (e + 1), (-1) ^ i * (e.choose i : ℤ) * (NC w m nxT (n + e - i) d : ℤ)

theorem UC_succ (hT : checkT w m nbL dL dT stT nxT D outTab = true) (e n d' : ℕ) :
    UC w m nxT e (n + 1) d' = ∑ d ∈ range D, ∑ b ∈ range ((m + 1) ^ w),
      if nextD nxT d b = d' then UC w m nxT e n d else 0 := by
  unfold UC
  have : ∀ i ∈ range (e + 1), (-1) ^ i * (e.choose i : ℤ) * (NC w m nxT (n + 1 + e - i) d' : ℤ) =
      ∑ d ∈ range D, ∑ b ∈ range ((m + 1) ^ w), if nextD nxT d b = d' then
        (-1) ^ i * (e.choose i : ℤ) * (NC w m nxT (n + e - i) d : ℤ) else 0 := by
    intro i hi
    simp only [Finset.mem_range] at hi
    have e1 : n + 1 + e - i = (n + e - i) + 1 := by omega
    rw [e1, NC_succ hT]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    split <;> simp
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  split <;> simp

theorem UC_zero (hT : checkT w m nbL dL dT stT nxT D outTab = true)
    (hL : checkLive w m stT nxT D = true) (e n₁ : ℕ)
    (h₁ : ∀ d < D, liveB stT d = true → UC w m nxT e n₁ d = 0) :
    ∀ n, n₁ ≤ n → ∀ d < D, liveB stT d = true → UC w m nxT e n d = 0 := by
  simp only [checkLive, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hL
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h₁
  | succ n _ ih =>
    intro d' _ hd'
    rw [UC_succ hT]
    apply Finset.sum_eq_zero; intro d hd
    apply Finset.sum_eq_zero; intro b hb
    simp only [Finset.mem_range] at hd hb
    split
    · rename_i hn
      rcases hL d hd b hb with h | h
      · exact ih d hd h
      · rw [hn] at h; simp [h] at hd'
    · rfl

theorem AC_rec (hnb : ∀ t s t' s', nbL t s t' s' ↔ (t' + 1 = t ∧ nbL 1 s 0 s') ∨
      (t' = t ∧ nbL 1 s 1 s') ∨ (t' = t + 1 ∧ nbL 1 s 2 s'))
    (hT : checkT w m nbL dL dT stT nxT D outTab = true)
    (hL : checkLive w m stT nxT D = true) (e n₁ : ℕ)
    (h₁ : ∀ d < D, liveB stT d = true → UC w m nxT e n₁ d = 0) (n : ℕ) (hn : n₁ ≤ n) :
    ∑ i ∈ range (e + 1), (-1) ^ i * (e.choose i : ℤ) * (AC w m nbL dL dT (n + e - i) : ℤ) = 0 := by
  have : ∀ i ∈ range (e + 1), (-1) ^ i * (e.choose i : ℤ) * (AC w m nbL dL dT (n + e - i) : ℤ) =
      ∑ d ∈ range D, if accB w m stT d then
        (-1) ^ i * (e.choose i : ℤ) * (NC w m nxT (n + e - i) d : ℤ) else 0 := by
    intro i _
    rw [AC_eq hnb hT]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    split <;> simp
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  apply Finset.sum_eq_zero; intro d hd
  simp only [Finset.mem_range] at hd
  split
  · rename_i ha
    have hl : liveB stT d = true := by
      simp only [accB, List.any_eq_true] at ha
      obtain ⟨c, hc, _⟩ := ha
      simp only [liveB, Bool.not_eq_true', List.isEmpty_eq_false_iff]
      rintro h; rw [h] at hc; simp at hc
    have := UC_zero hT hL e n₁ h₁ n hn d hd hl
    unfold UC at this
    exact this
  · simp


variable (w m stT D) in
def valsOf (vecT : List (List ℕ)) (k : ℕ) : ℕ :=
  ∑ d ∈ range D, if accB w m stT d then (vecT.getD k []).getD d 0 else 0

theorem AC_vals (hnb : ∀ t s t' s', nbL t s t' s' ↔ (t' + 1 = t ∧ nbL 1 s 0 s') ∨
      (t' = t ∧ nbL 1 s 1 s') ∨ (t' = t + 1 ∧ nbL 1 s 2 s'))
    (hT : checkT w m nbL dL dT stT nxT D outTab = true) (vecT : List (List ℕ))
    (hV : checkV w m nxT D vecT = true) (k : ℕ) (hk : k < vecT.length) :
    AC w m nbL dL dT k = valsOf w m stT D vecT k := by
  rw [AC_eq hnb hT, valsOf]
  apply Finset.sum_congr rfl; intro d hd
  rw [vec_spec hT vecT hV k hk d (by simpa using hd)]

variable (stT D) in
def checkU (vecT : List (List ℕ)) (e n₁ : ℕ) : Bool :=
  decide (n₁ + e < vecT.length) &&
  (List.range D).all (fun d => !liveB stT d || decide ((∑ i ∈ range (e + 1),
    (-1) ^ i * (e.choose i : ℤ) * ((vecT.getD (n₁ + e - i) []).getD d 0 : ℤ)) = 0))

theorem rec_tables (hnb : ∀ t s t' s', nbL t s t' s' ↔ (t' + 1 = t ∧ nbL 1 s 0 s') ∨
      (t' = t ∧ nbL 1 s 1 s') ∨ (t' = t + 1 ∧ nbL 1 s 2 s'))
    (hT : checkT w m nbL dL dT stT nxT D outTab = true)
    (hL : checkLive w m stT nxT D = true) (vecT : List (List ℕ))
    (hV : checkV w m nxT D vecT = true) (e n₁ : ℕ) (hU : checkU stT D vecT e n₁ = true)
    (n : ℕ) (hn : n₁ ≤ n) :
    ∑ i ∈ range (e + 1), (-1) ^ i * (e.choose i : ℤ) * (AC w m nbL dL dT (n + e - i) : ℤ) = 0 := by
  simp only [checkU, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true'] at hU
  obtain ⟨hlen, hU⟩ := hU
  refine AC_rec hnb hT hL e n₁ (fun d hd hl => ?_) n hn
  rcases hU d hd with h | h
  · rw [h] at hl; cases hl
  · rw [← h]; unfold UC
    apply Finset.sum_congr rfl; intro i hi
    simp only [Finset.mem_range] at hi
    rw [vec_spec hT vecT hV _ (by omega) d hd]

end DFA

/-! ## Generating functions -/

section GF
open PowerSeries

theorem coeff_mk_mul_one_sub_X_pow (c : ℕ → ℚ) (e k : ℕ) :
    coeff k (mk c * (1 - X) ^ e) = ∑ i ∈ range (e + 1),
      if i ≤ k then (-1) ^ i * (e.choose i : ℚ) * c (k - i) else 0 := by
  have h1 : (1 - X : PowerSeries ℚ) ^ e = ∑ i ∈ range (e + 1), C ((-1) ^ i * (e.choose i : ℚ)) * X ^ i := by
    rw [show (1 - X : PowerSeries ℚ) = -X + 1 by ring, add_pow]
    apply Finset.sum_congr rfl; intro i _
    simp only [one_pow, mul_one, map_mul, map_pow, map_neg, map_one, map_natCast]
    rw [neg_pow]; ring
  rw [h1, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [mul_comm (C _), ← mul_assoc, coeff_mul_C, coeff_mul_X_pow', coeff_mk]
  split <;> ring

theorem coeff_poly (P : List ℚ) (k : ℕ) :
    coeff k (∑ j ∈ range P.length, C (P.getD j 0) * X ^ j) = P.getD k 0 := by
  rw [map_sum]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split
  · rfl
  · rename_i h; simp only [Finset.mem_range, not_lt] at h
    rw [List.getD_eq_default _ _ h]

theorem gf_main (a : ℕ → ℕ) (e n₁ K₁ : ℕ) (P : List ℤ)
    (hrec : ∀ n, n₁ ≤ n → ∑ i ∈ range (e + 1), (-1) ^ i * (e.choose i : ℤ) * (a (n + e - i) : ℤ) = 0)
    (hK : n₁ + e ≤ K₁) (hK' : e + 1 ≤ K₁) (hP : P.length ≤ K₁)
    (hsmall : ∀ k < K₁, (∑ i ∈ range (e + 1), if i ≤ k then (-1) ^ i * (e.choose i : ℤ) *
      (if k - i = 0 then 0 else (a (k - i) : ℤ)) else 0) = P.getD k 0) :
    mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ e =
      ∑ j ∈ range P.length, C ((P.getD j 0 : ℤ) : ℚ) * X ^ j := by
  have hP' : ∀ j, (((P.map (Int.cast : ℤ → ℚ)).getD j 0) : ℚ) = ((P.getD j 0 : ℤ) : ℚ) := by
    intro j
    by_cases hj : j < P.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj]; simp
    · simp only [not_lt] at hj
      rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ hj]; simp
  have e1 : ∑ j ∈ range P.length, C ((P.getD j 0 : ℤ) : ℚ) * X ^ j =
      ∑ j ∈ range (P.map (Int.cast : ℤ → ℚ)).length,
        C ((P.map (Int.cast : ℤ → ℚ)).getD j 0) * X ^ j := by
    rw [List.length_map]; apply Finset.sum_congr rfl; intro j _; rw [hP']
  rw [e1]
  ext k
  rw [coeff_mk_mul_one_sub_X_pow, coeff_poly, hP']
  by_cases hk : k < K₁
  · rw [← hsmall k hk]; push_cast
    apply Finset.sum_congr rfl; intro i _
    by_cases h1 : i ≤ k
    · by_cases h2 : k - i = 0
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  · simp only [not_lt] at hk
    rw [List.getD_eq_default _ _ (by omega)]
    have := hrec (k - e) (by omega)
    have e2 : k - e + e = k := by omega
    rw [e2] at this
    have e3 : ((0 : ℤ) : ℚ) = ((∑ i ∈ range (e + 1), (-1) ^ i * (e.choose i : ℤ) *
        (a (k - i) : ℤ) : ℤ) : ℚ) := by rw [this]
    rw [e3]; push_cast
    apply Finset.sum_congr rfl; intro i hi
    simp only [Finset.mem_range] at hi
    rw [if_pos (by omega), if_neg (by omega)]

end GF

/-! ## Arrays read column by column -/

section Transpose
variable (nb : ℕ → ℕ → ℕ → ℕ → Prop) [∀ a b c d, Decidable (nb a b c d)]

def nbT (t s t' s' : ℕ) : Prop := nb s t s' t'

instance (t s t' s' : ℕ) : Decidable (nbT nb t s t' s') := by unfold nbT; infer_instance

def sortedT (dL : Bool) {n : ℕ} (A : Fin w → Fin n → Fin (m + 1)) : Prop :=
  Monotone (fun i => List.ofFn (A i)) ∧ ordB dL (fun j => List.ofFn (fun i => A i j))

instance (dL : Bool) {n : ℕ} (A : Fin w → Fin n → Fin (m + 1)) : Decidable (sortedT dL A) := by
  unfold sortedT ordB; split <;> infer_instance

def minT {n : ℕ} (A : Fin w → Fin n → Fin (m + 1)) : Fin w → Fin n → Fin (m + 1) := fun i j =>
  ((univ : Finset (Fin w × Fin n)).filter (fun p => nb i j p.1 p.2)).inf (fun p => A p.1 p.2)

variable (w m) in
def ACT (dL : Bool) (n : ℕ) : ℕ :=
  ((univ.filter (fun A : Fin w → Fin n → Fin (m + 1) => sortedT dL A)).image (minT nb)).card

def tau {n : ℕ} (A : Fin w → Fin n → Fin (m + 1)) : Fin n → Ltr w m := fun t s => A s t

theorem tau_inj {n : ℕ} : Function.Injective (tau (w := w) (m := m) (n := n)) := by
  intro A B h; funext s t; exact congrFun (congrFun h t) s

theorem Fmin_tau {n : ℕ} (A : Fin w → Fin n → Fin (m + 1)) :
    Fmin (nbT nb) (tau A) = tau (minT nb A) := by
  funext t s
  simp only [Fmin, tau, minT, nbT]
  apply le_antisymm
  · apply Finset.le_inf; rintro ⟨i, j⟩ hp
    exact Finset.inf_le (b := (j, i)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩)
  · apply Finset.le_inf; rintro ⟨j, i⟩ hp
    exact Finset.inf_le (b := (i, j)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩)

theorem ACT_eq (dL : Bool) (n : ℕ) : ACT w m nb dL n = AC w m (nbT nb) dL true n := by
  unfold ACT AC
  rw [← Finset.card_image_of_injective _ tau_inj, Finset.image_image]
  have h1 : (tau ∘ minT nb : (Fin w → Fin n → Fin (m + 1)) → Fin n → Ltr w m) =
      Fmin (nbT nb) ∘ tau := by funext A; exact (Fmin_tau nb A).symm
  rw [h1, ← Finset.image_image]
  congr 2
  ext W
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨A, ⟨h1, h2⟩, rfl⟩
    exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun s t => W t s, ⟨h2, h1⟩, rfl⟩

end Transpose

end MinNbLib


namespace OMA.P_oeis_a219287

open OMA.S_oeis_a219287 MinNbLib Finset PowerSeries

theorem a_eq (n : ℕ) : a n = AC 4 1 nb true true n := by
  unfold a AC IsSorted minNb Fmin sortedW ordB track
  rfl

theorem hnb : ∀ t s t' s', nb t s t' s' ↔ (t' + 1 = t ∧ nb 1 s 0 s') ∨
    (t' = t ∧ nb 1 s 1 s') ∨ (t' = t + 1 ∧ nb 1 s 2 s') := by
  intro t s t' s'
  unfold nb
  have e1 : ∀ x : ℕ, (x = x + 1 + 1) = False := fun x => by simp; omega
  have e2 : ∀ x : ℕ, (x + 1 + 1 = x) = False := fun x => by simp; omega
  rcases (by omega : t' + 1 = t ∨ t' = t ∨ t' = t + 1 ∨ (t' ≠ t ∧ t' + 1 ≠ t ∧ t' ≠ t + 1)) with
    h | h | h | ⟨h1, h2, h3⟩
  · subst h; simp [e1, e2]; try tauto
  · subst h; simp [e1, e2]; try tauto
  · subst h; simp [e1, e2]; try tauto
  · simp [h1, h2, h3]

/-- Configuration codes of the automaton states. -/
def stT : List (List ℕ) := [[11560, 11561, 11569, 11573, 11575, 11576], [9112, 9117, 9119, 9120, 9121, 9125, 9127, 9128, 10917, 10918, 11528, 11577, 11578, 11586, 11590, 11592, 11593], [], [10914, 10925, 10926, 10927, 10929, 10930, 11536], [11526, 11540, 11541, 11542], [11832, 11848], [8177, 8180, 8181, 8182, 8184, 8185, 8188, 8189, 8190, 8192, 8193, 8316, 8317, 8320, 8321, 8789, 8791, 8795, 8796, 8797, 8799, 8803, 8804, 8805, 8927, 8931, 8933, 9095, 9103, 9111, 9112, 9117, 9119, 9120, 9121, 9125, 9127, 9128, 10455, 10457, 10458, 10459, 10465, 10466, 10467, 10469, 10470, 10471, 10761, 10765, 10773, 10777, 10914, 10917, 10918, 10925, 10926, 10927, 10929, 10930, 11305, 11307, 11315, 11319, 11321, 11526, 11528, 11536, 11540, 11541, 11542, 11577, 11578, 11586, 11590, 11592, 11593, 11832, 11848], [8313, 8324, 8325, 8326, 8328, 8329, 8925, 8935, 8939, 8940, 8941, 9231, 9247], [7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8296, 8304, 8308, 8312, 8840, 8846, 8848, 8850, 8854, 8856, 10661, 10663, 10917, 10918], [10669, 10671, 10914, 10925, 10926, 10927, 10929, 10930], [10659, 10673, 10674, 10675, 10965, 10981], [10646, 11528], [10642, 10654, 10656, 10658, 11536], [11543, 11559], [7854, 7856, 7857, 7858, 7860, 7861, 7862, 7864, 7865, 7866, 7868, 7869, 7870, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 7922, 7924, 7926, 7928, 7929, 7930, 7932, 7934, 7936, 7937, 7938, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8007, 8015, 8019, 8023, 8041, 8045, 8049, 8053, 8055, 8057, 8060, 8062, 8068, 8070, 8160, 8164, 8168, 8172, 8176, 8177, 8180, 8181, 8182, 8184, 8185, 8188, 8189, 8190, 8192, 8193, 8228, 8236, 8244, 8296, 8304, 8308, 8312, 8313, 8316, 8317, 8320, 8321, 8324, 8325, 8326, 8328, 8329, 8704, 8706, 8710, 8712, 8714, 8718, 8720, 8789, 8791, 8795, 8796, 8797, 8799, 8803, 8804, 8805, 8840, 8846, 8848, 8850, 8854, 8856, 8927, 8931, 8933, 8935, 9095, 9103, 9111, 9112, 9117, 9119, 9120, 9121, 9125, 9127, 9128, 10438, 10440, 10442, 10448, 10450, 10452, 10454, 10455, 10457, 10458, 10459, 10465, 10466, 10467, 10469, 10470, 10471, 10472, 10476, 10484, 10488, 10642, 10646, 10654, 10656, 10658, 10659, 10661, 10663, 10669, 10671, 10673, 10674, 10675, 10761, 10765, 10773, 10777, 10914, 10917, 10918, 10925, 10926, 10927, 10929, 10930, 11305, 11307, 11315, 11319, 11321, 11526, 11528, 11536, 11540, 11541, 11542, 11577, 11578, 11586, 11590, 11592, 11593, 11832, 11848], [8296, 8304, 8308, 8312, 10761, 10765, 10773, 10777, 11543, 11559], [8806, 8814, 8822, 10676, 10692], [9095, 9103, 9111, 10965, 10981], [8058, 8064, 8066, 8072, 8073, 8074, 8364, 8380, 8925, 8931, 8933, 8939, 8940, 8941], [8942, 8958], [9231, 9247], [8313, 8324, 8325, 8326, 8328, 8329, 8925, 8935, 8939, 8940, 8941, 9231, 9247, 10642, 10654, 10656, 10658, 10669, 10671, 10914, 10925, 10926, 10927, 10929, 10930, 11536], [10659, 10673, 10674, 10675, 10965, 10981, 11526, 11540, 11541, 11542], [7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8045, 8049, 8060, 8062, 8296, 8304, 8308, 8312, 8316, 8317, 8320, 8321, 8840, 8846, 8848, 8850, 8854, 8856, 8927], [8064, 8066, 8931, 8933], [8041, 8053, 8055, 8057, 8068, 8070, 8313, 8324, 8325, 8326, 8328, 8329, 8935], [8058, 8072, 8073, 8074, 8364, 8380, 8925, 8939, 8940, 8941], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7871, 7875, 7879, 7883, 7887, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 7922, 7924, 7926, 7928, 7929, 7930, 7932, 7934, 7936, 7937, 7938, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8007, 8015, 8019, 8023, 8045, 8049, 8060, 8062, 8064, 8066, 8840, 8846, 8848, 8850, 8854, 8856, 10438, 10440, 10442, 10448, 10450, 10452, 10454, 10455, 10457, 10458, 10459, 10465, 10466, 10467, 10469, 10470, 10471, 10472, 10476, 10484, 10488, 10761, 10765, 10773, 10777], [8296, 8304, 8308, 8312, 8806, 8814, 8822], [7939, 7947, 7955], [8228, 8236, 8244], [8041, 8053, 8055, 8057, 8058, 8068, 8070, 8072, 8073, 8074], [8075, 8091], [8364, 8380], [7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8007, 8015, 8019, 8023, 8296, 8304, 8308, 8312, 10661, 10663, 10917, 10918], [10646, 10661, 10663], [10642, 10654, 10656, 10658, 10669, 10671], [10659, 10673, 10674, 10675], [10676, 10692], [10965, 10981], [11305, 11307, 11315, 11319, 11321], [10472, 10476, 10484, 10488], [8840, 8846, 8848, 8850, 8854, 8856, 10646], [8007, 8015, 8019, 8023], [10642, 10654, 10656, 10658], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7854, 7856, 7857, 7858, 7860, 7861, 7862, 7864, 7865, 7866, 7868, 7869, 7870, 7871, 7875, 7879, 7883, 7887, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 7922, 7924, 7926, 7928, 7929, 7930, 7932, 7934, 7936, 7937, 7938, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8007, 8015, 8019, 8023, 8041, 8045, 8049, 8053, 8055, 8057, 8058, 8060, 8062, 8064, 8066, 8068, 8070, 8072, 8073, 8074, 8160, 8164, 8168, 8172, 8176, 8177, 8180, 8181, 8182, 8184, 8185, 8188, 8189, 8190, 8192, 8193, 8228, 8236, 8244, 8296, 8304, 8308, 8312, 8313, 8316, 8317, 8320, 8321, 8324, 8325, 8326, 8328, 8329, 8704, 8706, 8710, 8712, 8714, 8718, 8720, 8789, 8791, 8795, 8796, 8797, 8799, 8803, 8804, 8805, 8840, 8846, 8848, 8850, 8854, 8856, 8927, 8931, 8933, 8935, 9095, 9103, 9111, 9112, 9117, 9119, 9120, 9121, 9125, 9127, 9128, 10438, 10440, 10442, 10448, 10450, 10452, 10454, 10455, 10457, 10458, 10459, 10465, 10466, 10467, 10469, 10470, 10471, 10472, 10476, 10484, 10488, 10642, 10646, 10654, 10656, 10658, 10659, 10661, 10663, 10669, 10671, 10673, 10674, 10675, 10761, 10765, 10773, 10777, 10914, 10917, 10918, 10925, 10926, 10927, 10929, 10930, 11305, 11307, 11315, 11319, 11321, 11526, 11528, 11536, 11540, 11541, 11542, 11577, 11578, 11586, 11590, 11592, 11593, 11832, 11848], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8160, 8164, 8168, 8172, 8176, 8296, 8304, 8308, 8312, 8806, 8814, 8822, 8942, 8958, 10472, 10476, 10484, 10488, 10676, 10692, 10761, 10765, 10773, 10777, 11543, 11559], [7939, 7947, 7955, 8075, 8091, 8806, 8814, 8822, 10676, 10692], [7939, 7947, 7955, 8228, 8236, 8244, 8364, 8380, 9095, 9103, 9111, 10676, 10692, 10965, 10981], [8075, 8091, 8942, 8958], [8364, 8380, 9231, 9247], [8041, 8053, 8055, 8057, 8058, 8068, 8070, 8072, 8073, 8074, 8313, 8324, 8325, 8326, 8328, 8329, 8925, 8935, 8939, 8940, 8941, 9231, 9247, 10642, 10654, 10656, 10658, 10669, 10671, 10914, 10925, 10926, 10927, 10929, 10930, 11536], [8075, 8091, 8364, 8380], [8058, 8072, 8073, 8074, 8364, 8380, 10659, 10673, 10674, 10675, 10965, 10981, 11526, 11540, 11541, 11542], [8075, 8091, 10676, 10692], [10676, 10692, 11543, 11559], [8296, 8304, 8308, 8312, 10761, 10765, 10773, 10777], [8228, 8236, 8244, 10965, 10981], [8806, 8814, 8822], [9095, 9103, 9111], [7905, 7909, 7911, 7913, 7917, 7919, 7921, 8045, 8049, 8060, 8062, 8927], [7939, 7947, 7955, 8806, 8814, 8822], [8041, 8053, 8055, 8057, 8068, 8070, 8935], [8058, 8072, 8073, 8074, 8925, 8939, 8940, 8941], [7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8007, 8015, 8019, 8023, 8045, 8049, 8060, 8062, 8296, 8304, 8308, 8312, 8316, 8317, 8320, 8321, 8840, 8846, 8848, 8850, 8854, 8856, 8927, 10646, 10661, 10663, 10917, 10918], [8041, 8053, 8055, 8057, 8068, 8070, 8313, 8324, 8325, 8326, 8328, 8329, 8935, 10642, 10654, 10656, 10658, 10669, 10671, 10914, 10925, 10926, 10927, 10929, 10930], [8058, 8072, 8073, 8074, 8364, 8380, 8925, 8939, 8940, 8941, 10659, 10673, 10674, 10675, 10965, 10981], [10646, 10661, 10663, 11528], [10642, 10654, 10656, 10658, 10669, 10671, 11536], [10659, 10673, 10674, 10675, 11526, 11540, 11541, 11542], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7854, 7856, 7857, 7858, 7860, 7861, 7862, 7864, 7865, 7866, 7868, 7869, 7870, 7871, 7875, 7879, 7883, 7887, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 7922, 7924, 7926, 7928, 7929, 7930, 7932, 7934, 7936, 7937, 7938, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8007, 8015, 8019, 8023, 8045, 8049, 8060, 8062, 8064, 8066, 8160, 8164, 8168, 8172, 8176, 8228, 8236, 8244, 8704, 8706, 8710, 8712, 8714, 8718, 8720, 8840, 8846, 8848, 8850, 8854, 8856], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8296, 8304, 8308, 8312, 8806, 8814, 8822], [7905, 7909, 7911, 7913, 7917, 7919, 7921], [7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8007, 8015, 8019, 8023, 8045, 8049, 8060, 8062, 8296, 8304, 8308, 8312, 8316, 8317, 8320, 8321, 8840, 8846, 8848, 8850, 8854, 8856], [8064, 8066], [8041, 8053, 8055, 8057, 8068, 8070, 8313, 8324, 8325, 8326, 8328, 8329], [8058, 8072, 8073, 8074, 8364, 8380], [8045, 8049, 8060, 8062, 8927], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7871, 7875, 7879, 7883, 7887, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 7922, 7924, 7926, 7928, 7929, 7930, 7932, 7934, 7936, 7937, 7938, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8007, 8015, 8019, 8023, 8041, 8045, 8049, 8053, 8055, 8057, 8060, 8062, 8064, 8066, 8068, 8070, 8840, 8846, 8848, 8850, 8854, 8856, 10438, 10440, 10442, 10448, 10450, 10452, 10454, 10455, 10457, 10458, 10459, 10465, 10466, 10467, 10469, 10470, 10471, 10472, 10476, 10484, 10488, 10642, 10646, 10654, 10656, 10658, 10659, 10661, 10663, 10669, 10671, 10673, 10674, 10675], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8075, 8091, 8296, 8304, 8308, 8312, 8806, 8814, 8822, 10472, 10476, 10484, 10488, 10676, 10692, 10761, 10765, 10773, 10777], [7939, 7947, 7955, 10676, 10692], [7939, 7947, 7955, 8075, 8091, 10676, 10692, 10965, 10981], [8058, 8064, 8066, 8072, 8073, 8074], [8296, 8304, 8308, 8312], [8228, 8236, 8244, 8806, 8814, 8822], [7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 8007, 8015, 8019, 8023, 8045, 8049, 8060, 8062], [8041, 8053, 8055, 8057, 8068, 8070], [8058, 8072, 8073, 8074], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7871, 7875, 7879, 7883, 7887, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 7922, 7924, 7926, 7928, 7929, 7930, 7932, 7934, 7936, 7937, 7938, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8007, 8015, 8019, 8023, 8045, 8049, 8060, 8062, 8064, 8066, 10438, 10440, 10442, 10448, 10450, 10452, 10454, 10455, 10457, 10458, 10459, 10465, 10466, 10467, 10469, 10470, 10471, 10472, 10476, 10484, 10488, 10761, 10765, 10773, 10777], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8296, 8304, 8308, 8312], [7939, 7947, 7955, 8228, 8236, 8244], [10438, 10440, 10442, 10448, 10450, 10452, 10454, 10472, 10476, 10484, 10488], [7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 8007, 8015, 8019, 8023, 10646], [8840, 8846, 8848, 8850, 8854, 8856, 10642, 10646, 10654, 10656, 10658, 11305, 11307, 11315, 11319, 11321], [8007, 8015, 8019, 8023, 10472, 10476, 10484, 10488], [7905, 7909, 7911, 7913, 7917, 7919, 7921, 8045, 8049, 8840, 8846, 8848, 8850, 8854, 8856], [8806, 8814, 8822, 10472, 10476, 10484, 10488], [8041, 8053, 8055, 8057], [10646], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8075, 8091, 8160, 8164, 8168, 8172, 8176, 8296, 8304, 8308, 8312, 8806, 8814, 8822, 8942, 8958, 10472, 10476, 10484, 10488, 10676, 10692, 10761, 10765, 10773, 10777, 11543, 11559], [7939, 7947, 7955, 8075, 8091, 8228, 8236, 8244, 8364, 8380, 9095, 9103, 9111, 10676, 10692, 10965, 10981], [8075, 8091, 10676, 10692, 11543, 11559], [7871, 7875, 7879, 7883, 7887, 8007, 8015, 8019, 8023, 8160, 8164, 8168, 8172, 8176, 8296, 8304, 8308, 8312, 10472, 10476, 10484, 10488, 10761, 10765, 10773, 10777], [7939, 7947, 7955, 8075, 8091, 8228, 8236, 8244, 8364, 8380, 8806, 8814, 8822, 10676, 10692, 10965, 10981], [8942, 8958, 10676, 10692, 11543, 11559], [7939, 7947, 7955, 8228, 8236, 8244, 9095, 9103, 9111], [8075, 8091, 8364, 8380, 9231, 9247], [8364, 8380, 10676, 10692, 10965, 10981], [8045, 8049, 8060, 8062, 10646, 10661, 10663, 11528], [8041, 8053, 8055, 8057, 8068, 8070, 10642, 10654, 10656, 10658, 10669, 10671, 11536], [8058, 8072, 8073, 8074, 10659, 10673, 10674, 10675, 11526, 11540, 11541, 11542], [8364, 8380, 10965, 10981], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7871, 7875, 7879, 7883, 7887, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 8041, 8045, 8049, 8053, 8055, 8057, 8704, 8706, 8710, 8712, 8714, 8718, 8720], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023], [7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 8007, 8015, 8019, 8023, 8045, 8049, 8840, 8846, 8848, 8850, 8854, 8856], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7854, 7856, 7857, 7858, 7860, 7861, 7862, 7864, 7865, 7866, 7868, 7869, 7870, 7871, 7875, 7879, 7883, 7887, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 7922, 7924, 7926, 7928, 7929, 7930, 7932, 7934, 7936, 7937, 7938, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8007, 8015, 8019, 8023, 8045, 8049, 8060, 8062, 8064, 8066, 8160, 8164, 8168, 8172, 8176, 8228, 8236, 8244, 8704, 8706, 8710, 8712, 8714, 8718, 8720, 8840, 8846, 8848, 8850, 8854, 8856, 10438, 10440, 10442, 10448, 10450, 10452, 10454, 10455, 10457, 10458, 10459, 10465, 10466, 10467, 10469, 10470, 10471, 10472, 10476, 10484, 10488, 10761, 10765, 10773, 10777], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8296, 8304, 8308, 8312, 8806, 8814, 8822, 10472, 10476, 10484, 10488], [7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8007, 8015, 8019, 8023, 8045, 8049, 8060, 8062, 8296, 8304, 8308, 8312, 8316, 8317, 8320, 8321, 8840, 8846, 8848, 8850, 8854, 8856, 10646, 10661, 10663, 10917, 10918], [8041, 8053, 8055, 8057, 8068, 8070, 8313, 8324, 8325, 8326, 8328, 8329, 10642, 10654, 10656, 10658, 10669, 10671, 10914, 10925, 10926, 10927, 10929, 10930], [8058, 8072, 8073, 8074, 8364, 8380, 10659, 10673, 10674, 10675, 10965, 10981], [8045, 8049, 8060, 8062, 8927, 10646, 10661, 10663], [8041, 8053, 8055, 8057, 8068, 8070, 8935, 10642, 10654, 10656, 10658, 10669, 10671], [8058, 8072, 8073, 8074, 8925, 8939, 8940, 8941, 10659, 10673, 10674, 10675], [8075, 8091, 8942, 8958, 10676, 10692], [10438, 10440, 10442, 10448, 10450, 10452, 10454, 10472, 10476, 10484, 10488, 11305, 11307, 11315, 11319, 11321], [7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 8007, 8015, 8019, 8023, 8840, 8846, 8848, 8850, 8854, 8856, 10646], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7854, 7856, 7857, 7858, 7860, 7861, 7862, 7864, 7865, 7866, 7868, 7869, 7870, 7871, 7875, 7879, 7883, 7887, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 7922, 7924, 7926, 7928, 7929, 7930, 7932, 7934, 7936, 7937, 7938, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8007, 8015, 8019, 8023, 8041, 8045, 8049, 8053, 8055, 8057, 8058, 8060, 8062, 8064, 8066, 8068, 8070, 8072, 8073, 8074, 8704, 8706, 8710, 8712, 8714, 8718, 8720, 8840, 8846, 8848, 8850, 8854, 8856], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8075, 8091, 8160, 8164, 8168, 8172, 8176, 8296, 8304, 8308, 8312, 8806, 8814, 8822, 8942, 8958], [7939, 7947, 7955, 8075, 8091], [7939, 7947, 7955, 8075, 8091, 8228, 8236, 8244, 8364, 8380], [7871, 7875, 7879, 7883, 7887, 8007, 8015, 8019, 8023, 8296, 8304, 8308, 8312], [7939, 7947, 7955, 8075, 8091, 8228, 8236, 8244, 8806, 8814, 8822], [7905, 7909, 7911, 7913, 7917, 7919, 7921, 8041, 8045, 8049, 8053, 8055, 8057], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7854, 7856, 7857, 7858, 7860, 7861, 7862, 7864, 7865, 7866, 7868, 7869, 7870, 7871, 7875, 7879, 7883, 7887, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 7922, 7924, 7926, 7928, 7929, 7930, 7932, 7934, 7936, 7937, 7938, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8007, 8015, 8019, 8023, 8045, 8049, 8060, 8062, 8064, 8066, 8160, 8164, 8168, 8172, 8176, 8228, 8236, 8244, 8840, 8846, 8848, 8850, 8854, 8856], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8296, 8304, 8308, 8312, 8806, 8814, 8822], [7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8007, 8015, 8019, 8023, 8045, 8049, 8060, 8062, 8296, 8304, 8308, 8312, 8316, 8317, 8320, 8321], [8045, 8049, 8060, 8062], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7871, 7875, 7879, 7883, 7887, 8704, 8706, 8710, 8712, 8714, 8718, 8720], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8075, 8091, 8806, 8814, 8822, 10472, 10476, 10484, 10488, 10676, 10692], [7939, 7947, 7955, 8075, 8091, 10676, 10692], [8041, 8053, 8055, 8057, 8058, 8068, 8070, 8072, 8073, 8074, 10642, 10654, 10656, 10658, 10669, 10671], [7871, 7875, 7879, 7883, 7887, 8007, 8015, 8019, 8023, 8296, 8304, 8308, 8312, 10472, 10476, 10484, 10488, 10761, 10765, 10773, 10777], [7939, 7947, 7955, 8075, 8091, 8228, 8236, 8244, 8806, 8814, 8822, 10676, 10692, 10965, 10981], [8075, 8091, 10676, 10692, 10965, 10981], [7905, 7909, 7911, 7913, 7917, 7919, 7921, 8045, 8049, 8060, 8062], [8364, 8380, 8942, 8958], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7871, 7875, 7879, 7883, 7887, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 8045, 8049], [7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 8007, 8015, 8019, 8023, 8045, 8049], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7871, 7875, 7879, 7883, 7887, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 7922, 7924, 7926, 7928, 7929, 7930, 7932, 7934, 7936, 7937, 7938, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8007, 8015, 8019, 8023, 8041, 8045, 8049, 8053, 8055, 8057, 8060, 8062, 8064, 8066, 8068, 8070, 10438, 10440, 10442, 10448, 10450, 10452, 10454, 10455, 10457, 10458, 10459, 10465, 10466, 10467, 10469, 10470, 10471, 10472, 10476, 10484, 10488, 10642, 10646, 10654, 10656, 10658, 10659, 10661, 10663, 10669, 10671, 10673, 10674, 10675], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8075, 8091, 8296, 8304, 8308, 8312, 10472, 10476, 10484, 10488, 10676, 10692, 10761, 10765, 10773, 10777], [7939, 7947, 7955, 8075, 8091, 8228, 8236, 8244], [7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 10438, 10440, 10442, 10448, 10450, 10452, 10454, 10642, 10646, 10654, 10656, 10658], [8007, 8015, 8019, 8023, 10472, 10476, 10484, 10488, 10676, 10692], [7905, 7909, 7911, 7913, 7917, 7919, 7921, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 8045, 8049], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 10472, 10476, 10484, 10488], [7905, 7909, 7911, 7913, 7917, 7919, 7921, 8045, 8049, 8840, 8846, 8848, 8850, 8854, 8856, 10642, 10646, 10654, 10656, 10658, 11305, 11307, 11315, 11319, 11321], [8007, 8015, 8019, 8023, 8806, 8814, 8822, 10472, 10476, 10484, 10488, 11543, 11559], [8041, 8053, 8055, 8057, 10642, 10654, 10656, 10658], [7905, 7909, 7911, 7913, 7917, 7919, 7921, 8041, 8045, 8049, 8053, 8055, 8057, 8840, 8846, 8848, 8850, 8854, 8856], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8806, 8814, 8822], [8045, 8049], [8075, 8091, 8942, 8958, 10676, 10692, 11543, 11559], [8075, 8091, 8364, 8380, 10676, 10692, 10965, 10981], [7939, 7947, 7955, 8075, 8091, 8228, 8236, 8244, 8364, 8380, 10676, 10692, 10965, 10981], [7939, 7947, 7955, 8228, 8236, 8244, 8806, 8814, 8822], [8075, 8091, 8364, 8380, 8942, 8958], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7871, 7875, 7879, 7883, 7887, 10438, 10440, 10442, 10448, 10450, 10452, 10454, 10472, 10476, 10484, 10488, 11305, 11307, 11315, 11319, 11321], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 10472, 10476, 10484, 10488], [7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 8007, 8015, 8019, 8023, 8045, 8049, 8840, 8846, 8848, 8850, 8854, 8856, 10646], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 8041, 8045, 8049, 8053, 8055, 8057, 8704, 8706, 8710, 8712, 8714, 8718, 8720, 8840, 8846, 8848, 8850, 8854, 8856], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8075, 8091, 8806, 8814, 8822, 8942, 8958], [7871, 7875, 7879, 7883, 7887, 8007, 8015, 8019, 8023], [7905, 7909, 7911, 7913, 7917, 7919, 7921, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 8045, 8049, 8840, 8846, 8848, 8850, 8854, 8856], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7854, 7856, 7857, 7858, 7860, 7861, 7862, 7864, 7865, 7866, 7868, 7869, 7870, 7871, 7875, 7879, 7883, 7887, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 7922, 7924, 7926, 7928, 7929, 7930, 7932, 7934, 7936, 7937, 7938, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8007, 8015, 8019, 8023, 8041, 8045, 8049, 8053, 8055, 8057, 8058, 8060, 8062, 8064, 8066, 8068, 8070, 8072, 8073, 8074, 8704, 8706, 8710, 8712, 8714, 8718, 8720, 8840, 8846, 8848, 8850, 8854, 8856, 10438, 10440, 10442, 10448, 10450, 10452, 10454, 10455, 10457, 10458, 10459, 10465, 10466, 10467, 10469, 10470, 10471, 10472, 10476, 10484, 10488, 10642, 10646, 10654, 10656, 10658, 10659, 10661, 10663, 10669, 10671, 10673, 10674, 10675], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8075, 8091, 8160, 8164, 8168, 8172, 8176, 8296, 8304, 8308, 8312, 8806, 8814, 8822, 8942, 8958, 10472, 10476, 10484, 10488, 10676, 10692, 10761, 10765, 10773, 10777], [7871, 7875, 7879, 7883, 7887, 8007, 8015, 8019, 8023, 8296, 8304, 8308, 8312, 10472, 10476, 10484, 10488], [7939, 7947, 7955, 8075, 8091, 8228, 8236, 8244, 8806, 8814, 8822, 10676, 10692], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7854, 7856, 7857, 7858, 7860, 7861, 7862, 7864, 7865, 7866, 7868, 7869, 7870, 7871, 7875, 7879, 7883, 7887, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 7922, 7924, 7926, 7928, 7929, 7930, 7932, 7934, 7936, 7937, 7938, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8007, 8015, 8019, 8023, 8045, 8049, 8060, 8062, 8064, 8066, 8160, 8164, 8168, 8172, 8176, 8228, 8236, 8244, 8840, 8846, 8848, 8850, 8854, 8856, 10438, 10440, 10442, 10448, 10450, 10452, 10454, 10455, 10457, 10458, 10459, 10465, 10466, 10467, 10469, 10470, 10471, 10472, 10476, 10484, 10488, 10761, 10765, 10773, 10777], [7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8007, 8015, 8019, 8023, 8045, 8049, 8060, 8062, 8296, 8304, 8308, 8312, 8316, 8317, 8320, 8321, 10646, 10661, 10663, 10917, 10918], [8045, 8049, 8060, 8062, 10646, 10661, 10663], [8041, 8053, 8055, 8057, 8068, 8070, 10642, 10654, 10656, 10658, 10669, 10671], [8058, 8072, 8073, 8074, 10659, 10673, 10674, 10675], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7871, 7875, 7879, 7883, 7887, 8704, 8706, 8710, 8712, 8714, 8718, 8720, 10438, 10440, 10442, 10448, 10450, 10452, 10454, 10472, 10476, 10484, 10488], [7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 8840, 8846, 8848, 8850, 8854, 8856, 10438, 10440, 10442, 10448, 10450, 10452, 10454, 10642, 10646, 10654, 10656, 10658, 11305, 11307, 11315, 11319, 11321], [8007, 8015, 8019, 8023, 10472, 10476, 10484, 10488, 10676, 10692, 11543, 11559], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8806, 8814, 8822, 10472, 10476, 10484, 10488], [7871, 7875, 7879, 7883, 7887, 8007, 8015, 8019, 8023, 8160, 8164, 8168, 8172, 8176, 8296, 8304, 8308, 8312], [7939, 7947, 7955, 8075, 8091, 8228, 8236, 8244, 8364, 8380, 8806, 8814, 8822], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7854, 7856, 7857, 7858, 7860, 7861, 7862, 7864, 7865, 7866, 7868, 7869, 7870, 7871, 7875, 7879, 7883, 7887, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 7922, 7924, 7926, 7928, 7929, 7930, 7932, 7934, 7936, 7937, 7938, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8007, 8015, 8019, 8023, 8041, 8045, 8049, 8053, 8055, 8057, 8058, 8060, 8062, 8064, 8066, 8068, 8070, 8072, 8073, 8074, 8840, 8846, 8848, 8850, 8854, 8856], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8075, 8091, 8160, 8164, 8168, 8172, 8176, 8296, 8304, 8308, 8312, 8806, 8814, 8822], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7854, 7856, 7857, 7858, 7860, 7861, 7862, 7864, 7865, 7866, 7868, 7869, 7870, 7871, 7875, 7879, 7883, 7887, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 7922, 7924, 7926, 7928, 7929, 7930, 7932, 7934, 7936, 7937, 7938, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8007, 8015, 8019, 8023, 8045, 8049, 8060, 8062, 8064, 8066, 8160, 8164, 8168, 8172, 8176, 8228, 8236, 8244], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7871, 7875, 7879, 7883, 7887], [7871, 7875, 7879, 7883, 7887, 8007, 8015, 8019, 8023, 10472, 10476, 10484, 10488], [7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 8007, 8015, 8019, 8023, 8045, 8049, 8060, 8062, 10646], [8041, 8053, 8055, 8057, 8068, 8070, 10642, 10654, 10656, 10658], [7939, 7947, 7955, 8075, 8091, 8228, 8236, 8244, 10676, 10692, 10965, 10981], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7871, 7875, 7879, 7883, 7887, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 8041, 8045, 8049, 8053, 8055, 8057], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 8041, 8045, 8049, 8053, 8055, 8057], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8075, 8091], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8075, 8091, 10472, 10476, 10484, 10488, 10676, 10692], [7905, 7909, 7911, 7913, 7917, 7919, 7921, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 8045, 8049, 10438, 10440, 10442, 10448, 10450, 10452, 10454, 10642, 10646, 10654, 10656, 10658], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 10472, 10476, 10484, 10488, 10676, 10692], [7905, 7909, 7911, 7913, 7917, 7919, 7921, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 8041, 8045, 8049, 8053, 8055, 8057], [7905, 7909, 7911, 7913, 7917, 7919, 7921, 8041, 8045, 8049, 8053, 8055, 8057, 8840, 8846, 8848, 8850, 8854, 8856, 10642, 10646, 10654, 10656, 10658, 11305, 11307, 11315, 11319, 11321], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8806, 8814, 8822, 10472, 10476, 10484, 10488, 11543, 11559], [7939, 7947, 7955, 8806, 8814, 8822, 10676, 10692], [8045, 8049, 10646], [7939, 7947, 7955, 8075, 8091, 8806, 8814, 8822], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 8041, 8045, 8049, 8053, 8055, 8057, 8840, 8846, 8848, 8850, 8854, 8856, 10438, 10440, 10442, 10448, 10450, 10452, 10454, 10642, 10646, 10654, 10656, 10658, 11305, 11307, 11315, 11319, 11321], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8075, 8091, 10472, 10476, 10484, 10488, 10676, 10692, 11543, 11559], [7905, 7909, 7911, 7913, 7917, 7919, 7921, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 8041, 8045, 8049, 8053, 8055, 8057, 8840, 8846, 8848, 8850, 8854, 8856], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8075, 8091, 8806, 8814, 8822, 8942, 8958, 10472, 10476, 10484, 10488, 10676, 10692], [7939, 7947, 7955, 8075, 8091, 8228, 8236, 8244, 10676, 10692], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7854, 7856, 7857, 7858, 7860, 7861, 7862, 7864, 7865, 7866, 7868, 7869, 7870, 7871, 7875, 7879, 7883, 7887, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 7922, 7924, 7926, 7928, 7929, 7930, 7932, 7934, 7936, 7937, 7938, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8007, 8015, 8019, 8023, 8041, 8045, 8049, 8053, 8055, 8057, 8058, 8060, 8062, 8064, 8066, 8068, 8070, 8072, 8073, 8074, 8840, 8846, 8848, 8850, 8854, 8856, 10438, 10440, 10442, 10448, 10450, 10452, 10454, 10455, 10457, 10458, 10459, 10465, 10466, 10467, 10469, 10470, 10471, 10472, 10476, 10484, 10488, 10642, 10646, 10654, 10656, 10658, 10659, 10661, 10663, 10669, 10671, 10673, 10674, 10675], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8075, 8091, 8160, 8164, 8168, 8172, 8176, 8296, 8304, 8308, 8312, 8806, 8814, 8822, 10472, 10476, 10484, 10488, 10676, 10692, 10761, 10765, 10773, 10777], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7854, 7856, 7857, 7858, 7860, 7861, 7862, 7864, 7865, 7866, 7868, 7869, 7870, 7871, 7875, 7879, 7883, 7887, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 7922, 7924, 7926, 7928, 7929, 7930, 7932, 7934, 7936, 7937, 7938, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8007, 8015, 8019, 8023, 8045, 8049, 8060, 8062, 8064, 8066, 8160, 8164, 8168, 8172, 8176, 8228, 8236, 8244, 10438, 10440, 10442, 10448, 10450, 10452, 10454, 10455, 10457, 10458, 10459, 10465, 10466, 10467, 10469, 10470, 10471, 10472, 10476, 10484, 10488, 10761, 10765, 10773, 10777], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8296, 8304, 8308, 8312, 10472, 10476, 10484, 10488], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7871, 7875, 7879, 7883, 7887, 10438, 10440, 10442, 10448, 10450, 10452, 10454, 10472, 10476, 10484, 10488], [7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 8007, 8015, 8019, 8023, 8045, 8049, 10646], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 8041, 8045, 8049, 8053, 8055, 8057, 8704, 8706, 8710, 8712, 8714, 8718, 8720, 8840, 8846, 8848, 8850, 8854, 8856, 10438, 10440, 10442, 10448, 10450, 10452, 10454, 10642, 10646, 10654, 10656, 10658], [7905, 7909, 7911, 7913, 7917, 7919, 7921, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 8045, 8049, 8840, 8846, 8848, 8850, 8854, 8856, 10438, 10440, 10442, 10448, 10450, 10452, 10454, 10642, 10646, 10654, 10656, 10658, 11305, 11307, 11315, 11319, 11321], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8806, 8814, 8822, 10472, 10476, 10484, 10488, 10676, 10692, 11543, 11559], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8075, 8091, 8806, 8814, 8822], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7854, 7856, 7857, 7858, 7860, 7861, 7862, 7864, 7865, 7866, 7868, 7869, 7870, 7871, 7875, 7879, 7883, 7887, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 7922, 7924, 7926, 7928, 7929, 7930, 7932, 7934, 7936, 7937, 7938, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8007, 8015, 8019, 8023, 8041, 8045, 8049, 8053, 8055, 8057, 8058, 8060, 8062, 8064, 8066, 8068, 8070, 8072, 8073, 8074], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8075, 8091, 8160, 8164, 8168, 8172, 8176, 8296, 8304, 8308, 8312], [7905, 7909, 7911, 7913, 7917, 7919, 7921, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 8041, 8045, 8049, 8053, 8055, 8057, 10438, 10440, 10442, 10448, 10450, 10452, 10454, 10642, 10646, 10654, 10656, 10658], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8075, 8091, 8806, 8814, 8822, 10472, 10476, 10484, 10488, 10676, 10692, 11543, 11559], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7854, 7856, 7857, 7858, 7860, 7861, 7862, 7864, 7865, 7866, 7868, 7869, 7870, 7871, 7875, 7879, 7883, 7887, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 7922, 7924, 7926, 7928, 7929, 7930, 7932, 7934, 7936, 7937, 7938, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 7990, 7992, 7994, 7996, 7997, 7998, 8000, 8001, 8002, 8004, 8005, 8006, 8007, 8015, 8019, 8023, 8041, 8045, 8049, 8053, 8055, 8057, 8058, 8060, 8062, 8064, 8066, 8068, 8070, 8072, 8073, 8074, 10438, 10440, 10442, 10448, 10450, 10452, 10454, 10455, 10457, 10458, 10459, 10465, 10466, 10467, 10469, 10470, 10471, 10472, 10476, 10484, 10488, 10642, 10646, 10654, 10656, 10658, 10659, 10661, 10663, 10669, 10671, 10673, 10674, 10675], [7871, 7875, 7879, 7883, 7887, 7939, 7947, 7955, 8007, 8015, 8019, 8023, 8075, 8091, 8160, 8164, 8168, 8172, 8176, 8296, 8304, 8308, 8312, 10472, 10476, 10484, 10488, 10676, 10692, 10761, 10765, 10773, 10777], [7837, 7839, 7841, 7843, 7845, 7847, 7849, 7851, 7853, 7905, 7909, 7911, 7913, 7917, 7919, 7921, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 8041, 8045, 8049, 8053, 8055, 8057, 10438, 10440, 10442, 10448, 10450, 10452, 10454, 10642, 10646, 10654, 10656, 10658], [7905, 7909, 7911, 7913, 7917, 7919, 7921, 7973, 7977, 7979, 7981, 7983, 7985, 7987, 7989, 8041, 8045, 8049, 8053, 8055, 8057, 8840, 8846, 8848, 8850, 8854, 8856, 10438, 10440, 10442, 10448, 10450, 10452, 10454, 10642, 10646, 10654, 10656, 10658, 11305, 11307, 11315, 11319, 11321]]

/-- Transitions of the automaton, indexed by output letter code. -/
def nxT : List (List ℕ) := [[1, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 4, 2, 2, 5], [6, 2, 2, 2, 2, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [8, 2, 2, 2, 2, 2, 2, 2, 9, 2, 2, 2, 10, 2, 2, 2], [11, 2, 2, 2, 2, 2, 2, 2, 12, 2, 2, 2, 4, 2, 13, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5], [14, 15, 16, 17, 18, 2, 19, 20, 21, 2, 2, 2, 22, 2, 13, 5], [23, 2, 2, 2, 24, 2, 2, 2, 25, 2, 2, 2, 26, 2, 19, 20], [27, 28, 29, 30, 2, 2, 2, 2, 31, 19, 32, 33, 2, 2, 2, 2], [34, 2, 2, 2, 2, 2, 2, 2, 9, 2, 2, 2, 10, 2, 2, 2], [35, 2, 2, 2, 2, 2, 2, 2, 36, 2, 2, 2, 37, 2, 38, 39], [40, 41, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [42, 43, 2, 2, 2, 2, 2, 2, 44, 2, 2, 2, 2, 38, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13], [45, 46, 47, 48, 18, 32, 49, 50, 51, 49, 32, 52, 53, 54, 55, 5], [2, 56, 2, 57, 2, 2, 2, 2, 2, 2, 2, 33, 2, 2, 2, 13], [2, 2, 2, 58, 2, 2, 2, 19, 2, 2, 2, 2, 2, 2, 2, 38], [2, 2, 2, 59, 2, 2, 2, 20, 2, 2, 2, 2, 2, 2, 2, 39], [60, 2, 61, 2, 24, 2, 2, 2, 62, 2, 2, 2, 63, 2, 49, 33], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 19], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 20], [64, 43, 2, 2, 24, 2, 2, 2, 65, 2, 2, 2, 66, 38, 19, 20], [67, 2, 2, 2, 2, 2, 2, 2, 68, 2, 2, 2, 69, 2, 55, 39], [70, 71, 29, 30, 2, 2, 2, 2, 31, 19, 32, 33, 2, 2, 2, 2], [72, 2, 61, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [73, 43, 2, 2, 74, 2, 2, 2, 75, 2, 2, 2, 76, 32, 2, 2], [77, 2, 2, 2, 24, 2, 2, 2, 62, 2, 2, 2, 63, 2, 49, 33], [78, 79, 80, 81, 82, 32, 32, 2, 31, 49, 32, 32, 2, 2, 2, 2], [2, 83, 2, 84, 2, 2, 2, 19, 2, 2, 2, 33, 2, 2, 2, 2], [2, 2, 2, 29, 2, 2, 2, 32, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 30, 2, 2, 2, 33, 2, 2, 2, 2, 2, 2, 2, 2], [85, 43, 2, 2, 74, 2, 2, 2, 86, 2, 2, 2, 87, 32, 32, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 32], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 33], [88, 89, 29, 90, 2, 2, 2, 2, 31, 32, 32, 52, 2, 2, 2, 2], [91, 41, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [92, 43, 2, 2, 2, 2, 2, 2, 44, 2, 2, 2, 2, 38, 2, 2], [35, 2, 2, 2, 2, 2, 2, 2, 36, 2, 2, 2, 37, 2, 38, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 38], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 39], [93, 13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 94, 2, 38, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [95, 96, 2, 2, 2, 2, 2, 2, 97, 19, 2, 2, 2, 2, 2, 2], [2, 43, 2, 29, 2, 2, 2, 2, 2, 2, 2, 32, 2, 2, 2, 2], [98, 43, 2, 2, 2, 2, 2, 2, 44, 2, 2, 2, 2, 38, 2, 2], [45, 99, 47, 100, 18, 32, 49, 50, 51, 49, 32, 52, 53, 54, 101, 5], [2, 102, 2, 103, 2, 2, 2, 49, 2, 2, 2, 52, 2, 2, 2, 104], [2, 2, 2, 61, 2, 2, 2, 49, 2, 2, 2, 2, 2, 2, 2, 54], [2, 2, 2, 105, 2, 2, 2, 106, 2, 2, 2, 2, 2, 2, 2, 107], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 49], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 50], [64, 43, 2, 2, 24, 2, 2, 2, 65, 2, 2, 2, 66, 54, 49, 20], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 52], [108, 2, 2, 2, 74, 2, 2, 2, 109, 2, 2, 2, 110, 2, 101, 111], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 54], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 55], [2, 56, 2, 57, 2, 2, 2, 2, 2, 2, 2, 33, 2, 2, 2, 2], [2, 2, 2, 30, 2, 2, 2, 33, 2, 2, 2, 2, 2, 2, 2, 39], [2, 2, 2, 58, 2, 2, 2, 19, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 59, 2, 2, 2, 20, 2, 2, 2, 2, 2, 2, 2, 2], [112, 113, 2, 2, 2, 32, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 61, 2, 2, 2, 49, 2, 2, 2, 2, 2, 2, 2, 2], [114, 43, 2, 2, 2, 2, 2, 2, 97, 2, 2, 2, 2, 32, 2, 2], [77, 2, 2, 2, 24, 2, 2, 2, 62, 2, 2, 2, 63, 2, 49, 2], [115, 116, 29, 90, 2, 2, 2, 2, 31, 49, 32, 52, 2, 2, 2, 2], [117, 43, 2, 2, 74, 2, 2, 2, 118, 2, 2, 2, 119, 54, 2, 2], [120, 2, 2, 2, 24, 2, 2, 2, 121, 2, 2, 2, 122, 2, 123, 111], [124, 41, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [125, 43, 2, 2, 2, 2, 2, 2, 44, 2, 2, 2, 2, 38, 2, 2], [67, 2, 2, 2, 2, 2, 2, 2, 68, 2, 2, 2, 69, 2, 55, 2], [126, 127, 128, 129, 82, 32, 32, 33, 31, 49, 32, 32, 2, 2, 2, 2], [2, 130, 2, 131, 2, 2, 2, 49, 2, 2, 2, 33, 2, 2, 2, 2], [132, 113, 2, 2, 2, 32, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [133, 134, 29, 90, 2, 2, 2, 2, 31, 49, 32, 52, 2, 2, 2, 2], [72, 2, 29, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [135, 43, 2, 2, 74, 2, 2, 2, 75, 2, 2, 2, 76, 32, 2, 2], [136, 2, 2, 2, 74, 2, 2, 2, 86, 2, 2, 2, 87, 2, 32, 33], [137, 138, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [78, 139, 80, 140, 82, 32, 32, 2, 141, 49, 32, 32, 37, 54, 38, 2], [2, 142, 2, 143, 2, 2, 2, 49, 2, 2, 2, 52, 2, 2, 2, 54], [2, 2, 2, 29, 2, 2, 2, 32, 2, 2, 2, 2, 2, 2, 2, 38], [2, 2, 2, 29, 2, 2, 2, 32, 2, 2, 2, 2, 2, 2, 2, 144], [145, 2, 29, 2, 74, 2, 2, 2, 86, 2, 2, 2, 87, 2, 32, 2], [2, 83, 2, 30, 2, 2, 2, 2, 2, 2, 2, 33, 2, 2, 2, 2], [2, 2, 2, 84, 2, 2, 2, 146, 2, 2, 2, 2, 2, 2, 2, 2], [147, 113, 2, 29, 2, 2, 2, 2, 97, 32, 2, 32, 2, 2, 2, 2], [148, 43, 2, 2, 2, 2, 2, 2, 97, 2, 2, 2, 2, 32, 2, 2], [136, 2, 2, 2, 74, 2, 2, 2, 86, 2, 2, 2, 87, 2, 32, 2], [149, 150, 80, 81, 82, 32, 32, 2, 31, 32, 32, 32, 2, 2, 2, 2], [2, 130, 2, 151, 2, 2, 2, 32, 2, 2, 2, 52, 2, 2, 2, 2], [2, 2, 2, 90, 2, 2, 2, 52, 2, 2, 2, 2, 2, 2, 2, 2], [152, 153, 2, 38, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [154, 155, 2, 29, 2, 2, 2, 2, 97, 32, 2, 32, 2, 2, 2, 2], [156, 157, 2, 2, 2, 2, 2, 2, 158, 19, 2, 2, 2, 38, 2, 2], [2, 94, 2, 80, 2, 2, 2, 2, 2, 2, 2, 32, 2, 2, 2, 2], [159, 160, 2, 2, 2, 32, 2, 2, 97, 19, 2, 2, 2, 2, 2, 2], [2, 94, 2, 16, 2, 2, 2, 19, 2, 2, 2, 2, 2, 2, 2, 2], [161, 43, 2, 2, 2, 2, 2, 2, 97, 2, 2, 2, 2, 32, 2, 2], [2, 41, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 102, 2, 103, 2, 2, 2, 49, 2, 2, 2, 52, 2, 2, 2, 162], [2, 2, 2, 105, 2, 2, 2, 106, 2, 2, 2, 2, 2, 2, 2, 163], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 101], [2, 102, 2, 164, 2, 2, 2, 2, 2, 2, 2, 52, 2, 2, 2, 2], [2, 2, 2, 165, 2, 2, 2, 166, 2, 2, 2, 2, 2, 2, 2, 163], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 104], [2, 2, 2, 105, 2, 2, 2, 106, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 106], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 107], [167, 168, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [169, 43, 2, 2, 2, 2, 2, 2, 158, 2, 2, 2, 2, 54, 2, 2], [108, 2, 2, 2, 74, 2, 2, 2, 109, 2, 2, 2, 110, 2, 101, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 111], [170, 171, 2, 128, 2, 32, 2, 2, 97, 2, 2, 2, 2, 32, 2, 2], [2, 172, 2, 128, 2, 2, 2, 32, 2, 2, 2, 32, 2, 2, 2, 2], [173, 160, 2, 29, 2, 2, 2, 2, 97, 49, 2, 32, 2, 2, 2, 2], [174, 175, 140, 164, 82, 32, 32, 33, 31, 49, 32, 32, 2, 2, 2, 2], [2, 176, 2, 177, 2, 2, 2, 49, 2, 2, 2, 52, 2, 2, 2, 2], [178, 116, 29, 90, 2, 2, 2, 2, 31, 49, 32, 52, 2, 2, 2, 2], [179, 43, 2, 2, 74, 2, 2, 2, 118, 2, 2, 2, 119, 54, 2, 2], [180, 2, 2, 2, 74, 2, 2, 2, 181, 2, 2, 2, 182, 2, 54, 111], [183, 168, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [169, 43, 2, 2, 2, 2, 2, 2, 158, 2, 2, 2, 2, 54, 2, 2], [120, 2, 2, 2, 24, 2, 2, 2, 121, 2, 2, 2, 122, 2, 123, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 123], [184, 185, 2, 38, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [173, 186, 2, 29, 2, 2, 2, 2, 97, 49, 2, 32, 2, 2, 2, 2], [126, 171, 128, 128, 82, 32, 32, 2, 31, 49, 32, 32, 87, 32, 32, 2], [2, 187, 2, 188, 2, 2, 2, 49, 2, 2, 2, 52, 2, 2, 2, 49], [2, 2, 2, 29, 2, 2, 2, 32, 2, 2, 2, 2, 2, 2, 2, 32], [2, 2, 2, 90, 2, 2, 2, 52, 2, 2, 2, 2, 2, 2, 2, 52], [2, 130, 2, 151, 2, 2, 2, 2, 2, 2, 2, 52, 2, 2, 2, 2], [2, 2, 2, 165, 2, 2, 2, 166, 2, 2, 2, 2, 2, 2, 2, 32], [132, 113, 2, 2, 2, 32, 2, 2, 97, 2, 2, 2, 2, 32, 2, 2], [189, 190, 128, 129, 82, 32, 32, 33, 31, 49, 32, 32, 2, 2, 2, 2], [2, 130, 2, 131, 2, 2, 2, 49, 2, 2, 2, 52, 2, 2, 2, 2], [191, 89, 29, 90, 2, 2, 2, 2, 31, 32, 32, 52, 2, 2, 2, 2], [192, 138, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [170, 171, 2, 128, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 172, 2, 128, 2, 2, 2, 32, 2, 2, 2, 2, 2, 2, 2, 2], [2, 193, 2, 47, 2, 2, 2, 49, 2, 2, 2, 32, 2, 2, 2, 54], [2, 2, 2, 29, 2, 2, 2, 32, 2, 2, 2, 2, 2, 2, 2, 54], [194, 43, 2, 2, 74, 2, 2, 2, 195, 2, 2, 2, 87, 54, 32, 2], [2, 142, 2, 196, 2, 2, 2, 2, 2, 2, 2, 52, 2, 2, 2, 2], [2, 2, 2, 165, 2, 2, 2, 166, 2, 2, 2, 2, 2, 2, 2, 144], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 144], [197, 113, 2, 2, 2, 32, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 146], [198, 199, 2, 128, 2, 32, 2, 2, 97, 32, 2, 2, 2, 2, 2, 2], [154, 113, 2, 29, 2, 2, 2, 2, 97, 32, 2, 32, 2, 2, 2, 2], [149, 200, 80, 140, 82, 32, 32, 2, 141, 32, 32, 32, 37, 54, 38, 2], [2, 142, 2, 196, 2, 2, 2, 32, 2, 2, 2, 52, 2, 2, 2, 54], [2, 2, 2, 90, 2, 2, 2, 52, 2, 2, 2, 2, 2, 2, 2, 32], [201, 202, 2, 2, 2, 2, 2, 2, 158, 32, 2, 2, 2, 38, 2, 2], [2, 94, 2, 80, 2, 2, 2, 2, 2, 2, 2, 32, 2, 2, 2, 38], [203, 113, 2, 2, 2, 32, 2, 2, 97, 32, 2, 2, 2, 2, 2, 2], [2, 193, 2, 140, 2, 2, 2, 32, 2, 2, 2, 32, 2, 2, 2, 2], [204, 205, 2, 2, 2, 32, 2, 2, 158, 19, 2, 2, 2, 38, 2, 2], [2, 94, 2, 206, 2, 2, 2, 19, 2, 2, 2, 32, 2, 2, 2, 13], [207, 43, 2, 2, 2, 2, 2, 2, 158, 2, 2, 2, 2, 54, 2, 2], [159, 160, 2, 2, 2, 32, 2, 2, 97, 19, 2, 2, 2, 32, 2, 2], [2, 172, 2, 208, 2, 2, 2, 49, 2, 2, 2, 32, 2, 2, 2, 2], [2, 138, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 162], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 163], [2, 2, 2, 90, 2, 2, 2, 52, 2, 2, 2, 2, 2, 2, 2, 163], [2, 2, 2, 165, 2, 2, 2, 166, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 166], [209, 210, 2, 140, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 193, 2, 140, 2, 2, 2, 32, 2, 2, 2, 2, 2, 2, 2, 2], [173, 186, 2, 29, 2, 2, 2, 2, 97, 49, 2, 32, 2, 2, 2, 2], [170, 171, 2, 2, 2, 32, 2, 2, 97, 49, 2, 2, 2, 32, 2, 2], [2, 172, 2, 208, 2, 2, 2, 49, 2, 2, 2, 32, 2, 2, 2, 49], [2, 172, 2, 128, 2, 2, 2, 2, 2, 2, 2, 32, 2, 2, 2, 2], [211, 160, 2, 2, 2, 32, 2, 2, 97, 49, 2, 2, 2, 2, 2, 2], [174, 212, 140, 140, 82, 32, 32, 2, 141, 49, 32, 32, 182, 54, 54, 2], [2, 102, 2, 103, 2, 2, 2, 49, 2, 2, 2, 52, 2, 2, 2, 123], [2, 176, 2, 213, 2, 2, 2, 2, 2, 2, 2, 52, 2, 2, 2, 2], [2, 2, 2, 165, 2, 2, 2, 166, 2, 2, 2, 2, 2, 2, 2, 54], [214, 215, 140, 164, 82, 32, 32, 33, 31, 49, 32, 32, 2, 2, 2, 2], [216, 217, 29, 90, 2, 2, 2, 2, 31, 32, 32, 52, 2, 2, 2, 2], [218, 168, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [219, 43, 2, 2, 2, 2, 2, 2, 158, 2, 2, 2, 2, 54, 2, 2], [180, 2, 2, 2, 74, 2, 2, 2, 181, 2, 2, 2, 182, 2, 54, 2], [220, 212, 2, 140, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [221, 222, 2, 2, 2, 2, 2, 2, 158, 49, 2, 2, 2, 38, 2, 2], [2, 94, 2, 80, 2, 2, 2, 2, 2, 2, 2, 32, 2, 2, 2, 55], [2, 193, 2, 47, 2, 2, 2, 49, 2, 2, 2, 32, 2, 2, 2, 2], [2, 187, 2, 129, 2, 2, 2, 2, 2, 2, 2, 52, 2, 2, 2, 2], [2, 2, 2, 165, 2, 2, 2, 166, 2, 2, 2, 2, 2, 2, 2, 52], [189, 223, 128, 128, 82, 32, 32, 2, 31, 49, 32, 32, 87, 32, 32, 2], [2, 187, 2, 188, 2, 2, 2, 49, 2, 2, 2, 52, 2, 2, 2, 32], [224, 225, 128, 129, 82, 32, 32, 33, 31, 32, 32, 32, 2, 2, 2, 2], [198, 199, 2, 128, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 193, 2, 140, 2, 2, 2, 2, 2, 2, 2, 32, 2, 2, 2, 2], [147, 155, 2, 29, 2, 2, 2, 2, 97, 32, 2, 32, 2, 2, 2, 2], [219, 43, 2, 2, 2, 2, 2, 2, 158, 2, 2, 2, 2, 54, 2, 2], [2, 2, 2, 90, 2, 2, 2, 52, 2, 2, 2, 2, 2, 2, 2, 144], [198, 199, 2, 128, 2, 32, 2, 2, 97, 2, 2, 2, 2, 32, 2, 2], [198, 199, 2, 2, 2, 32, 2, 2, 97, 32, 2, 2, 2, 32, 2, 2], [2, 172, 2, 128, 2, 2, 2, 32, 2, 2, 2, 32, 2, 2, 2, 32], [2, 193, 2, 140, 2, 2, 2, 32, 2, 2, 2, 32, 2, 2, 2, 54], [226, 202, 2, 2, 2, 32, 2, 2, 158, 32, 2, 2, 2, 38, 2, 2], [2, 193, 2, 140, 2, 2, 2, 32, 2, 2, 2, 32, 2, 2, 2, 38], [203, 113, 2, 2, 2, 32, 2, 2, 97, 32, 2, 2, 2, 32, 2, 2], [204, 205, 2, 2, 2, 32, 2, 2, 158, 19, 2, 2, 2, 54, 2, 2], [2, 193, 2, 47, 2, 2, 2, 49, 2, 2, 2, 32, 2, 2, 2, 13], [2, 2, 2, 61, 2, 2, 2, 49, 2, 2, 2, 2, 2, 2, 2, 38], [2, 168, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 61, 2, 2, 2, 49, 2, 2, 2, 2, 2, 2, 2, 32], [209, 227, 2, 2, 2, 32, 2, 2, 158, 49, 2, 2, 2, 54, 2, 2], [2, 193, 2, 140, 2, 2, 2, 32, 2, 2, 2, 32, 2, 2, 2, 101], [211, 160, 2, 2, 2, 32, 2, 2, 97, 49, 2, 2, 2, 32, 2, 2], [2, 193, 2, 47, 2, 2, 2, 49, 2, 2, 2, 32, 2, 2, 2, 123], [2, 2, 2, 90, 2, 2, 2, 52, 2, 2, 2, 2, 2, 2, 2, 54], [214, 139, 140, 140, 82, 32, 32, 2, 141, 49, 32, 32, 182, 54, 54, 2], [2, 102, 2, 103, 2, 2, 2, 49, 2, 2, 2, 52, 2, 2, 2, 54], [228, 229, 140, 164, 82, 32, 32, 33, 31, 32, 32, 32, 2, 2, 2, 2], [2, 176, 2, 213, 2, 2, 2, 32, 2, 2, 2, 52, 2, 2, 2, 2], [230, 200, 2, 140, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [154, 155, 2, 29, 2, 2, 2, 2, 97, 32, 2, 32, 2, 2, 2, 2], [220, 212, 2, 2, 2, 32, 2, 2, 158, 49, 2, 2, 2, 54, 2, 2], [231, 222, 2, 2, 2, 32, 2, 2, 158, 49, 2, 2, 2, 38, 2, 2], [2, 193, 2, 47, 2, 2, 2, 49, 2, 2, 2, 32, 2, 2, 2, 55], [2, 172, 2, 208, 2, 2, 2, 49, 2, 2, 2, 32, 2, 2, 2, 32], [224, 199, 128, 128, 82, 32, 32, 2, 31, 32, 32, 32, 87, 32, 32, 2], [2, 187, 2, 129, 2, 2, 2, 32, 2, 2, 2, 52, 2, 2, 2, 32], [226, 202, 2, 2, 2, 32, 2, 2, 158, 32, 2, 2, 2, 54, 2, 2], [2, 193, 2, 47, 2, 2, 2, 49, 2, 2, 2, 32, 2, 2, 2, 101], [228, 200, 140, 140, 82, 32, 32, 2, 141, 32, 32, 32, 182, 54, 54, 2], [2, 102, 2, 164, 2, 2, 2, 32, 2, 2, 2, 52, 2, 2, 2, 54], [230, 200, 2, 2, 2, 32, 2, 2, 158, 32, 2, 2, 2, 54, 2, 2], [231, 222, 2, 2, 2, 32, 2, 2, 158, 49, 2, 2, 2, 54, 2, 2]]

/-- State count vectors for lengths 0 to 18. -/
def vecT : List (List ℕ) := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 12, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 246, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 4051, 0, 1, 2, 0, 0, 0, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 65376, 0, 1, 3, 0, 0, 0, 1, 1, 1, 1, 6, 0, 0, 0, 0, 1, 8, 4, 0, 0, 0, 3, 0, 0, 0, 0, 4, 2, 3, 15, 7, 1, 2, 2, 2, 10, 4, 1, 2, 1, 7, 3, 1, 1, 1, 1, 5, 1, 1, 2, 1, 1, 2, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1048124, 0, 1, 4, 0, 0, 0, 1, 1, 1, 1, 8, 0, 0, 1, 0, 1, 13, 6, 0, 0, 0, 5, 0, 0, 0, 0, 21, 4, 5, 70, 16, 1, 3, 3, 4, 26, 6, 1, 5, 1, 24, 7, 1, 0, 1, 0, 21, 2, 1, 10, 1, 7, 3, 1, 1, 1, 1, 1, 7, 3, 3, 1, 1, 1, 1, 1, 1, 0, 0, 5, 0, 9, 1, 1, 2, 1, 0, 3, 1, 3, 1, 1, 3, 6, 6, 1, 1, 4, 2, 2, 1, 4, 1, 1, 8, 3, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 16776057, 0, 1, 5, 0, 0, 0, 1, 1, 1, 1, 11, 0, 0, 1, 0, 1, 22, 8, 0, 0, 0, 7, 0, 0, 0, 0, 76, 6, 8, 253, 27, 1, 5, 5, 7, 61, 8, 1, 8, 1, 66, 12, 1, 0, 2, 0, 52, 3, 1, 32, 1, 22, 4, 1, 1, 2, 1, 1, 14, 4, 4, 1, 1, 1, 1, 1, 1, 0, 0, 14, 0, 22, 1, 1, 3, 1, 0, 8, 1, 6, 1, 1, 5, 15, 17, 1, 2, 10, 3, 3, 1, 12, 1, 1, 33, 7, 1, 1, 5, 2, 1, 1, 2, 3, 1, 2, 2, 2, 5, 1, 13, 3, 1, 2, 1, 2, 2, 2, 2, 2, 3, 1, 1, 1, 0, 10, 1, 4, 1, 6, 0, 0, 1, 7, 2, 5, 1, 4, 2, 2, 0, 3, 3, 2, 3, 6, 2, 1, 3, 2, 2, 3, 2, 1, 1, 6, 2, 4, 8, 1, 2, 2, 3, 3, 1, 2, 2, 2, 3, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 268432688, 0, 1, 6, 0, 0, 0, 1, 1, 1, 1, 15, 0, 0, 1, 0, 1, 34, 10, 0, 0, 0, 9, 0, 0, 0, 0, 219, 8, 11, 773, 41, 1, 8, 8, 11, 122, 10, 1, 14, 1, 164, 19, 1, 0, 4, 0, 116, 4, 1, 76, 1, 60, 6, 1, 1, 3, 1, 1, 26, 5, 5, 1, 1, 1, 1, 1, 1, 0, 0, 29, 0, 44, 1, 1, 4, 1, 0, 19, 1, 10, 1, 1, 8, 32, 36, 1, 2, 23, 5, 5, 1, 25, 1, 1, 98, 12, 1, 1, 9, 4, 2, 1, 3, 6, 1, 3, 3, 3, 9, 1, 39, 4, 1, 2, 1, 3, 3, 3, 3, 3, 7, 1, 1, 1, 0, 38, 2, 6, 0, 20, 0, 0, 1, 18, 3, 18, 1, 17, 4, 3, 0, 6, 6, 3, 6, 15, 3, 1, 6, 3, 3, 9, 4, 1, 1, 19, 3, 9, 33, 2, 6, 4, 7, 10, 2, 6, 4, 5, 6, 31, 6, 2, 1, 3, 2, 1, 2, 3, 3, 4, 2, 1, 1, 3, 2, 1, 1, 0, 1, 7, 11, 2, 2, 3, 3, 7, 7, 2, 2, 3, 4, 2, 2, 1, 6, 7, 1, 1, 3, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0], [0, 0, 4294961063, 0, 1, 7, 0, 0, 0, 1, 1, 1, 1, 20, 0, 0, 1, 0, 1, 49, 12, 0, 0, 0, 11, 0, 0, 0, 0, 559, 10, 14, 2087, 58, 1, 12, 12, 16, 223, 12, 1, 22, 1, 379, 29, 1, 0, 10, 0, 236, 5, 1, 153, 1, 151, 9, 1, 1, 4, 1, 1, 48, 6, 6, 1, 1, 1, 1, 1, 1, 0, 0, 53, 0, 78, 1, 1, 5, 1, 0, 34, 1, 15, 1, 1, 11, 58, 65, 1, 2, 45, 8, 8, 1, 45, 1, 1, 245, 19, 1, 1, 15, 7, 3, 1, 4, 10, 1, 4, 4, 4, 14, 1, 92, 5, 1, 2, 1, 4, 4, 4, 4, 4, 14, 1, 1, 1, 0, 122, 4, 8, 0, 49, 0, 0, 1, 37, 4, 55, 2, 45, 7, 4, 0, 10, 10, 4, 10, 32, 4, 1, 8, 5, 5, 22, 9, 1, 1, 44, 4, 17, 98, 3, 13, 7, 12, 22, 3, 15, 6, 9, 10, 111, 9, 3, 1, 6, 2, 1, 3, 7, 7, 10, 3, 1, 1, 5, 3, 0, 1, 0, 1, 18, 36, 4, 4, 4, 6, 23, 24, 4, 3, 6, 13, 3, 3, 1, 19, 16, 3, 2, 9, 5, 4, 2, 1, 2, 2, 3, 5, 3, 1, 2, 1, 2, 1, 3, 1, 1, 1, 1, 1], [0, 0, 68719463434, 0, 1, 8, 0, 0, 0, 1, 1, 1, 1, 26, 0, 0, 1, 0, 1, 67, 14, 0, 0, 0, 13, 0, 0, 0, 0, 1312, 12, 17, 5103, 78, 1, 17, 17, 22, 378, 14, 1, 33, 1, 822, 43, 1, 0, 19, 0, 442, 6, 1, 277, 1, 343, 13, 1, 1, 5, 1, 1, 87, 7, 7, 1, 1, 1, 1, 1, 1, 0, 0, 89, 0, 127, 1, 1, 6, 1, 0, 57, 1, 21, 1, 1, 14, 95, 106, 1, 2, 79, 12, 12, 1, 75, 1, 1, 538, 29, 1, 1, 24, 11, 3, 1, 5, 15, 1, 5, 5, 5, 20, 1, 191, 6, 1, 2, 1, 5, 5, 5, 5, 5, 25, 1, 1, 1, 0, 330, 5, 10, 0, 102, 0, 0, 1, 66, 5, 140, 3, 102, 11, 5, 0, 15, 15, 5, 15, 58, 5, 1, 10, 8, 8, 45, 17, 1, 1, 89, 5, 28, 245, 4, 24, 12, 17, 39, 4, 34, 8, 14, 15, 310, 12, 4, 1, 10, 2, 1, 4, 14, 14, 20, 4, 1, 1, 7, 4, 0, 1, 0, 1, 37, 90, 7, 7, 5, 10, 57, 59, 9, 5, 11, 35, 4, 4, 1, 44, 28, 6, 3, 18, 9, 8, 3, 1, 3, 3, 7, 11, 6, 1, 3, 1, 3, 1, 6, 3, 3, 2, 4, 2], [0, 0, 1099511600712, 0, 1, 9, 0, 0, 0, 1, 1, 1, 1, 33, 0, 0, 1, 0, 1, 88, 16, 0, 0, 0, 15, 0, 0, 0, 0, 2897, 14, 20, 11536, 101, 1, 23, 23, 29, 610, 16, 1, 48, 1, 1680, 62, 1, 0, 30, 0, 770, 7, 1, 464, 1, 708, 18, 1, 1, 6, 1, 1, 149, 8, 8, 1, 1, 1, 1, 1, 1, 0, 0, 140, 0, 194, 1, 1, 7, 1, 0, 91, 1, 28, 1, 1, 17, 145, 161, 1, 2, 127, 17, 17, 1, 119, 1, 1, 1073, 43, 1, 1, 37, 16, 3, 1, 6, 21, 1, 6, 6, 6, 27, 1, 359, 7, 1, 2, 1, 6, 6, 6, 6, 6, 41, 1, 1, 1, 0, 779, 6, 12, 0, 191, 0, 0, 1, 107, 6, 317, 4, 210, 16, 6, 0, 21, 21, 6, 21, 95, 6, 1, 12, 12, 12, 81, 30, 1, 1, 165, 6, 42, 538, 5, 40, 18, 22, 61, 5, 68, 10, 20, 21, 744, 15, 5, 1, 15, 2, 1, 5, 25, 25, 35, 5, 1, 1, 9, 5, 0, 1, 0, 1, 66, 193, 11, 11, 6, 15, 119, 122, 19, 8, 19, 80, 5, 5, 1, 89, 44, 10, 4, 30, 14, 13, 4, 1, 4, 4, 14, 21, 10, 1, 4, 1, 4, 1, 11, 6, 6, 3, 11, 3], [0, 0, 17592185991664, 0, 1, 10, 0, 0, 0, 1, 1, 1, 1, 41, 0, 0, 1, 0, 1, 112, 18, 0, 0, 0, 17, 0, 0, 0, 0, 6068, 16, 23, 24447, 127, 1, 30, 30, 37, 948, 18, 1, 68, 1, 3251, 87, 1, 0, 43, 0, 1262, 8, 1, 732, 1, 1357, 24, 1, 1, 7, 1, 1, 240, 9, 9, 1, 1, 1, 1, 1, 1, 0, 0, 209, 0, 282, 1, 1, 8, 1, 0, 140, 1, 36, 1, 1, 20, 210, 232, 1, 2, 191, 23, 23, 1, 182, 1, 1, 1986, 62, 1, 1, 55, 22, 3, 1, 7, 28, 1, 7, 7, 7, 35, 1, 626, 8, 1, 2, 1, 7, 7, 7, 7, 7, 63, 1, 1, 1, 0, 1664, 7, 14, 0, 331, 0, 0, 1, 162, 7, 652, 5, 400, 22, 7, 0, 28, 28, 7, 28, 145, 7, 1, 14, 17, 17, 133, 49, 1, 1, 287, 7, 59, 1073, 6, 62, 25, 27, 88, 6, 126, 12, 27, 28, 1606, 18, 6, 1, 21, 2, 1, 6, 41, 41, 56, 6, 1, 1, 11, 6, 0, 1, 0, 1, 107, 375, 16, 16, 7, 21, 221, 225, 37, 12, 31, 161, 6, 6, 1, 165, 64, 15, 5, 45, 20, 19, 5, 1, 5, 5, 25, 36, 15, 1, 5, 1, 5, 1, 19, 10, 10, 4, 25, 4], [0, 0, 281474976611748, 0, 1, 11, 0, 0, 0, 1, 1, 1, 1, 50, 0, 0, 1, 0, 1, 139, 20, 0, 0, 0, 19, 0, 0, 0, 0, 12113, 18, 26, 49051, 156, 1, 38, 38, 46, 1428, 20, 1, 94, 1, 5988, 119, 1, 0, 58, 0, 1966, 9, 1, 1101, 1, 2456, 31, 1, 1, 8, 1, 1, 366, 10, 10, 1, 1, 1, 1, 1, 1, 0, 0, 299, 0, 394, 1, 1, 9, 1, 0, 209, 1, 45, 1, 1, 23, 292, 321, 1, 2, 273, 30, 30, 1, 270, 1, 1, 3461, 87, 1, 1, 79, 29, 3, 1, 8, 36, 1, 8, 8, 8, 44, 1, 1028, 9, 1, 2, 1, 8, 8, 8, 8, 8, 92, 1, 1, 1, 0, 3288, 8, 16, 0, 540, 0, 0, 1, 233, 8, 1243, 6, 717, 29, 8, 0, 36, 36, 8, 36, 210, 8, 1, 16, 23, 23, 204, 75, 1, 1, 475, 8, 79, 1986, 7, 91, 33, 32, 120, 7, 220, 14, 35, 36, 3197, 21, 7, 1, 28, 2, 1, 7, 63, 63, 84, 7, 1, 1, 13, 7, 0, 1, 0, 1, 162, 680, 22, 22, 8, 28, 377, 382, 67, 17, 48, 294, 7, 7, 1, 287, 88, 21, 6, 63, 27, 26, 6, 1, 6, 6, 41, 57, 21, 1, 6, 1, 6, 1, 31, 15, 15, 5, 50, 5], [0, 0, 4503599627191476, 0, 1, 12, 0, 0, 0, 1, 1, 1, 1, 60, 0, 0, 1, 0, 1, 169, 22, 0, 0, 0, 21, 0, 0, 0, 0, 23132, 20, 29, 93886, 188, 1, 47, 47, 56, 2094, 22, 1, 127, 1, 10552, 159, 1, 0, 75, 0, 2936, 10, 1, 1593, 1, 4247, 39, 1, 1, 9, 1, 1, 533, 11, 11, 1, 1, 1, 1, 1, 1, 0, 0, 413, 0, 533, 1, 1, 10, 1, 0, 304, 1, 55, 1, 1, 26, 393, 430, 1, 2, 375, 38, 38, 1, 390, 1, 1, 5738, 119, 1, 1, 110, 37, 3, 1, 9, 45, 1, 9, 9, 9, 54, 1, 1607, 10, 1, 2, 1, 9, 9, 9, 9, 9, 129, 1, 1, 1, 0, 6102, 9, 18, 0, 839, 0, 0, 1, 322, 9, 2228, 7, 1224, 37, 9, 0, 45, 45, 9, 45, 292, 9, 1, 18, 30, 30, 297, 109, 1, 1, 755, 9, 102, 3461, 8, 128, 42, 37, 157, 8, 366, 16, 44, 45, 5966, 24, 8, 1, 36, 2, 1, 8, 92, 92, 120, 8, 1, 1, 15, 8, 0, 1, 0, 1, 233, 1170, 29, 29, 9, 36, 603, 609, 114, 23, 71, 498, 8, 8, 1, 475, 116, 28, 7, 84, 35, 34, 7, 1, 7, 7, 63, 85, 28, 1, 7, 1, 7, 1, 48, 21, 21, 6, 91, 6], [0, 0, 72057594037614172, 0, 1, 13, 0, 0, 0, 1, 1, 1, 1, 71, 0, 0, 1, 0, 1, 202, 24, 0, 0, 0, 23, 0, 0, 0, 0, 42412, 22, 32, 172458, 223, 1, 57, 57, 67, 2999, 24, 1, 168, 1, 17874, 208, 1, 0, 94, 0, 4232, 11, 1, 2232, 1, 7074, 48, 1, 1, 10, 1, 1, 747, 12, 12, 1, 1, 1, 1, 1, 1, 0, 0, 554, 0, 702, 1, 1, 11, 1, 0, 432, 1, 66, 1, 1, 29, 515, 561, 1, 2, 499, 47, 47, 1, 550, 1, 1, 9121, 159, 1, 1, 149, 46, 3, 1, 10, 55, 1, 10, 10, 10, 65, 1, 2411, 11, 1, 2, 1, 10, 10, 10, 10, 10, 175, 1, 1, 1, 0, 10753, 10, 20, 0, 1252, 0, 0, 1, 431, 10, 3793, 8, 2007, 46, 10, 0, 55, 55, 10, 55, 393, 10, 1, 20, 38, 38, 415, 152, 1, 1, 1160, 10, 128, 5738, 9, 174, 52, 42, 199, 9, 585, 18, 54, 55, 10558, 27, 9, 1, 45, 2, 1, 9, 129, 129, 165, 9, 1, 1, 17, 9, 0, 1, 0, 1, 322, 1930, 37, 37, 10, 45, 917, 924, 184, 30, 101, 795, 9, 9, 1, 755, 148, 36, 8, 108, 44, 43, 8, 1, 8, 8, 92, 121, 36, 1, 8, 1, 8, 1, 71, 28, 28, 7, 154, 7], [0, 0, 1152921504606312974, 0, 1, 14, 0, 0, 0, 1, 1, 1, 1, 83, 0, 0, 1, 0, 1, 238, 26, 0, 0, 0, 25, 0, 0, 0, 0, 74917, 24, 35, 305494, 261, 1, 68, 68, 79, 4206, 26, 1, 218, 1, 29226, 267, 1, 0, 115, 0, 5920, 12, 1, 3044, 1, 11415, 58, 1, 1, 11, 1, 1, 1014, 13, 13, 1, 1, 1, 1, 1, 1, 0, 0, 725, 0, 904, 1, 1, 12, 1, 0, 601, 1, 78, 1, 1, 32, 660, 716, 1, 2, 647, 57, 57, 1, 759, 1, 1, 13986, 208, 1, 1, 197, 56, 3, 1, 11, 66, 1, 11, 11, 11, 77, 1, 3494, 12, 1, 2, 1, 11, 11, 11, 11, 11, 231, 1, 1, 1, 0, 18140, 11, 22, 0, 1806, 0, 0, 1, 562, 11, 6180, 9, 3181, 56, 11, 0, 66, 66, 11, 66, 515, 11, 1, 22, 47, 47, 561, 205, 1, 1, 1731, 11, 157, 9121, 10, 230, 63, 47, 246, 10, 904, 20, 65, 66, 17870, 30, 10, 1, 55, 2, 1, 10, 175, 175, 220, 10, 1, 1, 19, 10, 0, 1, 0, 1, 431, 3074, 46, 46, 11, 55, 1339, 1347, 284, 38, 139, 1210, 10, 10, 1, 1160, 184, 45, 9, 135, 54, 53, 9, 1, 9, 9, 129, 166, 45, 1, 9, 1, 9, 1, 101, 36, 36, 8, 246, 8], [0, 0, 18446744073708666911, 0, 1, 15, 0, 0, 0, 1, 1, 1, 1, 96, 0, 0, 1, 0, 1, 277, 28, 0, 0, 0, 27, 0, 0, 0, 0, 127911, 26, 38, 523953, 302, 1, 80, 80, 92, 5789, 28, 1, 278, 1, 46301, 337, 1, 0, 138, 0, 8072, 13, 1, 4057, 1, 17921, 69, 1, 1, 12, 1, 1, 1340, 14, 14, 1, 1, 1, 1, 1, 1, 0, 0, 929, 0, 1142, 1, 1, 13, 1, 0, 820, 1, 91, 1, 1, 35, 830, 897, 1, 2, 821, 68, 68, 1, 1027, 1, 1, 20789, 267, 1, 1, 255, 67, 3, 1, 12, 78, 1, 12, 12, 12, 90, 1, 4916, 13, 1, 2, 1, 12, 12, 12, 12, 12, 298, 1, 1, 1, 0, 29478, 12, 24, 0, 2531, 0, 0, 1, 717, 12, 9695, 10, 4897, 67, 12, 0, 78, 78, 12, 78, 660, 12, 1, 24, 57, 57, 738, 269, 1, 1, 2518, 12, 189, 13986, 11, 297, 75, 52, 298, 11, 1357, 22, 77, 78, 29115, 33, 11, 1, 66, 2, 1, 11, 231, 231, 286, 11, 1, 1, 21, 11, 0, 1, 0, 1, 562, 4752, 56, 56, 12, 66, 1891, 1900, 422, 47, 186, 1771, 11, 11, 1, 1731, 224, 55, 10, 165, 65, 64, 10, 1, 10, 10, 175, 221, 55, 1, 10, 1, 10, 1, 139, 45, 45, 9, 375, 9], [0, 0, 295147905179351395868, 0, 1, 16, 0, 0, 0, 1, 1, 1, 1, 110, 0, 0, 1, 0, 1, 319, 30, 0, 0, 0, 29, 0, 0, 0, 0, 211732, 28, 41, 872963, 346, 1, 93, 93, 106, 7834, 30, 1, 349, 1, 71302, 419, 1, 0, 163, 0, 10766, 14, 1, 5301, 1, 27463, 81, 1, 1, 13, 1, 1, 1731, 15, 15, 1, 1, 1, 1, 1, 1, 0, 0, 1169, 0, 1419, 1, 1, 14, 1, 0, 1099, 1, 105, 1, 1, 38, 1027, 1106, 1, 2, 1023, 80, 80, 1, 1365, 1, 1, 30074, 337, 1, 1, 324, 79, 3, 1, 13, 91, 1, 13, 13, 13, 104, 1, 6743, 14, 1, 2, 1, 13, 13, 13, 13, 13, 377, 1, 1, 1, 0, 46370, 13, 26, 0, 3460, 0, 0, 1, 898, 13, 14716, 11, 7350, 79, 13, 0, 91, 91, 13, 91, 830, 13, 1, 26, 68, 68, 949, 345, 1, 1, 3581, 13, 224, 20789, 12, 376, 88, 57, 355, 12, 1986, 24, 90, 91, 45894, 36, 12, 1, 78, 2, 1, 12, 298, 298, 364, 12, 1, 1, 23, 12, 0, 1, 0, 1, 717, 7158, 67, 67, 13, 78, 2597, 2607, 607, 57, 243, 2509, 12, 12, 1, 2518, 268, 66, 11, 198, 77, 76, 11, 1, 11, 11, 231, 287, 66, 1, 11, 1, 11, 1, 186, 55, 55, 10, 550, 10], [0, 0, 4722366482869642954234, 0, 1, 17, 0, 0, 0, 1, 1, 1, 1, 125, 0, 0, 1, 0, 1, 364, 32, 0, 0, 0, 31, 0, 0, 0, 0, 340735, 30, 44, 1416870, 393, 1, 107, 107, 121, 10440, 32, 1, 432, 1, 107040, 514, 1, 0, 190, 0, 14086, 15, 1, 6808, 1, 41188, 94, 1, 1, 14, 1, 1, 2193, 16, 16, 1, 1, 1, 1, 1, 1, 0, 0, 1448, 0, 1738, 1, 1, 15, 1, 0, 1449, 1, 120, 1, 1, 41, 1253, 1345, 1, 2, 1255, 93, 93, 1, 1785, 1, 1, 42481, 419, 1, 1, 405, 92, 3, 1, 14, 105, 1, 14, 14, 14, 119, 1, 9047, 15, 1, 2, 1, 14, 14, 14, 14, 14, 469, 1, 1, 1, 0, 70887, 14, 28, 0, 4629, 0, 0, 1, 1107, 14, 21701, 12, 10788, 92, 14, 0, 105, 105, 14, 105, 1027, 14, 1, 28, 80, 80, 1197, 434, 1, 1, 4991, 14, 262, 30074, 13, 468, 102, 62, 417, 13, 2842, 26, 104, 105, 70276, 39, 13, 1, 91, 2, 1, 13, 377, 377, 455, 13, 1, 1, 25, 13, 0, 1, 0, 1, 898, 10539, 79, 79, 14, 91, 3483, 3494, 849, 68, 311, 3458, 13, 13, 1, 3581, 316, 78, 12, 234, 90, 89, 12, 1, 12, 12, 298, 365, 78, 1, 12, 1, 12, 1, 243, 66, 66, 11, 781, 11]]

/-- Output letter codes of all windows (left, own, right). -/
def outTab : List (List (List ℕ)) := [[[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [12, 0, 0, 0, 0, 4, 4, 4, 4, 8, 8, 8, 8, 12, 12, 12, 12], [15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 0, 0, 0, 0, 4, 4, 4, 4, 0, 0, 0, 0, 4, 4, 4, 4], [4, 0, 0, 0, 0, 4, 4, 4, 4, 0, 0, 0, 0, 4, 4, 4, 4]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 0, 0, 0, 0, 4, 4, 4, 4, 0, 0, 0, 0, 4, 4, 4, 4], [5, 0, 1, 0, 1, 4, 5, 4, 5, 0, 1, 0, 1, 4, 5, 4, 5]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 0, 0, 0, 0, 4, 4, 4, 4, 0, 0, 0, 0, 4, 4, 4, 4], [6, 0, 0, 2, 2, 4, 4, 6, 6, 0, 0, 2, 2, 4, 4, 6, 6]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 0, 0, 0, 0, 4, 4, 4, 4, 0, 0, 0, 0, 4, 4, 4, 4], [7, 0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [9, 0, 1, 0, 1, 0, 1, 0, 1, 8, 9, 8, 9, 8, 9, 8, 9]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [10, 0, 0, 2, 2, 0, 0, 2, 2, 8, 8, 10, 10, 8, 8, 10, 10]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [11, 0, 1, 2, 3, 0, 1, 2, 3, 8, 9, 10, 11, 8, 9, 10, 11]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [12, 0, 0, 0, 0, 4, 4, 4, 4, 8, 8, 8, 8, 12, 12, 12, 12], [12, 0, 0, 0, 0, 4, 4, 4, 4, 8, 8, 8, 8, 12, 12, 12, 12]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [12, 0, 0, 0, 0, 4, 4, 4, 4, 8, 8, 8, 8, 12, 12, 12, 12], [13, 0, 1, 0, 1, 4, 5, 4, 5, 8, 9, 8, 9, 12, 13, 12, 13]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [12, 0, 0, 0, 0, 4, 4, 4, 4, 8, 8, 8, 8, 12, 12, 12, 12], [14, 0, 0, 2, 2, 4, 4, 6, 6, 8, 8, 10, 10, 12, 12, 14, 14]], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [12, 0, 0, 0, 0, 4, 4, 4, 4, 8, 8, 8, 8, 12, 12, 12, 12], [15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]]]

theorem hT0 : (maskOf (initC 4 1 true) == maskOf (stT.getD 0 []) && decide (0 < 232)) = true := by
  decide +kernel

theorem hO0 : (List.range' 0 17).all (outRowOK 4 1 nb outTab) = true := by
  decide +kernel

theorem hR0 : rowsOK 4 1 true true stT nxT 232 outTab 0 78 = true := by decide +kernel

theorem hR1 : rowsOK 4 1 true true stT nxT 232 outTab 78 71 = true := by decide +kernel

theorem hR2 : rowsOK 4 1 true true stT nxT 232 outTab 149 57 = true := by decide +kernel

theorem hR3 : rowsOK 4 1 true true stT nxT 232 outTab 206 26 = true := by decide +kernel

theorem hT : checkT 4 1 nb true true stT nxT 232 outTab = true :=
  checkT_of (fun l hl =>
    all_range'_spec hO0 l (by omega) (Nat.lt_of_lt_of_le hl (by decide)))
  hT0 (fun d hd =>
    if h0 : d < 78 then rowsOK_spec hR0 d (by omega) h0 else
    if h1 : d < 149 then rowsOK_spec hR1 d (by omega) h1 else
    if h2 : d < 206 then rowsOK_spec hR2 d (by omega) h2 else
    rowsOK_spec hR3 d (by omega) (by omega))

theorem hL : checkLive 4 1 stT nxT 232 = true := by decide +kernel

theorem hVL : checkLen 4 1 nxT 232 vecT = true := by decide +kernel

theorem hV0 : (vecT.getD 0 [] == (List.range 232).map (fun d => if d = 0 then 1 else 0)) = true := by
  decide +kernel

theorem hS0 : (List.range' 0 2).all (stepOK nxT 232 vecT) = true := by
  decide +kernel

theorem hS1 : (List.range' 2 2).all (stepOK nxT 232 vecT) = true := by
  decide +kernel

theorem hS2 : (List.range' 4 2).all (stepOK nxT 232 vecT) = true := by
  decide +kernel

theorem hS3 : (List.range' 6 2).all (stepOK nxT 232 vecT) = true := by
  decide +kernel

theorem hS4 : (List.range' 8 2).all (stepOK nxT 232 vecT) = true := by
  decide +kernel

theorem hS5 : (List.range' 10 2).all (stepOK nxT 232 vecT) = true := by
  decide +kernel

theorem hS6 : (List.range' 12 2).all (stepOK nxT 232 vecT) = true := by
  decide +kernel

theorem hS7 : (List.range' 14 2).all (stepOK nxT 232 vecT) = true := by
  decide +kernel

theorem hS8 : (List.range' 16 2).all (stepOK nxT 232 vecT) = true := by
  decide +kernel

theorem hV : checkV 4 1 nxT 232 vecT = true :=
  checkV_of vecT hVL hV0 (fun d hd =>
    if h0 : d < 2 then all_range'_spec hS0 d (by omega) h0 else
    if h1 : d < 4 then all_range'_spec hS1 d (by omega) h1 else
    if h2 : d < 6 then all_range'_spec hS2 d (by omega) h2 else
    if h3 : d < 8 then all_range'_spec hS3 d (by omega) h3 else
    if h4 : d < 10 then all_range'_spec hS4 d (by omega) h4 else
    if h5 : d < 12 then all_range'_spec hS5 d (by omega) h5 else
    if h6 : d < 14 then all_range'_spec hS6 d (by omega) h6 else
    if h7 : d < 16 then all_range'_spec hS7 d (by omega) h7 else
    all_range'_spec hS8 d (by omega) (Nat.lt_of_lt_of_le hd (by decide +kernel)))

theorem hU : checkU stT 232 vecT 9 8 = true := by decide +kernel

theorem v0 : a 0 = 1 := by rw [a_eq, AC_vals hnb hT vecT hV 0 (by decide)]; decide +kernel
theorem v1 : a 1 = 4 := by rw [a_eq, AC_vals hnb hT vecT hV 1 (by decide)]; decide +kernel
theorem v2 : a 2 = 9 := by rw [a_eq, AC_vals hnb hT vecT hV 2 (by decide)]; decide +kernel
theorem v3 : a 3 = 42 := by rw [a_eq, AC_vals hnb hT vecT hV 3 (by decide)]; decide +kernel
theorem v4 : a 4 = 149 := by rw [a_eq, AC_vals hnb hT vecT hV 4 (by decide)]; decide +kernel
theorem v5 : a 5 = 423 := by rw [a_eq, AC_vals hnb hT vecT hV 5 (by decide)]; decide +kernel
theorem v6 : a 6 = 1092 := by rw [a_eq, AC_vals hnb hT vecT hV 6 (by decide)]; decide +kernel
theorem v7 : a 7 = 2623 := by rw [a_eq, AC_vals hnb hT vecT hV 7 (by decide)]; decide +kernel
theorem v8 : a 8 = 5937 := by rw [a_eq, AC_vals hnb hT vecT hV 8 (by decide)]; decide +kernel
theorem v9 : a 9 = 12729 := by rw [a_eq, AC_vals hnb hT vecT hV 9 (by decide)]; decide +kernel
theorem v10 : a 10 = 26009 := by rw [a_eq, AC_vals hnb hT vecT hV 10 (by decide)]; decide +kernel
theorem v11 : a 11 = 50896 := by rw [a_eq, AC_vals hnb hT vecT hV 11 (by decide)]; decide +kernel
theorem v12 : a 12 = 95774 := by rw [a_eq, AC_vals hnb hT vecT hV 12 (by decide)]; decide +kernel
theorem v13 : a 13 = 173920 := by rw [a_eq, AC_vals hnb hT vecT hV 13 (by decide)]; decide +kernel
theorem v14 : a 14 = 305737 := by rw [a_eq, AC_vals hnb hT vecT hV 14 (by decide)]; decide +kernel
theorem v15 : a 15 = 521743 := by rw [a_eq, AC_vals hnb hT vecT hV 15 (by decide)]; decide +kernel
theorem v16 : a 16 = 866485 := by rw [a_eq, AC_vals hnb hT vecT hV 16 (by decide)]; decide +kernel
theorem v17 : a 17 = 1403565 := by rw [a_eq, AC_vals hnb hT vecT hV 17 (by decide)]; decide +kernel
theorem v18 : a 18 = 2221983 := by rw [a_eq, AC_vals hnb hT vecT hV 18 (by decide)]; decide +kernel

theorem hrec (n : ℕ) (hn : 8 ≤ n) :
    ∑ i ∈ range (9 + 1), (-1) ^ i * ((9 : ℕ).choose i : ℤ) * (a (n + 9 - i) : ℤ) = 0 := by
  have := rec_tables hnb hT hL vecT hV 9 8 hU n hn
  simpa only [a_eq] using this

theorem hsmall : ∀ k < 17, (∑ i ∈ range (9 + 1), if i ≤ k then (-1) ^ i * ((9 : ℕ).choose i : ℤ) *
    (if k - i = 0 then 0 else (a (k - i) : ℤ)) else 0) = ([0, 4, -27, 105, -241, 342, -249, 1, 204, -240, 223, -206, 161, -76, 22, -5] : List ℤ).getD k 0 := by
  intro k hk
  interval_cases k <;> norm_num [Finset.sum_range_succ, Nat.choose, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16]

theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 9 =
    X * (4 - 27 * X + 105 * X ^ 2 - 241 * X ^ 3 + 342 * X ^ 4 - 249 * X ^ 5 + X ^ 6 + 204 * X ^ 7 - 240 * X ^ 8 + 223 * X ^ 9 - 206 * X ^ 10 + 161 * X ^ 11 - 76 * X ^ 12 + 22 * X ^ 13 - 5 * X ^ 14) := by
  rw [gf_main a 9 8 17 [0, 4, -27, 105, -241, 342, -249, 1, 204, -240, 223, -206, 161, -76, 22, -5] hrec (by norm_num) (by norm_num) (by norm_num) hsmall]
  simp [Finset.sum_range_succ]
  ring

theorem rec (n : ℕ) (hn : 15 < n) : (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8) + a (n - 9) := by
  by_cases h : 17 ≤ n
  · have := hrec (n - 9) (by omega)
    have e0 : n - 9 + 9 = n := by omega
    simp only [e0] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    norm_num [Nat.choose] at this
    linarith
  · interval_cases n <;> simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18]

end OMA.P_oeis_a219287

theorem OMA.solution : type_of% @OMA.S_oeis_a219287.main :=
  ⟨OMA.P_oeis_a219287.gf, OMA.P_oeis_a219287.rec⟩
