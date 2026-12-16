import OMAStatements.S_oeis_a165392
import Mathlib

/-!
# Proof of OEIS A165392

Credit: @VestigeClub
-/

namespace OMA.P_oeis_a165392

open OMA.S_oeis_a165392 PowerSeries Finset

/-! ### Part 1: Geometry and column-cut connectivity on the slanted `2 × n` board -/

/-- Absolute column coordinate `row + offset` of a cell on the slanted `2 × n` board. -/
def absCol {n : ℕ} (u : Fin 2 × Fin n) : ℕ := u.1.val + u.2.val

lemma adj_symm {n : ℕ} {u v : Fin 2 × Fin n} (h : Adj u v) : Adj v u := by
  unfold Adj at h ⊢
  omega

lemma adj_cases {n : ℕ} {u v : Fin 2 × Fin n} (h : Adj u v) :
    (absCol u = absCol v ∧ u.1 ≠ v.1) ∨
    (u.1 = v.1 ∧ absCol v = absCol u + 1) ∨
    (u.1 = v.1 ∧ absCol u = absCol v + 1) := by
  unfold Adj at h
  unfold absCol
  have hu1 := u.1.isLt
  have hv1 := v.1.isLt
  by_cases h1 : u.1 = v.1
  · right
    have hv : u.1.val = v.1.val := congrArg Fin.val h1
    omega
  · left
    have hne : u.1.val ≠ v.1.val := fun he => h1 (Fin.ext he)
    exact ⟨by omega, h1⟩

lemma adj_of_same_absCol {n : ℕ} {u v : Fin 2 × Fin n}
    (hc : absCol u = absCol v) (hne : u ≠ v) : Adj u v := by
  unfold Adj
  unfold absCol at hc
  have hu1 := u.1.isLt
  have hv1 := v.1.isLt
  have h1ne : u.1.val ≠ v.1.val := by
    intro h1
    apply hne
    exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))
  omega

lemma adj_step_absCol {n : ℕ} {u v : Fin 2 × Fin n} (h : Adj u v) :
    absCol v ≤ absCol u + 1 ∧ absCol u ≤ absCol v + 1 := by
  rcases adj_cases h with ⟨heq, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega

/-- Path crossing lemma: any `Adj`-path from `absCol ≤ m` to `absCol > m` has an edge crossing
from `m` to `m + 1`. -/
lemma path_cross_col {n : ℕ} {f : Fin 2 × Fin n → Fin 4} {c : Fin 4} {m : ℕ}
    {u w : Fin 2 × Fin n}
    (hpath : Relation.ReflTransGen (fun x y => Adj x y ∧ f x = c ∧ f y = c) u w)
    (hu : absCol u ≤ m) (hw : m < absCol w) :
    ∃ x y : Fin 2 × Fin n, Adj x y ∧ absCol x = m ∧ absCol y = m + 1 ∧ f x = c ∧ f y = c := by
  induction hpath with
  | refl => omega
  | @tail b d _ hstep ih =>
    by_cases hb : m < absCol b
    · exact ih hb
    · have hle : absCol b ≤ m := Nat.le_of_not_lt hb
      have hbd := adj_step_absCol hstep.1
      have hbm : absCol b = m := by omega
      have hdm : absCol d = m + 1 := by omega
      exact ⟨b, d, hstep.1, hbm, hdm, hstep.2.1, hstep.2.2⟩

/-- Column-cut characterization of `ClassConnected` on a slanted `2 × n` board. -/
lemma classConnected_iff_colCut {n : ℕ} (f : Fin 2 × Fin n → Fin 4) (c : Fin 4) :
    ClassConnected f c ↔
      ∀ u w : Fin 2 × Fin n, f u = c → f w = c →
        ∀ m : ℕ, absCol u ≤ m → m < absCol w →
          ∃ x y : Fin 2 × Fin n, Adj x y ∧ absCol x = m ∧ absCol y = m + 1 ∧ f x = c ∧ f y = c := by
  constructor
  · intro hconn u w hu hw m hum hmw
    exact path_cross_col (hconn u w hu hw) hum hmw
  · intro hcut u w hu hw
    have hdir : ∀ (d : ℕ) (a b : Fin 2 × Fin n),
        f a = c → f b = c → absCol a ≤ absCol b → absCol b - absCol a = d →
        Relation.ReflTransGen (fun x y => Adj x y ∧ f x = c ∧ f y = c) a b := by
      intro d
      induction d with
      | zero =>
        intro a b ha hb hle hsub
        have heq : absCol a = absCol b := by omega
        by_cases hab : a = b
        · subst hab; exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single ⟨adj_of_same_absCol heq hab, ha, hb⟩
      | succ d ih =>
        intro a b ha hb hle hsub
        obtain ⟨x, y, hxy, hxcol, hycol, hfx, hfy⟩ := hcut a b ha hb (absCol a) le_rfl (by omega)
        have hax : Relation.ReflTransGen (fun p q => Adj p q ∧ f p = c ∧ f q = c) a x := by
          by_cases h : a = x
          · subst h; exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single ⟨adj_of_same_absCol hxcol.symm h, ha, hfx⟩
        have hyb : Relation.ReflTransGen (fun p q => Adj p q ∧ f p = c ∧ f q = c) y b :=
          ih y b hfy hb (by omega) (by omega)
        exact hax.trans ((Relation.ReflTransGen.single ⟨hxy, hfx, hfy⟩).trans hyb)
    by_cases hle : absCol u ≤ absCol w
    · exact hdir (absCol w - absCol u) u w hu hw hle rfl
    · have hrev := hdir (absCol u - absCol w) w u hw hu (by omega) rfl
      -- Reverse the path using symmetry of `Adj`
      clear hdir hle hu hw
      induction hrev with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b d _ hstep ih =>
        exact (Relation.ReflTransGen.single ⟨adj_symm hstep.1, hstep.2.2, hstep.2.1⟩).trans ih

/-! ### Part 2: Exact neighbor sets and `DegOK` characterization for `n = k + 1` (`k ≥ 1`) -/

lemma nbrs_card_le_two_of_subset {n : ℕ} (f : Fin 2 × Fin n → Fin 4) (u : Fin 2 × Fin n)
    (S : Finset (Fin 2 × Fin n)) (hS : S.card ≤ 2)
    (hsub : ∀ v, Adj u v → v ∈ S) : SameNbrs f u ≤ 2 := by
  unfold SameNbrs
  calc ((Finset.univ : Finset (Fin 2 × Fin n)).filter (fun v => Adj u v ∧ f v = f u)).card
      ≤ S.card := Finset.card_le_card (fun v hv => hsub v (mem_filter.mp hv).2.1)
    _ ≤ 2 := hS

lemma deg_topLeft_le_two {k : ℕ} (hk : 1 ≤ k) (f : Fin 2 × Fin (k + 1) → Fin 4) :
    SameNbrs f (0, ⟨0, by omega⟩) ≤ 2 := by
  apply nbrs_card_le_two_of_subset f _ {(0, ⟨1, by omega⟩)} (by simp)
  intro v hv
  unfold Adj at hv; dsimp at hv
  have hv1 := v.1.isLt
  have hv2 := v.2.isLt
  have h1 : v.1 = 0 := Fin.ext (by simp; omega)
  have h2 : v.2 = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
  simp only [mem_singleton]
  exact Prod.ext h1 h2

lemma deg_botRight_le_two {k : ℕ} (hk : 1 ≤ k) (f : Fin 2 × Fin (k + 1) → Fin 4) :
    SameNbrs f (1, ⟨k, by omega⟩) ≤ 2 := by
  apply nbrs_card_le_two_of_subset f _ {(1, ⟨k - 1, by omega⟩)} (by simp)
  intro v hv
  unfold Adj at hv; dsimp at hv
  have hv1 := v.1.isLt
  have hv2 := v.2.isLt
  have h1 : v.1 = 1 := Fin.ext (by simp; omega)
  have h2 : v.2 = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  simp only [mem_singleton]
  exact Prod.ext h1 h2

lemma deg_topRight_le_two {k : ℕ} (hk : 1 ≤ k) (f : Fin 2 × Fin (k + 1) → Fin 4) :
    SameNbrs f (0, ⟨k, by omega⟩) ≤ 2 := by
  apply nbrs_card_le_two_of_subset f _ {(0, ⟨k - 1, by omega⟩), (1, ⟨k - 1, by omega⟩)}
    (Finset.card_le_two)
  intro v hv
  unfold Adj at hv; dsimp at hv
  have hv1 := v.1.isLt
  have hv2 := v.2.isLt
  simp only [mem_insert, mem_singleton]
  by_cases h1 : v.1.val = 0
  · left
    have h2 : v.2 = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    exact Prod.ext (Fin.ext h1) h2
  · right
    have h1' : v.1 = 1 := Fin.ext (by simp; omega)
    have h2 : v.2 = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    exact Prod.ext h1' h2

lemma deg_botLeft_le_two {k : ℕ} (hk : 1 ≤ k) (f : Fin 2 × Fin (k + 1) → Fin 4) :
    SameNbrs f (1, ⟨0, by omega⟩) ≤ 2 := by
  apply nbrs_card_le_two_of_subset f _ {(0, ⟨1, by omega⟩), (1, ⟨1, by omega⟩)}
    (Finset.card_le_two)
  intro v hv
  unfold Adj at hv; dsimp at hv
  have hv1 := v.1.isLt
  have hv2 := v.2.isLt
  simp only [mem_insert, mem_singleton]
  by_cases h1 : v.1.val = 0
  · left
    have h2 : v.2 = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
    exact Prod.ext (Fin.ext h1) h2
  · right
    have h1' : v.1 = 1 := Fin.ext (by simp; omega)
    have h2 : v.2 = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
    exact Prod.ext h1' h2

lemma deg_three_nbrs_iff {n : ℕ} (f : Fin 2 × Fin n → Fin 4) (u a b c : Fin 2 × Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnbrs : ∀ v, Adj u v ↔ v = a ∨ v = b ∨ v = c) :
    SameNbrs f u ≤ 2 ↔ ¬ (f a = f u ∧ f b = f u ∧ f c = f u) := by
  have heq : ((Finset.univ : Finset (Fin 2 × Fin n)).filter (fun v => Adj u v ∧ f v = f u)) =
      ({a, b, c} : Finset (Fin 2 × Fin n)).filter (fun v => f v = f u) := by
    ext v; simp [hnbrs]
  unfold SameNbrs
  rw [heq]
  have hcard3 : ({a, b, c} : Finset (Fin 2 × Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  constructor
  · intro hle ⟨ha, hb, hc⟩
    have hfull : ({a, b, c} : Finset (Fin 2 × Fin n)).filter (fun v => f v = f u) = {a, b, c} := by
      ext v; simp only [mem_filter, mem_insert, mem_singleton, and_iff_left_iff_imp]
      rintro (rfl | rfl | rfl) <;> assumption
    rw [hfull, hcard3] at hle
    omega
  · intro hnot
    have hss : ({a, b, c} : Finset (Fin 2 × Fin n)).filter (fun v => f v = f u) ⊂ {a, b, c} := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro hfull
      apply hnot
      have ha : a ∈ ({a, b, c} : Finset (Fin 2 × Fin n)).filter (fun v => f v = f u) := by
        rw [hfull]; simp
      have hb : b ∈ ({a, b, c} : Finset (Fin 2 × Fin n)).filter (fun v => f v = f u) := by
        rw [hfull]; simp
      have hc : c ∈ ({a, b, c} : Finset (Fin 2 × Fin n)).filter (fun v => f v = f u) := by
        rw [hfull]; simp
      exact ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2, (mem_filter.mp hc).2⟩
    have := Finset.card_lt_card hss
    omega

lemma deg_top_mid_iff {k : ℕ} (f : Fin 2 × Fin (k + 1) → Fin 4) (m : ℕ) (hm : m + 1 < k) :
    SameNbrs f (0, ⟨m + 1, by omega⟩) ≤ 2 ↔
      ¬ (f (0, ⟨m, by omega⟩) = f (0, ⟨m + 1, by omega⟩) ∧
         f (1, ⟨m, by omega⟩) = f (0, ⟨m + 1, by omega⟩) ∧
         f (0, ⟨m + 2, by omega⟩) = f (0, ⟨m + 1, by omega⟩)) := by
  apply deg_three_nbrs_iff
  · intro h; have := congrArg Prod.fst h; simp at this
  · intro h; have := congrArg (fun p => p.2.val) h; dsimp at this; omega
  · intro h; have := congrArg Prod.fst h; simp at this
  · intro v
    unfold Adj
    have hv1 := v.1.isLt; have hv2 := v.2.isLt
    constructor
    · intro hv
      dsimp at hv
      by_cases h1 : v.1.val = 0
      · have : v.2.val = m ∨ v.2.val = m + 2 := by omega
        rcases this with h2 | h2
        · exact Or.inl (Prod.ext (Fin.ext h1) (Fin.ext h2))
        · exact Or.inr (Or.inr (Prod.ext (Fin.ext h1) (Fin.ext h2)))
      · have h1' : v.1 = 1 := Fin.ext (by simp; omega)
        have h2 : v.2 = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
        exact Or.inr (Or.inl (Prod.ext h1' h2))
    · rintro (rfl | rfl | rfl) <;> dsimp <;> omega

lemma deg_bot_mid_iff {k : ℕ} (f : Fin 2 × Fin (k + 1) → Fin 4) (m : ℕ) (hm0 : 0 < m) (hm : m < k) :
    SameNbrs f (1, ⟨m, by omega⟩) ≤ 2 ↔
      ¬ (f (1, ⟨m - 1, by omega⟩) = f (1, ⟨m, by omega⟩) ∧
         f (0, ⟨m + 1, by omega⟩) = f (1, ⟨m, by omega⟩) ∧
         f (1, ⟨m + 1, by omega⟩) = f (1, ⟨m, by omega⟩)) := by
  apply deg_three_nbrs_iff
  · intro h; have := congrArg Prod.fst h; simp at this
  · intro h; have := congrArg (fun p => p.2.val) h; dsimp at this; omega
  · intro h; have := congrArg Prod.fst h; simp at this
  · intro v
    unfold Adj
    have hv1 := v.1.isLt; have hv2 := v.2.isLt
    constructor
    · intro hv
      dsimp at hv
      by_cases h1 : v.1.val = 1
      · have : v.2.val = m - 1 ∨ v.2.val = m + 1 := by omega
        rcases this with h2 | h2
        · exact Or.inl (Prod.ext (Fin.ext h1) (Fin.ext h2))
        · exact Or.inr (Or.inr (Prod.ext (Fin.ext h1) (Fin.ext h2)))
      · have h1' : v.1 = 0 := Fin.ext (by simp; omega)
        have h2 : v.2 = ⟨m + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        exact Or.inr (Or.inl (Prod.ext h1' h2))
    · rintro (rfl | rfl | rfl) <;> dsimp <;> omega

/-! ### Part 3: Rung automaton and exact bijection with `IsCounted` -/

/-- Automaton state `(top, bot, closed0, closed2, topHas2, botHas2)`. -/
abbrev State := Fin 4 × Fin 4 × Bool × Bool × Bool × Bool

instance instDecidableEqState : DecidableEq State := fun a b =>
  instDecidableEqProd a b

def initState (t1 : Fin 4) : State :=
  (t1, 2, decide (t1 ≠ 0), false, false, false)

def stepState (st : State) (nt nb : Fin 4) : Option State :=
  let (t, b, c0, c2, t2, b2) := st
  if t2 && decide (nt = t) then none
  else if b2 && decide (nb = b) then none
  else if c0 && (decide (nt = 0) || decide (nb = 0)) then none
  else if c2 && (decide (nt = 2) || decide (nb = 2)) then none
  else
    -- Check that every color in `{t, b}` either continues via a horizontal edge or closes (only 0 or 2 may close)
    let okT : Bool :=
      if nt = t then true
      else if nb = t then decide (b = t)
      else decide (t = 0 ∨ t = 2)
    let okB : Bool :=
      if nb = b then true
      else if nt = b then decide (t = b)
      else decide (b = 0 ∨ b = 2)
    if !(okT && okB) then none
    else
      let nc0 := c0 || (decide (t = 0 ∨ b = 0) && !(decide (nt = 0 ∨ nb = 0)))
      let nc2 := c2 || (decide (t = 2 ∨ b = 2) && !(decide (nt = 2 ∨ nb = 2)))
      let nt2 := decide (t = nt ∧ nb = nt)
      let nb2 := decide (b = nb ∧ nt = nb)
      some (nt, nb, nc0, nc2, nt2, nb2)

def isAcc (st : State) : Bool :=
  let (t, b, _, _, _, b2) := st
  decide (t = 1) && !(b2 && decide (b = 3))

/-- Run the automaton across a rung sequence `r : Fin (m + 1) → Fin 4 × Fin 4`. -/
def runRungs : ∀ (m : ℕ), (Fin (m + 1) → Fin 4 × Fin 4) → Option State
  | 0, r => if (r 0).2 = 2 then some (initState (r 0).1) else none
  | m + 1, r =>
    match runRungs m (Fin.init r) with
    | none => none
    | some st => stepState st (r (Fin.last (m + 1))).1 (r (Fin.last (m + 1))).2

/-- Reconstruct a slanted `2 × (m + 2)` array from `m + 1` rungs (with `(0,0)=0` and `(1,m+1)=3`). -/
def ofRungs {m : ℕ} (r : Fin (m + 1) → Fin 4 × Fin 4) : Fin 2 × Fin (m + 2) → Fin 4
  | (⟨0, _⟩, ⟨0, _⟩) => 0
  | (⟨0, _⟩, ⟨j + 1, hj⟩) => (r ⟨j, by omega⟩).1
  | (⟨1, _⟩, ⟨j, hj⟩) =>
    if h : j < m + 1 then (r ⟨j, h⟩).2 else 3

/-- Extract `m + 1` rungs from a slanted `2 × (m + 2)` array. -/
def toRungs {m : ℕ} (f : Fin 2 × Fin (m + 2) → Fin 4) : Fin (m + 1) → Fin 4 × Fin 4 :=
  fun j => (f (0, ⟨j.val + 1, by omega⟩), f (1, ⟨j.val, by omega⟩))

lemma toRungs_ofRungs {m : ℕ} (r : Fin (m + 1) → Fin 4 × Fin 4) :
    toRungs (ofRungs r) = r := by
  funext j
  unfold toRungs ofRungs
  ext <;> simp [j.isLt]

lemma ofRungs_toRungs {m : ℕ} {f : Fin 2 × Fin (m + 2) → Fin 4}
    (h00 : f (0, ⟨0, by omega⟩) = 0) (h1e : f (1, ⟨m + 1, by omega⟩) = 3) :
    ofRungs (toRungs f) = f := by
  funext ⟨i, j⟩
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => simp only [ofRungs]; exact h00.symm
  | ⟨0, _⟩, ⟨j + 1, hj⟩ => simp [ofRungs, toRungs]
  | ⟨1, _⟩, ⟨j, hj⟩ =>
    unfold ofRungs toRungs
    by_cases h : j < m + 1
    · simp [h]
    · have hje : j = m + 1 := by omega
      subst hje
      simp [h1e]

/-- Prefix invariant at step `j ≤ m` for a slanted `2 × (m + 2)` array `f`:
(1) Column-cut connectivity for all pairs with `absCol ≤ j + 1`;
(2) No color `1` or `3` is already closed at `absCol = j + 1`;
(3) Degree ≤ 2 at all cells with `absCol ≤ j`;
(4) `c0`, `c2` record whether colors `0`, `2` occurred at `absCol ≤ j` and not at `j + 1`;
(5) `t2`, `b2` record whether top/bot at `absCol = j + 1` already has 2 same-color neighbors. -/
def prefixInv {m : ℕ} (f : Fin 2 × Fin (m + 2) → Fin 4) (j : ℕ) (hj : j ≤ m) (st : State) : Prop :=
  let (t, b, c0, c2, t2, b2) := st
  t = f (0, ⟨j + 1, by omega⟩) ∧
  b = f (1, ⟨j, by omega⟩) ∧
  (c0 = true ↔ (∃ u, absCol u ≤ j ∧ f u = 0) ∧ t ≠ 0 ∧ b ≠ 0) ∧
  (c2 = true ↔ (∃ u, absCol u ≤ j ∧ f u = 2) ∧ t ≠ 2 ∧ b ≠ 2) ∧
  (∀ c : Fin 4, (c = 1 ∨ c = 3) → (∃ u, absCol u ≤ j ∧ f u = c) → t = c ∨ b = c) ∧
  (t2 = true ↔ f (0, ⟨j, by omega⟩) = t ∧ b = t) ∧
  (b2 = true ↔ ∃ h : 0 < j, f (1, ⟨j - 1, by omega⟩) = b ∧ t = b) ∧
  (∀ c : Fin 4, ∀ u w : Fin 2 × Fin (m + 2),
    absCol u ≤ j + 1 → absCol w ≤ j + 1 → f u = c → f w = c →
    ∀ col, absCol u ≤ col → col < absCol w →
      ∃ x y : Fin 2 × Fin (m + 2), Adj x y ∧ absCol x = col ∧ absCol y = col + 1 ∧ f x = c ∧ f y = c) ∧
  (∀ u : Fin 2 × Fin (m + 2), absCol u ≤ j → SameNbrs f u ≤ 2)

/-- Helper: cells at `absCol = col + 1` (for `col ≤ m`) are exactly `(0, col+1)` and `(1, col)`. -/
lemma absCol_eq_succ_iff {m : ℕ} {col : ℕ} (hcol : col ≤ m) (u : Fin 2 × Fin (m + 2)) :
    absCol u = col + 1 ↔ u = (0, ⟨col + 1, by omega⟩) ∨ u = (1, ⟨col, by omega⟩) := by
  unfold absCol
  have hu1 := u.1.isLt; have hu2 := u.2.isLt
  constructor
  · intro h
    by_cases h1 : u.1.val = 0
    · exact Or.inl (Prod.ext (Fin.ext h1) (Fin.ext (by dsimp; omega)))
    · exact Or.inr (Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by dsimp; omega)))
  · rintro (rfl | rfl) <;> dsimp <;> omega

lemma absCol_eq_zero_iff {m : ℕ} (u : Fin 2 × Fin (m + 2)) :
    absCol u = 0 ↔ u = (0, ⟨0, by omega⟩) := by
  unfold absCol
  constructor
  · intro h; exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by dsimp; omega))
  · rintro rfl; simp

lemma absCol_eq_last_iff {m : ℕ} (u : Fin 2 × Fin (m + 2)) :
    absCol u = m + 2 ↔ u = (1, ⟨m + 1, by omega⟩) := by
  unfold absCol
  have hu1 := u.1.isLt; have hu2 := u.2.isLt
  constructor
  · intro h; exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by dsimp; omega))
  · rintro rfl; dsimp; omega

lemma horiz_edge_iff {m : ℕ} (f : Fin 2 × Fin (m + 2) → Fin 4) (c : Fin 4)
    (j : ℕ) (hj : j + 1 ≤ m) :
    (∃ x y : Fin 2 × Fin (m + 2), Adj x y ∧ absCol x = j + 1 ∧ absCol y = j + 2 ∧ f x = c ∧ f y = c) ↔
      (f (0, ⟨j + 1, by omega⟩) = c ∧ f (0, ⟨j + 2, by omega⟩) = c) ∨
      (f (1, ⟨j, by omega⟩) = c ∧ f (1, ⟨j + 1, by omega⟩) = c) := by
  constructor
  · rintro ⟨x, y, hxy, hx, hy, hfx, hfy⟩
    rw [absCol_eq_succ_iff (by omega)] at hx
    rw [absCol_eq_succ_iff (by omega)] at hy
    rcases adj_cases hxy with ⟨heq, _⟩ | ⟨hrow, _⟩ | ⟨_, hgt⟩
    · omega
    · rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [hx] at hfx; rw [hy] at hfy; exact Or.inl ⟨hfx, hfy⟩
      · have hx1 := congrArg Prod.fst hx; have hy1 := congrArg Prod.fst hy
        rw [hx1, hy1] at hrow; dsimp only at hrow; exact absurd hrow (by decide)
      · have hx1 := congrArg Prod.fst hx; have hy1 := congrArg Prod.fst hy
        rw [hx1, hy1] at hrow; dsimp only at hrow; exact absurd hrow (by decide)
      · rw [hx] at hfx; rw [hy] at hfy; exact Or.inr ⟨hfx, hfy⟩
    · omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨(0, ⟨j + 1, by omega⟩), (0, ⟨j + 2, by omega⟩), by unfold Adj; dsimp; omega,
        by unfold absCol; dsimp; omega, by unfold absCol; dsimp; omega, h1, h2⟩
    · exact ⟨(1, ⟨j, by omega⟩), (1, ⟨j + 1, by omega⟩), by unfold Adj; dsimp; omega,
        by unfold absCol; dsimp; omega, by unfold absCol; dsimp; omega, h1, h2⟩

/-- Core induction linking `runRungs` to `prefixInv` for any `f` with `(0, 0) = 0`. -/
lemma runRungs_iff_prefixInv :
    ∀ (m : ℕ) (f : Fin 2 × Fin (m + 2) → Fin 4), f (0, ⟨0, by omega⟩) = 0 →
      ∀ (j : ℕ) (hj : j ≤ m) (st : State),
        runRungs j (fun i : Fin (j + 1) => toRungs f ⟨i.val, by omega⟩) = some st ↔
          f (1, ⟨0, by omega⟩) = 2 ∧ prefixInv f j hj st := by
  intro m f hf00 j
  induction j with
  | zero =>
    intro hj st
    unfold runRungs
    dsimp [toRungs]
    constructor
    · intro h
      by_cases h10 : f (1, 0) = 2
      · simp only [h10, ↓reduceIte] at h
        have h := Option.some.inj h
        subst h
        refine ⟨h10, rfl, h10.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · constructor
          · intro hc0
            refine ⟨⟨(0, ⟨0, by omega⟩), by simp [absCol], hf00⟩, ?_, ?_⟩
            · simp only [decide_eq_true_eq] at hc0; exact hc0
            · decide
          · rintro ⟨_, hne, _⟩; simp [hne]
        · constructor
          · intro h; simp at h
          · rintro ⟨_, _, hne⟩; exact False.elim (hne rfl)
        · intro c hc ⟨u, hu, hfu⟩
          have hu0 : u = (0, ⟨0, by omega⟩) := (absCol_eq_zero_iff u).mp (by omega)
          rw [hu0, hf00] at hfu
          rcases hc with rfl | rfl <;> exact absurd hfu (by decide)
        · constructor
          · intro h; simp at h
          · rintro ⟨h1, h2⟩; rw [hf00] at h1
            have : (0 : Fin 4) = 2 := h1.trans h2.symm
            exact absurd this (by decide)
        · simp
        · intro c u w hu hw hfu hfw col huc hcw
          have hcol0 : col = 0 := by omega
          subst hcol0
          have hu0 : u = (0, ⟨0, by omega⟩) := (absCol_eq_zero_iff u).mp (by omega)
          rw [hu0, hf00] at hfu
          subst hfu
          have hw1 : w = (0, ⟨1, by omega⟩) ∨ w = (1, ⟨0, by omega⟩) :=
            (absCol_eq_succ_iff (by omega) w).mp (by omega)
          rcases hw1 with hw_eq | hw_eq
          · rw [hw_eq] at hfw
            exact ⟨(0, ⟨0, by omega⟩), (0, ⟨1, by omega⟩), by unfold Adj; simp,
              by simp [absCol], by simp [absCol], hf00, hfw⟩
          · have h10' : f (1, ⟨0, by omega⟩) = 2 := h10
            rw [hw_eq, h10'] at hfw; exact absurd hfw (by decide)
        · intro u hu
          have hu0 : u = (0, ⟨0, by omega⟩) := (absCol_eq_zero_iff u).mp (by omega)
          rw [hu0]
          exact deg_topLeft_le_two (by omega) f
      · simp only [h10, ↓reduceIte] at h; simp at h
    · rintro ⟨h10, hinv⟩
      rcases st with ⟨t, b, c0, c2, t2, b2⟩
      rcases hinv with ⟨ht, hb, hc0, hc2, _, ht2, hb2, _, _⟩
      simp only [h10, ↓reduceIte, Option.some.injEq]
      unfold initState
      have htb : t = f (0, ⟨1, by omega⟩) := ht
      have hbb : b = 2 := hb.trans h10
      have hc0b : c0 = decide (f (0, ⟨1, by omega⟩) ≠ 0) := by
        apply Bool.eq_iff_iff.mpr
        rw [hc0]
        simp only [decide_eq_true_eq, htb, hbb]
        constructor
        · rintro ⟨_, hne, _⟩; exact hne
        · intro hne; exact ⟨⟨(0, ⟨0, by omega⟩), by simp [absCol], hf00⟩, hne, by decide⟩
      have hc2b : c2 = false := by
        cases hc : c2
        · rfl
        · exfalso; have := (hc2.mp hc).2.2; exact this hbb
      have ht2b : t2 = false := by
        cases h : t2
        · rfl
        · exfalso; have ⟨h1, h2⟩ := ht2.mp h; rw [hf00] at h1; rw [hbb] at h2
          exact absurd (h1.trans h2.symm) (by decide)
      have hb2b : b2 = false := by
        cases h : b2
        · rfl
        · exfalso; obtain ⟨hpos, _⟩ := hb2.mp h; omega
      by_cases h0 : f (0, 1) = 0 <;> simp [htb, hbb, hc0b, hc2b, ht2b, hb2b, h0]
  | succ j ih =>
    intro hj st
    have hjle : j ≤ m := by omega
    have hinit : Fin.init (fun i : Fin (j + 2) => toRungs f ⟨i.val, by omega⟩) =
        (fun i : Fin (j + 1) => toRungs f ⟨i.val, by omega⟩) := by
      funext i; simp [Fin.init]
    unfold runRungs
    rw [hinit]
    dsimp only
    have hlast_r : toRungs f ⟨(Fin.last (j + 1)).val, by omega⟩ =
        (f (0, ⟨j + 2, by omega⟩), f (1, ⟨j + 1, by omega⟩)) := by
      simp [toRungs, Fin.last]
    rw [hlast_r]
    dsimp only
    constructor
    · intro h
      cases hprev : runRungs j (fun i : Fin (j + 1) => toRungs f ⟨i.val, by omega⟩) with
      | none => rw [hprev] at h; simp at h
      | some pst =>
        rw [hprev] at h
        obtain ⟨h10, hpinv⟩ := (ih hjle pst).mp hprev
        rcases pst with ⟨pt, pb, pc0, pc2, pt2, pb2⟩
        rcases hpinv with ⟨hpt, hpb, hpc0, hpc2, hpc13, hpt2, hpb2, hpconn, hpdeg⟩
        -- Unpack `stepState`
        set nt := f (0, ⟨j + 2, by omega⟩)
        set nb := f (1, ⟨j + 1, by omega⟩)
        unfold stepState at h
        dsimp only at h
        by_cases ht2_bad : (pt2 && decide (nt = pt)) = true
        · rw [if_pos ht2_bad] at h; simp at h
        rw [if_neg ht2_bad] at h
        by_cases hb2_bad : (pb2 && decide (nb = pb)) = true
        · rw [if_pos hb2_bad] at h; simp at h
        rw [if_neg hb2_bad] at h
        by_cases hc0_bad : (pc0 && (decide (nt = 0) || decide (nb = 0))) = true
        · rw [if_pos hc0_bad] at h; simp at h
        rw [if_neg hc0_bad] at h
        by_cases hc2_bad : (pc2 && (decide (nt = 2) || decide (nb = 2))) = true
        · rw [if_pos hc2_bad] at h; simp at h
        rw [if_neg hc2_bad] at h
        set okT_v : Bool := if nt = pt then true else if nb = pt then decide (pb = pt) else decide (pt = 0 ∨ pt = 2)
        set okB_v : Bool := if nb = pb then true else if nt = pb then decide (pt = pb) else decide (pb = 0 ∨ pb = 2)
        by_cases hok_bad : (!(okT_v && okB_v)) = true
        · rw [if_pos hok_bad] at h; simp at h
        · rw [if_neg hok_bad] at h
          have h := Option.some.inj h
          subst h
          have hokT : (if nt = pt then true else if nb = pt then decide (pb = pt) else decide (pt = 0 ∨ pt = 2)) = true := by
            change okT_v = true
            cases h1 : okT_v
            · exfalso; apply hok_bad; simp [h1]
            · rfl
          have hokB : (if nb = pb then true else if nt = pb then decide (pt = pb) else decide (pb = 0 ∨ pb = 2)) = true := by
            change okB_v = true
            cases h2 : okB_v
            · exfalso; apply hok_bad; simp [h2]
            · rfl
          have hnot_c0 : pc0 = true → nt ≠ 0 ∧ nb ≠ 0 := by
            intro h0; simp only [h0, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hc0_bad
            push Not at hc0_bad; exact hc0_bad
          have hnot_c2 : pc2 = true → nt ≠ 2 ∧ nb ≠ 2 := by
            intro h2; simp only [h2, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hc2_bad
            push Not at hc2_bad; exact hc2_bad
          -- Helper: existence of `c` in `absCol ≤ j + 1`
          have hex_le : ∀ c : Fin 4, (∃ u, absCol u ≤ j + 1 ∧ f u = c) ↔
              (∃ u, absCol u ≤ j ∧ f u = c) ∨ pt = c ∨ pb = c := by
            intro c; constructor
            · rintro ⟨u, hu, hfu⟩
              by_cases hle : absCol u ≤ j
              · exact Or.inl ⟨u, hle, hfu⟩
              · have heq : absCol u = j + 1 := by omega
                rcases (absCol_eq_succ_iff (by omega) u).mp heq with rfl | rfl
                · exact Or.inr (Or.inl (hpt.trans hfu))
                · exact Or.inr (Or.inr (hpb.trans hfu))
            · rintro (⟨u, hu, hfu⟩ | rfl | rfl)
              · exact ⟨u, by omega, hfu⟩
              · exact ⟨(0, ⟨j + 1, by omega⟩), by simp [absCol], hpt.symm⟩
              · exact ⟨(1, ⟨j, by omega⟩), by simp [absCol]; omega, hpb.symm⟩
          -- Helper: if `c ∈ {pt, pb}` and `c ∈ {nt, nb}`, there is a horizontal edge
          have hhoriz_of_mem : ∀ c : Fin 4, (pt = c ∨ pb = c) → (nt = c ∨ nb = c) →
              (pt = c ∧ nt = c) ∨ (pb = c ∧ nb = c) := by
            intro c hp hn
            rcases hp with rfl | rfl
            · by_cases hnt : nt = pt
              · exact Or.inl ⟨rfl, hnt⟩
              · rcases hn with h | h
                · exact absurd h hnt
                · simp only [hnt, ↓reduceIte, h, decide_eq_true_eq] at hokT
                  exact Or.inr ⟨hokT, h⟩
            · by_cases hnb : nb = pb
              · exact Or.inr ⟨rfl, hnb⟩
              · rcases hn with h | h
                · simp only [hnb, ↓reduceIte, h, decide_eq_true_eq] at hokB
                  exact Or.inl ⟨hokB, h⟩
                · exact absurd h hnb
          -- Helper: if `c` occurred at `absCol ≤ j + 1` and also at `j + 2`, then `c ∈ {pt, pb}`
          have hmem_prev : ∀ c : Fin 4, (∃ u, absCol u ≤ j + 1 ∧ f u = c) → (nt = c ∨ nb = c) →
              pt = c ∨ pb = c := by
            intro c hex hn
            rcases (hex_le c).mp hex with hle | h | h
            · by_cases hptb : pt = c ∨ pb = c
              · exact hptb
              · exfalso
                push Not at hptb
                fin_cases c
                · have hc0t : pc0 = true := hpc0.mpr ⟨hle, hptb.1, hptb.2⟩
                  have ⟨h1, h2⟩ := hnot_c0 hc0t; rcases hn with h | h <;> [exact h1 h; exact h2 h]
                · rcases hpc13 1 (Or.inl rfl) hle with h | h <;> [exact hptb.1 h; exact hptb.2 h]
                · have hc2t : pc2 = true := hpc2.mpr ⟨hle, hptb.1, hptb.2⟩
                  have ⟨h1, h2⟩ := hnot_c2 hc2t; rcases hn with h | h <;> [exact h1 h; exact h2 h]
                · rcases hpc13 3 (Or.inr rfl) hle with h | h <;> [exact hptb.1 h; exact hptb.2 h]
            · exact Or.inl h
            · exact Or.inr h
          refine ⟨h10, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · -- nc0
            simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
              decide_eq_false_iff_not, not_or]
            rw [hpc0, hex_le 0]
            constructor
            · rintro (⟨h0, hpt0, hpb0⟩ | ⟨hptb, hnt0, hnb0⟩)
              · have ⟨hnt0, hnb0⟩ := hnot_c0 (hpc0.mpr ⟨h0, hpt0, hpb0⟩)
                exact ⟨Or.inl h0, hnt0, hnb0⟩
              · exact ⟨Or.inr hptb, hnt0, hnb0⟩
            · rintro ⟨(h0 | hptb), hnt0, hnb0⟩
              · by_cases hptb : pt = 0 ∨ pb = 0
                · exact Or.inr ⟨hptb, hnt0, hnb0⟩
                · push Not at hptb; exact Or.inl ⟨h0, hptb.1, hptb.2⟩
              · exact Or.inr ⟨hptb, hnt0, hnb0⟩
          · -- nc2
            simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
              decide_eq_false_iff_not, not_or]
            rw [hpc2, hex_le 2]
            constructor
            · rintro (⟨h2, hpt2, hpb2⟩ | ⟨hptb, hnt2, hnb2⟩)
              · have ⟨hnt2, hnb2⟩ := hnot_c2 (hpc2.mpr ⟨h2, hpt2, hpb2⟩)
                exact ⟨Or.inl h2, hnt2, hnb2⟩
              · exact ⟨Or.inr hptb, hnt2, hnb2⟩
            · rintro ⟨(h2 | hptb), hnt2, hnb2⟩
              · by_cases hptb : pt = 2 ∨ pb = 2
                · exact Or.inr ⟨hptb, hnt2, hnb2⟩
                · push Not at hptb; exact Or.inl ⟨h2, hptb.1, hptb.2⟩
              · exact Or.inr ⟨hptb, hnt2, hnb2⟩
          · -- c = 1 ∨ c = 3 cannot close
            intro c hc hex
            have hptb : pt = c ∨ pb = c := by
              rcases (hex_le c).mp hex with hle | h | h
              · exact hpc13 c hc hle
              · exact Or.inl h
              · exact Or.inr h
            by_contra hnot
            push Not at hnot
            rcases hptb with rfl | rfl
            · simp only [hnot.1, hnot.2, ↓reduceIte, decide_eq_true_eq] at hokT
              rcases hc with h | h <;> rw [h] at hokT <;> exact absurd hokT (by decide)
            · simp only [hnot.1, hnot.2, ↓reduceIte, decide_eq_true_eq] at hokB
              rcases hc with h | h <;> rw [h] at hokB <;> exact absurd hokB (by decide)
          · -- nt2
            simp [hpt, nt, nb]
          · -- nb2
            simp only [decide_eq_true_eq, Nat.add_sub_cancel]
            exact ⟨fun h => ⟨Nat.succ_pos j, by rw [← hpb]; exact h.1, h.2⟩,
              fun ⟨_, h1, h2⟩ => ⟨by rw [hpb]; exact h1, h2⟩⟩
          · -- column-cut connectivity up to `j + 2`
            intro c u w hu hw hfu hfw col huc hcw
            by_cases hwle : absCol w ≤ j + 1
            · exact hpconn c u w (by omega) hwle hfu hfw col huc hcw
            · have hweq : absCol w = j + 2 := by omega
              have hwn : nt = c ∨ nb = c := by
                rcases (absCol_eq_succ_iff (by omega) w).mp hweq with rfl | rfl
                · exact Or.inl hfw
                · exact Or.inr hfw
              have hule : absCol u ≤ j + 1 := by omega
              have hptb : pt = c ∨ pb = c := hmem_prev c ⟨u, hule, hfu⟩ hwn
              by_cases hcol : col = j + 1
              · subst hcol
                rw [horiz_edge_iff f c j (by omega)]
                rw [← hpt, ← hpb]
                exact hhoriz_of_mem c hptb hwn
              · have hcollt : col < j + 1 := by omega
                rcases hptb with h1 | h2
                · exact hpconn c u (0, ⟨j + 1, by omega⟩) hule (by simp [absCol]) hfu
                    (hpt.symm.trans h1) col huc (by simp [absCol]; omega)
                · exact hpconn c u (1, ⟨j, by omega⟩) hule (by simp [absCol]; omega) hfu
                    (hpb.symm.trans h2) col huc (by simp [absCol]; omega)
          · -- degree ≤ 2 for `absCol ≤ j + 1`
            intro u hu
            by_cases hule : absCol u ≤ j
            · exact hpdeg u hule
            · have hueq : absCol u = j + 1 := by omega
              rcases (absCol_eq_succ_iff (by omega) u).mp hueq with rfl | rfl
              · rw [deg_top_mid_iff f j (by omega)]
                rintro ⟨h1, h2, h3⟩
                have ht2t : pt2 = true := hpt2.mpr ⟨by rw [hpt]; exact h1, by rw [hpt, hpb]; exact h2⟩
                have hntt : nt = pt := by rw [hpt]; exact h3
                simp [ht2t, hntt] at ht2_bad
              · by_cases hj0 : j = 0
                · subst hj0; exact deg_botLeft_le_two (by omega) f
                · rw [deg_bot_mid_iff f j (by omega) (by omega)]
                  rintro ⟨h1, h2, h3⟩
                  have hb2t : pb2 = true :=
                    hpb2.mpr ⟨by omega, by rw [hpb]; exact h1, by rw [hpt, hpb]; exact h2⟩
                  have hnbb : nb = pb := by rw [hpb]; exact h3
                  simp [hb2t, hnbb] at hb2_bad
    · -- Reverse direction: `prefixInv` at `j + 1` implies `runRungs` produces `some st`
      rintro ⟨h10, hinv⟩
      rcases st with ⟨nt, nb, nc0, nc2, nt2, nb2⟩
      rcases hinv with ⟨hnt, hnb, hnc0, hnc2, hnc13, hnt2, hnb2, hnconn, hndeg⟩
      -- Construct the predecessor state `pst` at `j`
      let pt := f (0, ⟨j + 1, by omega⟩)
      let pb := f (1, ⟨j, by omega⟩)
      let pc0 : Bool := decide ((∃ u, absCol u ≤ j ∧ f u = 0) ∧ pt ≠ 0 ∧ pb ≠ 0)
      let pc2 : Bool := decide ((∃ u, absCol u ≤ j ∧ f u = 2) ∧ pt ≠ 2 ∧ pb ≠ 2)
      let pt2 : Bool := decide (f (0, ⟨j, by omega⟩) = pt ∧ pb = pt)
      let pb2 : Bool := decide (∃ h : 0 < j, f (1, ⟨j - 1, by omega⟩) = pb ∧ pt = pb)
      let pst : State := (pt, pb, pc0, pc2, pt2, pb2)
      have hpinv : prefixInv f j hjle pst := by
        refine ⟨rfl, rfl, by simp [pc0], by simp [pc2], ?_, by simp [pt2], by simp [pb2], ?_, ?_⟩
        · intro c hc ⟨u, hu, hfu⟩
          have hcl : nt = c ∨ nb = c := hnc13 c hc ⟨u, by omega, hfu⟩
          have hw : ∃ w, absCol w = j + 2 ∧ f w = c := by
            rcases hcl with h | h
            · exact ⟨(0, ⟨j + 2, by omega⟩), by simp [absCol], hnt.symm.trans h⟩
            · exact ⟨(1, ⟨j + 1, by omega⟩), by simp [absCol]; omega, hnb.symm.trans h⟩
          obtain ⟨w, hwc, hfw⟩ := hw
          obtain ⟨x, _, _, hxc, _, hfx, _⟩ := hnconn c u w (by omega) (by omega) hfu hfw
            (j + 1) (by omega) (by omega)
          rcases (absCol_eq_succ_iff (by omega) x).mp hxc with rfl | rfl
          · exact Or.inl hfx
          · exact Or.inr hfx
        · intro c u w hu hw hfu hfw col huc hcw
          exact hnconn c u w (by omega) (by omega) hfu hfw col huc hcw
        · intro u hu; exact hndeg u (by omega)
      have hprev : runRungs j (fun i : Fin (j + 1) => toRungs f ⟨i.val, by omega⟩) = some pst :=
        (ih hjle pst).mpr ⟨h10, hpinv⟩
      rw [hprev]
      -- Show `stepState pst nt nb = some (nt, nb, nc0, nc2, nt2, nb2)`
      have hdeg_t : ¬ (pt2 = true ∧ f (0, ⟨j + 2, by omega⟩) = pt) := by
        rintro ⟨ht2, heq⟩
        have hd := hndeg (0, ⟨j + 1, by omega⟩) (by simp [absCol])
        rw [deg_top_mid_iff f j (by omega)] at hd
        simp only [pt2, decide_eq_true_eq] at ht2
        exact hd ⟨ht2.1, ht2.2, heq⟩
      have hdeg_b : ¬ (pb2 = true ∧ f (1, ⟨j + 1, by omega⟩) = pb) := by
        rintro ⟨hb2, heq⟩
        simp only [pb2, decide_eq_true_eq] at hb2
        obtain ⟨hj0, h1, h2⟩ := hb2
        have hd := hndeg (1, ⟨j, by omega⟩) (by simp [absCol]; omega)
        rw [deg_bot_mid_iff f j hj0 (by omega)] at hd
        exact hd ⟨h1, h2, heq⟩
      have hno0 : ¬ (pc0 = true ∧ (f (0, ⟨j + 2, by omega⟩) = 0 ∨ f (1, ⟨j + 1, by omega⟩) = 0)) := by
        rintro ⟨hc0, hn0⟩
        simp only [pc0, decide_eq_true_eq] at hc0
        obtain ⟨⟨u, hu, hfu⟩, hpt0, hpb0⟩ := hc0
        have hw : ∃ w, absCol w = j + 2 ∧ f w = 0 := by
          rcases hn0 with h | h
          · exact ⟨(0, ⟨j + 2, by omega⟩), by simp [absCol], h⟩
          · exact ⟨(1, ⟨j + 1, by omega⟩), by simp [absCol]; omega, h⟩
        obtain ⟨w, hwc, hfw⟩ := hw
        obtain ⟨x, _, _, hxc, _, hfx, _⟩ := hnconn 0 u w (by omega) (by omega) hfu hfw
          (j + 1) (by omega) (by omega)
        rcases (absCol_eq_succ_iff (by omega) x).mp hxc with rfl | rfl
        · exact hpt0 hfx
        · exact hpb0 hfx
      have hno2 : ¬ (pc2 = true ∧ (f (0, ⟨j + 2, by omega⟩) = 2 ∨ f (1, ⟨j + 1, by omega⟩) = 2)) := by
        rintro ⟨hc2, hn2⟩
        simp only [pc2, decide_eq_true_eq] at hc2
        obtain ⟨⟨u, hu, hfu⟩, hpt2', hpb2'⟩ := hc2
        have hw : ∃ w, absCol w = j + 2 ∧ f w = 2 := by
          rcases hn2 with h | h
          · exact ⟨(0, ⟨j + 2, by omega⟩), by simp [absCol], h⟩
          · exact ⟨(1, ⟨j + 1, by omega⟩), by simp [absCol]; omega, h⟩
        obtain ⟨w, hwc, hfw⟩ := hw
        obtain ⟨x, _, _, hxc, _, hfx, _⟩ := hnconn 2 u w (by omega) (by omega) hfu hfw
          (j + 1) (by omega) (by omega)
        rcases (absCol_eq_succ_iff (by omega) x).mp hxc with rfl | rfl
        · exact hpt2' hfx
        · exact hpb2' hfx
      have hokT : (if f (0, ⟨j + 2, by omega⟩) = pt then true
          else if f (1, ⟨j + 1, by omega⟩) = pt then decide (pb = pt)
          else decide (pt = 0 ∨ pt = 2)) = true := by
        by_cases h1 : f (0, ⟨j + 2, by omega⟩) = pt
        · simp [h1]
        · by_cases h2 : f (1, ⟨j + 1, by omega⟩) = pt
          · simp only [h1, h2, ↓reduceIte, decide_eq_true_eq]
            have hed := hnconn pt (0, ⟨j + 1, by omega⟩) (1, ⟨j + 1, by omega⟩)
              (by simp [absCol]) (by simp [absCol]; omega) rfl h2 (j + 1)
              (by simp [absCol]) (by simp [absCol])
            rw [horiz_edge_iff f pt j (by omega)] at hed
            rcases hed with ⟨_, hbad⟩ | ⟨hgood, _⟩
            · exact absurd hbad h1
            · exact hgood
          · simp only [h1, h2, ↓reduceIte, decide_eq_true_eq]
            by_contra h13
            have hpt13 : pt = 1 ∨ pt = 3 :=
              (by decide : ∀ c : Fin 4, ¬(c = 0 ∨ c = 2) → c = 1 ∨ c = 3) pt h13
            rcases hnc13 pt hpt13 ⟨(0, ⟨j + 1, by omega⟩), by simp [absCol], rfl⟩ with h | h
            · exact h1 (hnt.symm.trans h)
            · exact h2 (hnb.symm.trans h)
      have hokB : (if f (1, ⟨j + 1, by omega⟩) = pb then true
          else if f (0, ⟨j + 2, by omega⟩) = pb then decide (pt = pb)
          else decide (pb = 0 ∨ pb = 2)) = true := by
        by_cases h1 : f (1, ⟨j + 1, by omega⟩) = pb
        · simp [h1]
        · by_cases h2 : f (0, ⟨j + 2, by omega⟩) = pb
          · simp only [h1, h2, ↓reduceIte, decide_eq_true_eq]
            have hed := hnconn pb (1, ⟨j, by omega⟩) (0, ⟨j + 2, by omega⟩)
              (by simp [absCol]; omega) (by simp [absCol]) rfl h2 (j + 1)
              (by simp [absCol]; omega) (by simp [absCol])
            rw [horiz_edge_iff f pb j (by omega)] at hed
            rcases hed with ⟨hgood, _⟩ | ⟨_, hbad⟩
            · exact hgood
            · exact absurd hbad h1
          · simp only [h1, h2, ↓reduceIte, decide_eq_true_eq]
            by_contra h13
            have hpb13 : pb = 1 ∨ pb = 3 :=
              (by decide : ∀ c : Fin 4, ¬(c = 0 ∨ c = 2) → c = 1 ∨ c = 3) pb h13
            rcases hnc13 pb hpb13 ⟨(1, ⟨j, by omega⟩), by simp [absCol]; omega, rfl⟩ with h | h
            · exact h2 (hnt.symm.trans h)
            · exact h1 (hnb.symm.trans h)
      unfold stepState
      dsimp only [pst]
      have hif1 : (pt2 && decide (f (0, ⟨j + 2, by omega⟩) = pt)) = false := by
        cases h : pt2
        · rfl
        · simp only [Bool.true_and, decide_eq_false_iff_not]; exact fun heq => hdeg_t ⟨h, heq⟩
      have hif2 : (pb2 && decide (f (1, ⟨j + 1, by omega⟩) = pb)) = false := by
        cases h : pb2
        · rfl
        · simp only [Bool.true_and, decide_eq_false_iff_not]; exact fun heq => hdeg_b ⟨h, heq⟩
      have hif3 : (pc0 && (decide (f (0, ⟨j + 2, by omega⟩) = 0) ||
          decide (f (1, ⟨j + 1, by omega⟩) = 0))) = false := by
        cases h : pc0
        · rfl
        · simp only [Bool.true_and, Bool.or_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨fun h1 => hno0 ⟨h, Or.inl h1⟩, fun h2 => hno0 ⟨h, Or.inr h2⟩⟩
      have hif4 : (pc2 && (decide (f (0, ⟨j + 2, by omega⟩) = 2) ||
          decide (f (1, ⟨j + 1, by omega⟩) = 2))) = false := by
        cases h : pc2
        · rfl
        · simp only [Bool.true_and, Bool.or_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨fun h1 => hno2 ⟨h, Or.inl h1⟩, fun h2 => hno2 ⟨h, Or.inr h2⟩⟩
      rw [if_neg (by simp [hif1]), if_neg (by simp [hif2]), if_neg (by simp [hif3]),
        if_neg (by simp [hif4]), if_neg (by rw [hokT, hokB]; decide)]
      simp only [Option.some.injEq]
      refine Prod.ext hnt.symm (Prod.ext hnb.symm (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
      · apply Bool.eq_iff_iff.mpr
        rw [hnc0]
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          decide_eq_false_iff_not, not_or, pc0, hnt, hnb]
        constructor
        · rintro (⟨⟨u, hu, hfu⟩, hpt0, hpb0⟩ | ⟨hptb, h1, h2⟩)
          · have hc0t : pc0 = true := decide_eq_true ⟨⟨u, hu, hfu⟩, hpt0, hpb0⟩
            exact ⟨⟨u, by omega, hfu⟩, fun h1 => hno0 ⟨hc0t, Or.inl h1⟩, fun h2 => hno0 ⟨hc0t, Or.inr h2⟩⟩
          · rcases hptb with h | h
            · exact ⟨⟨(0, ⟨j + 1, by omega⟩), by simp [absCol], h⟩, h1, h2⟩
            · exact ⟨⟨(1, ⟨j, by omega⟩), by simp [absCol]; omega, h⟩, h1, h2⟩
        · rintro ⟨⟨u, hu, hfu⟩, h1, h2⟩
          by_cases hptb : pt = 0 ∨ pb = 0
          · exact Or.inr ⟨hptb, h1, h2⟩
          · push Not at hptb
            have hule : absCol u ≤ j := by
              by_contra hgt
              have hueq : absCol u = j + 1 := by omega
              rcases (absCol_eq_succ_iff (by omega) u).mp hueq with rfl | rfl
              · exact hptb.1 hfu
              · exact hptb.2 hfu
            exact Or.inl ⟨⟨u, hule, hfu⟩, hptb.1, hptb.2⟩
      · apply Bool.eq_iff_iff.mpr
        rw [hnc2]
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          decide_eq_false_iff_not, not_or, pc2, hnt, hnb]
        constructor
        · rintro (⟨⟨u, hu, hfu⟩, hpt2', hpb2'⟩ | ⟨hptb, h1, h2⟩)
          · have hc2t : pc2 = true := decide_eq_true ⟨⟨u, hu, hfu⟩, hpt2', hpb2'⟩
            exact ⟨⟨u, by omega, hfu⟩, fun h1 => hno2 ⟨hc2t, Or.inl h1⟩, fun h2 => hno2 ⟨hc2t, Or.inr h2⟩⟩
          · rcases hptb with h | h
            · exact ⟨⟨(0, ⟨j + 1, by omega⟩), by simp [absCol], h⟩, h1, h2⟩
            · exact ⟨⟨(1, ⟨j, by omega⟩), by simp [absCol]; omega, h⟩, h1, h2⟩
        · rintro ⟨⟨u, hu, hfu⟩, h1, h2⟩
          by_cases hptb : pt = 2 ∨ pb = 2
          · exact Or.inr ⟨hptb, h1, h2⟩
          · push Not at hptb
            have hule : absCol u ≤ j := by
              by_contra hgt
              have hueq : absCol u = j + 1 := by omega
              rcases (absCol_eq_succ_iff (by omega) u).mp hueq with rfl | rfl
              · exact hptb.1 hfu
              · exact hptb.2 hfu
            exact Or.inl ⟨⟨u, hule, hfu⟩, hptb.1, hptb.2⟩
      · apply Bool.eq_iff_iff.mpr; rw [hnt2]; simp [pt, hnt, hnb]
      · apply Bool.eq_iff_iff.mpr; rw [hnb2]
        simp only [decide_eq_true_eq, Nat.add_sub_cancel, pb, hnt, hnb]
        exact ⟨fun ⟨h1, h2⟩ => ⟨Nat.succ_pos j, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩

/-- Full array equivalence: `IsCounted f` iff `runRungs (toRungs f)` ends in an accepting state
and the two outer leaves are `0` and `3`. -/
lemma isCounted_iff_runRungs (m : ℕ) (f : Fin 2 × Fin (m + 2) → Fin 4) :
    IsCounted f ↔
      f (0, ⟨0, by omega⟩) = 0 ∧ f (1, ⟨m + 1, by omega⟩) = 3 ∧
      ∃ st : State, runRungs m (toRungs f) = some st ∧ isAcc st = true := by
  have hfn_eq : (fun i : Fin (m + 1) => toRungs f ⟨i.val, by omega⟩) = toRungs f := by
    funext i; rfl
  constructor
  · intro ⟨hconn, hcorn, hdeg⟩
    have hf00 : f (0, ⟨0, by omega⟩) = 0 := (hcorn (0, ⟨0, by omega⟩)).1 rfl rfl
    have hf0e : f (0, ⟨m + 1, by omega⟩) = 1 := (hcorn (0, ⟨m + 1, by omega⟩)).2.1 rfl (by simp)
    have hf10 : f (1, ⟨0, by omega⟩) = 2 := (hcorn (1, ⟨0, by omega⟩)).2.2.1 rfl rfl
    have hf1e : f (1, ⟨m + 1, by omega⟩) = 3 := (hcorn (1, ⟨m + 1, by omega⟩)).2.2.2 rfl (by simp)
    refine ⟨hf00, hf1e, ?_⟩
    let pt := f (0, ⟨m + 1, by omega⟩)
    let pb := f (1, ⟨m, by omega⟩)
    let pc0 : Bool := decide ((∃ u, absCol u ≤ m ∧ f u = 0) ∧ pt ≠ 0 ∧ pb ≠ 0)
    let pc2 : Bool := decide ((∃ u, absCol u ≤ m ∧ f u = 2) ∧ pt ≠ 2 ∧ pb ≠ 2)
    let pt2 : Bool := decide (f (0, ⟨m, by omega⟩) = pt ∧ pb = pt)
    let pb2 : Bool := decide (∃ h : 0 < m, f (1, ⟨m - 1, by omega⟩) = pb ∧ pt = pb)
    let st : State := (pt, pb, pc0, pc2, pt2, pb2)
    have hinv : prefixInv f m le_rfl st := by
      refine ⟨rfl, rfl, by simp [pc0], by simp [pc2], ?_, by simp [pt2], by simp [pb2], ?_, ?_⟩
      · intro c hc ⟨u, hu, hfu⟩
        rcases hc with rfl | rfl
        · exact Or.inl hf0e
        · have hcut := (classConnected_iff_colCut f 3).mp (hconn 3)
          obtain ⟨x, _, _, hxc, _, hfx, _⟩ := hcut u (1, ⟨m + 1, by omega⟩) hfu hf1e
            (m + 1) (by omega) (by simp [absCol])
          rcases (absCol_eq_succ_iff le_rfl x).mp hxc with rfl | rfl
          · exact Or.inl hfx
          · exact Or.inr hfx
      · intro c u w _ _ hfu hfw col huc hcw
        exact (classConnected_iff_colCut f c).mp (hconn c) u w hfu hfw col huc hcw
      · intro u _; exact hdeg u
    have hrun : runRungs m (toRungs f) = some st := by
      rw [← hfn_eq]
      exact (runRungs_iff_prefixInv m f hf00 m le_rfl st).mpr ⟨hf10, hinv⟩
    refine ⟨st, hrun, ?_⟩
    unfold isAcc
    simp only [st, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq,
      decide_eq_false_iff_not, pt, hf0e, true_and]
    by_cases hpb3 : pb = 3
    · left
      simp only [pb2, decide_eq_false_iff_not]
      rintro ⟨hm0, h1, h2⟩
      have hd := hdeg (1, ⟨m, by omega⟩)
      rw [deg_bot_mid_iff f m hm0 (by omega)] at hd
      exact hd ⟨h1, h2, hf1e.trans hpb3.symm⟩
    · exact Or.inr hpb3
  · rintro ⟨hf00, hf1e, st, hrun, hacc⟩
    rw [← hfn_eq] at hrun
    obtain ⟨hf10, hinv⟩ := (runRungs_iff_prefixInv m f hf00 m le_rfl st).mp hrun
    rcases st with ⟨t, b, c0, c2, t2, b2⟩
    rcases hinv with ⟨ht, hb, _, _, hc13, _, hb2, hconn, hdeg⟩
    unfold isAcc at hacc
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq,
      decide_eq_false_iff_not] at hacc
    have hf0e : f (0, ⟨m + 1, by omega⟩) = 1 := ht.symm.trans hacc.1
    refine ⟨?_, ?_, ?_⟩
    · intro c
      rw [classConnected_iff_colCut]
      intro u w hfu hfw col huc hcw
      have hwmax : absCol w ≤ m + 2 := by unfold absCol; have := w.1.isLt; have := w.2.isLt; omega
      by_cases hwle : absCol w ≤ m + 1
      · exact hconn c u w (by omega) hwle hfu hfw col huc hcw
      · have hweq : absCol w = m + 2 := by omega
        have hwu : w = (1, ⟨m + 1, by omega⟩) := (absCol_eq_last_iff w).mp hweq
        rw [hwu, hf1e] at hfw
        subst hfw
        have hule : absCol u ≤ m + 1 := by omega
        have hb3 : f (1, ⟨m, by omega⟩) = 3 := by
          by_cases hu' : absCol u ≤ m
          · rcases hc13 3 (Or.inr rfl) ⟨u, hu', hfu⟩ with h1 | h2
            · rw [ht, hf0e] at h1; exact absurd h1 (by decide)
            · exact hb.symm.trans h2
          · have hueq : absCol u = m + 1 := by omega
            rcases (absCol_eq_succ_iff le_rfl u).mp hueq with rfl | rfl
            · rw [hf0e] at hfu; exact absurd hfu (by decide)
            · exact hfu
        by_cases hcol : col = m + 1
        · subst hcol
          exact ⟨(1, ⟨m, by omega⟩), (1, ⟨m + 1, by omega⟩), by unfold Adj; dsimp; omega,
            by simp [absCol]; omega, by simp [absCol]; omega, hb3, hf1e⟩
        · exact hconn 3 u (1, ⟨m, by omega⟩) hule (by simp [absCol]; omega) hfu hb3 col huc
            (by simp [absCol]; omega)
    · intro u
      have hu1 := u.1.isLt; have hu2 := u.2.isLt
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h1 h2; have : u = (0, ⟨0, by omega⟩) := Prod.ext h1 (Fin.ext h2); rw [this, hf00]
      · intro h1 h2
        have : u = (0, ⟨m + 1, by omega⟩) := Prod.ext h1 (Fin.ext (by dsimp; omega))
        rw [this, hf0e]
      · intro h1 h2; have : u = (1, ⟨0, by omega⟩) := Prod.ext h1 (Fin.ext h2); rw [this, hf10]
      · intro h1 h2
        have : u = (1, ⟨m + 1, by omega⟩) := Prod.ext h1 (Fin.ext (by dsimp; omega))
        rw [this, hf1e]
    · intro u
      have humax : absCol u ≤ m + 2 := by unfold absCol; have := u.1.isLt; have := u.2.isLt; omega
      by_cases hle : absCol u ≤ m
      · exact hdeg u hle
      · by_cases heq : absCol u = m + 1
        · rcases (absCol_eq_succ_iff le_rfl u).mp heq with rfl | rfl
          · exact deg_topRight_le_two (by omega) f
          · by_cases hm0 : m = 0
            · subst hm0; exact deg_botLeft_le_two (by omega) f
            · rw [deg_bot_mid_iff f m (by omega) (by omega)]
              rintro ⟨h1, h2, h3⟩
              have hb3 : b = 3 := hb.trans (h3.symm.trans hf1e)
              have hb2t : b2 = true := hb2.mpr ⟨by omega, h1.trans hb.symm, ht.trans (h2.trans hb.symm)⟩
              rcases hacc.2 with hbad | hbad
              · rw [hbad] at hb2t; exact Bool.false_ne_true hb2t
              · exact hbad hb3
        · have hu : u = (1, ⟨m + 1, by omega⟩) := (absCol_eq_last_iff u).mp (by omega)
          rw [hu]
          exact deg_botRight_le_two (by omega) f

/-! ### Part 4: 20-state co-reachable automaton and closed form -/

/-- Number of length-`(m + 1)` rung sequences ending in state `st`. -/
def cnt (m : ℕ) (st : State) : ℕ :=
  ((Finset.univ : Finset (Fin (m + 1) → Fin 4 × Fin 4)).filter (fun r => runRungs m r = some st)).card

/-- The 20 co-reachable states of the automaton. -/
def coreach (i : Fin 20) : State :=
  match i.val with
  | 0  => (0, 0, false, true, true, false)
  | 1  => (0, 1, false, true, false, false)
  | 2  => (0, 2, false, false, false, false)
  | 3  => (0, 3, false, true, false, false)
  | 4  => (1, 0, false, true, false, false)
  | 5  => (1, 1, true, true, false, false)
  | 6  => (1, 1, true, true, false, true)
  | 7  => (1, 1, true, true, true, false)
  | 8  => (1, 1, true, true, true, true)
  | 9  => (1, 2, true, false, false, false)
  | 10 => (1, 3, true, true, false, false)
  | 11 => (2, 1, true, false, false, false)
  | 12 => (2, 2, true, false, false, false)
  | 13 => (2, 2, true, false, false, true)
  | 14 => (2, 2, true, false, true, true)
  | 15 => (2, 3, true, false, false, false)
  | 16 => (3, 0, false, true, false, false)
  | 17 => (3, 2, true, false, false, false)
  | 18 => (3, 3, true, true, false, false)
  | _  => (3, 3, true, true, true, false)

/-- The 23 reachable states (`coreach 0..19` plus the 3 dead-end states). -/
def reach (i : Fin 23) : State :=
  if h : i.val < 20 then coreach ⟨i.val, h⟩
  else match i.val - 20 with
  | 0 => (3, 1, true, true, false, false)
  | 1 => (3, 3, true, true, false, true)
  | _ => (3, 3, true, true, true, true)

def reachSet : Finset State := (Finset.univ : Finset (Fin 23)).image reach

lemma init_mem_reachSet (t1 : Fin 4) : initState t1 ∈ reachSet := by
  revert t1; decide

lemma step_mem_reachSet_fast (i : Fin 23) (nt nb : Fin 4) :
    (match stepState (reach i) nt nb with
    | none => true
    | some st' => decide (st' ∈ reachSet)) = true := by
  revert i nt nb; decide

lemma step_mem_reachSet (i : Fin 23) (nt nb : Fin 4) (st' : State)
    (h : stepState (reach i) nt nb = some st') : st' ∈ reachSet := by
  have hf := step_mem_reachSet_fast i nt nb
  rw [h] at hf
  exact of_decide_eq_true hf

lemma runRungs_mem_reachSet : ∀ (m : ℕ) (r : Fin (m + 1) → Fin 4 × Fin 4) (st : State),
    runRungs m r = some st → st ∈ reachSet := by
  intro m
  induction m with
  | zero =>
    intro r st h
    unfold runRungs at h
    split_ifs at h with h2
    simp only [Option.some.injEq] at h; rw [← h]; exact init_mem_reachSet _
  | succ m ih =>
    intro r st h
    unfold runRungs at h
    cases hp : runRungs m (Fin.init r) with
    | none => rw [hp] at h; simp at h
    | some pst =>
      rw [hp] at h
      have hmem := ih (Fin.init r) pst hp
      simp only [reachSet, mem_image, mem_univ, true_and] at hmem
      obtain ⟨i, rfl⟩ := hmem
      exact step_mem_reachSet i _ _ st h

lemma coreach_inj : Function.Injective coreach := by
  decide

lemma reach_acc_mem : ∀ i : Fin 23, isAcc (reach i) = true →
    reach i ∈ ({coreach 4, coreach 5, coreach 6, coreach 7, coreach 8, coreach 9, coreach 10} : Finset State) := by
  decide

lemma coreach_acc_true :
    isAcc (coreach 4) = true ∧ isAcc (coreach 5) = true ∧ isAcc (coreach 6) = true ∧
    isAcc (coreach 7) = true ∧ isAcc (coreach 8) = true ∧ isAcc (coreach 9) = true ∧
    isAcc (coreach 10) = true := by
  decide

lemma a_eq_sum_acc (m : ℕ) :
    a (m + 2) = cnt m (coreach 4) + cnt m (coreach 5) + cnt m (coreach 6) +
      cnt m (coreach 7) + cnt m (coreach 8) + cnt m (coreach 9) + cnt m (coreach 10) := by
  classical
  unfold a
  rw [Fintype.card_subtype]
  let accIdx : Finset (Fin 20) := {4, 5, 6, 7, 8, 9, 10}
  have hbij : ((Finset.univ : Finset (Fin 2 × Fin (m + 2) → Fin 4)).filter IsCounted).card =
      ((Finset.univ : Finset (Fin (m + 1) → Fin 4 × Fin 4)).filter
        (fun r => ∃ st, runRungs m r = some st ∧ isAcc st = true)).card := by
    refine Finset.card_bij (fun f _ => toRungs f) ?_ ?_ ?_
    · intro f hf
      simp only [mem_filter, mem_univ, true_and] at hf ⊢
      exact ((isCounted_iff_runRungs m f).mp hf).2.2
    · intro f₁ hf₁ f₂ hf₂ heq
      simp only [mem_filter, mem_univ, true_and] at hf₁ hf₂
      obtain ⟨h01, h31, _⟩ := (isCounted_iff_runRungs m f₁).mp hf₁
      obtain ⟨h02, h32, _⟩ := (isCounted_iff_runRungs m f₂).mp hf₂
      rw [← ofRungs_toRungs h01 h31, ← ofRungs_toRungs h02 h32, heq]
    · intro r hr
      simp only [mem_filter, mem_univ, true_and] at hr
      refine ⟨ofRungs r, ?_, toRungs_ofRungs r⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [isCounted_iff_runRungs, toRungs_ofRungs]
      exact ⟨by simp [ofRungs], by simp [ofRungs], hr⟩
  rw [hbij]
  have hpart : (Finset.univ : Finset (Fin (m + 1) → Fin 4 × Fin 4)).filter
      (fun r => ∃ st, runRungs m r = some st ∧ isAcc st = true) =
      accIdx.biUnion (fun i =>
        (Finset.univ : Finset (Fin (m + 1) → Fin 4 × Fin 4)).filter (fun r => runRungs m r = some (coreach i))) := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro ⟨st, hrun, hacc⟩
      have hmem := runRungs_mem_reachSet m r st hrun
      simp only [reachSet, mem_image, mem_univ, true_and] at hmem
      obtain ⟨k, rfl⟩ := hmem
      have ha := reach_acc_mem k hacc
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with h | h | h | h | h | h | h
      · exact ⟨4, by simp [accIdx], h ▸ hrun⟩
      · exact ⟨5, by simp [accIdx], h ▸ hrun⟩
      · exact ⟨6, by simp [accIdx], h ▸ hrun⟩
      · exact ⟨7, by simp [accIdx], h ▸ hrun⟩
      · exact ⟨8, by simp [accIdx], h ▸ hrun⟩
      · exact ⟨9, by simp [accIdx], h ▸ hrun⟩
      · exact ⟨10, by simp [accIdx], h ▸ hrun⟩
    · rintro ⟨i, hi, hrun⟩
      have ha : isAcc (coreach i) = true := by
        simp only [accIdx, mem_insert, mem_singleton] at hi
        obtain ⟨a4, a5, a6, a7, a8, a9, a10⟩ := coreach_acc_true
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      exact ⟨coreach i, hrun, ha⟩
  rw [hpart, Finset.card_biUnion]
  · simp only [accIdx, cnt]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
    ring
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    simp only [mem_filter, mem_univ, true_and] at hr₁ hr₂
    exact hij (coreach_inj (Option.some.inj (hr₁.symm.trans hr₂)))

/-- Predecessors of each of the 20 co-reachable states. -/
def preds (i : Fin 20) : Finset (Fin 20) :=
  match i.val with
  | 0  => {2}
  | 1  => {1, 2}
  | 2  => {2}
  | 3  => {2, 3}
  | 4  => {0, 4}
  | 5  => {0, 2, 12, 13, 14}
  | 6  => {1, 11}
  | 7  => {4, 9}
  | 8  => {5}
  | 9  => {2, 9, 12}
  | 10 => {0, 2, 3, 4, 5, 6, 9, 10, 12, 13, 14, 15, 18, 19}
  | 11 => {11, 12, 13}
  | 12 => ∅
  | 13 => {2}
  | 14 => {12}
  | 15 => {12, 13, 15}
  | 16 => {0, 16}
  | 17 => {2, 12, 17}
  | 18 => {0, 2, 12, 13, 14}
  | _  => {16, 17}

lemma reach_lt20 (k : Fin 23) (hk : k.val < 20) : reach k = coreach ⟨k.val, hk⟩ := by
  unfold reach; simp [hk]

def coreachIdx (st : State) : Option (Fin 20) :=
  (List.finRange 20).find? (fun i => decide (coreach i = st))

lemma coreachIdx_coreach (i : Fin 20) : coreachIdx (coreach i) = some i := by
  revert i; decide

lemma preds_spec_fwd_fast (k : Fin 23) (nt nb : Fin 4) :
    (match stepState (reach k) nt nb with
    | none => true
    | some st' =>
      match coreachIdx st' with
      | none => true
      | some i =>
        if hk : k.val < 20 then
          decide (⟨k.val, hk⟩ ∈ preds i ∧ nt = (coreach i).1 ∧ nb = (coreach i).2.1)
        else false) = true := by
  revert k nt nb; decide

lemma preds_spec_fwd (k : Fin 23) (i : Fin 20) (nt nb : Fin 4)
    (h : stepState (reach k) nt nb = some (coreach i)) :
    ∃ j ∈ preds i, reach k = coreach j ∧ nt = (coreach i).1 ∧ nb = (coreach i).2.1 := by
  have hf := preds_spec_fwd_fast k nt nb
  rw [h] at hf
  dsimp only at hf
  rw [coreachIdx_coreach i] at hf
  dsimp only at hf
  split_ifs at hf with hk
  obtain ⟨hmem, hnt, hnb⟩ := of_decide_eq_true hf
  exact ⟨⟨k.val, hk⟩, hmem, reach_lt20 k hk, hnt, hnb⟩

lemma preds_spec_bwd (i j : Fin 20) :
    j ∈ preds i → stepState (coreach j) (coreach i).1 (coreach i).2.1 = some (coreach i) := by
  revert i j; decide

lemma cnt_succ (m : ℕ) (i : Fin 20) :
    cnt (m + 1) (coreach i) = ∑ j ∈ preds i, cnt m (coreach j) := by
  unfold cnt
  let S := (preds i).biUnion (fun j =>
    ((Finset.univ : Finset (Fin (m + 1) → Fin 4 × Fin 4)).filter
      (fun r => runRungs m r = some (coreach j))).image
      (fun r => Fin.snoc (α := fun _ => Fin 4 × Fin 4) r ((coreach i).1, (coreach i).2.1)))
  have heq : (Finset.univ : Finset (Fin (m + 2) → Fin 4 × Fin 4)).filter
      (fun r => runRungs (m + 1) r = some (coreach i)) = S := by
    ext r
    simp only [S, mem_filter, mem_univ, true_and, mem_biUnion, mem_image]
    constructor
    · intro h
      unfold runRungs at h
      cases hp : runRungs m (Fin.init r) with
      | none => rw [hp] at h; simp at h
      | some pst =>
        rw [hp] at h
        have hmem := runRungs_mem_reachSet m (Fin.init r) pst hp
        simp only [reachSet, mem_image, mem_univ, true_and] at hmem
        obtain ⟨k, rfl⟩ := hmem
        obtain ⟨j, hj, hkj, hnt, hnb⟩ := preds_spec_fwd k i _ _ h
        refine ⟨j, hj, Fin.init r, by rw [hp, hkj], ?_⟩
        have hpair : ((coreach i).1, (coreach i).2.1) = r (Fin.last (m + 1)) :=
          Prod.ext hnt.symm hnb.symm
        rw [hpair, Fin.snoc_init_self]
    · rintro ⟨j, hj, u, hu, rfl⟩
      unfold runRungs
      simp only [Fin.init_snoc, Fin.snoc_last, hu]
      exact preds_spec_bwd i j hj
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro j _
    apply Finset.card_image_of_injective
    intro u₁ u₂ h
    have := congrArg Fin.init h
    simpa [Fin.init_snoc] using this
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    simp only [mem_image, mem_filter, mem_univ, true_and] at hr₁ hr₂
    obtain ⟨u₁, hu₁, rfl⟩ := hr₁
    obtain ⟨u₂, hu₂, hEq⟩ := hr₂
    have hu : u₁ = u₂ := by
      have := congrArg Fin.init hEq
      simpa [Fin.init_snoc] using this.symm
    subst hu
    exact hne (coreach_inj (Option.some.inj (hu₁.symm.trans hu₂)))

lemma cnt_zero_eq (i : Fin 20) :
    cnt 0 (coreach i) = if i = 2 ∨ i = 9 ∨ i = 12 ∨ i = 17 then 1 else 0 := by
  have h0 : ∀ st : State, cnt 0 st =
      ((Finset.univ : Finset (Fin 4 × Fin 4)).filter
        (fun p => p.2 = 2 ∧ initState p.1 = st)).card := by
    intro st
    unfold cnt
    refine Finset.card_bij (fun r _ => r 0) ?_ ?_ ?_
    · intro r hr
      simp only [mem_filter, mem_univ, true_and] at hr ⊢
      unfold runRungs at hr
      split_ifs at hr with h2
      exact ⟨h2, Option.some.inj hr⟩
    · intro r₁ _ r₂ _ h
      funext k; have hk : k = 0 := Fin.ext (by omega); subst hk; exact h
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      exact ⟨fun _ => p, by simp [runRungs, hp.1, hp.2], rfl⟩
  rw [h0]
  revert i
  decide

/-- Explicit count function for the 20 co-reachable states at step `m` (`n = m + 2`, `k = m + 1`). -/
def closedCnt (m : ℕ) (i : Fin 20) : ℕ :=
  let k := m + 1
  match m with
  | 0 => if i.val = 2 ∨ i.val = 9 ∨ i.val = 12 ∨ i.val = 17 then 1 else 0
  | 1 => match i.val with
    | 0 | 1 | 2 | 3 | 7 | 11 | 13 | 14 | 15 | 19 => 1
    | 5 | 18 => 2
    | 9 | 10 | 17 => 3
    | _ => 0
  | 2 => match i.val with
    | 0 | 2 | 4 | 13 | 16 => 1
    | 1 | 3 | 6 | 8 | 11 | 15 => 2
    | 7 | 19 => 3
    | 5 | 9 | 17 | 18 => 4
    | 10 => 17
    | _ => 0
  | 3 => match i.val with
    | 0 | 2 | 13 => 1
    | 4 | 16 => 2
    | 1 | 3 | 5 | 11 | 15 | 18 => 3
    | 6 | 8 => 4
    | 7 | 9 | 17 | 19 => 5
    | 10 => 42
    | _ => 0
  | _ + 4 => match i.val with
    | 0 | 2 | 13 => 1
    | 1 | 3 | 11 | 15 => k - 1
    | 4 | 16 => k - 2
    | 5 | 8 | 18 => 3
    | 6 => 2 * k - 4
    | 7 | 19 => 2 * k - 3
    | 9 | 17 => k + 1
    | 10 => 4 * k * k - 5 * k - 2
    | _ => 0

lemma closedCnt_step (m : ℕ) (i : Fin 20) :
    ∑ j ∈ preds i, closedCnt (m + 4) j = closedCnt (m + 5) i := by
  fin_cases i
  all_goals
    simp [preds, closedCnt]
    try omega
  · -- state 10: quadratic
    have hq12 : 5 * (m + 5) + 2 ≤ 4 * (m + 5) * (m + 5) := by nlinarith
    have hq1 : 5 * (m + 5) ≤ 4 * (m + 5) * (m + 5) := by omega
    have hq2 : 2 ≤ 4 * (m + 5) * (m + 5) - 5 * (m + 5) := by omega
    have hq34 : 5 * (m + 6) + 2 ≤ 4 * (m + 6) * (m + 6) := by nlinarith
    have hq3 : 5 * (m + 6) ≤ 4 * (m + 6) * (m + 6) := by omega
    have hq4 : 2 ≤ 4 * (m + 6) * (m + 6) - 5 * (m + 6) := by omega
    have hq5 : 4 ≤ 2 * (m + 5) := by omega
    have hq6 : 3 ≤ 2 * (m + 5) := by omega
    have hq7 : 2 ≤ m + 5 := by omega
    have hq8 : 1 ≤ m + 5 := by omega
    have h4 : m + 4 + 1 = m + 5 := by omega
    have h5 : m + 5 + 1 = m + 6 := by omega
    simp only [h4, h5]
    zify [hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8]
    ring

lemma cnt_eq_closedCnt (m : ℕ) : ∀ i : Fin 20, cnt m (coreach i) = closedCnt m i := by
  induction m with
  | zero =>
    intro i; rw [cnt_zero_eq i]; fin_cases i <;> decide
  | succ m ih =>
    intro i
    rw [cnt_succ]
    have hsum : ∑ j ∈ preds i, cnt m (coreach j) = ∑ j ∈ preds i, closedCnt m j :=
      Finset.sum_congr rfl (fun j _ => ih j)
    rw [hsum]
    rcases m with _ | _ | _ | _ | m
    · fin_cases i <;> decide
    · fin_cases i <;> decide
    · fin_cases i <;> decide
    · fin_cases i <;> decide
    · exact closedCnt_step m i

-- Control lemmas matching OEIS A165392 data: 1, 9, 33, 65, 101, 146, 199, 260
lemma a_two : a 2 = 1 := by rw [a_eq_sum_acc 0]; simp only [cnt_eq_closedCnt]; decide
lemma a_three : a 3 = 9 := by rw [a_eq_sum_acc 1]; simp only [cnt_eq_closedCnt]; decide
lemma a_four : a 4 = 33 := by rw [a_eq_sum_acc 2]; simp only [cnt_eq_closedCnt]; decide
lemma a_five : a 5 = 65 := by rw [a_eq_sum_acc 3]; simp only [cnt_eq_closedCnt]; decide
lemma a_six : a 6 = 101 := by rw [a_eq_sum_acc 4]; simp only [cnt_eq_closedCnt]; decide
lemma a_seven : a 7 = 146 := by rw [a_eq_sum_acc 5]; simp only [cnt_eq_closedCnt]; decide
lemma a_eight : a 8 = 199 := by rw [a_eq_sum_acc 6]; simp only [cnt_eq_closedCnt]; decide
lemma a_nine : a 9 = 260 := by rw [a_eq_sum_acc 7]; simp only [cnt_eq_closedCnt]; decide

lemma a_closed_form (n : ℕ) (hn : 5 < n) :
    (a n : ℤ) = 4 * (n : ℤ) ^ 2 - 7 * (n : ℤ) - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  rw [show m + 6 = (m + 4) + 2 by omega, a_eq_sum_acc (m + 4)]
  simp only [cnt_eq_closedCnt]
  have e4 : closedCnt (m + 4) 4 = m + 3 := by change m + 4 + 1 - 2 = m + 3; omega
  have e5 : closedCnt (m + 4) 5 = 3 := rfl
  have e6 : closedCnt (m + 4) 6 = 2 * m + 6 := by change 2 * (m + 4 + 1) - 4 = 2 * m + 6; omega
  have e7 : closedCnt (m + 4) 7 = 2 * m + 7 := by change 2 * (m + 4 + 1) - 3 = 2 * m + 7; omega
  have e8 : closedCnt (m + 4) 8 = 3 := rfl
  have e9 : closedCnt (m + 4) 9 = m + 6 := by change m + 4 + 1 + 1 = m + 6; omega
  have e10 : closedCnt (m + 4) 10 = 4 * m * m + 35 * m + 73 := by
    change 4 * (m + 4 + 1) * (m + 4 + 1) - 5 * (m + 4 + 1) - 2 = 4 * m * m + 35 * m + 73
    have hq : 5 * (m + 4 + 1) + 2 ≤ 4 * (m + 4 + 1) * (m + 4 + 1) := by nlinarith
    have hq1 : 5 * (m + 4 + 1) ≤ 4 * (m + 4 + 1) * (m + 4 + 1) := by omega
    have hq2 : 2 ≤ 4 * (m + 4 + 1) * (m + 4 + 1) - 5 * (m + 4 + 1) := by omega
    zify [hq1, hq2]; ring
  rw [e4, e5, e6, e7, e8, e9, e10]
  push_cast
  ring

lemma a_recurrence (n : ℕ) (hn : 9 ≤ n) :
    (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
  have h0 := a_closed_form n (by omega)
  have h1 := a_closed_form (n - 1) (by omega)
  have h2 := a_closed_form (n - 2) (by omega)
  have h3 := a_closed_form (n - 3) (by omega)
  have c1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have c2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  have c3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
  rw [h0, h1, h2, h3, c1, c2, c3]
  ring

lemma a_gf :
    PowerSeries.mk (fun n => if n < 2 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 3 =
      X ^ 2 * (1 + 6 * X + 9 * X ^ 2 - 8 * X ^ 3 - 4 * X ^ 4 + 5 * X ^ 5 - X ^ 6) := by
  set f : PowerSeries ℚ := PowerSeries.mk (fun n => if n < 2 then (0 : ℚ) else (a n : ℚ))
  have hf_coeff : ∀ k, PowerSeries.coeff k f = if k < 2 then (0 : ℚ) else (a k : ℚ) := fun k =>
    PowerSeries.coeff_mk k _
  have hX1 : ∀ (g : PowerSeries ℚ) (m : ℕ),
      PowerSeries.coeff m (X * g) = if m = 0 then 0 else PowerSeries.coeff (m - 1) g := by
    intro g m; cases m with
    | zero => simp [PowerSeries.coeff_zero_X_mul]
    | succ m => simp [PowerSeries.coeff_succ_X_mul]
  have hC : ∀ (c : ℚ) (g : PowerSeries ℚ) (m : ℕ),
      PowerSeries.coeff m (C c * g) = c * PowerSeries.coeff m g := fun c g m =>
    PowerSeries.coeff_C_mul m g c
  have hlhs_eq : f * (1 - X) ^ 3 =
      f - C 3 * (X * f) + C 3 * (X * (X * f)) - X * (X * (X * f)) := by
    simp only [map_ofNat]; ring
  have hrhs_eq : (X : PowerSeries ℚ) ^ 2 *
      (1 + 6 * X + 9 * X ^ 2 - 8 * X ^ 3 - 4 * X ^ 4 + 5 * X ^ 5 - X ^ 6) =
      X ^ 2 + C 6 * X ^ 3 + C 9 * X ^ 4 - C 8 * X ^ 5 - C 4 * X ^ 6 + C 5 * X ^ 7 - X ^ 8 := by
    simp only [map_ofNat]; ring
  rw [hlhs_eq, hrhs_eq]
  ext k
  simp only [map_sub, map_add, hC, hX1, PowerSeries.coeff_X_pow]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · simp [hf_coeff]
  · simp [hf_coeff]
  · simp [hf_coeff, a_two]
  · simp [hf_coeff, a_two, a_three]; norm_num
  · simp [hf_coeff, a_two, a_three, a_four]; norm_num
  · simp [hf_coeff, a_two, a_three, a_four, a_five]; norm_num
  · simp [hf_coeff, a_three, a_four, a_five, a_six]; norm_num
  · simp [hf_coeff, a_four, a_five, a_six, a_seven]; norm_num
  · simp [hf_coeff, a_five, a_six, a_seven, a_eight]; norm_num
  · have h9 : k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = k + 9 := by omega
    have hrec : (a (k + 9) : ℚ) = 3 * a (k + 8) - 3 * a (k + 7) + a (k + 6) := by
      have := a_recurrence (k + 9) (by omega)
      simp only [show k + 9 - 1 = k + 8 by omega, show k + 9 - 2 = k + 7 by omega,
        show k + 9 - 3 = k + 6 by omega] at this
      exact_mod_cast this
    simp only [h9, show k + 9 - 1 = k + 8 by omega, show k + 8 - 1 = k + 7 by omega,
      show k + 7 - 1 = k + 6 by omega]
    simp only [hf_coeff, show ¬(k + 9 < 2) by omega, show ¬(k + 8 < 2) by omega,
      show ¬(k + 7 < 2) by omega, show ¬(k + 6 < 2) by omega,
      show k + 9 ≠ 0 by omega, show k + 8 ≠ 0 by omega, show k + 7 ≠ 0 by omega,
      show k + 9 ≠ 2 by omega, show k + 9 ≠ 3 by omega, show k + 9 ≠ 4 by omega,
      show k + 9 ≠ 5 by omega, show k + 9 ≠ 6 by omega, show k + 9 ≠ 7 by omega,
      show k + 9 ≠ 8 by omega, ↓reduceIte]
    linarith

end OMA.P_oeis_a165392

theorem OMA.solution : type_of% @OMA.S_oeis_a165392.main :=
  ⟨OMA.P_oeis_a165392.a_recurrence, OMA.P_oeis_a165392.a_gf, OMA.P_oeis_a165392.a_closed_form⟩
