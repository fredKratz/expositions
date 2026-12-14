import OMAStatements.S_arxiv_2107_14212

/-!
Proof of the lefttosolve statement arxiv-2107.14212: Conjecture 1.5 of Maria Gillespie and
Kyle Salois, *Inequality of a class of near-ribbon skew Schur Q-functions* (arXiv:2107.14212).

Route: a frayed shape is a translate of a word shape (section G); three families of m = 3
coefficients of a word shape, read modulo 16, give the truth values of s a = s (L + 1 - a)
and s a = s (L - a) (section Q); these determine the word up to complement (section F);
the antipode acts as the complement.
-/

open OMA.S_arxiv_2107_14212

namespace Proof2107


/-- The type of main. -/
def MainStmt : Prop :=
  ∀ D E : Finset Cell, frayed D → frayed E →
    (∀ (m : ℕ) (w : Fin m → ℕ), qCoefficient D m w = qCoefficient E m w) →
    sameShape D E ∨ sameShape D (antipode E)

/-! ## Section S. Shared definitions (frozen) -/

/-- One step of the path: true is a step right, false is a step up. -/
def stepCell (b : Bool) : Cell := if b then (0, 1) else (-1, 0)

/-- The path cells q 0, q 1, ... of the word with letters s 1, s 2, ... -/
def pathCell (s : ℕ → Bool) : ℕ → Cell
  | 0 => (0, 1)
  | j + 1 => pathCell s j + stepCell (s (j + 1))

/-- The word shape with letters s 1 .. s L: the cells (0,0), (1,1) and the path q 0 .. q L. -/
def wordShape (s : ℕ → Bool) (L : ℕ) : Finset Cell :=
  insert (0, 0) (insert (1, 1) ((Finset.range (L + 1)).image (pathCell s)))

/-- Translation by v. -/
def cellShift (v : Cell) (D : Finset Cell) : Finset Cell :=
  D.image (fun x => (x.1 + v.1, x.2 + v.2))

/-- Edge adjacency of cells. -/
def cellAdj (u v : Cell) : Prop :=
  (u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1

/-- Every split of X into two nonempty parts is crossed by an edge. -/
def cutConnected (X : Finset Cell) : Prop :=
  ∀ P : Cell → Prop, ∀ x ∈ X, ∀ y ∈ X, P x → ¬ P y →
    ∃ u ∈ X, ∃ v ∈ X, cellAdj u v ∧ P u ∧ ¬ P v

/-- X contains the whole box spanned by any two of its cells. -/
def boxClosed (X : Finset Cell) : Prop :=
  ∀ u ∈ X, ∀ u' ∈ X, ∀ z : Cell,
    u.1 ≤ z.1 → z.1 ≤ u'.1 → u.2 ≤ z.2 → z.2 ≤ u'.2 → z ∈ X

/-- X contains no 2 by 2 square (the third clause of ribbon). -/
def noSquare (X : Finset Cell) : Prop :=
  ¬ ∃ r c : ℤ, (r, c) ∈ X ∧ (r + 1, c) ∈ X ∧ (r, c + 1) ∈ X ∧ (r + 1, c + 1) ∈ X

/-! ## Section W (owner C). Basic facts on word shapes -/

theorem pathCell_zero (s : ℕ → Bool) : pathCell s 0 = (0, 1) := rfl

theorem pathCell_succ (s : ℕ → Bool) (j : ℕ) :
    pathCell s (j + 1) = pathCell s j + stepCell (s (j + 1)) := rfl

/-- One step of the path in coordinates: right (letter true) or up (letter false). -/
theorem C_pathCell_step (s : ℕ → Bool) (j : ℕ) :
    ((pathCell s (j + 1)).1 = (pathCell s j).1 ∧
        (pathCell s (j + 1)).2 = (pathCell s j).2 + 1 ∧ s (j + 1) = true) ∨
      ((pathCell s (j + 1)).1 = (pathCell s j).1 - 1 ∧
        (pathCell s (j + 1)).2 = (pathCell s j).2 ∧ s (j + 1) = false) := by
  rw [pathCell_succ]
  cases s (j + 1)
  · right
    refine ⟨?_, ?_, rfl⟩
    · show (pathCell s j).1 + (-1 : ℤ) = (pathCell s j).1 - 1
      omega
    · show (pathCell s j).2 + (0 : ℤ) = (pathCell s j).2
      omega
  · left
    refine ⟨?_, ?_, rfl⟩
    · show (pathCell s j).1 + (0 : ℤ) = (pathCell s j).1
      omega
    · show (pathCell s j).2 + (1 : ℤ) = (pathCell s j).2 + 1
      rfl

/-- INTERFACE. The diagonal index (column minus row) of the path cell q j is j + 1. -/
theorem pathCell_diag (s : ℕ → Bool) (j : ℕ) :
    (pathCell s j).2 - (pathCell s j).1 = (j : ℤ) + 1 := by
  induction j with
  | zero =>
    show ((0, 1) : Cell).2 - ((0, 1) : Cell).1 = ((0 : ℕ) : ℤ) + 1
    simp
  | succ n ih =>
    rcases C_pathCell_step s n with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · rw [h1, h2]
      omega
    · rw [h1, h2]
      omega

/-- Along the path, rows weakly decrease and columns weakly increase. -/
theorem pathCell_mono (s : ℕ → Bool) {i j : ℕ} (h : i ≤ j) :
    (pathCell s j).1 ≤ (pathCell s i).1 ∧ (pathCell s i).2 ≤ (pathCell s j).2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact ⟨le_refl _, le_refl _⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have e : i + (k + 1) = (i + k) + 1 := by omega
    rw [e]
    rcases C_pathCell_step s (i + k) with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · rw [h1, h2]
      exact ⟨ih1, by omega⟩
    · rw [h1, h2]
      exact ⟨by omega, ih2⟩

theorem pathCell_injective (s : ℕ → Bool) : Function.Injective (pathCell s) := by
  intro i j hij
  have h1 := pathCell_diag s i
  have h2 := pathCell_diag s j
  rw [hij] at h1
  omega

theorem mem_wordShape (s : ℕ → Bool) (L : ℕ) (z : Cell) :
    z ∈ wordShape s L ↔ z = (0, 0) ∨ z = (1, 1) ∨ ∃ j, j ≤ L ∧ pathCell s j = z := by
  unfold wordShape
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (h | h | ⟨j, hj, hjz⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hj' := Finset.mem_range.mp hj
      exact Or.inr (Or.inr ⟨j, by omega, hjz⟩)
  · rintro (h | h | ⟨j, hj, hjz⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨j, Finset.mem_range.mpr (by omega), hjz⟩)

theorem pathCell_mem_wordShape (s : ℕ → Bool) (L : ℕ) : pathCell s L ∈ wordShape s L := by
  rw [mem_wordShape]
  exact Or.inr (Or.inr ⟨L, le_refl L, rfl⟩)

theorem wordShape_succ (s : ℕ → Bool) (L : ℕ) :
    wordShape s (L + 1) = insert (pathCell s (L + 1)) (wordShape s L) := by
  ext z
  rw [Finset.mem_insert, mem_wordShape, mem_wordShape]
  constructor
  · rintro (h | h | ⟨j, hj, hjz⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · rcases Nat.lt_or_ge j (L + 1) with hjl | hjl
      · exact Or.inr (Or.inr (Or.inr ⟨j, by omega, hjz⟩))
      · have hjL : j = L + 1 := by omega
        subst hjL
        exact Or.inl hjz.symm
  · rintro (h | h | h | ⟨j, hj, hjz⟩)
    · exact Or.inr (Or.inr ⟨L + 1, le_refl _, h.symm⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨j, by omega, hjz⟩)

/-- The last path cell is weakly north-east of every cell of the word shape. -/
theorem wordShape_NE (s : ℕ → Bool) (L : ℕ) :
    ∀ y ∈ wordShape s L, (pathCell s L).1 ≤ y.1 ∧ y.2 ≤ (pathCell s L).2 := by
  intro y hy
  have h01 : (pathCell s L).1 ≤ 0 := (pathCell_mono s (Nat.zero_le L)).1
  have h02 : 1 ≤ (pathCell s L).2 := (pathCell_mono s (Nat.zero_le L)).2
  rw [mem_wordShape] at hy
  rcases hy with rfl | rfl | ⟨j, hj, rfl⟩
  · show (pathCell s L).1 ≤ 0 ∧ 0 ≤ (pathCell s L).2
    exact ⟨h01, by omega⟩
  · show (pathCell s L).1 ≤ 1 ∧ 1 ≤ (pathCell s L).2
    exact ⟨by omega, h02⟩
  · exact pathCell_mono s hj

/-- Every cell of the word shape has diagonal index at most L + 1. -/
theorem C_diag_le (s : ℕ → Bool) (L : ℕ) (y : Cell) (hy : y ∈ wordShape s L) :
    y.2 - y.1 ≤ (L : ℤ) + 1 := by
  rw [mem_wordShape] at hy
  rcases hy with rfl | rfl | ⟨j, hj, rfl⟩
  · show (0 : ℤ) - 0 ≤ (L : ℤ) + 1
    omega
  · show (1 : ℤ) - 1 ≤ (L : ℤ) + 1
    omega
  · rw [pathCell_diag]
    omega

theorem pathCell_succ_not_mem (s : ℕ → Bool) (L : ℕ) :
    pathCell s (L + 1) ∉ wordShape s L := by
  intro h
  have h1 := C_diag_le s L _ h
  rw [pathCell_diag] at h1
  omega

/-- INTERFACE. -/
theorem card_wordShape (s : ℕ → Bool) (L : ℕ) : (wordShape s L).card = L + 3 := by
  have himg : ∀ z ∈ (Finset.range (L + 1)).image (pathCell s), 1 ≤ z.2 - z.1 := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨j, -, rfl⟩ := hz
    rw [pathCell_diag]
    omega
  have h11 : ((1, 1) : Cell) ∉ (Finset.range (L + 1)).image (pathCell s) := by
    intro h
    have h' := himg _ h
    have e : ((1, 1) : Cell).2 - ((1, 1) : Cell).1 = 0 := by norm_num
    omega
  have h00 : ((0, 0) : Cell) ∉
      (insert ((1, 1) : Cell) ((Finset.range (L + 1)).image (pathCell s)) : Finset Cell) := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · have e := congrArg Prod.fst h
      norm_num at e
    · have h' := himg _ h
      have e : ((0, 0) : Cell).2 - ((0, 0) : Cell).1 = 0 := by norm_num
      omega
  have c1 : ((Finset.range (L + 1)).image (pathCell s)).card = L + 1 := by
    rw [Finset.card_image_of_injective _ (pathCell_injective s), Finset.card_range]
  have c2 : (insert ((1, 1) : Cell) ((Finset.range (L + 1)).image (pathCell s))).card =
      ((Finset.range (L + 1)).image (pathCell s)).card + 1 := by
    exact Finset.card_insert_of_notMem h11
  have c3 : (wordShape s L).card =
      (insert ((1, 1) : Cell) ((Finset.range (L + 1)).image (pathCell s))).card + 1 := by
    unfold wordShape
    exact Finset.card_insert_of_notMem h00
  omega

/-! ## Section P (owner C). A box-closed, square-free, connected set is a lattice path -/

/-- Two edge-adjacent cells differ by a unit step. -/
theorem C_adj_cases {u v : Cell} (h : cellAdj u v) :
    (v.1 = u.1 ∧ v.2 = u.2 + 1) ∨ (v.1 = u.1 ∧ v.2 = u.2 - 1) ∨
      (v.1 = u.1 + 1 ∧ v.2 = u.2) ∨ (v.1 = u.1 - 1 ∧ v.2 = u.2) := by
  unfold cellAdj at h
  have ha := Int.natAbs_eq (u.1 - v.1)
  have hc := Int.natAbs_eq (u.2 - v.2)
  omega

/-- A box-closed square-free set has at most one cell on each diagonal. -/
theorem C_diag_inj {R : Finset Cell} (hbox : boxClosed R) (hsq : noSquare R) {z z' : Cell}
    (hz : z ∈ R) (hz' : z' ∈ R) (h : z.2 - z.1 = z'.2 - z'.1) : z = z' := by
  unfold boxClosed at hbox
  unfold noSquare at hsq
  have key : ∀ x ∈ R, ∀ y ∈ R, x.2 - x.1 = y.2 - y.1 → x.1 < y.1 → False := by
    intro x hx y hy hd hlt
    have m1 : (x.1 + 1, x.2) ∈ R := hbox x hx y hy (x.1 + 1, x.2)
      (by show x.1 ≤ x.1 + 1; omega) (by show x.1 + 1 ≤ y.1; omega)
      (by show x.2 ≤ x.2; omega) (by show x.2 ≤ y.2; omega)
    have m2 : (x.1, x.2 + 1) ∈ R := hbox x hx y hy (x.1, x.2 + 1)
      (by show x.1 ≤ x.1; omega) (by show x.1 ≤ y.1; omega)
      (by show x.2 ≤ x.2 + 1; omega) (by show x.2 + 1 ≤ y.2; omega)
    have m3 : (x.1 + 1, x.2 + 1) ∈ R := hbox x hx y hy (x.1 + 1, x.2 + 1)
      (by show x.1 ≤ x.1 + 1; omega) (by show x.1 + 1 ≤ y.1; omega)
      (by show x.2 ≤ x.2 + 1; omega) (by show x.2 + 1 ≤ y.2; omega)
    exact hsq ⟨x.1, x.2, hx, m1, m2, m3⟩
  rcases lt_trichotomy z.1 z'.1 with hlt | heq | hgt
  · exact (key z hz z' hz' h hlt).elim
  · exact Prod.ext heq (by omega)
  · exact (key z' hz' z hz h.symm hgt).elim

/-- INTERFACE. If every cell is weakly north-east of b and b is a cell, the set is the
path from b with right and up steps. -/
theorem path_of_boxClosed {R : Finset Cell} {b : Cell} (hb : b ∈ R)
    (hq : ∀ z ∈ R, z.1 ≤ b.1 ∧ b.2 ≤ z.2) (hbox : boxClosed R) (hsq : noSquare R)
    (hcut : cutConnected R) :
    ∃ (s : ℕ → Bool) (L : ℕ),
      R = cellShift (b.1, b.2 - 1) ((Finset.range (L + 1)).image (pathCell s)) := by
  unfold cutConnected at hcut
  have hge : ∀ x ∈ R, b.2 - b.1 ≤ x.2 - x.1 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hq x hx
    omega
  obtain ⟨zm, hzm, hmax⟩ : ∃ zm ∈ R, ∀ x ∈ R, x.2 - x.1 ≤ zm.2 - zm.1 :=
    Finset.exists_max_image R (fun z : Cell => z.2 - z.1) ⟨b, hb⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = zm.2 - zm.1 - (b.2 - b.1) :=
    ⟨(zm.2 - zm.1 - (b.2 - b.1)).toNat,
      Int.toNat_of_nonneg (by have := hge zm hzm; omega)⟩
  -- every diagonal value from that of b up to the maximum is attained
  have hatt : ∀ k : ℕ, k ≤ N → ∃ w ∈ R, w.2 - w.1 = b.2 - b.1 + k := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · exact ⟨b, hb, by omega⟩
    · obtain ⟨u, hu, v, hv, huv, hPu, hPv⟩ :=
        hcut (fun w => w.2 - w.1 < b.2 - b.1 + k) b hb zm hzm
          (by show b.2 - b.1 < b.2 - b.1 + (k : ℤ); omega)
          (by show ¬ (zm.2 - zm.1 < b.2 - b.1 + (k : ℤ)); omega)
      have hPu' : u.2 - u.1 < b.2 - b.1 + k := hPu
      have hPv' : ¬ (v.2 - v.1 < b.2 - b.1 + k) := hPv
      refine ⟨v, hv, ?_⟩
      rcases C_adj_cases huv with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
  have hex : ∀ k : ℕ, ∃ w : Cell, k ≤ N → w ∈ R ∧ w.2 - w.1 = b.2 - b.1 + k := by
    intro k
    by_cases hk : k ≤ N
    · obtain ⟨w, hw, hwd⟩ := hatt k hk
      exact ⟨w, fun _ => ⟨hw, hwd⟩⟩
    · exact ⟨b, fun h => absurd h hk⟩
  choose z hz using hex
  -- consecutive cells of the path differ by a step right or a step up
  have hstep : ∀ k : ℕ, k + 1 ≤ N →
      ((z (k + 1)).1 = (z k).1 ∧ (z (k + 1)).2 = (z k).2 + 1) ∨
        ((z (k + 1)).1 = (z k).1 - 1 ∧ (z (k + 1)).2 = (z k).2) := by
    intro k hk
    obtain ⟨hzk, hdk⟩ := hz k (by omega)
    obtain ⟨hzk1, hdk1⟩ := hz (k + 1) hk
    obtain ⟨u, hu, v, hv, huv, hPu, hPv⟩ :=
      hcut (fun w => w.2 - w.1 ≤ b.2 - b.1 + k) (z k) hzk (z (k + 1)) hzk1
        (by show (z k).2 - (z k).1 ≤ b.2 - b.1 + (k : ℤ); omega)
        (by show ¬ ((z (k + 1)).2 - (z (k + 1)).1 ≤ b.2 - b.1 + (k : ℤ)); omega)
    have hPu' : u.2 - u.1 ≤ b.2 - b.1 + k := hPu
    have hPv' : ¬ (v.2 - v.1 ≤ b.2 - b.1 + k) := hPv
    have hud1 : u.2 - u.1 = b.2 - b.1 + k := by
      rcases C_adj_cases huv with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
    have hud2 : v.2 - v.1 = b.2 - b.1 + k + 1 := by
      rcases C_adj_cases huv with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
    have hu_eq : u = z k := C_diag_inj hbox hsq hu hzk (by omega)
    have hv_eq : v = z (k + 1) := C_diag_inj hbox hsq hv hzk1 (by omega)
    rw [hu_eq, hv_eq] at huv
    rcases C_adj_cases huv with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨e1, e2⟩
    · exfalso
      omega
    · exfalso
      omega
    · exact Or.inr ⟨e1, e2⟩
  -- read off the word: letter k is true when the step into the cell z k goes right
  obtain ⟨s, hs⟩ : ∃ s : ℕ → Bool, ∀ k, (s k = true ↔ (z k).2 = (z (k - 1)).2 + 1) :=
    ⟨fun k => decide ((z k).2 = (z (k - 1)).2 + 1), fun k => by simp⟩
  have hpath : ∀ j : ℕ, j ≤ N →
      (pathCell s j).1 + b.1 = (z j).1 ∧ (pathCell s j).2 + (b.2 - 1) = (z j).2 := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨hz0, hd0⟩ := hz 0 (Nat.zero_le N)
      obtain ⟨q1, q2⟩ := hq (z 0) hz0
      have hb0 : z 0 = b := Prod.ext (by omega) (by omega)
      rw [hb0]
      show (0 : ℤ) + b.1 = b.1 ∧ (1 : ℤ) + (b.2 - 1) = b.2
      constructor <;> ring
    | succ j ih =>
      intro hj
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have e : j + 1 - 1 = j := by omega
      rcases C_pathCell_step s j with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
      · have hk : (z (j + 1)).2 = (z j).2 + 1 := by
          have h' := (hs (j + 1)).mp a3
          rw [e] at h'
          exact h'
        rcases hstep j hj with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> constructor <;> omega
      · have hk : (z (j + 1)).2 ≠ (z j).2 + 1 := by
          intro h
          have h' : s (j + 1) = true := (hs (j + 1)).mpr (by rw [e]; exact h)
          rw [a3] at h'
          exact absurd h' (by decide)
        rcases hstep j hj with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> constructor <;> omega
  refine ⟨s, N, ?_⟩
  ext w
  unfold cellShift
  rw [Finset.mem_image]
  constructor
  · intro hw
    have hw1 := hge w hw
    have hw2 := hmax w hw
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = w.2 - w.1 - (b.2 - b.1) :=
      ⟨(w.2 - w.1 - (b.2 - b.1)).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hkN : k ≤ N := by omega
    obtain ⟨hzk, hdk⟩ := hz k hkN
    have hwz : w = z k := C_diag_inj hbox hsq hw hzk (by omega)
    obtain ⟨p1, p2⟩ := hpath k hkN
    refine ⟨pathCell s k,
      Finset.mem_image_of_mem (pathCell s) (Finset.mem_range.mpr (by omega)), ?_⟩
    rw [hwz]
    exact Prod.ext p1 p2
  · rintro ⟨y, hy, rfl⟩
    rw [Finset.mem_image] at hy
    obtain ⟨k, hk, rfl⟩ := hy
    have hkN : k ≤ N := by
      have := Finset.mem_range.mp hk
      omega
    obtain ⟨p1, p2⟩ := hpath k hkN
    have hzk := (hz k hkN).1
    have hmem : ∀ x : Cell, x.1 = (z k).1 → x.2 = (z k).2 → x ∈ R := by
      intro x h1 h2
      rw [show x = z k from Prod.ext h1 h2]
      exact hzk
    apply hmem
    · exact p1
    · exact p2

/-! ## Section G (owner A). Geometry: a frayed shape is a translate of a word shape -/

theorem A_nat_of_nonneg {a : ℤ} (h : 0 ≤ a) : ∃ n : ℕ, a = (n : ℤ) := by
  first
  | exact Int.eq_ofNat_of_zero_le h
  | exact ⟨a.toNat, (Int.toNat_of_nonneg h).symm⟩
  | exact ⟨a.toNat, by omega⟩

theorem A_pair_ne {a b c d : ℤ} (h : a ≠ c) : ((a, b) : Cell) ≠ (c, d) := by
  intro h'
  exact h (congrArg Prod.fst h')

theorem A_pair_ne' {a b c d : ℤ} (h : b ≠ d) : ((a, b) : Cell) ≠ (c, d) := by
  intro h'
  exact h (congrArg Prod.snd h')

theorem A_eq_pair {z : Cell} {a b : ℤ} : z = (a, b) ↔ z.1 = a ∧ z.2 = b := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    exact Prod.ext h1 h2

theorem A_getD_nil (n : ℕ) : ([] : List ℕ).getD n 0 = 0 := by
  first
  | rfl
  | simp

theorem A_getD_cons_zero (a : ℕ) (t : List ℕ) : (a :: t).getD 0 0 = a := by
  first
  | rfl
  | simp

theorem A_getD_cons_succ (a : ℕ) (t : List ℕ) (n : ℕ) :
    (a :: t).getD (n + 1) 0 = t.getD n 0 := by
  first
  | rfl
  | simp

theorem A_getD_eq_zero_aux : ∀ (l : List ℕ) (i : ℕ), l.length ≤ i → l.getD i 0 = 0 := by
  intro l
  induction l with
  | nil =>
    intro i _
    exact A_getD_nil i
  | cons a t ih =>
    intro i hi
    have hl : (a :: t).length = t.length + 1 := rfl
    cases i with
    | zero => omega
    | succ n =>
      have e := A_getD_cons_succ a t n
      have e2 := ih n (by omega)
      omega

theorem A_getD_mem_aux : ∀ (l : List ℕ) (i : ℕ), i < l.length → l.getD i 0 ∈ l := by
  intro l
  induction l with
  | nil =>
    intro i hi
    have hl : ([] : List ℕ).length = 0 := rfl
    omega
  | cons a t ih =>
    intro i hi
    have hl : (a :: t).length = t.length + 1 := rfl
    cases i with
    | zero =>
      rw [A_getD_cons_zero]
      exact List.mem_cons.mpr (Or.inl rfl)
    | succ n =>
      rw [A_getD_cons_succ]
      exact List.mem_cons.mpr (Or.inr (ih n (by omega)))

theorem A_getD_mem {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.getD i 0 ∈ l :=
  A_getD_mem_aux l i hi

theorem A_partitionRows_cons {b : Bool} {a : ℕ} {t : List ℕ} (h : partitionRows b (a :: t)) :
    partitionRows b t ∧ ∀ n ∈ t, (if b then n < a else n ≤ a) := by
  unfold partitionRows at h ⊢
  obtain ⟨h1, h2⟩ := h
  rw [List.pairwise_cons] at h2
  exact ⟨⟨fun n hn => h1 n (List.mem_cons.mpr (Or.inr hn)), h2.2⟩, h2.1⟩

theorem mem_diagram_true (l : List ℕ) (z : Cell) :
    z ∈ diagram true l ↔
      ∃ i : ℕ, z.1 = (i : ℤ) ∧ i < l.length ∧ (i : ℤ) ≤ z.2 ∧
        z.2 < (i : ℤ) + (l.getD i 0 : ℤ) := by
  unfold diagram
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    refine ⟨i, rfl, hi, ?_, ?_⟩
    · simp
    · simpa using hj
  · rintro ⟨i, h1, hi, h2, h3⟩
    obtain ⟨j, hj⟩ := A_nat_of_nonneg (sub_nonneg.mpr h2)
    exact ⟨i, hi, j, by omega, Prod.ext (by simp <;> omega) (by simp <;> omega)⟩

theorem mem_diagram_false (l : List ℕ) (z : Cell) :
    z ∈ diagram false l ↔
      ∃ i : ℕ, z.1 = (i : ℤ) ∧ i < l.length ∧ 0 ≤ z.2 ∧ z.2 < (l.getD i 0 : ℤ) := by
  unfold diagram
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    refine ⟨i, rfl, hi, ?_, ?_⟩
    · simp
    · simpa using hj
  · rintro ⟨i, h1, hi, h2, h3⟩
    obtain ⟨j, hj⟩ := A_nat_of_nonneg h2
    exact ⟨i, hi, j, by omega, Prod.ext (by simp <;> omega) (by simp <;> omega)⟩

theorem mem_sdiff_diagram_true (lam mu : List ℕ) (z : Cell) :
    z ∈ diagram true lam \ diagram true mu ↔
      ∃ i : ℕ, z.1 = (i : ℤ) ∧ i < lam.length ∧ (i : ℤ) + (mu.getD i 0 : ℤ) ≤ z.2 ∧
        z.2 < (i : ℤ) + (lam.getD i 0 : ℤ) := by
  rw [Finset.mem_sdiff, mem_diagram_true, mem_diagram_true]
  constructor
  · rintro ⟨⟨i, h1, hi, h2, h3⟩, hn⟩
    refine ⟨i, h1, hi, ?_, h3⟩
    by_contra hlt
    apply hn
    have hmu : i < mu.length := by
      by_contra hge
      have h0 := A_getD_eq_zero_aux mu i (not_lt.mp hge)
      omega
    exact ⟨i, h1, hmu, h2, by omega⟩
  · rintro ⟨i, h1, hi, h2, h3⟩
    refine ⟨⟨i, h1, hi, by omega, h3⟩, ?_⟩
    rintro ⟨i', h1', hi', h2', h3'⟩
    obtain rfl : i' = i := by omega
    omega

theorem mem_sdiff_diagram_false (lam mu : List ℕ) (z : Cell) :
    z ∈ diagram false lam \ diagram false mu ↔
      ∃ i : ℕ, z.1 = (i : ℤ) ∧ i < lam.length ∧ (mu.getD i 0 : ℤ) ≤ z.2 ∧
        z.2 < (lam.getD i 0 : ℤ) := by
  rw [Finset.mem_sdiff, mem_diagram_false, mem_diagram_false]
  constructor
  · rintro ⟨⟨i, h1, hi, h2, h3⟩, hn⟩
    refine ⟨i, h1, hi, ?_, h3⟩
    by_contra hlt
    apply hn
    have hmu : i < mu.length := by
      by_contra hge
      have h0 := A_getD_eq_zero_aux mu i (not_lt.mp hge)
      omega
    exact ⟨i, h1, hmu, h2, by omega⟩
  · rintro ⟨i, h1, hi, h2, h3⟩
    refine ⟨⟨i, h1, hi, by omega, h3⟩, ?_⟩
    rintro ⟨i', h1', hi', h2', h3'⟩
    obtain rfl : i' = i := by omega
    omega

theorem getD_eq_zero {l : List ℕ} {i : ℕ} (hi : l.length ≤ i) : l.getD i 0 = 0 :=
  A_getD_eq_zero_aux l i hi

theorem getD_pos {b : Bool} {l : List ℕ} (h : partitionRows b l) {i : ℕ}
    (hi : i < l.length) : 0 < l.getD i 0 :=
  h.1 _ (A_getD_mem hi)

theorem A_antitone_aux : ∀ (l : List ℕ), partitionRows false l →
    ∀ i j : ℕ, i ≤ j → l.getD j 0 ≤ l.getD i 0 := by
  intro l
  induction l with
  | nil =>
    intro _ i j _
    have e1 := A_getD_nil j
    have e2 := A_getD_nil i
    omega
  | cons a t ih =>
    intro h i j hij
    obtain ⟨ht, hat⟩ := A_partitionRows_cons h
    have hat' : ∀ n ∈ t, n ≤ a := fun n hn => by simpa using hat n hn
    have hl : (a :: t).length = t.length + 1 := rfl
    cases i with
    | zero =>
      cases j with
      | zero => exact le_refl _
      | succ m =>
        have e0 := A_getD_cons_zero a t
        have e1 := A_getD_cons_succ a t m
        by_cases hm : m < t.length
        · have h2 := hat' _ (A_getD_mem hm)
          omega
        · have h0 := A_getD_eq_zero_aux t m (not_lt.mp hm)
          omega
    | succ n =>
      cases j with
      | zero => omega
      | succ m =>
        have e1 := A_getD_cons_succ a t m
        have e2 := A_getD_cons_succ a t n
        have h1 := ih ht n m (by omega)
        omega

theorem getD_antitone_false {l : List ℕ} (h : partitionRows false l) {i j : ℕ}
    (hij : i ≤ j) : l.getD j 0 ≤ l.getD i 0 :=
  A_antitone_aux l h i j hij

theorem A_strict_aux : ∀ (l : List ℕ), partitionRows true l →
    ∀ i j : ℕ, i ≤ j → j < l.length → l.getD j 0 + (j - i) ≤ l.getD i 0 := by
  intro l
  induction l with
  | nil =>
    intro _ i j _ hj
    have hl : ([] : List ℕ).length = 0 := rfl
    omega
  | cons a t ih =>
    intro h i j hij hj
    obtain ⟨ht, hat⟩ := A_partitionRows_cons h
    have hat' : ∀ n ∈ t, n < a := fun n hn => by simpa using hat n hn
    have hl : (a :: t).length = t.length + 1 := rfl
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ m =>
        have e0 := A_getD_cons_zero a t
        have e1 := A_getD_cons_succ a t m
        have hm : m < t.length := by omega
        have h1 := ih ht 0 m (Nat.zero_le m) hm
        have h2 := hat' _ (A_getD_mem (show 0 < t.length by omega))
        omega
    | succ n =>
      cases j with
      | zero => omega
      | succ m =>
        have e1 := A_getD_cons_succ a t m
        have e2 := A_getD_cons_succ a t n
        have hm : m < t.length := by omega
        have h1 := ih ht n m (by omega) hm
        omega

theorem getD_strict_true {l : List ℕ} (h : partitionRows true l) {i j : ℕ} (hij : i ≤ j)
    (hj : j < l.length) : l.getD j 0 + (j - i) ≤ l.getD i 0 :=
  A_strict_aux l h i j hij hj

theorem boxClosed_of_ribbon {X : Finset Cell} (h : ribbon X) : boxClosed X := by
  obtain ⟨⟨E, ⟨lam, mu, hlam, hmu, -, rfl⟩, a, b, rfl⟩, -, -⟩ := h
  intro u hu u' hu' z h1 h2 h3 h4
  simp only [Finset.mem_image] at hu hu' ⊢
  obtain ⟨p, hp, hpu⟩ := hu
  obtain ⟨p', hp', hpu'⟩ := hu'
  rw [mem_sdiff_diagram_false] at hp hp'
  obtain ⟨i, hi1, hil, hi2, hi3⟩ := hp
  obtain ⟨i', hi1', hil', hi2', hi3'⟩ := hp'
  have e1 : u.1 = p.1 + a := by rw [← hpu]
  have e2 : u.2 = p.2 + b := by rw [← hpu]
  have e1' : u'.1 = p'.1 + a := by rw [← hpu']
  have e2' : u'.2 = p'.2 + b := by rw [← hpu']
  obtain ⟨r, hr⟩ := A_nat_of_nonneg (show 0 ≤ z.1 - a by omega)
  have hir : i ≤ r := by omega
  have hri : r ≤ i' := by omega
  have hm := getD_antitone_false hmu hir
  have hl := getD_antitone_false hlam hri
  refine ⟨(z.1 - a, z.2 - b), ?_, ?_⟩
  · rw [mem_sdiff_diagram_false]
    refine ⟨r, ?_, ?_, ?_, ?_⟩
    · change z.1 - a = (r : ℤ)
      omega
    · omega
    · change ((mu.getD r 0 : ℕ) : ℤ) ≤ z.2 - b
      omega
    · change z.2 - b < ((lam.getD r 0 : ℕ) : ℤ)
      omega
  · exact Prod.ext (by simp) (by simp)

theorem noSquare_of_ribbon {X : Finset Cell} (h : ribbon X) : noSquare X := h.2.2

theorem cutConnected_of_edgeConnected {X : Finset Cell} (h : edgeConnected X) :
    cutConnected X := by
  intro P x hx y hy hPx hPy
  have key : ∀ c : X, Relation.ReflTransGen (fun u v : X =>
      (u.val.1 - v.val.1).natAbs + (u.val.2 - v.val.2).natAbs = 1) ⟨x, hx⟩ c → ¬ P c.val →
      ∃ u ∈ X, ∃ v ∈ X, cellAdj u v ∧ P u ∧ ¬ P v := by
    intro c hc
    induction hc with
    | refl =>
      intro hn
      exact absurd hPx hn
    | @tail b c _ hbc ih =>
      intro hn
      by_cases hb : P b.val
      · exact ⟨b.val, b.2, c.val, c.2, hbc, hb, hn⟩
      · exact ih hb
  exact key ⟨y, hy⟩ (h.2 ⟨x, hx⟩ ⟨y, hy⟩) hPy

/-- If D minus x is box-closed, then x is an end of every pair of cells of D whose box
leaves D. -/
theorem defect_mem {D : Finset Cell} {x u u' z : Cell} (hbox : boxClosed (D.erase x))
    (hu : u ∈ D) (hu' : u' ∈ D) (hz : z ∉ D)
    (h1 : u.1 ≤ z.1) (h2 : z.1 ≤ u'.1) (h3 : u.2 ≤ z.2) (h4 : z.2 ≤ u'.2) :
    x = u ∨ x = u' := by
  by_contra hne
  push_neg at hne
  have hmem := hbox u (Finset.mem_erase.mpr ⟨fun e => hne.1 e.symm, hu⟩) u'
    (Finset.mem_erase.mpr ⟨fun e => hne.2 e.symm, hu'⟩) z h1 h2 h3 h4
  exact hz (Finset.mem_of_mem_erase hmem)

theorem A_mem_of {D : Finset Cell} {lam mu : List ℕ} (hD : D = diagram true lam \ diagram true mu)
    {r c : ℤ} (i : ℕ) (hi : r = (i : ℤ)) (hl : i < lam.length)
    (h1 : (i : ℤ) + (mu.getD i 0 : ℤ) ≤ c) (h2 : c < (i : ℤ) + (lam.getD i 0 : ℤ)) :
    ((r, c) : Cell) ∈ D := by
  rw [hD, mem_sdiff_diagram_true]
  exact ⟨i, hi, hl, h1, h2⟩

theorem A_le_of_mem {D : Finset Cell} {lam mu : List ℕ}
    (hD : D = diagram true lam \ diagram true mu) {z : Cell} (h : z ∈ D) :
    0 ≤ z.1 ∧ z.1 ≤ z.2 := by
  rw [hD, mem_sdiff_diagram_true] at h
  obtain ⟨i, h1, -, h2, -⟩ := h
  exact ⟨by omega, by omega⟩

theorem A_not_mem_below {D : Finset Cell} {lam mu : List ℕ}
    (hD : D = diagram true lam \ diagram true mu) {r c : ℤ} (h : c < r) :
    ((r, c) : Cell) ∉ D := by
  intro hz
  have h2 : r ≤ c := (A_le_of_mem hD hz).2
  omega

theorem A_diag_in {D : Finset Cell} {lam mu : List ℕ} (hlam : partitionRows true lam)
    (hD : D = diagram true lam \ diagram true mu) {r : ℤ} (i : ℕ) (hi : r = (i : ℤ))
    (h1 : mu.length ≤ i) (h2 : i < lam.length) : ((r, r) : Cell) ∈ D := by
  have e := getD_eq_zero h1
  have p := getD_pos hlam h2
  exact A_mem_of hD i hi h2 (by omega) (by omega)

theorem A_mem_erase_of {D : Finset Cell} {lam mu : List ℕ}
    (hD : D = diagram true lam \ diagram true mu) {x : Cell} {r c : ℤ} (i : ℕ)
    (hi : r = (i : ℤ)) (hl : i < lam.length)
    (h1 : (i : ℤ) + (mu.getD i 0 : ℤ) ≤ c) (h2 : c < (i : ℤ) + (lam.getD i 0 : ℤ))
    (hne : ¬ (x.1 = r ∧ x.2 = c)) : ((r, c) : Cell) ∈ D.erase x :=
  Finset.mem_erase.mpr ⟨fun e => hne (A_eq_pair.mp e.symm), A_mem_of hD i hi hl h1 h2⟩

theorem A_ne_of_mem_erase {D : Finset Cell} {x : Cell} {a b : ℤ}
    (h : ((a, b) : Cell) ∈ D.erase x) : ¬ (x.1 = a ∧ x.2 = b) :=
  fun e => (Finset.mem_erase.mp h).1 (A_eq_pair.mpr e).symm

theorem A_box {X : Finset Cell} (hbox : boxClosed X) {a b c d r s : ℤ}
    (hu : ((a, b) : Cell) ∈ X) (hu' : ((c, d) : Cell) ∈ X)
    (h1 : a ≤ r) (h2 : r ≤ c) (h3 : b ≤ s) (h4 : s ≤ d) : ((r, s) : Cell) ∈ X :=
  hbox (a, b) hu (c, d) hu' (r, s) h1 h2 h3 h4

theorem A_defect {D : Finset Cell} {x : Cell} (hbox : boxClosed (D.erase x)) {a b c d r s : ℤ}
    (hu : ((a, b) : Cell) ∈ D) (hu' : ((c, d) : Cell) ∈ D) (hz : ((r, s) : Cell) ∉ D)
    (h1 : a ≤ r) (h2 : r ≤ c) (h3 : b ≤ s) (h4 : s ≤ d) :
    (x.1 = a ∧ x.2 = b) ∨ (x.1 = c ∧ x.2 = d) := by
  rcases defect_mem hbox hu hu' hz h1 h2 h3 h4 with e | e
  · exact Or.inl (A_eq_pair.mp e)
  · exact Or.inr (A_eq_pair.mp e)

theorem A_square {X : Finset Cell} (hsq : noSquare X) {r c : ℤ}
    (h1 : ((r, c) : Cell) ∈ X) (h2 : ((r + 1, c) : Cell) ∈ X)
    (h3 : ((r, c + 1) : Cell) ∈ X) (h4 : ((r + 1, c + 1) : Cell) ∈ X) : False :=
  hsq ⟨r, c, h1, h2, h3, h4⟩

theorem A_two_rows {D : Finset Cell} {lam mu : List ℕ} (hmu : partitionRows true mu)
    (hD : D = diagram true lam \ diagram true mu)
    (hcard : 2 ≤ (D.filter (fun x => x.1 = x.2)).card) : mu.length + 2 ≤ lam.length := by
  have h1 : 1 < (D.filter (fun x => x.1 = x.2)).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ D.filter (fun x : Cell => x.1 = x.2),
      ∃ b ∈ D.filter (fun x : Cell => x.1 = x.2), a ≠ b := by
    first
    | exact Finset.one_lt_card.mp h1
    | (obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp h1; exact ⟨a, ha, b, hb, hab⟩)
  rw [Finset.mem_filter, hD, mem_sdiff_diagram_true] at ha hb
  obtain ⟨⟨i, hi1, hil, hi2, -⟩, hia⟩ := ha
  obtain ⟨⟨j, hj1, hjl, hj2, -⟩, hjb⟩ := hb
  have hik : mu.length ≤ i := by
    by_contra hlt
    have := getD_pos hmu (show i < mu.length by omega)
    omega
  have hjk : mu.length ≤ j := by
    by_contra hlt
    have := getD_pos hmu (show j < mu.length by omega)
    omega
  have hij : i ≠ j := by
    intro e
    apply hab
    apply Prod.ext
    · omega
    · omega
  omega

theorem A_not_three {D : Finset Cell} {lam mu : List ℕ} {x : Cell} (hlam : partitionRows true lam)
    (hD : D = diagram true lam \ diagram true mu) (hbox : boxClosed (D.erase x))
    (h3 : mu.length + 3 ≤ lam.length) : False := by
  obtain ⟨k, hk⟩ : ∃ k, mu.length = k := ⟨_, rfl⟩
  have t0 := A_diag_in hlam hD (r := (k : ℤ)) k rfl (by omega) (by omega)
  have t1 := A_diag_in hlam hD (r := (k : ℤ) + 1) (k + 1) (by omega) (by omega) (by omega)
  have t2 := A_diag_in hlam hD (r := (k : ℤ) + 2) (k + 2) (by omega) (by omega) (by omega)
  have d01 := A_defect hbox (r := (k : ℤ) + 1) (s := (k : ℤ)) t0 t1
    (A_not_mem_below hD (by omega)) (by omega) (by omega) (by omega) (by omega)
  have d12 := A_defect hbox (r := (k : ℤ) + 2) (s := (k : ℤ) + 1) t1 t2
    (A_not_mem_below hD (by omega)) (by omega) (by omega) (by omega) (by omega)
  have d02 := A_defect hbox (r := (k : ℤ) + 2) (s := (k : ℤ)) t0 t2
    (A_not_mem_below hD (by omega)) (by omega) (by omega) (by omega) (by omega)
  omega

/-- The staircase analysis: the two staircase cells are (q-1,q-1) and (q,q), the erased cell
is one of them, (q-1,q) is a cell, and every other cell is in the quadrant row at most q-1,
column at least q. -/
theorem frayed_extract {D : Finset Cell} (h : frayed D) :
    ∃ q : ℤ, ∃ x : Cell, (x = (q - 1, q - 1) ∨ x = (q, q)) ∧ ribbon (D.erase x) ∧
      (q - 1, q - 1) ∈ D ∧ (q, q) ∈ D ∧ (q - 1, q) ∈ D ∧
      ∀ z ∈ D, z ≠ (q - 1, q - 1) → z ≠ (q, q) → z.1 ≤ q - 1 ∧ q ≤ z.2 := by
  obtain ⟨⟨lam, mu, hlam, hmu, -, hD⟩, -, -, ⟨x, -, hrib⟩, hcard⟩ := h
  have hbox := boxClosed_of_ribbon hrib
  have hsq := noSquare_of_ribbon hrib
  obtain ⟨k, hk⟩ : ∃ k, mu.length = k := ⟨_, rfl⟩
  have hl2 := A_two_rows hmu hD hcard
  have hl3 : lam.length = k + 2 := by
    by_contra hne
    exact A_not_three hlam hD hbox (by omega)
  have hmk : mu.getD k 0 = 0 := getD_eq_zero (by omega)
  have hmk1 : mu.getD (k + 1) 0 = 0 := getD_eq_zero (by omega)
  have hp1 : 0 < lam.getD (k + 1) 0 := getD_pos hlam (by omega)
  have hs01 := getD_strict_true hlam (show k ≤ k + 1 by omega) (show k + 1 < lam.length by omega)
  have hf : (((k : ℤ), (k : ℤ)) : Cell) ∈ D := A_diag_in hlam hD k rfl (by omega) (by omega)
  have hd : (((k : ℤ) + 1, (k : ℤ) + 1) : Cell) ∈ D :=
    A_diag_in hlam hD (k + 1) (by omega) (by omega) (by omega)
  have hx : (x.1 = (k : ℤ) ∧ x.2 = (k : ℤ)) ∨ (x.1 = (k : ℤ) + 1 ∧ x.2 = (k : ℤ) + 1) :=
    A_defect hbox (r := (k : ℤ) + 1) (s := (k : ℤ)) hf hd (A_not_mem_below hD (by omega))
      (by omega) (by omega) (by omega) (by omega)
  have hl1 : lam.getD (k + 1) 0 = 1 := by
    by_contra hne
    rcases hx with hxf | hxd
    · exact A_square hsq (r := (k : ℤ)) (c := (k : ℤ) + 1)
        (A_mem_erase_of hD k (by omega) (by omega) (by omega) (by omega) (by omega))
        (A_mem_erase_of hD (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega))
        (A_mem_erase_of hD k (by omega) (by omega) (by omega) (by omega) (by omega))
        (A_mem_erase_of hD (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega))
    · have hz := A_box hbox (r := (k : ℤ) + 1) (s := (k : ℤ) + 1)
        (A_mem_erase_of hD (r := (k : ℤ)) (c := (k : ℤ)) k (by omega) (by omega) (by omega)
          (by omega) (by omega))
        (A_mem_erase_of hD (r := (k : ℤ) + 1) (c := (k : ℤ) + 2) (k + 1) (by omega) (by omega)
          (by omega) (by omega) (by omega))
        (by omega) (by omega) (by omega) (by omega)
      exact A_ne_of_mem_erase hz hxd
  have hmk2 : 1 ≤ k → 2 ≤ mu.getD (k - 1) 0 := by
    intro hk1
    by_contra hlt
    have hpos := getD_pos hmu (show k - 1 < mu.length by omega)
    have hs := getD_strict_true hlam (show k - 1 ≤ k + 1 by omega)
      (show k + 1 < lam.length by omega)
    rcases hx with hxf | hxd
    · have hz := A_box hbox (r := (k : ℤ)) (s := (k : ℤ))
        (A_mem_erase_of hD (r := (k : ℤ) - 1) (c := (k : ℤ)) (k - 1) (by omega) (by omega)
          (by omega) (by omega) (by omega))
        (A_mem_erase_of hD (r := (k : ℤ) + 1) (c := (k : ℤ) + 1) (k + 1) (by omega) (by omega)
          (by omega) (by omega) (by omega))
        (by omega) (by omega) (by omega) (by omega)
      exact A_ne_of_mem_erase hz hxf
    · exact A_square hsq (r := (k : ℤ) - 1) (c := (k : ℤ))
        (A_mem_erase_of hD (k - 1) (by omega) (by omega) (by omega) (by omega) (by omega))
        (A_mem_erase_of hD k (by omega) (by omega) (by omega) (by omega) (by omega))
        (A_mem_erase_of hD (k - 1) (by omega) (by omega) (by omega) (by omega) (by omega))
        (A_mem_erase_of hD k (by omega) (by omega) (by omega) (by omega) (by omega))
  have hlo : ∀ i : ℕ, i < k → k + 1 ≤ i + mu.getD i 0 := by
    intro i hi
    have h2 := hmk2 (by omega)
    have hs := getD_strict_true hmu (show i ≤ k - 1 by omega) (show k - 1 < mu.length by omega)
    omega
  refine ⟨(k : ℤ) + 1, x, ?_, hrib, ?_, ?_, ?_, ?_⟩
  · rcases hx with hxf | hxd
    · exact Or.inl (A_eq_pair.mpr ⟨by omega, by omega⟩)
    · exact Or.inr (A_eq_pair.mpr ⟨by omega, by omega⟩)
  · exact A_diag_in hlam hD k (by omega) (by omega) (by omega)
  · exact A_diag_in hlam hD (k + 1) (by omega) (by omega) (by omega)
  · exact A_mem_of hD k (by omega) (by omega) (by omega) (by omega)
  · intro z hz hzf hzd
    have hzf' : ¬ (z.1 = (k : ℤ) + 1 - 1 ∧ z.2 = (k : ℤ) + 1 - 1) :=
      fun e => hzf (A_eq_pair.mpr e)
    have hzd' : ¬ (z.1 = (k : ℤ) + 1 ∧ z.2 = (k : ℤ) + 1) := fun e => hzd (A_eq_pair.mpr e)
    rw [hD, mem_sdiff_diagram_true] at hz
    obtain ⟨i, hi1, hil, hi2, hi3⟩ := hz
    by_cases hik : i < k
    · have hb := hlo i hik
      exact ⟨by omega, by omega⟩
    · by_cases hik1 : i = k + 1
      · subst hik1
        exfalso
        exact hzd' ⟨by omega, by omega⟩
      · have hik0 : i = k := by omega
        subst hik0
        exact ⟨by omega, by omega⟩

theorem core_boxClosed {D : Finset Cell} {q : ℤ} {x : Cell}
    (hx : x = (q - 1, q - 1) ∨ x = (q, q)) (hrib : ribbon (D.erase x))
    (hquad : ∀ z ∈ D, z ≠ (q - 1, q - 1) → z ≠ (q, q) → z.1 ≤ q - 1 ∧ q ≤ z.2) :
    boxClosed ((D.erase (q - 1, q - 1)).erase (q, q)) := by
  have hbox := boxClosed_of_ribbon hrib
  intro u hu u' hu' z h1 h2 h3 h4
  rw [Finset.mem_erase, Finset.mem_erase] at hu hu'
  obtain ⟨hud, huf, huD⟩ := hu
  obtain ⟨hud', huf', huD'⟩ := hu'
  have qu := hquad u huD huf hud
  have qu' := hquad u' huD' huf' hud'
  have hux : u ∈ D.erase x := by
    rw [Finset.mem_erase]
    rcases hx with rfl | rfl
    · exact ⟨huf, huD⟩
    · exact ⟨hud, huD⟩
  have hux' : u' ∈ D.erase x := by
    rw [Finset.mem_erase]
    rcases hx with rfl | rfl
    · exact ⟨huf', huD'⟩
    · exact ⟨hud', huD'⟩
  have hzD : z ∈ D := Finset.mem_of_mem_erase (hbox u hux u' hux' z h1 h2 h3 h4)
  rw [Finset.mem_erase, Finset.mem_erase]
  refine ⟨?_, ?_, hzD⟩
  · intro hzd
    have hz1 : z.1 = q := by rw [hzd]
    omega
  · intro hzf
    have hz2 : z.2 = q - 1 := by rw [hzf]
    omega

theorem core_noSquare {D : Finset Cell} {q : ℤ} {x : Cell}
    (hx : x = (q - 1, q - 1) ∨ x = (q, q)) (hrib : ribbon (D.erase x)) :
    noSquare ((D.erase (q - 1, q - 1)).erase (q, q)) := by
  have hsq := noSquare_of_ribbon hrib
  have hsub : ∀ z, z ∈ (D.erase (q - 1, q - 1)).erase (q, q) → z ∈ D.erase x := by
    intro z hz
    rw [Finset.mem_erase, Finset.mem_erase] at hz
    rw [Finset.mem_erase]
    rcases hx with rfl | rfl
    · exact ⟨hz.2.1, hz.2.2⟩
    · exact ⟨hz.1, hz.2.2⟩
  rintro ⟨r, c, h1, h2, h3, h4⟩
  exact hsq ⟨r, c, hsub _ h1, hsub _ h2, hsub _ h3, hsub _ h4⟩

theorem core_cut {D : Finset Cell} {q : ℤ} (hcon : edgeConnected D)
    (hquad : ∀ z ∈ D, z ≠ (q - 1, q - 1) → z ≠ (q, q) → z.1 ≤ q - 1 ∧ q ≤ z.2) :
    cutConnected ((D.erase (q - 1, q - 1)).erase (q, q)) := by
  have hcut := cutConnected_of_edgeConnected hcon
  intro P x0 hx0 y0 hy0 hPx hPy
  rw [Finset.mem_erase, Finset.mem_erase] at hx0 hy0
  have hxn : ¬ (x0 = (q - 1, q - 1) ∨ x0 = (q, q)) := fun h => h.elim hx0.2.1 hx0.1
  have hyn : ¬ (y0 = (q - 1, q - 1) ∨ y0 = (q, q)) := fun h => h.elim hy0.2.1 hy0.1
  obtain ⟨u, hu, v, hv, huv, hPu, hPv⟩ := hcut
    (fun z => if z = (q - 1, q - 1) ∨ z = (q, q) then P (q - 1, q) else P z)
    x0 hx0.2.2 y0 hy0.2.2
    (show (if x0 = (q - 1, q - 1) ∨ x0 = (q, q) then P (q - 1, q) else P x0) by
      rw [if_neg hxn]
      exact hPx)
    (show ¬ (if y0 = (q - 1, q - 1) ∨ y0 = (q, q) then P (q - 1, q) else P y0) by
      rw [if_neg hyn]
      exact hPy)
  have hadj : (u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1 := huv
  have hPu' : (if u = (q - 1, q - 1) ∨ u = (q, q) then P (q - 1, q) else P u) := hPu
  have hPv' : ¬ (if v = (q - 1, q - 1) ∨ v = (q, q) then P (q - 1, q) else P v) := hPv
  by_cases hu' : u = (q - 1, q - 1) ∨ u = (q, q)
  · exfalso
    rw [if_pos hu'] at hPu'
    have hu2 : (u.1 = q - 1 ∧ u.2 = q - 1) ∨ (u.1 = q ∧ u.2 = q) := by
      rcases hu' with h | h
      · exact Or.inl (A_eq_pair.mp h)
      · exact Or.inr (A_eq_pair.mp h)
    have hvf : v ≠ (q - 1, q - 1) := by
      intro h
      have := A_eq_pair.mp h
      omega
    have hvd : v ≠ (q, q) := by
      intro h
      have := A_eq_pair.mp h
      omega
    have hvn : ¬ (v = (q - 1, q - 1) ∨ v = (q, q)) := fun h => h.elim hvf hvd
    have hvq := hquad v hv hvf hvd
    have hvb : v = (q - 1, q) := A_eq_pair.mpr ⟨by omega, by omega⟩
    rw [if_neg hvn, hvb] at hPv'
    exact hPv' hPu'
  · rw [if_neg hu'] at hPu'
    by_cases hv' : v = (q - 1, q - 1) ∨ v = (q, q)
    · exfalso
      rw [if_pos hv'] at hPv'
      have hv2 : (v.1 = q - 1 ∧ v.2 = q - 1) ∨ (v.1 = q ∧ v.2 = q) := by
        rcases hv' with h | h
        · exact Or.inl (A_eq_pair.mp h)
        · exact Or.inr (A_eq_pair.mp h)
      have huf : u ≠ (q - 1, q - 1) := fun h => hu' (Or.inl h)
      have hud : u ≠ (q, q) := fun h => hu' (Or.inr h)
      have huq := hquad u hu huf hud
      have hub : u = (q - 1, q) := A_eq_pair.mpr ⟨by omega, by omega⟩
      rw [hub] at hPu'
      exact hPv' hPu'
    · rw [if_neg hv'] at hPv'
      refine ⟨u, ?_, v, ?_, huv, hPu', hPv'⟩
      · rw [Finset.mem_erase, Finset.mem_erase]
        exact ⟨fun h => hu' (Or.inr h), fun h => hu' (Or.inl h), hu⟩
      · rw [Finset.mem_erase, Finset.mem_erase]
        exact ⟨fun h => hv' (Or.inr h), fun h => hv' (Or.inl h), hv⟩

theorem A_cellShift_insert (v a : Cell) (S : Finset Cell) :
    cellShift v (insert a S) = insert (a.1 + v.1, a.2 + v.2) (cellShift v S) := by
  unfold cellShift
  rw [Finset.image_insert]

/-- INTERFACE. Round 1, Lemma 1(a). -/
theorem frayed_eq_shift_wordShape {D : Finset Cell} (h : frayed D) :
    ∃ (s : ℕ → Bool) (L : ℕ) (v : Cell), D = cellShift v (wordShape s L) := by
  obtain ⟨q, x, hx, hrib, hf, hd, hb, hquad⟩ := frayed_extract h
  have hcon : edgeConnected D := h.2.1
  have hbR : (q - 1, q) ∈ (D.erase (q - 1, q - 1)).erase (q, q) := by
    rw [Finset.mem_erase, Finset.mem_erase]
    exact ⟨A_pair_ne (by omega), A_pair_ne' (by omega), hb⟩
  have hqR : ∀ z ∈ (D.erase (q - 1, q - 1)).erase (q, q), z.1 ≤ q - 1 ∧ q ≤ z.2 := by
    intro z hz
    rw [Finset.mem_erase, Finset.mem_erase] at hz
    exact hquad z hz.2.2 hz.2.1 hz.1
  obtain ⟨s, L, hR⟩ := path_of_boxClosed hbR hqR (core_boxClosed hx hrib hquad)
    (core_noSquare hx hrib) (core_cut hcon hquad)
  have hR' : (D.erase (q - 1, q - 1)).erase (q, q) =
      cellShift (q - 1, q - 1) ((Finset.range (L + 1)).image (pathCell s)) := hR
  have hd' : (q, q) ∈ D.erase (q - 1, q - 1) :=
    Finset.mem_erase.mpr ⟨A_pair_ne (by omega), hd⟩
  have hD : D = insert (q - 1, q - 1) (insert (q, q) ((D.erase (q - 1, q - 1)).erase (q, q))) := by
    rw [Finset.insert_erase hd', Finset.insert_erase hf]
  rw [hR'] at hD
  refine ⟨s, L, (q - 1, q - 1), ?_⟩
  have e0 : ((((0, 0) : Cell).1 + ((q - 1, q - 1) : Cell).1,
      ((0, 0) : Cell).2 + ((q - 1, q - 1) : Cell).2) : Cell) = (q - 1, q - 1) := by
    refine Prod.ext ?_ ?_
    · show (0 : ℤ) + (q - 1) = q - 1
      ring
    · show (0 : ℤ) + (q - 1) = q - 1
      ring
  have e1 : ((((1, 1) : Cell).1 + ((q - 1, q - 1) : Cell).1,
      ((1, 1) : Cell).2 + ((q - 1, q - 1) : Cell).2) : Cell) = (q, q) := by
    refine Prod.ext ?_ ?_
    · show (1 : ℤ) + (q - 1) = q
      ring
    · show (1 : ℤ) + (q - 1) = q
      ring
  unfold wordShape
  rw [A_cellShift_insert, A_cellShift_insert, e0, e1]
  exact hD

/-! ## Section Q (owner B). Coefficients of word shapes modulo 16 -/

/-- The content condition of qCoefficient. -/
def hasContent {S : Finset Cell} {m : ℕ} (T : S → Fin (2 * m)) (w : Fin m → ℕ) : Prop :=
  ∀ i : Fin m, (Finset.univ.filter (fun x : S => (T x).val / 2 = i.val)).card = w i

theorem qCoefficient_eq_natCard (D : Finset Cell) (m : ℕ) (w : Fin m → ℕ) :
    qCoefficient D m w = Nat.card {T : D → Fin (2 * m) // semistandard T ∧ hasContent T w} := by
  classical
  unfold qCoefficient
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold hasContent
  convert rfl

/-- A filling of insert a S is a filling of S together with one value. -/
theorem natCard_insert_split {α : Type} [Fintype α] {S : Finset Cell} {a : Cell} (ha : a ∉ S)
    (P : (↥(insert a S) → α) → Prop) (Q : (S → α) → α → Prop)
    (hPQ : ∀ T, P T ↔ Q (fun x => T ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
      (T ⟨a, Finset.mem_insert_self a S⟩)) :
    Nat.card {T // P T} = Finset.univ.sum (fun c : α => Nat.card {f : S → α // Q f c}) := by
  classical
  let e : (↥(insert a S) → α) ≃ (↥S → α) × α :=
    { toFun := fun T => (fun x => T ⟨x.1, Finset.mem_insert_of_mem x.2⟩,
        T ⟨a, Finset.mem_insert_self a S⟩)
      invFun := fun p y => if h : y.1 = a then p.2 else
        p.1 (⟨y.1, (Finset.mem_insert.mp y.2).resolve_left h⟩ : ↥S)
      left_inv := by
        intro T
        funext y
        by_cases h : y.1 = a
        · have hy : y = (⟨a, Finset.mem_insert_self a S⟩ : ↥(insert a S)) := Subtype.ext h
          subst hy
          simp
        · simp [h]
      right_inv := by
        rintro ⟨f, c⟩
        refine Prod.ext ?_ ?_
        · funext x
          have hx : x.1 ≠ a := fun h => ha (by rw [← h]; exact x.2)
          simp [hx]
        · simp }
  have e1 : {T // P T} ≃ {p : (↥S → α) × α // Q p.1 p.2} :=
    Equiv.subtypeEquiv e (fun T => hPQ T)
  have e2 : {p : (↥S → α) × α // Q p.1 p.2} ≃ Σ c : α, {f : ↥S → α // Q f c} :=
    { toFun := fun p => ⟨p.1.2, ⟨p.1.1, p.2⟩⟩
      invFun := fun q => ⟨(q.2.1, q.1), q.2.2⟩
      left_inv := fun p => rfl
      right_inv := fun q => rfl }
  rw [Nat.card_congr (e1.trans e2)]
  exact Nat.card_sigma

/-- The local rule between the old cell p (code c) and the new cell (code c'). -/
def stepRel (b : Bool) (c c' : ℕ) : Bool :=
  if b then decide (c ≤ c' ∧ (c ≠ c' ∨ c' % 2 = 1))
  else decide (c' ≤ c ∧ (c ≠ c' ∨ c' % 2 = 0))

/-- semistandard with the codes read as natural numbers. -/
theorem B_ss_iff {D : Finset Cell} {m : ℕ} (T : D → Fin (2 * m)) :
    semistandard T ↔
      (∀ x y : D, x.val.1 = y.val.1 → x.val.2 < y.val.2 →
        (T x).val ≤ (T y).val ∧ ((T x).val = (T y).val → (T x).val % 2 = 1)) ∧
      (∀ x y : D, x.val.2 = y.val.2 → x.val.1 < y.val.1 →
        (T x).val ≤ (T y).val ∧ ((T x).val = (T y).val → (T x).val % 2 = 0)) := by
  unfold semistandard
  simp only [Fin.le_iff_val_le_val, Fin.ext_iff]

/-- Appending a cell right of (b = true) or above (b = false) a north-east-most cell p. -/
theorem ss_insert_step {m : ℕ} {S : Finset Cell} {p : Cell} (b : Bool) (hp : p ∈ S)
    (hNE : ∀ y ∈ S, p.1 ≤ y.1 ∧ y.2 ≤ p.2)
    (T : ↥(insert (p + stepCell b) S) → Fin (2 * m)) :
    semistandard T ↔
      semistandard (fun x : S => T ⟨x.1, Finset.mem_insert_of_mem x.2⟩) ∧
        stepRel b (T ⟨p, Finset.mem_insert_of_mem hp⟩).val
          (T ⟨p + stepCell b, Finset.mem_insert_self _ _⟩).val = true := by
  cases b with
  | false =>
    have ha1 : (p + stepCell false).1 = p.1 - 1 := by
      simp [stepCell]
      omega
    have ha2 : (p + stepCell false).2 = p.2 := by simp [stepCell]
    have hst_iff : ∀ c c' : ℕ,
        stepRel false c c' = true ↔ c' ≤ c ∧ (c ≠ c' ∨ c' % 2 = 0) := by
      intro c c'
      simp [stepRel]
    rw [B_ss_iff, B_ss_iff, hst_iff]
    constructor
    · rintro ⟨hr, hc⟩
      refine ⟨⟨fun x y h1 h2 => hr ⟨x.1, Finset.mem_insert_of_mem x.2⟩
        ⟨y.1, Finset.mem_insert_of_mem y.2⟩ h1 h2, fun x y h1 h2 =>
        hc ⟨x.1, Finset.mem_insert_of_mem x.2⟩ ⟨y.1, Finset.mem_insert_of_mem y.2⟩ h1 h2⟩, ?_⟩
      obtain ⟨h3, h4⟩ := hc ⟨p + stepCell false, Finset.mem_insert_self _ _⟩
        ⟨p, Finset.mem_insert_of_mem hp⟩
        (show (p + stepCell false).2 = p.2 by omega) (show (p + stepCell false).1 < p.1 by omega)
      by_cases he : (T ⟨p, Finset.mem_insert_of_mem hp⟩).val =
          (T ⟨p + stepCell false, Finset.mem_insert_self _ _⟩).val
      · exact ⟨h3, Or.inr (h4 he.symm)⟩
      · exact ⟨h3, Or.inl he⟩
    · rintro ⟨⟨hr, hc⟩, hst⟩
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx⟩ ⟨y, hy⟩ h1 h2
        dsimp only at h1 h2
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rcases Finset.mem_insert.mp hy with rfl | hy'
          · omega
          · have := hNE y hy'
            omega
        · rcases Finset.mem_insert.mp hy with rfl | hy'
          · have := hNE x hx'
            omega
          · exact hr ⟨x, hx'⟩ ⟨y, hy'⟩ h1 h2
      · rintro ⟨x, hx⟩ ⟨y, hy⟩ h1 h2
        dsimp only at h1 h2
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rcases Finset.mem_insert.mp hy with rfl | hy'
          · omega
          · have hyp := hNE y hy'
            by_cases hy1 : y.1 = p.1
            · have hye : y = p := Prod.ext hy1 (by omega)
              subst hye
              exact ⟨by omega, fun he => by omega⟩
            · obtain ⟨h3, h4⟩ := hc ⟨p, hp⟩ ⟨y, hy'⟩ (show p.2 = y.2 by omega)
                (show p.1 < y.1 by omega)
              have h3' : (T ⟨p, Finset.mem_insert_of_mem hp⟩).val ≤ (T ⟨y, hy⟩).val := h3
              have h4' : (T ⟨p, Finset.mem_insert_of_mem hp⟩).val = (T ⟨y, hy⟩).val →
                  (T ⟨p, Finset.mem_insert_of_mem hp⟩).val % 2 = 0 := h4
              exact ⟨by omega, fun he => by have := h4' (by omega); omega⟩
        · rcases Finset.mem_insert.mp hy with rfl | hy'
          · have := hNE x hx'
            omega
          · exact hc ⟨x, hx'⟩ ⟨y, hy'⟩ h1 h2
  | true =>
    have ha1 : (p + stepCell true).1 = p.1 := by simp [stepCell]
    have ha2 : (p + stepCell true).2 = p.2 + 1 := by simp [stepCell]
    have hst_iff : ∀ c c' : ℕ,
        stepRel true c c' = true ↔ c ≤ c' ∧ (c ≠ c' ∨ c' % 2 = 1) := by
      intro c c'
      simp [stepRel]
    rw [B_ss_iff, B_ss_iff, hst_iff]
    constructor
    · rintro ⟨hr, hc⟩
      refine ⟨⟨fun x y h1 h2 => hr ⟨x.1, Finset.mem_insert_of_mem x.2⟩
        ⟨y.1, Finset.mem_insert_of_mem y.2⟩ h1 h2, fun x y h1 h2 =>
        hc ⟨x.1, Finset.mem_insert_of_mem x.2⟩ ⟨y.1, Finset.mem_insert_of_mem y.2⟩ h1 h2⟩, ?_⟩
      obtain ⟨h3, h4⟩ := hr ⟨p, Finset.mem_insert_of_mem hp⟩
        ⟨p + stepCell true, Finset.mem_insert_self _ _⟩
        (show p.1 = (p + stepCell true).1 by omega) (show p.2 < (p + stepCell true).2 by omega)
      by_cases he : (T ⟨p, Finset.mem_insert_of_mem hp⟩).val =
          (T ⟨p + stepCell true, Finset.mem_insert_self _ _⟩).val
      · exact ⟨h3, Or.inr (by have := h4 he; omega)⟩
      · exact ⟨h3, Or.inl he⟩
    · rintro ⟨⟨hr, hc⟩, hst⟩
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx⟩ ⟨y, hy⟩ h1 h2
        dsimp only at h1 h2
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rcases Finset.mem_insert.mp hy with rfl | hy'
          · omega
          · have := hNE y hy'
            omega
        · rcases Finset.mem_insert.mp hy with rfl | hy'
          · have hxp := hNE x hx'
            by_cases hx2 : x.2 = p.2
            · have hxe : x = p := Prod.ext (by omega) hx2
              subst hxe
              exact ⟨by omega, fun he => by omega⟩
            · obtain ⟨h3, h4⟩ := hr ⟨x, hx'⟩ ⟨p, hp⟩ (show x.1 = p.1 by omega)
                (show x.2 < p.2 by omega)
              have h3' : (T ⟨x, hx⟩).val ≤ (T ⟨p, Finset.mem_insert_of_mem hp⟩).val := h3
              have h4' : (T ⟨x, hx⟩).val = (T ⟨p, Finset.mem_insert_of_mem hp⟩).val →
                  (T ⟨x, hx⟩).val % 2 = 1 := h4
              exact ⟨by omega, fun he => by have := h4' (by omega); omega⟩
          · exact hr ⟨x, hx'⟩ ⟨y, hy'⟩ h1 h2
      · rintro ⟨x, hx⟩ ⟨y, hy⟩ h1 h2
        dsimp only at h1 h2
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rcases Finset.mem_insert.mp hy with rfl | hy'
          · omega
          · have := hNE y hy'
            omega
        · rcases Finset.mem_insert.mp hy with rfl | hy'
          · have := hNE x hx'
            omega
          · exact hc ⟨x, hx'⟩ ⟨y, hy'⟩ h1 h2

/-- Remove one cell of label v from the content. -/
def wdec (w : Fin 3 → ℕ) (v : Fin 3) : Fin 3 → ℕ := Function.update w v (w v - 1)

/-- The cells of insert a S, as Option S. -/
theorem B_card_filter_insert {S : Finset Cell} {a : Cell} (ha : a ∉ S)
    (p : ↥(insert a S) → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (if p ⟨a, Finset.mem_insert_self a S⟩ then 1 else 0) +
        (Finset.univ.filter (fun x : ↥S => p ⟨x.1, Finset.mem_insert_of_mem x.2⟩)).card := by
  classical
  let e : Option ↥S ≃ ↥(insert a S) :=
    { toFun := fun o => match o with
        | none => ⟨a, Finset.mem_insert_self a S⟩
        | some x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
      invFun := fun y => if h : y.1 = a then none else
        some (⟨y.1, (Finset.mem_insert.mp y.2).resolve_left h⟩ : ↥S)
      left_inv := by
        intro o
        cases o with
        | none => simp
        | some x =>
          have hx : x.1 ≠ a := fun h => ha (by rw [← h]; exact x.2)
          simp [hx]
      right_inv := by
        intro y
        by_cases h : y.1 = a
        · have hy : y = (⟨a, Finset.mem_insert_self a S⟩ : ↥(insert a S)) := Subtype.ext h
          subst hy
          simp
        · simp [h] }
  rw [Finset.card_filter, Finset.card_filter, ← Equiv.sum_comp e, Fintype.sum_option]
  rfl

theorem hasContent_insert {S : Finset Cell} {a : Cell} (ha : a ∉ S)
    (T : ↥(insert a S) → Fin (2 * 3)) (w : Fin 3 → ℕ) (v : Fin 3)
    (hv : (T ⟨a, Finset.mem_insert_self a S⟩).val / 2 = v.val) :
    hasContent T w ↔
      1 ≤ w v ∧ hasContent (fun x : S => T ⟨x.1, Finset.mem_insert_of_mem x.2⟩) (wdec w v) := by
  have key : ∀ i : Fin 3,
      (Finset.univ.filter (fun x : ↥(insert a S) => (T x).val / 2 = i.val)).card =
        (if v = i then 1 else 0) +
          (Finset.univ.filter (fun x : ↥S =>
            (T ⟨x.1, Finset.mem_insert_of_mem x.2⟩).val / 2 = i.val)).card := by
    intro i
    rw [B_card_filter_insert ha]
    congr 1
    simp only [hv]
    by_cases h : v = i
    · subst h
      simp
    · have h' : v.val ≠ i.val := fun h2 => h (Fin.ext h2)
      simp [h, h']
  unfold hasContent wdec
  simp only [key, Function.update_apply]
  constructor
  · intro h
    have h1 := h v
    rw [if_pos rfl] at h1
    refine ⟨by omega, fun i => ?_⟩
    have h2 := h i
    by_cases hiv : i = v
    · subst hiv
      rw [if_pos rfl] at h2 ⊢
      omega
    · have hvi : ¬ v = i := fun h3 => hiv h3.symm
      rw [if_neg hvi] at h2
      rw [if_neg hiv]
      omega
  · rintro ⟨h1, h⟩ i
    have h2 := h i
    by_cases hiv : i = v
    · subst hiv
      rw [if_pos rfl] at h2 ⊢
      omega
    · have hvi : ¬ v = i := fun h3 => hiv h3.symm
      rw [if_neg hiv] at h2
      rw [if_neg hvi]
      omega

/-- Fillings (m = 3) of S with content w whose code at p has label u. -/
noncomputable def stCount (S : Finset Cell) (p : Cell) (w : Fin 3 → ℕ) (u : ℕ) : ℕ :=
  Nat.card {T : S → Fin (2 * 3) // semistandard T ∧ hasContent T w ∧
    ∃ hp : p ∈ S, (T ⟨p, hp⟩).val / 2 = u}

theorem qCoefficient_eq_sum_stCount (S : Finset Cell) (p : Cell) (hp : p ∈ S)
    (w : Fin 3 → ℕ) :
    qCoefficient S 3 w = (Finset.range 3).sum (fun u => stCount S p w u) := by
  classical
  rw [qCoefficient_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun T : ↥S → Fin (2 * 3) => (T ⟨p, hp⟩).val / 2)
    (t := Finset.range 3) (by
      intro T _
      have := (T ⟨p, hp⟩).isLt
      simp only [Finset.mem_coe, Finset.mem_range]
      omega)]
  apply Finset.sum_congr rfl
  intro u _
  unfold stCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro T _
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, hp, h3⟩, fun ⟨h1, h2, _, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- Label transfer weight along a step, from the old label u to the new label v. -/
def twt (b : Bool) (u v : ℕ) : ℕ :=
  if b then (if u < v then 2 else if u = v then 1 else 0)
  else (if v < u then 2 else if u = v then 1 else 0)

/-- Finite check: the number of new codes of label v compatible with the old code c. -/
theorem twt_count (b : Bool) (c : Fin (2 * 3)) (v : Fin 3) :
    (Finset.univ.filter (fun c' : Fin (2 * 3) =>
      c'.val / 2 = v.val ∧ stepRel b c.val c'.val = true)).card =
      twt b (c.val / 2) v.val := by
  revert b c v
  decide

theorem B_natCard_eq_sum {F : Type} [Fintype F] (R : F → Prop) [DecidablePred R] :
    Nat.card {f // R f} = Finset.univ.sum (fun f => if R f then 1 else 0) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

/-- The transfer for one appended cell, for any north-east-most cell p. -/
theorem B_stCount_insert {S : Finset Cell} {p : Cell} (b : Bool) (hp : p ∈ S)
    (hNE : ∀ y ∈ S, p.1 ≤ y.1 ∧ y.2 ≤ p.2) (ha : p + stepCell b ∉ S)
    (w : Fin 3 → ℕ) (v : Fin 3) :
    stCount (insert (p + stepCell b) S) (p + stepCell b) w v.val =
      if 1 ≤ w v then
        (Finset.range 3).sum (fun u => twt b u v.val * stCount S p (wdec w v) u)
      else 0 := by
  classical
  unfold stCount
  refine (natCard_insert_split ha _
    (fun f c => (semistandard f ∧ hasContent f (wdec w v)) ∧
      (1 ≤ w v ∧ c.val / 2 = v.val ∧ stepRel b (f ⟨p, hp⟩).val c.val = true)) ?_).trans ?_
  · intro T
    simp only [ss_insert_step b hp hNE T]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, _, h4⟩
      have hv : (T ⟨p + stepCell b, Finset.mem_insert_self _ _⟩).val / 2 = v.val := h4
      obtain ⟨h5, h6⟩ := (hasContent_insert ha T w v hv).mp h3
      exact ⟨⟨h1, h6⟩, h5, hv, h2⟩
    · rintro ⟨⟨h1, h6⟩, h5, hv, h2⟩
      exact ⟨⟨h1, h2⟩, (hasContent_insert ha T w v hv).mpr ⟨h5, h6⟩,
        Finset.mem_insert_self _ _, hv⟩
  · simp only [B_natCard_eq_sum]
    split_ifs with hw
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f _
      by_cases h1 : semistandard f
      · by_cases h2 : hasContent f (wdec w v)
        · have hl : ∀ u : ℕ, (∃ h : p ∈ S, (f ⟨p, h⟩).val / 2 = u) ↔
              (f ⟨p, hp⟩).val / 2 = u := fun u => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hp, h⟩⟩
          simp only [h1, h2, hw, hl, true_and]
          rw [← Finset.card_filter, twt_count]
          have hL : (f ⟨p, hp⟩).val / 2 < 3 := by
            have := (f ⟨p, hp⟩).isLt
            omega
          generalize (f ⟨p, hp⟩).val / 2 = l at hL ⊢
          interval_cases l <;> simp [Finset.sum_range_succ]
        · simp [h2]
      · simp [h1]
    · simp only [hw, false_and, and_false, ↓reduceIte, Finset.sum_const_zero]

/-- The label-level transfer along the path. -/
theorem stCount_succ (s : ℕ → Bool) (L : ℕ) (w : Fin 3 → ℕ) (v : Fin 3) :
    stCount (wordShape s (L + 1)) (pathCell s (L + 1)) w v.val =
      if 1 ≤ w v then
        (Finset.range 3).sum (fun u =>
          twt (s (L + 1)) u v.val * stCount (wordShape s L) (pathCell s L) (wdec w v) u)
      else 0 := by
  have hns := pathCell_succ_not_mem s L
  rw [pathCell_succ] at hns
  rw [wordShape_succ, pathCell_succ]
  exact B_stCount_insert (s (L + 1)) (pathCell_mem_wordShape s L) (wordShape_NE s L) hns w v

/-- The letter s i is U, with 1 ≤ i ≤ L. -/
def bitU (s : ℕ → Bool) (L i : ℕ) : Bool := decide (1 ≤ i) && decide (i ≤ L) && !s i

/-- The letter s i is R, with 1 ≤ i ≤ L. -/
def bitR (s : ℕ → Bool) (L i : ℕ) : Bool := decide (1 ≤ i) && decide (i ≤ L) && s i

/-- The closed form modulo 16 of the state count with content (L+3-j-t, j, t), t at most 1,
and label u at the last path cell. -/
def cform (s : ℕ → Bool) (L u j t : ℕ) : ℕ :=
  if t = 0 then
    (if u = 0 then (if j = 1 then 4 else 0) + (if bitU s L (j - 1) then 8 else 0)
     else if u = 1 then (if j = L + 2 then 4 else 0) + (if bitR s L (L + 2 - j) then 8 else 0)
     else 0)
  else
    (if u = 0 then (if j = 0 then 4 else 0) + (if bitU s L (j - 1) then 8 else 0)
     else if u = 1 then
       (if j = L + 2 then 4 else 0) + (if j = L + 1 then 8 else 0) +
         (if bitR s L (L + 1 - j) then 8 else 0)
     else if bitR s L L && (decide (j = 1) || decide (j = L + 1)) then 8 else 0)

theorem B_bitU_of (s : ℕ → Bool) {L i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ L) :
    bitU s L i = !s i := by
  unfold bitU
  rw [decide_eq_true h1, decide_eq_true h2]
  all_goals rfl

theorem B_bitR_of (s : ℕ → Bool) {L i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ L) :
    bitR s L i = s i := by
  unfold bitR
  rw [decide_eq_true h1, decide_eq_true h2]
  all_goals rfl

theorem B_bitU_gt (s : ℕ → Bool) {L i : ℕ} (h : L < i) : bitU s L i = false := by
  unfold bitU
  rw [decide_eq_false (show ¬ i ≤ L by omega), Bool.and_false]
  all_goals rfl

theorem B_bitR_gt (s : ℕ → Bool) {L i : ℕ} (h : L < i) : bitR s L i = false := by
  unfold bitR
  rw [decide_eq_false (show ¬ i ≤ L by omega), Bool.and_false]
  all_goals rfl

theorem B_bitU_zero (s : ℕ → Bool) (L : ℕ) : bitU s L 0 = false := rfl

theorem B_bitR_zero (s : ℕ → Bool) (L : ℕ) : bitR s L 0 = false := rfl

theorem B_bitU_L0 (s : ℕ → Bool) (k : ℕ) : bitU s 0 k = false := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    rfl
  · exact B_bitU_gt s h

theorem B_bitR_L0 (s : ℕ → Bool) (k : ℕ) : bitR s 0 k = false := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    rfl
  · exact B_bitR_gt s h

theorem B_card_filter_empty (p : ↥(∅ : Finset Cell) → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = 0 := by
  rw [Finset.card_eq_zero]
  ext x
  obtain ⟨y, hy⟩ := x
  simp at hy

theorem B_base_shape (s : ℕ → Bool) :
    wordShape s 0 = insert (0, 0) (insert (1, 1) (insert (0, 1) (∅ : Finset Cell))) := by
  simp [wordShape, pathCell_zero]

theorem B_base_ss (T : ↥(insert (0, 0) (insert (1, 1) (insert (0, 1) (∅ : Finset Cell)))) →
      Fin (2 * 3))
    (h00 : ((0 : ℤ), (0 : ℤ)) ∈ insert (0, 0) (insert (1, 1) (insert (0, 1) (∅ : Finset Cell))))
    (h11 : ((1 : ℤ), (1 : ℤ)) ∈ insert (0, 0) (insert (1, 1) (insert (0, 1) (∅ : Finset Cell))))
    (h01 : ((0 : ℤ), (1 : ℤ)) ∈ insert (0, 0) (insert (1, 1) (insert (0, 1) (∅ : Finset Cell)))) :
    semistandard T ↔
      ((T ⟨(0, 0), h00⟩).val ≤ (T ⟨(0, 1), h01⟩).val ∧
        ((T ⟨(0, 0), h00⟩).val = (T ⟨(0, 1), h01⟩).val → (T ⟨(0, 0), h00⟩).val % 2 = 1)) ∧
      ((T ⟨(0, 1), h01⟩).val ≤ (T ⟨(1, 1), h11⟩).val ∧
        ((T ⟨(0, 1), h01⟩).val = (T ⟨(1, 1), h11⟩).val → (T ⟨(0, 1), h01⟩).val % 2 = 0)) := by
  rw [B_ss_iff]
  constructor
  · rintro ⟨hr, hc⟩
    exact ⟨hr ⟨(0, 0), h00⟩ ⟨(0, 1), h01⟩ (show (0 : ℤ) = 0 from rfl)
        (show (0 : ℤ) < 1 by norm_num),
      hc ⟨(0, 1), h01⟩ ⟨(1, 1), h11⟩ (show (1 : ℤ) = 1 from rfl) (show (0 : ℤ) < 1 by norm_num)⟩
  · rintro ⟨⟨r1, r2⟩, ⟨c1, c2⟩⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ e1 e2
      have hx' := hx
      have hy' := hy
      simp at hx' hy'
      rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;>
        simp at e1 e2 <;> exact ⟨r1, r2⟩
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ e1 e2
      have hx' := hx
      have hy' := hy
      simp at hx' hy'
      rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;>
        simp at e1 e2 <;> exact ⟨c1, c2⟩

theorem B_base_hc (T : ↥(insert (0, 0) (insert (1, 1) (insert (0, 1) (∅ : Finset Cell)))) →
      Fin (2 * 3)) (w : Fin 3 → ℕ)
    (h00 : ((0 : ℤ), (0 : ℤ)) ∈ insert (0, 0) (insert (1, 1) (insert (0, 1) (∅ : Finset Cell))))
    (h11 : ((1 : ℤ), (1 : ℤ)) ∈ insert (0, 0) (insert (1, 1) (insert (0, 1) (∅ : Finset Cell))))
    (h01 : ((0 : ℤ), (1 : ℤ)) ∈ insert (0, 0) (insert (1, 1) (insert (0, 1) (∅ : Finset Cell)))) :
    hasContent T w ↔ ∀ i : Fin 3, (if (T ⟨(0, 0), h00⟩).val / 2 = i.val then 1 else 0) +
      ((if (T ⟨(1, 1), h11⟩).val / 2 = i.val then 1 else 0) +
        ((if (T ⟨(0, 1), h01⟩).val / 2 = i.val then 1 else 0) + 0)) = w i := by
  have n1 : ((0 : ℤ), (0 : ℤ)) ∉ insert (1, 1) (insert (0, 1) (∅ : Finset Cell)) := by simp
  have n2 : ((1 : ℤ), (1 : ℤ)) ∉ insert (0, 1) (∅ : Finset Cell) := by simp
  have n3 : ((0 : ℤ), (1 : ℤ)) ∉ (∅ : Finset Cell) := by simp
  unfold hasContent
  refine forall_congr' (fun i => ?_)
  rw [B_card_filter_insert n1, B_card_filter_insert n2, B_card_filter_insert n3,
    B_card_filter_empty]
  all_goals rfl

theorem B_base_card (w : Fin 3 → ℕ) (u : ℕ) :
    stCount (insert (0, 0) (insert (1, 1) (insert (0, 1) (∅ : Finset Cell)))) (0, 1) w u =
      Finset.univ.sum (fun c0 : Fin (2 * 3) => Finset.univ.sum (fun c1 : Fin (2 * 3) =>
        Finset.univ.sum (fun c2 : Fin (2 * 3) =>
          if ((c0.val ≤ c2.val ∧ (c0.val = c2.val → c0.val % 2 = 1)) ∧
              (c2.val ≤ c1.val ∧ (c2.val = c1.val → c2.val % 2 = 0))) ∧
            (∀ i : Fin 3, (if c0.val / 2 = i.val then 1 else 0) +
              ((if c1.val / 2 = i.val then 1 else 0) +
                ((if c2.val / 2 = i.val then 1 else 0) + 0)) = w i) ∧
            c2.val / 2 = u then 1 else 0))) := by
  have h00 : ((0 : ℤ), (0 : ℤ)) ∈
      insert (0, 0) (insert (1, 1) (insert (0, 1) (∅ : Finset Cell))) := by simp
  have h11 : ((1 : ℤ), (1 : ℤ)) ∈
      insert (0, 0) (insert (1, 1) (insert (0, 1) (∅ : Finset Cell))) := by simp
  have h01 : ((0 : ℤ), (1 : ℤ)) ∈
      insert (0, 0) (insert (1, 1) (insert (0, 1) (∅ : Finset Cell))) := by simp
  let e : (↥(insert (0, 0) (insert (1, 1) (insert (0, 1) (∅ : Finset Cell)))) → Fin (2 * 3)) ≃
      Fin (2 * 3) × Fin (2 * 3) × Fin (2 * 3) :=
    { toFun := fun T => (T ⟨(0, 0), h00⟩, T ⟨(1, 1), h11⟩, T ⟨(0, 1), h01⟩)
      invFun := fun c y => if y.1 = (0, 0) then c.1 else if y.1 = (1, 1) then c.2.1 else c.2.2
      left_inv := by
        intro T
        funext y
        obtain ⟨y, hy⟩ := y
        have hy' := hy
        simp at hy'
        rcases hy' with rfl | rfl | rfl <;> simp
      right_inv := by
        rintro ⟨c0, c1, c2⟩
        simp }
  unfold stCount
  refine (Nat.card_congr (Equiv.subtypeEquiv
    (q := fun c : Fin (2 * 3) × Fin (2 * 3) × Fin (2 * 3) =>
      ((c.1.val ≤ c.2.2.val ∧ (c.1.val = c.2.2.val → c.1.val % 2 = 1)) ∧
        (c.2.2.val ≤ c.2.1.val ∧ (c.2.2.val = c.2.1.val → c.2.2.val % 2 = 0))) ∧
      (∀ i : Fin 3, (if c.1.val / 2 = i.val then 1 else 0) +
        ((if c.2.1.val / 2 = i.val then 1 else 0) +
          ((if c.2.2.val / 2 = i.val then 1 else 0) + 0)) = w i) ∧
      c.2.2.val / 2 = u) e ?_)).trans ?_
  · intro T
    rw [B_base_ss T h00 h11 h01, B_base_hc T w h00 h11 h01]
    exact ⟨fun ⟨h1, h2, _, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h01, h3⟩⟩
  · rw [B_natCard_eq_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    all_goals rfl

/-- The base: the word shape with L = 0 is the three cells (0,0), (1,1), (0,1). -/
theorem stCount_base (s : ℕ → Bool) (j t u : ℕ) (ht : t ≤ 1) (hjt : j + t ≤ 3) (hu : u < 3) :
    stCount (wordShape s 0) (pathCell s 0) ![3 - j - t, j, t] u = cform s 0 u j t := by
  rw [B_base_shape s, pathCell_zero, B_base_card]
  simp only [cform, B_bitU_L0, B_bitR_L0]
  have hj : j ≤ 3 := by omega
  interval_cases t <;> interval_cases j <;> interval_cases u <;> first | omega | decide

theorem B_bitU_iff (s : ℕ → Bool) (L i : ℕ) :
    bitU s L i = true ↔ (1 ≤ i ∧ i ≤ L ∧ (s i).toNat = 0) := by
  unfold bitU
  cases s i <;> simp

theorem B_bitR_iff (s : ℕ → Bool) (L i : ℕ) :
    bitR s L i = true ↔ (1 ≤ i ∧ i ≤ L ∧ (s i).toNat = 1) := by
  unfold bitR
  cases s i <;> simp

theorem B_bU_R (s : ℕ → Bool) (L : ℕ) (hb : s (L + 1) = true) (i : ℕ) :
    bitU s (L + 1) i = true ↔ bitU s L i = true := by
  rw [B_bitU_iff, B_bitU_iff]
  by_cases hi : i = L + 1
  · subst hi
    rw [hb, Bool.toNat_true]
    constructor <;> intro h <;> omega
  · constructor <;> intro h <;> omega

theorem B_bU_U (s : ℕ → Bool) (L : ℕ) (hb : s (L + 1) = false) (i : ℕ) :
    bitU s (L + 1) i = true ↔ (bitU s L i = true ∨ i = L + 1) := by
  rw [B_bitU_iff, B_bitU_iff]
  by_cases hi : i = L + 1
  · subst hi
    rw [hb, Bool.toNat_false]
    constructor <;> intro h <;> omega
  · constructor <;> intro h <;> omega

theorem B_bR_R (s : ℕ → Bool) (L : ℕ) (hb : s (L + 1) = true) (i : ℕ) :
    bitR s (L + 1) i = true ↔ (bitR s L i = true ∨ i = L + 1) := by
  rw [B_bitR_iff, B_bitR_iff]
  by_cases hi : i = L + 1
  · subst hi
    rw [hb, Bool.toNat_true]
    constructor <;> intro h <;> omega
  · constructor <;> intro h <;> omega

theorem B_bR_U (s : ℕ → Bool) (L : ℕ) (hb : s (L + 1) = false) (i : ℕ) :
    bitR s (L + 1) i = true ↔ bitR s L i = true := by
  rw [B_bitR_iff, B_bitR_iff]
  by_cases hi : i = L + 1
  · subst hi
    rw [hb, Bool.toNat_false]
    constructor <;> intro h <;> omega
  · constructor <;> intro h <;> omega

theorem B_c00 (s : ℕ → Bool) (L j : ℕ) :
    cform s L 0 j 0 = (if j = 1 then 4 else 0) + (if bitU s L (j - 1) then 8 else 0) := rfl

theorem B_c10 (s : ℕ → Bool) (L j : ℕ) :
    cform s L 1 j 0 = (if j = L + 2 then 4 else 0) + (if bitR s L (L + 2 - j) then 8 else 0) :=
  rfl

theorem B_c20 (s : ℕ → Bool) (L j : ℕ) : cform s L 2 j 0 = 0 := rfl

theorem B_c01 (s : ℕ → Bool) (L j : ℕ) :
    cform s L 0 j 1 = (if j = 0 then 4 else 0) + (if bitU s L (j - 1) then 8 else 0) := rfl

theorem B_c11 (s : ℕ → Bool) (L j : ℕ) :
    cform s L 1 j 1 = (if j = L + 2 then 4 else 0) + (if j = L + 1 then 8 else 0) +
      (if bitR s L (L + 1 - j) then 8 else 0) := rfl

theorem B_c21 (s : ℕ → Bool) (L j : ℕ) :
    cform s L 2 j 1 =
      if (bitR s L L && (decide (j = 1) || decide (j = L + 1))) then 8 else 0 := rfl

theorem B_bitR_le (s : ℕ → Bool) (L i : ℕ) : bitR s L i = true → 1 ≤ i ∧ i ≤ L := by
  intro h
  have h' := (B_bitR_iff s L i).mp h
  exact ⟨h'.1, h'.2.1⟩

theorem B_bR_succU (s : ℕ → Bool) (L : ℕ) (hb : s (L + 1) = false) (i : ℕ) :
    bitR s (L + 1) i = bitR s L i := by
  have h := B_bR_U s L hb i
  cases h1 : bitR s (L + 1) i <;> cases h2 : bitR s L i <;> simp_all

theorem B_bR_succR (s : ℕ → Bool) (L : ℕ) (hb : s (L + 1) = true) (i : ℕ) :
    bitR s (L + 1) i = (bitR s L i || decide (i = L + 1)) := by
  have h := B_bR_R s L hb i
  cases h1 : bitR s (L + 1) i <;> cases h2 : bitR s L i <;> by_cases h3 : i = L + 1 <;>
    simp_all

theorem B_bitR_top (s : ℕ → Bool) (L : ℕ) (hb : s (L + 1) = true) :
    bitR s (L + 1) (L + 1) = true := by
  rw [B_bR_succR s L hb]
  simp

theorem B_cform_lt (s : ℕ → Bool) (L u j t : ℕ) : cform s L u j t < 16 := by
  simp only [cform, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  try simp only [B_bitU_iff, B_bitR_iff]
  (try split_ifs) <;> omega

theorem B_bnd0 (s : ℕ → Bool) (L j t : ℕ) (ht : t ≤ 1) (h : j + t = L + 4) :
    cform s (L + 1) 0 j t = 0 := by
  rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
  all_goals
    simp only [cform, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    try simp only [B_bitU_iff, B_bitR_iff]
    (try split_ifs) <;> omega

theorem B_bnd1 (s : ℕ → Bool) (L t : ℕ) (ht : t ≤ 1) : cform s (L + 1) 1 0 t = 0 := by
  rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
  · rw [B_c10, if_neg (show (0 : ℕ) ≠ L + 1 + 2 by omega),
      B_bitR_gt s (show L + 1 < L + 1 + 2 - 0 by omega)]
    all_goals rfl
  · rw [B_c11, if_neg (show (0 : ℕ) ≠ L + 1 + 2 by omega),
      if_neg (show (0 : ℕ) ≠ L + 1 + 1 by omega),
      B_bitR_gt s (show L + 1 < L + 1 + 1 - 0 by omega)]
    all_goals rfl

theorem B_bnd2 (s : ℕ → Bool) (L j : ℕ) : cform s (L + 1) 2 j 0 = 0 := rfl

theorem B_step_R0 (s : ℕ → Bool) (L j t : ℕ) (ht : t ≤ 1) (hb : s (L + 1) = true) :
    cform s L 0 j t % 16 = cform s (L + 1) 0 j t := by
  rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
  all_goals
    simp only [cform, B_bU_R s L hb, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    try simp only [B_bitU_iff, B_bitR_iff]
    (try split_ifs) <;> omega

theorem B_step_U0 (s : ℕ → Bool) (L j t : ℕ) (ht : t ≤ 1) (hb : s (L + 1) = false) :
    (cform s L 0 j t + 2 * cform s L 1 j t + 2 * cform s L 2 j t) % 16 =
      cform s (L + 1) 0 j t := by
  rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
  all_goals
    simp only [cform, B_bU_U s L hb, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    try simp only [B_bitU_iff, B_bitR_iff]
    (try split_ifs) <;> omega

theorem B_R1_t0 (s : ℕ → Bool) (L k : ℕ) (hb : s (L + 1) = true) :
    (2 * cform s L 0 k 0 + cform s L 1 k 0) % 16 = cform s (L + 1) 1 (k + 1) 0 := by
  rw [B_c00, B_c10, B_c10, show L + 1 + 2 - (k + 1) = L + 2 - k by omega, B_bR_succR s L hb]
  have hB := B_bitR_le s L (L + 2 - k)
  generalize bitR s L (L + 2 - k) = r at hB ⊢
  cases r
  · simp only [Bool.false_or, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
    (try split_ifs) <;> omega
  · have h2 := hB rfl
    simp only [Bool.true_or, eq_self_iff_true, ↓reduceIte]
    (try split_ifs) <;> omega

theorem B_R1_t1 (s : ℕ → Bool) (L k : ℕ) (hb : s (L + 1) = true) :
    (2 * cform s L 0 k 1 + cform s L 1 k 1) % 16 = cform s (L + 1) 1 (k + 1) 1 := by
  rw [B_c01, B_c11, B_c11, show L + 1 + 1 - (k + 1) = L + 1 - k by omega, B_bR_succR s L hb]
  have hB := B_bitR_le s L (L + 1 - k)
  generalize bitR s L (L + 1 - k) = r at hB ⊢
  cases r
  · simp only [Bool.false_or, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
    (try split_ifs) <;> omega
  · have h2 := hB rfl
    simp only [Bool.true_or, eq_self_iff_true, ↓reduceIte]
    (try split_ifs) <;> omega

theorem B_step_R1 (s : ℕ → Bool) (L j t : ℕ) (ht : t ≤ 1) (hj : 1 ≤ j)
    (hb : s (L + 1) = true) :
    (2 * cform s L 0 (j - 1) t + cform s L 1 (j - 1) t) % 16 = cform s (L + 1) 1 j t := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
  · exact B_R1_t0 s L k hb
  · exact B_R1_t1 s L k hb

theorem B_U1_t0 (s : ℕ → Bool) (L k : ℕ) (hb : s (L + 1) = false) :
    (cform s L 1 k 0 + 2 * cform s L 2 k 0) % 16 = cform s (L + 1) 1 (k + 1) 0 := by
  rw [B_c10, B_c10, B_c20, show L + 1 + 2 - (k + 1) = L + 2 - k by omega, B_bR_succU s L hb]
  (try split_ifs) <;> omega

theorem B_U1_t1 (s : ℕ → Bool) (L k : ℕ) (hb : s (L + 1) = false) :
    (cform s L 1 k 1 + 2 * cform s L 2 k 1) % 16 = cform s (L + 1) 1 (k + 1) 1 := by
  rw [B_c11, B_c11, B_c21, show L + 1 + 1 - (k + 1) = L + 1 - k by omega, B_bR_succU s L hb]
  have hB := B_bitR_le s L (L + 1 - k)
  generalize bitR s L (L + 1 - k) = r at hB ⊢
  cases r
  · simp only [Bool.false_eq_true, ↓reduceIte]
    (try split_ifs) <;> omega
  · have h2 := hB rfl
    simp only [eq_self_iff_true, ↓reduceIte]
    (try split_ifs) <;> omega

theorem B_step_U1 (s : ℕ → Bool) (L j t : ℕ) (ht : t ≤ 1) (hj : 1 ≤ j)
    (hb : s (L + 1) = false) :
    (cform s L 1 (j - 1) t + 2 * cform s L 2 (j - 1) t) % 16 = cform s (L + 1) 1 j t := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
  · exact B_U1_t0 s L k hb
  · exact B_U1_t1 s L k hb

theorem B_step_R2 (s : ℕ → Bool) (L j : ℕ) (hb : s (L + 1) = true) :
    (2 * cform s L 0 j 0 + 2 * cform s L 1 j 0 + cform s L 2 j 0) % 16 =
      cform s (L + 1) 2 j 1 := by
  rw [B_c00, B_c10, B_c20, B_c21, B_bitR_top s L hb]
  simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
  (try split_ifs) <;> omega

theorem B_step_U2 (s : ℕ → Bool) (L j : ℕ) (hb : s (L + 1) = false) :
    cform s L 2 j 0 % 16 = cform s (L + 1) 2 j 1 := by
  simp only [cform, B_bR_U s L hb, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  try simp only [B_bitU_iff, B_bitR_iff]
  (try split_ifs) <;> omega

theorem B_vec0 (x y z : ℕ) : (![x, y, z] : Fin 3 → ℕ) 0 = x := rfl

theorem B_vec1 (x y z : ℕ) : (![x, y, z] : Fin 3 → ℕ) 1 = y := rfl

theorem B_vec2 (x y z : ℕ) : (![x, y, z] : Fin 3 → ℕ) 2 = z := rfl

theorem B_wdec_0 (x y z : ℕ) : wdec ![x, y, z] 0 = ![x - 1, y, z] := by
  funext i
  fin_cases i <;> rfl

theorem B_wdec_1 (x y z : ℕ) : wdec ![x, y, z] 1 = ![x, y - 1, z] := by
  funext i
  fin_cases i <;> rfl

theorem B_wdec_2 (x y z : ℕ) : wdec ![x, y, z] 2 = ![x, y, z - 1] := by
  funext i
  fin_cases i <;> rfl

theorem B_succ_lab (s : ℕ → Bool) (L : ℕ) (w : Fin 3 → ℕ) (u : ℕ) (v : Fin 3)
    (hv : v.val = u) :
    stCount (wordShape s (L + 1)) (pathCell s (L + 1)) w u =
      if 1 ≤ w v then
        (Finset.range 3).sum (fun u' =>
          twt (s (L + 1)) u' u * stCount (wordShape s L) (pathCell s L) (wdec w v) u')
      else 0 := by
  subst hv
  exact stCount_succ s L w v

theorem stCount_mod (s : ℕ → Bool) (L j t u : ℕ) (ht : t ≤ 1) (hjt : j + t ≤ L + 3)
    (hu : u < 3) :
    stCount (wordShape s L) (pathCell s L) ![L + 3 - j - t, j, t] u % 16 = cform s L u j t := by
  induction L generalizing j t u with
  | zero =>
    rw [show 0 + 3 - j - t = 3 - j - t by omega, stCount_base s j t u ht (by omega) hu]
    exact Nat.mod_eq_of_lt (B_cform_lt s 0 u j t)
  | succ L ih =>
    interval_cases u
    · rw [B_succ_lab s L _ 0 0 rfl, B_vec0, B_wdec_0,
        show L + 1 + 3 - j - t - 1 = L + 3 - j - t by omega]
      split_ifs with hw
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have h0 := ih j t 0 ht (by omega) (by omega)
        have h1 := ih j t 1 ht (by omega) (by omega)
        have h2 := ih j t 2 ht (by omega) (by omega)
        cases hb : s (L + 1)
        · have key := B_step_U0 s L j t ht hb
          rw [show twt false 0 0 = 1 from rfl, show twt false 1 0 = 2 from rfl,
            show twt false 2 0 = 2 from rfl]
          omega
        · have key := B_step_R0 s L j t ht hb
          rw [show twt true 0 0 = 1 from rfl, show twt true 1 0 = 0 from rfl,
            show twt true 2 0 = 0 from rfl]
          omega
      · have := B_bnd0 s L j t ht (by omega)
        omega
    · rw [B_succ_lab s L _ 1 1 rfl, B_vec1, B_wdec_1]
      split_ifs with hw
      · rw [show L + 1 + 3 - j - t = L + 3 - (j - 1) - t by omega]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have h0 := ih (j - 1) t 0 ht (by omega) (by omega)
        have h1 := ih (j - 1) t 1 ht (by omega) (by omega)
        have h2 := ih (j - 1) t 2 ht (by omega) (by omega)
        cases hb : s (L + 1)
        · have key := B_step_U1 s L j t ht hw hb
          rw [show twt false 0 1 = 0 from rfl, show twt false 1 1 = 1 from rfl,
            show twt false 2 1 = 2 from rfl]
          omega
        · have key := B_step_R1 s L j t ht hw hb
          rw [show twt true 0 1 = 2 from rfl, show twt true 1 1 = 1 from rfl,
            show twt true 2 1 = 0 from rfl]
          omega
      · have hj0 : j = 0 := by omega
        subst hj0
        have := B_bnd1 s L t ht
        omega
    · rw [B_succ_lab s L _ 2 2 rfl, B_vec2, B_wdec_2]
      split_ifs with hw
      · obtain rfl : t = 1 := by omega
        rw [show L + 1 + 3 - j - 1 = L + 3 - j - 0 by omega, show (1 : ℕ) - 1 = 0 from rfl]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have h0 := ih j 0 0 (by omega) (by omega) (by omega)
        have h1 := ih j 0 1 (by omega) (by omega) (by omega)
        have h2 := ih j 0 2 (by omega) (by omega) (by omega)
        cases hb : s (L + 1)
        · have key := B_step_U2 s L j hb
          rw [show twt false 0 2 = 0 from rfl, show twt false 1 2 = 0 from rfl,
            show twt false 2 2 = 1 from rfl]
          omega
        · have key := B_step_R2 s L j hb
          rw [show twt true 0 2 = 2 from rfl, show twt true 1 2 = 2 from rfl,
            show twt true 2 2 = 1 from rfl]
          omega
      · have ht0 : t = 0 := by omega
        subst ht0
        have := B_bnd2 s L j
        omega

/-- INTERFACE. C-type residues. -/
theorem coeffC_mod (s : ℕ → Bool) (L a : ℕ) (ha : 1 ≤ a) (haL : a ≤ L) :
    qCoefficient (wordShape s L) 3 ![L + 2 - a, a + 1, 0] % 16 =
      if s a = s (L + 1 - a) then 8 else 0 := by
  rw [qCoefficient_eq_sum_stCount (wordShape s L) (pathCell s L) (pathCell_mem_wordShape s L)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h0 := stCount_mod s L (a + 1) 0 0 (by omega) (by omega) (by omega)
  have h1 := stCount_mod s L (a + 1) 0 1 (by omega) (by omega) (by omega)
  have h2 := stCount_mod s L (a + 1) 0 2 (by omega) (by omega) (by omega)
  have hw : L + 3 - (a + 1) - 0 = L + 2 - a := by omega
  rw [hw] at h0 h1 h2
  have e0 : cform s L 0 (a + 1) 0 = if s a then 0 else 8 := by
    show (if a + 1 = 1 then 4 else 0) + (if bitU s L (a + 1 - 1) then 8 else 0) = _
    rw [if_neg (show a + 1 ≠ 1 by omega), show a + 1 - 1 = a by omega,
      B_bitU_of s (L := L) (i := a) ha haL]
    cases s a <;> rfl
  have e1 : cform s L 1 (a + 1) 0 = if s (L + 1 - a) then 8 else 0 := by
    show (if a + 1 = L + 2 then 4 else 0) + (if bitR s L (L + 2 - (a + 1)) then 8 else 0) = _
    rw [if_neg (show a + 1 ≠ L + 2 by omega), show L + 2 - (a + 1) = L + 1 - a by omega,
      B_bitR_of s (L := L) (i := L + 1 - a) (by omega) (by omega)]
    cases s (L + 1 - a) <;> rfl
  have e2 : cform s L 2 (a + 1) 0 = 0 := rfl
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  cases hA : s a <;> cases hB : s (L + 1 - a) <;> simp [hA, hB] at h0 h1 ⊢ <;> omega

/-- INTERFACE. G-type residues. -/
theorem coeffG_mod (s : ℕ → Bool) (L a : ℕ) (ha : 1 ≤ a) (haL : a + 1 ≤ L) :
    qCoefficient (wordShape s L) 3 ![L + 1 - a, a + 1, 1] % 16 =
      if s a = s (L - a) then 8 else 0 := by
  rw [qCoefficient_eq_sum_stCount (wordShape s L) (pathCell s L) (pathCell_mem_wordShape s L)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h0 := stCount_mod s L (a + 1) 1 0 (by omega) (by omega) (by omega)
  have h1 := stCount_mod s L (a + 1) 1 1 (by omega) (by omega) (by omega)
  have h2 := stCount_mod s L (a + 1) 1 2 (by omega) (by omega) (by omega)
  have hw : L + 3 - (a + 1) - 1 = L + 1 - a := by omega
  rw [hw] at h0 h1 h2
  have e0 : cform s L 0 (a + 1) 1 = if s a then 0 else 8 := by
    show (if a + 1 = 0 then 4 else 0) + (if bitU s L (a + 1 - 1) then 8 else 0) = _
    rw [if_neg (show a + 1 ≠ 0 by omega), show a + 1 - 1 = a by omega,
      B_bitU_of s (L := L) (i := a) ha (by omega)]
    cases s a <;> rfl
  have e1 : cform s L 1 (a + 1) 1 = if s (L - a) then 8 else 0 := by
    show (if a + 1 = L + 2 then 4 else 0) + (if a + 1 = L + 1 then 8 else 0) +
      (if bitR s L (L + 1 - (a + 1)) then 8 else 0) = _
    rw [if_neg (show a + 1 ≠ L + 2 by omega), if_neg (show a + 1 ≠ L + 1 by omega),
      show L + 1 - (a + 1) = L - a by omega,
      B_bitR_of s (L := L) (i := L - a) (by omega) (by omega)]
    cases s (L - a) <;> rfl
  have e2 : cform s L 2 (a + 1) 1 = 0 := by
    show (if (bitR s L L && (decide (a + 1 = 1) || decide (a + 1 = L + 1))) = true
      then 8 else 0) = 0
    rw [decide_eq_false (show ¬ (a + 1 = 1) by omega),
      decide_eq_false (show ¬ (a + 1 = L + 1) by omega)]
    cases bitR s L L <;> rfl
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  cases hA : s a <;> cases hB : s (L - a) <;> simp [hA, hB] at h0 h1 ⊢ <;> omega

/-- INTERFACE. The coefficient that fixes the size. -/
theorem coeffC_one (s : ℕ → Bool) (L : ℕ) :
    qCoefficient (wordShape s L) 3 ![L + 2, 1, 0] % 16 = 4 := by
  rw [qCoefficient_eq_sum_stCount (wordShape s L) (pathCell s L) (pathCell_mem_wordShape s L)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h0 := stCount_mod s L 1 0 0 (by omega) (by omega) (by omega)
  have h1 := stCount_mod s L 1 0 1 (by omega) (by omega) (by omega)
  have h2 := stCount_mod s L 1 0 2 (by omega) (by omega) (by omega)
  have hw : L + 3 - 1 - 0 = L + 2 := by omega
  rw [hw] at h0 h1 h2
  have e0 : cform s L 0 1 0 = 4 := rfl
  have e1 : cform s L 1 1 0 = 0 := by
    show (if 1 = L + 2 then 4 else 0) + (if bitR s L (L + 2 - 1) then 8 else 0) = 0
    rw [if_neg (show 1 ≠ L + 2 by omega), B_bitR_gt s (show L < L + 2 - 1 by omega)]
    all_goals rfl
  have e2 : cform s L 2 1 0 = 0 := rfl
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  omega

/-! ## Section F (owner C). Translation, antipode, decoding, assembly -/

theorem cellShift_cellShift (v v' : Cell) (X : Finset Cell) :
    cellShift v (cellShift v' X) = cellShift (v.1 + v'.1, v.2 + v'.2) X := by
  unfold cellShift
  rw [Finset.image_image]
  congr 1
  funext x
  refine Prod.ext ?_ ?_
  · show (x.1 + v'.1) + v.1 = x.1 + (v.1 + v'.1)
    ring
  · show (x.2 + v'.2) + v.2 = x.2 + (v.2 + v'.2)
    ring

/-- Undoing the translation stays in D. -/
theorem C_unshift_mem (v : Cell) (D : Finset Cell) {y : Cell} (hy : y ∈ cellShift v D) :
    (y.1 - v.1, y.2 - v.2) ∈ D := by
  unfold cellShift at hy
  rw [Finset.mem_image] at hy
  obtain ⟨x, hx, hxy⟩ := hy
  have e : (y.1 - v.1, y.2 - v.2) = x := by
    rw [← hxy]
    exact Prod.ext (by show x.1 + v.1 - v.1 = x.1; ring) (by show x.2 + v.2 - v.2 = x.2; ring)
  rw [e]
  exact hx

/-- A translation-compatible bijection preserves semistandardness. -/
theorem C_ss_shift {S S' : Finset Cell} {m : ℕ} (v : Cell) (e : ↥S ≃ ↥S')
    (he : ∀ x : ↥S, (e x).val = (x.val.1 + v.1, x.val.2 + v.2)) (T : ↥S' → Fin (2 * m)) :
    semistandard T ↔ semistandard (fun x : ↥S => T (e x)) := by
  have h1 : ∀ x : ↥S, (e x).val.1 = x.val.1 + v.1 := fun x => congrArg Prod.fst (he x)
  have h2 : ∀ x : ↥S, (e x).val.2 = x.val.2 + v.2 := fun x => congrArg Prod.snd (he x)
  have g1 : ∀ y : ↥S', y.val.1 = (e.symm y).val.1 + v.1 := fun y => by
    have k := h1 (e.symm y)
    rwa [Equiv.apply_symm_apply] at k
  have g2 : ∀ y : ↥S', y.val.2 = (e.symm y).val.2 + v.2 := fun y => by
    have k := h2 (e.symm y)
    rwa [Equiv.apply_symm_apply] at k
  unfold semistandard
  constructor
  · rintro ⟨hr, hc⟩
    refine ⟨fun x y hxy hlt => ?_, fun x y hxy hlt => ?_⟩
    · have k1 := h1 x
      have k2 := h1 y
      have k3 := h2 x
      have k4 := h2 y
      exact hr (e x) (e y) (by omega) (by omega)
    · have k1 := h1 x
      have k2 := h1 y
      have k3 := h2 x
      have k4 := h2 y
      exact hc (e x) (e y) (by omega) (by omega)
  · rintro ⟨hr, hc⟩
    refine ⟨fun x y hxy hlt => ?_, fun x y hxy hlt => ?_⟩
    · have k1 := g1 x
      have k2 := g1 y
      have k3 := g2 x
      have k4 := g2 y
      have k := hr (e.symm x) (e.symm y) (by omega) (by omega)
      simpa only [Equiv.apply_symm_apply] using k
    · have k1 := g1 x
      have k2 := g1 y
      have k3 := g2 x
      have k4 := g2 y
      have k := hc (e.symm x) (e.symm y) (by omega) (by omega)
      simpa only [Equiv.apply_symm_apply] using k

/-- Any bijection preserves the content of a filling. -/
theorem C_hc_shift {S S' : Finset Cell} {m : ℕ} (e : ↥S ≃ ↥S') (T : ↥S' → Fin (2 * m))
    (w : Fin m → ℕ) : hasContent T w ↔ hasContent (fun x : ↥S => T (e x)) w := by
  have key : ∀ i : Fin m,
      (Finset.univ.filter (fun x : ↥S => (T (e x)).val / 2 = i.val)).card =
        (Finset.univ.filter (fun x : ↥S' => (T x).val / 2 = i.val)).card := by
    intro i
    exact Finset.card_equiv e (fun x => by simp)
  unfold hasContent
  exact ⟨fun h i => (key i).trans (h i), fun h i => (key i).symm.trans (h i)⟩

theorem qCoefficient_shift (v : Cell) (D : Finset Cell) (m : ℕ) (w : Fin m → ℕ) :
    qCoefficient (cellShift v D) m w = qCoefficient D m w := by
  obtain ⟨e, he⟩ : ∃ e : ↥D ≃ ↥(cellShift v D),
      ∀ x : ↥D, (e x).val = (x.val.1 + v.1, x.val.2 + v.2) :=
    ⟨{ toFun := fun x => ⟨(x.val.1 + v.1, x.val.2 + v.2),
          Finset.mem_image_of_mem (fun z : Cell => (z.1 + v.1, z.2 + v.2)) x.2⟩
       invFun := fun y => ⟨(y.val.1 - v.1, y.val.2 - v.2), C_unshift_mem v D y.2⟩
       left_inv := fun x => Subtype.ext (Prod.ext
          (by show x.val.1 + v.1 - v.1 = x.val.1; ring)
          (by show x.val.2 + v.2 - v.2 = x.val.2; ring))
       right_inv := fun y => Subtype.ext (Prod.ext
          (by show y.val.1 - v.1 + v.1 = y.val.1; ring)
          (by show y.val.2 - v.2 + v.2 = y.val.2; ring)) },
     fun x => rfl⟩
  rw [qCoefficient_eq_natCard, qCoefficient_eq_natCard]
  exact Nat.card_congr (Equiv.subtypeEquiv
    { toFun := fun T x => T (e x)
      invFun := fun T y => T (e.symm y)
      left_inv := fun T => funext fun y => by simp
      right_inv := fun T => funext fun x => by simp }
    (fun T => and_congr (C_ss_shift v e he T) (C_hc_shift e T w)))

theorem antipode_cellShift (v : Cell) (X : Finset Cell) :
    antipode (cellShift v X) = cellShift (-v.2, -v.1) (antipode X) := by
  unfold antipode cellShift
  rw [Finset.image_image, Finset.image_image]
  congr 1
  funext x
  refine Prod.ext ?_ ?_
  · show -(x.2 + v.2) = -x.2 + -v.2
    ring
  · show -(x.1 + v.1) = -x.1 + -v.1
    ring

/-- The antipode of a path cell, in terms of the path cell of the complementary word. -/
theorem C_antipode_pathCell (s : ℕ → Bool) (j : ℕ) :
    -(pathCell s j).2 = (pathCell (fun i => !s i) j).1 - 1 ∧
      -(pathCell s j).1 = (pathCell (fun i => !s i) j).2 - 1 := by
  induction j with
  | zero =>
    show -(1 : ℤ) = 0 - 1 ∧ -(0 : ℤ) = 1 - 1
    norm_num
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rcases C_pathCell_step s n with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · rcases C_pathCell_step (fun i => !s i) n with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
      · simp [a3] at b3
      · constructor <;> omega
    · rcases C_pathCell_step (fun i => !s i) n with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
      · constructor <;> omega
      · simp [a3] at b3

theorem antipode_wordShape (s : ℕ → Bool) (L : ℕ) :
    antipode (wordShape s L) = cellShift (-1, -1) (wordShape (fun i => !s i) L) := by
  ext z
  unfold antipode cellShift
  rw [Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_wordShape] at hy
    rcases hy with rfl | rfl | ⟨j, hj, rfl⟩
    · refine ⟨(1, 1), ?_, ?_⟩
      · rw [mem_wordShape]
        exact Or.inr (Or.inl rfl)
      · show ((1 : ℤ) + -1, (1 : ℤ) + -1) = (-(0 : ℤ), -(0 : ℤ))
        norm_num
    · refine ⟨(0, 0), ?_, ?_⟩
      · rw [mem_wordShape]
        exact Or.inl rfl
      · show ((0 : ℤ) + -1, (0 : ℤ) + -1) = (-(1 : ℤ), -(1 : ℤ))
        norm_num
    · refine ⟨pathCell (fun i => !s i) j, ?_, ?_⟩
      · rw [mem_wordShape]
        exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
      · obtain ⟨e1, e2⟩ := C_antipode_pathCell s j
        refine Prod.ext ?_ ?_
        · show (pathCell (fun i => !s i) j).1 + -1 = -(pathCell s j).2
          omega
        · show (pathCell (fun i => !s i) j).2 + -1 = -(pathCell s j).1
          omega
  · rintro ⟨y, hy, rfl⟩
    rw [mem_wordShape] at hy
    rcases hy with rfl | rfl | ⟨j, hj, rfl⟩
    · refine ⟨(1, 1), ?_, ?_⟩
      · rw [mem_wordShape]
        exact Or.inr (Or.inl rfl)
      · show (-(1 : ℤ), -(1 : ℤ)) = ((0 : ℤ) + -1, (0 : ℤ) + -1)
        norm_num
    · refine ⟨(0, 0), ?_, ?_⟩
      · rw [mem_wordShape]
        exact Or.inl rfl
      · show (-(0 : ℤ), -(0 : ℤ)) = ((1 : ℤ) + -1, (1 : ℤ) + -1)
        norm_num
    · refine ⟨pathCell s j, ?_, ?_⟩
      · rw [mem_wordShape]
        exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
      · obtain ⟨e1, e2⟩ := C_antipode_pathCell s j
        refine Prod.ext ?_ ?_
        · show -(pathCell s j).2 = (pathCell (fun i => !s i) j).1 + -1
          omega
        · show -(pathCell s j).1 = (pathCell (fun i => !s i) j).2 + -1
          omega

theorem antipode_shift_wordShape (s : ℕ → Bool) (L : ℕ) (v : Cell) :
    antipode (cellShift v (wordShape s L)) =
      cellShift (-1 - v.2, -1 - v.1) (wordShape (fun i => !s i) L) := by
  rw [antipode_cellShift, antipode_wordShape, cellShift_cellShift]
  congr 1
  refine Prod.ext ?_ ?_
  · show -v.2 + -1 = -1 - v.2
    ring
  · show -v.1 + -1 = -1 - v.1
    ring

theorem wordShape_congr {s s' : ℕ → Bool} {L : ℕ} (h : ∀ i, 1 ≤ i → i ≤ L → s i = s' i) :
    wordShape s L = wordShape s' L := by
  have hp : ∀ j, j ≤ L → pathCell s j = pathCell s' j := by
    intro j
    induction j with
    | zero =>
      intro _
      rfl
    | succ n ih =>
      intro hn
      rw [pathCell_succ, pathCell_succ, ih (by omega), h (n + 1) (by omega) hn]
  ext z
  rw [mem_wordShape, mem_wordShape]
  constructor
  · rintro (h0 | h0 | ⟨j, hj, rfl⟩)
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr ⟨j, hj, (hp j hj).symm⟩)
  · rintro (h0 | h0 | ⟨j, hj, rfl⟩)
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr ⟨j, hj, hp j hj⟩)

theorem sameShape_shift (v v' : Cell) (X : Finset Cell) :
    sameShape (cellShift v X) (cellShift v' X) := by
  refine ⟨v.1 - v'.1, v.2 - v'.2, ?_⟩
  show cellShift v X = cellShift (v.1 - v'.1, v.2 - v'.2) (cellShift v' X)
  rw [cellShift_cellShift]
  congr 1
  refine Prod.ext ?_ ?_
  · show v.1 = v.1 - v'.1 + v'.1
    ring
  · show v.2 = v.2 - v'.2 + v'.2
    ring

theorem qCoefficient_card {D : Finset Cell} {m : ℕ} {w : Fin m → ℕ}
    (h : qCoefficient D m w ≠ 0) : Finset.univ.sum w = D.card := by
  rw [qCoefficient_eq_natCard] at h
  rcases isEmpty_or_nonempty {T : ↥D → Fin (2 * m) // semistandard T ∧ hasContent T w} with
    hE | ⟨⟨T, -, hT⟩⟩
  · exact (h Nat.card_of_isEmpty).elim
  · unfold hasContent at hT
    obtain ⟨g, hg⟩ : ∃ g : ↥D → Fin m, ∀ x, (g x).val = (T x).val / 2 :=
      ⟨fun x => ⟨(T x).val / 2, by have := (T x).isLt; omega⟩, fun x => rfl⟩
    have hfib : (Finset.univ : Finset ↥D).card =
        Finset.univ.sum (fun b : Fin m => (Finset.univ.filter (fun a : ↥D => g a = b)).card) :=
      Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (g x))
    have hb : ∀ b : Fin m, (Finset.univ.filter (fun a : ↥D => g a = b)).card = w b := by
      intro b
      rw [← hT b]
      congr 1
      apply Finset.filter_congr
      intro x _
      rw [Fin.ext_iff, hg]
    calc Finset.univ.sum w
        = Finset.univ.sum (fun b : Fin m => (Finset.univ.filter (fun a : ↥D => g a = b)).card) :=
          Finset.sum_congr rfl (fun b _ => (hb b).symm)
      _ = (Finset.univ : Finset ↥D).card := hfib.symm
      _ = D.card := by rw [Finset.card_univ, Fintype.card_coe]

theorem ite8_iff {p q : Prop} [Decidable p] [Decidable q]
    (h : (if p then (8 : ℕ) else 0) = if q then 8 else 0) : (p ↔ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

/-- Equal truth values of x = y and x' = y' give equal agreement bits. -/
theorem C_beq_of_iff (x y x' y' : Bool) (h : x = y ↔ x' = y') : (x == x') = (y == y') := by
  revert h
  cases x <;> cases y <;> cases x' <;> cases y' <;> decide

/-- The chain lemma: the two families of equalities determine a word up to complement. -/
theorem decode_word (s s' : ℕ → Bool) (L : ℕ)
    (h1 : ∀ a, 1 ≤ a → a ≤ L → (s a = s (L + 1 - a) ↔ s' a = s' (L + 1 - a)))
    (h2 : ∀ a, 1 ≤ a → a + 1 ≤ L → (s a = s (L - a) ↔ s' a = s' (L - a))) :
    (∀ i, 1 ≤ i → i ≤ L → s i = s' i) ∨ (∀ i, 1 ≤ i → i ≤ L → s i = !s' i) := by
  have key : ∀ i, 1 ≤ i → i ≤ L → (s i == s' i) = (s 1 == s' 1) := by
    intro i
    induction i with
    | zero =>
      intro hi _
      omega
    | succ n ih =>
      intro _ hiL
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        rfl
      · have e1 := C_beq_of_iff _ _ _ _ (h1 (n + 1) (by omega) hiL)
        have e2 := C_beq_of_iff _ _ _ _ (h2 n (by omega) (by omega))
        have e3 : L + 1 - (n + 1) = L - n := by omega
        rw [e3] at e1
        rw [e1, ← e2]
        exact ih (by omega) (by omega)
  cases hc : (s 1 == s' 1)
  · right
    intro i hi hiL
    have hk := key i hi hiL
    rw [hc] at hk
    revert hk
    cases s i <;> cases s' i <;> decide
  · left
    intro i hi hiL
    have hk := key i hi hiL
    rw [hc] at hk
    revert hk
    cases s i <;> cases s' i <;> decide

/-- INTERFACE. The main theorem, assembled from the lemmas above. -/
theorem solves_main : MainStmt := by
  unfold MainStmt
  intro D E hD hE hQ
  obtain ⟨s, L, v, rfl⟩ := frayed_eq_shift_wordShape hD
  obtain ⟨s', L', v', rfl⟩ := frayed_eq_shift_wordShape hE
  have hW : ∀ (m : ℕ) (w : Fin m → ℕ),
      qCoefficient (wordShape s L) m w = qCoefficient (wordShape s' L') m w := by
    intro m w
    have h := hQ m w
    rwa [qCoefficient_shift, qCoefficient_shift] at h
  have hLL : L' = L := by
    have h1 := coeffC_one s L
    have h2 : qCoefficient (wordShape s' L') 3 ![L + 2, 1, 0] ≠ 0 := by
      rw [← hW]
      intro h0
      rw [h0] at h1
      simp at h1
    have h3 := qCoefficient_card h2
    simp [card_wordShape, Fin.sum_univ_three] at h3
    omega
  rw [hLL] at hW ⊢
  have h1 : ∀ a, 1 ≤ a → a ≤ L → (s a = s (L + 1 - a) ↔ s' a = s' (L + 1 - a)) := by
    intro a ha haL
    have e1 := coeffC_mod s L a ha haL
    have e2 := coeffC_mod s' L a ha haL
    rw [hW] at e1
    exact ite8_iff (e1.symm.trans e2)
  have h2 : ∀ a, 1 ≤ a → a + 1 ≤ L → (s a = s (L - a) ↔ s' a = s' (L - a)) := by
    intro a ha haL
    have e1 := coeffG_mod s L a ha haL
    have e2 := coeffG_mod s' L a ha haL
    rw [hW] at e1
    exact ite8_iff (e1.symm.trans e2)
  rcases decode_word s s' L h1 h2 with h | h
  · left
    rw [wordShape_congr h]
    exact sameShape_shift v v' (wordShape s' L)
  · right
    rw [antipode_shift_wordShape, wordShape_congr (s' := fun i => !s' i) h]
    exact sameShape_shift _ _ _

end Proof2107

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_14212.main := Proof2107.solves_main
