import OMAStatements.S_oeis_a219500

/-!
Proof of Hardin's quintic and of Barker's g.f. and recurrence for A219500 (the number of n X 6
arrays of neighbourhood minima of sorted 0..1 n X 6 arrays).

Outline.
* A sorted array is a staircase: a one has ones below it in its column (`col_up`) and ones to
  its left in its row (`row_prefix`). So `A = stairArr m` for a monotone `m : Fin n → Fin 7`,
  `m i` being the number of ones of row `i` (`sorted_stairArr`); every staircase of a monotone
  `m` is sorted (`stairArr_sorted`), and `stairArr` is injective.
* The neighbourhood minimum of `stairArr m` is `stairArr (psiT 6 m)` (`nbhdMin_stairArr`): row
  `i` keeps `min (m (i - 1)) (fv (m i))` ones, the row above the top one counting as full, and
  `fv = (0, 0, 1, 2, 3, 4, 6)` is the effect of the right neighbour. Hence `a n` counts the
  words `psiT 6 m`, `m` monotone.
* Those words are the ones accepted by a 12-state automaton reading the rows from the top; a
  state is the set of values of the last `m i` still possible (`allowed`; state 11 is the empty
  set). `autNext_spec` and `autStart_spec` check its tables against the definition. Removing the
  first letter gives `accCount (L + 1) q = Sum_c accCount L (autNext q c)` and
  `a (L + 1) = Sum_c accCount L (autStart c)`.
* For `L ≥ 3`, `120 * accCount L q` is a quintic in `L` (`statePoly`), by induction on `L` from
  the coefficient identities `step_facts` and the values at `L = 3`. Summing over the first
  letter gives `120 a(L + 1) = L^5 + 10 L^4 + 95 L^3 + 530 L^2 + 1164 L - 1320` for `L ≥ 3`,
  which is Hardin's formula for `n = L + 1 > 3`. The g.f. and the recurrence follow from it and
  from `a 1 = 6`, `a 2 = 11`, `a 3 = 35`.
* `controls` proves the entry's first ten terms 6, 11, 35, 88, 179, 325, 550, 885, 1369, 2050.
-/

namespace OMA.Helpers

open OMA.S_oeis_a219500 Finset

theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

theorem fin2_lt : ∀ x y : Fin 2, x < y ↔ x = 0 ∧ y = 1 := by decide

theorem fin2_one_le : ∀ x : Fin 2, 1 ≤ x ↔ x = 1 := by decide

theorem fin2_ne : (0 : Fin 2) ≠ 1 := by decide

theorem fin2_val_le : ∀ x y : Fin 2, (x = 1 → y = 1) → x.val ≤ y.val := by decide

theorem lex_lt_iff' {m : ℕ} (x y : Fin m → Fin 2) :
    toLex x < toLex y ↔ ∃ i, (∀ j, j < i → x j = y j) ∧ x i < y i := Iff.rfl

/-- In a sorted array, a one in column `j` has ones below it. -/
theorem col_up {n : ℕ} {A : Fin n → Fin 6 → Fin 2} (hA : Sorted A) :
    ∀ (j : Fin 6) (i i' : Fin n), i < i' → A i j = 1 → A i' j = 1 := by
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
  intro i i' hii' hij
  by_contra hne
  have h0 : A i' j = 0 := (fin2_cases _).resolve_right hne
  have hrow : toLex (A i) ≤ toLex (A i') := hA.1 hii'.le
  have hne' : A i ≠ A i' := by
    intro h
    rw [h, h0] at hij
    exact fin2_ne hij
  obtain ⟨j0, hj0eq, hj0lt⟩ :=
    (lex_lt_iff' _ _).mp (lt_of_le_of_ne hrow (fun h => hne' (toLex_inj.mp h)))
  have hA0 : A i j0 = 0 ∧ A i' j0 = 1 := (fin2_lt _ _).mp hj0lt
  have hj0j : j0 < j := by
    rcases lt_trichotomy j0 j with h | h | h
    · exact h
    · subst h
      rw [hij] at hA0
      exact absurd hA0.1.symm fin2_ne
    · have : A i j = A i' j := hj0eq j h
      rw [hij, h0] at this
      exact absurd this.symm fin2_ne
  have hcol : toLex (fun l => A l j) ≤ toLex (fun l => A l j0) := hA.2 hj0j.le
  have hne2 : (fun l => A l j) ≠ (fun l => A l j0) := by
    intro h
    have : A i j = A i j0 := congrFun h i
    rw [hij, hA0.1] at this
    exact fin2_ne this.symm
  obtain ⟨i1, hi1eq, hi1lt⟩ :=
    (lex_lt_iff' _ _).mp (lt_of_le_of_ne hcol (fun h => hne2 (toLex_inj.mp h)))
  have hB : A i1 j = 0 ∧ A i1 j0 = 1 := (fin2_lt _ _).mp hi1lt
  have hi1i : i1 < i := by
    rcases lt_trichotomy i1 i with h | h | h
    · exact h
    · subst h
      rw [hij] at hB
      exact (fin2_ne hB.1.symm).elim
    · have : A i j = A i j0 := hi1eq i h
      rw [hij, hA0.1] at this
      exact (fin2_ne this.symm).elim
  have := ih j0 hj0j i1 i hi1i hB.2
  rw [hA0.1] at this
  exact fin2_ne this

/-- In a sorted array, a one in column `j` has ones to its left. -/
theorem row_prefix {n : ℕ} {A : Fin n → Fin 6 → Fin 2} (hA : Sorted A) :
    ∀ (i : Fin n) (j j' : Fin 6), j' < j → A i j = 1 → A i j' = 1 := by
  intro i j j' hjj' hij
  by_contra hne
  have h0 : A i j' = 0 := (fin2_cases _).resolve_right hne
  have hcol : toLex (fun l => A l j) ≤ toLex (fun l => A l j') := hA.2 hjj'.le
  have hne2 : (fun l => A l j) ≠ (fun l => A l j') := by
    intro h
    have : A i j = A i j' := congrFun h i
    rw [hij, h0] at this
    exact fin2_ne this.symm
  obtain ⟨i1, hi1eq, hi1lt⟩ :=
    (lex_lt_iff' _ _).mp (lt_of_le_of_ne hcol (fun h => hne2 (toLex_inj.mp h)))
  have hB : A i1 j = 0 ∧ A i1 j' = 1 := (fin2_lt _ _).mp hi1lt
  have hi1i : i1 < i := by
    rcases lt_trichotomy i1 i with h | h | h
    · exact h
    · subst h
      rw [hij] at hB
      exact (fin2_ne hB.1.symm).elim
    · have : A i j = A i j' := hi1eq i h
      rw [hij, h0] at this
      exact (fin2_ne this.symm).elim
  have := col_up hA j' i1 i hi1i hB.2
  rw [h0] at this
  exact fin2_ne this

/-- The staircase array: row `i` has ones exactly in its first `m i` columns. -/
def stairArr {n : ℕ} (m : Fin n → Fin 7) : Fin n → Fin 6 → Fin 2 :=
  fun i j => if j.val < (m i).val then 1 else 0

/-- The number of ones of a row. -/
def rowOnes (r : Fin 6 → Fin 2) : Fin 7 :=
  ⟨(r 0).val + (r 1).val + (r 2).val + (r 3).val + (r 4).val + (r 5).val, by
    have := (r 0).isLt; have := (r 1).isLt; have := (r 2).isLt; have := (r 3).isLt
    have := (r 4).isLt; have := (r 5).isLt; omega⟩

theorem row_stairArr : ∀ r : Fin 6 → Fin 2,
    (∀ j j' : Fin 6, j' < j → r j = 1 → r j' = 1) →
      ∀ j : Fin 6, r j = if j.val < (rowOnes r).val then 1 else 0 := by
  decide +kernel

theorem rowOnes_mono (r r' : Fin 6 → Fin 2) (h : ∀ j, r j = 1 → r' j = 1) :
    rowOnes r ≤ rowOnes r' := by
  have h0 := fin2_val_le _ _ (h 0)
  have h1 := fin2_val_le _ _ (h 1)
  have h2 := fin2_val_le _ _ (h 2)
  have h3 := fin2_val_le _ _ (h 3)
  have h4 := fin2_val_le _ _ (h 4)
  have h5 := fin2_val_le _ _ (h 5)
  show (r 0).val + (r 1).val + (r 2).val + (r 3).val + (r 4).val + (r 5).val ≤
    (r' 0).val + (r' 1).val + (r' 2).val + (r' 3).val + (r' 4).val + (r' 5).val
  omega

theorem sorted_stairArr {n : ℕ} {A : Fin n → Fin 6 → Fin 2} (hA : Sorted A) :
    ∃ m : Fin n → Fin 7, Monotone m ∧ A = stairArr m := by
  refine ⟨fun i => rowOnes (A i), ?_, ?_⟩
  · intro i i' h
    rcases h.lt_or_eq with h | h
    · exact rowOnes_mono _ _ (fun j => col_up hA j i i' h)
    · rw [h]
  · funext i j
    exact row_stairArr (A i) (row_prefix hA i) j

theorem stairArr_sorted {n : ℕ} {m : Fin n → Fin 7} (hm : Monotone m) :
    Sorted (stairArr m) := by
  constructor
  · intro i i' h
    show toLex (stairArr m i) ≤ toLex (stairArr m i')
    apply Pi.toLex_monotone
    intro j
    have := Fin.le_def.mp (hm h)
    simp only [stairArr]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact Fin.zero_le _
    · exact le_rfl
  · intro j j' h
    show toLex (fun i => stairArr m i j') ≤ toLex (fun i => stairArr m i j)
    apply Pi.toLex_monotone
    intro i
    have := Fin.le_def.mp h
    simp only [stairArr]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact Fin.zero_le _
    · exact le_rfl

theorem stairArr_injective : ∀ x y : Fin 7,
    (∀ j : Fin 6, (if j.val < x.val then (1 : Fin 2) else 0) =
      (if j.val < y.val then (1 : Fin 2) else 0)) → x = y := by
  decide +kernel

theorem stairArr_inj {n : ℕ} {m m' : Fin n → Fin 7} (h : stairArr m = stairArr m') :
    m = m' := by
  funext i
  exact stairArr_injective (m i) (m' i) (fun j => congrFun (congrFun h i) j)

/-- A row with `x` leading ones keeps `fv x` ones when each entry is replaced by the minimum of
itself and its left and right neighbours. -/
def fv : Fin 7 → Fin 7 := ![0, 0, 1, 2, 3, 4, 6]

theorem fv_spec : ∀ (x : Fin 7) (j : Fin 6),
    j.val < (fv x).val ↔ (j.val < x.val ∧ (j.val = 5 ∨ j.val + 1 < x.val)) := by
  decide +kernel

/-- The staircase of neighbourhood minima: row `i` keeps `min (m (i - 1)) (fv (m i))` ones,
where the row above row 0 is given the length `t`. -/
def psiT {n : ℕ} (t : Fin 7) (m : Fin n → Fin 7) (i : Fin n) : Fin 7 :=
  min ((Fin.cons t m : Fin (n + 1) → Fin 7) (Fin.castSucc i)) (fv (m i))

theorem nbhdMin_eq_one {n : ℕ} (A : Fin n → Fin 6 → Fin 2) (i : Fin n) (j : Fin 6) :
    nbhdMin A i j = 1 ↔ ∀ p : Fin n × Fin 6, Near i j p → A p.1 p.2 = 1 := by
  unfold nbhdMin
  rw [← fin2_one_le, Finset.le_inf_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, fin2_one_le]

theorem stairArr_eq_one {n : ℕ} (m : Fin n → Fin 7) (i : Fin n) (j : Fin 6) :
    stairArr m i j = 1 ↔ j.val < (m i).val := by
  unfold stairArr
  split_ifs with h
  · simp [h]
  · simp [h]

theorem erode_iff {n : ℕ} {m : Fin n → Fin 7} (hm : Monotone m) (i : Fin n) (j : Fin 6) :
    (∀ p : Fin n × Fin 6, Near i j p → p.2.val < (m p.1).val) ↔
      j.val < (psiT 6 m i).val := by
  unfold psiT
  rw [Fin.coe_min, lt_min_iff]
  constructor
  · intro h
    have hself : j.val < (m i).val := h (i, j) (Or.inl ⟨rfl, rfl⟩)
    have hright : j.val = 5 ∨ j.val + 1 < (m i).val := by
      by_cases h5 : j.val = 5
      · exact Or.inl h5
      · right
        have := h (i, ⟨j.val + 1, by omega⟩) (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
        simpa using this
    refine ⟨?_, ?_⟩
    · by_cases hi : i.val = 0
      · have : (Fin.castSucc i : Fin (n + 1)) = 0 := Fin.ext (by simp [hi])
        rw [this, Fin.cons_zero]
        exact j.isLt
      · have hp := h (⟨i.val - 1, by omega⟩, j)
          (Or.inr (Or.inr ⟨rfl, Or.inl (by simp; omega)⟩))
        have : (Fin.castSucc i : Fin (n + 1)) = Fin.succ ⟨i.val - 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [this, Fin.cons_succ]
        simpa using hp
    · exact (fv_spec (m i) j).mpr ⟨hself, hright⟩
  · rintro ⟨hprev, hfv⟩
    obtain ⟨hself, hright⟩ := (fv_spec (m i) j).mp hfv
    intro p hp
    unfold Near at hp
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · rw [h1, h2]
      exact hself
    · rw [h1]
      omega
    · rw [h1]
      have := p.2.isLt
      omega
    · have : (Fin.castSucc i : Fin (n + 1)) = Fin.succ p.1 := Fin.ext (by simp; omega)
      rw [this, Fin.cons_succ] at hprev
      rw [h1]
      exact hprev
    · have hle : m i ≤ m p.1 := hm (Fin.le_def.mpr (by omega))
      have := Fin.le_def.mp hle
      rw [h1]
      omega

theorem nbhdMin_stairArr {n : ℕ} {m : Fin n → Fin 7} (hm : Monotone m) :
    nbhdMin (stairArr m) = stairArr (psiT 6 m) := by
  funext i j
  have key : nbhdMin (stairArr m) i j = 1 ↔ stairArr (psiT 6 m) i j = 1 := by
    rw [nbhdMin_eq_one, stairArr_eq_one, ← erode_iff hm]
    simp only [stairArr_eq_one]
  rcases fin2_cases (nbhdMin (stairArr m) i j) with h | h <;>
    rcases fin2_cases (stairArr (psiT 6 m) i j) with h' | h'
  · rw [h, h']
  · rw [h'] at key
    rw [key.mpr rfl] at h
    exact absurd h.symm fin2_ne
  · rw [h] at key
    rw [key.mp rfl] at h'
    exact absurd h' fin2_ne.symm
  · rw [h, h']

theorem psiT_cons {L : ℕ} (t s : Fin 7) (m : Fin L → Fin 7) :
    psiT t (Fin.cons s m : Fin (L + 1) → Fin 7) = Fin.cons (min t (fv s)) (psiT s m) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [psiT]
  | succ k => simp only [psiT, Fin.cons_succ, Fin.castSucc_succ]

theorem mono_cons {β : Type*} [Preorder β] {n : ℕ} (x : β) (f : Fin n → β) :
    Monotone (Fin.cons x f : Fin (n + 1) → β) ↔ (∀ i, x ≤ f i) ∧ Monotone f := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · simpa using h (Fin.zero_le i.succ)
    · simpa using h (Fin.succ_le_succ_iff.mpr hij)
  · rintro ⟨h1, h2⟩ i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact le_rfl
      | succ j => simpa using h1 j
    | succ i =>
      cases j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ j => simpa using h2 (Fin.succ_le_succ_iff.mp hij)

theorem mono_cons2 {L : ℕ} (t s : Fin 7) (m : Fin L → Fin 7) :
    Monotone (Fin.cons t (Fin.cons s m : Fin (L + 1) → Fin 7) : Fin (L + 2) → Fin 7) ↔
      t ≤ s ∧ Monotone (Fin.cons s m : Fin (L + 1) → Fin 7) := by
  rw [mono_cons]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by simpa using h1 0, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, h2⟩
    have := h2 (Fin.zero_le i)
    rw [Fin.cons_zero] at this
    exact le_trans h1 this

/-- The states of the automaton: the set of lengths the last row read may have. State 11 is the
empty set. -/
def allowed : Fin 12 → Fin 7 → Bool := ![
  ![true, true, false, false, false, false, false],
  ![false, false, true, false, false, false, false],
  ![false, false, false, true, false, false, false],
  ![false, false, false, false, true, false, false],
  ![false, false, false, false, false, true, false],
  ![false, false, false, false, false, false, true],
  ![true, true, true, true, true, true, true],
  ![false, false, true, true, true, true, true],
  ![false, false, false, true, true, true, true],
  ![false, false, false, false, true, true, true],
  ![false, false, false, false, false, true, true],
  ![false, false, false, false, false, false, false]]

/-- The transitions of the automaton. -/
def autNext : Fin 12 → Fin 7 → Fin 12 := ![
  ![6, 7, 11, 11, 11, 11, 11],
  ![11, 1, 8, 11, 11, 11, 11],
  ![11, 11, 2, 9, 11, 11, 11],
  ![11, 11, 11, 3, 10, 11, 11],
  ![11, 11, 11, 11, 4, 5, 11],
  ![11, 11, 11, 11, 11, 11, 5],
  ![6, 7, 8, 9, 10, 5, 5],
  ![11, 1, 8, 9, 10, 5, 5],
  ![11, 11, 2, 9, 10, 5, 5],
  ![11, 11, 11, 3, 10, 5, 5],
  ![11, 11, 11, 11, 4, 5, 5],
  ![11, 11, 11, 11, 11, 11, 11]]

/-- The state after the first letter. -/
def autStart : Fin 7 → Fin 12 := ![0, 1, 2, 3, 4, 11, 5]

theorem autNext_spec : ∀ (q : Fin 12) (c s : Fin 7),
    allowed (autNext q c) s = true ↔
      ∃ t, allowed q t = true ∧ t ≤ s ∧ min t (fv s) = c := by
  decide +kernel

theorem autStart_spec : ∀ c s : Fin 7, allowed (autStart c) s = true ↔ fv s = c := by
  decide +kernel

theorem nonempty_spec : ∀ q : Fin 12, (∃ t, allowed q t = true) ↔ q ≠ 11 := by
  decide +kernel

theorem min_six : ∀ x : Fin 7, min 6 x = x := by decide

/-- `w` is the word of neighbourhood minima of some monotone continuation of a row length
allowed by the state `q`. -/
def Accepts {L : ℕ} (q : Fin 12) (w : Fin L → Fin 7) : Prop :=
  ∃ t, allowed q t = true ∧
    ∃ m : Fin L → Fin 7, Monotone (Fin.cons t m : Fin (L + 1) → Fin 7) ∧ psiT t m = w

theorem accepts_cons {L : ℕ} (q : Fin 12) (c : Fin 7) (w : Fin L → Fin 7) :
    Accepts q (Fin.cons c w : Fin (L + 1) → Fin 7) ↔ Accepts (autNext q c) w := by
  unfold Accepts
  constructor
  · rintro ⟨t, ht, m, hmono, hpsi⟩
    rw [← Fin.cons_self_tail m] at hmono hpsi
    rw [psiT_cons, Fin.cons_inj] at hpsi
    rw [mono_cons2] at hmono
    exact ⟨m 0, (autNext_spec q c (m 0)).mpr ⟨t, ht, hmono.1, hpsi.1⟩, Fin.tail m, hmono.2,
      hpsi.2⟩
  · rintro ⟨s, hs, m', hmono, hpsi⟩
    obtain ⟨t, ht, hts, hc⟩ := (autNext_spec q c s).mp hs
    refine ⟨t, ht, Fin.cons s m', (mono_cons2 t s m').mpr ⟨hts, hmono⟩, ?_⟩
    rw [psiT_cons, hc, hpsi]

theorem accepts_nil (q : Fin 12) (w : Fin 0 → Fin 7) : Accepts q w ↔ q ≠ 11 := by
  rw [← nonempty_spec]
  unfold Accepts
  constructor
  · rintro ⟨t, ht, -⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    refine ⟨t, ht, w, ?_, funext (fun i => Fin.elim0 i)⟩
    intro x y _
    have hx := x.isLt
    have hy := y.isLt
    rw [show x = y from Fin.ext (by omega)]

theorem image_iff {L : ℕ} (b : Fin (L + 1) → Fin 7) :
    (∃ m : Fin (L + 1) → Fin 7, Monotone m ∧ psiT 6 m = b) ↔
      Accepts (autStart (b 0)) (Fin.tail b) := by
  constructor
  · rintro ⟨m, hmono, hpsi⟩
    rw [← Fin.cons_self_tail m] at hmono hpsi
    rw [← Fin.cons_self_tail b, psiT_cons, Fin.cons_inj, min_six] at hpsi
    exact ⟨m 0, (autStart_spec _ _).mpr hpsi.1, Fin.tail m, hmono, hpsi.2⟩
  · rintro ⟨s, hs, m', hmono, hpsi⟩
    refine ⟨Fin.cons s m', hmono, ?_⟩
    rw [psiT_cons, hpsi, min_six, (autStart_spec _ _).mp hs, Fin.cons_self_tail]

/-- The number of words of length `L` accepted from the state `q`. -/
noncomputable def accCount (L : ℕ) (q : Fin 12) : ℕ := by
  classical
  exact ∑ w : Fin L → Fin 7, if Accepts q w then 1 else 0

theorem accCount_zero (q : Fin 12) : accCount 0 q = if q = 11 then 0 else 1 := by
  classical
  unfold accCount
  rw [Fintype.sum_unique]
  by_cases h : q = 11
  · rw [if_pos h, if_neg]
    rw [accepts_nil]
    exact fun h' => h' h
  · rw [if_neg h, if_pos]
    rw [accepts_nil]
    exact h

theorem accCount_succ (L : ℕ) (q : Fin 12) :
    accCount (L + 1) q = ∑ c : Fin 7, accCount L (autNext q c) := by
  classical
  unfold accCount
  rw [Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 7).symm _
    (fun x => if Accepts q (Fin.cons x.1 x.2 : Fin (L + 1) → Fin 7) then 1 else 0)
    (fun w => by simp), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun w _ => ?_
  exact if_congr (accepts_cons q c w) rfl rfl

theorem stairArr_mem {n : ℕ} (b : Fin n → Fin 7) (hb : ∃ m, Monotone m ∧ psiT 6 m = b) :
    ∃ A, Sorted A ∧ nbhdMin A = stairArr b := by
  obtain ⟨m, hm, rfl⟩ := hb
  exact ⟨stairArr m, stairArr_sorted hm, nbhdMin_stairArr hm⟩

theorem a_succ (L : ℕ) : a (L + 1) = ∑ c : Fin 7, accCount L (autStart c) := by
  classical
  have h1 : a (L + 1) =
      Fintype.card {b : Fin (L + 1) → Fin 7 // ∃ m, Monotone m ∧ psiT 6 m = b} := by
    unfold a
    apply Fintype.card_congr
    refine (Equiv.ofBijective (fun b => ⟨stairArr b.1, stairArr_mem b.1 b.2⟩) ⟨?_, ?_⟩).symm
    · intro x y hxy
      exact Subtype.ext (stairArr_inj (congrArg Subtype.val hxy))
    · rintro ⟨B, A, hA, hB⟩
      obtain ⟨m, hm, rfl⟩ := sorted_stairArr hA
      exact ⟨⟨psiT 6 m, m, hm, rfl⟩,
        Subtype.ext (show stairArr (psiT 6 m) = B by rw [← hB, nbhdMin_stairArr hm])⟩
  rw [h1, Fintype.card_subtype, Finset.card_filter]
  rw [Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 7).symm _
    (fun x => if Accepts (autStart x.1) x.2 then 1 else 0)
    (fun b => by
      simp only [Fin.consEquiv, Equiv.coe_fn_symm_mk]
      exact if_congr (image_iff b) rfl rfl), Fintype.sum_prod_type]
  rfl

/-- The same counts, by the recursion of the automaton. -/
def wordCount : ℕ → Fin 12 → ℕ
  | 0, q => if q = 11 then 0 else 1
  | L + 1, q => ∑ c : Fin 7, wordCount L (autNext q c)

theorem accCount_eq (L : ℕ) : ∀ q, accCount L q = wordCount L q := by
  induction L with
  | zero => intro q; rw [accCount_zero]; rfl
  | succ L ih => intro q; rw [accCount_succ]; simp only [wordCount, ih]

/-- Coefficient of `L ^ 5` in 120 times the number of words of length `L ≥ 3` accepted from
each state. -/
def cf5 : Fin 12 → ℤ := ![1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]

/-- Coefficient of `L ^ 4`. -/
def cf4 : Fin 12 → ℤ := ![5, 5, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0]

/-- Coefficient of `L ^ 3`. -/
def cf3 : Fin 12 → ℤ := ![65, 10, 20, 0, 0, 0, 85, 10, 20, 0, 0, 0]

/-- Coefficient of `L ^ 2`. -/
def cf2 : Fin 12 → ℤ := ![295, 115, 60, 60, 0, 0, 355, 175, 60, 60, 0, 0]

/-- Coefficient of `L`. -/
def cf1 : Fin 12 → ℤ := ![474, 230, 160, 180, 120, 0, 874, 410, 280, 180, 120, 0]

/-- Constant coefficient. -/
def cf0 : Fin 12 → ℤ := ![-1320, -240, 0, 0, 120, 120, -720, 240, 360, 240, 240, 0]

/-- 120 times the number of words of length `L ≥ 3` accepted from the state `q`. -/
def statePoly (q : Fin 12) (L : ℤ) : ℤ :=
  cf5 q * L ^ 5 + cf4 q * L ^ 4 + cf3 q * L ^ 3 + cf2 q * L ^ 2 + cf1 q * L + cf0 q

theorem step_facts : ∀ q : Fin 12,
    (∑ c : Fin 7, cf5 (autNext q c)) = cf5 q ∧
    (∑ c : Fin 7, cf4 (autNext q c)) = 5 * cf5 q + cf4 q ∧
    (∑ c : Fin 7, cf3 (autNext q c)) = 10 * cf5 q + 4 * cf4 q + cf3 q ∧
    (∑ c : Fin 7, cf2 (autNext q c)) = 10 * cf5 q + 6 * cf4 q + 3 * cf3 q + cf2 q ∧
    (∑ c : Fin 7, cf1 (autNext q c)) =
      5 * cf5 q + 4 * cf4 q + 3 * cf3 q + 2 * cf2 q + cf1 q ∧
    (∑ c : Fin 7, cf0 (autNext q c)) = cf5 q + cf4 q + cf3 q + cf2 q + cf1 q + cf0 q := by
  decide +kernel

theorem base_facts : ∀ q : Fin 12, 120 * (wordCount 3 q : ℤ) = statePoly q 3 := by
  decide +kernel

theorem wordCount_closed (L : ℕ) (hL : 3 ≤ L) :
    ∀ q : Fin 12, 120 * (wordCount L q : ℤ) = statePoly q L := by
  induction L, hL using Nat.le_induction with
  | base => exact base_facts
  | succ L hL ih =>
    intro q
    have hsum : 120 * (wordCount (L + 1) q : ℤ) =
        ∑ c : Fin 7, statePoly (autNext q c) L := by
      simp only [wordCount]
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => ih (autNext q c)
    rw [hsum]
    simp only [statePoly, Finset.sum_add_distrib, ← Finset.sum_mul]
    obtain ⟨h5, h4, h3, h2, h1, h0⟩ := step_facts q
    rw [h5, h4, h3, h2, h1, h0]
    push_cast
    ring

theorem sum_facts :
    (∑ c : Fin 7, cf5 (autStart c)) = 1 ∧ (∑ c : Fin 7, cf4 (autStart c)) = 10 ∧
    (∑ c : Fin 7, cf3 (autStart c)) = 95 ∧ (∑ c : Fin 7, cf2 (autStart c)) = 530 ∧
    (∑ c : Fin 7, cf1 (autStart c)) = 1164 ∧ (∑ c : Fin 7, cf0 (autStart c)) = -1320 := by
  decide +kernel

theorem a_closed120 (L : ℕ) (hL : 3 ≤ L) :
    120 * (a (L + 1) : ℤ) =
      (L : ℤ) ^ 5 + 10 * L ^ 4 + 95 * L ^ 3 + 530 * L ^ 2 + 1164 * L - 1320 := by
  rw [a_succ]
  push_cast
  rw [Finset.mul_sum]
  simp only [accCount_eq, wordCount_closed L hL]
  simp only [statePoly, Finset.sum_add_distrib, ← Finset.sum_mul]
  obtain ⟨h5, h4, h3, h2, h1, h0⟩ := sum_facts
  rw [h5, h4, h3, h2, h1, h0]
  ring

theorem closedQ (n : ℕ) (hn : 3 < n) :
    (a n : ℚ) = (1 / 120) * (n : ℚ) ^ 5 + (1 / 24) * (n : ℚ) ^ 4 + (13 / 24) * (n : ℚ) ^ 3 +
      (59 / 24) * (n : ℚ) ^ 2 + (59 / 20) * (n : ℚ) - 17 := by
  obtain ⟨L, rfl⟩ : ∃ L, n = L + 1 := ⟨n - 1, by omega⟩
  have h : ((120 * (a (L + 1) : ℤ) : ℤ) : ℚ) =
      (((L : ℤ) ^ 5 + 10 * L ^ 4 + 95 * L ^ 3 + 530 * L ^ 2 + 1164 * L - 1320 : ℤ) : ℚ) := by
    rw [a_closed120 L (by omega)]
  push_cast at h ⊢
  linear_combination (1 / 120 : ℚ) * h

theorem a_one : a 1 = 6 := by
  rw [a_succ]
  simp only [accCount_eq]
  decide +kernel

theorem a_two : a 2 = 11 := by
  rw [a_succ]
  simp only [accCount_eq]
  decide +kernel

theorem a_three : a 3 = 35 := by
  rw [a_succ]
  simp only [accCount_eq]
  decide +kernel

theorem a_val (n : ℕ) (hn : 3 < n) (v : ℕ)
    (hv : (v : ℚ) = (1 / 120) * (n : ℚ) ^ 5 + (1 / 24) * (n : ℚ) ^ 4 +
      (13 / 24) * (n : ℚ) ^ 3 + (59 / 24) * (n : ℚ) ^ 2 + (59 / 20) * (n : ℚ) - 17) :
    a n = v := by
  have h := closedQ n hn
  rw [← hv] at h
  exact_mod_cast h

theorem a_four : a 4 = 88 := a_val 4 (by norm_num) 88 (by norm_num)

theorem a_five : a 5 = 179 := a_val 5 (by norm_num) 179 (by norm_num)

theorem a_six : a 6 = 325 := a_val 6 (by norm_num) 325 (by norm_num)

theorem a_seven : a 7 = 550 := a_val 7 (by norm_num) 550 (by norm_num)

theorem a_eight : a 8 = 885 := a_val 8 (by norm_num) 885 (by norm_num)

theorem a_nine : a 9 = 1369 := a_val 9 (by norm_num) 1369 (by norm_num)

theorem a_ten : a 10 = 2050 := a_val 10 (by norm_num) 2050 (by norm_num)

/-- The first ten terms listed in the entry, from the definition of `a`. -/
theorem controls :
    a 1 = 6 ∧ a 2 = 11 ∧ a 3 = 35 ∧ a 4 = 88 ∧ a 5 = 179 ∧ a 6 = 325 ∧ a 7 = 550 ∧
      a 8 = 885 ∧ a 9 = 1369 ∧ a 10 = 2050 :=
  ⟨a_one, a_two, a_three, a_four, a_five, a_six, a_seven, a_eight, a_nine, a_ten⟩

theorem recurrence (n : ℕ) (hn : 9 < n) :
    (a n : ℤ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) - 15 * a (n - 4) +
      6 * a (n - 5) - a (n - 6) := by
  have h : ((a n : ℤ) : ℚ) =
      ((6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) - 15 * a (n - 4) +
        6 * a (n - 5) - a (n - 6) : ℤ) : ℚ) := by
    push_cast
    rw [closedQ n (by omega), closedQ (n - 1) (by omega), closedQ (n - 2) (by omega),
      closedQ (n - 3) (by omega), closedQ (n - 4) (by omega), closedQ (n - 5) (by omega),
      closedQ (n - 6) (by omega)]
    push_cast [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
      show 4 ≤ n by omega, show 5 ≤ n by omega, show 6 ≤ n by omega]
    ring
  exact_mod_cast h

open PowerSeries in
theorem gen_fun :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 6 =
      X * (6 - 25 * X + 59 * X ^ 2 - 77 * X ^ 3 + 46 * X ^ 4 - 10 * X ^ 6 + X ^ 7 +
        X ^ 8) := by
  set F : ℕ → ℚ := fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) with hF
  have key : PowerSeries.mk F * (1 - X) ^ 6 =
      C 1 * (PowerSeries.mk F * X ^ 0) - C 6 * (PowerSeries.mk F * X ^ 1) +
        C 15 * (PowerSeries.mk F * X ^ 2) - C 20 * (PowerSeries.mk F * X ^ 3) +
        C 15 * (PowerSeries.mk F * X ^ 4) - C 6 * (PowerSeries.mk F * X ^ 5) +
        C 1 * (PowerSeries.mk F * X ^ 6) := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : (X : ℚ⟦X⟧) *
      (6 - 25 * X + 59 * X ^ 2 - 77 * X ^ 3 + 46 * X ^ 4 - 10 * X ^ 6 + X ^ 7 + X ^ 8) =
      C 6 * X ^ 1 - C 25 * X ^ 2 + C 59 * X ^ 3 - C 77 * X ^ 4 + C 46 * X ^ 5 -
        C 10 * X ^ 7 + C 1 * X ^ 8 + C 1 * X ^ 9 := by
    simp only [map_one, map_ofNat]
    ring
  rw [key, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  by_cases hk : k < 10
  · interval_cases k <;>
      norm_num [hF, a_one, a_two, a_three, a_four, a_five, a_six, a_seven, a_eight, a_nine]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 10 := ⟨k - 10, by omega⟩
    simp only [show 0 ≤ j + 10 by omega, show 1 ≤ j + 10 by omega, show 2 ≤ j + 10 by omega,
      show 3 ≤ j + 10 by omega, show 4 ≤ j + 10 by omega, show 5 ≤ j + 10 by omega,
      show 6 ≤ j + 10 by omega,
      show j + 10 - 0 = j + 10 by omega, show j + 10 - 1 = j + 9 by omega,
      show j + 10 - 2 = j + 8 by omega, show j + 10 - 3 = j + 7 by omega,
      show j + 10 - 4 = j + 6 by omega, show j + 10 - 5 = j + 5 by omega,
      show j + 10 - 6 = j + 4 by omega,
      show ¬ (j + 10 = 1) by omega, show ¬ (j + 10 = 2) by omega,
      show ¬ (j + 10 = 3) by omega, show ¬ (j + 10 = 4) by omega,
      show ¬ (j + 10 = 5) by omega, show ¬ (j + 10 = 7) by omega,
      show ¬ (j + 10 = 8) by omega, show ¬ (j + 10 = 9) by omega,
      show ¬ (j + 10 = 0) by omega, show ¬ (j + 9 = 0) by omega, show ¬ (j + 8 = 0) by omega,
      show ¬ (j + 7 = 0) by omega, show ¬ (j + 6 = 0) by omega, show ¬ (j + 5 = 0) by omega,
      show ¬ (j + 4 = 0) by omega, if_true, if_false, hF]
    rw [closedQ (j + 10) (by omega), closedQ (j + 9) (by omega), closedQ (j + 8) (by omega),
      closedQ (j + 7) (by omega), closedQ (j + 6) (by omega), closedQ (j + 5) (by omega),
      closedQ (j + 4) (by omega)]
    push_cast
    ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a219500.main :=
  ⟨fun n hn => OMA.Helpers.closedQ n hn, OMA.Helpers.gen_fun, OMA.Helpers.recurrence⟩
