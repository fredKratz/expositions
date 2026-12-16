import OMAStatements.S_oeis_a219499

/-!
Proof of Hardin's quartic and of Barker's g.f. and recurrence for A219499 (the number of n X 5
arrays of neighbourhood minima of sorted 0..1 n X 5 arrays).

Outline.
* A sorted array is a staircase: a one has ones below it in its column (`col_up`) and ones to
  its left in its row (`row_prefix`). So `A = stairArr m` for a monotone `m : Fin n → Fin 6`,
  `m i` being the number of ones of row `i` (`sorted_stairArr`); every staircase of a monotone
  `m` is sorted (`stairArr_sorted`), and `stairArr` is injective.
* The neighbourhood minimum of `stairArr m` is `stairArr (psiT 5 m)` (`nbhdMin_stairArr`): row
  `i` keeps `min (m (i - 1)) (fv (m i))` ones, the row above the top one counting as full, and
  `fv = (0, 0, 1, 2, 3, 5)` is the effect of the right neighbour. Hence `a n` counts the words
  `psiT 5 m`, `m` monotone.
* Those words are the ones accepted by a 10-state automaton reading the rows from the top; a
  state is the set of values of the last `m i` still possible (`allowed`; state 9 is the empty
  set). `autNext_spec` and `autStart_spec` check its tables against the definition. Removing the
  first letter gives `accCount (L + 1) q = Sum_c accCount L (autNext q c)` and
  `a (L + 1) = Sum_c accCount L (autStart c)`.
* For `L ≥ 2`, `24 * accCount L q` is a quartic in `L` (`statePoly`), by induction on `L` from
  the coefficient identities `step_facts` and the values at `L = 2`. Summing over the first
  letter gives `24 a(L + 1) = L^4 + 10 L^3 + 59 L^2 + 218 L - 144` for `L ≥ 2`, which is
  Hardin's formula for `n = L + 1 > 2`. The g.f. and the recurrence follow from it and from
  `a 1 = 5`, `a 2 = 9`.
* `controls` proves the entry's first eight terms 5, 9, 26, 58, 107, 179, 281, 421.
-/

namespace OMA.Helpers

open OMA.S_oeis_a219499 Finset

theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

theorem fin2_lt : ∀ x y : Fin 2, x < y ↔ x = 0 ∧ y = 1 := by decide

theorem fin2_one_le : ∀ x : Fin 2, 1 ≤ x ↔ x = 1 := by decide

theorem fin2_ne : (0 : Fin 2) ≠ 1 := by decide

theorem fin2_val_le : ∀ x y : Fin 2, (x = 1 → y = 1) → x.val ≤ y.val := by decide

theorem lex_lt_iff' {m : ℕ} (x y : Fin m → Fin 2) :
    toLex x < toLex y ↔ ∃ i, (∀ j, j < i → x j = y j) ∧ x i < y i := Iff.rfl

/-- In a sorted array, a one in column `j` has ones below it. -/
theorem col_up {n : ℕ} {A : Fin n → Fin 5 → Fin 2} (hA : Sorted A) :
    ∀ (j : Fin 5) (i i' : Fin n), i < i' → A i j = 1 → A i' j = 1 := by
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
theorem row_prefix {n : ℕ} {A : Fin n → Fin 5 → Fin 2} (hA : Sorted A) :
    ∀ (i : Fin n) (j j' : Fin 5), j' < j → A i j = 1 → A i j' = 1 := by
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
def stairArr {n : ℕ} (m : Fin n → Fin 6) : Fin n → Fin 5 → Fin 2 :=
  fun i j => if j.val < (m i).val then 1 else 0

/-- The number of ones of a row. -/
def rowOnes (r : Fin 5 → Fin 2) : Fin 6 :=
  ⟨(r 0).val + (r 1).val + (r 2).val + (r 3).val + (r 4).val, by
    have := (r 0).isLt; have := (r 1).isLt; have := (r 2).isLt; have := (r 3).isLt
    have := (r 4).isLt; omega⟩

theorem row_stairArr : ∀ r : Fin 5 → Fin 2,
    (∀ j j' : Fin 5, j' < j → r j = 1 → r j' = 1) →
      ∀ j : Fin 5, r j = if j.val < (rowOnes r).val then 1 else 0 := by
  decide +kernel

theorem rowOnes_mono (r r' : Fin 5 → Fin 2) (h : ∀ j, r j = 1 → r' j = 1) :
    rowOnes r ≤ rowOnes r' := by
  have h0 := fin2_val_le _ _ (h 0)
  have h1 := fin2_val_le _ _ (h 1)
  have h2 := fin2_val_le _ _ (h 2)
  have h3 := fin2_val_le _ _ (h 3)
  have h4 := fin2_val_le _ _ (h 4)
  show (r 0).val + (r 1).val + (r 2).val + (r 3).val + (r 4).val ≤
    (r' 0).val + (r' 1).val + (r' 2).val + (r' 3).val + (r' 4).val
  omega

theorem sorted_stairArr {n : ℕ} {A : Fin n → Fin 5 → Fin 2} (hA : Sorted A) :
    ∃ m : Fin n → Fin 6, Monotone m ∧ A = stairArr m := by
  refine ⟨fun i => rowOnes (A i), ?_, ?_⟩
  · intro i i' h
    rcases h.lt_or_eq with h | h
    · exact rowOnes_mono _ _ (fun j => col_up hA j i i' h)
    · rw [h]
  · funext i j
    exact row_stairArr (A i) (row_prefix hA i) j

theorem stairArr_sorted {n : ℕ} {m : Fin n → Fin 6} (hm : Monotone m) :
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

theorem stairArr_injective : ∀ x y : Fin 6,
    (∀ j : Fin 5, (if j.val < x.val then (1 : Fin 2) else 0) =
      (if j.val < y.val then (1 : Fin 2) else 0)) → x = y := by
  decide

theorem stairArr_inj {n : ℕ} {m m' : Fin n → Fin 6} (h : stairArr m = stairArr m') :
    m = m' := by
  funext i
  exact stairArr_injective (m i) (m' i) (fun j => congrFun (congrFun h i) j)

/-- A row with `x` leading ones keeps `fv x` ones when each entry is replaced by the minimum of
itself and its left and right neighbours. -/
def fv : Fin 6 → Fin 6 := ![0, 0, 1, 2, 3, 5]

theorem fv_spec : ∀ (x : Fin 6) (j : Fin 5),
    j.val < (fv x).val ↔ (j.val < x.val ∧ (j.val = 4 ∨ j.val + 1 < x.val)) := by
  decide

/-- The staircase of neighbourhood minima: row `i` keeps `min (m (i - 1)) (fv (m i))` ones,
where the row above row 0 is given the length `t`. -/
def psiT {n : ℕ} (t : Fin 6) (m : Fin n → Fin 6) (i : Fin n) : Fin 6 :=
  min ((Fin.cons t m : Fin (n + 1) → Fin 6) (Fin.castSucc i)) (fv (m i))

theorem nbhdMin_eq_one {n : ℕ} (A : Fin n → Fin 5 → Fin 2) (i : Fin n) (j : Fin 5) :
    nbhdMin A i j = 1 ↔ ∀ p : Fin n × Fin 5, Near i j p → A p.1 p.2 = 1 := by
  unfold nbhdMin
  rw [← fin2_one_le, Finset.le_inf_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, fin2_one_le]

theorem stairArr_eq_one {n : ℕ} (m : Fin n → Fin 6) (i : Fin n) (j : Fin 5) :
    stairArr m i j = 1 ↔ j.val < (m i).val := by
  unfold stairArr
  split_ifs with h
  · simp [h]
  · simp [h]

theorem erode_iff {n : ℕ} {m : Fin n → Fin 6} (hm : Monotone m) (i : Fin n) (j : Fin 5) :
    (∀ p : Fin n × Fin 5, Near i j p → p.2.val < (m p.1).val) ↔
      j.val < (psiT 5 m i).val := by
  unfold psiT
  rw [Fin.coe_min, lt_min_iff]
  constructor
  · intro h
    have hself : j.val < (m i).val := h (i, j) (Or.inl ⟨rfl, rfl⟩)
    have hright : j.val = 4 ∨ j.val + 1 < (m i).val := by
      by_cases h4 : j.val = 4
      · exact Or.inl h4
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

theorem nbhdMin_stairArr {n : ℕ} {m : Fin n → Fin 6} (hm : Monotone m) :
    nbhdMin (stairArr m) = stairArr (psiT 5 m) := by
  funext i j
  have key : nbhdMin (stairArr m) i j = 1 ↔ stairArr (psiT 5 m) i j = 1 := by
    rw [nbhdMin_eq_one, stairArr_eq_one, ← erode_iff hm]
    simp only [stairArr_eq_one]
  rcases fin2_cases (nbhdMin (stairArr m) i j) with h | h <;>
    rcases fin2_cases (stairArr (psiT 5 m) i j) with h' | h'
  · rw [h, h']
  · rw [h'] at key
    rw [key.mpr rfl] at h
    exact absurd h.symm fin2_ne
  · rw [h] at key
    rw [key.mp rfl] at h'
    exact absurd h' fin2_ne.symm
  · rw [h, h']

theorem psiT_cons {L : ℕ} (t s : Fin 6) (m : Fin L → Fin 6) :
    psiT t (Fin.cons s m : Fin (L + 1) → Fin 6) = Fin.cons (min t (fv s)) (psiT s m) := by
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

theorem mono_cons2 {L : ℕ} (t s : Fin 6) (m : Fin L → Fin 6) :
    Monotone (Fin.cons t (Fin.cons s m : Fin (L + 1) → Fin 6) : Fin (L + 2) → Fin 6) ↔
      t ≤ s ∧ Monotone (Fin.cons s m : Fin (L + 1) → Fin 6) := by
  rw [mono_cons]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by simpa using h1 0, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, h2⟩
    have := h2 (Fin.zero_le i)
    rw [Fin.cons_zero] at this
    exact le_trans h1 this

/-- The states of the automaton: the set of lengths the last row read may have. State 9 is the
empty set. -/
def allowed : Fin 10 → Fin 6 → Bool := ![
  ![true, true, false, false, false, false],
  ![false, false, true, false, false, false],
  ![false, false, false, true, false, false],
  ![false, false, false, false, true, false],
  ![false, false, false, false, false, true],
  ![true, true, true, true, true, true],
  ![false, false, true, true, true, true],
  ![false, false, false, true, true, true],
  ![false, false, false, false, true, true],
  ![false, false, false, false, false, false]]

/-- The transitions of the automaton. -/
def autNext : Fin 10 → Fin 6 → Fin 10 := ![
  ![5, 6, 9, 9, 9, 9],
  ![9, 1, 7, 9, 9, 9],
  ![9, 9, 2, 8, 9, 9],
  ![9, 9, 9, 3, 4, 9],
  ![9, 9, 9, 9, 9, 4],
  ![5, 6, 7, 8, 4, 4],
  ![9, 1, 7, 8, 4, 4],
  ![9, 9, 2, 8, 4, 4],
  ![9, 9, 9, 3, 4, 4],
  ![9, 9, 9, 9, 9, 9]]

/-- The state after the first letter. -/
def autStart : Fin 6 → Fin 10 := ![0, 1, 2, 3, 9, 4]

theorem autNext_spec : ∀ (q : Fin 10) (c s : Fin 6),
    allowed (autNext q c) s = true ↔
      ∃ t, allowed q t = true ∧ t ≤ s ∧ min t (fv s) = c := by
  decide +kernel

theorem autStart_spec : ∀ c s : Fin 6, allowed (autStart c) s = true ↔ fv s = c := by
  decide +kernel

theorem nonempty_spec : ∀ q : Fin 10, (∃ t, allowed q t = true) ↔ q ≠ 9 := by
  decide +kernel

theorem min_five : ∀ x : Fin 6, min 5 x = x := by decide

/-- `w` is the word of neighbourhood minima of some monotone continuation of a row length
allowed by the state `q`. -/
def Accepts {L : ℕ} (q : Fin 10) (w : Fin L → Fin 6) : Prop :=
  ∃ t, allowed q t = true ∧
    ∃ m : Fin L → Fin 6, Monotone (Fin.cons t m : Fin (L + 1) → Fin 6) ∧ psiT t m = w

theorem accepts_cons {L : ℕ} (q : Fin 10) (c : Fin 6) (w : Fin L → Fin 6) :
    Accepts q (Fin.cons c w : Fin (L + 1) → Fin 6) ↔ Accepts (autNext q c) w := by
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

theorem accepts_nil (q : Fin 10) (w : Fin 0 → Fin 6) : Accepts q w ↔ q ≠ 9 := by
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

theorem image_iff {L : ℕ} (b : Fin (L + 1) → Fin 6) :
    (∃ m : Fin (L + 1) → Fin 6, Monotone m ∧ psiT 5 m = b) ↔
      Accepts (autStart (b 0)) (Fin.tail b) := by
  constructor
  · rintro ⟨m, hmono, hpsi⟩
    rw [← Fin.cons_self_tail m] at hmono hpsi
    rw [← Fin.cons_self_tail b, psiT_cons, Fin.cons_inj, min_five] at hpsi
    exact ⟨m 0, (autStart_spec _ _).mpr hpsi.1, Fin.tail m, hmono, hpsi.2⟩
  · rintro ⟨s, hs, m', hmono, hpsi⟩
    refine ⟨Fin.cons s m', hmono, ?_⟩
    rw [psiT_cons, hpsi, min_five, (autStart_spec _ _).mp hs, Fin.cons_self_tail]

/-- The number of words of length `L` accepted from the state `q`. -/
noncomputable def accCount (L : ℕ) (q : Fin 10) : ℕ := by
  classical
  exact ∑ w : Fin L → Fin 6, if Accepts q w then 1 else 0

theorem accCount_zero (q : Fin 10) : accCount 0 q = if q = 9 then 0 else 1 := by
  classical
  unfold accCount
  rw [Fintype.sum_unique]
  by_cases h : q = 9
  · rw [if_pos h, if_neg]
    rw [accepts_nil]
    exact fun h' => h' h
  · rw [if_neg h, if_pos]
    rw [accepts_nil]
    exact h

theorem accCount_succ (L : ℕ) (q : Fin 10) :
    accCount (L + 1) q = ∑ c : Fin 6, accCount L (autNext q c) := by
  classical
  unfold accCount
  rw [Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 6).symm _
    (fun x => if Accepts q (Fin.cons x.1 x.2 : Fin (L + 1) → Fin 6) then 1 else 0)
    (fun w => by simp), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun w _ => ?_
  exact if_congr (accepts_cons q c w) rfl rfl

theorem stairArr_mem {n : ℕ} (b : Fin n → Fin 6) (hb : ∃ m, Monotone m ∧ psiT 5 m = b) :
    ∃ A, Sorted A ∧ nbhdMin A = stairArr b := by
  obtain ⟨m, hm, rfl⟩ := hb
  exact ⟨stairArr m, stairArr_sorted hm, nbhdMin_stairArr hm⟩

theorem a_succ (L : ℕ) : a (L + 1) = ∑ c : Fin 6, accCount L (autStart c) := by
  classical
  have h1 : a (L + 1) =
      Fintype.card {b : Fin (L + 1) → Fin 6 // ∃ m, Monotone m ∧ psiT 5 m = b} := by
    unfold a
    apply Fintype.card_congr
    refine (Equiv.ofBijective (fun b => ⟨stairArr b.1, stairArr_mem b.1 b.2⟩) ⟨?_, ?_⟩).symm
    · intro x y hxy
      exact Subtype.ext (stairArr_inj (congrArg Subtype.val hxy))
    · rintro ⟨B, A, hA, hB⟩
      obtain ⟨m, hm, rfl⟩ := sorted_stairArr hA
      exact ⟨⟨psiT 5 m, m, hm, rfl⟩,
        Subtype.ext (show stairArr (psiT 5 m) = B by rw [← hB, nbhdMin_stairArr hm])⟩
  rw [h1, Fintype.card_subtype, Finset.card_filter]
  rw [Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 6).symm _
    (fun x => if Accepts (autStart x.1) x.2 then 1 else 0)
    (fun b => by
      simp only [Fin.consEquiv, Equiv.coe_fn_symm_mk]
      exact if_congr (image_iff b) rfl rfl), Fintype.sum_prod_type]
  rfl

/-- The same counts, by the recursion of the automaton. -/
def wordCount : ℕ → Fin 10 → ℕ
  | 0, q => if q = 9 then 0 else 1
  | L + 1, q => ∑ c : Fin 6, wordCount L (autNext q c)

theorem accCount_eq (L : ℕ) : ∀ q, accCount L q = wordCount L q := by
  induction L with
  | zero => intro q; rw [accCount_zero]; rfl
  | succ L ih => intro q; rw [accCount_succ]; simp only [wordCount, ih]

/-- Coefficient of `L ^ 4` in 24 times the number of words of length `L ≥ 2` accepted from each
state. -/
def cf4 : Fin 10 → ℤ := ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0]

/-- Coefficient of `L ^ 3`. -/
def cf3 : Fin 10 → ℤ := ![6, 4, 0, 0, 0, 6, 4, 0, 0, 0]

/-- Coefficient of `L ^ 2`. -/
def cf2 : Fin 10 → ℤ := ![35, 12, 12, 0, 0, 47, 12, 12, 0, 0]

/-- Coefficient of `L`. -/
def cf1 : Fin 10 → ℤ := ![126, 32, 36, 24, 0, 162, 56, 36, 24, 0]

/-- Constant coefficient. -/
def cf0 : Fin 10 → ℤ := ![-192, 0, 0, 24, 24, -96, 72, 48, 48, 0]

/-- 24 times the number of words of length `L ≥ 2` accepted from the state `q`. -/
def statePoly (q : Fin 10) (L : ℤ) : ℤ :=
  cf4 q * L ^ 4 + cf3 q * L ^ 3 + cf2 q * L ^ 2 + cf1 q * L + cf0 q

theorem step_facts : ∀ q : Fin 10,
    (∑ c : Fin 6, cf4 (autNext q c)) = cf4 q ∧
    (∑ c : Fin 6, cf3 (autNext q c)) = 4 * cf4 q + cf3 q ∧
    (∑ c : Fin 6, cf2 (autNext q c)) = 6 * cf4 q + 3 * cf3 q + cf2 q ∧
    (∑ c : Fin 6, cf1 (autNext q c)) = 4 * cf4 q + 3 * cf3 q + 2 * cf2 q + cf1 q ∧
    (∑ c : Fin 6, cf0 (autNext q c)) = cf4 q + cf3 q + cf2 q + cf1 q + cf0 q := by
  decide +kernel

theorem base_facts : ∀ q : Fin 10, 24 * (wordCount 2 q : ℤ) = statePoly q 2 := by
  decide +kernel

theorem wordCount_closed (L : ℕ) (hL : 2 ≤ L) :
    ∀ q : Fin 10, 24 * (wordCount L q : ℤ) = statePoly q L := by
  induction L, hL using Nat.le_induction with
  | base => exact base_facts
  | succ L hL ih =>
    intro q
    have hsum : 24 * (wordCount (L + 1) q : ℤ) =
        ∑ c : Fin 6, statePoly (autNext q c) L := by
      simp only [wordCount]
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => ih (autNext q c)
    rw [hsum]
    simp only [statePoly, Finset.sum_add_distrib, ← Finset.sum_mul]
    obtain ⟨h4, h3, h2, h1, h0⟩ := step_facts q
    rw [h4, h3, h2, h1, h0]
    push_cast
    ring

theorem sum_facts :
    (∑ c : Fin 6, cf4 (autStart c)) = 1 ∧ (∑ c : Fin 6, cf3 (autStart c)) = 10 ∧
    (∑ c : Fin 6, cf2 (autStart c)) = 59 ∧ (∑ c : Fin 6, cf1 (autStart c)) = 218 ∧
    (∑ c : Fin 6, cf0 (autStart c)) = -144 := by
  decide +kernel

theorem a_closed24 (L : ℕ) (hL : 2 ≤ L) :
    24 * (a (L + 1) : ℤ) = (L : ℤ) ^ 4 + 10 * L ^ 3 + 59 * L ^ 2 + 218 * L - 144 := by
  rw [a_succ]
  push_cast
  rw [Finset.mul_sum]
  simp only [accCount_eq, wordCount_closed L hL]
  simp only [statePoly, Finset.sum_add_distrib, ← Finset.sum_mul]
  obtain ⟨h4, h3, h2, h1, h0⟩ := sum_facts
  rw [h4, h3, h2, h1, h0]
  ring

theorem closedQ (n : ℕ) (hn : 2 < n) :
    (a n : ℚ) = (1 / 24) * (n : ℚ) ^ 4 + (1 / 4) * (n : ℚ) ^ 3 + (35 / 24) * (n : ℚ) ^ 2 +
      (21 / 4) * (n : ℚ) - 13 := by
  obtain ⟨L, rfl⟩ : ∃ L, n = L + 1 := ⟨n - 1, by omega⟩
  have h : ((24 * (a (L + 1) : ℤ) : ℤ) : ℚ) =
      (((L : ℤ) ^ 4 + 10 * L ^ 3 + 59 * L ^ 2 + 218 * L - 144 : ℤ) : ℚ) := by
    rw [a_closed24 L (by omega)]
  push_cast at h ⊢
  linear_combination (1 / 24 : ℚ) * h

theorem a_one : a 1 = 5 := by
  rw [a_succ]
  simp only [accCount_eq]
  decide

theorem a_two : a 2 = 9 := by
  rw [a_succ]
  simp only [accCount_eq]
  decide

theorem a_val (n : ℕ) (hn : 2 < n) (v : ℕ)
    (hv : (v : ℚ) = (1 / 24) * (n : ℚ) ^ 4 + (1 / 4) * (n : ℚ) ^ 3 + (35 / 24) * (n : ℚ) ^ 2 +
      (21 / 4) * (n : ℚ) - 13) : a n = v := by
  have h := closedQ n hn
  rw [← hv] at h
  exact_mod_cast h

theorem a_three : a 3 = 26 := a_val 3 (by norm_num) 26 (by norm_num)

theorem a_four : a 4 = 58 := a_val 4 (by norm_num) 58 (by norm_num)

theorem a_five : a 5 = 107 := a_val 5 (by norm_num) 107 (by norm_num)

theorem a_six : a 6 = 179 := a_val 6 (by norm_num) 179 (by norm_num)

theorem a_seven : a 7 = 281 := a_val 7 (by norm_num) 281 (by norm_num)

theorem a_eight : a 8 = 421 := a_val 8 (by norm_num) 421 (by norm_num)

/-- The first eight terms listed in the entry, from the definition of `a`. -/
theorem controls :
    a 1 = 5 ∧ a 2 = 9 ∧ a 3 = 26 ∧ a 4 = 58 ∧ a 5 = 107 ∧ a 6 = 179 ∧ a 7 = 281 ∧ a 8 = 421 :=
  ⟨a_one, a_two, a_three, a_four, a_five, a_six, a_seven, a_eight⟩

theorem recurrence (n : ℕ) (hn : 7 < n) :
    (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) +
      a (n - 5) := by
  have h : ((a n : ℤ) : ℚ) =
      ((5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) : ℤ) :
        ℚ) := by
    push_cast
    rw [closedQ n (by omega), closedQ (n - 1) (by omega), closedQ (n - 2) (by omega),
      closedQ (n - 3) (by omega), closedQ (n - 4) (by omega), closedQ (n - 5) (by omega)]
    push_cast [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
      show 4 ≤ n by omega, show 5 ≤ n by omega]
    ring
  exact_mod_cast h

open PowerSeries in
theorem gen_fun :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 5 =
      X * (5 - 16 * X + 31 * X ^ 2 - 32 * X ^ 3 + 12 * X ^ 4 + 4 * X ^ 5 - 3 * X ^ 6) := by
  set F : ℕ → ℚ := fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) with hF
  have key : PowerSeries.mk F * (1 - X) ^ 5 =
      C 1 * (PowerSeries.mk F * X ^ 0) - C 5 * (PowerSeries.mk F * X ^ 1) +
        C 10 * (PowerSeries.mk F * X ^ 2) - C 10 * (PowerSeries.mk F * X ^ 3) +
        C 5 * (PowerSeries.mk F * X ^ 4) - C 1 * (PowerSeries.mk F * X ^ 5) := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : (X : ℚ⟦X⟧) *
      (5 - 16 * X + 31 * X ^ 2 - 32 * X ^ 3 + 12 * X ^ 4 + 4 * X ^ 5 - 3 * X ^ 6) =
      C 5 * X ^ 1 - C 16 * X ^ 2 + C 31 * X ^ 3 - C 32 * X ^ 4 + C 12 * X ^ 5 + C 4 * X ^ 6 -
        C 3 * X ^ 7 := by
    simp only [map_ofNat]
    ring
  rw [key, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  by_cases hk : k < 8
  · interval_cases k <;>
      norm_num [hF, a_one, a_two, a_three, a_four, a_five, a_six, a_seven]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 8 := ⟨k - 8, by omega⟩
    simp only [show 0 ≤ j + 8 by omega, show 1 ≤ j + 8 by omega, show 2 ≤ j + 8 by omega,
      show 3 ≤ j + 8 by omega, show 4 ≤ j + 8 by omega, show 5 ≤ j + 8 by omega,
      show j + 8 - 0 = j + 8 by omega, show j + 8 - 1 = j + 7 by omega,
      show j + 8 - 2 = j + 6 by omega, show j + 8 - 3 = j + 5 by omega,
      show j + 8 - 4 = j + 4 by omega, show j + 8 - 5 = j + 3 by omega,
      show ¬ (j + 8 = 1) by omega, show ¬ (j + 8 = 2) by omega, show ¬ (j + 8 = 3) by omega,
      show ¬ (j + 8 = 4) by omega, show ¬ (j + 8 = 5) by omega, show ¬ (j + 8 = 6) by omega,
      show ¬ (j + 8 = 7) by omega,
      show ¬ (j + 8 = 0) by omega, show ¬ (j + 7 = 0) by omega, show ¬ (j + 6 = 0) by omega,
      show ¬ (j + 5 = 0) by omega, show ¬ (j + 4 = 0) by omega, show ¬ (j + 3 = 0) by omega,
      if_true, if_false, hF]
    rw [closedQ (j + 8) (by omega), closedQ (j + 7) (by omega), closedQ (j + 6) (by omega),
      closedQ (j + 5) (by omega), closedQ (j + 4) (by omega), closedQ (j + 3) (by omega)]
    push_cast
    ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a219499.main :=
  ⟨fun n hn => OMA.Helpers.closedQ n hn, OMA.Helpers.gen_fun, OMA.Helpers.recurrence⟩
