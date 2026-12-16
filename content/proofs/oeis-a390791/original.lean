import OMAStatements.S_oeis_a390791
import Mathlib.Data.Fintype.BigOperators

namespace OeisA390791Proof

/-! ### Part 1: Finite states, local column transitions, and matrix recurrence -/

inductive State where
  | one (a : Fin 4)
  | two (a b c : Fin 4) (hbc : b < c) (hab : a ≠ b) (hac : a ≠ c)
  deriving DecidableEq

def allStates : List State :=
  (List.finRange 4).map State.one ++
  (List.finRange 4).flatMap fun a =>
    (List.finRange 4).flatMap fun b =>
      (List.finRange 4).filterMap fun c =>
        if h : b < c ∧ a ≠ b ∧ a ≠ c then some (State.two a b c h.1 h.2.1 h.2.2) else none

lemma mem_allStates (st : State) : st ∈ allStates := by
  cases st with
  | one a =>
    simp only [allStates, List.mem_append, List.mem_map, List.mem_finRange, true_and]
    left; exact ⟨a, rfl⟩
  | two a b c hbc hab hac =>
    simp only [allStates, List.mem_append, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
    right; refine ⟨a, b, c, ?_⟩; simp [hbc, hab, hac]

lemma allStates_nodup : allStates.Nodup := by decide

noncomputable instance : Fintype State where
  elems := allStates.toFinset
  complete st := List.mem_toFinset.mpr (mem_allStates st)

def c4Adj (u v : Fin 4) : Prop :=
  (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val

instance (u v : Fin 4) : Decidable (c4Adj u v) := by
  unfold c4Adj; infer_instance

lemma c4Adj_symm {u v : Fin 4} (h : c4Adj u v) : c4Adj v u := h.symm

def isC4Path (p : List (Fin 4)) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ p.IsChain c4Adj

instance (p : List (Fin 4)) : Decidable (isC4Path p) := by
  unfold isC4Path; infer_instance

def allC4Paths : List (List (Fin 4)) :=
  [[0], [1], [2], [3],
   [0, 1], [0, 3], [1, 0], [1, 2], [2, 1], [2, 3], [3, 0], [3, 2],
   [0, 1, 2], [0, 3, 2], [1, 0, 3], [1, 2, 3], [2, 1, 0], [2, 3, 0], [3, 0, 1], [3, 2, 1],
   [0, 1, 2, 3], [0, 3, 2, 1], [1, 0, 3, 2], [1, 2, 3, 0],
   [2, 1, 0, 3], [2, 3, 0, 1], [3, 0, 1, 2], [3, 2, 1, 0]]

def shortC4Paths : List (List (Fin 4)) :=
  [[0], [1], [2], [3],
   [0, 1], [0, 3], [1, 0], [1, 2], [2, 1], [2, 3], [3, 0], [3, 2]]

lemma allC4Paths_sound : allC4Paths.all (fun p => decide (isC4Path p)) = true := by decide

lemma allC4Paths_complete1 :
    ∀ x : Fin 4, isC4Path [x] → [x] ∈ allC4Paths := by decide
lemma allC4Paths_complete2 :
    ∀ x y : Fin 4, isC4Path [x, y] → [x, y] ∈ allC4Paths := by decide
lemma allC4Paths_complete3 :
    ∀ x y z : Fin 4, isC4Path [x, y, z] → [x, y, z] ∈ allC4Paths := by decide
lemma allC4Paths_complete4 :
    ∀ x y z w : Fin 4, isC4Path [x, y, z, w] → [x, y, z, w] ∈ allC4Paths := by decide

lemma mem_allC4Paths_iff (p : List (Fin 4)) : p ∈ allC4Paths ↔ isC4Path p := by
  constructor
  · intro hp
    have h := allC4Paths_sound
    simp only [List.all_eq_true, decide_eq_true_eq] at h
    exact h p hp
  · intro hp
    have hlen : p.length ≤ 4 := by simpa using hp.2.1.length_le_card
    rcases p with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, t⟩⟩⟩⟩
    · exact absurd rfl hp.1
    · exact allC4Paths_complete1 x hp
    · exact allC4Paths_complete2 x y hp
    · exact allC4Paths_complete3 x y z hp
    · cases t with
      | nil => exact allC4Paths_complete4 x y z w hp
      | cons _ _ => simp only [List.length_cons] at hlen; omega

lemma shortC4Paths_eq : shortC4Paths = allC4Paths.filter (fun p => p.length ≤ 2) := by decide

lemma mem_shortC4Paths_iff (p : List (Fin 4)) : p ∈ shortC4Paths ↔ isC4Path p ∧ p.length ≤ 2 := by
  rw [shortC4Paths_eq]; simp [mem_allC4Paths_iff]

inductive Trans where
  | oneToOne (p1 : List (Fin 4))
  | oneToTwo (p1 p2 : List (Fin 4))
  | twoToOne (rev : Bool) (p1 p2 : List (Fin 4))
  | twoToTwo (rev : Bool) (p1 p2 p3 : List (Fin 4))
  deriving DecidableEq

def listDisj (l1 l2 : List (Fin 4)) : Prop :=
  ∀ r ∈ l1, r ∉ l2

instance (l1 l2 : List (Fin 4)) : Decidable (listDisj l1 l2) := by
  unfold listDisj; infer_instance

def IsValidTrans (st st' : State) (t : Trans) : Prop :=
  match st, st', t with
  | .one a, .one a', .oneToOne p1 =>
      isC4Path p1 ∧ p1.head? = some a ∧ p1.getLast? = some a' ∧ ∀ r : Fin 4, r ∈ p1
  | .one a, .two a' b' c' _ _ _, .oneToTwo p1 p2 =>
      isC4Path p1 ∧ isC4Path p2 ∧ listDisj p1 p2 ∧
      (∀ r : Fin 4, r ∈ p1 ∨ r ∈ p2) ∧
      p1.head? = some a ∧ p1.getLast? = some a' ∧
      p2.head? = some b' ∧ p2.getLast? = some c'
  | .two a b c _ _ _, .one a', .twoToOne rev p1 p2 =>
      let u := if rev then c else b
      let v := if rev then b else c
      isC4Path p1 ∧ isC4Path p2 ∧ listDisj p1 p2 ∧
      (∀ r : Fin 4, r ∈ p1 ∨ r ∈ p2) ∧
      p1.head? = some a ∧ p1.getLast? = some u ∧
      p2.head? = some v ∧ p2.getLast? = some a'
  | .two a b c _ _ _, .two a' b' c' _ _ _, .twoToTwo rev p1 p2 p3 =>
      let u := if rev then c else b
      let v := if rev then b else c
      isC4Path p1 ∧ isC4Path p2 ∧ isC4Path p3 ∧
      listDisj p1 p2 ∧ listDisj p1 p3 ∧ listDisj p2 p3 ∧
      (∀ r : Fin 4, r ∈ p1 ∨ r ∈ p2 ∨ r ∈ p3) ∧
      p1.head? = some a ∧ p1.getLast? = some a' ∧
      p2.head? = some b' ∧ p2.getLast? = some u ∧
      p3.head? = some v ∧ p3.getLast? = some c'
  | _, _, _ => False

instance (st st' : State) (t : Trans) : Decidable (IsValidTrans st st' t) := by
  cases st <;> cases st' <;> cases t <;> dsimp only [IsValidTrans] <;> infer_instance

def allTrans (st st' : State) : List Trans :=
  match st, st' with
  | .one a, .one a' =>
      (allC4Paths.filter fun p1 => p1.head? == some a && p1.getLast? == some a').filterMap fun p1 =>
        if IsValidTrans (.one a) (.one a') (.oneToOne p1) then some (.oneToOne p1) else none
  | .one a, .two a' b' c' hbc hab hac =>
      let ps1 := allC4Paths.filter fun p1 => p1.head? == some a && p1.getLast? == some a'
      let ps2 := allC4Paths.filter fun p2 => p2.head? == some b' && p2.getLast? == some c'
      ps1.flatMap fun p1 => ps2.filterMap fun p2 =>
        if IsValidTrans (.one a) (.two a' b' c' hbc hab hac) (.oneToTwo p1 p2)
        then some (.oneToTwo p1 p2) else none
  | .two a b c hbc hab hac, .one a' =>
      [false, true].flatMap fun rev =>
        let u := if rev then c else b
        let v := if rev then b else c
        let ps1 := allC4Paths.filter fun p1 => p1.head? == some a && p1.getLast? == some u
        let ps2 := allC4Paths.filter fun p2 => p2.head? == some v && p2.getLast? == some a'
        ps1.flatMap fun p1 => ps2.filterMap fun p2 =>
          if IsValidTrans (.two a b c hbc hab hac) (.one a') (.twoToOne rev p1 p2)
          then some (.twoToOne rev p1 p2) else none
  | .two a b c hbc hab hac, .two a' b' c' hbc' hab' hac' =>
      [false, true].flatMap fun rev =>
        let u := if rev then c else b
        let v := if rev then b else c
        let ps1 := shortC4Paths.filter fun p1 => p1.head? == some a && p1.getLast? == some a'
        let ps2 := shortC4Paths.filter fun p2 => p2.head? == some b' && p2.getLast? == some u
        let ps3 := shortC4Paths.filter fun p3 => p3.head? == some v && p3.getLast? == some c'
        ps1.flatMap fun p1 => ps2.flatMap fun p2 => ps3.filterMap fun p3 =>
          if IsValidTrans (.two a b c hbc hab hac) (.two a' b' c' hbc' hab' hac') (.twoToTwo rev p1 p2 p3)
          then some (.twoToTwo rev p1 p2 p3) else none

lemma allTrans_nodup_all :
    allStates.all (fun st => allStates.all (fun st' => decide (allTrans st st').Nodup)) = true := by
  decide

lemma allTrans_nodup (st st' : State) : (allTrans st st').Nodup := by
  have h := allTrans_nodup_all
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h st (mem_allStates st) st' (mem_allStates st')

lemma three_disj_len_le_two {p1 p2 p3 : List (Fin 4)}
    (h1 : isC4Path p1) (h2 : isC4Path p2) (h3 : isC4Path p3)
    (d12 : listDisj p1 p2) (d13 : listDisj p1 p3) (d23 : listDisj p2 p3) :
    p1.length ≤ 2 ∧ p2.length ≤ 2 ∧ p3.length ≤ 2 := by
  have hnd : (p1 ++ p2 ++ p3).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨h1.2.1, h2.2.1, fun x hx y hy hxy => d12 x hx (hxy ▸ hy)⟩, h3.2.1, ?_⟩
    intro x hx y hy hxy
    subst hxy
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact d13 x hx hy
    · exact d23 x hx hy
  have hlen : (p1 ++ p2 ++ p3).length ≤ 4 := by simpa using hnd.length_le_card
  simp only [List.length_append] at hlen
  have hp1 : 1 ≤ p1.length := List.length_pos_of_ne_nil h1.1
  have hp2 : 1 ≤ p2.length := List.length_pos_of_ne_nil h2.1
  have hp3 : 1 ≤ p3.length := List.length_pos_of_ne_nil h3.1
  omega

lemma mem_allTrans_iff (st st' : State) (t : Trans) : t ∈ allTrans st st' ↔ IsValidTrans st st' t := by
  cases st with
  | one a =>
    cases st' with
    | one a' =>
      cases t with
      | oneToOne p1 =>
        simp only [allTrans, List.mem_filterMap, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
          mem_allC4Paths_iff]
        constructor
        · rintro ⟨p, _, hp⟩
          by_cases h : IsValidTrans (.one a) (.one a') (.oneToOne p)
          · simp only [h, ↓reduceIte, Option.some.injEq, Trans.oneToOne.injEq] at hp
            exact hp ▸ h
          · simp [h] at hp
        · intro h
          exact ⟨p1, ⟨h.1, h.2.1, h.2.2.1⟩, by simp [h]⟩
      | oneToTwo _ _ | twoToOne _ _ _ | twoToTwo _ _ _ _ =>
        change _ ↔ False
        simp only [allTrans, List.mem_filterMap, iff_false, not_exists, not_and]
        intro p _ hp
        split_ifs at hp <;> cases hp
    | two a' b' c' hbc hab hac =>
      cases t with
      | oneToTwo p1 p2 =>
        simp only [allTrans, List.mem_flatMap, List.mem_filterMap, List.mem_filter,
          Bool.and_eq_true, beq_iff_eq, mem_allC4Paths_iff]
        constructor
        · rintro ⟨q1, _, q2, _, hq⟩
          by_cases h : IsValidTrans (.one a) (.two a' b' c' hbc hab hac) (.oneToTwo q1 q2)
          · simp only [h, ↓reduceIte, Option.some.injEq, Trans.oneToTwo.injEq] at hq
            rcases hq with ⟨rfl, rfl⟩; exact h
          · simp [h] at hq
        · intro h
          refine ⟨p1, ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩, p2, ⟨h.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩, ?_⟩
          simp [h]
      | oneToOne _ | twoToOne _ _ _ | twoToTwo _ _ _ _ =>
        change _ ↔ False
        simp only [allTrans, List.mem_flatMap, List.mem_filterMap, iff_false,
          not_exists, not_and]
        intro q1 _ q2 _ hp
        split_ifs at hp <;> cases hp
  | two a b c hbc hab hac =>
    cases st' with
    | one a' =>
      cases t with
      | twoToOne rev p1 p2 =>
        simp only [allTrans, List.mem_flatMap, List.mem_filterMap, List.mem_filter,
          Bool.and_eq_true, beq_iff_eq, mem_allC4Paths_iff]
        constructor
        · rintro ⟨r, _, q1, _, q2, _, hq⟩
          by_cases h : IsValidTrans (.two a b c hbc hab hac) (.one a') (.twoToOne r q1 q2)
          · simp only [h, ↓reduceIte, Option.some.injEq, Trans.twoToOne.injEq] at hq
            rcases hq with ⟨rfl, rfl, rfl⟩; exact h
          · simp [h] at hq
        · intro h
          refine ⟨rev, by cases rev <;> simp, p1, ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩,
            p2, ⟨h.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩, ?_⟩
          simp [h]
      | oneToOne _ | oneToTwo _ _ | twoToTwo _ _ _ _ =>
        change _ ↔ False
        simp only [allTrans, List.mem_flatMap, List.mem_filterMap, iff_false,
          not_exists, not_and]
        intro r _ q1 _ q2 _ hp
        split_ifs at hp <;> cases hp
    | two a' b' c' hbc' hab' hac' =>
      cases t with
      | twoToTwo rev p1 p2 p3 =>
        simp only [allTrans, List.mem_flatMap, List.mem_filterMap, List.mem_filter,
          Bool.and_eq_true, beq_iff_eq, mem_shortC4Paths_iff]
        constructor
        · rintro ⟨r, _, q1, _, q2, _, q3, _, hq⟩
          by_cases h : IsValidTrans (.two a b c hbc hab hac) (.two a' b' c' hbc' hab' hac') (.twoToTwo r q1 q2 q3)
          · simp only [h, ↓reduceIte, Option.some.injEq, Trans.twoToTwo.injEq] at hq
            rcases hq with ⟨rfl, rfl, rfl, rfl⟩; exact h
          · simp [h] at hq
        · intro h
          have ⟨hl1, hl2, hl3⟩ := three_disj_len_le_two h.1 h.2.1 h.2.2.1
            h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
          refine ⟨rev, by cases rev <;> simp,
            p1, ⟨⟨h.1, hl1⟩, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩,
            p2, ⟨⟨h.2.1, hl2⟩, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1⟩,
            p3, ⟨⟨h.2.2.1, hl3⟩, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2⟩, ?_⟩
          simp [h]
      | oneToOne _ | oneToTwo _ _ | twoToOne _ _ _ =>
        change _ ↔ False
        simp only [allTrans, List.mem_flatMap, List.mem_filterMap, iff_false,
          not_exists, not_and]
        intro r _ q1 _ q2 _ q3 _ hp
        split_ifs at hp <;> cases hp

def transCount (st st' : State) : ℕ := (allTrans st st').length
def initCount (st : State) : ℕ := transCount (.one 0) st

def transMat : List (List ℕ) :=
  allStates.map fun st' => allStates.map fun st => transCount st st'

def initVecList : List ℕ := allStates.map initCount

def stepVecList (v : List ℕ) : List ℕ :=
  transMat.map fun row => (List.zipWith (· * ·) row v).sum

def vecList : ℕ → List ℕ
  | 0 => initVecList
  | k + 1 => stepVecList (vecList k)

def stateIdx (st : State) : ℕ := allStates.idxOf st

lemma stateIdx_lt (st : State) : stateIdx st < allStates.length :=
  List.idxOf_lt_length_of_mem (mem_allStates st)

lemma allStates_getElem_stateIdx (st : State) :
    allStates[stateIdx st]'(stateIdx_lt st) = st :=
  List.getElem_idxOf (stateIdx_lt st)

def vecNat (k : ℕ) (st : State) : ℕ :=
  (vecList k).getD (stateIdx st) 0

def stepNat (v : State → ℕ) (st' : State) : ℕ :=
  (allStates.map fun st => transCount st st' * v st).sum

lemma vecList_length (k : ℕ) : (vecList k).length = allStates.length := by
  induction k with
  | zero => simp [vecList, initVecList]
  | succ k ih => simp [vecList, stepVecList, transMat]

lemma zipWith_sum_eq (f : State → ℕ) (v : List ℕ) (hv : v.length = allStates.length) :
    (List.zipWith (· * ·) (allStates.map f) v).sum =
      (allStates.map fun st => f st * v.getD (stateIdx st) 0).sum := by
  have hnodup := allStates_nodup
  have hlen1 : (List.zipWith (· * ·) (allStates.map f) v).length = allStates.length := by simp [hv]
  have hlen2 : (allStates.map fun st => f st * v.getD (stateIdx st) 0).length = allStates.length := by simp
  congr 1
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have hi : i < allStates.length := by omega
  simp only [List.getElem_zipWith, List.getElem_map]
  have hidx : stateIdx allStates[i] = i := List.Nodup.idxOf_getElem hnodup i hi
  rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < v.length)]
  rfl

lemma vecNat_zero (st : State) : vecNat 0 st = initCount st := by
  unfold vecNat vecList initVecList
  have hlt := stateIdx_lt st
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hlt)]
  simp [allStates_getElem_stateIdx]

lemma vecNat_succ (k : ℕ) (st' : State) : vecNat (k + 1) st' = stepNat (vecNat k) st' := by
  unfold vecNat stepNat
  have hlt := stateIdx_lt st'
  rw [vecList, stepVecList, transMat]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hlt)]
  simp only [Option.getD_some, List.getElem_map, allStates_getElem_stateIdx]
  exact zipWith_sum_eq (fun st => transCount st st') (vecList k) (vecList_length k)

def stepInt (v : State → ℤ) (st' : State) : ℤ :=
  (allStates.map fun st => (transCount st st' : ℤ) * v st).sum

def step2Int (v : State → ℤ) : State → ℤ := stepInt (stepInt v)

def uInt (n : ℕ) (st : State) : ℤ := (vecNat (2 * n + 1) st : ℤ)

lemma stepInt_coe (v : State → ℕ) (st' : State) :
    (stepNat v st' : ℤ) = stepInt (fun st => (v st : ℤ)) st' := by
  unfold stepNat stepInt
  induction allStates with
  | nil => simp
  | cons x xs ih => simp [ih]

lemma uInt_succ (n : ℕ) : uInt (n + 1) = step2Int (uInt n) := by
  funext st
  unfold uInt step2Int
  have h : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by omega
  have hfun : (fun s => (vecNat (2 * n + 1 + 1) s : ℤ)) = stepInt (fun s => (vecNat (2 * n + 1) s : ℤ)) := by
    funext s; rw [vecNat_succ, stepInt_coe]
  rw [h, vecNat_succ, stepInt_coe, hfun]

lemma stepInt_linear (c3 c2 c1 c0 : ℤ) (v0 v1 v2 v3 v4 : State → ℤ)
    (h : ∀ st, v4 st = c3 * v3 st + c2 * v2 st + c1 * v1 st + c0 * v0 st) (st' : State) :
    stepInt v4 st' =
      c3 * stepInt v3 st' + c2 * stepInt v2 st' + c1 * stepInt v1 st' + c0 * stepInt v0 st' := by
  unfold stepInt
  induction allStates with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, h x]
    have hm : ∀ (w a b c d : ℤ),
        w * (c3 * a + c2 * b + c1 * c + c0 * d) =
          c3 * (w * a) + c2 * (w * b) + c1 * (w * c) + c0 * (w * d) := by
      intro w a b c d; simp only [mul_add, mul_left_comm]
    rw [hm]; simp only [mul_add]; omega

lemma step2Int_linear (c3 c2 c1 c0 : ℤ) (v0 v1 v2 v3 v4 : State → ℤ)
    (h : ∀ st, v4 st = c3 * v3 st + c2 * v2 st + c1 * v1 st + c0 * v0 st) (st' : State) :
    step2Int v4 st' =
      c3 * step2Int v3 st' + c2 * step2Int v2 st' + c1 * step2Int v1 st' + c0 * step2Int v0 st' :=
  stepInt_linear c3 c2 c1 c0 _ _ _ _ _ (stepInt_linear c3 c2 c1 c0 v0 v1 v2 v3 v4 h) st'

def checkRec : Bool :=
  let v0 := vecList 1
  let v1 := vecList 3
  let v2 := vecList 5
  let v3 := vecList 7
  let v4 := vecList 9
  (List.range 16).all fun i =>
    ((v4.getD i 0 : ℤ) ==
      21 * (v3.getD i 0 : ℤ) + (-26) * (v2.getD i 0 : ℤ) +
      44 * (v1.getD i 0 : ℤ) + (-8) * (v0.getD i 0 : ℤ))

lemma val0 : vecNat 1 (.one 2) = 6 := by decide
lemma val1 : vecNat 3 (.one 2) = 100 := by decide
lemma val2 : vecNat 5 (.one 2) = 1940 := by decide
lemma val3 : vecNat 7 (.one 2) = 38404 := by decide
lemma checkRec_eq_true : checkRec = true := by decide

lemma uInt_base (st : State) :
    uInt 4 st = 21 * uInt 3 st + (-26) * uInt 2 st + 44 * uInt 1 st + (-8) * uInt 0 st := by
  have h := checkRec_eq_true
  unfold checkRec at h
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have hlen : allStates.length = 16 := by decide
  have hi : stateIdx st < 16 := hlen ▸ stateIdx_lt st
  exact h (stateIdx st) hi

lemma uInt_rec (n : ℕ) (st : State) :
    uInt (n + 4) st = 21 * uInt (n + 3) st - 26 * uInt (n + 2) st + 44 * uInt (n + 1) st - 8 * uInt n st := by
  suffices h : ∀ st, uInt (n + 4) st =
      21 * uInt (n + 3) st + (-26) * uInt (n + 2) st + 44 * uInt (n + 1) st + (-8) * uInt n st by
    have := h st; omega
  induction n with
  | zero => exact uInt_base
  | succ k ih =>
    intro s
    have h4 : uInt (k + 1 + 4) s = step2Int (uInt (k + 4)) s := by
      rw [show k + 1 + 4 = (k + 4) + 1 by omega, uInt_succ]
    have h3 : uInt (k + 1 + 3) s = step2Int (uInt (k + 3)) s := by
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, uInt_succ]
    have h2 : uInt (k + 1 + 2) s = step2Int (uInt (k + 2)) s := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, uInt_succ]
    have h1 : uInt (k + 1 + 1) s = step2Int (uInt (k + 1)) s := by
      rw [show k + 1 + 1 = (k + 1) + 1 by omega, uInt_succ]
    have h0 : uInt (k + 1) s = step2Int (uInt k) s := by rw [uInt_succ]
    rw [h4, h3, h2, h1, h0]
    exact step2Int_linear 21 (-26) 44 (-8) (uInt k) (uInt (k + 1)) (uInt (k + 2)) (uInt (k + 3)) (uInt (k + 4)) ih s

/-! ### Part 2: PartialConfig, embeddings, span helpers, and glue_mem -/

abbrev V (k : ℕ) := Fin 4 × Fin (k + 1)

def adj {k : ℕ} (u v : V k) : Prop :=
  (u.2 = v.2 ∧ c4Adj u.1 v.1) ∨
  (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val))

lemma adj_symm {k : ℕ} {u v : V k} (h : adj u v) : adj v u := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨h1.symm, h2.symm⟩
  · right; exact ⟨h1.symm, h2.symm⟩

def PartialConfig (k : ℕ) (st : State) : Set (List (V k) × List (V k)) :=
  match st with
  | .one a =>
      {cfg | cfg.2 = [] ∧ cfg.1.Nodup ∧ (∀ v : V k, v ∈ cfg.1) ∧
        cfg.1.IsChain adj ∧ cfg.1.head? = some (0, 0) ∧
        cfg.1.getLast? = some (a, Fin.last k)}
  | .two a b c _ _ _ =>
      {cfg | cfg.1.Nodup ∧ cfg.2.Nodup ∧ List.Disjoint cfg.1 cfg.2 ∧
        (∀ v : V k, v ∈ cfg.1 ∨ v ∈ cfg.2) ∧
        cfg.1.IsChain adj ∧ cfg.2.IsChain adj ∧
        cfg.1.head? = some (0, 0) ∧ cfg.1.getLast? = some (a, Fin.last k) ∧
        cfg.2.head? = some (b, Fin.last k) ∧ cfg.2.getLast? = some (c, Fin.last k)}

lemma a_eq_ncard (n : ℕ) :
    OMA.S_oeis_a390791.a n = (PartialConfig (2 * n + 1) (.one 2)).ncard := by
  have h : PartialConfig (2 * n + 1) (.one 2) =
      (fun p => (p, ([] : List (V (2 * n + 1))))) ''
        {p : List (OMA.S_oeis_a390791.Vertex n) | p.Nodup ∧
          (∀ v, v ∈ p) ∧ p.IsChain OMA.S_oeis_a390791.adjacent ∧
          p.head? = some (0, 0) ∧ p.getLast? = some (2, Fin.last (2 * n + 1))} := by
    ext ⟨p, q⟩
    simp only [PartialConfig, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hq, h1, h2, h3, h4, h5⟩; exact ⟨p, ⟨h1, h2, h3, h4, h5⟩, rfl, hq.symm⟩
    · rintro ⟨p', ⟨h1, h2, h3, h4, h5⟩, rfl, rfl⟩; exact ⟨rfl, h1, h2, h3, h4, h5⟩
  rw [h, Set.ncard_image_of_injective _ (fun _ _ hxy => (Prod.mk.inj hxy).1)]
  rfl

lemma finite_lists_le_length {α : Type*} [Finite α] (N : ℕ) :
    {l : List α | l.length ≤ N}.Finite := by
  induction N with
  | zero =>
    have : {l : List α | l.length ≤ 0} = {[]} := by ext l; simp
    rw [this]; exact Set.finite_singleton []
  | succ N ih =>
    have : {l : List α | l.length ≤ N + 1} ⊆
        {[]} ∪ (fun p : α × List α => p.1 :: p.2) '' (Set.univ ×ˢ {l : List α | l.length ≤ N}) := by
      intro l hl
      cases l with
      | nil => left; rfl
      | cons x xs => right; exact ⟨(x, xs), ⟨trivial, by simpa using hl⟩, rfl⟩
    exact ((Set.finite_singleton []).union ((Set.finite_univ.prod ih).image _)).subset this

lemma finite_nodup_lists {α : Type*} [Fintype α] : {l : List α | l.Nodup}.Finite :=
  (finite_lists_le_length (Fintype.card α)).subset fun _ h => h.length_le_card

lemma partialConfig_finite (k : ℕ) (st : State) : (PartialConfig k st).Finite := by
  have hprod : ({l : List (V k) | l.Nodup} ×ˢ {l : List (V k) | l.Nodup}).Finite :=
    finite_nodup_lists.prod finite_nodup_lists
  apply hprod.subset
  cases st with
  | one a => rintro ⟨p, q⟩ ⟨hq, hp, _⟩; dsimp only at hq hp; exact ⟨hp, by simp [hq]⟩
  | two a b c _ _ _ => rintro ⟨p, q⟩ ⟨hp, hq, _⟩; exact ⟨hp, hq⟩

def castV {k : ℕ} (v : V k) : V (k + 1) := (v.1, v.2.castSucc)
def lastV {k : ℕ} (r : Fin 4) : V (k + 1) := (r, Fin.last (k + 1))
def isNew {k : ℕ} (v : V (k + 1)) : Bool := decide (v.2 = Fin.last (k + 1))
def lift {k : ℕ} (l : List (V k)) : List (V (k + 1)) := l.map castV
def col {k : ℕ} (p : List (Fin 4)) : List (V (k + 1)) := p.map lastV
def orient {α : Type*} (rev : Bool) (l : List α) : List α := if rev then l.reverse else l

def projOld {k : ℕ} (l : List (V (k + 1))) : List (V k) :=
  l.filterMap fun v => if h : v.2.val < k + 1 then some (v.1, ⟨v.2.val, h⟩) else none

def projNew {k : ℕ} (l : List (V (k + 1))) : List (Fin 4) := l.map Prod.fst

lemma castV_inj {k : ℕ} : Function.Injective (@castV k) := by
  rintro ⟨r1, c1⟩ ⟨r2, c2⟩ h
  simp only [castV, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Fin.castSucc_inj.mp h.2)

lemma lastV_inj {k : ℕ} : Function.Injective (@lastV k) := by
  intro r1 r2 h; simpa [lastV] using h

lemma isNew_castV {k : ℕ} (v : V k) : isNew (castV v) = false := by
  rw [isNew, castV, decide_eq_false_iff_not]
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_last] at this
  have := v.2.isLt; omega

lemma isNew_lastV {k : ℕ} (r : Fin 4) : isNew (lastV (k := k) r) = true := by
  simp [isNew, lastV]

lemma eq_castV_of_isNew_false {k : ℕ} {v : V (k + 1)} (h : isNew v = false) :
    ∃ w : V k, v = castV w := by
  simp only [isNew, decide_eq_false_iff_not] at h
  have hlt : v.2.val < k + 1 := by
    have h1 := v.2.isLt
    have h2 : v.2.val ≠ k + 1 := fun heq => h (Fin.ext heq)
    omega
  exact ⟨(v.1, ⟨v.2.val, hlt⟩), Prod.ext rfl (Fin.ext rfl)⟩

lemma eq_lastV_of_isNew_true {k : ℕ} {v : V (k + 1)} (h : isNew v = true) :
    v = lastV v.1 := by
  simp only [isNew, decide_eq_true_eq] at h
  exact Prod.ext rfl h

lemma lift_inj {k : ℕ} : Function.Injective (@lift k) :=
  List.map_injective_iff.mpr castV_inj

lemma col_inj {k : ℕ} : Function.Injective (@col k) :=
  List.map_injective_iff.mpr lastV_inj

lemma projOld_lift {k : ℕ} (l : List (V k)) : projOld (lift l) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [lift, List.map_cons, projOld, List.filterMap_cons, castV, Fin.val_castSucc,
      x.2.isLt, ↓reduceDIte]
    exact congrArg (x :: ·) ih

lemma lift_projOld {k : ℕ} {l : List (V (k + 1))} (hl : ∀ v ∈ l, isNew v = false) :
    lift (projOld l) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := hl x (List.mem_cons_self ..)
    obtain ⟨w, rfl⟩ := eq_castV_of_isNew_false hx
    simp only [projOld, List.filterMap_cons, castV, Fin.val_castSucc, w.2.isLt, ↓reduceDIte,
      lift, List.map_cons]
    exact congrArg (castV w :: ·) (ih fun v hv => hl v (List.mem_cons_of_mem _ hv))

lemma projNew_col {k : ℕ} (p : List (Fin 4)) : projNew (col (k := k) p) = p := by
  simp [projNew, col, Function.comp_def, lastV]

lemma col_projNew {k : ℕ} {l : List (V (k + 1))} (hl : ∀ v ∈ l, isNew v = true) :
    col (projNew l) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := eq_lastV_of_isNew_true (hl x (List.mem_cons_self ..))
    simp only [projNew, List.map_cons, col]
    rw [← hx]
    exact congrArg (x :: ·) (ih fun v hv => hl v (List.mem_cons_of_mem _ hv))

lemma adj_castV_castV {k : ℕ} (u v : V k) : adj (castV u) (castV v) ↔ adj u v := by
  simp only [adj, castV, Fin.castSucc_inj, Fin.val_castSucc]

lemma adj_lastV_lastV {k : ℕ} (r1 r2 : Fin 4) : adj (lastV (k := k) r1) (lastV r2) ↔ c4Adj r1 r2 := by
  simp only [adj, lastV, Fin.val_last, true_and]
  constructor
  · rintro (h | ⟨_, h | h⟩)
    · exact h
    · omega
    · omega
  · intro h; left; exact h

lemma adj_castV_lastV {k : ℕ} (u : V k) (r : Fin 4) :
    adj (castV u) (lastV r) ↔ u = (r, Fin.last k) := by
  simp only [adj, castV, lastV, Fin.val_castSucc, Fin.val_last]
  constructor
  · rintro (⟨h2, _⟩ | ⟨h1, h2 | h2⟩)
    · have := congrArg Fin.val h2; simp at this; omega
    · exact Prod.ext h1 (Fin.ext (by simp [Fin.val_last]; omega))
    · have := u.2.isLt; omega
  · rintro rfl
    right; exact ⟨rfl, Or.inl (by simp [Fin.val_last])⟩

lemma adj_lastV_castV {k : ℕ} (r : Fin 4) (u : V k) :
    adj (lastV r) (castV u) ↔ u = (r, Fin.last k) :=
  ⟨fun h => (adj_castV_lastV u r).mp (adj_symm h),
   fun h => adj_symm ((adj_castV_lastV u r).mpr h)⟩

lemma takeWhile_append_eq {α : Type*} (p : α → Bool) (l1 l2 : List α)
    (h1 : ∀ x ∈ l1, p x = true) (h2 : ∀ x, l2.head? = some x → p x = false) :
    (l1 ++ l2).takeWhile p = l1 := by
  induction l1 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons y ys => simp [h2 y rfl]
  | cons x xs ih =>
    simp [h1 x (List.mem_cons_self ..), ih (fun z hz => h1 z (List.mem_cons_of_mem _ hz))]

lemma dropWhile_append_eq {α : Type*} (p : α → Bool) (l1 l2 : List α)
    (h1 : ∀ x ∈ l1, p x = true) (h2 : ∀ x, l2.head? = some x → p x = false) :
    (l1 ++ l2).dropWhile p = l2 := by
  induction l1 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons y ys => simp [h2 y rfl]
  | cons x xs ih =>
    simp [h1 x (List.mem_cons_self ..), ih (fun z hz => h1 z (List.mem_cons_of_mem _ hz))]

lemma span_append_eq {α : Type*} (p : α → Bool) (l1 l2 : List α)
    (h1 : ∀ x ∈ l1, p x = true) (h2 : ∀ x, l2.head? = some x → p x = false) :
    (l1 ++ l2).span p = (l1, l2) := by
  rw [List.span_eq_takeWhile_dropWhile, takeWhile_append_eq p l1 l2 h1 h2, dropWhile_append_eq p l1 l2 h1 h2]

lemma span_eq_append {α : Type*} (p : α → Bool) (l : List α) :
    l = (l.span p).1 ++ (l.span p).2 := by
  rw [List.span_eq_takeWhile_dropWhile]
  exact (List.takeWhile_append_dropWhile ..).symm

lemma mem_takeWhile_prop {α : Type*} (p : α → Bool) (l : List α) :
    ∀ x ∈ l.takeWhile p, p x = true := by
  induction l with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    intro x hx
    by_cases hy : p y = true
    · simp only [List.takeWhile, hy, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hy
      · exact ih x hx
    · have hyf : p y = false := Bool.eq_false_iff.mpr hy
      simp [List.takeWhile, hyf] at hx

lemma span_fst_mem {α : Type*} (p : α → Bool) (l : List α) :
    ∀ x ∈ (l.span p).1, p x = true := by
  rw [List.span_eq_takeWhile_dropWhile]
  exact mem_takeWhile_prop p l

lemma span_snd_head {α : Type*} (p : α → Bool) (l : List α) :
    ∀ x, (l.span p).2.head? = some x → p x = false := by
  rw [List.span_eq_takeWhile_dropWhile]
  induction l with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    intro x hx
    by_cases hy : p y = true
    · simp only [List.dropWhile, hy] at hx
      exact ih x hx
    · have hyf : p y = false := Bool.eq_false_iff.mpr hy
      simp only [List.dropWhile, hyf, List.head?_cons, Option.some.injEq] at hx
      exact hx ▸ hyf

lemma isChain_map_iff {α β : Type*} {R : α → α → Prop} {S : β → β → Prop} {f : α → β}
    (h : ∀ x y, S (f x) (f y) ↔ R x y) (l : List α) :
    (l.map f).IsChain S ↔ l.IsChain R := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [List.map_cons] at ih ⊢
      simp only [List.isChain_cons_cons, h, ih]

lemma isChain_orient_iff {k : ℕ} (rev : Bool) (l : List (V (k + 1))) :
    (orient rev l).IsChain adj ↔ l.IsChain adj := by
  cases rev with
  | false => rfl
  | true =>
    simp only [orient, ↓reduceIte, List.isChain_reverse]
    have : (fun a b : V (k + 1) => adj b a) = adj := by
      funext a b; exact propext ⟨adj_symm, adj_symm⟩
    rw [this]

lemma head?_orient {α : Type*} (rev : Bool) (l : List α) :
    (orient rev l).head? = if rev then l.getLast? else l.head? := by
  cases rev <;> simp [orient]

lemma getLast?_orient {α : Type*} (rev : Bool) (l : List α) :
    (orient rev l).getLast? = if rev then l.head? else l.getLast? := by
  cases rev <;> simp [orient]

lemma mem_orient {α : Type*} (rev : Bool) (l : List α) (x : α) :
    x ∈ orient rev l ↔ x ∈ l := by
  cases rev <;> simp [orient]

lemma nodup_orient {α : Type*} (rev : Bool) (l : List α) :
    (orient rev l).Nodup ↔ l.Nodup := by
  cases rev <;> simp [orient]

lemma disj_lift_col {k : ℕ} (l : List (V k)) (p : List (Fin 4)) :
    List.Disjoint (lift l) (col p) := by
  intro v hv1 hv2
  simp only [lift, col, List.mem_map] at hv1 hv2
  rcases hv1 with ⟨w, _, rfl⟩
  rcases hv2 with ⟨r, _, h⟩
  have h1 := isNew_castV w
  rw [← h, isNew_lastV] at h1
  cases h1

lemma disj_col_lift {k : ℕ} (p : List (Fin 4)) (l : List (V k)) :
    List.Disjoint (col p) (lift l) := (disj_lift_col l p).symm

lemma disj_lift_lift {k : ℕ} {l1 l2 : List (V k)} (h : List.Disjoint l1 l2) :
    List.Disjoint (lift l1) (lift l2) := by
  intro v hv1 hv2
  simp only [lift, List.mem_map] at hv1 hv2
  rcases hv1 with ⟨w1, hw1, rfl⟩
  rcases hv2 with ⟨w2, hw2, heq⟩
  exact h hw1 (castV_inj heq ▸ hw2)

lemma disj_col_col {k : ℕ} {p1 p2 : List (Fin 4)} (h : listDisj p1 p2) :
    List.Disjoint (col (k := k) p1) (col p2) := by
  intro v hv1 hv2
  simp only [col, List.mem_map] at hv1 hv2
  rcases hv1 with ⟨r1, hr1, rfl⟩
  rcases hv2 with ⟨r2, hr2, heq⟩
  exact h r1 hr1 (lastV_inj heq ▸ hr2)

def glue {k : ℕ} (t : Trans) (cfg : List (V k) × List (V k)) :
    List (V (k + 1)) × List (V (k + 1)) :=
  match t with
  | .oneToOne p1 => (lift cfg.1 ++ col p1, [])
  | .oneToTwo p1 p2 => (lift cfg.1 ++ col p1, col p2)
  | .twoToOne rev p1 p2 => (lift cfg.1 ++ col p1 ++ orient rev (lift cfg.2) ++ col p2, [])
  | .twoToTwo rev p1 p2 p3 => (lift cfg.1 ++ col p1, col p2 ++ orient rev (lift cfg.2) ++ col p3)

lemma head?_lift {k : ℕ} (l : List (V k)) : (lift l).head? = l.head?.map castV := List.head?_map
lemma getLast?_lift {k : ℕ} (l : List (V k)) : (lift l).getLast? = l.getLast?.map castV := List.getLast?_map
lemma head?_col {k : ℕ} (p : List (Fin 4)) : (col (k := k) p).head? = p.head?.map lastV := List.head?_map
lemma getLast?_col {k : ℕ} (p : List (Fin 4)) : (col (k := k) p).getLast? = p.getLast?.map lastV := List.getLast?_map

lemma ne_nil_of_head?_some {α : Type*} {l : List α} {x : α} (h : l.head? = some x) : l ≠ [] := by
  cases l <;> simp at h ⊢

lemma ne_nil_of_getLast?_some {α : Type*} {l : List α} {x : α} (h : l.getLast? = some x) : l ≠ [] := by
  cases l <;> simp at h ⊢

lemma glue_mem {k : ℕ} {st st' : State} {t : Trans} {cfg : List (V k) × List (V k)}
    (ht : IsValidTrans st st' t) (hcfg : cfg ∈ PartialConfig k st) :
    glue t cfg ∈ PartialConfig (k + 1) st' := by
  cases st with
  | one a =>
    rcases hcfg with ⟨hs2, hnd1, hcov1, hch1, hh1, hl1⟩
    cases st' with
    | one a' =>
      cases t with
      | oneToOne p1 =>
        rcases ht with ⟨⟨hp1ne, hp1nd, hp1ch⟩, hp1h, hp1l, hp1cov⟩
        dsimp only [glue, PartialConfig, Set.mem_ofPred_eq]
        refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
        · exact List.nodup_append.mpr ⟨hnd1.map castV_inj, hp1nd.map lastV_inj,
            fun x hx y hy hxy => disj_lift_col cfg.1 p1 hx (hxy ▸ hy)⟩
        · intro v; simp only [List.mem_append]
          cases hv : isNew v with
          | false =>
            obtain ⟨w, rfl⟩ := eq_castV_of_isNew_false hv
            left; exact List.mem_map_of_mem (hcov1 w)
          | true =>
            rw [eq_lastV_of_isNew_true hv]
            right; exact List.mem_map_of_mem (hp1cov v.1)
        · rw [List.isChain_append]
          refine ⟨(isChain_map_iff adj_castV_castV _).mpr hch1,
            (isChain_map_iff adj_lastV_lastV _).mpr hp1ch, ?_⟩
          intro x hx y hy
          rw [getLast?_lift, hl1] at hx; rw [head?_col, hp1h] at hy
          simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx hy
          rw [← hx, ← hy, adj_castV_lastV]
        · have hne : lift cfg.1 ≠ [] := ne_nil_of_head?_some (by rw [head?_lift, hh1]; rfl)
          rw [List.head?_append_of_ne_nil _ hne, head?_lift, hh1]; rfl
        · have hne : col (k := k) p1 ≠ [] := ne_nil_of_head?_some (by rw [head?_col, hp1h]; rfl)
          rw [List.getLast?_append_of_ne_nil _ hne, getLast?_col, hp1l]; rfl
      | oneToTwo _ _ | twoToOne _ _ _ | twoToTwo _ _ _ _ => cases ht
    | two a' b' c' hbc' hab' hac' =>
      cases t with
      | oneToTwo p1 p2 =>
        rcases ht with ⟨⟨hp1ne, hp1nd, hp1ch⟩, ⟨hp2ne, hp2nd, hp2ch⟩, hd12, hpcov, hp1h, hp1l, hp2h, hp2l⟩
        dsimp only [glue, PartialConfig, Set.mem_ofPred_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact List.nodup_append.mpr ⟨hnd1.map castV_inj, hp1nd.map lastV_inj,
            fun x hx y hy hxy => disj_lift_col cfg.1 p1 hx (hxy ▸ hy)⟩
        · exact hp2nd.map lastV_inj
        · intro x hx1 hx2; simp only [List.mem_append] at hx1
          rcases hx1 with hx1 | hx1
          · exact disj_lift_col cfg.1 p2 hx1 hx2
          · exact disj_col_col hd12 hx1 hx2
        · intro v; simp only [List.mem_append]
          cases hv : isNew v with
          | false =>
            obtain ⟨w, rfl⟩ := eq_castV_of_isNew_false hv
            left; left; exact List.mem_map_of_mem (hcov1 w)
          | true =>
            rw [eq_lastV_of_isNew_true hv]
            rcases hpcov v.1 with h | h
            · left; right; exact List.mem_map_of_mem h
            · right; exact List.mem_map_of_mem h
        · rw [List.isChain_append]
          refine ⟨(isChain_map_iff adj_castV_castV _).mpr hch1,
            (isChain_map_iff adj_lastV_lastV _).mpr hp1ch, ?_⟩
          intro x hx y hy
          rw [getLast?_lift, hl1] at hx; rw [head?_col, hp1h] at hy
          simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx hy
          rw [← hx, ← hy, adj_castV_lastV]
        · exact (isChain_map_iff adj_lastV_lastV _).mpr hp2ch
        · have hne : lift cfg.1 ≠ [] := ne_nil_of_head?_some (by rw [head?_lift, hh1]; rfl)
          rw [List.head?_append_of_ne_nil _ hne, head?_lift, hh1]; rfl
        · have hne : col (k := k) p1 ≠ [] := ne_nil_of_head?_some (by rw [head?_col, hp1h]; rfl)
          rw [List.getLast?_append_of_ne_nil _ hne, getLast?_col, hp1l]; rfl
        · rw [head?_col, hp2h]; rfl
        · rw [getLast?_col, hp2l]; rfl
      | oneToOne _ | twoToOne _ _ _ | twoToTwo _ _ _ _ => cases ht
  | two a b c hbc hab hac =>
    rcases hcfg with ⟨hnd1, hnd2, hdj, hcov, hch1, hch2, hh1, hl1, hh2, hl2⟩
    cases st' with
    | one a' =>
      cases t with
      | twoToOne rev p1 p2 =>
        rcases ht with ⟨⟨hp1ne, hp1nd, hp1ch⟩, ⟨hp2ne, hp2nd, hp2ch⟩, hd12, hpcov, hp1h, hp1l, hp2h, hp2l⟩
        dsimp only [glue, PartialConfig, Set.mem_ofPred_eq]
        have ho_h : (orient rev (lift cfg.2)).head? = some (castV ((if rev then c else b), Fin.last k)) := by
          rw [head?_orient, head?_lift, getLast?_lift, hh2, hl2]; cases rev <;> rfl
        have ho_l : (orient rev (lift cfg.2)).getLast? = some (castV ((if rev then b else c), Fin.last k)) := by
          rw [getLast?_orient, head?_lift, getLast?_lift, hh2, hl2]; cases rev <;> rfl
        have hne1 : lift cfg.1 ≠ [] := ne_nil_of_head?_some (by rw [head?_lift, hh1]; rfl)
        have hnep1 : col (k := k) p1 ≠ [] := ne_nil_of_head?_some (by rw [head?_col, hp1h]; rfl)
        have hneo : orient rev (lift cfg.2) ≠ [] := ne_nil_of_head?_some ho_h
        have hnep2 : col (k := k) p2 ≠ [] := ne_nil_of_head?_some (by rw [head?_col, hp2h]; rfl)
        refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.nodup_append, List.mem_append, mem_orient]
          refine ⟨⟨⟨hnd1.map castV_inj, hp1nd.map lastV_inj,
            fun x hx y hy hxy => disj_lift_col cfg.1 p1 hx (hxy ▸ hy)⟩,
            (nodup_orient rev _).mpr (hnd2.map castV_inj), ?_⟩, hp2nd.map lastV_inj, ?_⟩
          · intro x hx y hy hxy; subst hxy
            rcases hx with hx | hx
            · exact disj_lift_lift hdj hx hy
            · exact disj_col_lift p1 cfg.2 hx hy
          · intro x hx y hy hxy; subst hxy
            rcases hx with (hx | hx) | hx
            · exact disj_lift_col cfg.1 p2 hx hy
            · exact disj_col_col hd12 hx hy
            · exact disj_lift_col cfg.2 p2 hx hy
        · intro v; simp only [List.mem_append, mem_orient]
          cases hv : isNew v with
          | false =>
            obtain ⟨w, rfl⟩ := eq_castV_of_isNew_false hv
            rcases hcov w with hw | hw
            · left; left; left; exact List.mem_map_of_mem hw
            · left; right; exact List.mem_map_of_mem hw
          | true =>
            rw [eq_lastV_of_isNew_true hv]
            rcases hpcov v.1 with h | h
            · left; left; right; exact List.mem_map_of_mem h
            · right; exact List.mem_map_of_mem h
        · rw [List.isChain_append, List.isChain_append, List.isChain_append]
          refine ⟨⟨⟨(isChain_map_iff adj_castV_castV _).mpr hch1,
            (isChain_map_iff adj_lastV_lastV _).mpr hp1ch, ?_⟩,
            (isChain_orient_iff rev _).mpr ((isChain_map_iff adj_castV_castV _).mpr hch2), ?_⟩,
            (isChain_map_iff adj_lastV_lastV _).mpr hp2ch, ?_⟩
          · intro x hx y hy
            rw [getLast?_lift, hl1] at hx; rw [head?_col, hp1h] at hy
            simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx hy
            rw [← hx, ← hy, adj_castV_lastV]
          · intro x hx y hy
            rw [List.getLast?_append_of_ne_nil _ hnep1, getLast?_col, hp1l] at hx
            rw [ho_h] at hy
            simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx hy
            rw [← hx, ← hy, adj_lastV_castV]
          · intro x hx y hy
            rw [List.getLast?_append_of_ne_nil _ hneo, ho_l] at hx
            rw [head?_col, hp2h] at hy
            simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx hy
            rw [← hx, ← hy, adj_castV_lastV]
        · rw [List.append_assoc, List.append_assoc, List.head?_append_of_ne_nil _ hne1, head?_lift, hh1]; rfl
        · rw [List.getLast?_append_of_ne_nil _ hnep2, getLast?_col, hp2l]; rfl
      | oneToOne _ | oneToTwo _ _ | twoToTwo _ _ _ _ => cases ht
    | two a' b' c' hbc' hab' hac' =>
      cases t with
      | twoToTwo rev p1 p2 p3 =>
        rcases ht with ⟨⟨hp1ne, hp1nd, hp1ch⟩, ⟨hp2ne, hp2nd, hp2ch⟩, ⟨hp3ne, hp3nd, hp3ch⟩,
          hd12, hd13, hd23, hpcov, hp1h, hp1l, hp2h, hp2l, hp3h, hp3l⟩
        dsimp only [glue, PartialConfig, Set.mem_ofPred_eq]
        have ho_h : (orient rev (lift cfg.2)).head? = some (castV ((if rev then c else b), Fin.last k)) := by
          rw [head?_orient, head?_lift, getLast?_lift, hh2, hl2]; cases rev <;> rfl
        have ho_l : (orient rev (lift cfg.2)).getLast? = some (castV ((if rev then b else c), Fin.last k)) := by
          rw [getLast?_orient, head?_lift, getLast?_lift, hh2, hl2]; cases rev <;> rfl
        have hne1 : lift cfg.1 ≠ [] := ne_nil_of_head?_some (by rw [head?_lift, hh1]; rfl)
        have hnep1 : col (k := k) p1 ≠ [] := ne_nil_of_head?_some (by rw [head?_col, hp1h]; rfl)
        have hnep2 : col (k := k) p2 ≠ [] := ne_nil_of_head?_some (by rw [head?_col, hp2h]; rfl)
        have hneo : orient rev (lift cfg.2) ≠ [] := ne_nil_of_head?_some ho_h
        have hnep3 : col (k := k) p3 ≠ [] := ne_nil_of_head?_some (by rw [head?_col, hp3h]; rfl)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact List.nodup_append.mpr ⟨hnd1.map castV_inj, hp1nd.map lastV_inj,
            fun x hx y hy hxy => disj_lift_col cfg.1 p1 hx (hxy ▸ hy)⟩
        · simp only [List.nodup_append, List.mem_append, mem_orient]
          refine ⟨⟨hp2nd.map lastV_inj, (nodup_orient rev _).mpr (hnd2.map castV_inj),
            fun x hx y hy hxy => disj_col_lift p2 cfg.2 hx (hxy ▸ hy)⟩, hp3nd.map lastV_inj, ?_⟩
          intro x hx y hy hxy; subst hxy
          rcases hx with hx | hx
          · exact disj_col_col hd23 hx hy
          · exact disj_lift_col cfg.2 p3 hx hy
        · intro x hx1 hx2; simp only [List.mem_append, mem_orient] at hx1 hx2
          rcases hx1 with hx1 | hx1 <;> rcases hx2 with (hx2 | hx2) | hx2
          · exact disj_lift_col cfg.1 p2 hx1 hx2
          · exact disj_lift_lift hdj hx1 hx2
          · exact disj_lift_col cfg.1 p3 hx1 hx2
          · exact disj_col_col hd12 hx1 hx2
          · exact disj_col_lift p1 cfg.2 hx1 hx2
          · exact disj_col_col hd13 hx1 hx2
        · intro v; simp only [List.mem_append, mem_orient]
          cases hv : isNew v with
          | false =>
            obtain ⟨w, rfl⟩ := eq_castV_of_isNew_false hv
            rcases hcov w with hw | hw
            · left; left; exact List.mem_map_of_mem hw
            · right; left; right; exact List.mem_map_of_mem hw
          | true =>
            rw [eq_lastV_of_isNew_true hv]
            rcases hpcov v.1 with h | h | h
            · left; right; exact List.mem_map_of_mem h
            · right; left; left; exact List.mem_map_of_mem h
            · right; right; exact List.mem_map_of_mem h
        · rw [List.isChain_append]
          refine ⟨(isChain_map_iff adj_castV_castV _).mpr hch1,
            (isChain_map_iff adj_lastV_lastV _).mpr hp1ch, ?_⟩
          intro x hx y hy
          rw [getLast?_lift, hl1] at hx; rw [head?_col, hp1h] at hy
          simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx hy
          rw [← hx, ← hy, adj_castV_lastV]
        · rw [List.isChain_append, List.isChain_append]
          refine ⟨⟨(isChain_map_iff adj_lastV_lastV _).mpr hp2ch,
            (isChain_orient_iff rev _).mpr ((isChain_map_iff adj_castV_castV _).mpr hch2), ?_⟩,
            (isChain_map_iff adj_lastV_lastV _).mpr hp3ch, ?_⟩
          · intro x hx y hy
            rw [getLast?_col, hp2l] at hx; rw [ho_h] at hy
            simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx hy
            rw [← hx, ← hy, adj_lastV_castV]
          · intro x hx y hy
            rw [List.getLast?_append_of_ne_nil _ hneo, ho_l] at hx; rw [head?_col, hp3h] at hy
            simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx hy
            rw [← hx, ← hy, adj_castV_lastV]
        · rw [List.head?_append_of_ne_nil _ hne1, head?_lift, hh1]; rfl
        · rw [List.getLast?_append_of_ne_nil _ hnep1, getLast?_col, hp1l]; rfl
        · rw [List.append_assoc, List.head?_append_of_ne_nil _ hnep2, head?_col, hp2h]; rfl
        · rw [List.getLast?_append_of_ne_nil _ hnep3, getLast?_col, hp3l]; rfl
      | oneToOne _ | oneToTwo _ _ | twoToOne _ _ _ => cases ht

/-! ### Part 3: Injectivity and Surjectivity of `glueFun`, `initEquiv`, and `OMA.solution` -/

lemma span_notNew_lift_append {k : ℕ} (l : List (V k)) (rest : List (V (k + 1)))
    (hrest : ∀ x, rest.head? = some x → isNew x = true) :
    (lift l ++ rest).span (fun v => !isNew v) = (lift l, rest) := by
  apply span_append_eq
  · intro x hx
    simp only [lift, List.mem_map] at hx
    rcases hx with ⟨w, _, rfl⟩; simp [isNew_castV]
  · intro x hx; simp [hrest x hx]

lemma span_notNew_orient_lift_append {k : ℕ} (rev : Bool) (l : List (V k)) (rest : List (V (k + 1)))
    (hrest : ∀ x, rest.head? = some x → isNew x = true) :
    (orient rev (lift l) ++ rest).span (fun v => !isNew v) = (orient rev (lift l), rest) := by
  apply span_append_eq
  · intro x hx
    rw [mem_orient] at hx
    simp only [lift, List.mem_map] at hx
    rcases hx with ⟨w, _, rfl⟩; simp [isNew_castV]
  · intro x hx; simp [hrest x hx]

lemma span_isNew_col_append {k : ℕ} (p : List (Fin 4)) (rest : List (V (k + 1)))
    (hrest : ∀ x, rest.head? = some x → isNew x = false) :
    (col (k := k) p ++ rest).span isNew = (col p, rest) := by
  apply span_append_eq
  · intro x hx
    simp only [col, List.mem_map] at hx
    rcases hx with ⟨r, _, rfl⟩; exact isNew_lastV r
  · exact hrest

lemma head?_col_isNew {k : ℕ} {p : List (Fin 4)} {rest : List (V (k + 1))} {r : Fin 4}
    (hp : p.head? = some r) : ∀ x, (col (k := k) p ++ rest).head? = some x → isNew x = true := by
  have hne : col (k := k) p ≠ [] := ne_nil_of_head?_some (by rw [head?_col, hp]; rfl)
  intro x hx
  rw [List.head?_append_of_ne_nil _ hne, head?_col, hp] at hx
  simp only [Option.map_some, Option.some.injEq] at hx
  exact hx ▸ isNew_lastV r

lemma head?_orient_lift_isOld {k : ℕ} {rev : Bool} {l : List (V k)} {rest : List (V (k + 1))}
    (hne : l ≠ []) : ∀ x, (orient rev (lift l) ++ rest).head? = some x → isNew x = false := by
  have hneo : orient rev (lift l) ≠ [] := by
    cases rev <;> simp [orient, lift, hne]
  intro x hx
  rw [List.head?_append_of_ne_nil _ hneo] at hx
  have hmem : x ∈ orient rev (lift l) := List.mem_of_head? hx
  rw [mem_orient] at hmem
  simp only [lift, List.mem_map] at hmem
  rcases hmem with ⟨w, _, rfl⟩
  exact isNew_castV w

lemma orient_lift_eq {k : ℕ} {b1 c1 b2 c2 : Fin 4} {rev1 rev2 : Bool} {l1 l2 : List (V k)}
    (hbc1 : b1 < c1) (hbc2 : b2 < c2)
    (hh1 : l1.head? = some (b1, Fin.last k)) (hl1 : l1.getLast? = some (c1, Fin.last k))
    (hh2 : l2.head? = some (b2, Fin.last k)) (hl2 : l2.getLast? = some (c2, Fin.last k))
    (heq : orient rev1 (lift l1) = orient rev2 (lift l2)) :
    rev1 = rev2 ∧ b1 = b2 ∧ c1 = c2 ∧ l1 = l2 := by
  have hhead := congrArg List.head? heq
  have hlast := congrArg List.getLast? heq
  rw [head?_orient, head?_orient, head?_lift, head?_lift, getLast?_lift, getLast?_lift,
    hh1, hl1, hh2, hl2] at hhead
  rw [getLast?_orient, getLast?_orient, head?_lift, head?_lift, getLast?_lift, getLast?_lift,
    hh1, hl1, hh2, hl2] at hlast
  cases rev1 <;> cases rev2
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at hhead hlast
    have hb : b1 = b2 := (Prod.mk.inj (castV_inj hhead)).1
    have hc : c1 = c2 := (Prod.mk.inj (castV_inj hlast)).1
    exact ⟨rfl, hb, hc, lift_inj heq⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at hhead hlast
    have h1 : b1 = c2 := (Prod.mk.inj (castV_inj hhead)).1
    have h2 : c1 = b2 := (Prod.mk.inj (castV_inj hlast)).1
    have := lt_trans (h1 ▸ hbc1) (h2 ▸ hbc2)
    exact absurd this (lt_irrefl _)
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at hhead hlast
    have h1 : c1 = b2 := (Prod.mk.inj (castV_inj hhead)).1
    have h2 : b1 = c2 := (Prod.mk.inj (castV_inj hlast)).1
    have := lt_trans (h2 ▸ hbc1) (h1 ▸ hbc2)
    exact absurd this (lt_irrefl _)
  · simp only [↓reduceIte, Option.map_some, Option.some.injEq] at hhead hlast
    have hc : c1 = c2 := (Prod.mk.inj (castV_inj hhead)).1
    have hb : b1 = b2 := (Prod.mk.inj (castV_inj hlast)).1
    simp only [orient, ↓reduceIte] at heq
    exact ⟨rfl, hb, hc, lift_inj (List.reverse_injective heq)⟩

def glueFun (k : ℕ) (st' : State) :
    (Σ st : State, {t // t ∈ allTrans st st'} × {cfg // cfg ∈ PartialConfig k st}) →
    {cfg' // cfg' ∈ PartialConfig (k + 1) st'} :=
  fun ⟨st, ⟨t, ht⟩, ⟨cfg, hcfg⟩⟩ =>
    ⟨glue t cfg, glue_mem ((mem_allTrans_iff st st' t).mp ht) hcfg⟩

lemma glueFun_injective (k : ℕ) (st' : State) : Function.Injective (glueFun k st') := by
  rintro ⟨st1, ⟨t1, ht1⟩, ⟨cfg1, hcfg1⟩⟩ ⟨st2, ⟨t2, ht2⟩, ⟨cfg2, hcfg2⟩⟩ heq
  have h1 := (mem_allTrans_iff st1 st' t1).mp ht1
  have h2 := (mem_allTrans_iff st2 st' t2).mp ht2
  have hg : glue t1 cfg1 = glue t2 cfg2 := congrArg Subtype.val heq
  have hg1 : (glue t1 cfg1).1 = (glue t2 cfg2).1 := congrArg Prod.fst hg
  have hg2 : (glue t1 cfg1).2 = (glue t2 cfg2).2 := congrArg Prod.snd hg
  cases st' with
  | one a' =>
    cases st1 with
    | one a1 =>
      cases t1 with
      | oneToOne p1 =>
        rcases hcfg1 with ⟨hcfg1_2, _, _, _, _, hl1⟩
        rcases h1 with ⟨_, hp1h, _, _⟩
        cases st2 with
        | one a2 =>
          cases t2 with
          | oneToOne q1 =>
            rcases hcfg2 with ⟨hcfg2_2, _, _, _, _, hl2⟩
            rcases h2 with ⟨_, hq1h, _, _⟩
            dsimp only [glue] at hg1
            have hs := congrArg (fun l => l.span (fun v => !isNew v)) hg1
            rw [span_notNew_lift_append _ _ (by simpa using head?_col_isNew (rest := []) hp1h),
                span_notNew_lift_append _ _ (by simpa using head?_col_isNew (rest := []) hq1h)] at hs
            have hcf1 : cfg1.1 = cfg2.1 := lift_inj (Prod.mk.inj hs).1
            have hp : p1 = q1 := col_inj (Prod.mk.inj hs).2
            have ha : a1 = a2 := by
              rw [hcf1] at hl1; rw [hl1] at hl2
              exact (Prod.mk.inj (Option.some.inj hl2)).1
            subst ha; subst hp
            have hcfg : cfg1 = cfg2 := Prod.ext hcf1 (hcfg1_2.trans hcfg2_2.symm)
            subst hcfg; rfl
          | oneToTwo _ _ | twoToOne _ _ _ | twoToTwo _ _ _ _ => cases h2
        | two a2 b2 c2 hbc2 hab2 hac2 =>
          cases t2 with
          | twoToOne rev2 q1 q2 =>
            rcases hcfg2 with ⟨_, _, _, _, _, _, _, _, hh2_2, _⟩
            rcases h2 with ⟨_, _, _, _, hq1h, _, _, _⟩
            dsimp only [glue] at hg1
            rw [List.append_assoc, List.append_assoc] at hg1
            have hs := congrArg (fun l => l.span (fun v => !isNew v)) hg1
            rw [span_notNew_lift_append _ _ (by simpa using head?_col_isNew (rest := []) hp1h),
                span_notNew_lift_append _ _ (head?_col_isNew hq1h)] at hs
            have htail := (Prod.mk.inj hs).2
            have hs2 := congrArg (fun l => l.span isNew) htail
            rw [show col (k := k) p1 = col p1 ++ [] from (List.append_nil _).symm,
                span_isNew_col_append _ _ (by intro _ h; cases h),
                span_isNew_col_append _ _ (head?_orient_lift_isOld (ne_nil_of_head?_some hh2_2))] at hs2
            have hnil := (Prod.mk.inj hs2).2
            have hneo : orient rev2 (lift cfg2.2) ≠ [] := by
              cases rev2 <;> simp [orient, lift, ne_nil_of_head?_some hh2_2]
            exact absurd (List.append_eq_nil_iff.mp hnil.symm).1 hneo
          | oneToOne _ | oneToTwo _ _ | twoToTwo _ _ _ _ => cases h2
      | oneToTwo _ _ | twoToOne _ _ _ | twoToTwo _ _ _ _ => cases h1
    | two a1 b1 c1 hbc1 hab1 hac1 =>
      cases t1 with
      | twoToOne rev1 p1 p2 =>
        rcases hcfg1 with ⟨_, _, _, _, _, _, _, hl1, hh1_2, hl1_2⟩
        rcases h1 with ⟨_, _, _, _, hp1h, _, hp2h, _⟩
        cases st2 with
        | one a2 =>
          cases t2 with
          | oneToOne q1 =>
            rcases h2 with ⟨_, hq1h, _, _⟩
            dsimp only [glue] at hg1
            rw [List.append_assoc, List.append_assoc] at hg1
            have hs := congrArg (fun l => l.span (fun v => !isNew v)) hg1
            rw [span_notNew_lift_append _ _ (head?_col_isNew hp1h),
                span_notNew_lift_append _ _ (by simpa using head?_col_isNew (rest := []) hq1h)] at hs
            have htail := (Prod.mk.inj hs).2
            have hs2 := congrArg (fun l => l.span isNew) htail
            rw [span_isNew_col_append _ _ (head?_orient_lift_isOld (ne_nil_of_head?_some hh1_2)),
                show col (k := k) q1 = col q1 ++ [] from (List.append_nil _).symm,
                span_isNew_col_append _ _ (by intro _ h; cases h)] at hs2
            have hnil := (Prod.mk.inj hs2).2
            have hneo : orient rev1 (lift cfg1.2) ≠ [] := by
              cases rev1 <;> simp [orient, lift, ne_nil_of_head?_some hh1_2]
            exact absurd (List.append_eq_nil_iff.mp hnil).1 hneo
          | oneToTwo _ _ | twoToOne _ _ _ | twoToTwo _ _ _ _ => cases h2
        | two a2 b2 c2 hbc2 hab2 hac2 =>
          cases t2 with
          | twoToOne rev2 q1 q2 =>
            rcases hcfg2 with ⟨_, _, _, _, _, _, _, hl2, hh2_2, hl2_2⟩
            rcases h2 with ⟨_, _, _, _, hq1h, _, hq2h, _⟩
            dsimp only [glue] at hg1
            rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at hg1
            have hs1 := congrArg (fun l => l.span (fun v => !isNew v)) hg1
            rw [span_notNew_lift_append _ _ (head?_col_isNew hp1h),
                span_notNew_lift_append _ _ (head?_col_isNew hq1h)] at hs1
            have hcf1 : cfg1.1 = cfg2.1 := lift_inj (Prod.mk.inj hs1).1
            have ha : a1 = a2 := by
              rw [hcf1] at hl1; rw [hl1] at hl2
              exact (Prod.mk.inj (Option.some.inj hl2)).1
            have hs2 := congrArg (fun l => l.span isNew) (Prod.mk.inj hs1).2
            rw [span_isNew_col_append _ _ (head?_orient_lift_isOld (ne_nil_of_head?_some hh1_2)),
                span_isNew_col_append _ _ (head?_orient_lift_isOld (ne_nil_of_head?_some hh2_2))] at hs2
            have hp1 : p1 = q1 := col_inj (Prod.mk.inj hs2).1
            have hs3 := congrArg (fun l => l.span (fun v => !isNew v)) (Prod.mk.inj hs2).2
            rw [span_notNew_orient_lift_append _ _ _ (by simpa using head?_col_isNew (rest := []) hp2h),
                span_notNew_orient_lift_append _ _ _ (by simpa using head?_col_isNew (rest := []) hq2h)] at hs3
            have hp2 : p2 = q2 := col_inj (Prod.mk.inj hs3).2
            have ⟨hrev, hb, hc, hcf2⟩ := orient_lift_eq hbc1 hbc2 hh1_2 hl1_2 hh2_2 hl2_2 (Prod.mk.inj hs3).1
            subst ha; subst hb; subst hc; subst hrev; subst hp1; subst hp2
            have hcfg : cfg1 = cfg2 := Prod.ext hcf1 hcf2
            subst hcfg; rfl
          | oneToOne _ | oneToTwo _ _ | twoToTwo _ _ _ _ => cases h2
      | oneToOne _ | oneToTwo _ _ | twoToTwo _ _ _ _ => cases h1
  | two a' b' c' hbc' hab' hac' =>
    cases st1 with
    | one a1 =>
      cases t1 with
      | oneToTwo p1 p2 =>
        rcases hcfg1 with ⟨hcfg1_2, _, _, _, _, hl1⟩
        rcases h1 with ⟨_, _, _, _, hp1h, _, hp2h, _⟩
        cases st2 with
        | one a2 =>
          cases t2 with
          | oneToTwo q1 q2 =>
            rcases hcfg2 with ⟨hcfg2_2, _, _, _, _, hl2⟩
            rcases h2 with ⟨_, _, _, _, hq1h, _, _, _⟩
            dsimp only [glue] at hg1 hg2
            have hs := congrArg (fun l => l.span (fun v => !isNew v)) hg1
            rw [span_notNew_lift_append _ _ (by simpa using head?_col_isNew (rest := []) hp1h),
                span_notNew_lift_append _ _ (by simpa using head?_col_isNew (rest := []) hq1h)] at hs
            have hcf1 : cfg1.1 = cfg2.1 := lift_inj (Prod.mk.inj hs).1
            have hp1 : p1 = q1 := col_inj (Prod.mk.inj hs).2
            have hp2 : p2 = q2 := col_inj hg2
            have ha : a1 = a2 := by
              rw [hcf1] at hl1; rw [hl1] at hl2
              exact (Prod.mk.inj (Option.some.inj hl2)).1
            subst ha; subst hp1; subst hp2
            have hcfg : cfg1 = cfg2 := Prod.ext hcf1 (hcfg1_2.trans hcfg2_2.symm)
            subst hcfg; rfl
          | oneToOne _ | twoToOne _ _ _ | twoToTwo _ _ _ _ => cases h2
        | two a2 b2 c2 hbc2 hab2 hac2 =>
          cases t2 with
          | twoToTwo rev2 q1 q2 q3 =>
            rcases hcfg2 with ⟨_, _, _, _, _, _, _, _, hh2_2, _⟩
            dsimp only [glue] at hg2
            rw [List.append_assoc] at hg2
            have hs2 := congrArg (fun l => l.span isNew) hg2
            rw [show col (k := k) p2 = col p2 ++ [] from (List.append_nil _).symm,
                span_isNew_col_append _ _ (by intro _ h; cases h),
                span_isNew_col_append _ _ (head?_orient_lift_isOld (ne_nil_of_head?_some hh2_2))] at hs2
            have hnil := (Prod.mk.inj hs2).2
            have hneo : orient rev2 (lift cfg2.2) ≠ [] := by
              cases rev2 <;> simp [orient, lift, ne_nil_of_head?_some hh2_2]
            exact absurd (List.append_eq_nil_iff.mp hnil.symm).1 hneo
          | oneToOne _ | oneToTwo _ _ | twoToOne _ _ _ => cases h2
      | oneToOne _ | twoToOne _ _ _ | twoToTwo _ _ _ _ => cases h1
    | two a1 b1 c1 hbc1 hab1 hac1 =>
      cases t1 with
      | twoToTwo rev1 p1 p2 p3 =>
        rcases hcfg1 with ⟨_, _, _, _, _, _, _, hl1, hh1_2, hl1_2⟩
        rcases h1 with ⟨_, _, _, _, _, _, _, hp1h, _, _, _, hp3h, _⟩
        cases st2 with
        | one a2 =>
          cases t2 with
          | oneToTwo q1 q2 =>
            dsimp only [glue] at hg2
            rw [List.append_assoc] at hg2
            have hs2 := congrArg (fun l => l.span isNew) hg2
            rw [span_isNew_col_append _ _ (head?_orient_lift_isOld (ne_nil_of_head?_some hh1_2)),
                show col (k := k) q2 = col q2 ++ [] from (List.append_nil _).symm,
                span_isNew_col_append _ _ (by intro _ h; cases h)] at hs2
            have hnil := (Prod.mk.inj hs2).2
            have hneo : orient rev1 (lift cfg1.2) ≠ [] := by
              cases rev1 <;> simp [orient, lift, ne_nil_of_head?_some hh1_2]
            exact absurd (List.append_eq_nil_iff.mp hnil).1 hneo
          | oneToOne _ | twoToOne _ _ _ | twoToTwo _ _ _ _ => cases h2
        | two a2 b2 c2 hbc2 hab2 hac2 =>
          cases t2 with
          | twoToTwo rev2 q1 q2 q3 =>
            rcases hcfg2 with ⟨_, _, _, _, _, _, _, hl2, hh2_2, hl2_2⟩
            rcases h2 with ⟨_, _, _, _, _, _, _, hq1h, _, _, _, hq3h, _⟩
            dsimp only [glue] at hg1 hg2
            have hs1 := congrArg (fun l => l.span (fun v => !isNew v)) hg1
            rw [span_notNew_lift_append _ _ (by simpa using head?_col_isNew (rest := []) hp1h),
                span_notNew_lift_append _ _ (by simpa using head?_col_isNew (rest := []) hq1h)] at hs1
            have hcf1 : cfg1.1 = cfg2.1 := lift_inj (Prod.mk.inj hs1).1
            have hp1 : p1 = q1 := col_inj (Prod.mk.inj hs1).2
            have ha : a1 = a2 := by
              rw [hcf1] at hl1; rw [hl1] at hl2
              exact (Prod.mk.inj (Option.some.inj hl2)).1
            rw [List.append_assoc, List.append_assoc] at hg2
            have hs2 := congrArg (fun l => l.span isNew) hg2
            rw [span_isNew_col_append _ _ (head?_orient_lift_isOld (ne_nil_of_head?_some hh1_2)),
                span_isNew_col_append _ _ (head?_orient_lift_isOld (ne_nil_of_head?_some hh2_2))] at hs2
            have hp2 : p2 = q2 := col_inj (Prod.mk.inj hs2).1
            have hs3 := congrArg (fun l => l.span (fun v => !isNew v)) (Prod.mk.inj hs2).2
            rw [span_notNew_orient_lift_append _ _ _ (by simpa using head?_col_isNew (rest := []) hp3h),
                span_notNew_orient_lift_append _ _ _ (by simpa using head?_col_isNew (rest := []) hq3h)] at hs3
            have hp3 : p3 = q3 := col_inj (Prod.mk.inj hs3).2
            have ⟨hrev, hb, hc, hcf2⟩ := orient_lift_eq hbc1 hbc2 hh1_2 hl1_2 hh2_2 hl2_2 (Prod.mk.inj hs3).1
            subst ha; subst hb; subst hc; subst hrev; subst hp1; subst hp2; subst hp3
            have hcfg : cfg1 = cfg2 := Prod.ext hcf1 hcf2
            subst hcfg; rfl
          | oneToOne _ | oneToTwo _ _ | twoToOne _ _ _ => cases h2
      | oneToOne _ | oneToTwo _ _ | twoToOne _ _ _ => cases h1

-- Structural helpers for glueFun_surjective
lemma not_five_distinct_fin4 {r1 r2 r3 r4 r5 : Fin 4}
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h14 : r1 ≠ r4) (h15 : r1 ≠ r5)
    (h23 : r2 ≠ r3) (h24 : r2 ≠ r4) (h25 : r2 ≠ r5)
    (h34 : r3 ≠ r4) (h35 : r3 ≠ r5) (h45 : r4 ≠ r5) : False := by
  have h1 := r1.isLt; have h2 := r2.isLt; have h3 := r3.isLt; have h4 := r4.isLt; have h5 := r5.isLt
  have e12 : r1.val ≠ r2.val := fun h => h12 (Fin.ext h)
  have e13 : r1.val ≠ r3.val := fun h => h13 (Fin.ext h)
  have e14 : r1.val ≠ r4.val := fun h => h14 (Fin.ext h)
  have e15 : r1.val ≠ r5.val := fun h => h15 (Fin.ext h)
  have e23 : r2.val ≠ r3.val := fun h => h23 (Fin.ext h)
  have e24 : r2.val ≠ r4.val := fun h => h24 (Fin.ext h)
  have e25 : r2.val ≠ r5.val := fun h => h25 (Fin.ext h)
  have e34 : r3.val ≠ r4.val := fun h => h34 (Fin.ext h)
  have e35 : r3.val ≠ r5.val := fun h => h35 (Fin.ext h)
  have e45 : r4.val ≠ r5.val := fun h => h45 (Fin.ext h)
  omega

lemma length_ge_two_of_head_ne_last {α : Type*} {l : List α} {x y : α}
    (hh : l.head? = some x) (hl : l.getLast? = some y) (hne : x ≠ y) : 2 ≤ l.length := by
  rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · cases hh
  · simp at hh hl; exact absurd (hh.symm.trans hl) hne
  · simp

lemma exists_head?_of_ne_nil {α : Type*} {l : List α} (h : l ≠ []) : ∃ x, l.head? = some x := by
  cases l with
  | nil => exact absurd rfl h
  | cons x _ => exact ⟨x, rfl⟩

lemma exists_getLast?_of_ne_nil {α : Type*} {l : List α} (h : l ≠ []) : ∃ x, l.getLast? = some x :=
  ⟨l.getLast h, List.getLast?_eq_some_getLast h⟩

lemma extract_old_to_new {k : ℕ} {l : List (V (k + 1))} {r0 rEnd : Fin 4}
    (hch : l.IsChain adj) (hh : l.head? = some (castV (r0, 0))) (hl : l.getLast? = some (lastV rEnd)) :
    let old1 := (l.span (fun v => !isNew v)).1
    let rest1 := (l.span (fun v => !isNew v)).2
    l = old1 ++ rest1 ∧
    old1 ≠ [] ∧ rest1 ≠ [] ∧
    (∀ v ∈ old1, isNew v = false) ∧
    old1.head? = some (castV (r0, 0)) ∧
    rest1.getLast? = some (lastV rEnd) ∧
    ∃ a : Fin 4, old1.getLast? = some (castV (a, Fin.last k)) ∧ rest1.head? = some (lastV a) := by
  intro old1 rest1
  have happ : l = old1 ++ rest1 := span_eq_append (fun v => !isNew v) l
  have hold : ∀ v ∈ old1, isNew v = false := by
    intro v hv; simpa using span_fst_mem (fun v => !isNew v) l v hv
  have hrest_hd : ∀ x, rest1.head? = some x → isNew x = true := by
    intro x hx; simpa using span_snd_head (fun v => !isNew v) l x hx
  have hold_ne : old1 ≠ [] := by
    intro hemp
    rw [hemp, List.nil_append] at happ
    rw [happ] at hh
    have := hrest_hd _ hh
    rw [isNew_castV] at this; cases this
  have hrest_ne : rest1 ≠ [] := by
    intro hemp
    rw [hemp, List.append_nil] at happ
    rw [happ] at hl
    have := hold _ (List.mem_of_getLast? hl)
    rw [isNew_lastV] at this; cases this
  have hold_hh : old1.head? = some (castV (r0, 0)) := by
    rw [happ, List.head?_append_of_ne_nil _ hold_ne] at hh; exact hh
  have hrest_hl : rest1.getLast? = some (lastV rEnd) := by
    rw [happ, List.getLast?_append_of_ne_nil _ hrest_ne] at hl; exact hl
  obtain ⟨u, hu⟩ := exists_getLast?_of_ne_nil hold_ne
  obtain ⟨v, hv⟩ := exists_head?_of_ne_nil hrest_ne
  have hu_old : isNew u = false := hold u (List.mem_of_getLast? hu)
  have hv_new : isNew v = true := hrest_hd v hv
  obtain ⟨w, rfl⟩ := eq_castV_of_isNew_false hu_old
  have hv_eq := eq_lastV_of_isNew_true hv_new
  rw [happ, List.isChain_append] at hch
  have hadj : adj (castV w) v := hch.2.2 _ hu _ hv
  rw [hv_eq, adj_castV_lastV] at hadj
  refine ⟨happ, hold_ne, hrest_ne, hold, hold_hh, hrest_hl, v.1, ?_, ?_⟩
  · rw [hu, hadj]
  · rw [hv, ← hv_eq]

lemma extract_interior_old {k : ℕ} {pre rest : List (V (k + 1))} {rPre rEnd : Fin 4}
    (hnd : (pre ++ rest).Nodup) (hch : (pre ++ rest).IsChain adj)
    (hpre_l : pre.getLast? = some (lastV rPre))
    (hrest_ne : rest ≠ []) (hrest_hd : ∀ x, rest.head? = some x → isNew x = false)
    (hrest_l : rest.getLast? = some (lastV rEnd)) :
    let mid := (rest.span (fun v => !isNew v)).1
    let suf := (rest.span (fun v => !isNew v)).2
    rest = mid ++ suf ∧
    mid ≠ [] ∧ suf ≠ [] ∧
    (∀ v ∈ mid, isNew v = false) ∧
    mid.head? = some (castV (rPre, Fin.last k)) ∧
    suf.getLast? = some (lastV rEnd) ∧
    ∃ rSuf : Fin 4, mid.getLast? = some (castV (rSuf, Fin.last k)) ∧
      suf.head? = some (lastV rSuf) ∧ rPre ≠ rSuf := by
  intro mid suf
  have happ : rest = mid ++ suf := span_eq_append (fun v => !isNew v) rest
  have hmid_old : ∀ v ∈ mid, isNew v = false := by
    intro v hv; simpa using span_fst_mem (fun v => !isNew v) rest v hv
  have hsuf_hd : ∀ x, suf.head? = some x → isNew x = true := by
    intro x hx; simpa using span_snd_head (fun v => !isNew v) rest x hx
  have hmid_ne : mid ≠ [] := by
    intro hemp
    rw [hemp, List.nil_append] at happ
    obtain ⟨x, hx⟩ := exists_head?_of_ne_nil hrest_ne
    have h1 := hrest_hd x hx
    rw [happ] at hx
    have h2 := hsuf_hd x hx
    rw [h1] at h2; cases h2
  have hsuf_ne : suf ≠ [] := by
    intro hemp
    rw [hemp, List.append_nil] at happ
    rw [happ] at hrest_l
    have := hmid_old _ (List.mem_of_getLast? hrest_l)
    rw [isNew_lastV] at this; cases this
  have hsuf_l : suf.getLast? = some (lastV rEnd) := by
    rw [happ, List.getLast?_append_of_ne_nil _ hsuf_ne] at hrest_l; exact hrest_l
  obtain ⟨u1, hu1⟩ := exists_head?_of_ne_nil hmid_ne
  obtain ⟨u2, hu2⟩ := exists_getLast?_of_ne_nil hmid_ne
  obtain ⟨v2, hv2⟩ := exists_head?_of_ne_nil hsuf_ne
  obtain ⟨w1, rfl⟩ := eq_castV_of_isNew_false (hmid_old u1 (List.mem_of_head? hu1))
  obtain ⟨w2, rfl⟩ := eq_castV_of_isNew_false (hmid_old u2 (List.mem_of_getLast? hu2))
  have hv2_eq := eq_lastV_of_isNew_true (hsuf_hd v2 hv2)
  rw [happ, ← List.append_assoc] at hch hnd
  have hch_pre := (List.isChain_append.mp hch).1
  have hadj1 : adj (lastV rPre) (castV w1) := (List.isChain_append.mp hch_pre).2.2 _ hpre_l _ hu1
  have hadj2 : adj (castV w2) v2 := by
    have h1 := (List.isChain_append.mp hch).2.2
    rw [List.getLast?_append_of_ne_nil _ hmid_ne] at h1
    exact h1 _ hu2 _ hv2
  rw [adj_lastV_castV] at hadj1
  rw [hv2_eq, adj_castV_lastV] at hadj2
  have hne_r : rPre ≠ v2.1 := by
    intro heq
    have hmem_pre : lastV rPre ∈ pre := List.mem_of_getLast? hpre_l
    have hmem_suf : lastV rPre ∈ suf := by
      have := List.mem_of_head? hv2
      rw [hv2_eq, ← heq] at this; exact this
    have hdj := (List.nodup_append.mp hnd).2.2
    exact hdj _ (List.mem_append_left mid hmem_pre) _ hmem_suf rfl
  refine ⟨happ, hmid_ne, hsuf_ne, hmid_old, ?_, hsuf_l, v2.1, ?_, ?_, hne_r⟩
  · rw [hu1, hadj1]
  · rw [hu2, hadj2]
  · rw [hv2, ← hv2_eq]

lemma extract_new_then_old {k : ℕ} {l : List (V (k + 1))} {rHead rEnd : Fin 4}
    (_hnd : l.Nodup) (_hch : l.IsChain adj)
    (hh : l.head? = some (lastV rHead)) (hl : l.getLast? = some (lastV rEnd)) :
    let new1 := (l.span isNew).1
    let rest := (l.span isNew).2
    l = new1 ++ rest ∧
    new1 ≠ [] ∧
    (∀ v ∈ new1, isNew v = true) ∧
    new1.head? = some (lastV rHead) ∧
    (rest = [] → new1 = l) ∧
    (rest ≠ [] →
      ∃ rMid : Fin 4, new1.getLast? = some (lastV rMid) ∧
      (∀ x, rest.head? = some x → isNew x = false) ∧
      rest.getLast? = some (lastV rEnd)) := by
  intro new1 rest
  have happ : l = new1 ++ rest := span_eq_append isNew l
  have hnew : ∀ v ∈ new1, isNew v = true := span_fst_mem isNew l
  have hrest_hd : ∀ x, rest.head? = some x → isNew x = false := span_snd_head isNew l
  have hnew_ne : new1 ≠ [] := by
    intro hemp
    rw [hemp, List.nil_append] at happ
    rw [happ] at hh
    have := hrest_hd _ hh
    rw [isNew_lastV] at this; cases this
  have hnew_hh : new1.head? = some (lastV rHead) := by
    rw [happ, List.head?_append_of_ne_nil _ hnew_ne] at hh; exact hh
  refine ⟨happ, hnew_ne, hnew, hnew_hh, ?_, ?_⟩
  · intro hemp; rw [hemp, List.append_nil] at happ; exact happ.symm
  · intro hne
    obtain ⟨v, hv⟩ := exists_getLast?_of_ne_nil hnew_ne
    have hv_eq := eq_lastV_of_isNew_true (hnew v (List.mem_of_getLast? hv))
    have hrest_l : rest.getLast? = some (lastV rEnd) := by
      rw [happ, List.getLast?_append_of_ne_nil _ hne] at hl; exact hl
    exact ⟨v.1, by rw [hv, ← hv_eq], hrest_hd, hrest_l⟩

lemma no_two_interior_olds {k : ℕ} {o1 o2 o3 : List (V (k + 1))} {a u2 v2 u3 v3 : Fin 4}
    (hd12 : List.Disjoint o1 o2) (hd13 : List.Disjoint o1 o3) (hd23 : List.Disjoint o2 o3)
    (ha : castV (a, Fin.last k) ∈ o1)
    (hu2 : castV (u2, Fin.last k) ∈ o2) (hv2 : castV (v2, Fin.last k) ∈ o2) (hne2 : u2 ≠ v2)
    (hu3 : castV (u3, Fin.last k) ∈ o3) (hv3 : castV (v3, Fin.last k) ∈ o3) (hne3 : u3 ≠ v3) :
    False := by
  have h_au2 : a ≠ u2 := fun h => hd12 ha (h ▸ hu2)
  have h_av2 : a ≠ v2 := fun h => hd12 ha (h ▸ hv2)
  have h_au3 : a ≠ u3 := fun h => hd13 ha (h ▸ hu3)
  have h_av3 : a ≠ v3 := fun h => hd13 ha (h ▸ hv3)
  have h_u2u3 : u2 ≠ u3 := fun h => hd23 hu2 (h ▸ hu3)
  have h_u2v3 : u2 ≠ v3 := fun h => hd23 hu2 (h ▸ hv3)
  have h_v2u3 : v2 ≠ u3 := fun h => hd23 hv2 (h ▸ hu3)
  have h_v2v3 : v2 ≠ v3 := fun h => hd23 hv2 (h ▸ hv3)
  exact not_five_distinct_fin4 h_au2 h_av2 h_au3 h_av3 hne2 h_u2u3 h_u2v3 h_v2u3 h_v2v3 hne3

lemma no_three_new_ge_five {k : ℕ} {n1 n2 n3 : List (V (k + 1))}
    (hnd1 : n1.Nodup) (hnd2 : n2.Nodup) (hnd3 : n3.Nodup)
    (hd12 : List.Disjoint n1 n2) (hd13 : List.Disjoint n1 n3) (hd23 : List.Disjoint n2 n3)
    (hn1 : ∀ v ∈ n1, isNew v = true) (hn2 : ∀ v ∈ n2, isNew v = true) (hn3 : ∀ v ∈ n3, isNew v = true)
    (hl1 : 2 ≤ n1.length) (hl2 : 1 ≤ n2.length) (hl3 : 2 ≤ n3.length) : False := by
  have hall_new : ∀ v ∈ n1 ++ n2 ++ n3, isNew v = true := by
    intro v hv; simp only [List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · exact hn1 v hv
    · exact hn2 v hv
    · exact hn3 v hv
  have hnd : (n1 ++ n2 ++ n3).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hnd1, hnd2, fun x hx y hy hxy => hd12 hx (hxy ▸ hy)⟩, hnd3, ?_⟩
    intro x hx y hy hxy; subst hxy
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hd13 hx hy
    · exact hd23 hx hy
  have hcol : col (projNew (n1 ++ n2 ++ n3)) = n1 ++ n2 ++ n3 := col_projNew hall_new
  have hnd_p : (projNew (n1 ++ n2 ++ n3)).Nodup := by
    rw [← hcol] at hnd; exact List.Nodup.of_map lastV hnd
  have hle : (projNew (n1 ++ n2 ++ n3)).length ≤ 4 := by simpa using hnd_p.length_le_card
  simp only [projNew, List.length_map, List.length_append] at hle
  omega

lemma projNew_isC4Path {k : ℕ} {l : List (V (k + 1))}
    (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain adj) (hnew : ∀ v ∈ l, isNew v = true) :
    isC4Path (projNew l) := by
  have hcol : col (projNew l) = l := col_projNew hnew
  refine ⟨?_, ?_, ?_⟩
  · intro hemp; rw [hemp] at hcol; exact hne hcol.symm
  · rw [← hcol] at hnd; exact List.Nodup.of_map lastV hnd
  · rw [← hcol] at hch; exact (isChain_map_iff adj_lastV_lastV _).mp hch

lemma projNew_head? {k : ℕ} {l : List (V (k + 1))} {r : Fin 4}
    (h : l.head? = some (lastV r)) : (projNew l).head? = some r := by
  rw [projNew, List.head?_map, h]; rfl

lemma projNew_getLast? {k : ℕ} {l : List (V (k + 1))} {r : Fin 4}
    (h : l.getLast? = some (lastV r)) : (projNew l).getLast? = some r := by
  rw [projNew, List.getLast?_map, h]; rfl

lemma projOld_nodup {k : ℕ} {l : List (V (k + 1))} (hnd : l.Nodup) (hold : ∀ v ∈ l, isNew v = false) :
    (projOld l).Nodup := by
  have h := lift_projOld hold
  rw [← h] at hnd; exact List.Nodup.of_map castV hnd

lemma projOld_isChain {k : ℕ} {l : List (V (k + 1))} (hch : l.IsChain adj) (hold : ∀ v ∈ l, isNew v = false) :
    (projOld l).IsChain adj := by
  have h := lift_projOld hold
  rw [← h] at hch; exact (isChain_map_iff adj_castV_castV _).mp hch

lemma projOld_head? {k : ℕ} {l : List (V (k + 1))} {w : V k}
    (hold : ∀ v ∈ l, isNew v = false) (h : l.head? = some (castV w)) :
    (projOld l).head? = some w := by
  have hlift := lift_projOld hold
  rw [← hlift, head?_lift] at h
  cases hp : (projOld l).head? with
  | none => rw [hp] at h; cases h
  | some u =>
    rw [hp] at h
    simp only [Option.map_some, Option.some.injEq] at h
    exact congrArg some (castV_inj h)

lemma projOld_getLast? {k : ℕ} {l : List (V (k + 1))} {w : V k}
    (hold : ∀ v ∈ l, isNew v = false) (h : l.getLast? = some (castV w)) :
    (projOld l).getLast? = some w := by
  have hlift := lift_projOld hold
  rw [← hlift, getLast?_lift] at h
  cases hp : (projOld l).getLast? with
  | none => rw [hp] at h; cases h
  | some u =>
    rw [hp] at h
    simp only [Option.map_some, Option.some.injEq] at h
    exact congrArg some (castV_inj h)

lemma projNew_disj {k : ℕ} {l1 l2 : List (V (k + 1))}
    (hd : List.Disjoint l1 l2) (h1 : ∀ v ∈ l1, isNew v = true) (h2 : ∀ v ∈ l2, isNew v = true) :
    listDisj (projNew l1) (projNew l2) := by
  intro r hr1 hr2
  have hm1 : lastV (k := k) r ∈ l1 := by
    rw [← col_projNew h1]; exact List.mem_map_of_mem hr1
  have hm2 : lastV (k := k) r ∈ l2 := by
    rw [← col_projNew h2]; exact List.mem_map_of_mem hr2
  exact hd hm1 hm2

lemma projOld_disj {k : ℕ} {l1 l2 : List (V (k + 1))}
    (hd : List.Disjoint l1 l2) (h1 : ∀ v ∈ l1, isNew v = false) (h2 : ∀ v ∈ l2, isNew v = false) :
    List.Disjoint (projOld l1) (projOld l2) := by
  intro w hw1 hw2
  have hm1 : castV w ∈ l1 := by rw [← lift_projOld h1]; exact List.mem_map_of_mem hw1
  have hm2 : castV w ∈ l2 := by rw [← lift_projOld h2]; exact List.mem_map_of_mem hw2
  exact hd hm1 hm2

lemma mem_projOld_of_castV {k : ℕ} {l : List (V (k + 1))} {w : V k}
    (hold : ∀ v ∈ l, isNew v = false) (hm : castV w ∈ l) : w ∈ projOld l := by
  rw [← lift_projOld hold, lift, List.mem_map] at hm
  rcases hm with ⟨u, hu, heq⟩
  exact castV_inj heq ▸ hu

lemma mem_projNew_of_lastV {k : ℕ} {l : List (V (k + 1))} {r : Fin 4}
    (hnew : ∀ v ∈ l, isNew v = true) (hm : lastV r ∈ l) : r ∈ projNew l := by
  rw [← col_projNew hnew, col, List.mem_map] at hm
  rcases hm with ⟨u, hu, heq⟩
  exact lastV_inj heq ▸ hu

lemma glueFun_surjective (k : ℕ) (st' : State) : Function.Surjective (glueFun k st') := by
  rintro ⟨⟨s1', s2'⟩, hcfg'⟩
  suffices ∃ st t cfg, IsValidTrans st st' t ∧ cfg ∈ PartialConfig k st ∧ glue t cfg = (s1', s2') by
    rcases this with ⟨st, t, cfg, ht, hcfg, hglue⟩
    exact ⟨⟨st, ⟨t, (mem_allTrans_iff st st' t).mpr ht⟩, ⟨cfg, hcfg⟩⟩, Subtype.ext hglue⟩
  cases st' with
  | one a' =>
    rcases hcfg' with ⟨hs2', hnd1, hcov1, hch1, hh1, hl1⟩
    dsimp only at hs2' hnd1 hcov1 hch1 hh1 hl1
    subst hs2'
    have hsp1 := extract_old_to_new (k := k) (r0 := 0) (rEnd := a') hch1 hh1 hl1
    set old1 := (s1'.span (fun v => !isNew v)).1
    set rest1 := (s1'.span (fun v => !isNew v)).2
    rcases hsp1 with ⟨happ1, hold1_ne, hrest1_ne, hold1, hold1_hh, hrest1_hl, a, hold1_hl, hrest1_hh⟩
    have hnd_r1 : rest1.Nodup := (List.nodup_append.mp (happ1 ▸ hnd1)).2.1
    have hch_r1 : rest1.IsChain adj := (List.isChain_append.mp (happ1 ▸ hch1)).2.1
    have hsp2 := extract_new_then_old hnd_r1 hch_r1 hrest1_hh hrest1_hl
    set new1 := (rest1.span isNew).1
    set r2 := (rest1.span isNew).2
    rcases hsp2 with ⟨happ2, hnew1_ne, hnew1, hnew1_hh, hr2_nil, hr2_ne⟩
    by_cases hr2 : r2 = []
    · -- Case 1 -> 1
      have hnew1_eq : new1 = rest1 := hr2_nil hr2
      have hnew1_hl : new1.getLast? = some (lastV a') := hnew1_eq ▸ hrest1_hl
      have hs1_eq : s1' = old1 ++ new1 := by rw [happ1, hnew1_eq]
      have hnd_o1 : old1.Nodup := (List.nodup_append.mp (hs1_eq ▸ hnd1)).1
      have hnd_n1 : new1.Nodup := (List.nodup_append.mp (hs1_eq ▸ hnd1)).2.1
      have hch_o1 : old1.IsChain adj := (List.isChain_append.mp (hs1_eq ▸ hch1)).1
      have hch_n1 : new1.IsChain adj := (List.isChain_append.mp (hs1_eq ▸ hch1)).2.1
      refine ⟨.one a, .oneToOne (projNew new1), (projOld old1, []), ?_, ?_, ?_⟩
      · refine ⟨projNew_isC4Path hnew1_ne hnd_n1 hch_n1 hnew1,
          projNew_head? hnew1_hh, projNew_getLast? hnew1_hl, ?_⟩
        intro r
        have hm : lastV r ∈ old1 ++ new1 := hs1_eq ▸ hcov1 (lastV r)
        rcases List.mem_append.mp hm with hm | hm
        · have := hold1 _ hm; rw [isNew_lastV] at this; cases this
        · exact mem_projNew_of_lastV hnew1 hm
      · refine ⟨rfl, projOld_nodup hnd_o1 hold1, ?_, projOld_isChain hch_o1 hold1,
          projOld_head? hold1 hold1_hh, projOld_getLast? hold1 hold1_hl⟩
        intro w
        have hm : castV w ∈ old1 ++ new1 := hs1_eq ▸ hcov1 (castV w)
        rcases List.mem_append.mp hm with hm | hm
        · exact mem_projOld_of_castV hold1 hm
        · have := hnew1 _ hm; rw [isNew_castV] at this; cases this
      · simp [glue, lift_projOld hold1, col_projNew hnew1, hs1_eq]
    · -- Case 2 -> 1
      rcases hr2_ne hr2 with ⟨u, hnew1_hl, hr2_hd, hr2_hl⟩
      have hsp3 := extract_interior_old (happ2 ▸ hnd_r1) (happ2 ▸ hch_r1) hnew1_hl hr2 hr2_hd hr2_hl
      set old2 := (r2.span (fun v => !isNew v)).1
      set suf2 := (r2.span (fun v => !isNew v)).2
      rcases hsp3 with ⟨happ3, hold2_ne, hsuf2_ne, hold2, hold2_hh, hsuf2_hl, v, hold2_hl, hsuf2_hh, huv⟩
      have hs1_eq : s1' = old1 ++ new1 ++ old2 ++ suf2 := by
        rw [happ1, happ2, happ3]; simp only [List.append_assoc]
      have hnd_s2 : suf2.Nodup := (List.nodup_append.mp (hs1_eq ▸ hnd1)).2.1
      have hch_s2 : suf2.IsChain adj := (List.isChain_append.mp (hs1_eq ▸ hch1)).2.1
      have hsp4 := extract_new_then_old hnd_s2 hch_s2 hsuf2_hh hsuf2_hl
      set new2 := (suf2.span isNew).1
      set r3 := (suf2.span isNew).2
      rcases hsp4 with ⟨happ4, hnew2_ne, hnew2, hnew2_hh, hr3_nil, hr3_ne⟩
      have hr3_empty : r3 = [] := by
        by_contra hr3
        rcases hr3_ne hr3 with ⟨u3, hnew2_hl, hr3_hd, hr3_hl⟩
        have hsp5 := extract_interior_old (happ4 ▸ hnd_s2) (happ4 ▸ hch_s2) hnew2_hl hr3 hr3_hd hr3_hl
        set old3 := (r3.span (fun v => !isNew v)).1
        rcases hsp5 with ⟨happ5, _, _, _, hold3_hh, _, v3, hold3_hl, _, huv3⟩
        have hnd_all : (old1 ++ new1 ++ old2 ++ (new2 ++ (old3 ++ (r3.span (fun v => !isNew v)).2))).Nodup := by
          rw [← happ5, ← happ4, ← hs1_eq]; exact hnd1
        have hd12 : List.Disjoint old1 old2 := by
          have h := (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.2
          exact fun x hx1 hx2 => h x (List.mem_append_left new1 hx1) x hx2 rfl
        have hd13 : List.Disjoint old1 old3 := by
          have h := (List.nodup_append.mp hnd_all).2.2
          exact fun x hx1 hx3 => h x (List.mem_append_left old2 (List.mem_append_left new1 hx1)) x
            (List.mem_append_right new2 (List.mem_append_left _ hx3)) rfl
        have hd23 : List.Disjoint old2 old3 := by
          have h := (List.nodup_append.mp hnd_all).2.2
          exact fun x hx2 hx3 => h x (List.mem_append_right _ hx2) x
            (List.mem_append_right new2 (List.mem_append_left _ hx3)) rfl
        exact no_two_interior_olds hd12 hd13 hd23
          (List.mem_of_getLast? hold1_hl)
          (List.mem_of_head? hold2_hh) (List.mem_of_getLast? hold2_hl) huv
          (List.mem_of_head? hold3_hh) (List.mem_of_getLast? hold3_hl) huv3
      have hnew2_eq : new2 = suf2 := hr3_nil hr3_empty
      have hs1_full : s1' = old1 ++ new1 ++ old2 ++ new2 := by rw [hs1_eq, hnew2_eq]
      have hnew2_hl : new2.getLast? = some (lastV a') := hnew2_eq ▸ hsuf2_hl
      have hnd_f := hs1_full ▸ hnd1
      have hch_f := hs1_full ▸ hch1
      have hnd_o1 : old1.Nodup := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_f).1).1).1
      have hnd_n1 : new1.Nodup := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_f).1).1).2.1
      have hnd_o2 : old2.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_f).1).2.1
      have hnd_n2 : new2.Nodup := (List.nodup_append.mp hnd_f).2.1
      have hd_o12 : List.Disjoint old1 old2 := fun x hx1 hx2 =>
        (List.nodup_append.mp (List.nodup_append.mp hnd_f).1).2.2 x (List.mem_append_left new1 hx1) x hx2 rfl
      have hd_n12 : List.Disjoint new1 new2 := fun x hx1 hx2 =>
        (List.nodup_append.mp hnd_f).2.2 x (List.mem_append_left old2 (List.mem_append_right old1 hx1)) x hx2 rfl
      have hch_o1 : old1.IsChain adj := (List.isChain_append.mp (List.isChain_append.mp (List.isChain_append.mp hch_f).1).1).1
      have hch_n1 : new1.IsChain adj := (List.isChain_append.mp (List.isChain_append.mp (List.isChain_append.mp hch_f).1).1).2.1
      have hch_o2 : old2.IsChain adj := (List.isChain_append.mp (List.isChain_append.mp hch_f).1).2.1
      have hch_n2 : new2.IsChain adj := (List.isChain_append.mp hch_f).2.1
      have hau : a ≠ u := fun h => hd_o12 (List.mem_of_getLast? hold1_hl) (h ▸ List.mem_of_head? hold2_hh)
      have hav : a ≠ v := fun h => hd_o12 (List.mem_of_getLast? hold1_hl) (h ▸ List.mem_of_getLast? hold2_hl)
      have hcov_new : ∀ r : Fin 4, r ∈ projNew new1 ∨ r ∈ projNew new2 := by
        intro r
        have hm : lastV r ∈ old1 ++ new1 ++ old2 ++ new2 := hs1_full ▸ hcov1 (lastV r)
        simp only [List.mem_append] at hm
        rcases hm with ((hm | hm) | hm) | hm
        · have := hold1 _ hm; rw [isNew_lastV] at this; cases this
        · left; exact mem_projNew_of_lastV hnew1 hm
        · have := hold2 _ hm; rw [isNew_lastV] at this; cases this
        · right; exact mem_projNew_of_lastV hnew2 hm
      have hcov_old : ∀ w : V k, w ∈ projOld old1 ∨ w ∈ projOld old2 := by
        intro w
        have hm : castV w ∈ old1 ++ new1 ++ old2 ++ new2 := hs1_full ▸ hcov1 (castV w)
        simp only [List.mem_append] at hm
        rcases hm with ((hm | hm) | hm) | hm
        · left; exact mem_projOld_of_castV hold1 hm
        · have := hnew1 _ hm; rw [isNew_castV] at this; cases this
        · right; exact mem_projOld_of_castV hold2 hm
        · have := hnew2 _ hm; rw [isNew_castV] at this; cases this
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · refine ⟨.two a u v hlt hau hav, .twoToOne false (projNew new1) (projNew new2),
          (projOld old1, projOld old2), ?_, ?_, ?_⟩
        · exact ⟨projNew_isC4Path hnew1_ne hnd_n1 hch_n1 hnew1,
            projNew_isC4Path hnew2_ne hnd_n2 hch_n2 hnew2,
            projNew_disj hd_n12 hnew1 hnew2, hcov_new,
            projNew_head? hnew1_hh, projNew_getLast? hnew1_hl,
            projNew_head? hnew2_hh, projNew_getLast? hnew2_hl⟩
        · exact ⟨projOld_nodup hnd_o1 hold1, projOld_nodup hnd_o2 hold2,
            projOld_disj hd_o12 hold1 hold2, hcov_old,
            projOld_isChain hch_o1 hold1, projOld_isChain hch_o2 hold2,
            projOld_head? hold1 hold1_hh, projOld_getLast? hold1 hold1_hl,
            projOld_head? hold2 hold2_hh, projOld_getLast? hold2 hold2_hl⟩
        · simp [glue, orient, lift_projOld hold1, lift_projOld hold2,
            col_projNew hnew1, col_projNew hnew2, hs1_full]
      · refine ⟨.two a v u hgt hav hau, .twoToOne true (projNew new1) (projNew new2),
          (projOld old1, (projOld old2).reverse), ?_, ?_, ?_⟩
        · exact ⟨projNew_isC4Path hnew1_ne hnd_n1 hch_n1 hnew1,
            projNew_isC4Path hnew2_ne hnd_n2 hch_n2 hnew2,
            projNew_disj hd_n12 hnew1 hnew2, hcov_new,
            projNew_head? hnew1_hh, projNew_getLast? hnew1_hl,
            projNew_head? hnew2_hh, projNew_getLast? hnew2_hl⟩
        · refine ⟨projOld_nodup hnd_o1 hold1, List.nodup_reverse.mpr (projOld_nodup hnd_o2 hold2),
            fun w hw1 hw2 => projOld_disj hd_o12 hold1 hold2 hw1 (List.mem_reverse.mp hw2),
            fun w => (hcov_old w).imp_right List.mem_reverse.mpr,
            projOld_isChain hch_o1 hold1, ?_,
            projOld_head? hold1 hold1_hh, projOld_getLast? hold1 hold1_hl,
            by rw [List.head?_reverse]; exact projOld_getLast? hold2 hold2_hl,
            by rw [List.getLast?_reverse]; exact projOld_head? hold2 hold2_hh⟩
          rw [List.isChain_reverse]
          have hsym : (fun x y : V k => adj y x) = adj := by
            funext x y; exact propext ⟨adj_symm, adj_symm⟩
          rw [hsym]; exact projOld_isChain hch_o2 hold2
        · have hl2 : orient true (lift (projOld old2).reverse) = old2 := by
            simp only [orient, ↓reduceIte, lift, List.map_reverse, List.reverse_reverse]
            exact lift_projOld hold2
          exact Prod.ext (by dsimp only [glue]; rw [lift_projOld hold1, col_projNew hnew1, hl2, col_projNew hnew2, hs1_full]) rfl
  | two a' b' c' hbc' hab' hac' =>
    rcases hcfg' with ⟨hnd1, hnd2, hdj12, hcov', hch1, hch2, hh1, hl1, hh2, hl2⟩
    dsimp only at hnd1 hnd2 hdj12 hcov' hch1 hch2 hh1 hl1 hh2 hl2
    have hsp1 := extract_old_to_new (k := k) (r0 := 0) (rEnd := a') hch1 hh1 hl1
    set old1 := (s1'.span (fun v => !isNew v)).1
    set rest1 := (s1'.span (fun v => !isNew v)).2
    rcases hsp1 with ⟨happ1, hold1_ne, hrest1_ne, hold1, hold1_hh, hrest1_hl, a, hold1_hl, hrest1_hh⟩
    have hnd_r1 : rest1.Nodup := (List.nodup_append.mp (happ1 ▸ hnd1)).2.1
    have hch_r1 : rest1.IsChain adj := (List.isChain_append.mp (happ1 ▸ hch1)).2.1
    have hsp2 := extract_new_then_old hnd_r1 hch_r1 hrest1_hh hrest1_hl
    set new1 := (rest1.span isNew).1
    set r2 := (rest1.span isNew).2
    rcases hsp2 with ⟨happ2, hnew1_ne, hnew1, hnew1_hh, hr2_nil, hr2_ne⟩
    have hsp_s2 := extract_new_then_old hnd2 hch2 hh2 hl2
    set new2 := (s2'.span isNew).1
    set q1 := (s2'.span isNew).2
    rcases hsp_s2 with ⟨happ_s2, hnew2_ne, hnew2, hnew2_hh, hq1_nil, hq1_ne⟩
    -- Prove r2 = []!
    have hr2_empty : r2 = [] := by
      by_contra hr2
      rcases hr2_ne hr2 with ⟨u2, hnew1_hl, hr2_hd, hr2_hl⟩
      have hsp3 := extract_interior_old (happ2 ▸ hnd_r1) (happ2 ▸ hch_r1) hnew1_hl hr2 hr2_hd hr2_hl
      set old2 := (r2.span (fun v => !isNew v)).1
      set suf2 := (r2.span (fun v => !isNew v)).2
      rcases hsp3 with ⟨happ3, _, hsuf2_ne, _, hold2_hh, hsuf2_hl, v2, hold2_hl, hsuf2_hh, huv2⟩
      have hs1_eq : s1' = old1 ++ new1 ++ old2 ++ suf2 := by
        rw [happ1, happ2, happ3]; simp only [List.append_assoc]
      have hnd_f := hs1_eq ▸ hnd1
      have hd_o12 : List.Disjoint old1 old2 := fun x hx1 hx2 =>
        (List.nodup_append.mp (List.nodup_append.mp hnd_f).1).2.2 x (List.mem_append_left new1 hx1) x hx2 rfl
      -- First, q1 must be [] (otherwise s2' also has an interior old block -> 5 distinct Fin 4!)
      have hq1_empty : q1 = [] := by
        by_contra hq1
        rcases hq1_ne hq1 with ⟨u3, hnew2_hl, hq1_hd, hq1_hl⟩
        have hsp4 := extract_interior_old (happ_s2 ▸ hnd2) (happ_s2 ▸ hch2) hnew2_hl hq1 hq1_hd hq1_hl
        set old3 := (q1.span (fun v => !isNew v)).1
        rcases hsp4 with ⟨happ4, _, _, _, hold3_hh, _, v3, hold3_hl, _, huv3⟩
        have hd13 : List.Disjoint old1 old3 := fun x hx1 hx3 =>
          hdj12 (hs1_eq.symm ▸ List.mem_append_left suf2 (List.mem_append_left old2 (List.mem_append_left new1 hx1)))
            (happ_s2.symm ▸ List.mem_append_right new2 (happ4.symm ▸ List.mem_append_left _ hx3))
        have hd23 : List.Disjoint old2 old3 := fun x hx2 hx3 =>
          hdj12 (hs1_eq.symm ▸ List.mem_append_left suf2 (List.mem_append_right _ hx2))
            (happ_s2.symm ▸ List.mem_append_right new2 (happ4.symm ▸ List.mem_append_left _ hx3))
        exact no_two_interior_olds hd_o12 hd13 hd23
          (List.mem_of_getLast? hold1_hl)
          (List.mem_of_head? hold2_hh) (List.mem_of_getLast? hold2_hl) huv2
          (List.mem_of_head? hold3_hh) (List.mem_of_getLast? hold3_hl) huv3
      -- Now s2' = new2 is purely New of length >= 2, new1 has length >= 2, and suf2.takeWhile isNew has length >= 1 -> 5 <= 4!
      have hs2_eq : new2 = s2' := hq1_nil hq1_empty
      have hs2_hl : new2.getLast? = some (lastV c') := hs2_eq ▸ hl2
      have hnd_s2 : suf2.Nodup := (List.nodup_append.mp hnd_f).2.1
      have hch_s2 : suf2.IsChain adj := (List.isChain_append.mp (hs1_eq ▸ hch1)).2.1
      have hsp5 := extract_new_then_old hnd_s2 hch_s2 hsuf2_hh hsuf2_hl
      set new3 := (suf2.span isNew).1
      rcases hsp5 with ⟨happ5, hnew3_ne, hnew3, _, _, _⟩
      have hnd_n1 : new1.Nodup := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_f).1).1).2.1
      have hnd_n3 : new3.Nodup := (List.nodup_append.mp (happ5 ▸ hnd_s2)).1
      have hd_n1n3 : List.Disjoint new1 new3 := fun x hx1 hx3 =>
        (List.nodup_append.mp hnd_f).2.2 x (List.mem_append_left old2 (List.mem_append_right old1 hx1)) x
          (happ5.symm ▸ List.mem_append_left _ hx3) rfl
      have hd_n1n2 : List.Disjoint new1 new2 := fun x hx1 hx2 =>
        hdj12 (hs1_eq.symm ▸ List.mem_append_left suf2 (List.mem_append_left old2 (List.mem_append_right old1 hx1)))
          (hs2_eq ▸ hx2)
      have hd_n3n2 : List.Disjoint new3 new2 := fun x hx3 hx2 =>
        hdj12 (hs1_eq.symm ▸ List.mem_append_right _ (happ5.symm ▸ List.mem_append_left _ hx3))
          (hs2_eq ▸ hx2)
      have hau2 : a ≠ u2 := fun h => hd_o12 (List.mem_of_getLast? hold1_hl) (h ▸ List.mem_of_head? hold2_hh)
      have hlen1 : 2 ≤ new1.length := length_ge_two_of_head_ne_last hnew1_hh hnew1_hl (fun h => hau2 (lastV_inj h))
      have hlen3 : 1 ≤ new3.length := List.length_pos_of_ne_nil hnew3_ne
      have hlen2 : 2 ≤ new2.length := length_ge_two_of_head_ne_last hnew2_hh hs2_hl (fun h => ne_of_lt hbc' (lastV_inj h))
      exact no_three_new_ge_five hnd_n1 hnd_n3 (hs2_eq ▸ hnd2) hd_n1n3 hd_n1n2 hd_n3n2
        hnew1 hnew3 hnew2 hlen1 hlen3 hlen2
    -- Now s1' = old1 ++ new1!
    have hnew1_eq : new1 = rest1 := hr2_nil hr2_empty
    have hnew1_hl : new1.getLast? = some (lastV a') := hnew1_eq ▸ hrest1_hl
    have hs1_eq : s1' = old1 ++ new1 := by rw [happ1, hnew1_eq]
    have hnd_o1 : old1.Nodup := (List.nodup_append.mp (hs1_eq ▸ hnd1)).1
    have hnd_n1 : new1.Nodup := (List.nodup_append.mp (hs1_eq ▸ hnd1)).2.1
    have hch_o1 : old1.IsChain adj := (List.isChain_append.mp (hs1_eq ▸ hch1)).1
    have hch_n1 : new1.IsChain adj := (List.isChain_append.mp (hs1_eq ▸ hch1)).2.1
    by_cases hq1 : q1 = []
    · -- Case 1 -> 2
      have hnew2_eq : new2 = s2' := hq1_nil hq1
      have hnew2_hl : new2.getLast? = some (lastV c') := hnew2_eq ▸ hl2
      have hd_n12 : List.Disjoint new1 new2 := fun x hx1 hx2 =>
        hdj12 (hs1_eq.symm ▸ List.mem_append_right old1 hx1) (hnew2_eq ▸ hx2)
      refine ⟨.one a, .oneToTwo (projNew new1) (projNew new2), (projOld old1, []), ?_, ?_, ?_⟩
      · refine ⟨projNew_isC4Path hnew1_ne hnd_n1 hch_n1 hnew1,
          projNew_isC4Path hnew2_ne (hnew2_eq ▸ hnd2) (hnew2_eq ▸ hch2) hnew2,
          projNew_disj hd_n12 hnew1 hnew2, ?_,
          projNew_head? hnew1_hh, projNew_getLast? hnew1_hl,
          projNew_head? hnew2_hh, projNew_getLast? hnew2_hl⟩
        intro r
        rcases hcov' (lastV r) with hm | hm
        · rw [hs1_eq] at hm
          rcases List.mem_append.mp hm with hm | hm
          · have := hold1 _ hm; rw [isNew_lastV] at this; cases this
          · left; exact mem_projNew_of_lastV hnew1 hm
        · right; exact mem_projNew_of_lastV hnew2 (hnew2_eq.symm ▸ hm)
      · refine ⟨rfl, projOld_nodup hnd_o1 hold1, ?_, projOld_isChain hch_o1 hold1,
          projOld_head? hold1 hold1_hh, projOld_getLast? hold1 hold1_hl⟩
        intro w
        rcases hcov' (castV w) with hm | hm
        · rw [hs1_eq] at hm
          rcases List.mem_append.mp hm with hm | hm
          · exact mem_projOld_of_castV hold1 hm
          · have := hnew1 _ hm; rw [isNew_castV] at this; cases this
        · have := hnew2 _ (hnew2_eq.symm ▸ hm); rw [isNew_castV] at this; cases this
      · exact Prod.ext (by dsimp only [glue]; rw [lift_projOld hold1, col_projNew hnew1, hs1_eq])
          (by dsimp only [glue]; rw [col_projNew hnew2, hnew2_eq])
    · -- Case 2 -> 2
      rcases hq1_ne hq1 with ⟨u, hnew2_hl, hq1_hd, hq1_hl⟩
      have hsp3 := extract_interior_old (happ_s2 ▸ hnd2) (happ_s2 ▸ hch2) hnew2_hl hq1 hq1_hd hq1_hl
      set old2 := (q1.span (fun v => !isNew v)).1
      set suf2 := (q1.span (fun v => !isNew v)).2
      rcases hsp3 with ⟨happ3, hold2_ne, hsuf2_ne, hold2, hold2_hh, hsuf2_hl, v, hold2_hl, hsuf2_hh, huv⟩
      have hs2_eq : s2' = new2 ++ old2 ++ suf2 := by
        rw [happ_s2, happ3]; simp only [List.append_assoc]
      have hnd_s2 : suf2.Nodup := (List.nodup_append.mp (hs2_eq ▸ hnd2)).2.1
      have hch_s2 : suf2.IsChain adj := (List.isChain_append.mp (hs2_eq ▸ hch2)).2.1
      have hsp4 := extract_new_then_old hnd_s2 hch_s2 hsuf2_hh hsuf2_hl
      set new3 := (suf2.span isNew).1
      set q2 := (suf2.span isNew).2
      rcases hsp4 with ⟨happ4, hnew3_ne, hnew3, hnew3_hh, hq2_nil, hq2_ne⟩
      have hd_o12 : List.Disjoint old1 old2 := fun x hx1 hx2 =>
        hdj12 (hs1_eq.symm ▸ List.mem_append_left new1 hx1)
          (hs2_eq.symm ▸ List.mem_append_left suf2 (List.mem_append_right new2 hx2))
      have hq2_empty : q2 = [] := by
        by_contra hq2
        rcases hq2_ne hq2 with ⟨u3, hnew3_hl, hq2_hd, hq2_hl⟩
        have hsp5 := extract_interior_old (happ4 ▸ hnd_s2) (happ4 ▸ hch_s2) hnew3_hl hq2 hq2_hd hq2_hl
        set old3 := (q2.span (fun v => !isNew v)).1
        rcases hsp5 with ⟨happ5, _, _, _, hold3_hh, _, v3, hold3_hl, _, huv3⟩
        have hd13 : List.Disjoint old1 old3 := fun x hx1 hx3 =>
          hdj12 (hs1_eq.symm ▸ List.mem_append_left new1 hx1)
            (hs2_eq.symm ▸ List.mem_append_right _ (happ4.symm ▸ List.mem_append_right new3 (happ5.symm ▸ List.mem_append_left _ hx3)))
        have hd23 : List.Disjoint old2 old3 := fun x hx2 hx3 =>
          (List.nodup_append.mp (hs2_eq ▸ hnd2)).2.2 x (List.mem_append_right new2 hx2) x
            (happ4.symm ▸ List.mem_append_right new3 (happ5.symm ▸ List.mem_append_left _ hx3)) rfl
        exact no_two_interior_olds hd_o12 hd13 hd23
          (List.mem_of_getLast? hold1_hl)
          (List.mem_of_head? hold2_hh) (List.mem_of_getLast? hold2_hl) huv
          (List.mem_of_head? hold3_hh) (List.mem_of_getLast? hold3_hl) huv3
      have hnew3_eq : new3 = suf2 := hq2_nil hq2_empty
      have hs2_full : s2' = new2 ++ old2 ++ new3 := by rw [hs2_eq, hnew3_eq]
      have hnew3_hl : new3.getLast? = some (lastV c') := hnew3_eq ▸ hsuf2_hl
      have hnd_f2 := hs2_full ▸ hnd2
      have hch_f2 := hs2_full ▸ hch2
      have hnd_n2 : new2.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_f2).1).1
      have hnd_o2 : old2.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_f2).1).2.1
      have hnd_n3 : new3.Nodup := (List.nodup_append.mp hnd_f2).2.1
      have hch_n2 : new2.IsChain adj := (List.isChain_append.mp (List.isChain_append.mp hch_f2).1).1
      have hch_o2 : old2.IsChain adj := (List.isChain_append.mp (List.isChain_append.mp hch_f2).1).2.1
      have hch_n3 : new3.IsChain adj := (List.isChain_append.mp hch_f2).2.1
      have hd_n12 : List.Disjoint new1 new2 := fun x hx1 hx2 =>
        hdj12 (hs1_eq.symm ▸ List.mem_append_right old1 hx1)
          (hs2_full.symm ▸ List.mem_append_left new3 (List.mem_append_left old2 hx2))
      have hd_n13 : List.Disjoint new1 new3 := fun x hx1 hx3 =>
        hdj12 (hs1_eq.symm ▸ List.mem_append_right old1 hx1)
          (hs2_full.symm ▸ List.mem_append_right _ hx3)
      have hd_n23 : List.Disjoint new2 new3 := fun x hx2 hx3 =>
        (List.nodup_append.mp hnd_f2).2.2 x (List.mem_append_left old2 hx2) x hx3 rfl
      have hau : a ≠ u := fun h => hd_o12 (List.mem_of_getLast? hold1_hl) (h ▸ List.mem_of_head? hold2_hh)
      have hav : a ≠ v := fun h => hd_o12 (List.mem_of_getLast? hold1_hl) (h ▸ List.mem_of_getLast? hold2_hl)
      have hcov_new : ∀ r : Fin 4, r ∈ projNew new1 ∨ r ∈ projNew new2 ∨ r ∈ projNew new3 := by
        intro r
        rcases hcov' (lastV r) with hm | hm
        · rw [hs1_eq] at hm
          rcases List.mem_append.mp hm with hm | hm
          · have := hold1 _ hm; rw [isNew_lastV] at this; cases this
          · left; exact mem_projNew_of_lastV hnew1 hm
        · rw [hs2_full] at hm; simp only [List.mem_append] at hm
          rcases hm with (hm | hm) | hm
          · right; left; exact mem_projNew_of_lastV hnew2 hm
          · have := hold2 _ hm; rw [isNew_lastV] at this; cases this
          · right; right; exact mem_projNew_of_lastV hnew3 hm
      have hcov_old : ∀ w : V k, w ∈ projOld old1 ∨ w ∈ projOld old2 := by
        intro w
        rcases hcov' (castV w) with hm | hm
        · rw [hs1_eq] at hm
          rcases List.mem_append.mp hm with hm | hm
          · left; exact mem_projOld_of_castV hold1 hm
          · have := hnew1 _ hm; rw [isNew_castV] at this; cases this
        · rw [hs2_full] at hm; simp only [List.mem_append] at hm
          rcases hm with (hm | hm) | hm
          · have := hnew2 _ hm; rw [isNew_castV] at this; cases this
          · right; exact mem_projOld_of_castV hold2 hm
          · have := hnew3 _ hm; rw [isNew_castV] at this; cases this
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · refine ⟨.two a u v hlt hau hav, .twoToTwo false (projNew new1) (projNew new2) (projNew new3),
          (projOld old1, projOld old2), ?_, ?_, ?_⟩
        · exact ⟨projNew_isC4Path hnew1_ne hnd_n1 hch_n1 hnew1,
            projNew_isC4Path hnew2_ne hnd_n2 hch_n2 hnew2,
            projNew_isC4Path hnew3_ne hnd_n3 hch_n3 hnew3,
            projNew_disj hd_n12 hnew1 hnew2, projNew_disj hd_n13 hnew1 hnew3,
            projNew_disj hd_n23 hnew2 hnew3, hcov_new,
            projNew_head? hnew1_hh, projNew_getLast? hnew1_hl,
            projNew_head? hnew2_hh, projNew_getLast? hnew2_hl,
            projNew_head? hnew3_hh, projNew_getLast? hnew3_hl⟩
        · exact ⟨projOld_nodup hnd_o1 hold1, projOld_nodup hnd_o2 hold2,
            projOld_disj hd_o12 hold1 hold2, hcov_old,
            projOld_isChain hch_o1 hold1, projOld_isChain hch_o2 hold2,
            projOld_head? hold1 hold1_hh, projOld_getLast? hold1 hold1_hl,
            projOld_head? hold2 hold2_hh, projOld_getLast? hold2 hold2_hl⟩
        · simp [glue, orient, lift_projOld hold1, lift_projOld hold2,
            col_projNew hnew1, col_projNew hnew2, col_projNew hnew3, hs1_eq, hs2_full]
      · refine ⟨.two a v u hgt hav hau, .twoToTwo true (projNew new1) (projNew new2) (projNew new3),
          (projOld old1, (projOld old2).reverse), ?_, ?_, ?_⟩
        · exact ⟨projNew_isC4Path hnew1_ne hnd_n1 hch_n1 hnew1,
            projNew_isC4Path hnew2_ne hnd_n2 hch_n2 hnew2,
            projNew_isC4Path hnew3_ne hnd_n3 hch_n3 hnew3,
            projNew_disj hd_n12 hnew1 hnew2, projNew_disj hd_n13 hnew1 hnew3,
            projNew_disj hd_n23 hnew2 hnew3, hcov_new,
            projNew_head? hnew1_hh, projNew_getLast? hnew1_hl,
            projNew_head? hnew2_hh, projNew_getLast? hnew2_hl,
            projNew_head? hnew3_hh, projNew_getLast? hnew3_hl⟩
        · refine ⟨projOld_nodup hnd_o1 hold1, List.nodup_reverse.mpr (projOld_nodup hnd_o2 hold2),
            fun w hw1 hw2 => projOld_disj hd_o12 hold1 hold2 hw1 (List.mem_reverse.mp hw2),
            fun w => (hcov_old w).imp_right List.mem_reverse.mpr,
            projOld_isChain hch_o1 hold1, ?_,
            projOld_head? hold1 hold1_hh, projOld_getLast? hold1 hold1_hl,
            by rw [List.head?_reverse]; exact projOld_getLast? hold2 hold2_hl,
            by rw [List.getLast?_reverse]; exact projOld_head? hold2 hold2_hh⟩
          rw [List.isChain_reverse]
          have hsym : (fun x y : V k => adj y x) = adj := by
            funext x y; exact propext ⟨adj_symm, adj_symm⟩
          rw [hsym]; exact projOld_isChain hch_o2 hold2
        · have hl2 : orient true (lift (projOld old2).reverse) = old2 := by
            simp only [orient, ↓reduceIte, lift, List.map_reverse, List.reverse_reverse]
            exact lift_projOld hold2
          exact Prod.ext (by dsimp only [glue]; rw [lift_projOld hold1, col_projNew hnew1, hs1_eq])
            (by dsimp only [glue]; rw [col_projNew hnew2, hl2, col_projNew hnew3, hs2_full])

/-! ### Part 4: Base case `k = 0`, cardinality induction, and main theorem -/

def col0 (p : List (Fin 4)) : List (V 0) := p.map fun r => (r, (0 : Fin 1))
def proj0 (l : List (V 0)) : List (Fin 4) := l.map Prod.fst

lemma col0_inj : Function.Injective col0 :=
  List.map_injective_iff.mpr fun _ _ h => (Prod.mk.inj h).1

lemma proj0_col0 (p : List (Fin 4)) : proj0 (col0 p) = p := by
  simp [proj0, col0, Function.comp_def]

lemma col0_proj0 (l : List (V 0)) : col0 (proj0 l) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨r, c⟩
    have hc : c = 0 := Fin.eq_zero c
    subst hc
    simp only [proj0, col0, List.map_cons] at ih ⊢
    exact congrArg ((r, 0) :: ·) ih

lemma adj0_iff (r1 r2 : Fin 4) : adj (k := 0) (r1, 0) (r2, 0) ↔ c4Adj r1 r2 := by
  simp only [adj, true_and]
  constructor
  · rintro (h | ⟨_, h | h⟩)
    · exact h
    · simp at h
    · simp at h
  · intro h; left; exact h

lemma nat_card_subtype_mem_nodup {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup) :
    Nat.card {x // x ∈ l} = l.length := by
  have heq : {x // x ∈ l} ≃ {x // x ∈ l.toFinset} :=
    Equiv.subtypeEquivRight fun x => List.mem_toFinset.symm
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup hnd]

lemma ncard_zero (st : State) : (PartialConfig 0 st).ncard = initCount st := by
  unfold initCount transCount
  rw [← nat_card_subtype_mem_nodup (allTrans (.one 0) st) (allTrans_nodup (.one 0) st)]
  rw [← Nat.card_coe_set_eq]
  apply Nat.card_congr
  cases st with
  | one a =>
    refine Equiv.ofBijective (fun ⟨cfg, hcfg⟩ => ⟨.oneToOne (proj0 cfg.1), ?_⟩) ⟨?_, ?_⟩
    · rw [mem_allTrans_iff]
      rcases hcfg with ⟨_, hnd, hcov, hch, hh, hl⟩
      have hcol : col0 (proj0 cfg.1) = cfg.1 := col0_proj0 cfg.1
      have hne : proj0 cfg.1 ≠ [] := by
        intro hemp; rw [hemp] at hcol; exact ne_nil_of_head?_some hh hcol.symm
      refine ⟨⟨hne, ?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [← hcol] at hnd; exact List.Nodup.of_map _ hnd
      · rw [← hcol] at hch; exact (isChain_map_iff adj0_iff _).mp hch
      · rw [proj0, List.head?_map, hh]; rfl
      · rw [proj0, List.getLast?_map, hl]; rfl
      · intro r
        have hm := hcov (r, 0)
        rw [← hcol, col0, List.mem_map] at hm
        rcases hm with ⟨u, hu, heq⟩
        exact (Prod.mk.inj heq).1 ▸ hu
    · rintro ⟨⟨p1, q1⟩, h1⟩ ⟨⟨p2, q2⟩, h2⟩ heq
      have hproj : proj0 p1 = proj0 p2 := by
        have := congrArg Subtype.val heq
        simpa using this
      have hp : p1 = p2 := by rw [← col0_proj0 p1, ← col0_proj0 p2, hproj]
      have hq : q1 = q2 := h1.1.trans h2.1.symm
      exact Subtype.ext (Prod.ext hp hq)
    · rintro ⟨t, ht⟩
      rw [mem_allTrans_iff] at ht
      cases t with
      | oneToOne p1 =>
        rcases ht with ⟨⟨_, hpnd, hpch⟩, hph, hpl, hpcov⟩
        refine ⟨⟨(col0 p1, []), ⟨rfl, hpnd.map (fun _ _ h => (Prod.mk.inj h).1), ?_,
          (isChain_map_iff adj0_iff _).mpr hpch,
          by dsimp only; rw [col0, List.head?_map, hph]; rfl,
          by dsimp only; rw [col0, List.getLast?_map, hpl]; rfl⟩⟩, ?_⟩
        · rintro ⟨r, c⟩
          rw [Fin.eq_zero c]
          exact List.mem_map_of_mem (hpcov r)
        · exact Subtype.ext (congrArg Trans.oneToOne (proj0_col0 p1))
      | oneToTwo _ _ | twoToOne _ _ _ | twoToTwo _ _ _ _ => cases ht
  | two a b c hbc hab hac =>
    refine Equiv.ofBijective (fun ⟨cfg, hcfg⟩ => ⟨.oneToTwo (proj0 cfg.1) (proj0 cfg.2), ?_⟩) ⟨?_, ?_⟩
    · rw [mem_allTrans_iff]
      rcases hcfg with ⟨hnd1, hnd2, hdj, hcov, hch1, hch2, hh1, hl1, hh2, hl2⟩
      have hcol1 := col0_proj0 cfg.1
      have hcol2 := col0_proj0 cfg.2
      have hne1 : proj0 cfg.1 ≠ [] := fun hemp => ne_nil_of_head?_some hh1 (hemp ▸ hcol1).symm
      have hne2 : proj0 cfg.2 ≠ [] := fun hemp => ne_nil_of_head?_some hh2 (hemp ▸ hcol2).symm
      refine ⟨⟨hne1, ?_, ?_⟩, ⟨hne2, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hcol1] at hnd1; exact List.Nodup.of_map _ hnd1
      · rw [← hcol1] at hch1; exact (isChain_map_iff adj0_iff _).mp hch1
      · rw [← hcol2] at hnd2; exact List.Nodup.of_map _ hnd2
      · rw [← hcol2] at hch2; exact (isChain_map_iff adj0_iff _).mp hch2
      · intro r hr1 hr2
        have hm1 : (r, (0 : Fin 1)) ∈ cfg.1 := by
          rw [← hcol1]; exact List.mem_map_of_mem hr1
        have hm2 : (r, (0 : Fin 1)) ∈ cfg.2 := by
          rw [← hcol2]; exact List.mem_map_of_mem hr2
        exact hdj hm1 hm2
      · intro r
        rcases hcov (r, 0) with hm | hm
        · left; rw [← hcol1, col0, List.mem_map] at hm; rcases hm with ⟨u, hu, heq⟩; exact (Prod.mk.inj heq).1 ▸ hu
        · right; rw [← hcol2, col0, List.mem_map] at hm; rcases hm with ⟨u, hu, heq⟩; exact (Prod.mk.inj heq).1 ▸ hu
      · rw [proj0, List.head?_map, hh1]; rfl
      · rw [proj0, List.getLast?_map, hl1]; rfl
      · rw [proj0, List.head?_map, hh2]; rfl
      · rw [proj0, List.getLast?_map, hl2]; rfl
    · rintro ⟨⟨p1, q1⟩, _⟩ ⟨⟨p2, q2⟩, _⟩ heq
      have h := congrArg Subtype.val heq
      simp only [Trans.oneToTwo.injEq] at h
      have hp : p1 = p2 := by rw [← col0_proj0 p1, ← col0_proj0 p2, h.1]
      have hq : q1 = q2 := by rw [← col0_proj0 q1, ← col0_proj0 q2, h.2]
      exact Subtype.ext (Prod.ext hp hq)
    · rintro ⟨t, ht⟩
      rw [mem_allTrans_iff] at ht
      cases t with
      | oneToTwo p1 p2 =>
        rcases ht with ⟨⟨_, hp1nd, hp1ch⟩, ⟨_, hp2nd, hp2ch⟩, hd12, hpcov, hp1h, hp1l, hp2h, hp2l⟩
        refine ⟨⟨(col0 p1, col0 p2), ⟨hp1nd.map (fun _ _ h => (Prod.mk.inj h).1),
          hp2nd.map (fun _ _ h => (Prod.mk.inj h).1), ?_, ?_,
          (isChain_map_iff adj0_iff _).mpr hp1ch, (isChain_map_iff adj0_iff _).mpr hp2ch,
          by dsimp only; rw [col0, List.head?_map, hp1h]; rfl,
          by dsimp only; rw [col0, List.getLast?_map, hp1l]; rfl,
          by dsimp only; rw [col0, List.head?_map, hp2h]; rfl,
          by dsimp only; rw [col0, List.getLast?_map, hp2l]; rfl⟩⟩, ?_⟩
        · intro x hx1 hx2
          simp only [col0, List.mem_map] at hx1 hx2
          rcases hx1 with ⟨r1, hr1, rfl⟩; rcases hx2 with ⟨r2, hr2, heq⟩
          exact hd12 r1 hr1 ((Prod.mk.inj heq).1 ▸ hr2)
        · rintro ⟨r, c⟩
          rw [Fin.eq_zero c]
          rcases hpcov r with h | h
          · left; exact List.mem_map_of_mem h
          · right; exact List.mem_map_of_mem h
        · exact Subtype.ext (by simp [proj0_col0])
      | oneToOne _ | twoToOne _ _ _ | twoToTwo _ _ _ _ => cases ht

lemma ncard_succ (k : ℕ) (st' : State) :
    (PartialConfig (k + 1) st').ncard = stepNat (fun st => (PartialConfig k st).ncard) st' := by
  have heq : (PartialConfig (k + 1) st').ncard =
      Nat.card (Σ st : State, {t // t ∈ allTrans st st'} × {cfg // cfg ∈ PartialConfig k st}) := by
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_congr (Equiv.ofBijective (glueFun k st')
      ⟨glueFun_injective k st', glueFun_surjective k st'⟩)).symm
  rw [heq]
  have : ∀ st : State, Finite ({t // t ∈ allTrans st st'} × {cfg // cfg ∈ PartialConfig k st}) := by
    intro st
    have : Finite {cfg // cfg ∈ PartialConfig k st} := (partialConfig_finite k st).to_subtype
    have : Finite {t // t ∈ allTrans st st'} := (allTrans st st').finite_toSet.to_subtype
    infer_instance
  rw [Nat.card_sigma]
  have hsum : ∀ st : State,
      Nat.card ({t // t ∈ allTrans st st'} × {cfg // cfg ∈ PartialConfig k st}) =
        transCount st st' * (PartialConfig k st).ncard := by
    intro st
    rw [Nat.card_prod, nat_card_subtype_mem_nodup (allTrans st st') (allTrans_nodup st st'),
      Nat.card_coe_set_eq]
    rfl
  simp only [hsum]
  change ∑ st ∈ allStates.toFinset, transCount st st' * (PartialConfig k st).ncard =
    (allStates.map fun st => transCount st st' * (PartialConfig k st).ncard).sum
  exact List.sum_toFinset _ allStates_nodup

lemma ncard_eq_vecNat (k : ℕ) (st : State) :
    (PartialConfig k st).ncard = vecNat k st := by
  induction k generalizing st with
  | zero => rw [ncard_zero, vecNat_zero]
  | succ k ih =>
    rw [ncard_succ, vecNat_succ]
    unfold stepNat
    congr 1
    apply List.map_congr_left
    intro s _
    dsimp only
    rw [ih s]

lemma a_eq_vecNat (n : ℕ) : OMA.S_oeis_a390791.a n = vecNat (2 * n + 1) (.one 2) := by
  rw [a_eq_ncard, ncard_eq_vecNat]

end OeisA390791Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a390791.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [OeisA390791Proof.a_eq_vecNat]; exact OeisA390791Proof.val0
  · rw [OeisA390791Proof.a_eq_vecNat]; exact OeisA390791Proof.val1
  · rw [OeisA390791Proof.a_eq_vecNat]; exact OeisA390791Proof.val2
  · rw [OeisA390791Proof.a_eq_vecNat]; exact OeisA390791Proof.val3
  · intro n
    simp only [OeisA390791Proof.a_eq_vecNat]
    exact OeisA390791Proof.uInt_rec n (.one 2)
