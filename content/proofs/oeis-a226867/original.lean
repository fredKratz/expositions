import OMAStatements.S_oeis_a226867
import Mathlib

/-!
Proof for A226867. Count indicator arrays by a subset construction read from the top row down. A
state is a row of the larger array with one flag per pair of adjacent columns, true while those two
columns are still equal; Acc m q B says that some sorted larger array continues from the state q and
indicates B. For a set S of states, W m S counts the arrays B that some state of S accepts, and
W (m + 1) S is a sum of W m over the image sets. The reachable sets are listed as bit masks of state
codes with their transition table; the kernel checks the one-step images, the tables of W at the
first levels, and the recurrence at its first level, and the recurrence then holds at every level for
every reachable set. The g.f. step follows the pattern of the merged proof of oeis-a202456 by @jleguina.
-/


theorem lexLt_ofFn {α : Type*} [LinearOrder α] : ∀ {n : ℕ} (f g : Fin n → α),
    List.ofFn f < List.ofFn g ↔ ∃ i : Fin n, (∀ j : Fin n, j < i → f j = g j) ∧ f i < g i
  | 0, f, g => by simp
  | n + 1, f, g => by
    rw [List.ofFn_succ, List.ofFn_succ, List.cons_lt_cons_iff, lexLt_ofFn]
    constructor
    · rintro (h | ⟨h1, i, hi, h2⟩)
      · exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), h⟩
      · refine ⟨i.succ, fun j hj => ?_, h2⟩
        cases j using Fin.cases with
        | zero => exact h1
        | succ j => exact hi j (Fin.succ_lt_succ_iff.mp hj)
    · rintro ⟨i, hi, h2⟩
      cases i using Fin.cases with
      | zero => exact Or.inl h2
      | succ i =>
        exact Or.inr ⟨hi 0 (Fin.succ_pos i), i, fun j hj => hi j.succ (Fin.succ_lt_succ_iff.mpr hj), h2⟩

theorem toLex_le_iff_ofFn {α : Type*} [LinearOrder α] {n : ℕ} (f g : Fin n → α) :
    toLex f ≤ toLex g ↔ List.ofFn f ≤ List.ofFn g := by
  have hlt : toLex f < toLex g ↔ ∃ i : Fin n, (∀ j : Fin n, j < i → f j = g j) ∧ f i < g i :=
    Iff.rfl
  rw [le_iff_eq_or_lt, le_iff_eq_or_lt, lexLt_ofFn, List.ofFn_inj]
  exact or_congr (toLex.injective.eq_iff) hlt

theorem toLex_le_iff_exists {α : Type*} [LinearOrder α] {n : ℕ} (f g : Fin n → α) :
    toLex f ≤ toLex g ↔ f = g ∨ ∃ i : Fin n, (∀ j : Fin n, j < i → f j = g j) ∧ f i < g i := by
  rw [toLex_le_iff_ofFn, le_iff_eq_or_lt, lexLt_ofFn, List.ofFn_inj]

theorem toLex3_le {α : Type*} [LinearOrder α] (r s : Fin 3 → α) :
    toLex r ≤ toLex s ↔ r 0 < s 0 ∨ (r 0 = s 0 ∧ (r 1 < s 1 ∨ (r 1 = s 1 ∧ r 2 ≤ s 2))) := by
  rw [toLex_le_iff_exists]
  constructor
  · rintro (rfl | ⟨i, hi, hlt⟩)
    · exact Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩
    · fin_cases i
      · exact Or.inl hlt
      · exact Or.inr ⟨hi 0 (by decide), Or.inl hlt⟩
      · exact Or.inr ⟨hi 0 (by decide), Or.inr ⟨hi 1 (by decide), hlt.le⟩⟩
  · rintro (h | ⟨h0, h | ⟨h1, h2⟩⟩)
    · exact Or.inr ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), h⟩
    · refine Or.inr ⟨1, fun j hj => ?_, h⟩
      fin_cases j
      · exact h0
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
    · rcases lt_or_eq_of_le h2 with h2 | h2
      · refine Or.inr ⟨2, fun j hj => ?_, h2⟩
        fin_cases j
        · exact h0
        · exact h1
        · exact absurd hj (by decide)
      · left; funext j; fin_cases j
        · exact h0
        · exact h1
        · exact h2

theorem monotone_fin_iff {β : Type*} [Preorder β] {n : ℕ} (f : Fin n → β) :
    Monotone f ↔ ∀ i j : Fin n, j.val = i.val + 1 → f i ≤ f j := by
  constructor
  · intro h i j hij; exact h (by rw [Fin.le_iff_val_le_val]; omega)
  · intro h
    cases n with
    | zero => intro a; exact a.elim0
    | succ k =>
      rw [Fin.monotone_iff_le_succ]
      intro i
      exact h _ _ (by simp)

theorem monotone_fin3 {β : Type*} [Preorder β] (f : Fin 3 → β) :
    Monotone f ↔ f 0 ≤ f 1 ∧ f 1 ≤ f 2 := by
  rw [monotone_fin_iff]
  constructor
  · intro h; exact ⟨h 0 1 rfl, h 1 2 rfl⟩
  · rintro ⟨h01, h12⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> assumption
theorem lexLe_iff_prefix {α : Type*} [LinearOrder α] {n : ℕ} (f g : Fin n → α) :
    List.ofFn f ≤ List.ofFn g ↔ ∀ i : Fin n, (∀ j : Fin n, j < i → f j = g j) → f i ≤ g i := by
  rw [le_iff_eq_or_lt, lexLt_ofFn, List.ofFn_inj]
  constructor
  · rintro (rfl | ⟨i0, h0, hlt⟩) i hi
    · exact le_rfl
    · rcases lt_trichotomy i i0 with h | rfl | h
      · exact (h0 i h).le
      · exact hlt.le
      · exact absurd (hi i0 h) hlt.ne
  · intro H
    by_cases hfg : f = g
    · exact Or.inl hfg
    · right
      have hex : ∃ i, f i ≠ g i := by
        by_contra hc; push_neg at hc; exact hfg (funext hc)
      classical
      have hS : (Finset.univ.filter (fun i => f i ≠ g i)).Nonempty :=
        ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex.choose_spec⟩⟩
      have hm := Finset.min'_mem _ hS
      set i0 := (Finset.univ.filter (fun i => f i ≠ g i)).min' hS
      have hi0 : f i0 ≠ g i0 := (Finset.mem_filter.mp hm).2
      have hpre : ∀ j, j < i0 → f j = g j := by
        intro j hj
        by_contra hne
        exact absurd (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
          (not_le.mpr hj)
      exact ⟨i0, hpre, lt_of_le_of_ne (H i0 hpre) hi0⟩


namespace OMA.P_oeis_a226867

namespace Q3

open PowerSeries

/-- Lexicographic order on binary words of length m: at every position p before which x and y
agree, x p ≤ y p. -/
def LexLE {m : ℕ} (x y : Fin m → Fin 2) : Prop :=
  ∀ p : Fin m, (∀ i : Fin m, i < p → x i = y i) → x p ≤ y p

instance {m : ℕ} (x y : Fin m → Fin 2) : Decidable (LexLE x y) := by
  unfold LexLE; infer_instance

/-- The rows (top to bottom) and the columns (left to right) of the (n+1) X 4 array A are in
lexicographically nondecreasing order. -/
def Sorted {n : ℕ} (A : Fin (n + 1) → Fin 4 → Fin 2) : Prop :=
  (∀ i : Fin n, LexLE (A i.castSucc) (A i.succ)) ∧
    ∀ j : Fin 3, LexLE (fun i => A i j.castSucc) (fun i => A i j.succ)

instance {n : ℕ} (A : Fin (n + 1) → Fin 4 → Fin 2) : Decidable (Sorted A) := by
  unfold Sorted; infer_instance

/-- The determinant of the 2 X 2 subblock w x / y z. -/
def dt (w x y z : Fin 2) : ℤ := (w.val : ℤ) * z.val - (x.val : ℤ) * y.val

/-- The n X 3 array of determinants of the 2 X 2 subblocks of A. -/
def ind {n : ℕ} (A : Fin (n + 1) → Fin 4 → Fin 2) : Fin n → Fin 3 → ℤ :=
  fun i j => dt (A i.castSucc j.castSucc) (A i.castSucc j.succ) (A i.succ j.castSucc)
    (A i.succ j.succ)

/-- A226867(n): the number of n X 3 arrays of determinants of 2 X 2 subblocks of some sorted
(n+1) X 4 binary array. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ.filter fun A : Fin (n + 1) → Fin 4 → Fin 2 => Sorted A).image ind).card


end Q3

open Q3

open PowerSeries Finset

abbrev Row := Fin 4 → Fin 2
abbrev Ltr := Fin 3 → Fin 3
abbrev Flg := Fin 3 → Bool
abbrev St := Row × Flg

theorem lex_cons {m : ℕ} (x y : Fin (m + 1) → Fin 2) :
    LexLE x y ↔ x 0 ≤ y 0 ∧ (x 0 = y 0 → LexLE (Fin.tail x) (Fin.tail y)) := by
  unfold LexLE
  rw [Fin.forall_fin_succ]
  constructor
  · rintro ⟨h0, hs⟩
    refine ⟨h0 (fun i hi => absurd hi (Fin.not_lt_zero i)), fun he p hp => hs p ?_⟩
    intro i hi
    induction i using Fin.cases with
    | zero => exact he
    | succ i' => exact hp i' (Fin.succ_lt_succ_iff.mp hi)
  · rintro ⟨h0, ht⟩
    refine ⟨fun _ => h0, fun p hp => ?_⟩
    have he : x 0 = y 0 := hp 0 (Fin.succ_pos p)
    exact ht he p (fun i hi => hp i.succ (Fin.succ_lt_succ_iff.mpr hi))

theorem lex_zero (x y : Fin 0 → Fin 2) : LexLE x y := fun p => p.elim0

/-- The code of a determinant value: -1, 0, 1 go to 0, 1, 2. -/
def code (z : ℤ) : Fin 3 := if z = -1 then 0 else if z = 0 then 1 else 2

/-- The coded determinant letter of the row pair (r, s). -/
def ltr (r s : Row) : Ltr := fun j =>
  code (dt (r j.castSucc) (r j.succ) (s j.castSucc) (s j.succ))

/-- The coded determinant array of A. -/
def indL {m : ℕ} (A : Fin (m + 1) → Row) : Fin m → Ltr := fun i => ltr (A i.castSucc) (A i.succ)

/-- Coding an integer array entrywise. -/
def cA {m : ℕ} (B : Fin m → Fin 3 → ℤ) : Fin m → Ltr := fun i j => code (B i j)

theorem dt_mem (w x y z : Fin 2) : dt w x y z = -1 ∨ dt w x y z = 0 ∨ dt w x y z = 1 := by
  fin_cases w <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

theorem code_inj (z z' : ℤ) (hz : z = -1 ∨ z = 0 ∨ z = 1) (hz' : z' = -1 ∨ z' = 0 ∨ z' = 1)
    (h : code z = code z') : z = z' := by
  rcases hz with rfl | rfl | rfl <;> rcases hz' with rfl | rfl | rfl <;> first | rfl | exact absurd h (by decide)

theorem a_eq (n : ℕ) : a n = ((univ.filter fun A : Fin (n + 1) → Row => Sorted A).image indL).card := by
  unfold a
  rw [show (univ.filter fun A : Fin (n + 1) → Row => Sorted A).image indL =
      ((univ.filter fun A : Fin (n + 1) → Row => Sorted A).image ind).image cA by
    rw [Finset.image_image]; rfl]
  symm
  apply Finset.card_image_of_injOn
  intro B hB B' hB' h
  obtain ⟨A, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB)
  obtain ⟨A', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB')
  funext i j
  exact code_inj _ _ (dt_mem _ _ _ _) (dt_mem _ _ _ _) (congrFun (congrFun h i) j)

/-- The flagged column pairs of the rows below the first are in nondecreasing order. -/
def ColsOK {m : ℕ} (g : Flg) (A : Fin (m + 1) → Row) : Prop :=
  ∀ j, g j = true → LexLE (fun i : Fin m => A i.succ j.castSucc) (fun i => A i.succ j.succ)

/-- Some sorted continuation of the state q indicates B. -/
def Acc (m : ℕ) (q : St) (B : Fin m → Ltr) : Prop :=
  ∃ A : Fin (m + 1) → Row, A 0 = q.1 ∧ (∀ i : Fin m, LexLE (A i.castSucc) (A i.succ)) ∧
    ColsOK q.2 A ∧ indL A = B

/-- The flags after the row s. -/
def nxt (g : Flg) (s : Row) : Flg := fun j => g j && decide (s j.castSucc = s j.succ)

/-- One step of the automaton, reading the letter b. -/
def Trans (q : St) (b : Ltr) (q' : St) : Prop :=
  LexLE q.1 q'.1 ∧ (∀ j, q.2 j = true → q'.1 j.castSucc ≤ q'.1 j.succ) ∧ ltr q.1 q'.1 = b ∧
    q'.2 = nxt q.2 q'.1

instance (q : St) (b : Ltr) (q' : St) : Decidable (Trans q b q') := by
  unfold Trans; infer_instance

theorem acc_zero (q : St) (B : Fin 0 → Ltr) : Acc 0 q B :=
  ⟨fun _ => q.1, rfl, fun i => i.elim0, fun _ _ => lex_zero _ _, funext fun i => i.elim0⟩

theorem acc_succ (m : ℕ) (q : St) (b : Ltr) (B : Fin m → Ltr) :
    Acc (m + 1) q (Fin.cons b B) ↔ ∃ q', Trans q b q' ∧ Acc m q' B := by
  constructor
  · rintro ⟨A, h0, hr, hc, hi⟩
    refine ⟨(A (Fin.succ 0), nxt q.2 (A (Fin.succ 0))), ⟨?_, ?_, ?_, rfl⟩, Fin.tail A, rfl, ?_, ?_, ?_⟩
    · have := hr 0
      rwa [Fin.castSucc_zero, h0] at this
    · intro j hj
      exact ((lex_cons _ _).1 (hc j hj)).1
    · have := congrFun hi 0
      rw [Fin.cons_zero] at this
      rw [← this, ← h0]
      rfl
    · intro i
      exact hr i.succ
    · intro j hj
      simp only [nxt, Bool.and_eq_true, decide_eq_true_eq] at hj
      exact ((lex_cons _ _).1 (hc j hj.1)).2 hj.2
    · funext i
      have := congrFun hi i.succ
      rw [Fin.cons_succ] at this
      rw [← this]
      rfl
  · rintro ⟨q', ⟨ht1, ht2, ht3, ht4⟩, A', h0, hr, hc, hi⟩
    refine ⟨Fin.cons q.1 A', rfl, ?_, ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero =>
        show LexLE q.1 (A' 0)
        rw [h0]; exact ht1
      | succ i =>
        show LexLE (A' i.castSucc) (A' i.succ)
        exact hr i
    · intro j hj
      rw [lex_cons]
      refine ⟨?_, fun he => ?_⟩
      · show A' 0 j.castSucc ≤ A' 0 j.succ
        rw [h0]; exact ht2 j hj
      · have hg : q'.2 j = true := by
          rw [ht4]
          simp only [nxt, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨hj, ?_⟩
          have he' : A' 0 j.castSucc = A' 0 j.succ := he
          rwa [h0] at he'
        exact hc j hg
    · funext i
      induction i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero, ← ht3, ← h0]
        rfl
      | succ i =>
        rw [Fin.cons_succ, ← hi]
        rfl

open Classical in
/-- The number of arrays B accepted by some state of S. -/
noncomputable def W (m : ℕ) (S : St → Prop) : ℕ :=
  (univ.filter fun B : Fin m → Ltr => ∃ q, S q ∧ Acc m q B).card

theorem W_succ (m : ℕ) (S : St → Prop) :
    W (m + 1) S = ∑ b : Ltr, W m (fun q' => ∃ q, S q ∧ Trans q b q') := by
  unfold W
  rw [Finset.card_filter, ← (Fin.consEquiv fun _ => Ltr).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun B _ => ?_)
  have e : (∃ q, S q ∧ Acc (m + 1) q (Fin.cons b B)) ↔
      ∃ q', (∃ q, S q ∧ Trans q b q') ∧ Acc m q' B := by
    simp only [acc_succ]
    constructor
    · rintro ⟨q, hq, q', ht, ha⟩; exact ⟨q', ⟨q, hq, ht⟩, ha⟩
    · rintro ⟨q', ⟨q, hq, ht⟩, ha⟩; exact ⟨q, hq, q', ht, ha⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (e.1 h1) h2
  · exact absurd (e.2 h2) h1
  · rfl

open Classical in
theorem W_zero (S : St → Prop) : W 0 S = if ∃ q, S q then 1 else 0 := by
  unfold W
  rw [Finset.card_filter, Fintype.sum_unique]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (let ⟨q, hq, _⟩ := h1; ⟨q, hq⟩) h2
  · exact absurd (let ⟨q, hq⟩ := h2; ⟨q, hq, acc_zero q _⟩) h1
  · rfl

/-- The code of a state. -/
def enc (q : St) : ℕ := 1 * (q.1 0).val + 2 * (q.1 1).val + 4 * (q.1 2).val + 8 * (q.1 3).val + 16 * (q.2 0).toNat + 32 * (q.2 1).toNat + 64 * (q.2 2).toNat

/-- The state of a code. -/
def dec (t : ℕ) : St :=
  (fun j => ⟨t / 2 ^ j.val % 2, Nat.mod_lt _ (by norm_num)⟩, fun j => decide (t / 2 ^ (4 + j.val) % 2 = 1))

/-- The code of a letter. -/
def encB (b : Ltr) : ℕ := 1 * (b 0).val + 3 * (b 1).val + 9 * (b 2).val

theorem st_eta (q : St) : q = (![q.1 0, q.1 1, q.1 2, q.1 3], ![q.2 0, q.2 1, q.2 2]) := by
  obtain ⟨r, g⟩ := q
  refine Prod.ext ?_ ?_ <;> funext j <;> fin_cases j <;> rfl

theorem ltr_eta (b : Ltr) : b = ![b 0, b 1, b 2] := by
  funext j; fin_cases j <;> rfl

theorem forall_st {P : St → Prop} (h : ∀ a0 a1 a2 a3 : Fin 2, ∀ g0 g1 g2 : Bool, P (![a0, a1, a2, a3], ![g0, g1, g2])) :
    ∀ q, P q := fun q => by rw [st_eta q]; exact h _ _ _ _ _ _ _

theorem enc_lt : ∀ q, enc q < 128 := forall_st (by decide)

theorem enc_dec : ∀ t, t < 128 → enc (dec t) = t := by decide

theorem encB_lt (b : Ltr) : encB b < 27 := by
  have h : ∀ b0 b1 b2 : Fin 3, encB ![b0, b1, b2] < 27 := by decide
  rw [ltr_eta b]; exact h _ _ _

/-- The one-step image masks, indexed by state code and letter code. -/
def imgT : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 65535, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8738, 34952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2570, 1028, 0, 41120, 16448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2056, 0, 0, 32896, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 204, 0, 0, 50, 0, 0, 0, 0, 0, 52224, 0, 0, 12800, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 136, 0, 32, 0, 0, 0, 0, 0, 0, 34816, 0, 8192, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 130, 64, 0, 32, 0, 0, 2048, 0, 0, 33280, 16384, 0, 8192, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 32768, 0, 0, 0, 0],
   [0, 0, 0, 0, 61680, 0, 0, 0, 0, 0, 0, 0, 0, 3854, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 8224, 32896, 0, 0, 0, 0, 0, 0, 0, 512, 2056, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 41120, 16448, 0, 0, 0, 0, 2570, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 32896, 0, 0, 0, 0, 0, 2048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 192, 0, 0, 32, 0, 0, 0, 0, 0, 49164, 0, 0, 12290, 0, 0, 0, 0, 0, 3072, 0, 0, 512, 0, 0, 0, 0],
   [0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 32776, 0, 8192, 0, 0, 0, 0, 0, 0, 2048, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 128, 0, 0, 32, 0, 0, 8, 0, 0, 32770, 16384, 0, 8192, 0, 0, 2048, 0, 0, 512, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32768, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2576958532, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2290614272, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134742016, 1028, 0, 2155872256, 16448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134742016, 0, 0, 2155872256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8912964, 0, 0, 1048576, 0, 0, 0, 0, 0, 2281718784, 0, 0, 268435456, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8912896, 0, 0, 0, 0, 0, 0, 0, 0, 2281701376, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 524288, 0, 0, 8388608, 64, 0, 0, 0, 0, 134217728, 0, 0, 2147483648, 16384, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 0, 0, 0, 0],
   [0, 0, 0, 0, 2425372736, 0, 0, 0, 0, 0, 0, 0, 0, 151520260, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 2155872256, 0, 0, 0, 0, 0, 0, 0, 0, 134742016, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 2155872256, 16448, 0, 0, 0, 0, 134742016, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 2155872256, 0, 0, 0, 0, 0, 134217728, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 8388672, 0, 0, 0, 0, 0, 0, 0, 0, 2148024324, 0, 0, 268435456, 0, 0, 0, 0, 0, 134218752, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 8388608, 0, 0, 0, 0, 0, 0, 0, 0, 2148007936, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 8388608, 0, 0, 0, 0, 0, 524288, 0, 0, 2147483648, 16384, 0, 0, 0, 0, 134217728, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 215242286051376, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2207613198368, 141287244169216, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2207613190144, 0, 0, 141287244177440, 70643622084608, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 141287244169216, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 824633720832, 0, 0, 8589934640, 0, 0, 0, 0, 0, 211106232532992, 0, 0, 2199023267840, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 32, 0, 0, 0, 0, 0, 0, 140737488355328, 0, 8192, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 558345748480, 274877906944, 0, 32, 0, 0, 0, 0, 0, 142936511610880, 70368744177664, 0, 8192, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 0, 0, 0, 0, 0, 0, 0, 140737488355328, 0, 0, 0, 0],
   [0, 0, 0, 0, 211930866266160, 0, 0, 0, 0, 0, 0, 0, 0, 3307124817920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 8224, 141287244169216, 0, 0, 0, 0, 0, 0, 0, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 141287244177440, 70643622084608, 0, 0, 0, 0, 2207613190144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 141287244169216, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 824633720832, 0, 0, 32, 0, 0, 0, 0, 0, 211106232532992, 0, 0, 8589946880, 0, 0, 0, 0, 0, 0, 0, 0, 2199023255552, 0, 0, 0, 0],
   [0, 0, 549755813888, 0, 0, 0, 0, 0, 0, 0, 0, 140737488355328, 0, 8192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 549755813888, 0, 0, 32, 0, 0, 0, 0, 0, 140746078289920, 70368744177664, 0, 8192, 0, 0, 0, 0, 0, 2199023255552, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140737488355328, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9331810546779947008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9259400833873739776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9259400833873739776, 70643622084608, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9259400833873739776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36029071896870912, 0, 0, 1048576, 0, 0, 0, 0, 0, 9223442405598953472, 0, 0, 268435456, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36028797018963968, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36028797018963968, 274877906944, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 70368744177664, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36028797018963968, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 0, 0, 0],
   [0, 0, 0, 0, 9259471477765308416, 0, 0, 0, 0, 0, 0, 0, 0, 72057594037927936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 9259400833873739776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 9259400833873739776, 70643622084608, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 9259400833873739776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 36029071896870912, 0, 0, 0, 0, 0, 0, 0, 0, 9223442405598953472, 0, 0, 268435456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 36028797018963968, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 36028797018963968, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 70368744177664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1133644657049820494565120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 151152620939976065942016, 604610483759904263768064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 184467440737095518720, 73786976294838207488, 0, 755578637259143234191360, 302231454903657293676544, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 147573952589676414976, 0, 0, 604462909807314587353088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 221360928884514619392, 0, 0, 36893488147419103232, 0, 0, 0, 0, 0, 906694364710971881032704, 0, 0, 226673591177742970257920, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 147573952589676412928, 0, 0, 0, 0, 0, 0, 0, 0, 604462909807314587355136, 0, 151115727451828646838272, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 147573952589676412928, 0, 0, 36893488147419103232, 0, 0, 0, 0, 0, 2048, 0, 0, 604462909807314587353600, 302231454903657293676544, 0, 151115727451828646838272, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 604462909807314587353088, 0, 0, 0, 0],
   [0, 0, 0, 0, 1133367955888714851287040, 0, 0, 0, 0, 0, 0, 0, 0, 258254417031933726464, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 151115727451828646838272, 604462909807314587353088, 0, 0, 0, 0, 0, 0, 0, 512, 147573952589676414976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 755578637259143234191360, 302231454903657293676544, 0, 0, 0, 0, 184467440737095518720, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 604462909807314587353088, 0, 0, 0, 0, 0, 2048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 906915725639856395649024, 0, 0, 226710484665890389360640, 0, 0, 0, 0, 0, 3072, 0, 0, 512, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 604610483759904263766016, 0, 151115727451828646838272, 0, 0, 0, 0, 0, 0, 2048, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 147573952589676412928, 0, 0, 604499803295462006456320, 302231454903657293676544, 0, 151115727451828646838272, 0, 0, 2048, 0, 0, 512, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 604462909807314587353088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44577024051892101511223706624, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39623752663689085830303842304, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9671406556917033531867136, 73786976294838207488, 0, 39614081257132168796771975168, 302231454903657293676544, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9671406556917033531867136, 0, 0, 39614081257132168796771975168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9671480343893328235855872, 0, 0, 0, 0, 0, 0, 0, 0, 39614383488587072454199870464, 0, 0, 4951760157141521099596496896, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9671406556917033397649408, 0, 0, 0, 0, 0, 0, 0, 0, 39614081257132168796906192896, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 9671406556917033397649408, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 39614081257132168796771975168, 302231454903657293676544, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39614081257132168796771975168, 0, 0, 0, 0],
   [0, 0, 0, 0, 44566143645728593553662148608, 0, 0, 0, 0, 0, 0, 0, 0, 9671480343893328386851840, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 39614081257132168796771975168, 0, 0, 0, 0, 0, 0, 0, 0, 9671406556917033531867136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 39614081257132168796771975168, 302231454903657293676544, 0, 0, 0, 0, 9671406556917033531867136, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 39614081257132168796771975168, 0, 0, 0, 0, 0, 134217728, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39624054968930965782301507584, 0, 0, 4951760157141521099596496896, 0, 0, 0, 0, 0, 134218752, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39623752663689085830169624576, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 9671406556917033397649408, 0, 0, 39614081257132168796771975168, 302231454903657293676544, 0, 0, 0, 0, 134217728, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39614081257132168796771975168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3894460328615337105591694383906816, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 158456476144256129214757994496, 2596148429267413814265248164610048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 158456325028528677386111156224, 0, 0, 2596148429418529541717076811448320, 1298074214633706907132624082305024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2596148429267413814265248164610048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 158456325028528675187087900672, 0, 0, 0, 0, 0, 3894222643901120721397872246915072, 0, 0, 226673591179941993512960, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2596148429267413814265248164610048, 0, 151115727451828646838272, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 158456325028528675187087900672, 0, 0, 0, 0, 0, 0, 0, 0, 2596148429267413814267447187865600, 1298074214633706907132624082305024, 0, 151115727451828646838272, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2596148429267413814265248164610048, 0, 0, 0, 0],
   [0, 0, 0, 0, 3894222644127794312575615217172480, 0, 0, 0, 0, 0, 0, 0, 0, 158456325028528678485622784000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 151115727451828646838272, 2596148429267413814265248164610048, 0, 0, 0, 0, 0, 0, 0, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 2596148429418529541717076811448320, 1298074214633706907132624082305024, 0, 0, 0, 0, 158456325028528677386111156224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 2596148429267413814265248164610048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3894222643901120721397872246915072, 0, 0, 158456551702119852930058158080, 0, 0, 0, 0, 0, 0, 0, 0, 2199023255552, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2596148429267413814265248164610048, 0, 151115727451828646838272, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2596306885592442342940435252510720, 1298074214633706907132624082305024, 0, 151115727451828646838272, 0, 0, 0, 0, 0, 2199023255552, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2596148429267413814265248164610048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170147673836494160423436545529930055680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170141183460469231731687303715884105728, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170141183460469231731687303715884105728, 1298074214633706907132624082305024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170141183460469231731687303715884105728, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170142481534683865438594436339966410752, 0, 0, 4951760157141521099596496896, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170141183460469231731687303715884105728, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170141183460469231731687303715884105728, 1298074214633706907132624082305024, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170141183460469231731687303715884105728, 0, 0, 0, 0],
   [0, 0, 0, 0, 170142481539635625595735957439562907648, 0, 0, 0, 0, 0, 0, 0, 0, 72057594037927936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 170141183460469231731687303715884105728, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 170141183460469231731687303715884105728, 1298074214633706907132624082305024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 170141183460469231731687303715884105728, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170142481534683865438594436339966410752, 0, 0, 4951760157141521099596496896, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170141183460469231731687303715884105728, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170141183460469231731687303715884105728, 1298074214633706907132624082305024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170141183460469231731687303715884105728, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def img (t c : ℕ) : ℕ := (imgT.getD t []).getD c 0

theorem img_ok_0000 : ∀ b0 b1 b2 : Fin 3, ∀ c0 c1 c2 c3 : Fin 2, ∀ g0 g1 g2 h0 h1 h2 : Bool,
    Trans (![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)], ![g0, g1, g2]) ![b0, b1, b2] (![c0, c1, c2, c3], ![h0, h1, h2]) ↔ (img (enc (![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)], ![g0, g1, g2])) (encB ![b0, b1, b2])).testBit (enc (![c0, c1, c2, c3], ![h0, h1, h2])) = true := by
  decide +kernel

theorem img_ok_0001 : ∀ b0 b1 b2 : Fin 3, ∀ c0 c1 c2 c3 : Fin 2, ∀ g0 g1 g2 h0 h1 h2 : Bool,
    Trans (![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)], ![g0, g1, g2]) ![b0, b1, b2] (![c0, c1, c2, c3], ![h0, h1, h2]) ↔ (img (enc (![(0 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)], ![g0, g1, g2])) (encB ![b0, b1, b2])).testBit (enc (![c0, c1, c2, c3], ![h0, h1, h2])) = true := by
  decide +kernel

theorem img_ok_0010 : ∀ b0 b1 b2 : Fin 3, ∀ c0 c1 c2 c3 : Fin 2, ∀ g0 g1 g2 h0 h1 h2 : Bool,
    Trans (![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)], ![g0, g1, g2]) ![b0, b1, b2] (![c0, c1, c2, c3], ![h0, h1, h2]) ↔ (img (enc (![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)], ![g0, g1, g2])) (encB ![b0, b1, b2])).testBit (enc (![c0, c1, c2, c3], ![h0, h1, h2])) = true := by
  decide +kernel

theorem img_ok_0011 : ∀ b0 b1 b2 : Fin 3, ∀ c0 c1 c2 c3 : Fin 2, ∀ g0 g1 g2 h0 h1 h2 : Bool,
    Trans (![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)], ![g0, g1, g2]) ![b0, b1, b2] (![c0, c1, c2, c3], ![h0, h1, h2]) ↔ (img (enc (![(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)], ![g0, g1, g2])) (encB ![b0, b1, b2])).testBit (enc (![c0, c1, c2, c3], ![h0, h1, h2])) = true := by
  decide +kernel

theorem img_ok_0100 : ∀ b0 b1 b2 : Fin 3, ∀ c0 c1 c2 c3 : Fin 2, ∀ g0 g1 g2 h0 h1 h2 : Bool,
    Trans (![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)], ![g0, g1, g2]) ![b0, b1, b2] (![c0, c1, c2, c3], ![h0, h1, h2]) ↔ (img (enc (![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)], ![g0, g1, g2])) (encB ![b0, b1, b2])).testBit (enc (![c0, c1, c2, c3], ![h0, h1, h2])) = true := by
  decide +kernel

theorem img_ok_0101 : ∀ b0 b1 b2 : Fin 3, ∀ c0 c1 c2 c3 : Fin 2, ∀ g0 g1 g2 h0 h1 h2 : Bool,
    Trans (![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)], ![g0, g1, g2]) ![b0, b1, b2] (![c0, c1, c2, c3], ![h0, h1, h2]) ↔ (img (enc (![(0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)], ![g0, g1, g2])) (encB ![b0, b1, b2])).testBit (enc (![c0, c1, c2, c3], ![h0, h1, h2])) = true := by
  decide +kernel

theorem img_ok_0110 : ∀ b0 b1 b2 : Fin 3, ∀ c0 c1 c2 c3 : Fin 2, ∀ g0 g1 g2 h0 h1 h2 : Bool,
    Trans (![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)], ![g0, g1, g2]) ![b0, b1, b2] (![c0, c1, c2, c3], ![h0, h1, h2]) ↔ (img (enc (![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)], ![g0, g1, g2])) (encB ![b0, b1, b2])).testBit (enc (![c0, c1, c2, c3], ![h0, h1, h2])) = true := by
  decide +kernel

theorem img_ok_0111 : ∀ b0 b1 b2 : Fin 3, ∀ c0 c1 c2 c3 : Fin 2, ∀ g0 g1 g2 h0 h1 h2 : Bool,
    Trans (![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)], ![g0, g1, g2]) ![b0, b1, b2] (![c0, c1, c2, c3], ![h0, h1, h2]) ↔ (img (enc (![(0 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)], ![g0, g1, g2])) (encB ![b0, b1, b2])).testBit (enc (![c0, c1, c2, c3], ![h0, h1, h2])) = true := by
  decide +kernel

theorem img_ok_1000 : ∀ b0 b1 b2 : Fin 3, ∀ c0 c1 c2 c3 : Fin 2, ∀ g0 g1 g2 h0 h1 h2 : Bool,
    Trans (![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)], ![g0, g1, g2]) ![b0, b1, b2] (![c0, c1, c2, c3], ![h0, h1, h2]) ↔ (img (enc (![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (0 : Fin 2)], ![g0, g1, g2])) (encB ![b0, b1, b2])).testBit (enc (![c0, c1, c2, c3], ![h0, h1, h2])) = true := by
  decide +kernel

theorem img_ok_1001 : ∀ b0 b1 b2 : Fin 3, ∀ c0 c1 c2 c3 : Fin 2, ∀ g0 g1 g2 h0 h1 h2 : Bool,
    Trans (![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)], ![g0, g1, g2]) ![b0, b1, b2] (![c0, c1, c2, c3], ![h0, h1, h2]) ↔ (img (enc (![(1 : Fin 2), (0 : Fin 2), (0 : Fin 2), (1 : Fin 2)], ![g0, g1, g2])) (encB ![b0, b1, b2])).testBit (enc (![c0, c1, c2, c3], ![h0, h1, h2])) = true := by
  decide +kernel

theorem img_ok_1010 : ∀ b0 b1 b2 : Fin 3, ∀ c0 c1 c2 c3 : Fin 2, ∀ g0 g1 g2 h0 h1 h2 : Bool,
    Trans (![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)], ![g0, g1, g2]) ![b0, b1, b2] (![c0, c1, c2, c3], ![h0, h1, h2]) ↔ (img (enc (![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 2)], ![g0, g1, g2])) (encB ![b0, b1, b2])).testBit (enc (![c0, c1, c2, c3], ![h0, h1, h2])) = true := by
  decide +kernel

theorem img_ok_1011 : ∀ b0 b1 b2 : Fin 3, ∀ c0 c1 c2 c3 : Fin 2, ∀ g0 g1 g2 h0 h1 h2 : Bool,
    Trans (![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)], ![g0, g1, g2]) ![b0, b1, b2] (![c0, c1, c2, c3], ![h0, h1, h2]) ↔ (img (enc (![(1 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)], ![g0, g1, g2])) (encB ![b0, b1, b2])).testBit (enc (![c0, c1, c2, c3], ![h0, h1, h2])) = true := by
  decide +kernel

theorem img_ok_1100 : ∀ b0 b1 b2 : Fin 3, ∀ c0 c1 c2 c3 : Fin 2, ∀ g0 g1 g2 h0 h1 h2 : Bool,
    Trans (![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)], ![g0, g1, g2]) ![b0, b1, b2] (![c0, c1, c2, c3], ![h0, h1, h2]) ↔ (img (enc (![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (0 : Fin 2)], ![g0, g1, g2])) (encB ![b0, b1, b2])).testBit (enc (![c0, c1, c2, c3], ![h0, h1, h2])) = true := by
  decide +kernel

theorem img_ok_1101 : ∀ b0 b1 b2 : Fin 3, ∀ c0 c1 c2 c3 : Fin 2, ∀ g0 g1 g2 h0 h1 h2 : Bool,
    Trans (![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)], ![g0, g1, g2]) ![b0, b1, b2] (![c0, c1, c2, c3], ![h0, h1, h2]) ↔ (img (enc (![(1 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2)], ![g0, g1, g2])) (encB ![b0, b1, b2])).testBit (enc (![c0, c1, c2, c3], ![h0, h1, h2])) = true := by
  decide +kernel

theorem img_ok_1110 : ∀ b0 b1 b2 : Fin 3, ∀ c0 c1 c2 c3 : Fin 2, ∀ g0 g1 g2 h0 h1 h2 : Bool,
    Trans (![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)], ![g0, g1, g2]) ![b0, b1, b2] (![c0, c1, c2, c3], ![h0, h1, h2]) ↔ (img (enc (![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (0 : Fin 2)], ![g0, g1, g2])) (encB ![b0, b1, b2])).testBit (enc (![c0, c1, c2, c3], ![h0, h1, h2])) = true := by
  decide +kernel

theorem img_ok_1111 : ∀ b0 b1 b2 : Fin 3, ∀ c0 c1 c2 c3 : Fin 2, ∀ g0 g1 g2 h0 h1 h2 : Bool,
    Trans (![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)], ![g0, g1, g2]) ![b0, b1, b2] (![c0, c1, c2, c3], ![h0, h1, h2]) ↔ (img (enc (![(1 : Fin 2), (1 : Fin 2), (1 : Fin 2), (1 : Fin 2)], ![g0, g1, g2])) (encB ![b0, b1, b2])).testBit (enc (![c0, c1, c2, c3], ![h0, h1, h2])) = true := by
  decide +kernel

theorem img_ok' : ∀ a0 a1 a2 a3 : Fin 2, ∀ b0 b1 b2 : Fin 3, ∀ c0 c1 c2 c3 : Fin 2, ∀ g0 g1 g2 h0 h1 h2 : Bool,
    Trans (![a0, a1, a2, a3], ![g0, g1, g2]) ![b0, b1, b2] (![c0, c1, c2, c3], ![h0, h1, h2]) ↔ (img (enc (![a0, a1, a2, a3], ![g0, g1, g2])) (encB ![b0, b1, b2])).testBit (enc (![c0, c1, c2, c3], ![h0, h1, h2])) = true := by
  intro a0 a1 a2 a3 b0 b1 b2 c0 c1 c2 c3 g0 g1 g2 h0 h1 h2
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases a3
  · exact img_ok_0000 b0 b1 b2 c0 c1 c2 c3 g0 g1 g2 h0 h1 h2
  · exact img_ok_0001 b0 b1 b2 c0 c1 c2 c3 g0 g1 g2 h0 h1 h2
  · exact img_ok_0010 b0 b1 b2 c0 c1 c2 c3 g0 g1 g2 h0 h1 h2
  · exact img_ok_0011 b0 b1 b2 c0 c1 c2 c3 g0 g1 g2 h0 h1 h2
  · exact img_ok_0100 b0 b1 b2 c0 c1 c2 c3 g0 g1 g2 h0 h1 h2
  · exact img_ok_0101 b0 b1 b2 c0 c1 c2 c3 g0 g1 g2 h0 h1 h2
  · exact img_ok_0110 b0 b1 b2 c0 c1 c2 c3 g0 g1 g2 h0 h1 h2
  · exact img_ok_0111 b0 b1 b2 c0 c1 c2 c3 g0 g1 g2 h0 h1 h2
  · exact img_ok_1000 b0 b1 b2 c0 c1 c2 c3 g0 g1 g2 h0 h1 h2
  · exact img_ok_1001 b0 b1 b2 c0 c1 c2 c3 g0 g1 g2 h0 h1 h2
  · exact img_ok_1010 b0 b1 b2 c0 c1 c2 c3 g0 g1 g2 h0 h1 h2
  · exact img_ok_1011 b0 b1 b2 c0 c1 c2 c3 g0 g1 g2 h0 h1 h2
  · exact img_ok_1100 b0 b1 b2 c0 c1 c2 c3 g0 g1 g2 h0 h1 h2
  · exact img_ok_1101 b0 b1 b2 c0 c1 c2 c3 g0 g1 g2 h0 h1 h2
  · exact img_ok_1110 b0 b1 b2 c0 c1 c2 c3 g0 g1 g2 h0 h1 h2
  · exact img_ok_1111 b0 b1 b2 c0 c1 c2 c3 g0 g1 g2 h0 h1 h2

theorem img_ok (q : St) (b : Ltr) (q' : St) :
    Trans q b q' ↔ (img (enc q) (encB b)).testBit (enc q') = true := by
  have h := img_ok' (q.1 0) (q.1 1) (q.1 2) (q.1 3) (b 0) (b 1) (b 2) (q'.1 0) (q'.1 1) (q'.1 2) (q'.1 3) (q.2 0) (q.2 1) (q.2 2) (q'.2 0) (q'.2 1) (q'.2 2)
  rwa [← st_eta q, ← st_eta q', ← ltr_eta b] at h

/-- The image mask of the set with mask M under the letter with code c. -/
def dm (M c : ℕ) : ℕ :=
  (List.range 128).foldr (fun t acc => if M.testBit t = true then img t c ||| acc else acc) 0

theorem testBit_fold (l : List ℕ) (M c u : ℕ) :
    (l.foldr (fun t acc => if M.testBit t = true then img t c ||| acc else acc) 0).testBit u = true ↔
      ∃ t ∈ l, M.testBit t = true ∧ (img t c).testBit u = true := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.foldr_cons]
    split_ifs with h
    · rw [Nat.testBit_lor, Bool.or_eq_true, ih]
      simp only [List.mem_cons]
      constructor
      · rintro (h1 | ⟨t', ht', h2⟩)
        · exact ⟨t, Or.inl rfl, h, h1⟩
        · exact ⟨t', Or.inr ht', h2⟩
      · rintro ⟨t', (rfl | ht'), h2, h3⟩
        · exact Or.inl h3
        · exact Or.inr ⟨t', ht', h2, h3⟩
    · rw [ih]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨t', ht', h2⟩; exact ⟨t', Or.inr ht', h2⟩
      · rintro ⟨t', (rfl | ht'), h2, h3⟩
        · exact absurd h2 h
        · exact ⟨t', ht', h2, h3⟩

/-- The reachable sets of states, as masks of state codes. -/
def masks : List ℕ :=
  [170147673836494160423436545529930055680, 0, 2596306885592442342940435252510720, 2199023255552, 151115727451828646838272, 39624054968930965782301507584, 134218752, 9259471477765308416, 2596306885743558070394462922604544, 2596148429267413814265248164610048, 8224, 141287244169216, 604610483759904263766016, 2048, 147573952589676412928, 604647377248051682871808, 512, 755578637259143234191360, 39624054968930965782435726336, 39614383488587072454065651712, 2570, 41120, 2155888704, 549755813888, 141295834103808, 142936511610880, 32, 8192, 8388672, 2156412996, 2281718784, 9223442405867388928, 128, 32904, 34816, 140737488355328, 604610483759904263768064, 604462909807314587353088, 32896, 147573952589676414976, 755763104699880329710080, 604610483759904263768072, 2056, 604647377248051682871818, 604499803295462006456320, 10794, 34952, 40960, 8, 32898, 33280, 2147500032, 143494857367584, 136, 32776, 130, 35466, 2290631748, 35338, 140746078289920, 2148024324, 32768, 604462909807314587385984, 755763104699880329718314, 604610483759904263800968, 755615530747290653295104, 41634, 32770, 140737488363520, 2184, 34824, 8866, 43690, 43562, 142945101553696, 2282243076, 604610483759904263798920, 41506]

/-- The transition table of the reachable sets. -/
def sgT : List (List ℕ) :=
  [[1, 1, 1, 1, 7, 1, 1, 1, 1, 1, 5, 1, 2, 0, 1, 4, 1, 1, 1, 6, 1, 3, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 8, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 10, 11, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 12, 1, 4, 1, 1, 1, 1, 1, 1, 13, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 14, 1, 1, 15, 18, 1, 17, 19, 1, 13, 1, 1, 16, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 21, 22, 1, 1, 1, 1, 20, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 28, 1, 23, 1, 1, 26, 1, 1, 1, 29, 1, 24, 7, 1, 10, 1, 1, 1, 30, 1, 25, 31, 1, 27, 1, 1], [1, 1, 1, 1, 10, 11, 1, 1, 1, 1, 1, 12, 1, 8, 9, 1, 1, 1, 1, 1, 13, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 32, 1, 1, 1, 1, 1, 1, 1, 1, 33, 1, 10, 1, 1, 1, 1, 1, 1, 34, 1, 27, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 11, 1, 1, 1, 1, 1, 1, 1, 1, 35, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 36, 1, 1, 37, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 38, 1, 1, 1, 1, 1, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 39, 1, 1, 37, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 10, 38, 1, 38, 1, 1, 1, 1, 1, 40, 41, 1, 37, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 10, 38, 1, 1, 1, 1, 1, 1, 1, 16, 42, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 12, 1, 17, 1, 1, 1, 1, 1, 1, 13, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 21, 22, 1, 14, 1, 1, 43, 18, 1, 17, 19, 1, 13, 1, 1, 16, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 14, 1, 1, 44, 19, 1, 4, 1, 1, 13, 1, 1, 16, 1, 1, 1, 1, 1], [1, 1, 1, 1, 10, 38, 1, 38, 1, 1, 1, 1, 1, 45, 46, 1, 38, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 32, 1, 1, 1, 1, 1, 1, 1, 1, 33, 1, 21, 1, 1, 1, 1, 1, 1, 34, 1, 47, 1, 1, 1, 1], [1, 1, 1, 32, 1, 1, 26, 1, 1, 48, 1, 1, 49, 22, 1, 10, 1, 1, 13, 1, 1, 50, 51, 1, 27, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 23, 1, 1, 1, 1, 1, 1, 1, 1, 35, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 52, 11, 1, 1, 1, 1, 1, 1, 1, 35, 1, 1, 1, 1], [1, 1, 1, 1, 10, 11, 1, 1, 1, 1, 1, 1, 1, 25, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 53, 1, 26, 1, 1, 1, 1, 1, 1, 34, 1, 27, 1, 1, 1, 1], [1, 1, 32, 1, 1, 1, 1, 1, 1, 1, 1, 54, 1, 27, 1, 1, 1, 1, 1, 1, 13, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 48, 1, 1, 55, 28, 1, 26, 1, 1, 13, 1, 1, 50, 51, 1, 27, 1, 1], [1, 1, 1, 32, 1, 1, 26, 1, 1, 48, 1, 1, 56, 57, 1, 21, 22, 1, 13, 1, 1, 50, 51, 1, 27, 1, 1], [1, 1, 1, 32, 1, 1, 21, 22, 1, 48, 1, 1, 58, 30, 1, 27, 1, 1, 13, 1, 1, 16, 1, 1, 1, 1, 1], [1, 28, 1, 23, 1, 1, 26, 1, 1, 1, 60, 1, 59, 31, 1, 27, 1, 1, 1, 6, 1, 3, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 32, 1, 1, 1, 1, 1, 1, 1, 1, 61, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 46, 1, 1, 38, 1, 1, 1, 1, 1, 61, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 38, 1, 1, 1, 1, 1, 34, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 35, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 38, 1, 1, 1, 1, 1, 36, 1, 1, 37, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 37, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 38, 1, 1, 1, 1, 1, 1, 1, 1, 61, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 38, 1, 1, 1, 1, 1, 39, 1, 1, 37, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 10, 38, 1, 38, 1, 1, 1, 12, 1, 40, 41, 1, 37, 1, 1, 1, 13, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 38, 1, 1, 1, 1, 1, 41, 1, 1, 62, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 38, 1, 1, 1, 1, 1, 42, 1, 1, 38, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 10, 38, 1, 38, 1, 1, 1, 1, 1, 63, 64, 1, 62, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 65, 36, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 32, 1, 10, 38, 1, 38, 1, 1, 1, 33, 1, 45, 46, 1, 38, 1, 1, 1, 34, 1, 27, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 38, 1, 1, 1, 1, 1, 46, 1, 1, 38, 1, 1, 1, 1, 1, 61, 1, 1, 1, 1], [1, 1, 32, 1, 1, 1, 1, 1, 1, 1, 1, 54, 1, 47, 1, 1, 1, 1, 1, 1, 13, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 42, 1, 1, 38, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 66, 46, 1, 1, 1, 1, 1, 1, 1, 61, 1, 1, 1, 1], [1, 1, 1, 1, 10, 38, 1, 1, 1, 1, 1, 1, 1, 50, 42, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 32, 1, 1, 26, 1, 1, 48, 1, 1, 67, 51, 1, 27, 1, 1, 13, 1, 1, 16, 1, 1, 1, 1, 1], [1, 1, 32, 1, 10, 11, 1, 1, 1, 1, 1, 33, 1, 52, 11, 1, 1, 1, 1, 1, 34, 1, 68, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 69, 1, 1, 38, 1, 1, 1, 1, 1, 61, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 70, 1, 1, 38, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 71, 46, 1, 1, 1, 1, 1, 1, 1, 61, 1, 1, 1, 1], [1, 1, 1, 1, 10, 38, 1, 38, 1, 1, 1, 1, 1, 72, 46, 1, 38, 1, 1, 1, 1, 1, 61, 1, 1, 1, 1], [1, 1, 1, 32, 1, 1, 21, 22, 1, 48, 1, 1, 56, 57, 1, 21, 22, 1, 13, 1, 1, 50, 51, 1, 27, 1, 1], [1, 1, 1, 1, 10, 38, 1, 38, 1, 1, 1, 1, 1, 73, 46, 1, 38, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 74, 11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 32, 1, 1, 26, 1, 1, 48, 1, 1, 58, 75, 1, 21, 22, 1, 13, 1, 1, 16, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 61, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 62, 1, 1, 1, 1, 1, 1, 1, 1, 61, 1, 1, 1, 1], [1, 1, 32, 1, 10, 38, 1, 38, 1, 1, 1, 76, 1, 63, 64, 1, 62, 1, 1, 1, 34, 1, 27, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 38, 1, 1, 1, 1, 1, 64, 1, 1, 62, 1, 1, 1, 1, 1, 61, 1, 1, 1, 1], [1, 1, 1, 1, 10, 38, 1, 1, 1, 1, 1, 12, 1, 65, 41, 1, 1, 1, 1, 1, 13, 1, 1, 1, 1, 1, 1], [1, 1, 32, 1, 10, 38, 1, 1, 1, 1, 1, 33, 1, 66, 46, 1, 1, 1, 1, 1, 34, 1, 47, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 77, 46, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 32, 1, 1, 1, 1, 1, 1, 1, 1, 54, 1, 68, 1, 1, 1, 1, 1, 1, 13, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 38, 1, 1, 1, 1, 1, 69, 1, 1, 38, 1, 1, 1, 1, 1, 61, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 38, 1, 1, 1, 1, 1, 70, 1, 1, 38, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 32, 1, 10, 38, 1, 1, 1, 1, 1, 33, 1, 71, 46, 1, 1, 1, 1, 1, 34, 1, 47, 1, 1, 1, 1], [1, 1, 32, 1, 10, 38, 1, 38, 1, 1, 1, 33, 1, 72, 46, 1, 38, 1, 1, 1, 34, 1, 47, 1, 1, 1, 1], [1, 1, 32, 1, 10, 38, 1, 38, 1, 1, 1, 33, 1, 73, 46, 1, 38, 1, 1, 1, 34, 1, 27, 1, 1, 1, 1], [1, 1, 32, 1, 10, 11, 1, 1, 1, 1, 1, 33, 1, 74, 11, 1, 1, 1, 1, 1, 34, 1, 27, 1, 1, 1, 1], [1, 1, 1, 32, 1, 1, 21, 22, 1, 48, 1, 1, 58, 75, 1, 21, 22, 1, 13, 1, 1, 16, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 64, 1, 1, 62, 1, 1, 1, 1, 1, 61, 1, 1, 1, 1], [1, 1, 32, 1, 10, 38, 1, 1, 1, 1, 1, 33, 1, 77, 46, 1, 1, 1, 1, 1, 34, 1, 27, 1, 1, 1, 1]]

def M (i : ℕ) : ℕ := masks.getD i 0

def sg (i c : ℕ) : ℕ := (sgT.getD i []).getD c 0

theorem check_sg : ∀ i, i < 78 → ∀ c, c < 27 → sg i c < 78 := by decide +kernel

theorem check_dm : ∀ i, i < 78 → ∀ c, c < 27 → dm (M i) c = M (sg i c) := by decide +kernel

/-- The set of states with mask number i. -/
def S (i : ℕ) (q : St) : Prop := (M i).testBit (enc q) = true

theorem delta_eq (i : ℕ) (hi : i < 78) (b : Ltr) :
    (fun q' => ∃ q, S i q ∧ Trans q b q') = S (sg i (encB b)) := by
  funext q'
  apply propext
  unfold S
  rw [← check_dm i hi (encB b) (encB_lt b), dm, testBit_fold]
  constructor
  · rintro ⟨q, hq, ht⟩
    exact ⟨enc q, List.mem_range.2 (enc_lt q), hq, (img_ok q b q').1 ht⟩
  · rintro ⟨t, ht, hM, hI⟩
    have e := enc_dec t (List.mem_range.1 ht)
    refine ⟨dec t, ?_, (img_ok _ _ _).2 ?_⟩
    · rwa [e]
    · rwa [e]

/-- W at the reachable set number i. -/
noncomputable def cnt (m i : ℕ) : ℕ := W m (S i)

theorem cnt_succ (m i : ℕ) (hi : i < 78) : cnt (m + 1) i = ∑ b : Ltr, cnt m (sg i (encB b)) := by
  unfold cnt
  rw [W_succ]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [delta_eq i hi b]

theorem sum_ltr (f : Ltr → ℕ) : ∑ b : Ltr, f b = ∑ b0 : Fin 3, ∑ b1 : Fin 3, ∑ b2 : Fin 3, f ![b0, b1, b2] := by
  rw [← (Fin.consEquiv fun _ => Fin 3).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b0 _ => ?_)
  rw [← (Fin.consEquiv fun _ => Fin 3).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b1 _ => ?_)
  rw [← (Fin.consEquiv fun _ => Fin 3).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b2 _ => ?_)
  rw [Fintype.sum_unique]
  congr 1 <;> funext j <;> fin_cases j <;> rfl

/-- The tables of cnt at the first levels. -/
def tb : List (List ℕ) :=
  [[1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [7, 0, 2, 3, 3, 7, 4, 11, 6, 1, 5, 2, 2, 2, 2, 6, 4, 3, 9, 6, 6, 5, 10, 2, 3, 3, 4, 4, 8, 11, 9, 9, 2, 3, 2, 1, 3, 1, 2, 3, 8, 3, 3, 6, 2, 10, 4, 4, 2, 3, 4, 8, 8, 3, 2, 3, 7, 12, 6, 2, 9, 1, 2, 10, 4, 6, 8, 2, 4, 4, 3, 8, 10, 10, 8, 10, 3, 8],
   [37, 0, 7, 10, 7, 32, 25, 69, 18, 1, 16, 3, 4, 4, 4, 21, 14, 7, 47, 19, 25, 16, 44, 3, 11, 10, 13, 10, 35, 60, 44, 45, 3, 7, 4, 1, 6, 1, 3, 6, 25, 7, 7, 25, 9, 36, 9, 10, 5, 13, 14, 28, 28, 7, 5, 13, 26, 71, 25, 10, 45, 1, 3, 36, 9, 20, 30, 12, 10, 9, 7, 30, 36, 36, 28, 56, 7, 30],
   [187, 0, 19, 29, 15, 116, 110, 316, 46, 1, 40, 4, 7, 7, 7, 55, 40, 15, 180, 57, 70, 40, 150, 4, 32, 29, 34, 22, 122, 234, 165, 196, 4, 13, 7, 1, 10, 1, 4, 10, 63, 13, 13, 70, 26, 94, 16, 22, 10, 40, 40, 89, 74, 13, 10, 40, 71, 281, 70, 31, 180, 1, 4, 94, 16, 54, 82, 39, 22, 16, 13, 82, 94, 94, 74, 227, 13, 82],
   [792, 0, 47, 73, 29, 361, 370, 1194, 105, 1, 86, 5, 11, 11, 11, 125, 97, 29, 566, 152, 162, 86, 436, 5, 79, 73, 76, 43, 364, 748, 508, 728, 5, 21, 11, 1, 15, 1, 5, 15, 139, 21, 21, 162, 64, 208, 25, 43, 17, 99, 97, 245, 168, 21, 17, 99, 163, 904, 162, 78, 582, 1, 5, 208, 25, 125, 188, 98, 43, 25, 21, 188, 208, 208, 168, 738, 21, 188],
   [2866, 0, 106, 164, 51, 991, 1054, 3904, 219, 1, 166, 6, 16, 16, 16, 257, 209, 51, 1550, 364, 334, 166, 1115, 6, 174, 164, 151, 76, 952, 2083, 1365, 2319, 6, 31, 16, 1, 21, 1, 6, 21, 279, 31, 31, 334, 140, 414, 36, 76, 26, 214, 209, 592, 344, 31, 26, 214, 335, 2529, 334, 173, 1628, 1, 6, 414, 36, 259, 384, 213, 76, 36, 31, 384, 414, 414, 344, 2074, 31, 384],
   [9136, 0, 220, 336, 83, 2463, 2669, 11360, 424, 1, 295, 7, 22, 22, 22, 489, 412, 83, 3821, 796, 634, 295, 2571, 7, 351, 336, 274, 124, 2236, 5221, 3313, 6523, 7, 43, 22, 1, 28, 1, 7, 28, 521, 43, 43, 634, 280, 763, 49, 124, 37, 421, 412, 1289, 651, 43, 37, 421, 635, 6351, 634, 350, 4097, 1, 7, 763, 49, 494, 721, 420, 124, 49, 43, 721, 763, 763, 651, 5227, 43, 721],
   [26267, 0, 425, 638, 127, 5645, 6169, 30040, 771, 1, 491, 8, 29, 29, 29, 874, 757, 127, 8656, 1615, 1128, 491, 5452, 8, 659, 638, 463, 190, 4815, 12017, 7415, 16616, 8, 57, 29, 1, 36, 1, 8, 36, 918, 57, 57, 1128, 522, 1324, 64, 190, 50, 771, 757, 2585, 1156, 57, 50, 771, 1129, 14609, 1128, 658, 9479, 1, 8, 1324, 64, 883, 1268, 770, 190, 64, 57, 1268, 1324, 1324, 1156, 12071, 57, 1268],
   [69311, 0, 772, 1137, 185, 12087, 13240, 73352, 1329, 1, 775, 9, 37, 37, 37, 1483, 1313, 185, 18284, 3079, 1903, 775, 10796, 9, 1165, 1137, 739, 277, 9660, 25763, 15520, 39036, 9, 73, 37, 1, 45, 1, 9, 45, 1541, 73, 73, 1903, 919, 2187, 81, 277, 65, 1333, 1313, 4852, 1947, 73, 65, 1333, 1904, 31243, 1903, 1164, 20449, 1, 9, 2187, 81, 1497, 2115, 1332, 277, 81, 73, 2115, 2187, 2187, 1947, 25929, 73, 2115],
   [170084, 0, 1330, 1921, 259, 24418, 26714, 167433, 2188, 1, 1171, 10, 46, 46, 46, 2408, 2170, 259, 36409, 5570, 3070, 1171, 20196, 10, 1957, 1921, 1126, 388, 18276, 52010, 30695, 85711, 10, 91, 46, 1, 55, 1, 10, 55, 2482, 91, 91, 3070, 1542, 3466, 100, 388, 82, 2197, 2170, 8624, 3136, 91, 82, 2197, 3071, 62842, 3070, 1956, 41566, 1, 10, 3466, 100, 2428, 3376, 2196, 388, 100, 91, 3376, 3466, 3466, 3136, 52398, 91, 3376],
   [392159, 0, 2189, 3102, 351, 46908, 51151, 360698, 3462, 1, 1706, 11, 56, 56, 56, 3765, 3442, 351, 68937, 9633, 4767, 1706, 36010, 11, 3147, 3102, 1651, 526, 32909, 99726, 57828, 177668, 11, 111, 56, 1, 66, 1, 11, 66, 3857, 111, 111, 4767, 2483, 5302, 121, 526, 101, 3477, 3442, 14642, 4862, 111, 101, 3477, 4768, 119967, 4767, 3146, 80269, 1, 11, 5302, 121, 3792, 5192, 3476, 526, 121, 111, 5192, 5302, 5302, 4862, 100510, 111, 5192],
   [856558, 0, 3463, 4819, 463, 86240, 93634, 738972, 5292, 1, 2410, 12, 67, 67, 67, 5697, 5270, 463, 124958, 16021, 7162, 2410, 61622, 12, 4874, 4819, 2344, 694, 56804, 182880, 104447, 350433, 12, 133, 67, 1, 78, 1, 12, 78, 5809, 133, 133, 7162, 3858, 7866, 144, 694, 122, 5314, 5270, 23905, 7294, 133, 122, 5314, 7163, 218945, 7162, 4873, 148254, 1, 12, 7866, 144, 5732, 7734, 5313, 694, 144, 133, 7734, 7866, 7866, 7294, 184319, 133, 7734],
   [1784149, 0, 5293, 7241, 597, 152543, 164828, 1448689, 7849, 1, 3316, 13, 79, 79, 79, 8377, 7825, 597, 218040, 25746, 10456, 3316, 101760, 13, 7307, 7241, 3238, 895, 94520, 322554, 181806, 661867, 13, 157, 79, 1, 91, 1, 13, 91, 8511, 157, 157, 10456, 5810, 11362, 169, 895, 145, 7879, 7825, 37727, 10634, 157, 145, 7879, 10457, 384242, 10456, 7306, 263328, 1, 13, 11362, 169, 8421, 11206, 7878, 895, 169, 157, 11206, 11362, 11362, 10634, 325016, 157, 11206],
   [3563340, 0, 7850, 10570, 755, 260743, 280360, 2731446, 11337, 1, 4460, 14, 92, 92, 92, 12011, 11311, 755, 367898, 40136, 14886, 4460, 162877, 14, 10648, 10570, 4369, 1132, 152308, 549697, 306295, 1203236, 14, 183, 92, 1, 105, 1, 14, 105, 12169, 183, 183, 14886, 8512, 16030, 196, 1132, 170, 11376, 11311, 57800, 15120, 183, 170, 11376, 14887, 651535, 14886, 10647, 451848, 1, 14, 16030, 196, 12065, 15848, 11375, 1132, 196, 183, 15848, 16030, 16030, 15120, 553686, 183, 15848],
   [6855064, 0, 11338, 15044, 939, 432295, 462583, 4974175, 15996, 1, 5881, 15, 106, 106, 106, 16841, 15968, 939, 602507, 60898, 20728, 5881, 253601, 15, 15135, 15044, 5776, 1408, 238558, 908647, 501237, 2114484, 15, 211, 106, 1, 120, 1, 15, 120, 17025, 211, 211, 20728, 12170, 22149, 225, 1408, 197, 16045, 15968, 86263, 21029, 211, 197, 16045, 20729, 1071615, 20728, 15134, 751865, 1, 15, 22149, 225, 16906, 21939, 16044, 1408, 225, 211, 21939, 22149, 22149, 21029, 914833, 211, 21939]]

def look (m i : ℕ) : ℕ := (tb.getD m []).getD i 0

def CT (m : ℕ) : Prop := ∀ i, i < 78 → cnt m i = look m i

theorem ex_iff (i : ℕ) : (∃ q, S i q) ↔ ∃ t, t < 128 ∧ (M i).testBit t = true := by
  constructor
  · rintro ⟨q, hq⟩; exact ⟨enc q, enc_lt q, hq⟩
  · rintro ⟨t, ht, h⟩
    refine ⟨dec t, ?_⟩
    unfold S
    rwa [enc_dec t ht]

theorem ct0_check : ∀ i, i < 78 → ((∃ t, t < 128 ∧ (M i).testBit t = true) ↔ look 0 i = 1) := by decide +kernel

theorem look0 : ∀ i, i < 78 → look 0 i ≤ 1 := by decide +kernel

theorem CT0 : CT 0 := by
  intro i hi
  unfold cnt
  rw [W_zero]
  split_ifs with h
  · exact ((ct0_check i hi).1 ((ex_iff i).1 h)).symm
  · have h1 : look 0 i ≠ 1 := fun h1 => h ((ex_iff i).2 ((ct0_check i hi).2 h1))
    have := look0 i hi
    omega

theorem tstep (m : ℕ) (hm : ∀ i, i < 78 → look (m + 1) i = ∑ b0 : Fin 3, ∑ b1 : Fin 3, ∑ b2 : Fin 3, look m (sg i (encB ![b0, b1, b2])))
    (h : CT m) : CT (m + 1) := by
  intro i hi
  rw [cnt_succ m i hi, hm i hi, ← sum_ltr (fun b => look m (sg i (encB b)))]
  exact Finset.sum_congr rfl fun b _ => h _ (check_sg i hi _ (encB_lt b))

theorem CT1 : CT 1 := tstep 0 (by decide +kernel) CT0

theorem CT2 : CT 2 := tstep 1 (by decide +kernel) CT1

theorem CT3 : CT 3 := tstep 2 (by decide +kernel) CT2

theorem CT4 : CT 4 := tstep 3 (by decide +kernel) CT3

theorem CT5 : CT 5 := tstep 4 (by decide +kernel) CT4

theorem CT6 : CT 6 := tstep 5 (by decide +kernel) CT5

theorem CT7 : CT 7 := tstep 6 (by decide +kernel) CT6

theorem CT8 : CT 8 := tstep 7 (by decide +kernel) CT7

theorem CT9 : CT 9 := tstep 8 (by decide +kernel) CT8

theorem CT10 : CT 10 := tstep 9 (by decide +kernel) CT9

theorem CT11 : CT 11 := tstep 10 (by decide +kernel) CT10

theorem CT12 : CT 12 := tstep 11 (by decide +kernel) CT11

theorem CT13 : CT 13 := tstep 12 (by decide +kernel) CT12

theorem CT14 : CT 14 := tstep 13 (by decide +kernel) CT13

theorem rec_base : ∀ i, i < 78 → look 14 i + 66 * look 12 i + 495 * look 10 i + 924 * look 8 i + 495 * look 6 i + 66 * look 4 i + look 2 i = 12 * look 13 i + 220 * look 11 i + 792 * look 9 i + 792 * look 7 i + 220 * look 5 i + 12 * look 3 i := by decide +kernel

theorem crec (m : ℕ) : ∀ i, i < 78 → cnt (m + 14) i + 66 * cnt (m + 12) i + 495 * cnt (m + 10) i + 924 * cnt (m + 8) i + 495 * cnt (m + 6) i + 66 * cnt (m + 4) i + cnt (m + 2) i = 12 * cnt (m + 13) i + 220 * cnt (m + 11) i + 792 * cnt (m + 9) i + 792 * cnt (m + 7) i + 220 * cnt (m + 5) i + 12 * cnt (m + 3) i := by
  induction m with
  | zero =>
    intro i hi
    simp only [Nat.zero_add]
    rw [CT2 i hi, CT3 i hi, CT4 i hi, CT5 i hi, CT6 i hi, CT7 i hi, CT8 i hi, CT9 i hi, CT10 i hi, CT11 i hi, CT12 i hi, CT13 i hi, CT14 i hi]
    exact rec_base i hi
  | succ m ih =>
    intro i hi
    rw [show m + 1 + 2 = m + 2 + 1 from by omega, show m + 1 + 3 = m + 3 + 1 from by omega, show m + 1 + 4 = m + 4 + 1 from by omega, show m + 1 + 5 = m + 5 + 1 from by omega, show m + 1 + 6 = m + 6 + 1 from by omega, show m + 1 + 7 = m + 7 + 1 from by omega, show m + 1 + 8 = m + 8 + 1 from by omega, show m + 1 + 9 = m + 9 + 1 from by omega, show m + 1 + 10 = m + 10 + 1 from by omega, show m + 1 + 11 = m + 11 + 1 from by omega, show m + 1 + 12 = m + 12 + 1 from by omega, show m + 1 + 13 = m + 13 + 1 from by omega, show m + 1 + 14 = m + 14 + 1 from by omega]
    simp only [cnt_succ _ i hi, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => ih _ (check_sg i hi _ (encB_lt b))

/-- The start set: first rows whose adjacent entries are nondecreasing, flags set where equal. -/
def S0 (q : St) : Prop :=
  (∀ j : Fin 3, q.1 j.castSucc ≤ q.1 j.succ) ∧ q.2 = fun j => decide (q.1 j.castSucc = q.1 j.succ)

instance (q : St) : Decidable (S0 q) := by unfold S0; infer_instance

theorem S0_eq : S0 = S 0 := by
  funext q
  apply propext
  revert q
  refine forall_st ?_
  unfold S
  decide +kernel

theorem a_W (n : ℕ) : a n = W n S0 := by
  classical
  rw [a_eq]
  unfold W
  congr 1
  ext B
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨A, hs, rfl⟩
    refine ⟨(A 0, fun j => decide (A 0 j.castSucc = A 0 j.succ)), ⟨fun j => ?_, rfl⟩, A, rfl, hs.1, ?_, rfl⟩
    · exact ((lex_cons _ _).1 (hs.2 j)).1
    · intro j hj
      simp only [decide_eq_true_eq] at hj
      exact ((lex_cons _ _).1 (hs.2 j)).2 hj
  · rintro ⟨q, ⟨hq1, hq2⟩, A, h0, hr, hc, hi⟩
    refine ⟨A, ⟨hr, fun j => ?_⟩, hi⟩
    rw [lex_cons]
    refine ⟨?_, fun he => ?_⟩
    · show A 0 j.castSucc ≤ A 0 j.succ
      rw [h0]; exact hq1 j
    · apply hc j
      rw [hq2]
      simp only [decide_eq_true_eq]
      have he' : A 0 j.castSucc = A 0 j.succ := he
      rwa [h0] at he'

theorem a_cnt (n : ℕ) : a n = cnt n 0 := by
  rw [a_W, S0_eq]; rfl

theorem val1 : a 1 = 7 := by rw [a_cnt, CT1 0 (by norm_num)]; rfl

theorem val2 : a 2 = 37 := by rw [a_cnt, CT2 0 (by norm_num)]; rfl

theorem val3 : a 3 = 187 := by rw [a_cnt, CT3 0 (by norm_num)]; rfl

theorem val4 : a 4 = 792 := by rw [a_cnt, CT4 0 (by norm_num)]; rfl

theorem val5 : a 5 = 2866 := by rw [a_cnt, CT5 0 (by norm_num)]; rfl

theorem val6 : a 6 = 9136 := by rw [a_cnt, CT6 0 (by norm_num)]; rfl

theorem val7 : a 7 = 26267 := by rw [a_cnt, CT7 0 (by norm_num)]; rfl

theorem val8 : a 8 = 69311 := by rw [a_cnt, CT8 0 (by norm_num)]; rfl

theorem val9 : a 9 = 170084 := by rw [a_cnt, CT9 0 (by norm_num)]; rfl

theorem val10 : a 10 = 392159 := by rw [a_cnt, CT10 0 (by norm_num)]; rfl

theorem val11 : a 11 = 856558 := by rw [a_cnt, CT11 0 (by norm_num)]; rfl

theorem val12 : a 12 = 1784149 := by rw [a_cnt, CT12 0 (by norm_num)]; rfl

theorem val13 : a 13 = 3563340 := by rw [a_cnt, CT13 0 (by norm_num)]; rfl

theorem val14 : a 14 = 6855064 := by rw [a_cnt, CT14 0 (by norm_num)]; rfl

theorem recurrence (n : ℕ) (hn : 13 < n) : (a n : ℤ) = 12 * a (n - 1) - 66 * a (n - 2) + 220 * a (n - 3) - 495 * a (n - 4) + 792 * a (n - 5) - 924 * a (n - 6) + 792 * a (n - 7) - 495 * a (n - 8) + 220 * a (n - 9) - 66 * a (n - 10) + 12 * a (n - 11) - a (n - 12) := by
  rcases Nat.lt_or_ge n 14 with h | h
  · omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
    have hc := crec m 0 (by norm_num)
    simp only [show m + 14 - 1 = m + 13 from by omega, show m + 14 - 2 = m + 12 from by omega, show m + 14 - 3 = m + 11 from by omega, show m + 14 - 4 = m + 10 from by omega, show m + 14 - 5 = m + 9 from by omega, show m + 14 - 6 = m + 8 from by omega, show m + 14 - 7 = m + 7 from by omega, show m + 14 - 8 = m + 6 from by omega, show m + 14 - 9 = m + 5 from by omega, show m + 14 - 10 = m + 4 from by omega, show m + 14 - 11 = m + 3 from by omega, show m + 14 - 12 = m + 2 from by omega, a_cnt]
    have hz := congrArg (Nat.cast : ℕ → ℤ) hc
    push_cast at hz
    linarith

theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 12 =
    X * (7 - 47 * X + 205 * X ^ 2 - 550 * X ^ 3 + 1029 * X ^ 4 - 1353 * X ^ 5 + 1280 * X ^ 6 - 857 * X ^ 7 + 409 * X ^ 8 - 136 * X ^ 9 + 34 * X ^ 10 - 2 * X ^ 11 - X ^ 12) := by
  set A : ℤ⟦X⟧ := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) with hA
  have e1 : A * (1 - X) ^ 12 = A - C 12 * (A * X ^ 1) + C 66 * (A * X ^ 2) - C 220 * (A * X ^ 3) + C 495 * (A * X ^ 4) - C 792 * (A * X ^ 5) + C 924 * (A * X ^ 6) - C 792 * (A * X ^ 7) + C 495 * (A * X ^ 8) - C 220 * (A * X ^ 9) + C 66 * (A * X ^ 10) - C 12 * (A * X ^ 11) + (A * X ^ 12) := by
    simp only [map_ofNat]; ring
  have e2 : (X * (7 - 47 * X + 205 * X ^ 2 - 550 * X ^ 3 + 1029 * X ^ 4 - 1353 * X ^ 5 + 1280 * X ^ 6 - 857 * X ^ 7 + 409 * X ^ 8 - 136 * X ^ 9 + 34 * X ^ 10 - 2 * X ^ 11 - X ^ 12) : ℤ⟦X⟧) = X ^ 1 * C 7 - X ^ 2 * C 47 + X ^ 3 * C 205 - X ^ 4 * C 550 + X ^ 5 * C 1029 - X ^ 6 * C 1353 + X ^ 7 * C 1280 - X ^ 8 * C 857 + X ^ 9 * C 409 - X ^ 10 * C 136 + X ^ 11 * C 34 - X ^ 12 * C 2 - X ^ 13 * C 1 := by
    simp only [map_ofNat, map_one]; ring
  rw [e1, e2]
  ext n
  have hc : ∀ k, coeff k A = if k = 0 then (0 : ℤ) else a k := fun k => by rw [hA, coeff_mk]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 14 with hn | hn
  · interval_cases n <;> simp [val1, val2, val3, val4, val5, val6, val7, val8, val9, val10, val11, val12, val13]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 14 := ⟨n - 14, by omega⟩
    have hr := recurrence (q + 14) (by omega)
    simp only [show q + 14 - 1 = q + 13 by omega, show q + 14 - 2 = q + 12 by omega, show q + 14 - 3 = q + 11 by omega, show q + 14 - 4 = q + 10 by omega, show q + 14 - 5 = q + 9 by omega, show q + 14 - 6 = q + 8 by omega, show q + 14 - 7 = q + 7 by omega, show q + 14 - 8 = q + 6 by omega, show q + 14 - 9 = q + 5 by omega, show q + 14 - 10 = q + 4 by omega, show q + 14 - 11 = q + 3 by omega, show q + 14 - 12 = q + 2 by omega] at hr ⊢
    simp only [show ¬ q + 14 = 0 by omega, show ¬ q + 13 = 0 by omega, show ¬ q + 12 = 0 by omega, show ¬ q + 11 = 0 by omega, show ¬ q + 10 = 0 by omega, show ¬ q + 9 = 0 by omega, show ¬ q + 8 = 0 by omega, show ¬ q + 7 = 0 by omega, show ¬ q + 6 = 0 by omega, show ¬ q + 5 = 0 by omega, show ¬ q + 4 = 0 by omega, show ¬ q + 3 = 0 by omega, show ¬ q + 2 = 0 by omega, show 1 ≤ q + 14 by omega, show 2 ≤ q + 14 by omega, show 3 ≤ q + 14 by omega, show 4 ≤ q + 14 by omega, show 5 ≤ q + 14 by omega, show 6 ≤ q + 14 by omega, show 7 ≤ q + 14 by omega, show 8 ≤ q + 14 by omega, show 9 ≤ q + 14 by omega, show 10 ≤ q + 14 by omega, show 11 ≤ q + 14 by omega, show 12 ≤ q + 14 by omega, show ¬ q + 14 = 0 by omega, show ¬ q + 14 = 1 by omega, show ¬ q + 14 = 2 by omega, show ¬ q + 14 = 3 by omega, show ¬ q + 14 = 4 by omega, show ¬ q + 14 = 5 by omega, show ¬ q + 14 = 6 by omega, show ¬ q + 14 = 7 by omega, show ¬ q + 14 = 8 by omega, show ¬ q + 14 = 9 by omega, show ¬ q + 14 = 10 by omega, show ¬ q + 14 = 11 by omega, show ¬ q + 14 = 12 by omega, show ¬ q + 14 = 13 by omega, if_true, if_false]
    rw [hr]
    ring

theorem conjecture :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 12 =
    X * (7 - 47 * X + 205 * X ^ 2 - 550 * X ^ 3 + 1029 * X ^ 4 - 1353 * X ^ 5 + 1280 * X ^ 6 - 857 * X ^ 7 + 409 * X ^ 8 - 136 * X ^ 9 + 34 * X ^ 10 - 2 * X ^ 11 - X ^ 12) ∧
    ∀ n : ℕ, 13 < n → (a n : ℤ) = 12 * a (n - 1) - 66 * a (n - 2) + 220 * a (n - 3) - 495 * a (n - 4) + 792 * a (n - 5) - 924 * a (n - 6) + 792 * a (n - 7) - 495 * a (n - 8) + 220 * a (n - 9) - 66 * a (n - 10) + 12 * a (n - 11) - a (n - 12) :=
  ⟨gf, recurrence⟩


theorem lexLE_iff {m : ℕ} (x y : Fin m → Fin 2) : Q3.LexLE x y ↔ toLex x ≤ toLex y := by
  rw [toLex_le_iff_ofFn, lexLe_iff_prefix]; rfl

theorem sorted_iff {n : ℕ} (A : Fin (n + 1) → Fin 4 → Fin 2) :
    OMA.S_oeis_a226867.Sorted A ↔ Q3.Sorted A := by
  unfold OMA.S_oeis_a226867.Sorted Q3.Sorted
  rw [Fin.monotone_iff_le_succ, Fin.monotone_iff_le_succ]
  simp only [lexLE_iff]

theorem det_eq {n : ℕ} (A : Fin (n + 1) → Fin 4 → Fin 2) :
    OMA.S_oeis_a226867.detArr A = Q3.ind A := rfl

theorem bridge (n : ℕ) : OMA.S_oeis_a226867.a n = Q3.a n := by
  classical
  unfold OMA.S_oeis_a226867.a Q3.a
  congr 1
  ext B
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, sorted_iff, det_eq]

theorem gfQ : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (Q3.a n : ℚ)) *
    (1 - PowerSeries.X) ^ 12 = PowerSeries.X * (7 - 47 * PowerSeries.X + 205 * PowerSeries.X ^ 2 -
      550 * PowerSeries.X ^ 3 + 1029 * PowerSeries.X ^ 4 - 1353 * PowerSeries.X ^ 5 +
      1280 * PowerSeries.X ^ 6 - 857 * PowerSeries.X ^ 7 + 409 * PowerSeries.X ^ 8 -
      136 * PowerSeries.X ^ 9 + 34 * PowerSeries.X ^ 10 - 2 * PowerSeries.X ^ 11 -
      PowerSeries.X ^ 12) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) gf
  simp only [map_mul, map_sub, map_pow, map_one, PowerSeries.map_X, map_add, map_ofNat] at h
  convert h using 2
  ext k
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_map, eq_intCast]
  split_ifs <;> simp

set_option maxHeartbeats 4000000 in
theorem polyM : ∀ m : ℕ, (Q3.a (m + 2) : ℚ) = (1 / 2217600) * ((m + 2 : ℕ) : ℚ) ^ 11 - (1 / 403200) * ((m + 2 : ℕ) : ℚ) ^ 10 + (11 / 48384) * ((m + 2 : ℕ) : ℚ) ^ 9 - (1 / 1344) * ((m + 2 : ℕ) : ℚ) ^ 8 + (947 / 50400) * ((m + 2 : ℕ) : ℚ) ^ 7 + (701 / 57600) * ((m + 2 : ℕ) : ℚ) ^ 6 - (1447 / 80640) * ((m + 2 : ℕ) : ℚ) ^ 5 + (7159 / 2688) * ((m + 2 : ℕ) : ℚ) ^ 4 - (2391281 / 302400) * ((m + 2 : ℕ) : ℚ) ^ 3 + (1074793 / 50400) * ((m + 2 : ℕ) : ℚ) ^ 2 - (204143 / 9240) * ((m + 2 : ℕ) : ℚ) + 14
  | 0 => by rw [val2]; norm_num
  | 1 => by rw [val3]; norm_num
  | 2 => by rw [val4]; norm_num
  | 3 => by rw [val5]; norm_num
  | 4 => by rw [val6]; norm_num
  | 5 => by rw [val7]; norm_num
  | 6 => by rw [val8]; norm_num
  | 7 => by rw [val9]; norm_num
  | 8 => by rw [val10]; norm_num
  | 9 => by rw [val11]; norm_num
  | 10 => by rw [val12]; norm_num
  | 11 => by rw [val13]; norm_num
  | m + 12 => by
    have h := recurrence (m + 12 + 2) (by omega)
    have e1 : m + 12 + 2 - 1 = m + 11 + 2 := by omega
    have e2 : m + 12 + 2 - 2 = m + 10 + 2 := by omega
    have e3 : m + 12 + 2 - 3 = m + 9 + 2 := by omega
    have e4 : m + 12 + 2 - 4 = m + 8 + 2 := by omega
    have e5 : m + 12 + 2 - 5 = m + 7 + 2 := by omega
    have e6 : m + 12 + 2 - 6 = m + 6 + 2 := by omega
    have e7 : m + 12 + 2 - 7 = m + 5 + 2 := by omega
    have e8 : m + 12 + 2 - 8 = m + 4 + 2 := by omega
    have e9 : m + 12 + 2 - 9 = m + 3 + 2 := by omega
    have e10 : m + 12 + 2 - 10 = m + 2 + 2 := by omega
    have e11 : m + 12 + 2 - 11 = m + 1 + 2 := by omega
    have e12 : m + 12 + 2 - 12 = m + 2 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12] at h
    have hq : (Q3.a (m + 12 + 2) : ℚ) = 12 * Q3.a (m + 11 + 2) - 66 * Q3.a (m + 10 + 2) + 220 * Q3.a (m + 9 + 2) - 495 * Q3.a (m + 8 + 2) + 792 * Q3.a (m + 7 + 2) - 924 * Q3.a (m + 6 + 2) + 792 * Q3.a (m + 5 + 2) - 495 * Q3.a (m + 4 + 2) + 220 * Q3.a (m + 3 + 2) - 66 * Q3.a (m + 2 + 2) + 12 * Q3.a (m + 1 + 2) - Q3.a (m + 2) := by exact_mod_cast h
    rw [hq, polyM (m + 11), polyM (m + 10), polyM (m + 9), polyM (m + 8), polyM (m + 7), polyM (m + 6), polyM (m + 5), polyM (m + 4), polyM (m + 3), polyM (m + 2), polyM (m + 1), polyM m]
    push_cast
    ring

end OMA.P_oeis_a226867

open OMA.P_oeis_a226867 in
theorem OMA.solution : type_of% @OMA.S_oeis_a226867.main := by
  refine ⟨fun n hn => ?_, ?_, fun n hn => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [bridge]
    exact polyM m
  · simp only [bridge]
    exact gfQ
  · simp only [bridge]
    exact recurrence n hn
