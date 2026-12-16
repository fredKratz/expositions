import OMAStatements.S_oeis_a225895

/-!
Proof for A225895. Read A row by row from the top. A state records the previous row of the sum
M = A + B (entries 0..2), one flag per pair of adjacent columns that are still equal, and the number
of ones of B used so far; Acc m q X says that some B continues the state q along the rows X. For a
set S of states, W m S counts the arrays accepted by some state of S, and W (m + 1) S is a sum of
W m over the image sets. The reachable sets are listed with their transition table; the kernel
checks the coded one-step images, the tables of W at the first levels and the recurrence at its
first level, and the recurrence then holds at every level for every reachable set. The overall
shape follows the subset-construction proofs of the A227xxx indicator arrays in this fleet and the
merged proofs of the n X 2 members (A225894, A225976) by @Volkopat.
-/

namespace OMA.P_oeis_a225895

open OMA.S_oeis_a225895 PowerSeries Finset

abbrev Row := Fin 3 → Fin 2
abbrev St := (Fin 3 → Fin 3) × (Fin 2 → Bool) × Fin 2

/-- The previous row of M recorded in the state q. -/
def zz (q : St) : Fin 3 → ℕ := fun c => (q.1 c).val

def lexle3 (z z' : Fin 3 → ℕ) : Prop := lexRow3 (z 0) (z 1) (z 2) (z' 0) (z' 1) (z' 2)

/-- The rows of Z follow z and each other in lexicographic order. -/
def Chain (m : ℕ) (z : Fin 3 → ℕ) (Z : Fin m → Fin 3 → ℕ) : Prop :=
  (∀ h : 0 < m, lexle3 z (Z ⟨0, h⟩)) ∧
    ∀ r : Fin (m - 1), lexRow3 (Z ⟨r.1, by omega⟩ 0) (Z ⟨r.1, by omega⟩ 1) (Z ⟨r.1, by omega⟩ 2)
      (Z ⟨r.1 + 1, by omega⟩ 0) (Z ⟨r.1 + 1, by omega⟩ 1) (Z ⟨r.1 + 1, by omega⟩ 2)

/-- The flagged adjacent column pairs of Z are in lexicographic order. -/
def ColOK (m : ℕ) (g : Fin 2 → Bool) (Z : Fin m → Fin 3 → ℕ) : Prop :=
  ∀ j : Fin 2, g j = true → lexCol m (fun r => Z r j.castSucc) (fun r => Z r j.succ)

def ones {m : ℕ} (Y : Fin m → Row) : ℕ := ∑ r : Fin m, ∑ c : Fin 3, (Y r c).1

def sumA {m : ℕ} (X Y : Fin m → Row) : Fin m → Fin 3 → ℕ := fun r c => (X r c).1 + (Y r c).1

/-- Some B continues the state q along the rows X. -/
def Acc (m : ℕ) (q : St) (X : Fin m → Row) : Prop :=
  ∃ Y : Fin m → Row, q.2.2.val + ones Y ≤ 1 ∧ Chain m (zz q) (sumA X Y) ∧ ColOK m q.2.1 (sumA X Y)

def sY (y : Row) : ℕ := (y 0).1 + (y 1).1 + (y 2).1

def okS (q : St) (x y : Row) : Prop :=
  q.2.2.val + sY y ≤ 1 ∧ lexle3 (zz q) (fun c => (x c).1 + (y c).1) ∧
    ∀ j : Fin 2, q.2.1 j = true → (x j.castSucc).1 + (y j.castSucc).1 ≤ (x j.succ).1 + (y j.succ).1

instance (q : St) (x y : Row) : Decidable (okS q x y) := by
  unfold okS lexle3 lexRow3; infer_instance

def zS (x y : Row) : Fin 3 → Fin 3 := fun c =>
  ⟨(x c).1 + (y c).1, by have := (x c).isLt; have := (y c).isLt; omega⟩

def gS (g : Fin 2 → Bool) (x y : Row) : Fin 2 → Bool := fun j =>
  g j && decide ((x j.castSucc).1 + (y j.castSucc).1 = (x j.succ).1 + (y j.succ).1)

def stepS (q : St) (x y : Row) : St :=
  (zS x y, gS q.2.1 x y, ⟨(q.2.2.val + sY y) % 2, Nat.mod_lt _ (by norm_num)⟩)

/-- One step of the automaton, reading the row x of A. -/
def Trans (q : St) (x : Row) (q' : St) : Prop := ∃ y : Row, okS q x y ∧ q' = stepS q x y

theorem sum3 (y : Row) : ∑ c : Fin 3, (y c).1 = sY y := by
  rw [Fin.sum_univ_three]; rfl

theorem ones_cons {m : ℕ} (y : Row) (Y : Fin m → Row) : ones (Fin.cons y Y : Fin (m + 1) → Row) = sY y + ones Y := by
  unfold ones
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [sum3]

theorem lexCol_zero (f g : Fin 0 → ℕ) : lexCol 0 f g := Or.inl (funext fun i => i.elim0)

theorem lexCol_succ (m : ℕ) (f g : Fin (m + 1) → ℕ) :
    lexCol (m + 1) f g ↔ f 0 < g 0 ∨ (f 0 = g 0 ∧ lexCol m (fun i => f i.succ) (fun i => g i.succ)) := by
  unfold lexCol
  constructor
  · rintro (h | ⟨r, hr, hlt⟩)
    · subst h; exact Or.inr ⟨rfl, Or.inl rfl⟩
    · rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨s, rfl⟩
      · exact Or.inl hlt
      · refine Or.inr ⟨hr 0 (by simp), Or.inr ⟨s, fun j hj => hr j.succ (by simpa using hj), hlt⟩⟩
  · rintro (h | ⟨h0, h | ⟨s, hs, hlt⟩⟩)
    · exact Or.inr ⟨0, fun j hj => absurd hj (by simp), h⟩
    · left; funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨s, rfl⟩
      · exact h0
      · exact congrFun h s
    · refine Or.inr ⟨s.succ, fun j hj => ?_, hlt⟩
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact h0
      · exact hs j' (by simpa using hj)

theorem chain_zero (z : Fin 3 → ℕ) (Z : Fin 0 → Fin 3 → ℕ) : Chain 0 z Z :=
  ⟨fun h => absurd h (lt_irrefl 0), fun r => r.elim0⟩

theorem chain_succ (m : ℕ) (z : Fin 3 → ℕ) (Z : Fin (m + 1) → Fin 3 → ℕ) :
    Chain (m + 1) z Z ↔ lexle3 z (Z 0) ∧ Chain m (Z 0) (fun i => Z i.succ) := by
  unfold Chain
  constructor
  · rintro ⟨h0, hr⟩
    refine ⟨h0 (Nat.succ_pos m), fun h => hr ⟨0, by omega⟩, fun r => hr ⟨r.1 + 1, by omega⟩⟩
  · rintro ⟨h0, h1, hr⟩
    refine ⟨fun _ => h0, fun r => ?_⟩
    rcases r with ⟨r, hr'⟩
    rcases r with _ | r
    · exact h1 (by omega)
    · exact hr ⟨r, by omega⟩

theorem acc_zero (q : St) (X : Fin 0 → Row) : Acc 0 q X :=
  ⟨fun i => i.elim0, by
    have := q.2.2.isLt
    simp only [ones, Finset.univ_eq_empty, Finset.sum_empty]
    omega, chain_zero _ _, fun _ _ => lexCol_zero _ _⟩

theorem acc_succ (m : ℕ) (q : St) (x : Row) (X : Fin m → Row) :
    Acc (m + 1) q (Fin.cons x X) ↔ ∃ q', Trans q x q' ∧ Acc m q' X := by
  constructor
  · rintro ⟨Y, hb, hch, hcol⟩
    rw [← Fin.cons_self_tail Y, ones_cons] at hb
    rw [chain_succ] at hch
    have hsum : sumA (Fin.cons x X : Fin (m + 1) → Row) Y = Fin.cons (fun c => (x c).1 + (Y 0 c).1) (sumA X (Fin.tail Y)) := by
      funext r c
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨s, rfl⟩ <;> rfl
    have hu : q.2.2.val + sY (Y 0) < 2 := by omega
    refine ⟨stepS q x (Y 0), ⟨Y 0, ⟨by omega, ?_, ?_⟩, rfl⟩, Fin.tail Y, ?_, ?_, ?_⟩
    · exact hch.1
    · intro j hj
      have h := (lexCol_succ m _ _).1 (hcol j hj)
      rcases h with h | ⟨h, -⟩
      · exact le_of_lt h
      · exact le_of_eq h
    · show (q.2.2.val + sY (Y 0)) % 2 + ones (Fin.tail Y) ≤ 1
      rw [Nat.mod_eq_of_lt hu]; omega
    · exact hch.2
    · intro j hj
      simp only [stepS, gS, Bool.and_eq_true, decide_eq_true_eq] at hj
      have h := (lexCol_succ m _ _).1 (hcol j hj.1)
      rcases h with h | ⟨-, h⟩
      · exact absurd hj.2 (ne_of_lt h)
      · exact h
  · rintro ⟨q', ⟨y, ⟨hb1, hlex, hle⟩, rfl⟩, Y', hb, hch, hcol⟩
    have hu : q.2.2.val + sY y < 2 := by omega
    have hb' : (q.2.2.val + sY y) % 2 + ones Y' ≤ 1 := hb
    rw [Nat.mod_eq_of_lt hu] at hb'
    refine ⟨Fin.cons y Y', ?_, ?_, ?_⟩
    · rw [ones_cons]; omega
    · rw [chain_succ]
      exact ⟨hlex, hch⟩
    · intro j hj
      rw [lexCol_succ]
      have h1 := hle j hj
      rcases lt_or_eq_of_le h1 with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h, hcol j ?_⟩
        simp only [stepS, gS, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hj, h⟩

/-- The start state: a zero row above the array, every column pair flagged, no ones used. -/
def q0 : St := (fun _ => 0, fun _ => true, 0)

theorem lexle3_zero (z : Fin 3 → ℕ) : lexle3 (fun _ => 0) z := by
  show lexRow3 0 0 0 (z 0) (z 1) (z 2)
  unfold lexRow3; omega

theorem isValid_iff (n : ℕ) (A : Fin n → Row) : isValid n A ↔ Acc n q0 A := by
  unfold isValid Acc
  refine exists_congr fun B => ?_
  have e : ∀ M : Fin n → Fin 3 → ℕ, isLexValid n M ↔ Chain n (zz q0) M ∧ ColOK n q0.2.1 M := by
    intro M
    unfold isLexValid Chain ColOK
    constructor
    · rintro ⟨hr, h01, h12⟩
      refine ⟨⟨fun _ => lexle3_zero _, hr⟩, fun j _ => ?_⟩
      fin_cases j
      · exact h01
      · exact h12
    · rintro ⟨⟨-, hr⟩, hc⟩
      exact ⟨hr, hc 0 rfl, hc 1 rfl⟩
  rw [e]
  show _ ↔ 0 + ones B ≤ 1 ∧ _
  rw [Nat.zero_add]
  rfl

open Classical in
/-- The number of arrays accepted by some state of S. -/
noncomputable def W (m : ℕ) (S : St → Prop) : ℕ :=
  (univ.filter fun X : Fin m → Row => ∃ q, S q ∧ Acc m q X).card

theorem W_succ (m : ℕ) (S : St → Prop) :
    W (m + 1) S = ∑ b : Row, W m (fun q' => ∃ q, S q ∧ Trans q b q') := by
  unfold W
  rw [Finset.card_filter, ← (Fin.consEquiv fun _ => Row).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun B _ => ?_)
  have e : (∃ q, S q ∧ Acc (m + 1) q (Fin.cons b B)) ↔
      ∃ q', (∃ q, S q ∧ Trans q b q') ∧ Acc m q' B := by
    simp only [acc_succ]
    constructor
    · rintro ⟨q, hq, q', ht, ha⟩; exact ⟨q', ⟨q, hq, ht⟩, ha⟩
    · rintro ⟨q', ⟨q, hq, ht⟩, ha⟩; exact ⟨q, hq, q', ht, ha⟩
  simp only [Fin.consEquiv_apply]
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

theorem a_W (n : ℕ) (hn : 1 ≤ n) : a n = W n (fun q => q = q0) := by
  classical
  unfold a W
  rw [if_neg (by omega), Fintype.card_subtype]
  congr 1
  ext X
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, exists_eq_left]
  exact isValid_iff n X

/-- The code of a state. -/
def enc (q : St) : ℕ := (q.1 0).val + 3 * (q.1 1).val + 9 * (q.1 2).val + 27 * (q.2.1 0).toNat +
  54 * (q.2.1 1).toNat + 108 * q.2.2.val

/-- The state of a code. -/
def dec (t : ℕ) : St :=
  (fun c => ⟨t / 3 ^ c.val % 3, Nat.mod_lt _ (by norm_num)⟩, fun j => decide (t / (27 * 2 ^ j.val) % 2 = 1),
    ⟨t / 108 % 2, Nat.mod_lt _ (by norm_num)⟩)

/-- The code of a row. -/
def encX (x : Row) : ℕ := (x 0).val + 2 * (x 1).val + 4 * (x 2).val

/-- The row of a code. -/
def decX (c : ℕ) : Row := fun j => ⟨c / 2 ^ j.val % 2, Nat.mod_lt _ (by norm_num)⟩

/-- The coded step condition. -/
def okC (t c yc : ℕ) : Bool :=
  let z0 := t % 3; let z1 := t / 3 % 3; let z2 := t / 9 % 3
  let g0 := t / 27 % 2; let g1 := t / 54 % 2; let u := t / 108
  let w0 := c % 2 + yc % 2; let w1 := c / 2 % 2 + yc / 2 % 2; let w2 := c / 4 % 2 + yc / 4 % 2
  decide (u + (yc % 2 + yc / 2 % 2 + yc / 4 % 2) ≤ 1) &&
    (decide (z0 < w0) || (decide (z0 = w0) && (decide (z1 < w1) || (decide (z1 = w1) && decide (z2 ≤ w2))))) &&
    (decide (g0 = 0) || decide (w0 ≤ w1)) && (decide (g1 = 0) || decide (w1 ≤ w2))

/-- The coded next state. -/
def stepC (t c yc : ℕ) : ℕ :=
  let g0 := t / 27 % 2; let g1 := t / 54 % 2; let u := t / 108
  let w0 := c % 2 + yc % 2; let w1 := c / 2 % 2 + yc / 2 % 2; let w2 := c / 4 % 2 + yc / 4 % 2
  w0 + 3 * w1 + 9 * w2 + 27 * (if g0 = 1 ∧ w0 = w1 then 1 else 0) + 54 * (if g1 = 1 ∧ w1 = w2 then 1 else 0) +
    108 * ((u + (yc % 2 + yc / 2 % 2 + yc / 4 % 2)) % 2)

theorem st_eta (q : St) : q = (![q.1 0, q.1 1, q.1 2], ![q.2.1 0, q.2.1 1], q.2.2) := by
  obtain ⟨r, g, u⟩ := q
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> funext j <;> fin_cases j <;> rfl

theorem row_eta (x : Row) : x = ![x 0, x 1, x 2] := by
  funext j; fin_cases j <;> rfl

theorem forall_st {P : St → Prop}
    (h : ∀ a0 a1 a2 : Fin 3, ∀ g0 g1 : Bool, ∀ u : Fin 2, P (![a0, a1, a2], ![g0, g1], u)) :
    ∀ q, P q := fun q => by rw [st_eta q]; exact h _ _ _ _ _ _

theorem dec_enc : ∀ q, dec (enc q) = q := forall_st (by decide +kernel)

theorem enc_inj {q q' : St} (h : enc q = enc q') : q = q' := by
  rw [← dec_enc q, ← dec_enc q', h]

theorem enc_dec : ∀ t, t < 216 → enc (dec t) = t := by decide +kernel

theorem encX_decX : ∀ c, c < 8 → encX (decX c) = c := by decide +kernel

theorem encX_lt (x : Row) : encX x < 8 := by
  have h : ∀ x0 x1 x2 : Fin 2, encX ![x0, x1, x2] < 8 := by decide
  rw [row_eta x]; exact h _ _ _

theorem code_ok' : ∀ a0 a1 a2 : Fin 3, ∀ g0 g1 : Bool, ∀ u : Fin 2, ∀ x0 x1 x2 y0 y1 y2 : Fin 2,
    (okS (![a0, a1, a2], ![g0, g1], u) ![x0, x1, x2] ![y0, y1, y2] ↔
      okC (enc (![a0, a1, a2], ![g0, g1], u)) (encX ![x0, x1, x2]) (encX ![y0, y1, y2]) = true) ∧
    enc (stepS (![a0, a1, a2], ![g0, g1], u) ![x0, x1, x2] ![y0, y1, y2]) =
      stepC (enc (![a0, a1, a2], ![g0, g1], u)) (encX ![x0, x1, x2]) (encX ![y0, y1, y2]) := by
  decide +kernel

theorem code_ok (q : St) (x y : Row) :
    (okS q x y ↔ okC (enc q) (encX x) (encX y) = true) ∧ enc (stepS q x y) = stepC (enc q) (encX x) (encX y) := by
  rw [st_eta q, row_eta x, row_eta y]; exact code_ok' _ _ _ _ _ _ _ _ _ _ _ _

/-- The one-step image mask of the state code t under the row code c. -/
def imgC (t c : ℕ) : ℕ :=
  (List.range 8).foldr (fun yc acc => if okC t c yc = true then 2 ^ stepC t c yc ||| acc else acc) 0

theorem testBit_imgC_aux (l : List ℕ) (t c u : ℕ) :
    (l.foldr (fun yc acc => if okC t c yc = true then 2 ^ stepC t c yc ||| acc else acc) 0).testBit u = true ↔
      ∃ yc ∈ l, okC t c yc = true ∧ stepC t c yc = u := by
  induction l with
  | nil => simp
  | cons yc l ih =>
    simp only [List.foldr_cons, List.mem_cons]
    split_ifs with h
    · rw [Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow]
      constructor
      · rintro (h1 | ⟨y', hy', h2⟩)
        · exact ⟨yc, Or.inl rfl, h, of_decide_eq_true h1⟩
        · exact ⟨y', Or.inr hy', h2⟩
      · rintro ⟨y', (rfl | hy'), h2, h3⟩
        · exact Or.inl (decide_eq_true h3)
        · exact Or.inr ⟨y', hy', h2, h3⟩
    · rw [ih]
      constructor
      · rintro ⟨y', hy', h2⟩; exact ⟨y', Or.inr hy', h2⟩
      · rintro ⟨y', (rfl | hy'), h2, h3⟩
        · exact absurd h2 h
        · exact ⟨y', hy', h2, h3⟩

/-- The image mask of a list of state codes under the row code c. -/
def dmL (l : List ℕ) (c : ℕ) : ℕ := l.foldr (fun t acc => imgC t c ||| acc) 0

theorem testBit_dmL (l : List ℕ) (c u : ℕ) :
    (dmL l c).testBit u = true ↔ ∃ t ∈ l, (imgC t c).testBit u = true := by
  induction l with
  | nil => simp [dmL]
  | cons t l ih =>
    simp only [dmL, List.foldr_cons, List.mem_cons] at ih ⊢
    rw [Nat.testBit_lor, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨t', ht', h⟩)
      · exact ⟨t, Or.inl rfl, h⟩
      · exact ⟨t', Or.inr ht', h⟩
    · rintro ⟨t', (rfl | ht'), h⟩
      · exact Or.inl h
      · exact Or.inr ⟨t', ht', h⟩

/-- The mask of a list of codes. -/
def maskOf (l : List ℕ) : ℕ := l.foldr (fun t acc => 2 ^ t ||| acc) 0

theorem testBit_maskOf (l : List ℕ) (u : ℕ) : (maskOf l).testBit u = true ↔ u ∈ l := by
  induction l with
  | nil => simp [maskOf]
  | cons t l ih =>
    simp only [maskOf, List.foldr_cons, List.mem_cons] at ih ⊢
    rw [Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h

/-- The reachable sets of states, as lists of state codes. -/
def SLT : List (List ℕ) :=
  [[81],
   [81, 144],
   [],
   [174],
   [202],
   [36, 153, 174],
   [66, 129, 202],
   [94, 157],
   [111, 174],
   [139, 202],
   [36, 144, 153, 174],
   [66, 120, 129, 202],
   [94, 148, 157],
   [163],
   [118],
   [175],
   [111, 144],
   [139, 163],
   [3, 111, 114, 120, 139],
   [31, 115, 139, 148],
   [36, 120, 153],
   [118, 148],
   [12, 120, 123, 129, 148, 174],
   [40, 124, 148, 157, 175],
   [55, 109, 118, 164],
   [112, 175],
   [118, 174],
   [10, 118, 119, 127, 175],
   [66, 129, 175],
   [67, 121, 130, 176, 202],
   [109, 163],
   [111],
   [112],
   [120, 174],
   [121, 175],
   [139],
   [148, 202],
   [36, 120, 144, 153],
   [66, 120, 129, 175],
   [121],
   [109],
   [112, 139],
   [144],
   [120],
   [121, 148],
   [148, 175],
   [109, 111],
   [1, 109, 110, 112, 118],
   [3, 111, 112, 114, 120],
   [4, 112, 113, 115, 121, 139],
   [118, 120],
   [10, 118, 119, 121, 127],
   [12, 120, 121, 123, 129],
   [13, 121, 122, 124, 130, 148],
   [148],
   [40, 124, 148, 157],
   [109, 139],
   [31, 112, 115, 139, 148],
   [12, 120, 123, 129, 148],
   [40, 121, 124, 148, 157],
   [1, 109, 110, 112, 118, 163],
   [112, 114, 120],
   [4, 112, 113, 115, 121],
   [12, 120, 121, 123, 129, 174],
   [13, 121, 122, 124, 130, 148, 175],
   [115, 148],
   [67, 121, 130, 176],
   [110, 112, 118],
   [13, 121, 122, 124, 130, 175],
   [67, 121, 130, 175, 176],
   [164],
   [119, 175],
   [13, 121, 122, 124, 130],
   [110, 112],
   [119, 121],
   [110],
   [113, 115, 121]]

/-- The masks of the reachable sets. -/
def MT : List ℕ :=
  [2417851639229258349412352,
   22300745198530623143953569911877619855392768,
   0,
   23945242826029513411849172299223580994042798784118784,
   6427752177035961102167848369364650410088811975131171341205504,
   23945254244011055059528220765511336590003958565568512,
   6427752177035961102168528934098492287015812511322329715834880,
   182687704666362864795267644718101461855377555456,
   23945242826029513414445320728490994808308046948728832,
   6427752177035961102864746656818732383261803171151432638267392,
   23945254266311800258058843907047054862652320071548928,
   6427752177035961102168530263326488071931685415129389996179456,
   183044516589539354765532216210463835639473242112,
   11692013098647223345629478661730264157247460343808,
   332306998946228968225951765070086144,
   47890485652059026823698344598447161988085597568237568,
   22300745201126771570803132086913609670590464,
   11692013795545510799711451834721460177508757405696,
   696899640047413621495588428214555058896904,
   357508821505482427106023104586638018173992960,
   11417981542976907044251203628499768220061794304,
   356811923508796969210800460588325549165772800,
   23945243182842129116124946504964856239894988939333632,
   47890668696575637630701022882276710346750902652633088,
   23384026197294779647295010869282243861369050890240,
   47890485652059026828890641456981989616616093897457664,
   23945242826029513744156171245452549219994563854204928,
   47890485652059197961802801906365798353244608662602752,
   47890485652059707388432186475374162524276755942866944,
   6427752272816932406287265804685014930668882831298803787628544,
   11692013098647223994666585978583717723559501496320,
   2596148429267413814265248164610048,
   5192296858534827628530496329220096,
   23945242826029514741077168084139453897849859064463360,
   47890485652059029482154336168278907795699718128926720,
   696898287454081973172991196020261297061888,
   6427752177035961458979771545854620674660304337504955436892160,
   11440282288175437667392739346772416581567774720,
   47890485652059708717660182260290035428083816223211520,
   2658455991569831745807614120560689152,
   649037107316853453566312041152512,
   696898292646378831707818824550757626281984,
   22300745198530623141535718272648361505980416,
   1329227995784915872903807060280344576,
   356811925834945961834403238169987904656375808,
   47890486008870950000188314863018654350459381663924224,
   3245185536584267267831560205762560,
   339446407126714356215181197522763778,
   1357785628506857424860724790091055112,
   696901003025338986887840917469841479172112,
   1661534994731144841129758825350430720,
   173796560448877750382172773131655054336,
   695186241795511001528691092526620217344,
   356813313548973561286574549744558837336121344,
   356811923176489970264571492362373784095686656,
   183044516610807002678283829548358665305084395520,
   696898288103119080489844649586573338214400,
   357508821510674723964557932215168514503213056,
   356812615704275774205741275245852190155214848,
   183044516613465458669853661294166279425645084672,
   11692013098647562792036605376086479338444983107586,
   1355189480077590011046459541926445056,
   2715571257013714849721449580182110224,
   23945242826030208598090967810225109685135325404336128,
   47890486008872340372671905885021711732644434904358912,
   356811923218028345132850113390617754729447424,
   95780971304119417435320364520580070856167632446423040,
   338797370019397502761614885481611264,
   47890485652060417196181935620450219370270650808672256,
   143671456956178444259018709119027232844253230014660608,
   23384026197294446691258957323460528314494920687616,
   47890485652059027488312342490905098439989127708409856,
   1390372483591022003057382185053240434688,
   6490371073168534535663120411525120,
   3323069989462289682259517650700861440,
   1298074214633706907132624082305024,
   2710378960155180022092919083852890112]

/-- The transition table of the reachable sets. -/
def sgT : List (List ℕ) :=
  [[1, 2, 3, 4, 5, 4, 6, 7],
   [1, 2, 8, 9, 10, 4, 11, 12],
   [2, 2, 2, 2, 2, 2, 2, 2],
   [2, 13, 2, 2, 2, 14, 3, 15],
   [2, 2, 2, 2, 2, 2, 2, 4],
   [16, 17, 18, 19, 20, 21, 22, 23],
   [13, 24, 3, 25, 26, 27, 28, 29],
   [2, 2, 2, 4, 2, 4, 4, 7],
   [2, 30, 31, 32, 2, 14, 33, 34],
   [2, 2, 2, 35, 2, 2, 2, 36],
   [16, 17, 18, 19, 37, 21, 22, 23],
   [13, 24, 3, 25, 26, 27, 38, 29],
   [2, 2, 2, 4, 2, 4, 4, 12],
   [2, 13, 2, 2, 2, 14, 2, 15],
   [2, 2, 2, 32, 2, 14, 2, 39],
   [2, 2, 2, 2, 2, 2, 2, 15],
   [2, 40, 31, 41, 42, 14, 43, 44],
   [2, 13, 2, 35, 2, 14, 2, 45],
   [46, 47, 48, 49, 50, 51, 52, 53],
   [2, 35, 35, 19, 2, 54, 54, 55],
   [16, 56, 18, 57, 20, 21, 58, 59],
   [2, 2, 2, 32, 2, 14, 2, 44],
   [40, 60, 61, 62, 50, 51, 63, 64],
   [2, 2, 2, 65, 2, 54, 54, 23],
   [13, 24, 2, 25, 14, 27, 15, 66],
   [2, 2, 2, 32, 2, 2, 2, 34],
   [2, 13, 2, 32, 2, 14, 3, 34],
   [2, 67, 32, 62, 14, 51, 39, 68],
   [13, 24, 3, 25, 26, 27, 28, 69],
   [2, 70, 2, 15, 2, 71, 15, 29],
   [2, 30, 2, 32, 2, 14, 2, 34],
   [2, 40, 31, 32, 2, 14, 43, 39],
   [2, 2, 2, 32, 2, 2, 2, 39],
   [2, 30, 2, 32, 2, 14, 33, 34],
   [2, 2, 2, 2, 2, 2, 2, 34],
   [2, 2, 2, 35, 2, 2, 2, 54],
   [2, 2, 2, 2, 2, 2, 2, 36],
   [16, 56, 18, 57, 37, 21, 58, 59],
   [13, 24, 3, 25, 26, 27, 38, 69],
   [2, 2, 2, 2, 2, 2, 2, 39],
   [2, 40, 2, 32, 2, 14, 2, 39],
   [2, 2, 2, 41, 2, 2, 2, 44],
   [2, 2, 31, 35, 42, 2, 43, 54],
   [2, 40, 2, 32, 2, 14, 43, 39],
   [2, 2, 2, 2, 2, 2, 2, 44],
   [2, 2, 2, 2, 2, 2, 2, 45],
   [2, 40, 31, 32, 2, 14, 43, 39],
   [40, 47, 32, 62, 14, 51, 39, 72],
   [46, 47, 48, 62, 50, 51, 52, 72],
   [2, 73, 32, 49, 2, 74, 39, 53],
   [2, 40, 2, 32, 2, 14, 43, 39],
   [2, 67, 32, 62, 14, 51, 39, 72],
   [40, 47, 61, 62, 50, 51, 52, 72],
   [2, 75, 2, 76, 2, 74, 39, 53],
   [2, 2, 2, 2, 2, 2, 2, 54],
   [2, 2, 2, 65, 2, 54, 54, 55],
   [2, 40, 2, 41, 2, 14, 2, 44],
   [2, 35, 35, 57, 2, 54, 54, 59],
   [40, 47, 61, 62, 50, 51, 52, 53],
   [2, 2, 2, 65, 2, 54, 54, 59],
   [40, 60, 32, 62, 14, 51, 39, 68],
   [2, 40, 2, 32, 2, 14, 43, 39],
   [2, 73, 32, 62, 2, 74, 39, 72],
   [40, 60, 61, 62, 50, 51, 63, 68],
   [2, 75, 2, 76, 2, 74, 39, 64],
   [2, 2, 2, 2, 2, 2, 2, 54],
   [2, 70, 2, 15, 2, 71, 15, 66],
   [2, 2, 2, 32, 2, 14, 2, 39],
   [2, 75, 2, 76, 2, 74, 39, 68],
   [2, 70, 2, 15, 2, 71, 15, 69],
   [2, 2, 2, 2, 2, 2, 2, 2],
   [2, 2, 2, 2, 2, 2, 2, 15],
   [2, 75, 2, 76, 2, 74, 39, 72],
   [2, 2, 2, 32, 2, 2, 2, 39],
   [2, 2, 2, 2, 2, 2, 2, 39],
   [2, 2, 2, 2, 2, 2, 2, 2],
   [2, 2, 2, 2, 2, 2, 2, 39]]

def SL (i : ℕ) : List ℕ := SLT.getD i []

def M (i : ℕ) : ℕ := MT.getD i 0

def sg (i c : ℕ) : ℕ := (sgT.getD i []).getD c 0

theorem check_sg : ∀ i, i < 77 → ∀ c, c < 8 → sg i c < 77 := by decide +kernel

theorem check_M : ∀ i, i < 77 → maskOf (SL i) = M i := by decide +kernel

theorem check_lt : ∀ i, i < 77 → ∀ t ∈ SL i, t < 216 := by decide +kernel

theorem check_dm : ∀ i, i < 77 → ∀ c, c < 8 → dmL (SL i) c = M (sg i c) := by decide +kernel

/-- The set of states with number i. -/
def S (i : ℕ) (q : St) : Prop := (M i).testBit (enc q) = true

theorem S_iff (i : ℕ) (hi : i < 77) (t : ℕ) : (M i).testBit t = true ↔ t ∈ SL i := by
  rw [← check_M i hi, testBit_maskOf]

theorem delta_eq (i : ℕ) (hi : i < 77) (x : Row) :
    (fun q' => ∃ q, S i q ∧ Trans q x q') = S (sg i (encX x)) := by
  funext q'
  apply propext
  unfold S
  rw [← check_dm i hi (encX x) (encX_lt x), testBit_dmL]
  constructor
  · rintro ⟨q, hq, y, hok, rfl⟩
    refine ⟨enc q, (S_iff i hi _).1 hq, (testBit_imgC_aux _ _ _ _).2 ⟨encX y, List.mem_range.2 (encX_lt y), (code_ok q x y).1.1 hok, (code_ok q x y).2.symm⟩⟩
  · rintro ⟨t, ht, hI⟩
    obtain ⟨yc, hyc, hok, hst⟩ := (testBit_imgC_aux _ _ _ _).1 hI
    have htl := check_lt i hi t ht
    have hyl := List.mem_range.1 hyc
    refine ⟨dec t, ?_, decX yc, ?_, ?_⟩
    · rw [enc_dec t htl]; exact (S_iff i hi t).2 ht
    · rw [(code_ok _ _ _).1, enc_dec t htl, encX_decX yc hyl]; exact hok
    · apply enc_inj
      rw [(code_ok _ _ _).2, enc_dec t htl, encX_decX yc hyl]; exact hst.symm

/-- W at the reachable set number i. -/
noncomputable def cnt (m i : ℕ) : ℕ := W m (S i)

theorem cnt_succ (m i : ℕ) (hi : i < 77) : cnt (m + 1) i = ∑ b : Row, cnt m (sg i (encX b)) := by
  unfold cnt
  rw [W_succ]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [delta_eq i hi b]

theorem sum_row (f : Row → ℕ) : ∑ b : Row, f b = ∑ b0 : Fin 2, ∑ b1 : Fin 2, ∑ b2 : Fin 2, f ![b0, b1, b2] := by
  rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b0 _ => ?_)
  rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b1 _ => ?_)
  rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b2 _ => ?_)
  rw [Fintype.sum_unique]
  congr 1 <;> funext j <;> fin_cases j <;> rfl

/-- The tables of cnt at the first levels. -/
def tb : List (List ℕ) :=
  [[1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [7, 7, 0, 4, 1, 8, 8, 4, 6, 2, 8, 8, 4, 3, 3, 1, 7, 4, 8, 6, 8, 3, 8, 4, 7, 2, 5, 7, 8, 5, 4, 6, 2, 5, 1, 2, 1, 8, 8, 1, 4, 2, 5, 5, 1, 1, 6, 8, 8, 6, 5, 7, 8, 5, 1, 4, 4, 6, 8, 4, 8, 5, 6, 8, 5, 1, 5, 3, 5, 5, 0, 1, 5, 2, 1, 0, 1],
   [33, 36, 0, 11, 1, 48, 41, 7, 21, 3, 48, 41, 7, 7, 6, 1, 26, 9, 53, 16, 48, 6, 48, 7, 28, 3, 13, 27, 41, 8, 10, 21, 3, 15, 1, 3, 1, 48, 41, 1, 10, 3, 19, 15, 1, 1, 21, 36, 53, 17, 15, 27, 48, 8, 1, 7, 10, 16, 48, 7, 36, 15, 17, 48, 8, 1, 8, 6, 8, 8, 0, 1, 8, 3, 1, 0, 1],
   [145, 157, 0, 25, 1, 213, 138, 10, 56, 4, 213, 138, 10, 14, 10, 1, 75, 17, 225, 31, 214, 10, 176, 10, 80, 4, 28, 68, 138, 11, 20, 56, 4, 35, 1, 4, 1, 214, 138, 1, 20, 4, 59, 35, 1, 1, 56, 108, 225, 33, 35, 68, 176, 11, 1, 10, 20, 31, 176, 10, 108, 35, 33, 176, 11, 1, 11, 10, 11, 11, 0, 1, 11, 4, 1, 0, 1],
   [545, 579, 0, 50, 1, 758, 368, 13, 126, 5, 758, 368, 13, 25, 15, 1, 185, 29, 712, 51, 761, 15, 486, 13, 188, 5, 54, 137, 368, 14, 35, 126, 5, 70, 1, 5, 1, 761, 368, 1, 35, 5, 155, 70, 1, 1, 126, 255, 712, 54, 70, 137, 486, 14, 1, 13, 35, 51, 486, 13, 255, 70, 54, 486, 14, 1, 14, 15, 14, 14, 0, 1, 14, 5, 1, 0, 1],
   [1770, 1850, 0, 91, 1, 2252, 841, 16, 252, 6, 2252, 841, 16, 41, 21, 1, 407, 46, 1854, 76, 2258, 21, 1121, 16, 385, 6, 96, 241, 841, 17, 56, 252, 6, 126, 1, 6, 1, 2258, 841, 1, 56, 6, 357, 126, 1, 1, 252, 516, 1854, 80, 126, 241, 1121, 17, 1, 16, 56, 76, 1121, 16, 516, 126, 80, 1121, 17, 1, 17, 21, 17, 17, 0, 1, 17, 6, 1, 0, 1],
   [5052, 5218, 0, 154, 1, 5799, 1718, 19, 462, 7, 5799, 1718, 19, 63, 28, 1, 819, 69, 4207, 106, 5809, 28, 2283, 19, 712, 7, 160, 387, 1718, 20, 84, 462, 7, 210, 1, 7, 1, 5809, 1718, 1, 84, 7, 742, 210, 1, 1, 462, 938, 4207, 111, 210, 387, 2283, 20, 1, 19, 84, 106, 2283, 19, 938, 210, 111, 2283, 20, 1, 20, 28, 20, 20, 0, 1, 20, 7, 1, 0, 1],
   [12910, 13224, 0, 246, 1, 13340, 3221, 22, 792, 8, 13340, 3221, 22, 92, 36, 1, 1534, 99, 8618, 141, 13355, 36, 4243, 22, 1218, 8, 253, 582, 3221, 23, 120, 792, 8, 330, 1, 8, 1, 13355, 3221, 1, 120, 8, 1422, 330, 1, 1, 792, 1576, 8618, 147, 330, 582, 4243, 23, 1, 22, 120, 141, 4243, 22, 1576, 330, 147, 4243, 23, 1, 23, 36, 23, 23, 0, 1, 23, 8, 1, 0, 1],
   [30055, 30608, 0, 375, 1, 28048, 5643, 25, 1287, 9, 28048, 5643, 25, 129, 45, 1, 2709, 137, 16311, 181, 28069, 45, 7351, 25, 1960, 9, 383, 833, 5643, 26, 165, 1287, 9, 495, 1, 9, 1, 28069, 5643, 1, 165, 9, 2553, 495, 1, 1, 1287, 2493, 16311, 188, 495, 833, 7351, 26, 1, 25, 165, 181, 7351, 25, 2493, 495, 188, 7351, 26, 1, 26, 45, 26, 26, 0, 1, 26, 9, 1, 0, 1],
   [64701, 65621, 0, 550, 1, 54828, 9358, 28, 2002, 10, 54828, 9358, 28, 175, 55, 1, 4555, 184, 28984, 226, 54856, 55, 12046, 28, 3003, 10, 559, 1147, 9358, 29, 220, 2002, 10, 715, 1, 10, 1, 54856, 9358, 1, 220, 10, 4345, 715, 1, 1, 2002, 3760, 28984, 234, 715, 1147, 12046, 29, 1, 28, 220, 226, 12046, 28, 3760, 715, 234, 12046, 29, 1, 29, 55, 29, 29, 0, 1, 29, 10, 1, 0, 1],
   [130387, 131848, 0, 781, 1, 100934, 14831, 31, 3003, 11, 100934, 14831, 31, 231, 66, 1, 7348, 241, 48917, 276, 100970, 66, 18866, 31, 4420, 11, 791, 1531, 14831, 32, 286, 3003, 11, 1001, 1, 11, 1, 100970, 14831, 1, 286, 11, 7073, 1001, 1, 1, 3003, 5456, 48917, 285, 1001, 1531, 18866, 32, 1, 31, 286, 276, 18866, 31, 5456, 1001, 285, 18866, 32, 1, 32, 66, 32, 32, 0, 1, 32, 11, 1, 0, 1]]

def look (m i : ℕ) : ℕ := (tb.getD m []).getD i 0

def CT (m : ℕ) : Prop := ∀ i, i < 77 → cnt m i = look m i

theorem ex_iff (i : ℕ) (hi : i < 77) : (∃ q, S i q) ↔ SL i ≠ [] := by
  constructor
  · rintro ⟨q, hq⟩ h
    have := (S_iff i hi _).1 hq
    rw [h] at this; simp at this
  · intro h
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ h
    refine ⟨dec t, ?_⟩
    unfold S
    rw [enc_dec t (check_lt i hi t ht)]; exact (S_iff i hi t).2 ht

theorem ct0_check : ∀ i, i < 77 → (SL i ≠ [] ↔ look 0 i = 1) := by decide +kernel

theorem look0 : ∀ i, i < 77 → look 0 i ≤ 1 := by decide +kernel

theorem CT0 : CT 0 := by
  intro i hi
  unfold cnt
  rw [W_zero]
  split_ifs with h
  · exact ((ct0_check i hi).1 ((ex_iff i hi).1 h)).symm
  · have h1 : look 0 i ≠ 1 := fun h1 => h ((ex_iff i hi).2 ((ct0_check i hi).2 h1))
    have := look0 i hi
    omega

theorem tstep (m : ℕ) (hm : ∀ i, i < 77 → look (m + 1) i = ∑ b0 : Fin 2, ∑ b1 : Fin 2, ∑ b2 : Fin 2, look m (sg i (encX ![b0, b1, b2])))
    (h : CT m) : CT (m + 1) := by
  intro i hi
  rw [cnt_succ m i hi, hm i hi, ← sum_row (fun b => look m (sg i (encX b)))]
  exact Finset.sum_congr rfl fun b _ => h _ (check_sg i hi _ (encX_lt b))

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

theorem rec_base : ∀ i, i < 77 → look 10 i + 36 * look 8 i + 126 * look 6 i + 84 * look 4 i + 9 * look 2 i = 9 * look 9 i + 84 * look 7 i + 126 * look 5 i + 36 * look 3 i + look 1 i := by decide +kernel

theorem crec (m : ℕ) : ∀ i, i < 77 → cnt (m + 10) i + 36 * cnt (m + 8) i + 126 * cnt (m + 6) i + 84 * cnt (m + 4) i + 9 * cnt (m + 2) i = 9 * cnt (m + 9) i + 84 * cnt (m + 7) i + 126 * cnt (m + 5) i + 36 * cnt (m + 3) i + cnt (m + 1) i := by
  induction m with
  | zero =>
    intro i hi
    simp only [Nat.zero_add]
    rw [CT1 i hi, CT2 i hi, CT3 i hi, CT4 i hi, CT5 i hi, CT6 i hi, CT7 i hi, CT8 i hi, CT9 i hi, CT10 i hi]
    exact rec_base i hi
  | succ m ih =>
    intro i hi
    rw [show m + 1 + 1 = m + 1 + 1 from by omega, show m + 1 + 2 = m + 2 + 1 from by omega, show m + 1 + 3 = m + 3 + 1 from by omega, show m + 1 + 4 = m + 4 + 1 from by omega, show m + 1 + 5 = m + 5 + 1 from by omega, show m + 1 + 6 = m + 6 + 1 from by omega, show m + 1 + 7 = m + 7 + 1 from by omega, show m + 1 + 8 = m + 8 + 1 from by omega, show m + 1 + 9 = m + 9 + 1 from by omega, show m + 1 + 10 = m + 10 + 1 from by omega]
    simp only [cnt_succ _ i hi, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => ih _ (check_sg i hi _ (encX_lt b))

theorem S0_eq : (fun q => q = q0) = S 0 := by
  funext q
  apply propext
  revert q
  refine forall_st ?_
  unfold S
  decide +kernel

theorem a_cnt (n : ℕ) (hn : 1 ≤ n) : a n = cnt n 0 := by
  rw [a_W n hn, S0_eq]; rfl

theorem val1 : a 1 = 7 := by rw [a_cnt 1 (by norm_num), CT1 0 (by norm_num)]; rfl

theorem val2 : a 2 = 33 := by rw [a_cnt 2 (by norm_num), CT2 0 (by norm_num)]; rfl

theorem val3 : a 3 = 145 := by rw [a_cnt 3 (by norm_num), CT3 0 (by norm_num)]; rfl

theorem val4 : a 4 = 545 := by rw [a_cnt 4 (by norm_num), CT4 0 (by norm_num)]; rfl

theorem val5 : a 5 = 1770 := by rw [a_cnt 5 (by norm_num), CT5 0 (by norm_num)]; rfl

theorem val6 : a 6 = 5052 := by rw [a_cnt 6 (by norm_num), CT6 0 (by norm_num)]; rfl

theorem val7 : a 7 = 12910 := by rw [a_cnt 7 (by norm_num), CT7 0 (by norm_num)]; rfl

theorem val8 : a 8 = 30055 := by rw [a_cnt 8 (by norm_num), CT8 0 (by norm_num)]; rfl

theorem val9 : a 9 = 64701 := by rw [a_cnt 9 (by norm_num), CT9 0 (by norm_num)]; rfl

theorem val10 : a 10 = 130387 := by rw [a_cnt 10 (by norm_num), CT10 0 (by norm_num)]; rfl

theorem val0 : a 0 = 0 := rfl

theorem recurrence (n : ℕ) (hn : 9 < n) : (a n : ℤ) = 9 * (a (n - 1) : ℤ) - 36 * (a (n - 2) : ℤ) + 84 * (a (n - 3) : ℤ) - 126 * (a (n - 4) : ℤ) + 126 * (a (n - 5) : ℤ) - 84 * (a (n - 6) : ℤ) + 36 * (a (n - 7) : ℤ) - 9 * (a (n - 8) : ℤ) + (a (n - 9) : ℤ) := by
  rcases Nat.lt_or_ge n 10 with h | h
  · omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    have hc := crec m 0 (by norm_num)
    simp only [show m + 10 - 1 = m + 9 from by omega, show m + 10 - 2 = m + 8 from by omega, show m + 10 - 3 = m + 7 from by omega, show m + 10 - 4 = m + 6 from by omega, show m + 10 - 5 = m + 5 from by omega, show m + 10 - 6 = m + 4 from by omega, show m + 10 - 7 = m + 3 from by omega, show m + 10 - 8 = m + 2 from by omega, show m + 10 - 9 = m + 1 from by omega]
    rw [a_cnt (m + 10) (by omega), a_cnt (m + 9) (by omega), a_cnt (m + 8) (by omega), a_cnt (m + 7) (by omega), a_cnt (m + 6) (by omega), a_cnt (m + 5) (by omega), a_cnt (m + 4) (by omega), a_cnt (m + 3) (by omega), a_cnt (m + 2) (by omega), a_cnt (m + 1) (by omega)]
    have hz := congrArg (Nat.cast : ℕ → ℤ) hc
    push_cast at hz
    linarith

theorem gf :
    (PowerSeries.mk fun n => (a n : ℚ)) * (1 - PowerSeries.X) ^ 9 =
      PowerSeries.X * (7 - 30 * PowerSeries.X + 100 * PowerSeries.X ^ 2 - 160 * PowerSeries.X ^ 3 + 195 * PowerSeries.X ^ 4 - 162 * PowerSeries.X ^ 5 + 82 * PowerSeries.X ^ 6 - 23 * PowerSeries.X ^ 7 + 3 * PowerSeries.X ^ 8) := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  have e1 : A * (1 - X) ^ 9 = A - C (9 : ℚ) * (A * X ^ 1) + C (36 : ℚ) * (A * X ^ 2) - C (84 : ℚ) * (A * X ^ 3) + C (126 : ℚ) * (A * X ^ 4) - C (126 : ℚ) * (A * X ^ 5) + C (84 : ℚ) * (A * X ^ 6) - C (36 : ℚ) * (A * X ^ 7) + C (9 : ℚ) * (A * X ^ 8) - (A * X ^ 9) := by
    simp only [map_ofNat]; ring
  have e2 : (PowerSeries.X * (7 - 30 * PowerSeries.X + 100 * PowerSeries.X ^ 2 - 160 * PowerSeries.X ^ 3 + 195 * PowerSeries.X ^ 4 - 162 * PowerSeries.X ^ 5 + 82 * PowerSeries.X ^ 6 - 23 * PowerSeries.X ^ 7 + 3 * PowerSeries.X ^ 8) : ℚ⟦X⟧) = X ^ 1 * C (7 : ℚ) - X ^ 2 * C (30 : ℚ) + X ^ 3 * C (100 : ℚ) - X ^ 4 * C (160 : ℚ) + X ^ 5 * C (195 : ℚ) - X ^ 6 * C (162 : ℚ) + X ^ 7 * C (82 : ℚ) - X ^ 8 * C (23 : ℚ) + X ^ 9 * C (3 : ℚ) := by
    simp only [map_ofNat, map_one]; ring
  rw [e1, e2]
  ext n
  have hc : ∀ k, coeff k A = (a k : ℚ) := fun k => by rw [hA, coeff_mk]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 10 with hn | hn
  · interval_cases n <;> norm_num [val0, val1, val2, val3, val4, val5, val6, val7, val8, val9]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 10 := ⟨n - 10, by omega⟩
    have hr := recurrence (q + 10) (by omega)
    simp only [show q + 10 - 1 = q + 9 by omega, show q + 10 - 2 = q + 8 by omega, show q + 10 - 3 = q + 7 by omega, show q + 10 - 4 = q + 6 by omega, show q + 10 - 5 = q + 5 by omega, show q + 10 - 6 = q + 4 by omega, show q + 10 - 7 = q + 3 by omega, show q + 10 - 8 = q + 2 by omega, show q + 10 - 9 = q + 1 by omega] at hr ⊢
    simp only [show 1 ≤ q + 10 by omega, show 2 ≤ q + 10 by omega, show 3 ≤ q + 10 by omega, show 4 ≤ q + 10 by omega, show 5 ≤ q + 10 by omega, show 6 ≤ q + 10 by omega, show 7 ≤ q + 10 by omega, show 8 ≤ q + 10 by omega, show 9 ≤ q + 10 by omega, show ¬ q + 10 = 0 by omega, show ¬ q + 10 = 1 by omega, show ¬ q + 10 = 2 by omega, show ¬ q + 10 = 3 by omega, show ¬ q + 10 = 4 by omega, show ¬ q + 10 = 5 by omega, show ¬ q + 10 = 6 by omega, show ¬ q + 10 = 7 by omega, show ¬ q + 10 = 8 by omega, show ¬ q + 10 = 9 by omega, if_true, if_false]
    have hq : ((a (q + 10) : ℤ) : ℚ) = _ := congrArg (Int.cast : ℤ → ℚ) hr
    push_cast at hq
    rw [hq]
    ring

theorem conjecture :
    (PowerSeries.mk fun n => (a n : ℚ)) * (1 - PowerSeries.X) ^ 9 =
      PowerSeries.X * (7 - 30 * PowerSeries.X + 100 * PowerSeries.X ^ 2 - 160 * PowerSeries.X ^ 3 + 195 * PowerSeries.X ^ 4 - 162 * PowerSeries.X ^ 5 + 82 * PowerSeries.X ^ 6 - 23 * PowerSeries.X ^ 7 + 3 * PowerSeries.X ^ 8) ∧
    ∀ n : ℕ, 9 < n → (a n : ℤ) = 9 * (a (n - 1) : ℤ) - 36 * (a (n - 2) : ℤ) + 84 * (a (n - 3) : ℤ) - 126 * (a (n - 4) : ℤ) + 126 * (a (n - 5) : ℤ) - 84 * (a (n - 6) : ℤ) + 36 * (a (n - 7) : ℤ) - 9 * (a (n - 8) : ℤ) + (a (n - 9) : ℤ) :=
  ⟨gf, recurrence⟩

end OMA.P_oeis_a225895

theorem OMA.solution : type_of% @OMA.S_oeis_a225895.main :=
  OMA.P_oeis_a225895.conjecture
