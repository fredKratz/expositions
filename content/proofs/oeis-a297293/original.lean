-- Proof copied from the merged proof of the identical statement oeis-a297292 (namespaces renamed).
import OMAStatements.S_oeis_a297293
import Mathlib

/-!
# A297292: the bounds of Kimberling for the system of three complementary equations

Write e(i) = c(i) - 5i and, for j >= 1, o(j) = b(2j-1) - 5j. Block j consists of the steps 2j and
2j+1. Before block j (j >= 2) the placed numbers are: every number below 5j; the number
5j + o(j) (the last b, carried over from block j-1); and the values c(i), j <= i <= 2j-1, with
c(i) in 5i, ..., 5i+4. So the numbers 5j, ..., 5j+9 that are placed are 5j + o(j), c(j) =
5j + e(j) and c(j+1) = 5j + 5 + e(j+1), and the configuration (o(j), e(j), e(j+1)) determines
the two steps of the block: `tab` gives a(2j), b(2j), a(2j+1), b(2j+1) minus 5j (lemma
`block`, using the row conditions `RowOK` checked by `decide`). The bounds for n = 2j, 2j+1 and
the values e(2j), e(2j+1), o(j+1) follow from the row.

Only 16 configurations occur. This is proved with two finite relations, read off from the
table: H between the configuration of block i and e(i+2), and V between the configuration of
block i and o(2i). The configurations of the blocks 2k and 2k+1 and the carry o(2k+2) are
functions of the configuration of block k, e(k+2) and o(2k), and a finite check
(`closure_fin`) shows that H and V are inherited. The induction runs over the blocks, starting
from block 1 (steps 2 and 3), whose configuration (1, 3, 0) also follows the table; the
invariant at block 2 is checked from the first four steps.
-/

namespace OMA.S_oeis_a297293

/-- The offsets (a(2j), b(2j), a(2j+1), b(2j+1)) - 5j for the configuration (o, e, e1). -/
def tab : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, 1, 2 => (2, 4, 3, 5)
  | 0, 1, 3 => (2, 4, 3, 5)
  | 0, 1, 4 => (2, 4, 3, 5)
  | 0, 2, 0 => (1, 3, 4, 6)
  | 0, 2, 3 => (1, 3, 4, 6)
  | 0, 3, 0 => (1, 4, 2, 6)
  | 0, 3, 1 => (1, 4, 2, 5)
  | 0, 3, 4 => (1, 4, 2, 5)
  | 0, 4, 1 => (1, 3, 2, 5)
  | 1, 0, 1 => (2, 4, 3, 5)
  | 1, 0, 2 => (2, 4, 3, 5)
  | 1, 0, 3 => (2, 4, 3, 5)
  | 1, 0, 4 => (2, 4, 3, 5)
  | 1, 3, 0 => (0, 2, 4, 6)
  | 1, 3, 4 => (0, 2, 4, 6)
  | 1, 4, 1 => (0, 2, 3, 5)
  | _, _, _ => (0, 0, 0, 0)

/-- The configurations that occur. -/
def inS : ℕ → ℕ → ℕ → Bool
  | 0, 1, 2 => true
  | 0, 1, 3 => true
  | 0, 1, 4 => true
  | 0, 2, 0 => true
  | 0, 2, 3 => true
  | 0, 3, 0 => true
  | 0, 3, 1 => true
  | 0, 3, 4 => true
  | 0, 4, 1 => true
  | 1, 0, 1 => true
  | 1, 0, 2 => true
  | 1, 0, 3 => true
  | 1, 0, 4 => true
  | 1, 3, 0 => true
  | 1, 3, 4 => true
  | 1, 4, 1 => true
  | _, _, _ => false

/-- Relation between the configuration of block i and the value e(i+2). -/
def inH : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, 1, 2, 0 => true
  | 0, 1, 2, 3 => true
  | 0, 1, 3, 0 => true
  | 0, 1, 3, 1 => true
  | 0, 1, 4, 1 => true
  | 0, 2, 0, 4 => true
  | 0, 2, 3, 0 => true
  | 0, 2, 3, 4 => true
  | 0, 3, 0, 1 => true
  | 0, 3, 0, 2 => true
  | 0, 3, 0, 4 => true
  | 0, 3, 1, 4 => true
  | 0, 3, 4, 1 => true
  | 0, 4, 1, 2 => true
  | 0, 4, 1, 3 => true
  | 0, 4, 1, 4 => true
  | 1, 0, 1, 4 => true
  | 1, 0, 2, 0 => true
  | 1, 0, 3, 0 => true
  | 1, 0, 3, 4 => true
  | 1, 0, 4, 1 => true
  | 1, 3, 0, 3 => true
  | 1, 3, 4, 1 => true
  | 1, 4, 1, 2 => true
  | _, _, _, _ => false

/-- Relation between the configuration of block i and the carry o(2i). -/
def inV : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, 1, 2, 0 => true
  | 0, 1, 3, 0 => true
  | 0, 1, 4, 0 => true
  | 0, 2, 0, 0 => true
  | 0, 2, 3, 0 => true
  | 0, 3, 0, 0 => true
  | 0, 3, 1, 0 => true
  | 0, 3, 4, 0 => true
  | 0, 4, 1, 0 => true
  | 1, 0, 1, 0 => true
  | 1, 0, 2, 0 => true
  | 1, 0, 3, 0 => true
  | 1, 0, 4, 0 => true
  | 1, 0, 4, 1 => true
  | 1, 3, 0, 1 => true
  | 1, 3, 4, 1 => true
  | 1, 4, 1, 1 => true
  | _, _, _, _ => false

def X0 (o e e1 : ℕ) : ℕ := (tab o e e1).1
def Y0 (o e e1 : ℕ) : ℕ := (tab o e e1).2.1
def X1 (o e e1 : ℕ) : ℕ := (tab o e e1).2.2.1
def Y1 (o e e1 : ℕ) : ℕ := (tab o e e1).2.2.2
/-- e(2j) as a function of the configuration of block j. -/
def out0 (o e e1 : ℕ) : ℕ := X0 o e e1 + Y0 o e e1 - 2
/-- e(2j+1) as a function of the configuration of block j. -/
def out1 (o e e1 : ℕ) : ℕ := X1 o e e1 + Y1 o e e1 - 7
/-- The carry o(j+1) as a function of the configuration of block j. -/
def carry (o e e1 : ℕ) : ℕ := Y1 o e e1 - 5

/-- The offsets in the window 5j, ..., 5j+9 that are placed before block j. -/
def Pl (o e e1 t : ℕ) : Prop := t = o ∨ t = e ∨ t = 5 + e1

instance (o e e1 t : ℕ) : Decidable (Pl o e e1 t) := by unfold Pl; infer_instance

/-- The conditions on one row of the table that make the two steps of block j come out as in
the table, and give the bounds. -/
def RowOK (o e e1 x0 y0 x1 y1 : ℕ) : Prop :=
  ((∀ t < x0, Pl o e e1 t) ∧ ¬ Pl o e e1 x0 ∧ x0 + 2 ≤ y0 ∧ ¬ Pl o e e1 y0 ∧
    (∀ t < y0, x0 + 2 ≤ t → Pl o e e1 t)) ∧
  ((∀ t < x1, Pl o e e1 t ∨ t = x0 ∨ t = y0) ∧ ¬ (Pl o e e1 x1 ∨ x1 = x0 ∨ x1 = y0) ∧
    x1 + 2 ≤ y1 ∧ ¬ (Pl o e e1 y1 ∨ y1 = x0 ∨ y1 = y0 ∨ y1 = x1) ∧
    (∀ t < y1, x1 + 2 ≤ t → Pl o e e1 t ∨ t = x0 ∨ t = y0 ∨ t = x1)) ∧
  (∀ t < 5, Pl o e e1 t ∨ t = x0 ∨ t = y0 ∨ t = x1) ∧
  (x0 ≤ 2 ∧ 2 ≤ y0 ∧ y0 ≤ 4 ∧ 2 ≤ x1 ∧ x1 ≤ 4 ∧ 5 ≤ y1 ∧ y1 ≤ 6 ∧
    2 ≤ x0 + y0 ∧ x0 + y0 ≤ 6 ∧ 7 ≤ x1 + y1 ∧ x1 + y1 ≤ 11)

instance (o e e1 x0 y0 x1 y1 : ℕ) : Decidable (RowOK o e e1 x0 y0 x1 y1) := by
  unfold RowOK; infer_instance

lemma rowOK_fin : ∀ o : Fin 2, ∀ e e1 : Fin 5, inS o e e1 = true →
    RowOK o e e1 (X0 o e e1) (Y0 o e e1) (X1 o e e1) (Y1 o e e1) := by decide

lemma hS_fin : ∀ o : Fin 2, ∀ e e1 e2 : Fin 5, inH o e e1 e2 = true →
    inS o e e1 = true ∧ carry o e e1 < 2 ∧ inS (carry o e e1) e1 e2 = true := by decide

lemma closure_fin : ∀ o : Fin 2, ∀ e e1 e2 : Fin 5, ∀ op : Fin 2,
    inH o e e1 e2 = true → inV o e e1 op = true →
    inH op (out0 o e e1) (out1 o e e1) (out0 (carry o e e1) e1 e2) = true ∧
    inH (carry op (out0 o e e1) (out1 o e e1)) (out1 o e e1) (out0 (carry o e e1) e1 e2)
      (out1 (carry o e e1) e1 e2) = true ∧
    inV (carry o e e1) e1 e2
      (carry (carry op (out0 o e e1) (out1 o e e1)) (out1 o e e1) (out0 (carry o e e1) e1 e2))
      = true := by decide


lemma rowOK (o e e1 : ℕ) (ho : o < 2) (he : e < 5) (he1 : e1 < 5) (h : inS o e e1 = true) :
    RowOK o e e1 (X0 o e e1) (Y0 o e e1) (X1 o e e1) (Y1 o e e1) :=
  rowOK_fin ⟨o, ho⟩ ⟨e, he⟩ ⟨e1, he1⟩ h

lemma hS (o e e1 e2 : ℕ) (ho : o < 2) (he : e < 5) (he1 : e1 < 5) (he2 : e2 < 5)
    (h : inH o e e1 e2 = true) :
    inS o e e1 = true ∧ carry o e e1 < 2 ∧ inS (carry o e e1) e1 e2 = true :=
  hS_fin ⟨o, ho⟩ ⟨e, he⟩ ⟨e1, he1⟩ ⟨e2, he2⟩ h

lemma closure (o e e1 e2 op : ℕ) (ho : o < 2) (he : e < 5) (he1 : e1 < 5) (he2 : e2 < 5)
    (hop : op < 2) (hH : inH o e e1 e2 = true) (hV : inV o e e1 op = true) :
    inH op (out0 o e e1) (out1 o e e1) (out0 (carry o e e1) e1 e2) = true ∧
    inH (carry op (out0 o e e1) (out1 o e e1)) (out1 o e e1) (out0 (carry o e e1) e1 e2)
      (out1 (carry o e e1) e1 e2) = true ∧
    inV (carry o e e1) e1 e2
      (carry (carry op (out0 o e e1) (out1 o e e1)) (out1 o e e1) (out0 (carry o e e1) e1 e2))
      = true :=
  closure_fin ⟨o, ho⟩ ⟨e, he⟩ ⟨e1, he1⟩ ⟨e2, he2⟩ ⟨op, hop⟩ hH hV

lemma lnf_eq (s : Finset ℕ) (t m : ℕ) (hm : t ≤ m) (hns : m ∉ s)
    (hall : ∀ k, t ≤ k → k < m → k ∈ s) : leastNewFrom s t = m := by
  unfold leastNewFrom
  apply le_antisymm
  · exact Nat.sInf_le ⟨hm, hns⟩
  · refine le_csInf ⟨m, hm, hns⟩ ?_
    rintro k ⟨hk, hks⟩
    by_contra hlt
    exact hks (hall k hk (by omega))

lemma state_succ (n : ℕ) : state (n + 1) = step (state n).2.2.2 := rfl

lemma step_eq (U : Finset ℕ) (x y : ℕ) (h1 : leastNewFrom U 1 = x)
    (h2 : leastNewFrom (insert x U) (x + 2) = y) :
    step U = (x, y, x + y - 2, insert (x + y - 2) (insert y (insert x U))) := by
  unfold step; simp only [h1, h2]

/-- The two steps of block j, from the configuration (o, e, e1) of the window 5j, ..., 5j+9. -/
lemma block (j m o e e1 : ℕ) (hj : 2 ≤ j) (hm : m + 1 = 2 * j)
    (ho : o < 2) (he : e < 5) (he1 : e1 < 5) (hSc : inS o e e1 = true)
    (low : ∀ k, 0 < k → k < 5 * j → k ∈ (state m).2.2.2)
    (win : ∀ t, t ≤ 9 → (5 * j + t ∈ (state m).2.2.2 ↔ Pl o e e1 t)) :
    a (m + 1) = 5 * j + X0 o e e1 ∧ b (m + 1) = 5 * j + Y0 o e e1 ∧
    c (m + 1) = 10 * j + X0 o e e1 + Y0 o e e1 - 2 ∧
    a (m + 2) = 5 * j + X1 o e e1 ∧ b (m + 2) = 5 * j + Y1 o e e1 ∧
    c (m + 2) = 10 * j + X1 o e e1 + Y1 o e e1 - 2 ∧
    (state (m + 2)).2.2.2 = insert (c (m + 2)) (insert (b (m + 2)) (insert (a (m + 2))
      (insert (c (m + 1)) (insert (b (m + 1)) (insert (a (m + 1)) (state m).2.2.2))))) := by
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, ⟨d1, d2, d3, d4, d5⟩, -, f1, f2, f3, f4, f5, f6, f7, f8, f9,
    f10, f11⟩ := rowOK o e e1 ho he he1 hSc
  generalize X0 o e e1 = x0 at *
  generalize Y0 o e e1 = y0 at *
  generalize X1 o e e1 = x1 at *
  generalize Y1 o e e1 = y1 at *
  generalize hU : (state m).2.2.2 = U at low win
  have mem_of : ∀ k t, k = 5 * j + t → t ≤ 9 → Pl o e e1 t → k ∈ U := by
    rintro k t rfl ht hp; exact (win t ht).2 hp
  have hA0 : leastNewFrom U 1 = 5 * j + x0 := by
    apply lnf_eq _ _ _ (by omega)
    · rw [win x0 (by omega)]; exact c2
    · intro k hk1 hk2
      by_cases hk : k < 5 * j
      · exact low k (by omega) hk
      · exact mem_of k (k - 5 * j) (by omega) (by omega) (c1 _ (by omega))
  have hB0 : leastNewFrom (insert (5 * j + x0) U) (5 * j + x0 + 2) = 5 * j + y0 := by
    apply lnf_eq _ _ _ (by omega)
    · rw [Finset.mem_insert, not_or]
      exact ⟨by omega, by rw [win y0 (by omega)]; exact c4⟩
    · intro k hk1 hk2
      exact Finset.mem_insert_of_mem
        (mem_of k (k - 5 * j) (by omega) (by omega) (c5 _ (by omega) (by omega)))
  have hs1 : state (m + 1) = (5 * j + x0, 5 * j + y0, 5 * j + x0 + (5 * j + y0) - 2,
      insert (5 * j + x0 + (5 * j + y0) - 2) (insert (5 * j + y0) (insert (5 * j + x0) U))) := by
    rw [state_succ, hU]; exact step_eq _ _ _ hA0 hB0
  generalize hU1 : insert (5 * j + x0 + (5 * j + y0) - 2) (insert (5 * j + y0)
    (insert (5 * j + x0) U)) = U1 at hs1
  have low1 : ∀ k, 0 < k → k < 5 * j → k ∈ U1 := by
    intro k h1 h2; rw [← hU1]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (low k h1 h2)))
  have win1 : ∀ t, t ≤ 9 → (5 * j + t ∈ U1 ↔ Pl o e e1 t ∨ t = x0 ∨ t = y0) := by
    intro t ht
    rw [← hU1]
    simp only [Finset.mem_insert, win t ht]
    constructor
    · rintro (h | h | h | h)
      · omega
      · exact Or.inr (Or.inr (by omega))
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inl h
    · rintro (h | h | h)
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inl (by omega))
  have mem1 : ∀ k t, k = 5 * j + t → t ≤ 9 → (Pl o e e1 t ∨ t = x0 ∨ t = y0) → k ∈ U1 := by
    rintro k t rfl ht hp; exact (win1 t ht).2 hp
  have hA1 : leastNewFrom U1 1 = 5 * j + x1 := by
    apply lnf_eq _ _ _ (by omega)
    · rw [win1 x1 (by omega)]; exact d2
    · intro k hk1 hk2
      by_cases hk : k < 5 * j
      · exact low1 k (by omega) hk
      · exact mem1 k (k - 5 * j) (by omega) (by omega) (d1 _ (by omega))
  have hB1 : leastNewFrom (insert (5 * j + x1) U1) (5 * j + x1 + 2) = 5 * j + y1 := by
    apply lnf_eq _ _ _ (by omega)
    · rw [Finset.mem_insert, not_or]
      refine ⟨by omega, ?_⟩
      rw [win1 y1 (by omega)]
      intro h; exact d4 (by tauto)
    · intro k hk1 hk2
      apply Finset.mem_insert_of_mem
      apply mem1 k (k - 5 * j) (by omega) (by omega)
      rcases d5 (k - 5 * j) (by omega) (by omega) with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · omega
  have hs2 : state (m + 2) = (5 * j + x1, 5 * j + y1, 5 * j + x1 + (5 * j + y1) - 2,
      insert (5 * j + x1 + (5 * j + y1) - 2) (insert (5 * j + y1) (insert (5 * j + x1) U1))) := by
    rw [state_succ, hs1]; exact step_eq _ _ _ hA1 hB1
  have ea1 : a (m + 1) = 5 * j + x0 := by unfold a; rw [hs1]
  have eb1 : b (m + 1) = 5 * j + y0 := by unfold b; rw [hs1]
  have ec1 : c (m + 1) = 5 * j + x0 + (5 * j + y0) - 2 := by unfold c; rw [hs1]
  have ea2 : a (m + 2) = 5 * j + x1 := by unfold a; rw [hs2]
  have eb2 : b (m + 2) = 5 * j + y1 := by unfold b; rw [hs2]
  have ec2 : c (m + 2) = 5 * j + x1 + (5 * j + y1) - 2 := by unfold c; rw [hs2]
  refine ⟨ea1, eb1, by rw [ec1]; omega, ea2, eb2, by rw [ec2]; omega, ?_⟩
  rw [hs2, ea2, eb2, ec2, ← hU1, ea1, eb1, ec1]

/-- e(i) = c(i) - 5i. -/
noncomputable def ee (i : ℕ) : ℕ := c i - 5 * i
/-- o(j) = b(2j-1) - 5j, the carry into block j. -/
noncomputable def oo (j : ℕ) : ℕ := b (2 * j - 1) - 5 * j

/-- The conjectured bounds at n, in the natural numbers. -/
def Bnd (n : ℕ) : Prop :=
  2 * a n ≤ 5 * n + 4 ∧ 5 * n + 4 ≤ 2 * a n + 5 ∧ 2 * b n ≤ 5 * n + 8 ∧
  5 * n + 8 ≤ 2 * b n + 4 ∧ 5 * n ≤ c n ∧ c n ≤ 5 * n + 4

lemma ee_def (i : ℕ) : ee i = c i - 5 * i := rfl
lemma oo_def (j : ℕ) : oo j = b (2 * j - 1) - 5 * j := rfl

lemma ee_spec (i : ℕ) (h : Bnd i) : c i = 5 * i + ee i ∧ ee i < 5 := by
  unfold Bnd at h; unfold ee; omega

lemma oo_spec (j : ℕ) (hj : 1 ≤ j) (h : Bnd (2 * j - 1)) : b (2 * j - 1) = 5 * j + oo j ∧ oo j < 2 := by
  unfold Bnd at h; unfold oo; omega

/-- The invariant before block j. -/
def Inv (j : ℕ) : Prop :=
  (∀ k, k ∈ (state (2 * j - 1)).2.2.2 ↔
    (0 < k ∧ k < 5 * j) ∨ k = 5 * j + oo j ∨ ∃ i, j ≤ i ∧ i ≤ 2 * j - 1 ∧ k = c i) ∧
  (∀ n, n ≤ 2 * j - 1 → Bnd n) ∧
  (∀ i, 1 ≤ i → i < j → inH (oo i) (ee i) (ee (i + 1)) (ee (i + 2)) = true) ∧
  (∀ i, 1 ≤ i → 2 * i ≤ j → inV (oo i) (ee i) (ee (i + 1)) (oo (2 * i)) = true) ∧
  (∀ k, 1 ≤ k → k < j → ee (2 * k) = out0 (oo k) (ee k) (ee (k + 1)) ∧
    ee (2 * k + 1) = out1 (oo k) (ee k) (ee (k + 1)) ∧
    oo (k + 1) = carry (oo k) (ee k) (ee (k + 1)))

lemma inv_step (j : ℕ) (hj : 2 ≤ j) (h : Inv j) : Inv (j + 1) := by
  obtain ⟨hU, hB, hH, hV, hD⟩ := h
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = 2 * j := ⟨2 * j - 1, by omega⟩
  have hm' : 2 * j - 1 = m := by omega
  rw [hm'] at hU hB
  have eS : ∀ i, i ≤ m → c i = 5 * i + ee i ∧ ee i < 5 := fun i hi => ee_spec i (hB i hi)
  have oS : ∀ i, 1 ≤ i → i ≤ j → b (2 * i - 1) = 5 * i + oo i ∧ oo i < 2 :=
    fun i h1 h2 => oo_spec i h1 (hB _ (by omega))
  -- the configuration of block j
  have hoj := (oS j (by omega) le_rfl).2
  have hej := (eS j (by omega)).2
  have hej1 := (eS (j + 1) (by omega)).2
  have hSj : inS (oo j) (ee j) (ee (j + 1)) = true := by
    have h1 := hH (j - 1) (by omega) (by omega)
    have h2 := (hD (j - 1) (by omega) (by omega)).2.2
    rw [show j - 1 + 1 = j by omega] at h1 h2
    rw [show j - 1 + 2 = j + 1 by omega] at h1
    have := (hS _ _ _ _ (oS (j - 1) (by omega) (by omega)).2 (eS (j - 1) (by omega)).2 hej hej1
      h1).2.2
    rwa [← h2] at this
  have low : ∀ k, 0 < k → k < 5 * j → k ∈ (state m).2.2.2 :=
    fun k h1 h2 => (hU k).2 (Or.inl ⟨h1, h2⟩)
  have win : ∀ t, t ≤ 9 → (5 * j + t ∈ (state m).2.2.2 ↔ Pl (oo j) (ee j) (ee (j + 1)) t) := by
    intro t ht
    rw [hU]
    have cj := (eS j (by omega)).1
    have cj1 := (eS (j + 1) (by omega)).1
    unfold Pl
    constructor
    · rintro (⟨h1, h2⟩ | h | ⟨i, hi1, hi2, hk⟩)
      · omega
      · left; omega
      · have ci := eS i hi2
        rcases (show i = j ∨ i = j + 1 ∨ j + 2 ≤ i by omega) with rfl | rfl | hi
        · right; left; omega
        · right; right; omega
        · omega
    · rintro (h | h | h)
      · right; left; omega
      · right; right; exact ⟨j, le_rfl, by omega, by omega⟩
      · right; right; exact ⟨j + 1, by omega, by omega, by omega⟩
  obtain ⟨ea1, eb1, ec1, ea2, eb2, ec2, hs⟩ :=
    block j m (oo j) (ee j) (ee (j + 1)) hj hm hoj hej hej1 hSj low win
  obtain ⟨-, -, hfill, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ :=
    rowOK (oo j) (ee j) (ee (j + 1)) hoj hej hej1 hSj
  have hm2 : 2 * (j + 1) - 1 = m + 2 := by omega
  have eob : oo (j + 1) = Y1 (oo j) (ee j) (ee (j + 1)) - 5 := by
    rw [oo_def (j + 1), hm2, eb2]; omega
  -- the new values of block j
  have hDj : ee (2 * j) = out0 (oo j) (ee j) (ee (j + 1)) ∧
      ee (2 * j + 1) = out1 (oo j) (ee j) (ee (j + 1)) ∧
      oo (j + 1) = carry (oo j) (ee j) (ee (j + 1)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [ee_def (2 * j), out0, ← hm, ec1]; omega
    · rw [ee_def (2 * j + 1), out1, show 2 * j + 1 = m + 2 by omega, ec2]; omega
    · rw [eob]; rfl
  have hD' : ∀ k, 1 ≤ k → k ≤ j → ee (2 * k) = out0 (oo k) (ee k) (ee (k + 1)) ∧
      ee (2 * k + 1) = out1 (oo k) (ee k) (ee (k + 1)) ∧
      oo (k + 1) = carry (oo k) (ee k) (ee (k + 1)) := by
    intro k h1 h2
    rcases (show k < j ∨ k = j by omega) with h | rfl
    · exact hD k h1 h
    · exact hDj
  have hB' : ∀ n, n ≤ 2 * (j + 1) - 1 → Bnd n := by
    intro n hn
    rcases (show n ≤ m ∨ n = m + 1 ∨ n = m + 2 by omega) with h | rfl | rfl
    · exact hB n h
    · unfold Bnd; rw [ea1, eb1, ec1]; omega
    · unfold Bnd; rw [ea2, eb2, ec2]; omega
  have eS' : ∀ i, i ≤ m + 2 → ee i < 5 := fun i hi => (ee_spec i (hB' i (by omega))).2
  have oS' : ∀ i, 1 ≤ i → i ≤ j + 1 → oo i < 2 :=
    fun i h1 h2 => (oo_spec i h1 (hB' _ (by omega))).2
  -- the parent block k of block j
  obtain ⟨k, hk⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hHk := hH k hk1 (by omega)
  have hVk := hV k hk1 (by omega)
  obtain ⟨dk0, dk1, dk2⟩ := hD k hk1 (by omega)
  obtain ⟨dl0, dl1, -⟩ := hD' (k + 1) (by omega) (by omega)
  obtain ⟨-, -, d2k⟩ := hD' (2 * k) (by omega) (by omega)
  rw [show k + 1 + 1 = k + 2 from rfl] at dl0 dl1
  have cl := closure (oo k) (ee k) (ee (k + 1)) (ee (k + 2)) (oo (2 * k))
    (oS' k hk1 (by omega)) (eS' k (by omega)) (eS' (k + 1) (by omega)) (eS' (k + 2) (by omega))
    (oS' (2 * k) (by omega) (by omega)) hHk hVk
  rw [← dk0, ← dk1, ← dk2, ← dl0, ← dl1, ← d2k] at cl
  obtain ⟨cl1, cl2, cl3⟩ := cl
  have hHnew : inH (oo j) (ee j) (ee (j + 1)) (ee (j + 2)) = true := by
    rcases hk with hk | hk
    · rw [hk, show 2 * k + 2 = 2 * (k + 1) by ring]; exact cl1
    · rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by ring,
        show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring]; exact cl2
  refine ⟨?_, hB', ?_, ?_, fun k h1 h2 => hD' k h1 (by omega)⟩
  · intro x
    have cj := (eS j (by omega)).1
    rw [hm2, hs]
    simp only [Finset.mem_insert]
    rw [hU x]
    constructor
    · rintro (h | h | h | h | h | h | (⟨h1, h2⟩ | h | ⟨i, hi1, hi2, rfl⟩))
      · exact Or.inr (Or.inr ⟨m + 2, by omega, by omega, h⟩)
      · right; left; rw [h, eb2, eob]; omega
      · left; rw [h, ea2]; omega
      · exact Or.inr (Or.inr ⟨m + 1, by omega, by omega, h⟩)
      · left; rw [h, eb1]; omega
      · left; rw [h, ea1]; omega
      · left; omega
      · left; omega
      · rcases (show i = j ∨ j + 1 ≤ i by omega) with rfl | hi
        · left; omega
        · exact Or.inr (Or.inr ⟨i, hi, by omega, rfl⟩)
    · rintro (⟨h1, h2⟩ | h | ⟨i, hi1, hi2, rfl⟩)
      · by_cases hx : x < 5 * j
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hx⟩))))))
        · rcases hfill (x - 5 * j) (by omega) with hp | hp | hp | hp
          · unfold Pl at hp
            rcases hp with hp | hp | hp
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                (by omega))))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨j, le_rfl, by omega, by omega⟩)))))))
            · have cj1 := (eS (j + 1) (by omega)).1
              omega
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [ea1]; omega))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [eb1]; omega)))))
          · exact Or.inr (Or.inr (Or.inl (by rw [ea2]; omega)))
      · right; left; rw [h, eb2, eob]; omega
      · rcases (show i = m + 2 ∨ i = m + 1 ∨ i ≤ m by omega) with rfl | rfl | hi
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨i, by omega, hi, rfl⟩)))))))
  · intro i h1 h2
    rcases (show i < j ∨ i = j by omega) with h | rfl
    · exact hH i h1 h
    · exact hHnew
  · intro i h1 h2
    rcases (show 2 * i ≤ j ∨ 2 * i = j + 1 by omega) with h | h
    · exact hV i h1 h
    · rcases hk with hk | hk
      · omega
      · have hi : i = k + 1 := by omega
        subst hi
        have e3 := hDj.2.2
        rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by ring] at e3
        rw [show k + 1 + 1 = k + 2 from rfl, e3]
        exact cl3

lemma st0 : state 0 = (1, 3, 2, insert 2 (insert 3 (insert 1 ∅))) := by
  show step ∅ = _
  rw [step_eq _ 1 3 (lnf_eq _ _ _ le_rfl (by simp) (by intro k h1 h2; omega))
    (lnf_eq _ _ _ (by norm_num) (by decide) (by intro k h1 h2; omega))]

lemma st1 : state 1 = (4, 6, 8, insert 8 (insert 6 (insert 4
    (insert 2 (insert 3 (insert 1 ∅)))))) := by
  rw [state_succ, st0]
  rw [step_eq _ 4 6 (lnf_eq _ _ _ (by norm_num) (by decide)
      (by intro k h1 h2; interval_cases k <;> decide))
    (lnf_eq _ _ _ (by norm_num) (by decide) (by intro k h1 h2; omega))]

lemma st2 : state 2 = (5, 7, 10, insert 10 (insert 7 (insert 5 (insert 8 (insert 6 (insert 4
    (insert 2 (insert 3 (insert 1 ∅))))))))) := by
  rw [state_succ, st1]
  rw [step_eq _ 5 7 (lnf_eq _ _ _ (by norm_num) (by decide)
      (by intro k h1 h2; interval_cases k <;> decide))
    (lnf_eq _ _ _ (by norm_num) (by decide) (by intro k h1 h2; omega))]

lemma st3 : state 3 = (9, 11, 18, insert 18 (insert 11 (insert 9 (insert 10 (insert 7
    (insert 5 (insert 8 (insert 6 (insert 4 (insert 2 (insert 3 (insert 1 ∅)))))))))))) := by
  rw [state_succ, st2]
  rw [step_eq _ 9 11 (lnf_eq _ _ _ (by norm_num) (by decide)
      (by intro k h1 h2; interval_cases k <;> decide))
    (lnf_eq _ _ _ (by norm_num) (by decide) (by intro k h1 h2; omega))]

lemma inv_two : Inv 2 := by
  have va : a 0 = 1 ∧ a 1 = 4 ∧ a 2 = 5 ∧ a 3 = 9 := by
    unfold a; rw [st0, st1, st2, st3]; decide
  have vb : b 0 = 3 ∧ b 1 = 6 ∧ b 2 = 7 ∧ b 3 = 11 := by
    unfold b; rw [st0, st1, st2, st3]; decide
  have vc : c 0 = 2 ∧ c 1 = 8 ∧ c 2 = 10 ∧ c 3 = 18 := by
    unfold c; rw [st0, st1, st2, st3]; decide
  have vo : oo 1 = 1 ∧ oo 2 = 1 := by
    unfold oo; exact ⟨by rw [show 2 * 1 - 1 = 1 from rfl, vb.2.1],
      by rw [show 2 * 2 - 1 = 3 from rfl, vb.2.2.2]⟩
  have ve : ee 1 = 3 ∧ ee 2 = 0 ∧ ee 3 = 3 := by
    unfold ee; rw [vc.2.1, vc.2.2.1, vc.2.2.2]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have hex : (∃ i, 2 ≤ i ∧ i ≤ 2 * 2 - 1 ∧ k = c i) ↔ (k = 10 ∨ k = 18) := by
      constructor
      · rintro ⟨i, h1, h2, rfl⟩
        interval_cases i
        · exact Or.inl vc.2.2.1
        · exact Or.inr vc.2.2.2
      · rintro (rfl | rfl)
        · exact ⟨2, le_rfl, by norm_num, vc.2.2.1.symm⟩
        · exact ⟨3, by norm_num, by norm_num, vc.2.2.2.symm⟩
    rw [hex, vo.2, show 2 * 2 - 1 = 3 from rfl, st3]
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
    constructor <;> intro h <;> omega
  · intro n hn
    obtain ⟨a0, a1, a2, a3⟩ := va
    obtain ⟨b0, b1, b2, b3⟩ := vb
    obtain ⟨c0, c1, c2, c3⟩ := vc
    unfold Bnd
    interval_cases n <;> simp only [a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3] <;> omega
  · intro i h1 h2
    obtain rfl : i = 1 := by omega
    rw [vo.1, ve.1, ve.2.1, ve.2.2]; decide
  · intro i h1 h2
    obtain rfl : i = 1 := by omega
    rw [vo.1, ve.1, ve.2.1, vo.2]; decide
  · intro k h1 h2
    obtain rfl : k = 1 := by omega
    rw [vo.1, ve.1, ve.2.1, ve.2.2, vo.2]; decide

lemma inv_all (j : ℕ) (hj : 2 ≤ j) : Inv j := by
  induction j, hj using Nat.le_induction with
  | base => exact inv_two
  | succ j hj ih => exact inv_step j hj ih

lemma bounds (n : ℕ) : Bnd n := (inv_all (n + 2) (by omega)).2.1 n (by omega)

end OMA.S_oeis_a297293

theorem OMA.solution : type_of% @OMA.S_oeis_a297293.main := by
  intro n
  have h := OMA.S_oeis_a297293.bounds n
  unfold OMA.S_oeis_a297293.Bnd at h
  omega
