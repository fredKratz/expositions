import OMAStatements.S_oeis_a298801
import Mathlib

/-!
# OEIS A298801: the conjectured g.f. and recurrence hold

The first four columns of the triangle A296339 have closed forms (rows `s`, positions `c ≤ 3`):

* column 0: `s`;
* column 1: `s + 1` if `s ≡ 1 (mod 3)`, else `s - 2`;
* column 2: `s - 4` if `s ≡ 1 (mod 3)`, else `s - 1`;
* column 3: `4, 3, 6, 0, 1, 2, 5, 9` for `s = 3..10`, then `s + 1` if `s ≡ 2 (mod 3)`, else `s - 5`.

They are proved together by induction in the order of filling: the closed form `F s c` differs
from the closed form at every earlier cell on the three lines through `(s, c)` (`F_ne`), and
every smaller value occurs at such a cell (`F_ex`, with explicit witnesses). Both facts are
linear arithmetic. The g.f. and the recurrence then follow from the closed form of column 3.
-/

namespace OMA.A298801

open OMA.S_oeis_a298801

/-- Unfolding of the definition. -/
theorem T_eq (s c : ℕ) :
    T s c = sInf {m : ℕ | ∀ s' c' : ℕ, c' ≤ s' → (s' < s ∨ (s' = s ∧ c' < c)) →
      (s' = s ∨ c' = c ∨ s' + c = s + c') → T s' c' ≠ m} := by
  rw [T]

/-- The least-excluded-value characterisation of an entry. -/
theorem T_eq_of (s c v : ℕ)
    (h1 : ∀ s' c' : ℕ, c' ≤ s' → (s' < s ∨ (s' = s ∧ c' < c)) →
      (s' = s ∨ c' = c ∨ s' + c = s + c') → T s' c' ≠ v)
    (h2 : ∀ w : ℕ, w < v → ∃ s' c' : ℕ, c' ≤ s' ∧ (s' < s ∨ (s' = s ∧ c' < c)) ∧
      (s' = s ∨ c' = c ∨ s' + c = s + c') ∧ T s' c' = w) :
    T s c = v := by
  rw [T_eq]
  have hne : Set.Nonempty {m : ℕ | ∀ s' c' : ℕ, c' ≤ s' → (s' < s ∨ (s' = s ∧ c' < c)) →
      (s' = s ∨ c' = c ∨ s' + c = s + c') → T s' c' ≠ m} := ⟨v, h1⟩
  apply le_antisymm
  · exact Nat.sInf_le h1
  · refine le_csInf hne ?_
    intro m hm
    have hm' : ∀ s' c' : ℕ, c' ≤ s' → (s' < s ∨ (s' = s ∧ c' < c)) →
        (s' = s ∨ c' = c ∨ s' + c = s + c') → T s' c' ≠ m := hm
    by_contra hlt
    obtain ⟨s', c', a1, a2, a3, a4⟩ := h2 m (by omega)
    exact hm' s' c' a1 a2 a3 a4

/-- Column 1. -/
def F1 (s : ℕ) : ℕ := if s % 3 = 1 then s + 1 else s - 2

/-- Column 2. -/
def F2 (s : ℕ) : ℕ := if s % 3 = 1 then s - 4 else s - 1

/-- Column 3. -/
def F3 (s : ℕ) : ℕ :=
  if s ≤ 3 then 4 else if s ≤ 4 then 3 else if s ≤ 5 then 6 else if s ≤ 6 then 0
  else if s ≤ 7 then 1 else if s ≤ 8 then 2 else if s ≤ 9 then 5 else if s ≤ 10 then 9
  else if s % 3 = 2 then s + 1 else s - 5

/-- The closed form of columns 0 to 3. -/
def F (s c : ℕ) : ℕ :=
  if c = 0 then s else if c = 1 then F1 s else if c = 2 then F2 s else F3 s

theorem F_0 (s : ℕ) : F s 0 = s := by simp [F]
theorem F_1 (s : ℕ) : F s 1 = F1 s := by simp [F]
theorem F_2 (s : ℕ) : F s 2 = F2 s := by simp [F]
theorem F_3 (s : ℕ) : F s 3 = F3 s := by simp [F]

/-- Row of column 1 holding the value `w`. -/
def G1 (w : ℕ) : ℕ := if w % 3 = 2 then w - 1 else w + 2

/-- Row of column 2 holding the value `w`. -/
def G2 (w : ℕ) : ℕ := if w % 3 = 0 then w + 4 else w + 1

/-- Row of column 3 holding the value `w`. -/
def G3 (w : ℕ) : ℕ :=
  if w ≤ 0 then 6 else if w ≤ 1 then 7 else if w ≤ 2 then 8 else if w ≤ 3 then 4
  else if w ≤ 4 then 3 else if w ≤ 5 then 9 else if w ≤ 6 then 5 else if w = 9 then 10
  else if w % 3 = 0 then w - 1 else w + 5

theorem F1_spec (s : ℕ) : (s % 3 = 1 ∧ F1 s = s + 1) ∨ (s % 3 ≠ 1 ∧ F1 s = s - 2) := by
  unfold F1
  split_ifs <;> omega

theorem F2_spec (s : ℕ) : (s % 3 = 1 ∧ F2 s = s - 4) ∨ (s % 3 ≠ 1 ∧ F2 s = s - 1) := by
  unfold F2
  split_ifs <;> omega

theorem F3_spec (s : ℕ) :
    (s ≤ 3 ∧ F3 s = 4) ∨ (s = 4 ∧ F3 s = 3) ∨ (s = 5 ∧ F3 s = 6) ∨ (s = 6 ∧ F3 s = 0) ∨
    (s = 7 ∧ F3 s = 1) ∨ (s = 8 ∧ F3 s = 2) ∨ (s = 9 ∧ F3 s = 5) ∨ (s = 10 ∧ F3 s = 9) ∨
    (11 ≤ s ∧ s % 3 = 2 ∧ F3 s = s + 1) ∨ (11 ≤ s ∧ s % 3 ≠ 2 ∧ F3 s = s - 5) := by
  unfold F3
  split_ifs <;> omega

theorem G1_spec (w : ℕ) : (w % 3 = 2 ∧ G1 w = w - 1) ∨ (w % 3 ≠ 2 ∧ G1 w = w + 2) := by
  unfold G1
  split_ifs <;> omega

theorem G2_spec (w : ℕ) : (w % 3 = 0 ∧ G2 w = w + 4) ∨ (w % 3 ≠ 0 ∧ G2 w = w + 1) := by
  unfold G2
  split_ifs <;> omega

theorem G3_spec (w : ℕ) :
    (w = 0 ∧ G3 w = 6) ∨ (w = 1 ∧ G3 w = 7) ∨ (w = 2 ∧ G3 w = 8) ∨ (w = 3 ∧ G3 w = 4) ∨
    (w = 4 ∧ G3 w = 3) ∨ (w = 5 ∧ G3 w = 9) ∨ (w = 6 ∧ G3 w = 5) ∨ (w = 9 ∧ G3 w = 10) ∨
    (7 ≤ w ∧ w ≠ 9 ∧ w % 3 = 0 ∧ G3 w = w - 1) ∨ (7 ≤ w ∧ w % 3 ≠ 0 ∧ G3 w = w + 5) := by
  unfold G3
  split_ifs <;> omega

theorem F3_big (s : ℕ) (h : 11 ≤ s) :
    (s % 3 = 2 ∧ F3 s = s + 1) ∨ (s % 3 ≠ 2 ∧ F3 s = s - 5) := by
  have := F3_spec s
  omega

theorem G3_big (w : ℕ) (h : 10 ≤ w) :
    (w % 3 = 0 ∧ G3 w = w - 1) ∨ (w % 3 ≠ 0 ∧ G3 w = w + 5) := by
  have := G3_spec w
  omega

theorem G3_F3_small : ∀ s < 14, 3 ≤ s → G3 (F3 s) = s := by decide +kernel

/-- `G3` inverts `F3` on the rows of column 3. -/
theorem G3_F3 (s : ℕ) (h : 3 ≤ s) : G3 (F3 s) = s := by
  by_cases hs : s < 14
  · exact G3_F3_small s hs h
  · have f := F3_big s (by omega)
    have g := G3_big (F3 s) (by omega)
    omega

theorem ne10 (s : ℕ) (h : 1 ≤ s) : s ≠ F1 s ∧ s - 1 ≠ F1 s := by
  have := F1_spec s
  omega

theorem ne11 (s s' : ℕ) (h : s' < s) (h' : 1 ≤ s') : F1 s' ≠ F1 s := by
  have := F1_spec s
  have := F1_spec s'
  omega

theorem ne20 (s : ℕ) (h : 2 ≤ s) : s ≠ F2 s ∧ s - 2 ≠ F2 s := by
  have := F2_spec s
  omega

theorem ne21 (s : ℕ) (h : 2 ≤ s) : F1 s ≠ F2 s ∧ F1 (s - 1) ≠ F2 s := by
  have := F2_spec s
  have := F1_spec s
  have := F1_spec (s - 1)
  omega

theorem ne22 (s s' : ℕ) (h : s' < s) (h' : 2 ≤ s') : F2 s' ≠ F2 s := by
  have := F2_spec s
  have := F2_spec s'
  omega

theorem ne30 (s : ℕ) (h : 3 ≤ s) : s ≠ F3 s ∧ s - 3 ≠ F3 s := by
  have := F3_spec s
  omega

theorem ne31 (s : ℕ) (h : 3 ≤ s) : F1 s ≠ F3 s ∧ F1 (s - 2) ≠ F3 s := by
  have e1 := F1_spec s
  have e2 := F1_spec (s - 2)
  rcases F3_spec s with f | f | f | f | f | f | f | f | f | f <;> omega

theorem ne32 (s : ℕ) (h : 3 ≤ s) : F2 s ≠ F3 s ∧ F2 (s - 1) ≠ F3 s := by
  have e1 := F2_spec s
  have e2 := F2_spec (s - 1)
  rcases F3_spec s with f | f | f | f | f | f | f | f | f | f <;> omega

theorem ne33 (s s' : ℕ) (h : s' < s) (h' : 3 ≤ s') : F3 s' ≠ F3 s := by
  intro e
  have g1 := G3_F3 s' h'
  have g2 := G3_F3 s (by omega)
  rw [e] at g1
  omega

/-- The closed form never repeats a value of an earlier cell on a line through `(s, c)`. -/
theorem F_ne (s c s' c' : ℕ) (hc3 : c ≤ 3) (hcs : c ≤ s) (h1 : c' ≤ s')
    (h2 : s' < s ∨ (s' = s ∧ c' < c)) (h3 : s' = s ∨ c' = c ∨ s' + c = s + c') :
    F s' c' ≠ F s c := by
  have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · have hc' : c' = 0 := by omega
    subst hc'
    simp only [F_0]
    omega
  · have hc' : c' = 0 ∨ c' = 1 := by omega
    rcases hc' with rfl | rfl
    · simp only [F_0, F_1]
      have := ne10 s hcs
      omega
    · simp only [F_1]
      exact ne11 s s' (by omega) h1
  · have hc' : c' = 0 ∨ c' = 1 ∨ c' = 2 := by omega
    rcases hc' with rfl | rfl | rfl
    · simp only [F_0, F_2]
      have := ne20 s hcs
      omega
    · simp only [F_1, F_2]
      have := ne21 s hcs
      have hs' : s' = s ∨ s' = s - 1 := by omega
      rcases hs' with e | e
      · rw [e]; exact this.1
      · rw [e]; exact this.2
    · simp only [F_2]
      exact ne22 s s' (by omega) h1
  · have hc' : c' = 0 ∨ c' = 1 ∨ c' = 2 ∨ c' = 3 := by omega
    rcases hc' with rfl | rfl | rfl | rfl
    · simp only [F_0, F_3]
      have := ne30 s hcs
      omega
    · simp only [F_1, F_3]
      have := ne31 s hcs
      have hs' : s' = s ∨ s' = s - 2 := by omega
      rcases hs' with e | e
      · rw [e]; exact this.1
      · rw [e]; exact this.2
    · simp only [F_2, F_3]
      have := ne32 s hcs
      have hs' : s' = s ∨ s' = s - 1 := by omega
      rcases hs' with e | e
      · rw [e]; exact this.1
      · rw [e]; exact this.2
    · simp only [F_3]
      exact ne33 s s' (by omega) h1

/-- Column 1: every value below the closed form is present on a line. -/
theorem ex1 (s w : ℕ) (hs : 1 ≤ s) (hw : w < F1 s) :
    (1 ≤ G1 w ∧ G1 w < s ∧ F1 (G1 w) = w) ∨ s = w ∨ s - 1 = w := by
  have e1 := F1_spec s
  have e2 := G1_spec w
  have e3 := F1_spec (G1 w)
  omega

/-- Column 2: every value below the closed form is present on a line. -/
theorem ex2 (s w : ℕ) (hs : 2 ≤ s) (hw : w < F2 s) :
    (2 ≤ G2 w ∧ G2 w < s ∧ F2 (G2 w) = w) ∨ s = w ∨ F1 s = w ∨ F1 (s - 1) = w ∨ s - 2 = w := by
  have e1 := F2_spec s
  have e2 := G2_spec w
  have e3 := F2_spec (G2 w)
  have e4 := F1_spec s
  have e5 := F1_spec (s - 1)
  omega

/-- The cells on the lines through `(s, 3)` that can hold the value `w`. -/
def D3 (s w : ℕ) : Prop :=
  (3 ≤ G3 w ∧ G3 w < s ∧ F3 (G3 w) = w) ∨ s = w ∨ F1 s = w ∨ F2 s = w ∨ F2 (s - 1) = w ∨
    F1 (s - 2) = w ∨ s - 3 = w

instance (s w : ℕ) : Decidable (D3 s w) := by
  unfold D3
  infer_instance

theorem ex3_small : ∀ s < 14, ∀ w < 16, 3 ≤ s → w < F3 s → D3 s w := by decide +kernel

theorem ex3_w : ∀ w < 10, 3 ≤ G3 w ∧ G3 w < 14 ∧ F3 (G3 w) = w := by decide +kernel

theorem F3_G3_big (w : ℕ) (h : 10 ≤ w) : 11 ≤ G3 w ∧ F3 (G3 w) = w := by
  have g := G3_big w h
  have f := F3_big (G3 w) (by omega)
  omega

/-- Column 3: every value below the closed form is present on a line. -/
theorem ex3 (s w : ℕ) (hs : 3 ≤ s) (hw : w < F3 s) :
    (3 ≤ G3 w ∧ G3 w < s ∧ F3 (G3 w) = w) ∨ s = w ∨ F1 s = w ∨ F2 s = w ∨ F2 (s - 1) = w ∨
      F1 (s - 2) = w ∨ s - 3 = w := by
  by_cases hs14 : s < 14
  · have hw' : w < 16 := by
      have := F3_spec s
      omega
    exact ex3_small s hs14 w hw' hs hw
  · by_cases hw10 : w < 10
    · have := ex3_w w hw10
      exact Or.inl ⟨this.1, by omega, this.2.2⟩
    · have fg := F3_G3_big w (by omega)
      by_cases hlt : G3 w < s
      · exact Or.inl ⟨by omega, hlt, fg.2⟩
      · have f := F3_big s (by omega)
        have g := G3_big w (by omega)
        have e2 := F2_spec s
        have e4 := F1_spec (s - 2)
        have key : s = w ∨ F2 s = w ∨ F1 (s - 2) = w ∨ s - 3 = w := by
          rcases f with f | f <;> rcases g with g | g <;> omega
        rcases key with k | k | k | k
        · exact Or.inr (Or.inl k)
        · exact Or.inr (Or.inr (Or.inr (Or.inl k)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl k)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr k)))))

/-- Every value below the closed form occurs at an earlier cell on a line through `(s, c)`. -/
theorem F_ex (s c w : ℕ) (hc3 : c ≤ 3) (hcs : c ≤ s) (hw : w < F s c) :
    ∃ s' c' : ℕ, c' ≤ s' ∧ (s' < s ∨ (s' = s ∧ c' < c)) ∧
      (s' = s ∨ c' = c ∨ s' + c = s + c') ∧ F s' c' = w := by
  have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · rw [F_0] at hw
    exact ⟨w, 0, by omega, by omega, by omega, F_0 w⟩
  · rw [F_1] at hw
    rcases ex1 s w hcs hw with ⟨g1, g2, g3⟩ | h | h
    · exact ⟨G1 w, 1, g1, Or.inl g2, Or.inr (Or.inl rfl), by rw [F_1]; exact g3⟩
    · exact ⟨s, 0, by omega, Or.inr ⟨rfl, by omega⟩, Or.inl rfl, by rw [F_0]; exact h⟩
    · exact ⟨s - 1, 0, by omega, Or.inl (by omega), Or.inr (Or.inr (by omega)),
        by rw [F_0]; exact h⟩
  · rw [F_2] at hw
    rcases ex2 s w hcs hw with ⟨g1, g2, g3⟩ | h | h | h | h
    · exact ⟨G2 w, 2, g1, Or.inl g2, Or.inr (Or.inl rfl), by rw [F_2]; exact g3⟩
    · exact ⟨s, 0, by omega, Or.inr ⟨rfl, by omega⟩, Or.inl rfl, by rw [F_0]; exact h⟩
    · exact ⟨s, 1, by omega, Or.inr ⟨rfl, by omega⟩, Or.inl rfl, by rw [F_1]; exact h⟩
    · exact ⟨s - 1, 1, by omega, Or.inl (by omega), Or.inr (Or.inr (by omega)),
        by rw [F_1]; exact h⟩
    · exact ⟨s - 2, 0, by omega, Or.inl (by omega), Or.inr (Or.inr (by omega)),
        by rw [F_0]; exact h⟩
  · rw [F_3] at hw
    rcases ex3 s w hcs hw with ⟨g1, g2, g3⟩ | h | h | h | h | h | h
    · exact ⟨G3 w, 3, g1, Or.inl g2, Or.inr (Or.inl rfl), by rw [F_3]; exact g3⟩
    · exact ⟨s, 0, by omega, Or.inr ⟨rfl, by omega⟩, Or.inl rfl, by rw [F_0]; exact h⟩
    · exact ⟨s, 1, by omega, Or.inr ⟨rfl, by omega⟩, Or.inl rfl, by rw [F_1]; exact h⟩
    · exact ⟨s, 2, by omega, Or.inr ⟨rfl, by omega⟩, Or.inl rfl, by rw [F_2]; exact h⟩
    · exact ⟨s - 1, 2, by omega, Or.inl (by omega), Or.inr (Or.inr (by omega)),
        by rw [F_2]; exact h⟩
    · exact ⟨s - 2, 1, by omega, Or.inl (by omega), Or.inr (Or.inr (by omega)),
        by rw [F_1]; exact h⟩
    · exact ⟨s - 3, 0, by omega, Or.inl (by omega), Or.inr (Or.inr (by omega)),
        by rw [F_0]; exact h⟩

/-- The first four columns of the triangle are given by the closed form. -/
theorem T_F : ∀ s c : ℕ, c ≤ 3 → c ≤ s → T s c = F s c := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ihc =>
      intro hc3 hcs
      have key : ∀ s' c' : ℕ, c' ≤ s' → (s' < s ∨ (s' = s ∧ c' < c)) →
          (s' = s ∨ c' = c ∨ s' + c = s + c') → T s' c' = F s' c' := by
        intro s' c' h1 h2 h3
        rcases h2 with h | ⟨h, h'⟩
        · exact ih s' h c' (by omega) h1
        · rw [h]
          exact ihc c' h' (by omega) (by omega)
      apply T_eq_of
      · intro s' c' h1 h2 h3
        rw [key s' c' h1 h2 h3]
        exact F_ne s c s' c' hc3 hcs h1 h2 h3
      · intro w hw
        obtain ⟨s', c', h1, h2, h3, h4⟩ := F_ex s c w hc3 hcs hw
        exact ⟨s', c', h1, h2, h3, by rw [key s' c' h1 h2 h3]; exact h4⟩

/-- A298801 in closed form. -/
theorem a_eq (n : ℕ) : a n = F3 (n + 3) := by
  show T (n + 3) 3 = F3 (n + 3)
  rw [T_F (n + 3) 3 (le_refl 3) (by omega), F_3]

/-- Controls: the entry's first listed terms, from the definition. -/
theorem controls :
    a 0 = 4 ∧ a 1 = 3 ∧ a 2 = 6 ∧ a 3 = 0 ∧ a 4 = 1 ∧ a 5 = 2 ∧ a 6 = 5 ∧ a 7 = 9 ∧
    a 8 = 12 ∧ a 9 = 7 ∧ a 10 = 8 ∧ a 11 = 15 ∧ a 12 = 10 ∧ a 13 = 11 ∧ a 14 = 18 := by
  simp only [a_eq]
  decide

/-- The terms from `n = 8` on. -/
theorem a_spec (n : ℕ) (hn : 8 ≤ n) :
    (n % 3 = 2 ∧ a n = n + 4) ∨ (n % 3 ≠ 2 ∧ a n = n - 2) := by
  rw [a_eq]
  have := F3_spec (n + 3)
  omega

/-- The conjectured recurrence. -/
theorem recurrence (n : ℕ) (hn : 11 < n) : (a n : ℤ) = a (n - 1) + a (n - 3) - a (n - 4) := by
  have e0 := a_spec n (by omega)
  have e1 := a_spec (n - 1) (by omega)
  have e3 := a_spec (n - 3) (by omega)
  have e4 := a_spec (n - 4) (by omega)
  omega

end OMA.A298801

open OMA.S_oeis_a298801 OMA.A298801 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a298801.main := by
  refine ⟨?_, recurrence⟩
  have hq : ∀ S : PowerSeries ℚ, S * ((1 - X) ^ 2 * (1 + X + X ^ 2)) =
      S - S * X ^ 1 - S * X ^ 3 + S * X ^ 4 := by
    intro S; ring
  have hr : ((4 : PowerSeries ℚ) - X + 3 * X ^ 2 - 10 * X ^ 3 + 2 * X ^ 4 - 2 * X ^ 5 +
      9 * X ^ 6 + 3 * X ^ 7 + 2 * X ^ 8 - 8 * X ^ 9 - 3 * X ^ 10 + 4 * X ^ 11) =
      C (4 : ℚ) - X ^ 1 + C (3 : ℚ) * X ^ 2 - C (10 : ℚ) * X ^ 3 + C (2 : ℚ) * X ^ 4 -
      C (2 : ℚ) * X ^ 5 + C (9 : ℚ) * X ^ 6 + C (3 : ℚ) * X ^ 7 + C (2 : ℚ) * X ^ 8 -
      C (8 : ℚ) * X ^ 9 - C (3 : ℚ) * X ^ 10 + C (4 : ℚ) * X ^ 11 := by
    simp only [map_ofNat]; ring
  rw [hq, hr]
  ext n
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_C]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -, -, -⟩ := controls
  by_cases hn : n < 12
  · interval_cases n <;> norm_num [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  · have c1 : 1 ≤ n := by omega
    have c2 : 2 ≤ n := by omega
    have c3 : 3 ≤ n := by omega
    have c4 : 4 ≤ n := by omega
    have c5 : 5 ≤ n := by omega
    have c6 : 6 ≤ n := by omega
    have c7 : 7 ≤ n := by omega
    have c8 : 8 ≤ n := by omega
    have c9 : 9 ≤ n := by omega
    have c10 : 10 ≤ n := by omega
    have c11 : 11 ≤ n := by omega
    have n0 : ¬ n = 0 := by omega
    have n1 : ¬ n = 1 := by omega
    have d2 : ¬ n - 2 = 0 := by omega
    have d3 : ¬ n - 3 = 0 := by omega
    have d4 : ¬ n - 4 = 0 := by omega
    have d5 : ¬ n - 5 = 0 := by omega
    have d6 : ¬ n - 6 = 0 := by omega
    have d7 : ¬ n - 7 = 0 := by omega
    have d8 : ¬ n - 8 = 0 := by omega
    have d9 : ¬ n - 9 = 0 := by omega
    have d10 : ¬ n - 10 = 0 := by omega
    have d11 : ¬ n - 11 = 0 := by omega
    have hrec := congrArg (Int.cast : ℤ → ℚ) (recurrence n (by omega))
    push_cast at hrec
    simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, n0, n1,
      d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, if_true, if_false]
    linarith
