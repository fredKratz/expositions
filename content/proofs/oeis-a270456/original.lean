import OMAStatements.S_oeis_a270456
import Mathlib

namespace CAOEISA270456Aux
open OMA.S_oeis_a270456

lemma cell_succ' (code t : ℕ) (i j : ℤ) : cell code (t + 1) i j =
    code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat)) := by
  rw [cell]

def G (t : ℕ) (i j : ℤ) : Prop :=
  (((t : ℤ) % 2 = 0 ∧ ((i + j ≤ (t : ℤ) ∧ i - j ≤ (t : ℤ) ∧ j - i ≤ (t : ℤ) ∧ -i - j ≤ (t : ℤ)) ∧ (i + j + (t : ℤ)) % 2 = 0)) ∨ ((t : ℤ) % 2 = 1 ∧ ¬ ((i + j ≤ (t : ℤ) ∧ i - j ≤ (t : ℤ) ∧ j - i ≤ (t : ℤ) ∧ -i - j ≤ (t : ℤ)) ∧ (i + j + (t : ℤ)) % 2 = 0)))

private lemma ct {t : ℕ} (ih : ∀ (i j : ℤ), cell 163 t i j = true ↔ G t i j) {i j : ℤ}
    (h : G t i j) : cell 163 t i j = true :=
  (ih i j).mpr h

private lemma cf {t : ℕ} (ih : ∀ (i j : ℤ), cell 163 t i j = true ↔ G t i j) {i j : ℤ}
    (h : ¬ G t i j) : cell 163 t i j = false :=
  Bool.eq_false_iff.mpr fun hc => h ((ih i j).mp hc)
private lemma f0 (t : ℕ) (i j : ℤ) (ih : ∀ (i j : ℤ), cell 163 t i j = true ↔ G t i j)
    (h0 : G t i j) (h1 : ¬ G t (i + 1) j) (h2 : ¬ G t (i - 1) j) (h3 : ¬ G t i (j + 1)) (h4 : ¬ G t i (j - 1)) :
    cell 163 (t + 1) i j = Nat.testBit 163 (1) := by
  rw [cell_succ', ct ih h0, cf ih h1, cf ih h2, cf ih h3, cf ih h4]
  rfl

private lemma f1 (t : ℕ) (i j : ℤ) (ih : ∀ (i j : ℤ), cell 163 t i j = true ↔ G t i j)
    (h0 : ¬ G t i j) (h1 : ¬ G t (i + 1) j) (h2 : ¬ G t (i - 1) j) (h3 : ¬ G t i (j + 1)) (h4 : ¬ G t i (j - 1)) :
    cell 163 (t + 1) i j = Nat.testBit 163 (0) := by
  rw [cell_succ', cf ih h0, cf ih h1, cf ih h2, cf ih h3, cf ih h4]
  rfl

private lemma f2 (t : ℕ) (i j : ℤ) (ih : ∀ (i j : ℤ), cell 163 t i j = true ↔ G t i j)
    (h0 : ¬ G t i j) (h1 : G t (i + 1) j) (h2 : G t (i - 1) j) (h3 : G t i (j + 1)) (h4 : G t i (j - 1)) :
    cell 163 (t + 1) i j = Nat.testBit 163 (8) := by
  rw [cell_succ', cf ih h0, ct ih h1, ct ih h2, ct ih h3, ct ih h4]
  rfl

private lemma f3 (t : ℕ) (i j : ℤ) (ih : ∀ (i j : ℤ), cell 163 t i j = true ↔ G t i j)
    (h0 : ¬ G t i j) (h1 : ¬ G t (i + 1) j) (h2 : G t (i - 1) j) (h3 : ¬ G t i (j + 1)) (h4 : G t i (j - 1)) :
    cell 163 (t + 1) i j = Nat.testBit 163 (4) := by
  rw [cell_succ', cf ih h0, cf ih h1, ct ih h2, cf ih h3, ct ih h4]
  rfl

private lemma f4 (t : ℕ) (i j : ℤ) (ih : ∀ (i j : ℤ), cell 163 t i j = true ↔ G t i j)
    (h0 : ¬ G t i j) (h1 : ¬ G t (i + 1) j) (h2 : G t (i - 1) j) (h3 : ¬ G t i (j + 1)) (h4 : ¬ G t i (j - 1)) :
    cell 163 (t + 1) i j = Nat.testBit 163 (2) := by
  rw [cell_succ', cf ih h0, cf ih h1, ct ih h2, cf ih h3, cf ih h4]
  rfl

private lemma f5 (t : ℕ) (i j : ℤ) (ih : ∀ (i j : ℤ), cell 163 t i j = true ↔ G t i j)
    (h0 : ¬ G t i j) (h1 : ¬ G t (i + 1) j) (h2 : G t (i - 1) j) (h3 : G t i (j + 1)) (h4 : ¬ G t i (j - 1)) :
    cell 163 (t + 1) i j = Nat.testBit 163 (4) := by
  rw [cell_succ', cf ih h0, cf ih h1, ct ih h2, ct ih h3, cf ih h4]
  rfl

private lemma f6 (t : ℕ) (i j : ℤ) (ih : ∀ (i j : ℤ), cell 163 t i j = true ↔ G t i j)
    (h0 : ¬ G t i j) (h1 : ¬ G t (i + 1) j) (h2 : ¬ G t (i - 1) j) (h3 : ¬ G t i (j + 1)) (h4 : G t i (j - 1)) :
    cell 163 (t + 1) i j = Nat.testBit 163 (2) := by
  rw [cell_succ', cf ih h0, cf ih h1, cf ih h2, cf ih h3, ct ih h4]
  rfl

private lemma f7 (t : ℕ) (i j : ℤ) (ih : ∀ (i j : ℤ), cell 163 t i j = true ↔ G t i j)
    (h0 : ¬ G t i j) (h1 : ¬ G t (i + 1) j) (h2 : ¬ G t (i - 1) j) (h3 : G t i (j + 1)) (h4 : ¬ G t i (j - 1)) :
    cell 163 (t + 1) i j = Nat.testBit 163 (2) := by
  rw [cell_succ', cf ih h0, cf ih h1, cf ih h2, ct ih h3, cf ih h4]
  rfl

private lemma f8 (t : ℕ) (i j : ℤ) (ih : ∀ (i j : ℤ), cell 163 t i j = true ↔ G t i j)
    (h0 : ¬ G t i j) (h1 : G t (i + 1) j) (h2 : ¬ G t (i - 1) j) (h3 : ¬ G t i (j + 1)) (h4 : G t i (j - 1)) :
    cell 163 (t + 1) i j = Nat.testBit 163 (4) := by
  rw [cell_succ', cf ih h0, ct ih h1, cf ih h2, cf ih h3, ct ih h4]
  rfl

private lemma f9 (t : ℕ) (i j : ℤ) (ih : ∀ (i j : ℤ), cell 163 t i j = true ↔ G t i j)
    (h0 : ¬ G t i j) (h1 : G t (i + 1) j) (h2 : ¬ G t (i - 1) j) (h3 : ¬ G t i (j + 1)) (h4 : ¬ G t i (j - 1)) :
    cell 163 (t + 1) i j = Nat.testBit 163 (2) := by
  rw [cell_succ', cf ih h0, ct ih h1, cf ih h2, cf ih h3, cf ih h4]
  rfl

private lemma f10 (t : ℕ) (i j : ℤ) (ih : ∀ (i j : ℤ), cell 163 t i j = true ↔ G t i j)
    (h0 : ¬ G t i j) (h1 : G t (i + 1) j) (h2 : ¬ G t (i - 1) j) (h3 : G t i (j + 1)) (h4 : ¬ G t i (j - 1)) :
    cell 163 (t + 1) i j = Nat.testBit 163 (4) := by
  rw [cell_succ', cf ih h0, ct ih h1, cf ih h2, ct ih h3, cf ih h4]
  rfl

private lemma f11 (t : ℕ) (i j : ℤ) (ih : ∀ (i j : ℤ), cell 163 t i j = true ↔ G t i j)
    (h0 : G t i j) (h1 : G t (i + 1) j) (h2 : G t (i - 1) j) (h3 : G t i (j + 1)) (h4 : G t i (j - 1)) :
    cell 163 (t + 1) i j = Nat.testBit 163 (9) := by
  rw [cell_succ', ct ih h0, ct ih h1, ct ih h2, ct ih h3, ct ih h4]
  rfl

private lemma f12 (t : ℕ) (i j : ℤ) (ih : ∀ (i j : ℤ), cell 163 t i j = true ↔ G t i j)
    (h0 : G t i j) (h1 : G t (i + 1) j) (h2 : ¬ G t (i - 1) j) (h3 : G t i (j + 1)) (h4 : ¬ G t i (j - 1)) :
    cell 163 (t + 1) i j = Nat.testBit 163 (5) := by
  rw [cell_succ', ct ih h0, ct ih h1, cf ih h2, ct ih h3, cf ih h4]
  rfl

private lemma f13 (t : ℕ) (i j : ℤ) (ih : ∀ (i j : ℤ), cell 163 t i j = true ↔ G t i j)
    (h0 : G t i j) (h1 : G t (i + 1) j) (h2 : ¬ G t (i - 1) j) (h3 : G t i (j + 1)) (h4 : G t i (j - 1)) :
    cell 163 (t + 1) i j = Nat.testBit 163 (7) := by
  rw [cell_succ', ct ih h0, ct ih h1, cf ih h2, ct ih h3, ct ih h4]
  rfl

private lemma f14 (t : ℕ) (i j : ℤ) (ih : ∀ (i j : ℤ), cell 163 t i j = true ↔ G t i j)
    (h0 : G t i j) (h1 : G t (i + 1) j) (h2 : ¬ G t (i - 1) j) (h3 : ¬ G t i (j + 1)) (h4 : G t i (j - 1)) :
    cell 163 (t + 1) i j = Nat.testBit 163 (5) := by
  rw [cell_succ', ct ih h0, ct ih h1, cf ih h2, cf ih h3, ct ih h4]
  rfl

private lemma f15 (t : ℕ) (i j : ℤ) (ih : ∀ (i j : ℤ), cell 163 t i j = true ↔ G t i j)
    (h0 : G t i j) (h1 : G t (i + 1) j) (h2 : G t (i - 1) j) (h3 : G t i (j + 1)) (h4 : ¬ G t i (j - 1)) :
    cell 163 (t + 1) i j = Nat.testBit 163 (7) := by
  rw [cell_succ', ct ih h0, ct ih h1, ct ih h2, ct ih h3, cf ih h4]
  rfl

private lemma f16 (t : ℕ) (i j : ℤ) (ih : ∀ (i j : ℤ), cell 163 t i j = true ↔ G t i j)
    (h0 : G t i j) (h1 : G t (i + 1) j) (h2 : G t (i - 1) j) (h3 : ¬ G t i (j + 1)) (h4 : G t i (j - 1)) :
    cell 163 (t + 1) i j = Nat.testBit 163 (7) := by
  rw [cell_succ', ct ih h0, ct ih h1, ct ih h2, cf ih h3, ct ih h4]
  rfl

private lemma f17 (t : ℕ) (i j : ℤ) (ih : ∀ (i j : ℤ), cell 163 t i j = true ↔ G t i j)
    (h0 : G t i j) (h1 : ¬ G t (i + 1) j) (h2 : G t (i - 1) j) (h3 : G t i (j + 1)) (h4 : ¬ G t i (j - 1)) :
    cell 163 (t + 1) i j = Nat.testBit 163 (5) := by
  rw [cell_succ', ct ih h0, cf ih h1, ct ih h2, ct ih h3, cf ih h4]
  rfl

private lemma f18 (t : ℕ) (i j : ℤ) (ih : ∀ (i j : ℤ), cell 163 t i j = true ↔ G t i j)
    (h0 : G t i j) (h1 : ¬ G t (i + 1) j) (h2 : G t (i - 1) j) (h3 : G t i (j + 1)) (h4 : G t i (j - 1)) :
    cell 163 (t + 1) i j = Nat.testBit 163 (7) := by
  rw [cell_succ', ct ih h0, cf ih h1, ct ih h2, ct ih h3, ct ih h4]
  rfl

private lemma f19 (t : ℕ) (i j : ℤ) (ih : ∀ (i j : ℤ), cell 163 t i j = true ↔ G t i j)
    (h0 : G t i j) (h1 : ¬ G t (i + 1) j) (h2 : G t (i - 1) j) (h3 : ¬ G t i (j + 1)) (h4 : G t i (j - 1)) :
    cell 163 (t + 1) i j = Nat.testBit 163 (5) := by
  rw [cell_succ', ct ih h0, cf ih h1, ct ih h2, cf ih h3, ct ih h4]
  rfl


set_option maxHeartbeats 4000000 in
lemma cell_iff : ∀ (t : ℕ) (i j : ℤ), cell 163 t i j = true ↔ G t i j := by
  intro t
  induction t with
  | zero =>
    intro i j
    rw [cell]
    simp only [decide_eq_true_eq]
    unfold G
    omega
  | succ t ih =>
    intro i j
    rcases (by omega : (t : ℤ) % 2 = 0 ∨ (t : ℤ) % 2 = 1) with ht | ht
    · rcases (by omega : (i + j + (t : ℤ)) % 2 = 0 ∨ (i + j + (t : ℤ)) % 2 = 1) with hc | hc
      · rcases (by omega : 0 < i ∨ i = 0 ∨ i < 0) with hi | hi | hi
        · rcases (by omega : 0 < j ∨ j = 0 ∨ j < 0) with hj | hj | hj
          · rcases (by omega : i + j ≤ (t : ℤ) ∨ i + j ≥ (t : ℤ) + 2) with hr | hr
            · rw [f0 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · rw [f1 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
          · rcases (by omega : i + j ≤ (t : ℤ) ∨ i + j ≥ (t : ℤ) + 2) with hr | hr
            · rw [f0 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · rw [f1 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
          · rcases (by omega : i - j ≤ (t : ℤ) ∨ i - j ≥ (t : ℤ) + 2) with hr | hr
            · rw [f0 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · rw [f1 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
        · rcases (by omega : 0 < j ∨ j = 0 ∨ j < 0) with hj | hj | hj
          · rcases (by omega : i + j ≤ (t : ℤ) ∨ i + j ≥ (t : ℤ) + 2) with hr | hr
            · rw [f0 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · rw [f1 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
          · rcases (by omega : i + j ≤ (t : ℤ) ∨ i + j ≥ (t : ℤ) + 2) with hr | hr
            · rw [f0 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · omega
          · rcases (by omega : i - j ≤ (t : ℤ) ∨ i - j ≥ (t : ℤ) + 2) with hr | hr
            · rw [f0 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · rw [f1 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
        · rcases (by omega : 0 < j ∨ j = 0 ∨ j < 0) with hj | hj | hj
          · rcases (by omega : -i + j ≤ (t : ℤ) ∨ -i + j ≥ (t : ℤ) + 2) with hr | hr
            · rw [f0 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · rw [f1 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
          · rcases (by omega : -i + j ≤ (t : ℤ) ∨ -i + j ≥ (t : ℤ) + 2) with hr | hr
            · rw [f0 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · rw [f1 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
          · rcases (by omega : -i - j ≤ (t : ℤ) ∨ -i - j ≥ (t : ℤ) + 2) with hr | hr
            · rw [f0 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · rw [f1 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
      · rcases (by omega : 0 < i ∨ i = 0 ∨ i < 0) with hi | hi | hi
        · rcases (by omega : 0 < j ∨ j = 0 ∨ j < 0) with hj | hj | hj
          · rcases (by omega : i + j ≤ (t : ℤ) - 1 ∨ i + j = (t : ℤ) + 1 ∨ i + j ≥ (t : ℤ) + 3) with hr | hr | hr
            · rw [f2 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
            · rw [f3 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
            · rw [f1 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
          · rcases (by omega : i + j ≤ (t : ℤ) - 1 ∨ i + j = (t : ℤ) + 1 ∨ i + j ≥ (t : ℤ) + 3) with hr | hr | hr
            · rw [f2 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
            · rw [f4 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
            · rw [f1 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
          · rcases (by omega : i - j ≤ (t : ℤ) - 1 ∨ i - j = (t : ℤ) + 1 ∨ i - j ≥ (t : ℤ) + 3) with hr | hr | hr
            · rw [f2 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
            · rw [f5 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
            · rw [f1 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
        · rcases (by omega : 0 < j ∨ j = 0 ∨ j < 0) with hj | hj | hj
          · rcases (by omega : i + j ≤ (t : ℤ) - 1 ∨ i + j = (t : ℤ) + 1 ∨ i + j ≥ (t : ℤ) + 3) with hr | hr | hr
            · rw [f2 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
            · rw [f6 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
            · rw [f1 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
          · rcases (by omega : i + j ≤ (t : ℤ) - 1 ∨ i + j = (t : ℤ) + 1 ∨ i + j ≥ (t : ℤ) + 3) with hr | hr | hr
            · omega
            · omega
            · omega
          · rcases (by omega : i - j ≤ (t : ℤ) - 1 ∨ i - j = (t : ℤ) + 1 ∨ i - j ≥ (t : ℤ) + 3) with hr | hr | hr
            · rw [f2 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
            · rw [f7 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
            · rw [f1 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
        · rcases (by omega : 0 < j ∨ j = 0 ∨ j < 0) with hj | hj | hj
          · rcases (by omega : -i + j ≤ (t : ℤ) - 1 ∨ -i + j = (t : ℤ) + 1 ∨ -i + j ≥ (t : ℤ) + 3) with hr | hr | hr
            · rw [f2 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
            · rw [f8 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
            · rw [f1 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
          · rcases (by omega : -i + j ≤ (t : ℤ) - 1 ∨ -i + j = (t : ℤ) + 1 ∨ -i + j ≥ (t : ℤ) + 3) with hr | hr | hr
            · rw [f2 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
            · rw [f9 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
            · rw [f1 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
          · rcases (by omega : -i - j ≤ (t : ℤ) - 1 ∨ -i - j = (t : ℤ) + 1 ∨ -i - j ≥ (t : ℤ) + 3) with hr | hr | hr
            · rw [f2 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
            · rw [f10 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
            · rw [f1 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
    · rcases (by omega : (i + j + (t : ℤ)) % 2 = 0 ∨ (i + j + (t : ℤ)) % 2 = 1) with hc | hc
      · rcases (by omega : 0 < i ∨ i = 0 ∨ i < 0) with hi | hi | hi
        · rcases (by omega : 0 < j ∨ j = 0 ∨ j < 0) with hj | hj | hj
          · rcases (by omega : i + j ≤ (t : ℤ) ∨ i + j ≥ (t : ℤ) + 2) with hr | hr
            · rw [f2 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
            · rw [f11 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
          · rcases (by omega : i + j ≤ (t : ℤ) ∨ i + j ≥ (t : ℤ) + 2) with hr | hr
            · rw [f2 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
            · rw [f11 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
          · rcases (by omega : i - j ≤ (t : ℤ) ∨ i - j ≥ (t : ℤ) + 2) with hr | hr
            · rw [f2 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
            · rw [f11 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
        · rcases (by omega : 0 < j ∨ j = 0 ∨ j < 0) with hj | hj | hj
          · rcases (by omega : i + j ≤ (t : ℤ) ∨ i + j ≥ (t : ℤ) + 2) with hr | hr
            · rw [f2 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
            · rw [f11 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
          · rcases (by omega : i + j ≤ (t : ℤ) ∨ i + j ≥ (t : ℤ) + 2) with hr | hr
            · omega
            · omega
          · rcases (by omega : i - j ≤ (t : ℤ) ∨ i - j ≥ (t : ℤ) + 2) with hr | hr
            · rw [f2 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
            · rw [f11 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
        · rcases (by omega : 0 < j ∨ j = 0 ∨ j < 0) with hj | hj | hj
          · rcases (by omega : -i + j ≤ (t : ℤ) ∨ -i + j ≥ (t : ℤ) + 2) with hr | hr
            · rw [f2 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
            · rw [f11 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
          · rcases (by omega : -i + j ≤ (t : ℤ) ∨ -i + j ≥ (t : ℤ) + 2) with hr | hr
            · rw [f2 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
            · rw [f11 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
          · rcases (by omega : -i - j ≤ (t : ℤ) ∨ -i - j ≥ (t : ℤ) + 2) with hr | hr
            · rw [f2 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
            · rw [f11 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
      · rcases (by omega : 0 < i ∨ i = 0 ∨ i < 0) with hi | hi | hi
        · rcases (by omega : 0 < j ∨ j = 0 ∨ j < 0) with hj | hj | hj
          · rcases (by omega : i + j ≤ (t : ℤ) - 1 ∨ i + j = (t : ℤ) + 1 ∨ i + j ≥ (t : ℤ) + 3) with hr | hr | hr
            · rw [f0 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · rw [f12 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · rw [f11 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
          · rcases (by omega : i + j ≤ (t : ℤ) - 1 ∨ i + j = (t : ℤ) + 1 ∨ i + j ≥ (t : ℤ) + 3) with hr | hr | hr
            · rw [f0 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · rw [f13 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · rw [f11 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
          · rcases (by omega : i - j ≤ (t : ℤ) - 1 ∨ i - j = (t : ℤ) + 1 ∨ i - j ≥ (t : ℤ) + 3) with hr | hr | hr
            · rw [f0 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · rw [f14 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · rw [f11 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
        · rcases (by omega : 0 < j ∨ j = 0 ∨ j < 0) with hj | hj | hj
          · rcases (by omega : i + j ≤ (t : ℤ) - 1 ∨ i + j = (t : ℤ) + 1 ∨ i + j ≥ (t : ℤ) + 3) with hr | hr | hr
            · rw [f0 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · rw [f15 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · rw [f11 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
          · rcases (by omega : i + j ≤ (t : ℤ) - 1 ∨ i + j = (t : ℤ) + 1 ∨ i + j ≥ (t : ℤ) + 3) with hr | hr | hr
            · rw [f0 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · omega
            · omega
          · rcases (by omega : i - j ≤ (t : ℤ) - 1 ∨ i - j = (t : ℤ) + 1 ∨ i - j ≥ (t : ℤ) + 3) with hr | hr | hr
            · rw [f0 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · rw [f16 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · rw [f11 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
        · rcases (by omega : 0 < j ∨ j = 0 ∨ j < 0) with hj | hj | hj
          · rcases (by omega : -i + j ≤ (t : ℤ) - 1 ∨ -i + j = (t : ℤ) + 1 ∨ -i + j ≥ (t : ℤ) + 3) with hr | hr | hr
            · rw [f0 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · rw [f17 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · rw [f11 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
          · rcases (by omega : -i + j ≤ (t : ℤ) - 1 ∨ -i + j = (t : ℤ) + 1 ∨ -i + j ≥ (t : ℤ) + 3) with hr | hr | hr
            · rw [f0 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · rw [f18 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · rw [f11 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩
          · rcases (by omega : -i - j ≤ (t : ℤ) - 1 ∨ -i - j = (t : ℤ) + 1 ∨ -i - j ≥ (t : ℤ) + 3) with hr | hr | hr
            · rw [f0 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · rw [f19 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun _ => by unfold G; omega, fun _ => by decide⟩
            · rw [f11 t i j ih (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega) (by unfold G; omega)]
              exact ⟨fun h => absurd h (by decide), fun h => by
              unfold G at h
              omega⟩

lemma diamond_card (t : ℕ) (S : Finset (ℕ × ℕ))
    (hS : ∀ p : ℕ × ℕ, p ∈ S ↔ (p.1 < 2 * t + 1 ∧ p.2 < 2 * t + 1 ∧
      (((p.1 : ℤ) - t) + ((p.2 : ℤ) - t) ≤ t ∧ ((p.1 : ℤ) - t) - ((p.2 : ℤ) - t) ≤ t ∧ ((p.2 : ℤ) - t) - ((p.1 : ℤ) - t) ≤ t ∧ -((p.1 : ℤ) - t) - ((p.2 : ℤ) - t) ≤ t ∧ (((p.1 : ℤ) - t) + ((p.2 : ℤ) - t) + t) % 2 = 0))) :
    S.card = (t + 1) ^ 2 := by
  have h : S.card = ((Finset.range (t + 1)) ×ˢ (Finset.range (t + 1))).card := by
    apply Finset.card_bij' (fun p _ => ((p.1 + p.2 - t) / 2, (p.1 + t - p.2) / 2))
      (fun q _ => (q.1 + q.2, q.1 + t - q.2))
    · intro p hp
      have h := (hS p).mp hp
      simp only [Finset.mem_product, Finset.mem_range]
      omega
    · intro q hq
      simp only [Finset.mem_product, Finset.mem_range] at hq
      apply (hS _).mpr
      simp only
      omega
    · intro p hp
      have h := (hS p).mp hp
      ext <;> simp only <;> omega
    · intro q hq
      simp only [Finset.mem_product, Finset.mem_range] at hq
      ext <;> simp only <;> omega
  rw [h]
  simp [sq]

lemma onCount_card (code t : ℕ) : onCount code t =
    (((Finset.range (2 * t + 1)) ×ˢ (Finset.range (2 * t + 1))).filter
      (fun p => cell code t ((p.1 : ℤ) - t) ((p.2 : ℤ) - t) = true)).card := by
  unfold onCount
  rw [Finset.card_filter, Finset.sum_product]

lemma offCount_card (code t : ℕ) : onCount code t +
    (((Finset.range (2 * t + 1)) ×ˢ (Finset.range (2 * t + 1))).filter
      (fun p => ¬ (cell code t ((p.1 : ℤ) - t) ((p.2 : ℤ) - t) = true))).card = (2 * t + 1) ^ 2 := by
  rw [onCount_card, Finset.card_filter_add_card_filter_not]
  simp [sq]

lemma ocE (m : ℕ) : (onCount 163 (2 + 2 * m) : ℤ) = ((2 + 2 * (m : ℤ)) + 1) ^ 2 := by
  have h : onCount 163 (2 + 2 * m) = ((2 + 2 * m) + 1) ^ 2 := by
    rw [onCount_card]
    apply diamond_card
    intro p
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range, cell_iff]
    unfold G
    constructor
    · intro h
      refine ⟨h.1.1, h.1.2, ?_⟩
      omega
    · intro h
      refine ⟨⟨h.1, h.2.1⟩, ?_⟩
      omega
  rw [h]
  push_cast
  ring

lemma ocO (m : ℕ) : (onCount 163 (2 + 2 * m + 1) : ℤ) =
    (2 * (2 + 2 * (m : ℤ) + 1) + 1) ^ 2 - ((2 + 2 * (m : ℤ) + 1) + 1) ^ 2 := by
  have h1 := offCount_card 163 (2 + 2 * m + 1)
  have h2 : (((Finset.range (2 * (2 + 2 * m + 1) + 1)) ×ˢ (Finset.range (2 * (2 + 2 * m + 1) + 1))).filter
      (fun p => ¬ (cell 163 (2 + 2 * m + 1) ((p.1 : ℤ) - (2 + 2 * m + 1 : ℕ)) ((p.2 : ℤ) - (2 + 2 * m + 1 : ℕ)) = true))).card
      = ((2 + 2 * m + 1) + 1) ^ 2 := by
    apply diamond_card
    intro p
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range, cell_iff]
    unfold G
    constructor
    · intro h
      refine ⟨h.1.1, h.1.2, ?_⟩
      omega
    · intro h
      refine ⟨⟨h.1, h.2.1⟩, ?_⟩
      omega
  rw [h2] at h1
  have h3 : ((onCount 163 (2 + 2 * m + 1) : ℕ) : ℤ) + ((2 + 2 * (m : ℤ) + 1) + 1) ^ 2 = (2 * (2 + 2 * (m : ℤ) + 1) + 1) ^ 2 := by
    exact_mod_cast h1
  linarith

lemma oc0 : onCount 163 0 = 1 := by decide

lemma oc1 : onCount 163 1 = 5 := by decide

lemma oc2 : onCount 163 2 = 9 := by decide

lemma oc3 : onCount 163 3 = 33 := by decide


open PowerSeries in
lemma coeff_term (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mk]

lemma oc_eq (n : ℕ) (hn : 2 ≤ n) : (onCount 163 n : ℚ) = (((1 : ℚ) / 2) + (2 : ℚ) * (n : ℚ) + (2 : ℚ) * (n : ℚ) ^ 2) + (-1 : ℚ) ^ n * (((1 : ℚ) / 2) + (-1 : ℚ) * (n : ℚ) ^ 2) := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 + 2 * m ∨ n = 2 + 2 * m + 1 := ⟨(n - 2) / 2, by omega⟩
  · have hs : (-1 : ℚ) ^ (2 + 2 * m) = 1 := Even.neg_one_pow ⟨1 + m, by ring⟩
    have h := ocE m
    have h' : ((onCount 163 (2 + 2 * m) : ℕ) : ℚ) = (((onCount 163 (2 + 2 * m) : ℕ) : ℤ) : ℚ) := by norm_cast
    rw [h', h, hs]
    push_cast
    ring
  · have hs : (-1 : ℚ) ^ (2 + 2 * m + 1) = -1 := Odd.neg_one_pow ⟨1 + m, by ring⟩
    have h := ocO m
    have h' : ((onCount 163 (2 + 2 * m + 1) : ℕ) : ℚ) = (((onCount 163 (2 + 2 * m + 1) : ℕ) : ℤ) : ℚ) := by norm_cast
    rw [h', h, hs]
    push_cast
    ring

lemma a_eq (n : ℕ) (hn : 2 ≤ n) : (a n : ℚ) = ((4 : ℚ) + (4 : ℚ) * (n : ℚ)) + (-1 : ℚ) ^ n * ((2 : ℚ) * (n : ℚ) + (2 : ℚ) * (n : ℚ) ^ 2) := by
  unfold a
  push_cast
  rw [oc_eq n hn, oc_eq (n + 1) (by omega), pow_succ]
  push_cast
  ring

lemma av0 : (a 0 : ℚ) = 4 := by
  norm_num [a, Finset.sum_range_succ, oc0, oc1, oc2, oc3]

lemma av1 : (a 1 : ℚ) = 4 := by
  norm_num [a, Finset.sum_range_succ, oc0, oc1, oc2, oc3]

lemma av2 : (a 2 : ℚ) = 24 := by
  rw [a_eq 2 (by norm_num)]
  norm_num

lemma av3 : (a 3 : ℚ) = -8 := by
  rw [a_eq 3 (by norm_num)]
  norm_num

lemma av4 : (a 4 : ℚ) = 60 := by
  rw [a_eq 4 (by norm_num)]
  norm_num

lemma av5 : (a 5 : ℚ) = -36 := by
  rw [a_eq 5 (by norm_num)]
  norm_num

lemma av6 : (a 6 : ℚ) = 112 := by
  rw [a_eq 6 (by norm_num)]
  norm_num

lemma av7 : (a 7 : ℚ) = -80 := by
  rw [a_eq 7 (by norm_num)]
  norm_num

end CAOEISA270456Aux

set_option maxHeartbeats 1600000 in
open OMA.S_oeis_a270456 CAOEISA270456Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a270456.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · rw [av0]
        norm_num
      · rw [av1]
        norm_num
    · rw [a_eq n h]
      ring
  · intro n hp
    have hs : (-1 : ℚ) ^ n = 1 := hp.neg_one_pow
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · rw [av0]
        norm_num
      · exact absurd hp (by decide)
    · rw [a_eq n h, hs]
      ring
  · intro n hp
    have hs : (-1 : ℚ) ^ n = -1 := hp.neg_one_pow
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · exact absurd hp (by decide)
      · rw [av1]
        norm_num
    · rw [a_eq n h, hs]
      ring
  · intro n hn
    rcases Nat.lt_or_ge n 7 with h | h
    · interval_cases n
      · norm_num [av0, av1, av2, av3, av4, av5]
      · norm_num [av1, av2, av3, av4, av5, av6]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      rw [show m + 7 - 1 = m + 6 from by omega, show m + 7 - 2 = m + 5 from by omega, show m + 7 - 3 = m + 4 from by omega, show m + 7 - 4 = m + 3 from by omega, show m + 7 - 5 = m + 2 from by omega]
      rw [a_eq (m + 7) (by omega), a_eq (m + 6) (by omega), a_eq (m + 5) (by omega), a_eq (m + 4) (by omega), a_eq (m + 3) (by omega), a_eq (m + 2) (by omega)]
      push_cast
      ring
  · have hD : (((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) ^ 3) : PowerSeries ℚ) =
        PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C 1 * PowerSeries.X ^ 1 + PowerSeries.C (-2) * PowerSeries.X ^ 2 + PowerSeries.C (-2) * PowerSeries.X ^ 3 + PowerSeries.C 1 * PowerSeries.X ^ 4 + PowerSeries.C 1 * PowerSeries.X ^ 5 := by
      simp only [map_one, map_ofNat, map_neg]
      ring
    have hN : ((4 * (1 + 2 * PowerSeries.X + 5 * PowerSeries.X ^ 2)) : PowerSeries ℚ) =
        PowerSeries.C 4 * PowerSeries.X ^ 0 + PowerSeries.C 8 * PowerSeries.X ^ 1 + PowerSeries.C 20 * PowerSeries.X ^ 2 := by
      simp only [map_ofNat]
      ring
    rw [hD, hN]
    ext n
    simp only [mul_add, map_add, coeff_term, PowerSeries.coeff_C_mul_X_pow]
    rcases Nat.lt_or_ge n 7 with h | h
    · interval_cases n
      · norm_num [av0]
      · norm_num [av0, av1]
      · norm_num [av0, av1, av2]
      · norm_num [av0, av1, av2, av3]
      · norm_num [av0, av1, av2, av3, av4]
      · norm_num [av0, av1, av2, av3, av4, av5]
      · norm_num [av1, av2, av3, av4, av5, av6]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      rw [if_pos (show 0 ≤ m + 7 from by omega), if_pos (show 1 ≤ m + 7 from by omega), if_pos (show 2 ≤ m + 7 from by omega), if_pos (show 3 ≤ m + 7 from by omega), if_pos (show 4 ≤ m + 7 from by omega), if_pos (show 5 ≤ m + 7 from by omega)]
      rw [if_neg (show ¬ (m + 7 = 0) from by omega), if_neg (show ¬ (m + 7 = 1) from by omega), if_neg (show ¬ (m + 7 = 2) from by omega)]
      rw [show m + 7 - 0 = m + 7 from by omega, show m + 7 - 1 = m + 6 from by omega, show m + 7 - 2 = m + 5 from by omega, show m + 7 - 3 = m + 4 from by omega, show m + 7 - 4 = m + 3 from by omega, show m + 7 - 5 = m + 2 from by omega]
      rw [a_eq (m + 7) (by omega), a_eq (m + 6) (by omega), a_eq (m + 5) (by omega), a_eq (m + 4) (by omega), a_eq (m + 3) (by omega), a_eq (m + 2) (by omega)]
      push_cast
      ring
