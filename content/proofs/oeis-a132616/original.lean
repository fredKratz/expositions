import OMAStatements.S_oeis_a132616
import Mathlib

open OMA.S_oeis_a132616

/-- Two vectors agree on the coordinates `0..i`. -/
def q0 (i : ℕ) (v w : ℕ → ℕ) : Prop := ∀ j ≤ i, v j = w j

lemma q0.trans {i : ℕ} {u v w : ℕ → ℕ} (h1 : q0 i u v) (h2 : q0 i v w) : q0 i u w :=
  fun j hj => (h1 j hj).trans (h2 j hj)

lemma q1 {i : ℕ} (f : (ℕ → ℕ) → ℕ → ℕ) (hf : ∀ v w, q0 i v w → q0 i (f v) (f w))
    (m : ℕ) : ∀ v w, q0 i v w → q0 i (f^[m] v) (f^[m] w) := by
  induction m with
  | zero => intro v w h; exact h
  | succ m ih => intro v w h; simp only [Function.iterate_succ_apply]; exact ih _ _ (hf v w h)

lemma q2 (k : ℕ) : ∀ i v w, q0 i v w → q0 i (matrix k v) (matrix k w) := by
  induction k with
  | zero => intro i v w h; exact h
  | succ k ih =>
    intro i v w h j hj
    simp only [matrix]
    split_ifs with hjk
    · subst hjk
      rw [h _ hj, q1 (matrix k) (ih i) _ v w h k (by omega)]
    · exact ih i v w h j hj

lemma q3 (k m : ℕ) (v : ℕ → ℕ) :
    q0 k ((matrix (k + 1))^[m] v) ((matrix k)^[m] v) := by
  induction m with
  | zero => intro j _; rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    refine q0.trans (fun j hj => ?_) (q2 k k _ _ ih)
    simp only [matrix]; rw [if_neg (by omega)]

def q4 (k m : ℕ) : ℕ := ((matrix k)^[m] first) k

lemma q5 (k : ℕ) (v : ℕ → ℕ) :
    matrix (k + 1) v (k + 1) = v (k + 1) + ((matrix k)^[exponent k] v) k := by
  simp [matrix]

lemma q6 (k m : ℕ) : q4 (k + 1) (m + 1) = q4 (k + 1) m + q4 k (exponent k + m) := by
  unfold q4
  rw [Function.iterate_succ_apply', q5]
  congr 1
  rw [Function.iterate_add_apply]
  exact q1 (matrix k) (q2 k k) _ _ _ (q3 k m first) k le_rfl

lemma q7 (k m : ℕ) : q4 (k + 1) m = ∑ t ∈ Finset.range m, q4 k (exponent k + t) := by
  induction m with
  | zero => simp [q4, first]
  | succ m ih => rw [q6, ih, Finset.sum_range_succ]

lemma q8 (m : ℕ) : q4 0 m = 1 := by
  unfold q4
  show (id^[m] first) 0 = 1
  simp [first]

lemma q9 (k : ℕ) : ∀ b, q4 (k + 1) (b + 2 * k) = nested (k + 2) b := by
  induction k with
  | zero => intro b; rw [q7]; simp [q8, nested]
  | succ k ih =>
    intro b
    rw [q7, show nested (k + 1 + 2) b =
      ∑ j ∈ Finset.range (b + 2 * (k + 1)), nested (k + 1 + 1) (j + 1) from rfl]
    refine Finset.sum_congr (by ring_nf) fun t _ => ?_
    rw [show exponent (k + 1) + t = (t + 1) + 2 * k by unfold exponent; omega, ih]

theorem OMA.solution : type_of% @OMA.S_oeis_a132616.main := by
  intro n
  match n with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    unfold a
    rw [q5, show first (k + 1 + 1) = 0 from rfl, zero_add,
      show exponent (k + 1) = 1 + 2 * k by unfold exponent; omega]
    exact q9 k 1
