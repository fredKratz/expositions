import Mathlib

namespace OMA.S_arxiv_2108_05873

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ

/-- An invertible Hermitian weight and its inverse. -/
structure Weight (n : ℕ) where
  form : Mat n n
  inverse : Mat n n
  leftInv : inverse * form = 1
  rightInv : form * inverse = 1
  hermitian : form.conjTranspose = form

def adj {m n : ℕ} (M : Weight m) (N : Weight n) (A : Mat m n) : Mat n m :=
  N.inverse * A.conjTranspose * M.form

/-- The four weighted Penrose equations (2.1)–(2.4). -/
def IsMP {m n : ℕ} (M : Weight m) (N : Weight n) (A : Mat m n) (X : Mat n m) : Prop :=
  A * X * A = A ∧ X * A * X = X ∧
    adj M M (A * X) = A * X ∧ adj N N (X * A) = X * A

/-- Section 4 asks whether Theorem 3.16 holds without its rank hypothesis.
We use condition (iv) of Theorem 3.5, equivalent there to (i)–(iii). -/
theorem main : ∀ (m n l : ℕ) (M : Weight m) (N : Weight n) (L : Weight l)
    (A : Mat m n) (B : Mat n l) (X : Mat n m) (Y : Mat l n),
    IsMP M N A X → IsMP N L B Y →
    (IsMP M L (A * B) (Y * X) ↔
      B * Y * adj M N A * A * B = adj M N A * A * B ∧
      X * A * B * adj N L B * adj M N A = B * adj N L B * adj M N A) := by sorry

end OMA.S_arxiv_2108_05873
