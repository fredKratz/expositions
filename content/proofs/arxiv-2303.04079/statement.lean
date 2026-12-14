import Mathlib

namespace OMA.S_arxiv_2303_04079

abbrev Signs (n : ℕ) := Finset (Fin n) → Bool

/-- The signs of the successive deletions of any `r+1` elements have
at most one change. Endpoints with equal signs must have the same sign
as every deletion between them. -/
def IsSignotope {n : ℕ} (r : ℕ) (s : Signs n) : Prop :=
  ∀ X : Finset (Fin n), X.card = r + 1 →
    ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a < b → b < c →
      s (X.erase a) = s (X.erase c) → s (X.erase a) = s (X.erase b)

def IsFliple {n : ℕ} (r : ℕ) (s : Signs n) (X : Finset (Fin n)) : Prop :=
  X.card = r ∧ IsSignotope r (fun Y => if Y = X then !s Y else s Y)

/-- Insertion of one element at position `k`, with two specified fliples
containing the new element. -/
def ExtendsAt {n : ℕ} (r : ℕ) (s : Signs n)
    (A B : Finset (Fin n)) : Prop :=
  ∃ (k : Fin (n + 1)) (t : Signs (n + 1)),
    IsSignotope r t ∧
    (∀ X : Finset (Fin n), X.card = r → t (X.map k.succAboveEmb) = s X) ∧
    IsFliple r t (insert k (A.map k.succAboveEmb)) ∧
    IsFliple r t (insert k (B.map k.succAboveEmb))

/-- Conjecture 1.4 of Bergold, Felsner, and Scheucher.
Source: https://arxiv.org/html/2303.04079 -/
theorem main :
    ∀ r : ℕ, 4 ≤ r → Even r →
      ∃ (n : ℕ) (s : Signs n), IsSignotope r s ∧
        ∃ A B : Finset (Fin n), A.card = r - 1 ∧ B.card = r - 1 ∧
          Disjoint A B ∧ ¬ ExtendsAt r s A B := by
  sorry

end OMA.S_arxiv_2303_04079
