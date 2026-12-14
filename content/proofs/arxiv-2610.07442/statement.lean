import Mathlib

/-!
# Counting extendably 312-avoiding alternating sign rectangles

Source: https://arxiv.org/html/2610.07442, Conjecture 4.5.

An alternating sign rectangle starts each nonempty row and column with
a positive entry and alternates nonzero signs. Each nonempty row ends
with a positive entry. Extended avoidance means the rectangle is the
upper left corner of a square alternating sign matrix avoiding 312.
-/

namespace OMA.S_arxiv_2610_07442

def AlternatesFromOne {n : ℕ} (line : Fin n → ℤ) : Prop :=
  ∀ j : ℕ, j ≤ n →
    (∑ i : Fin n, if i.val < j then line i else 0) ∈ ({0, 1} : Set ℤ)

def IsRectangle {r k : ℕ} (M : Matrix (Fin r) (Fin k) ℤ) : Prop :=
  (∀ i, AlternatesFromOne (M i) ∧ ((∀ j, M i j = 0) ∨ (∑ j, M i j) = 1)) ∧
  (∀ j, AlternatesFromOne fun i => M i j)

def Avoids312 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ a b c x y z : Fin n, a < b → b < c → x < y → y < z →
    ¬ (M a z = 1 ∧ M b x = 1 ∧ M c y = 1)

def ExtendsToAvoidingMatrix {r k : ℕ} (M : Matrix (Fin r) (Fin k) ℤ) : Prop :=
  ∃ (n : ℕ) (hr : r ≤ n) (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) ℤ),
    IsRectangle A ∧ (∀ i, (∑ j, A i j) = 1) ∧ (∀ j, (∑ i, A i j) = 1) ∧
    Avoids312 A ∧ ∀ i j, A (Fin.castLE hr i) (Fin.castLE hk j) = M i j

noncomputable def countRectangles (r k d : ℕ) : ℕ :=
  Nat.card {M : Matrix (Fin r) (Fin k) ℤ //
    IsRectangle M ∧ ExtendsToAvoidingMatrix M ∧
      Nat.card {i : Fin r // ∃ j, M i j ≠ 0} = d}

def choose (n : ℕ) (j : ℤ) : ℤ :=
  if j < 0 then 0 else (n.choose j.toNat : ℤ)

theorem main :
    ∀ r k d : ℕ, d ≤ r → d ≤ k →
      (countRectangles r k d : ℤ) =
        (∑ i ∈ Finset.Icc 1 d, (2 : ℤ) ^ (i - 1) * (k.choose i : ℤ) *
          (choose (r - 2) ((d : ℤ) - i) - 2 * choose (r - 2) ((d : ℤ) - i - 2))) +
        (r.choose d : ℤ) +
        (∑ i ∈ Finset.range (d + 1), (catalan (2 * i) : ℤ) *
          choose (r - 1 + 2 * i) ((d : ℤ) - 1 - 2 * i)) +
        2 * (∑ i ∈ Finset.Icc 1 d, (-1 : ℤ) ^ i * (r.choose (d - i) : ℤ)) := by
  sorry

end OMA.S_arxiv_2610_07442
