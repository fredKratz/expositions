import Mathlib

/-!
# Higher-slope vanishing for unordered configurations in complex projective space

Source: https://arxiv.org/abs/2210.16783, Muhammad Yameen, Conjecture 1.
Credit: @marcusbuffett

The statement uses the explicit rational Chevalley–Eilenberg model for
unordered configurations in ℂPᵐ given in §3. Its polynomial generators have
weights 1 and degrees 2i, and its exterior generators have weights 2 and
degrees 2(m+j)−1. The differential preserves weight and raises degree by one,
so checking that a homogeneous cycle is in its image in the full complex is
equivalent to checking that it is in the image in its own weight.
-/

namespace OMA.S_arxiv_2210_16783

open scoped BigOperators

abbrev R (m : ℕ) := MvPolynomial (Fin (m + 1)) ℚ
abbrev Chains (m : ℕ) := Finset (Fin (m + 1)) → R m

noncomputable def relation (m : ℕ) (j : Fin (m + 1)) : R m :=
  ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
    if a.val + b.val = m + j.val then MvPolynomial.X a * MvPolynomial.X b else 0

noncomputable def koszulSign {m : ℕ} (j : Fin (m + 1))
    (s : Finset (Fin (m + 1))) : R m :=
  MvPolynomial.C ((-1) ^ (s.filter (· < j)).card)

noncomputable def delta {m : ℕ} (p : Chains m) : Chains m :=
  fun s => ∑ j : Fin (m + 1),
    if j ∈ s then 0 else koszulSign j s * relation m j * p (insert j s)

def weight {m : ℕ} (s : Finset (Fin (m + 1))) (e : Fin (m + 1) →₀ ℕ) : ℕ :=
  2 * s.card + ∑ i, e i

def degree {m : ℕ} (s : Finset (Fin (m + 1))) (e : Fin (m + 1) →₀ ℕ) : ℕ :=
  (∑ j ∈ s, (2 * (m + j.val) - 1)) + ∑ i, 2 * i.val * e i

def Homogeneous {m : ℕ} (p : Chains m) (k d : ℕ) : Prop :=
  ∀ s e, MvPolynomial.coeff e (p s) ≠ 0 → weight s e = k ∧ degree s e = d

theorem main : ∀ m : ℕ, 4 ≤ m → ∀ a : ℕ,
    2 * ((m + 1) / 2) ≤ a → a ≤ 2 * m - 4 → Even a →
    ∃ K : ℕ, ∀ k ≥ K, ∀ p : Chains m,
      Homogeneous p k (a * (k - 3) + 4 * m - 1) →
      delta p = 0 → ∃ q : Chains m, delta q = p := by
  sorry

end OMA.S_arxiv_2210_16783
