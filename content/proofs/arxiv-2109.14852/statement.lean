import Mathlib

/-!
Zhang, Conjecture 1.5 (https://arxiv.org/abs/2109.14852), in the
nondivisibility formulation from Theorem 1.2, equation (1.3).
A truncation with `m` rows is indexed in the paper by `n = m - 1`.
The twist digits are `p * a / c` as `a` ranges over reduced residues
modulo `c`: every digit for every primitive twist occurs in this form,
and conversely each such digit occurs for some primitive twist.
-/

open scoped BigOperators

namespace OMA.S_arxiv_2109_14852

def y (p d e t i j : ℕ) : ℤ :=
  (Nat.gcdA e d % d) * ((p : ℤ) * i - j + t) % d

def x (p d e t i j : ℕ) : ℤ :=
  ((p : ℤ) * i - j + t - e * y p d e t i j) / d

def cost (p d e t : ℕ) {m : ℕ} (τ : Equiv.Perm (Fin m)) : ℤ :=
  ∑ i : Fin m, y p d e t i (τ i)

def admissible (p d e t : ℕ) {m : ℕ} (τ : Equiv.Perm (Fin m)) : Prop :=
  (∀ σ : Equiv.Perm (Fin m), cost p d e t τ ≤ cost p d e t σ) ∧
  ∀ i : Fin m, 0 ≤ x p d e t i (τ i)

noncomputable def summand (p d e t : ℕ) {m : ℕ} (τ : Equiv.Perm (Fin m)) : ZMod p :=
  (↑(Equiv.Perm.sign τ : ℤ) : ZMod p) *
    (↑(∏ i : Fin m, (x p d e t i (τ i)).toNat.factorial *
      (y p d e t i (τ i)).toNat.factorial) : ZMod p)⁻¹

noncomputable def hasse (p d e t m : ℕ) : ZMod p := by
  classical
  exact ∑ τ ∈ Finset.univ.filter (admissible p d e t), summand (m := m) p d e t τ

theorem main : ∀ c d : ℕ, 0 < c → 2 ≤ d → ∃ B : ℕ,
    ∀ p > B, p.Prime → p.Coprime (c * d) →
    ∀ e, 0 < e → e < d → e.Coprime d → (d - e) * (2 * d - 1) < p →
    ∀ a < c, a.Coprime c →
    ∀ m, 1 ≤ m → m < d → hasse p d e (p * a / c) m ≠ 0 := by
  sorry

end OMA.S_arxiv_2109_14852
