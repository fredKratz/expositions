import Mathlib

/-!
# Exactness of the jerk-constrained speed relaxation

Consolini and Locatelli, Conjecture 4.1, assert in particular that every
optimizer of (13) projects to a feasible profile of (10). The counterexample
sets the mesh spacing and jerk bound to one, with a constant positive
acceleration bound and only upper speed limits. It covers both the original
second difference and the positive perturbation introduced in Section 4
(for example, the value at one of the function h ↦ h³/1000).

Here n counts the interior grid points. A positive interior squared speed is
necessary for finite travel time. The endpoints have prescribed speed zero.
The first edge index can be zero as in (6)–(7) or one as printed in (10) and (13).

Source: https://arxiv.org/abs/2310.07583
Credit: @marcusbuffett
-/

namespace OMA.S_arxiv_2310_07583

def grid (n : ℕ) := Finset.Icc 1 n

def bounds (first n : ℕ) (A : ℝ) (cap w : ℕ → ℝ) : Prop :=
  w 0 = 0 ∧ w (n+1) = 0 ∧
  (∀ i ∈ grid n, 0 < w i ∧ w i ≤ cap i) ∧
  ∀ i, first ≤ i → i ≤ n → |w (i+1) - w i| ≤ A

def jerk (ρ : ℝ) (w : ℕ → ℝ) (i : ℕ) :=
  w (i-1) - (2+ρ)*w i + w (i+1)

def relaxed (ρ : ℝ) (first n : ℕ) (A : ℝ) (cap w t : ℕ → ℝ) : Prop :=
  bounds first n A cap w ∧ ∀ i ∈ grid n,
    1 / Real.sqrt (w i) ≤ t i ∧ |jerk ρ w i| ≤ t i

def original (ρ : ℝ) (first n : ℕ) (A : ℝ) (cap w : ℕ → ℝ) : Prop :=
  bounds first n A cap w ∧ ∀ i ∈ grid n, |jerk ρ w i| ≤ 1 / Real.sqrt (w i)

theorem main : ∃ (n : ℕ) (A : ℝ) (cap : ℕ → ℝ), 0 < n ∧ 0 < A ∧
    ∀ first ≤ 1, ∀ ρ ∈ ({0, 1/1000} : Set ℝ), ∃ w t, relaxed ρ first n A cap w t ∧
      (∀ x s, relaxed ρ first n A cap x s → (∑ i ∈ grid n, t i) ≤ ∑ i ∈ grid n, s i) ∧
      ¬ original ρ first n A cap w := by sorry

end OMA.S_arxiv_2310_07583
