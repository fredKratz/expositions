import Mathlib

/-!
Kissel, Külske and Rozikov, Conjecture 1 after Theorem 6 (ferromagnetic
soft-core model). We use their two boundary-law equations (4.28).
For an ordered unequal pair write u for the larger coordinate, v = u t
for the smaller, and S_j(t) = 1 + ... + t^(j-1). Their homogeneous sums
give a = u S_(k+1)/S_k and aθ = (ut S_(k-1) - 1/u^(k-1))/S_k, where
a is the positive kth root of the activity. Proposition 2 supplies one
diagonal law at every activity. Each ordered unequal pair supplies two laws
by exchange. Thus exactly one such pair means three laws, and none means
one law. The strict inequality below is (4.24)–(4.26) with denominators cleared.

Source: https://arxiv.org/abs/1901.09258
Credit: @marcusbuffett
-/
namespace OMA.S_arxiv_1901_09258

def asymmetric (k : ℕ) (a θ : ℝ) (z : ℝ × ℝ) : Prop :=
  let u := z.1
  let t := z.2
  let v := u*t
  0 < u ∧ 0 < t ∧ t < 1 ∧
    (1+u^k)*a + v^k*(a*θ) = u*(1+u^k+v^k) ∧
    (1+v^k)*a + u^k*(a*θ) = v*(1+u^k+v^k)

theorem main : ∀ k : ℕ, 4 ≤ k → ∀ a θ : ℝ, 0 < a → 0 < θ → θ < 1 →
    if (k+1 : ℝ)^k < a^k * (k : ℝ)^k * ((k:ℝ)-1-(k+1 : ℝ)*θ)
    then ∃! z, asymmetric k a θ z
    else ¬ ∃ z, asymmetric k a θ z := by sorry

end OMA.S_arxiv_1901_09258
