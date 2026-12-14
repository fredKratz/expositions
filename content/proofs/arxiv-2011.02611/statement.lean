import Mathlib

/-! Christoph A. Keller and Jason M. Quinones, *On the Space of Slow Growing
Weak Jacobi Forms*, Definition 1 and Conjecture 1.
Source: https://arxiv.org/abs/2011.02611 -/

namespace OMA.S_arxiv_2011_02611

/-- The exponential appearing in the Jacobi transformation laws and Fourier expansion. -/
noncomputable def e (w : ℂ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w)

/-- The weight-zero, index-m weak Jacobi form with Fourier coefficients c.
Only values of φ on the upper half-plane times ℂ enter the definition. -/
def IsWeakJacobiForm (m : ℕ) (φ : ℂ × ℂ → ℂ) (c : ℤ → ℤ → ℂ) : Prop :=
  DifferentiableOn ℂ φ {p | 0 < p.1.im} ∧
  (∀ A B C D : ℤ, A * D - B * C = 1 → ∀ τ z : ℂ, 0 < τ.im →
    φ (((A : ℂ) * τ + B) / ((C : ℂ) * τ + D), z / ((C : ℂ) * τ + D)) =
      e ((m : ℂ) * C * z ^ 2 / ((C : ℂ) * τ + D)) * φ (τ, z)) ∧
  (∀ u v : ℤ, ∀ τ z : ℂ, 0 < τ.im →
    φ (τ, z + (u : ℂ) * τ + v) =
      e (-(m : ℂ) * ((u : ℂ) ^ 2 * τ + 2 * u * z)) * φ (τ, z)) ∧
  (∀ n l : ℤ, n < 0 → c n l = 0) ∧
  ∀ τ z : ℂ, 0 < τ.im →
    HasSum (fun p : ℤ × ℤ => c p.1 p.2 * e ((p.1 : ℂ) * τ + (p.2 : ℂ) * z)) (φ (τ, z))

/-- The polarity of the Fourier monomial with exponents n and l. -/
def polarity (m : ℕ) (n l : ℤ) : ℤ := l ^ 2 - 4 * (m : ℤ) * n

/-- Definition 1. Equation (2) has finite support in r by the positive
polarity and the cutoff. Its bound is uniform in both Fourier indices. -/
def SlowGrowing (m a b : ℕ) (c : ℤ → ℤ → ℂ) : Prop :=
  0 < polarity m a b ∧
  (∀ n l : ℤ, polarity m a b < polarity m n l → c n l = 0) ∧
  ∃ K : ℝ, ∀ n l : ℤ, ∃ s : ℂ,
    HasSum (fun r : ℤ => c (n * r + (a : ℤ) * r ^ 2) (l - (b : ℤ) * r)) s ∧ ‖s‖ ≤ K

/-- Conjecture 1. For every positive index, some space of forms slow growing
about q^a y^b has positive dimension. -/
theorem main :
    ∀ m : ℕ, 0 < m → ∃ (a b : ℕ) (φ : ℂ × ℂ → ℂ) (c : ℤ → ℤ → ℂ),
      IsWeakJacobiForm m φ c ∧ (∃ n l : ℤ, c n l ≠ 0) ∧ SlowGrowing m a b c := by
  sorry

end OMA.S_arxiv_2011_02611
