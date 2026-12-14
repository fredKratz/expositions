import Mathlib

/-!
# Proper real polynomial parametrizations of surfaces of revolution

Source: Bizzarri, Lávička, Sendra, and Vršek, *Characterization of
polynomial surfaces of revolution and polynomial quadrics*,
Conjecture 12, https://arxiv.org/abs/2501.11976.

An equation for the squared profile in radius-squared and height
coordinates gives the surface equation by substituting x²+y² for the
first coordinate. Over a field, a tuple parametrizes a hypersurface
when its substitution kernel is the ideal of the hypersurface.
A proper parametrization is birational: the source coordinates are
rational functions of the substituted coordinates.
-/

namespace OMA.S_arxiv_2501_11976

abbrev Polys (K : Type) [CommSemiring K] (n : ℕ) := MvPolynomial (Fin n) K

def Parametrizes {K : Type} [Field K] {m n : ℕ}
    (F : Polys K n) (P : Fin n → Polys K m) : Prop :=
  ∀ q : Polys K n, MvPolynomial.aeval P q = 0 ↔ F ∣ q

def ProperParametrizes {K : Type} [Field K] {m n : ℕ}
    (F : Polys K n) (P : Fin n → Polys K m) : Prop :=
  Parametrizes F P ∧
    ∀ i : Fin m, ∃ num den : Polys K n,
      MvPolynomial.aeval P den ≠ 0 ∧
      MvPolynomial.aeval P num = MvPolynomial.X i * MvPolynomial.aeval P den

/-- Rotate the profile about the height axis. -/
noncomputable def surfaceEquation (F : Polys ℝ 2) : Polys ℝ 3 :=
  MvPolynomial.aeval
    ![(MvPolynomial.X (0 : Fin 3)) ^ 2 + (MvPolynomial.X (1 : Fin 3)) ^ 2,
      MvPolynomial.X (2 : Fin 3)] F

/-- The real locus of an irreducible hypersurface in three-space is
two-dimensional exactly when
it contains a nonsingular real point. -/
def HasRealSurfacePoint (S : Polys ℝ 3) : Prop :=
  ∃ x : Fin 3 → ℝ, MvPolynomial.eval x S = 0 ∧
    ∃ i : Fin 3, MvPolynomial.eval x (MvPolynomial.pderiv i S) ≠ 0

/-- Conjecture 12, with the squared profile parametrized by
`(p(t) * a(t)^2, b(t))`, as in equation (2). -/
theorem main :
    ∀ (F : Polys ℝ 2) (p a b : Polynomial ℝ),
      Squarefree p →
      ProperParametrizes F
        ![Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) (p * a ^ 2),
          Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) b] →
      (∃ P : Fin 3 → Polys ℂ 2,
        Parametrizes (MvPolynomial.map (algebraMap ℝ ℂ) (surfaceEquation F)) P) →
      ((∃ P : Fin 3 → Polys ℝ 2, ProperParametrizes (surfaceEquation F) P) ↔
        HasRealSurfacePoint (surfaceEquation F) ∧
          ∀ x y : ℝ, p.eval x = 0 → p.eval y = 0 → x = y) := by
  sorry

end OMA.S_arxiv_2501_11976
