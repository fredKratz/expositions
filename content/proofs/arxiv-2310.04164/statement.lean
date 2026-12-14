import Mathlib

/-!
# Least common multiples of polynomial values over finite fields

Source: https://arxiv.org/html/2310.04164, Conjecture 1.1.
A vector of lower coefficients enumerates all monic degree-n polynomials.
The normalizing factor c_f is the reciprocal of the number of translations
of the outer variable that leave f invariant.
-/

namespace OMA.S_arxiv_2310_04164

open Filter Polynomial
open scoped Topology

noncomputable def valueLCM {F : Type} [Field F] [Fintype F]
    (f : Polynomial (Polynomial F)) (n : ℕ) : Polynomial F := by
  classical
  exact (Finset.univ : Finset (Fin n → F)).lcm fun c =>
    f.eval (X ^ n + ∑ i : Fin n, monomial (i : ℕ) (c i))

noncomputable def translationCount {F : Type} [Field F] (f : Polynomial (Polynomial F)) : ℕ :=
  Nat.card {g : Polynomial F // f.comp (X + C g) = f}

theorem main :
    ∀ (F : Type) [Field F] [Fintype F] (f : Polynomial (Polynomial F)),
      Irreducible f → 2 ≤ f.natDegree →
      Tendsto (fun n : ℕ =>
        ((valueLCM f n).natDegree : ℝ) /
          ((f.natDegree - 1 : ℝ) * n * (Fintype.card F : ℝ) ^ n /
            (translationCount f : ℝ))) atTop (𝓝 1) := by
  sorry

end OMA.S_arxiv_2310_04164
