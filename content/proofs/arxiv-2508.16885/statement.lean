import Mathlib

/-!
# The proposed supersingular obstruction N.3.0.1

Source: https://arxiv.org/abs/2508.16885, Table 1, rule N.3.0.1 in odd characteristic.
Credit: @marcusbuffett

In odd characteristic a genus-three hyperelliptic curve is represented by
a separable equation y² = f(x) of degree seven or eight. Its Weil
polynomial is specified by the first three point counts and the reciprocal
pairing of its roots. Passing to an extension of degree e raises each
Weil root to the e-th power. For a polynomial split into three elliptic
Weil factors, p-rank zero means that p divides all three traces.
-/

open Polynomial Complex
open scoped BigOperators ComplexConjugate

noncomputable section

namespace OMA.S_arxiv_2508_16885

/-- Point count on the smooth completion of the odd-characteristic model. -/
def pointCount (F E : Type) [Field F] [Field E] [Algebra F E] (f : F[X]) : ℕ :=
  Nat.card {pt : E × E // pt.2 ^ 2 = (f.map (algebraMap F E)).eval pt.1} +
    if f.natDegree = 7 then 1 else
      Nat.card {y : E // y ^ 2 = algebraMap F E f.leadingCoeff}

/-- A power sum of reciprocal-conjugate pairs of Weil roots. -/
def powerSum (w : Fin 3 → ℂ) (k : ℕ) : ℂ :=
  ∑ i, (w i ^ k + (conj (w i)) ^ k)

/-- The integer linear coefficients of the three elliptic Weil factors
cannot have either of the extreme repeated traces specified in rule N.3.0.1. -/
theorem main :
    ∀ (F E₂ E₃ : Type) [Field F] [Field E₂] [Field E₃]
      [Finite F] [Finite E₂] [Finite E₃] [Algebra F E₂] [Algebra F E₃]
      (p r e : ℕ),
      p.Prime → Odd p → 0 < r → 0 < e → Nat.card F = p ^ r →
      Nat.card E₂ = (Nat.card F) ^ 2 → Nat.card E₃ = (Nat.card F) ^ 3 →
      ∀ (f : F[X]), f.Separable → (f.natDegree = 7 ∨ f.natDegree = 8) →
      ∀ (w : Fin 3 → ℂ), (∀ i, normSq (w i) = Nat.card F) →
      powerSum w 1 = (Nat.card F : ℂ) + 1 - (pointCount F F f : ℂ) →
      powerSum w 2 = (Nat.card F : ℂ) ^ 2 + 1 - (pointCount F E₂ f : ℂ) →
      powerSum w 3 = (Nat.card F : ℂ) ^ 3 + 1 - (pointCount F E₃ f : ℂ) →
      ∀ (a : Fin 3 → ℤ), Monotone a →
      (∀ i, (a i : ℂ) = -(w i ^ e + (conj (w i)) ^ e)) →
      (∀ i, (p : ℤ) ∣ a i) →
      let extremal : ℤ := (p : ℤ) * r * e
      ¬ ((a 0 = -extremal ∧ a 1 = -extremal) ∨ (a 1 = extremal ∧ a 2 = extremal)) := by sorry

end OMA.S_arxiv_2508_16885
