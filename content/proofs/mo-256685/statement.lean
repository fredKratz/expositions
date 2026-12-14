import Mathlib

/-!
# An integral for the tribonacci constant and the general case (eta-quotient identity)

Source: https://mathoverflow.net/questions/256685
Credit: Sudharsan Rajendiran

The question asks how to prove the following identity of eta quotients, marked with question
marks (conjectured, checked numerically), where `η` is the Dedekind eta function and
`ζ₃ = exp(2πi/3)`:

`-(1/(16 ζ₃)) (η(τ)/η(2τ))^8 = (α+1)/(α²-4) = (β+1)/(ζ₃ (β²-4))`,

with `α = u + u⁻¹`, `u = η((τ+2)/6) η((τ-3)/6) / (η(τ/6) η((τ-1)/6))` and
`β = -1 - (η(2τ/3) η(τ)^4 η(6τ) / (η(τ/3)^2 η(2τ)^2 η(3τ)^2))^2`.

Formalisation conventions:
* `η` is Mathlib's `ModularForm.eta`, `η(z) = e^(2πiz/24) ∏_{n≥1} (1 - e^(2πinz))`, evaluated at
  points of the upper half plane (all arguments above lie there when `Im τ > 0`).
* The identity is an identity of meromorphic functions; we state it at every `τ` with `Im τ > 0`
  where the denominators `α² - 4` and `β² - 4` are nonzero (elsewhere Lean division by zero would
  give junk values).
* We checked the identity numerically at several points (40 digits).
-/

namespace OMA.S_mo_256685

/-- `ζ₃ = exp(2πi/3)`. -/
noncomputable def zeta3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- The eta quotient `α = u + u⁻¹`. -/
noncomputable def alpha (τ : ℂ) : ℂ :=
  let u := ModularForm.eta ((τ + 2) / 6) * ModularForm.eta ((τ - 3) / 6) /
    (ModularForm.eta (τ / 6) * ModularForm.eta ((τ - 1) / 6))
  u + u⁻¹

/-- The eta quotient `β`. -/
noncomputable def beta (τ : ℂ) : ℂ :=
  -1 - (ModularForm.eta (2 * τ / 3) * ModularForm.eta τ ^ 4 * ModularForm.eta (6 * τ) /
    (ModularForm.eta (τ / 3) ^ 2 * ModularForm.eta (2 * τ) ^ 2 * ModularForm.eta (3 * τ) ^ 2)) ^ 2

theorem main :
    ∀ τ : ℂ, 0 < τ.im → alpha τ ^ 2 ≠ 4 → beta τ ^ 2 ≠ 4 →
      -(1 / (16 * zeta3)) * (ModularForm.eta τ / ModularForm.eta (2 * τ)) ^ 8 =
          (alpha τ + 1) / (alpha τ ^ 2 - 4) ∧
        (alpha τ + 1) / (alpha τ ^ 2 - 4) = (beta τ + 1) / (zeta3 * (beta τ ^ 2 - 4)) := by
  sorry

end OMA.S_mo_256685
