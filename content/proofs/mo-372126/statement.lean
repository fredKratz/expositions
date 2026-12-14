import Mathlib

/-!
# A problem on polynomial operators

Source: https://mathoverflow.net/questions/372126
Credit: @faddat

The question recalls two known results for a polynomial `p(z) = a_0 + a_1 z + ... + a_n z^n` of
degree `n` (the question writes the sum from `k = 1`, but uses the coefficient `a_0`, so the sum is
meant to start at `k = 0`):

(1) If `p(z) ≠ 0` in `{|z| < 1}` then `n p(z) + (α - z) p'(z) ≠ 0` for all `z, α` in `{|z| < 1}`.

(2) If `p(z) ≠ 0` in `{|z| < 1}` then
`n (1 - (|a_0| - |a_n|) / (n (|a_0| + |a_n|))) p(z) + (α - z) p'(z) ≠ 0` for all `z, α` in
`{|z| < 1}`.

It then asks: *Suppose `γ` is any complex number with `P(z) ≠ γ` for all `z` in `{|z| < 1}`.
Now is it true that*
`n (1 - (|a_0| - |a_n|) / (n (|a_0| + |a_n|))) P(z) + (α - z) P'(z)
  ≠ n (1 - (|a_0| - |a_n|) / (n (|a_0| + |a_n|))) γ`
*for all `z, α` in `{|z| < 1}`?*  (Here `a_0, a_n` are still the coefficients of `P` itself; the
asker remarks that the statement is true if `a_0` is replaced by `a_0 - γ`.)

Formalisation choices.  `P` is a `Polynomial ℂ` with `P.natDegree = n` and `1 ≤ n`; `a_0 = P.coeff 0`
and `a_n = P.coeff n`; `|·|` is the complex norm; `factor n P` is the real number
`n (1 - (|a_0| - |a_n|) / (n (|a_0| + |a_n|)))`, coerced to `ℂ` in the statement; the unit disk is
`{z | ‖z‖ < 1}`.  `main` is the asked claim, for every degree `n ≥ 1`, every `P` and every `γ`.

(The claim is false.  A counterexample of degree `2`, which moreover satisfies the additional
hypothesis `P(z) ≠ 0` in `{|z| < 1}` of the follow-up question, is `P = z^2 - 2 z + 2`, `γ = 1`,
`z = 0`, `α = 5/6`: here `P(z) - 1 = (z - 1)^2`, the factor is `5/3`, and
`(5/3) * 2 + (5/6) * (-2) = 5/3 = (5/3) * 1`.)
-/

namespace OMA.S_mo_372126

/-- The real factor `n (1 - (|a_0| - |a_n|) / (n (|a_0| + |a_n|)))` of the question. -/
noncomputable def factor (n : ℕ) (P : Polynomial ℂ) : ℝ :=
  (n : ℝ) * (1 - (‖P.coeff 0‖ - ‖P.coeff n‖) / ((n : ℝ) * (‖P.coeff 0‖ + ‖P.coeff n‖)))

/-- If `P` of degree `n ≥ 1` omits `γ` on the open unit disk, then
`factor n P * P z + (α - z) * P' z ≠ factor n P * γ` for all `z, α` in the open unit disk. -/
theorem main : ∀ (n : ℕ) (P : Polynomial ℂ) (γ : ℂ), 1 ≤ n → P.natDegree = n →
    (∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ γ) →
    ∀ z α : ℂ, ‖z‖ < 1 → ‖α‖ < 1 →
      (factor n P : ℂ) * P.eval z + (α - z) * P.derivative.eval z ≠ (factor n P : ℂ) * γ := by
  sorry

end OMA.S_mo_372126
