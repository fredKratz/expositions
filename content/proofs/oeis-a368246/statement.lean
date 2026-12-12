import Mathlib

/-!
# A368246: number of permutations of `[n]` whose cycle minima sum to `n`

Source: https://oeis.org/A368246
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A368246(n) (offset 0) is the number of permutations of `[n] = {1, ..., n}` whose cycle minima
sum to `n`: 1, 1, 0, 2, 3, 8, 90, 384, 2940, 18864, ... For instance `a(4) = 3`:
(124)(3), (142)(3), (12)(34).

Conjecture (Vaclav Kotesovec, Dec 29 2023): `a(n) ~ c * (n-1)!` with `c = 0.561459...`, and
`c = exp(-gamma)`, where `gamma` is the Euler-Mascheroni constant.

Formalization notes:
* Permutations of `[n]` are permutations of `Fin n`, the element `i : Fin n` standing for the
  number `i + 1`. An element is the minimum of its cycle exactly when `i <= sigma^k(i)` for
  every `k`, and `cycleMinSum sigma` adds the numbers `i + 1` over those elements.
* The statement is the asymptotic equivalence `a(n) ~ exp(-gamma) * (n-1)!`.
-/

namespace OMA.S_oeis_a368246

open Classical in
/-- The sum of the cycle minima of a permutation of `{1, ..., n}`. -/
noncomputable def cycleMinSum {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, if ∀ k : ℕ, i ≤ (σ ^ k) i then i.val + 1 else 0

/-- A368246(n): the number of permutations of `[n]` whose cycle minima sum to `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin n) // cycleMinSum σ = n}

/-- `a(n) ~ exp(-γ) (n-1)!`. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => Real.exp (-Real.eulerMascheroniConstant) * ((n - 1).factorial : ℝ)) := by
  sorry

end OMA.S_oeis_a368246
