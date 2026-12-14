import Mathlib

/-!
# MO 440273: On Behrend's construction

Source: https://mathoverflow.net/questions/440273
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The question: fix `α > 0`. Does there exist `ε = ε(α) > 0` such that if `S ⊆ [N] = {1, …, N}`
has `≥ α N` elements, then for any function `f : S → [0, 1]` there is an arithmetic progression
`P = {x < y < z} ⊆ S` with `f(x) + f(z) - 2 f(y) ≤ O(N^(-ε))`? (The post notes that Behrend's
construction gives `ε(α) ≤ O(1 / log(1/α))`, and asks whether `ε(α) = 0` can be ruled out.)
We state the affirmative answer.

Conventions:
* `O(N^(-ε))` is read as: there are constants `C` and `N₀` (depending on `α`, like `ε`) such
  that the bound `C · N^(-ε)` holds for all `N ≥ N₀`. (For small `N` a dense `S` need not contain
  any 3-term progression, so the asymptotic reading is the meaningful one.)
* `S` is a `Finset ℕ` contained in `{1, …, N}` with `α N ≤ |S|`; `f` is given on all of `ℕ`
  but only its values on `S` matter, and they lie in `[0, 1]`.
* An arithmetic progression `{x < y < z}` means `x < y < z` in `S` with `y - x = z - y`.
-/

namespace OMA.S_mo_440273

/-- For every density `α > 0` there is `ε > 0` such that every `f : S → [0,1]` on a set
`S ⊆ [N]` of size `≥ α N` has a 3-term progression with `f(x) + f(z) - 2 f(y) ≤ O(N^(-ε))`. -/
theorem main : ∀ α : ℝ, 0 < α → ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → α * N ≤ S.card →
      ∀ f : ℕ → ℝ, (∀ s ∈ S, 0 ≤ f s ∧ f s ≤ 1) →
        ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x < y ∧ y < z ∧ y - x = z - y ∧
          f x + f z - 2 * f y ≤ C * (N : ℝ) ^ (-ε) := by
  sorry

end OMA.S_mo_440273
