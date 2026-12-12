import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic

namespace OMA.S_arxiv_2308_00850

/-!
Dvořáková, Hendrychová, Pelantová (arXiv 2308.00850, String attractors of Rote sequences),
final conjecture: the pseudopalindromic prefixes `w_n` of every binary generalized
pseudostandard sequence have a minimal string attractor of size at most four.

Binary words are lists of booleans (`false` is the letter 0, `true` is the letter 1).
Positions are indexed from 0.
-/

/-- The two antimorphisms of the paper: `R` (reversal) when `θ = true`, and `E` (reversal
composed with the letter exchange) when `θ = false`. -/
def anti (θ : Bool) (w : List Bool) : List Bool :=
  if θ then w.reverse else (w.map not).reverse

/-- `p` is the pseudopalindromic closure `u^θ` of `u`: the shortest word that has `u` as a
prefix and is fixed by `anti θ` (a palindrome for `R`, an antipalindrome for `E`). -/
def IsClosure (θ : Bool) (u p : List Bool) : Prop :=
  u <+: p ∧ anti θ p = p ∧ ∀ q : List Bool, u <+: q → anti θ q = q → p.length ≤ q.length

/-- `w` lists the prefixes `w_n` of the generalized pseudostandard sequence with directive
bi-sequence `(Δ, Θ)`: `w_0 = ε` and `w_{n+1} = (w_n δ_{n+1})^{ϑ_{n+1}}`. Here `Δ n` is
the letter `δ_{n+1}` and `Θ n` is `ϑ_{n+1}` (`true` for `R`, `false` for `E`). -/
def IsPseudostandardPrefixes (Δ Θ : ℕ → Bool) (w : ℕ → List Bool) : Prop :=
  w 0 = [] ∧ ∀ n, IsClosure (Θ n) (w n ++ [Δ n]) (w (n + 1))

/-- `Γ` is a string attractor of `w`: a set of positions of `w` such that every non-empty
factor of `w` has an occurrence containing an element of `Γ`. The factor occupying the
positions `i, …, j - 1` is `(w.drop i).take (j - i)`. -/
def IsStringAttractor (w : List Bool) (Γ : Finset ℕ) : Prop :=
  (∀ γ ∈ Γ, γ < w.length) ∧
    ∀ i j : ℕ, i < j → j ≤ w.length →
      ∃ i' : ℕ, ∃ γ ∈ Γ, i' + (j - i) ≤ w.length ∧
        (w.drop i').take (j - i) = (w.drop i).take (j - i) ∧ i' ≤ γ ∧ γ < i' + (j - i)

/-- Conjecture (arXiv 2308.00850): for every directive bi-sequence `(Δ, Θ)` over the binary
alphabet, every pseudopalindromic prefix `w_n` has a string attractor of size at most four. -/
theorem main :
    ∀ (Δ Θ : ℕ → Bool) (w : ℕ → List Bool), IsPseudostandardPrefixes Δ Θ w →
      ∀ n : ℕ, ∃ Γ : Finset ℕ, Γ.card ≤ 4 ∧ IsStringAttractor (w n) Γ := by
  sorry

end OMA.S_arxiv_2308_00850
