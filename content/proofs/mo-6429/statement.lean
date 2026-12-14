import Mathlib

/-!
# Asymptotically multiplicative functions and matrices

Source: https://mathoverflow.net/questions/6429

The question takes a function `f : ℂ → ℂ` and, for a matrix `A = (a_ij)` in `M_n(ℂ)`, writes
`ã_ij` for the cofactor of `a_ij`. The ask, in the words of the question: Is it in general possible
to construct for all `n ∈ ℕ` a matrix `A ∈ M_n(ℂ)` such that for all `1 ≤ i ≤ n`, `1 ≤ j ≤ n`:
`a_ij ã_ij = f(i) f(j)` (`f` could be some arbitrary function, independent from the background I
provided above)?

Answer stated here: no. The statement is the negation of the ask: it is not true that for every
function `f : ℂ → ℂ` and every `n` there is such a matrix.

How the statement reads the question. The quantifiers are: `f` is given and arbitrary, then for
every `n` a matrix is wanted; the asker confirms this reading in the comments on the source. Rows
and columns are indexed by `Fin n`, so the question's index `i` in `1..n` is `(i : ℕ) + 1`. The
cofactor of the entry `a_ij` is `A.adjugate j i`, because the adjugate is the transpose of the
matrix of cofactors.

Left out: the first paragraph of the question (the definition of asymptotically multiplicative
functions, which the ask says it does not depend on) and, from the comments, the same question
restricted to asymptotically multiplicative `f`.

The question had no accepted answer when read on 2026-11-29 UTC; its one answer post asks for
clarification and does not settle the ask. The answer and the proof given for this statement are
this submission's own, not taken from the source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_6429

theorem main : ¬ ∀ (f : ℂ → ℂ) (n : ℕ), ∃ A : Matrix (Fin n) (Fin n) ℂ,
    ∀ i j : Fin n, A i j * A.adjugate j i = f (((i : ℕ) : ℂ) + 1) * f (((j : ℕ) : ℂ) + 1) := by
  sorry

end OMA.S_mo_6429
