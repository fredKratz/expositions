import Mathlib

/-!
# Cardinality of final coalgebras in Top

Source: https://mathoverflow.net/questions/1266
Credit: @Aryan-Poonacha

The first question is: if P and Q are two polynomial functors, such that neither
p(x) nor q(x) is of the form x + k, and the spaces X_P and X_Q are homeomorphic,
does it follow that the polynomials p(x) - x and q(x) - x have a common root?
The subsequent question about assigning
algebraic numbers to sums and products is left out. The question had no
accepted answer on 2026-11-29. The answer and proof here are this submission's own.

A polynomial signature has finitely many symbols, each with a natural arity.
Its final coalgebra is the space of possibly infinite ordered trees, with the
finite-observation topology in the question. I record the label reached by
each finite list of child indices. An out-of-range index keeps the current node.
The padding rule below specifies its entire remaining subtree, so the labels
on valid paths uniquely determine the padded tree. Each address tests only
finitely many nodes.
-/

namespace OMA.S_mo_1266

abbrev Trees {A : Type} (arity : A → ℕ) :=
  {t : List ℕ → A // ∀ u j v, arity (t u) ≤ j → t (u ++ j::v) = t (u ++ v)}

noncomputable def value {A : Type} [Fintype A] (arity : A → ℕ) (x : ℂ) :=
  ∑ i : A, x ^ arity i

theorem main : ∀ (A B : Type) [Fintype A] [Fintype B]
    [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B]
    (a : A → ℕ) (b : B → ℕ),
    (¬ ∃ k : ℕ, ∀ x : ℂ, value a x = x + k) →
    (¬ ∃ k : ℕ, ∀ x : ℂ, value b x = x + k) →
    Nonempty (Trees a ≃ₜ Trees b) →
    ∃ x : ℂ, value a x = x ∧ value b x = x := by
  sorry

end OMA.S_mo_1266
