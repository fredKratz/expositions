import Mathlib

/-!
# The strong homomorphism property for minimum flow groups

Conjecture 9 (Conjecture 11 in the journal version) of Radek Hušek and Robert Šámal,
Homomorphisms of Cayley graphs and Cycle Double Covers, https://arxiv.org/abs/1901.03112.
A finite oriented graph is represented by its vertex and edge types and the two endpoint maps.
The minimum group is measured using nowhere-zero flows, whereas the strong homomorphism
property applies to all flows, as in Property 6.
-/
namespace OMA.S_arxiv_1901_03112

open scoped BigOperators

/-- Flow conservation, written as equality of the outgoing and incoming sums. -/
def IsFlow {V E A : Type} [DecidableEq V] [Fintype E] [AddCommGroup A]
    (tail head : E → V) (f : E → A) : Prop :=
  ∀ v, (∑ e, if tail e = v then f e else 0) = ∑ e, if head e = v then f e else 0

/-- Existence of a nowhere-zero flow modulo k. -/
def HasNZFlow {V E : Type} [DecidableEq V] [Fintype E]
    (tail head : E → V) (k : ℕ) : Prop :=
  ∃ f : E → ZMod k, IsFlow tail head f ∧ ∀ e, f e ≠ 0

theorem main :
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
      (tail head : E → V) (k : ℕ), 0 < k →
      HasNZFlow tail head k →
      (∀ j, 0 < j → j < k → ¬ HasNZFlow tail head j) →
      ∀ (A : Type) [AddCommGroup A] (m : ZMod k → A) (f : E → ZMod k),
        IsFlow tail head f →
        ∃ g : E → A, IsFlow tail head g ∧ ∀ e, ∃ a, g e = m (a + f e) - m a := by
  sorry

end OMA.S_arxiv_1901_03112
