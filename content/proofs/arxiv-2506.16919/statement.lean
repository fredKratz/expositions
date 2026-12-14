import Mathlib

/-!
# Complemented zero-divisor graphs of commutative semigroups with zero are uniquely complemented

Source: Anagha Khiste, Ganesh Tarte and Vinayak Joshi, Counter-example to Conjectures on
Complemented Zero-Divisor Graphs of Semigroups, arXiv:2506.16919, Conjecture 1.2 (a conjecture of
C. Bender et al., 2024). https://arxiv.org/abs/2506.16919

Conjecture 1.2. If `G(S)` is a complemented zero-divisor graph with the clique number 3 or
greater, then `G(S)` is uniquely complemented.

The catalogue row cites two conjectures of Bender et al. This file states the second one,
Conjecture 1.2. Conjecture 1.1 (the reduced graph is isomorphic to `G(P(n))`) is not stated here.

## Encoding

* `S` is a finite commutative semigroup with a zero element, the paper's standing assumption
  (Section 1: throughout the paper `S` denotes a finite commutative semigroup with 0). Mathlib's
  `SemigroupWithZero` is an associative multiplication with a two-sided absorbing `0`;
  commutativity is the separate hypothesis `∀ a b, a * b = b * a`.
* `zeroDivisorGraph S` is `G(S)` (Section 1): the vertices are the nonzero zero-divisors, that is
  the `a ≠ 0` for which `a * b = 0` for some `b ≠ 0` (`b = a` is allowed, as usual), and two
  distinct vertices `a`, `b` are adjacent when `a * b = 0`. `SimpleGraph.fromRel` makes the
  relation symmetric and removes loops; for a commutative `S` the relation is already symmetric.
* `Orthogonal G a b` is `a ⊥ b`: `a` and `b` are adjacent and no vertex is adjacent to both.
* `Complemented G`: every vertex `a` has some `b` with `a ⊥ b`.
* `UniquelyComplemented G`: `G` is complemented, and whenever `a`, `b`, `c` are distinct vertices
  with `a ⊥ b` and `a ⊥ c`, the open neighbourhoods `N(b)` and `N(c)` are equal.
* The clique number is Mathlib's `SimpleGraph.cliqueNum`, the largest size of a clique; the vertex
  type is finite here, so it is attained.

Credit: @mjkang-estrella
-/

namespace OMA.S_arxiv_2506_16919

/-- The zero-divisor graph `G(S)` on the nonzero zero-divisors of `S`. -/
def zeroDivisorGraph (S : Type) [SemigroupWithZero S] :
    SimpleGraph {a : S // a ≠ 0 ∧ ∃ b : S, b ≠ 0 ∧ a * b = 0} :=
  SimpleGraph.fromRel (fun a b => (a : S) * (b : S) = 0)

/-- `a ⊥ b`: adjacent, with no common neighbour. -/
def Orthogonal {V : Type} (G : SimpleGraph V) (a b : V) : Prop :=
  G.Adj a b ∧ ¬ ∃ c, G.Adj a c ∧ G.Adj b c

/-- Every vertex has an orthogonal vertex. -/
def Complemented {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a, ∃ b, Orthogonal G a b

/-- Complemented, and any two complements of a vertex have the same neighbourhood. -/
def UniquelyComplemented {V : Type} (G : SimpleGraph V) : Prop :=
  Complemented G ∧ ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    Orthogonal G a b → Orthogonal G a c → G.neighborSet b = G.neighborSet c

theorem main : ∀ (S : Type) [SemigroupWithZero S] [Finite S], (∀ a b : S, a * b = b * a) →
    Complemented (zeroDivisorGraph S) → 3 ≤ (zeroDivisorGraph S).cliqueNum →
    UniquelyComplemented (zeroDivisorGraph S) := by sorry

end OMA.S_arxiv_2506_16919
