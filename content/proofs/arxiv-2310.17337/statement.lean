import Mathlib

/-!
# The C_k-isolation number conjecture

Source: https://arxiv.org/abs/2310.17337
Credit: @max-otc

Conjecture: for k ≥ 3, if G is a connected finite graph not isomorphic to C_k, with m edges,
then ι(G, C_k) ≤ (m+1)/(k+2).
Conventions: a set D is C_k-isolating if every injective homomorphism of cycleGraph k into G
(that is, every copy of C_k as a subgraph) hits the closed neighbourhood of D.
ι is the least cardinality of such a D. The inequality is stated in ℝ.
-/

namespace OMA.S_arxiv_2310_17337

/-- `D` is a `C_k`-isolating set of `G`: every copy of `C_k` in `G` has a vertex in the closed
neighbourhood of `D`. -/
def IsIsolating {V : Type} (G : SimpleGraph V) (k : ℕ) (D : Finset V) : Prop :=
  ∀ f : SimpleGraph.cycleGraph k →g G, Function.Injective f →
    ∃ i, f i ∈ D ∨ ∃ d ∈ D, G.Adj d (f i)

/-- The `C_k`-isolation number: the least size of a `C_k`-isolating set. -/
noncomputable def isoNum {V : Type} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset V, D.card = n ∧ IsIsolating G k D}

/-- For `k ≥ 3`, a connected finite graph `G` not isomorphic to `C_k` with `m` edges has
`ι(G, C_k) ≤ (m+1)/(k+2)`. -/
theorem main : ∀ (k : ℕ), 3 ≤ k → ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.Connected →
    ¬ Nonempty (G ≃g SimpleGraph.cycleGraph k) →
    (isoNum G k : ℝ) ≤ ((Nat.card G.edgeSet : ℝ) + 1) / ((k : ℝ) + 2) := by
  sorry

end OMA.S_arxiv_2310_17337
