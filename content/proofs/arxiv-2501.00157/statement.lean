import Mathlib

/-!
# Alon-Tarsi numbers of hypergraph polynomials

Source: M. Anholcer, B. Bosek, G. Gutowski, M. Lasoń, J. Przybyło, O. Serra, M. Tuczyński,
L. Vena, M. Zając, *Alon-Tarsi for Hypergraphs*, https://arxiv.org/abs/2501.00157 (Conjecture 1)

A hypergraph `H = (V, E)` on `V = [n]` may have multiple edges, and every edge has at least two
vertices. A hypergraph polynomial of `H` over a field `F` is
`p = ∏_{e ∈ E} (∑_{i ∈ e} a_{e,i} x_i)` with all `a_{e,i} ≠ 0`. Its Alon-Tarsi number is
`AT(p) = min_{α : c_α ≠ 0} max_i α_i + 1`, where `c_α` are the coefficients of `p`. The edge
density is `ed(H) = max_{∅ ≠ X ⊆ V} |E(X)| / |X|`, where `E(X)` is the set of edges contained
in `X`.

**Conjecture 1.** For every hypergraph polynomial `p` of a hypergraph `H`,
`AT(p) ≤ 2 ⌈ed(H)⌉ + 1`.

## Formalization notes

* The edges are indexed by `Fin m`, so equal vertex sets are separate edges (multiplicity).
* `AT(p) ≤ k` is written as: some coefficient `c_α` is nonzero and `α_i + 1 ≤ k` for all `i`.
* The field is arbitrary (`K : Type`), as in the paper.
-/

namespace OMA.S_arxiv_2501_00157

open MvPolynomial

/-- Number of edges of `H` contained in `X`, counted with multiplicity. -/
def edgesIn {n m : ℕ} (H : Fin m → Finset (Fin n)) (X : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun e => H e ⊆ X).card

/-- The edge density `max_{∅ ≠ X} |E(X)| / |X|`. -/
def edgeDensity {n m : ℕ} [NeZero n] (H : Fin m → Finset (Fin n)) : ℚ :=
  (Finset.univ.filter fun X : Finset (Fin n) => X.Nonempty).sup'
    ⟨Finset.univ, by simp⟩ fun X => (edgesIn H X : ℚ) / (X.card : ℚ)

/-- The hypergraph polynomial `∏_e ∑_{i ∈ e} a_{e,i} x_i`. -/
noncomputable def hypergraphPoly {K : Type} [Field K] {n m : ℕ}
    (H : Fin m → Finset (Fin n)) (a : Fin m → Fin n → K) : MvPolynomial (Fin n) K :=
  ∏ e, ∑ i ∈ H e, C (a e i) * X i

/-- `AT(p) ≤ k`: some monomial with nonzero coefficient has every exponent below `k`. -/
def ATle {K : Type} [Field K] {n : ℕ} (p : MvPolynomial (Fin n) K) (k : ℕ) : Prop :=
  ∃ α : Fin n →₀ ℕ, p.coeff α ≠ 0 ∧ ∀ i, α i + 1 ≤ k

/-- Conjecture 1 of Anholcer et al. -/
theorem main :
    ∀ (K : Type) [Field K] (n m : ℕ) [NeZero n] (H : Fin m → Finset (Fin n))
      (a : Fin m → Fin n → K),
      (∀ e, 2 ≤ (H e).card) → (∀ e, ∀ i ∈ H e, a e i ≠ 0) →
      ATle (hypergraphPoly H a) (2 * ⌈edgeDensity H⌉₊ + 1) := by
  sorry

end OMA.S_arxiv_2501_00157
