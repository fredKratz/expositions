import Mathlib

/-!
# Domination and independent domination in graphs on monomials of a fixed degree

Source: https://arxiv.org/abs/2010.11112 (J. Machacek, Unique maximum independent sets in graphs
on monomials of a fixed degree, 2020)
Credit: Sudharsan Rajendiran

`G_n(d)` is the graph whose vertices are the monomials of degree `d` in `n` variables, two
monomials being adjacent iff their least common multiple has degree `d + 1` (equivalently, the
exponent vectors are at L1 distance 2). Conjecture 4.6 of the paper: for `n ≥ 1` and `d ≥ 0`,
the independent domination number `i_n(d)` equals the domination number `γ_n(d)`.

Conventions:
- A monomial `x_1^{e_1} ... x_n^{e_n}` is its exponent vector `e : Fin n → ℕ`; it has degree `d`
  iff `∑ i, e i = d`. The lcm of two monomials has exponent vector the pointwise max, so the
  adjacency is `∑ i, max (e i) (f i) = d + 1` (this forces `e ≠ f`).
- A dominating set is a set `D` of vertices such that every vertex is in `D` or adjacent to a
  member of `D`. `γ_n(d)` is the least size of a dominating set and `i_n(d)` the least size of a
  dominating set that is also independent (no two members adjacent). Both are taken as `sInf`
  of the attained sizes; the sets are nonempty since a maximal independent set dominates.
-/

namespace OMA.S_arxiv_2010_11112

/-- The vertex set of `G_n(d)`: exponent vectors of the monomials of degree `d` in `n` variables. -/
def verts (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter fun e => ∑ i, e i = d

/-- Adjacency in `G_n(d)`: the lcm of the two monomials has degree `d + 1`. -/
def adj (n d : ℕ) (e f : Fin n → ℕ) : Prop :=
  ∑ i, max (e i) (f i) = d + 1

/-- `D` is a dominating set of `G_n(d)`. -/
def IsDominating (n d : ℕ) (D : Finset (Fin n → ℕ)) : Prop :=
  D ⊆ verts n d ∧ ∀ v ∈ verts n d, v ∈ D ∨ ∃ u ∈ D, adj n d u v

/-- `D` is an independent set of `G_n(d)`. -/
def IsIndep (n d : ℕ) (D : Finset (Fin n → ℕ)) : Prop :=
  ∀ u ∈ D, ∀ v ∈ D, ¬ adj n d u v

/-- The domination number `γ_n(d)`. -/
noncomputable def gamma (n d : ℕ) : ℕ :=
  sInf {k | ∃ D : Finset (Fin n → ℕ), IsDominating n d D ∧ D.card = k}

/-- The independent domination number `i_n(d)`. -/
noncomputable def indDom (n d : ℕ) : ℕ :=
  sInf {k | ∃ D : Finset (Fin n → ℕ), IsDominating n d D ∧ IsIndep n d D ∧ D.card = k}

/-- Conjecture 4.6: `i_n(d) = γ_n(d)` for all `n ≥ 1` and `d ≥ 0`. -/
theorem main : ∀ n d : ℕ, 1 ≤ n → indDom n d = gamma n d := by
  sorry

end OMA.S_arxiv_2010_11112
