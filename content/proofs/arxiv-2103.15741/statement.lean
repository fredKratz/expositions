import Mathlib

/-!
# A central limit theorem for singular graphons

Source: https://arxiv.org/abs/2103.15741 (Pierre-Loïc Méliot), Conjecture (the only, unnumbered,
conjecture environment of the paper, Section 1.2; attributed there to Féray, Méliot and Nikeghbali).
Credit: @xor2k

Definitions of the source (Section 1):
* A graph function is a Borel measurable function `g : [0,1]^2 → [0,1]`, symmetric almost
  everywhere; a graphon is its class for the cut-metric `δ_□`.
* Graphs are finite, simple and unoriented. For a graph `F` on `k` vertices,
  `t(F,γ) = ∫_{[0,1]^k} ∏_{{i,j} ∈ E_F} g(x_i,x_j) dx_1 ⋯ dx_k`.
* `F₁ F₂` is the disjoint union; for non-empty `F₁, F₂` on `k₁, k₂` vertices,
  `(F₁ ⋈ F₂)(i₁,i₂)` is the graph obtained by identifying vertex `i₁` of `F₁` with vertex `i₂` of
  `F₂` (it has `k₁ + k₂ - 1` vertices and `|E_{F₁}| + |E_{F₂}|` edges).
* Definition (label def:singular, Section 1.2): `γ` is (globally) singular if for any finite
  graphs `F₁` and `F₂` on `k₁` and `k₂` vertices,
  `t(F₁ F₂, γ) = (1/(k₁k₂)) ∑_{i₁,i₂} t((F₁ ⋈ F₂)(i₁,i₂), γ)`   (S3).
* `γ_p` is the graphon of the constant graph function `p`.

Conjecture: 'If γ is a singular graphon, then there exists a parameter p ∈ [0,1] such that
γ = γ_p. This parameter p is the edge density p = t(edge, γ).'

Reading choices:
* `[0,1]` is `unitInterval` with Lebesgue measure; Borel measurability is measurability of the
  uncurried function on `I × I`. We require symmetry everywhere (every a.e.-symmetric graph
  function is a.e. equal to a symmetric one, with the same graphon), which is what makes the
  edge product `∏_{{i,j}}` well defined via `Sym2.lift`.
* Finite graphs on `k` vertices are taken on `Fin k`; densities are invariant under relabelling.
  The paper defines `⋈` and `κ₂` for non-empty graphs, so (S3) is required for `k₁, k₂ ≥ 1`.
  The disjoint union is Mathlib's `F₁ ⊕g F₂`; the join `(F₁ ⋈ F₂)(i₁,i₂)` is realized on the vertex
  type `Fin k₁ ⊕ {j : Fin k₂ // j ≠ i₂}` as the image of `F₁ ⊕g F₂` under the map that sends
  `inr i₂` to `inl i₁` and is the identity otherwise.
* `γ = γ_p` in the space of graphons means `δ_□(g, p) = 0`. Since constant functions are fixed by
  Lebesgue isomorphisms and the cut norm is invariant under them, `δ_□(g,p) = ‖g - p‖_□`, which
  vanishes iff `g = p` almost everywhere on `[0,1]^2`. The conclusion is stated in that form; the
  second sentence of the conjecture (p is the edge density) is then automatic.
-/

namespace OMA.S_arxiv_2103_15741

open MeasureTheory unitInterval

/-- A graph function `g : [0,1]^2 → [0,1]`, Borel measurable and symmetric. -/
structure GraphFunction where
  g : I → I → ℝ
  measurable : Measurable (Function.uncurry g)
  nonneg : ∀ x y, 0 ≤ g x y
  le_one : ∀ x y, g x y ≤ 1
  symm : ∀ x y, g x y = g y x

/-- The homomorphism density `t(F, g) = ∫_{[0,1]^V} ∏_{{u,v} ∈ E_F} g(x_u, x_v) dx`. -/
noncomputable def density {V : Type} [Fintype V] (F : SimpleGraph V) (W : GraphFunction) : ℝ :=
  haveI := Classical.decRel F.Adj
  ∫ x : V → I, ∏ e ∈ F.edgeFinset,
    Sym2.lift ⟨fun a b => W.g (x a) (x b), fun a b => W.symm (x a) (x b)⟩ e

/-- The vertex map of the join: `inr i₂` is identified with `inl i₁`. -/
def glue {k₁ k₂ : ℕ} (i₁ : Fin k₁) (i₂ : Fin k₂) :
    Fin k₁ ⊕ Fin k₂ → Fin k₁ ⊕ {j : Fin k₂ // j ≠ i₂}
  | .inl a => .inl a
  | .inr j => if h : j = i₂ then .inl i₁ else .inr ⟨j, h⟩

/-- The join `(F₁ ⋈ F₂)(i₁,i₂)`: vertex `i₁` of `F₁` identified with vertex `i₂` of `F₂`. -/
def join {k₁ k₂ : ℕ} (F₁ : SimpleGraph (Fin k₁)) (F₂ : SimpleGraph (Fin k₂)) (i₁ : Fin k₁)
    (i₂ : Fin k₂) : SimpleGraph (Fin k₁ ⊕ {j : Fin k₂ // j ≠ i₂}) :=
  SimpleGraph.fromRel fun a b =>
    ∃ u v, glue i₁ i₂ u = a ∧ glue i₁ i₂ v = b ∧ (F₁ ⊕g F₂).Adj u v

/-- Singularity (Section 1.2 of the source): (S3) holds for all non-empty finite `F₁, F₂`. -/
def IsSingular (W : GraphFunction) : Prop :=
  ∀ (k₁ k₂ : ℕ) (F₁ : SimpleGraph (Fin k₁)) (F₂ : SimpleGraph (Fin k₂)), 0 < k₁ → 0 < k₂ →
    density (F₁ ⊕g F₂) W =
      (1 / ((k₁ : ℝ) * k₂)) * ∑ i₁ : Fin k₁, ∑ i₂ : Fin k₂, density (join F₁ F₂ i₁ i₂) W

/-- Conjecture: every singular graphon is a constant graphon `γ_p`. -/
theorem main : ∀ W : GraphFunction, IsSingular W →
    ∃ p ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ z ∂(volume : Measure (I × I)), W.g z.1 z.2 = p := by
  sorry

end OMA.S_arxiv_2103_15741
