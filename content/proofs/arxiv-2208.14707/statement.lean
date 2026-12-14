import Mathlib

/-!
# Local antimagic chromatic number of lexicographic products: Conjecture 2.2

Source: G.-C. Lau, W.-C. Shiu, K. Premalatha, R. Zhang, M. Nalliah, https://arxiv.org/abs/2208.14707, *A note on local antimagic chromatic number of
lexicographic product graphs*, Conjecture 2.2 (also stated as (ii) in the abstract).

A bijection `f : E(Γ) → {1, …, |E(Γ)|}` is a local antimagic labeling of `Γ` if adjacent vertices
have distinct vertex sums `f⁺(u) = ∑_{e ∋ u} f(e)`. The number of colors of `f` is the number of
distinct vertex sums, and `χ_la(Γ)` is the minimum number of colors over all local antimagic
labelings. `G[H]` is the lexicographic product: `(u,u') ~ (v,v')` iff `uv ∈ E(G)`, or `u = v` and
`u'v' ∈ E(H)`.

Conjecture 2.2: for `k ≥ 1` and graphs `G`, `H`,
`χ_la(G[H]) = χ(G)χ(H)` if and only if `χ(G)χ(H) = 2χ(H) + ⌈χ(H)/k⌉`,
where `2k+1` is the length of a shortest odd cycle in `G`.

Formalization notes:
* As in the paper, `G` is a finite connected simple graph and `H` is a finite non-null graph
  (it has an edge). We also assume that `G[H]` is local antimagic, so that `χ_la(G[H])` is defined.
* A labeling is a map `f : Sym2 V → ℕ` that is injective on the edge set and takes the edge set
  into `{1, …, |E|}`; for a finite edge set this is exactly a bijection onto `{1, …, |E|}`.
* `χ` is `chromaticNumber` read in `ℕ` (finite for finite graphs), and `⌈χ(H)/k⌉` is the natural
  number ceiling `(χ(H) + k - 1) / k`.
* The length of a shortest odd cycle in `G` is `2k+1` means: `G` has a cycle of length `2k+1` and every
  odd cycle of `G` has length at least `2k+1`.
-/

namespace OMA.S_arxiv_2208_14707

open SimpleGraph Finset

/-- The lexicographic product `G[H]`. -/
def lex {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := G.Adj p.1 q.1 ∨ (p.1 = q.1 ∧ H.Adj p.2 q.2)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.1.symm, h.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun h => G.loopless.irrefl _ h) (fun h => H.loopless.irrefl _ h.2)⟩

instance {V W : Type} [DecidableEq V] (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] : DecidableRel (lex G H).Adj :=
  fun p q => inferInstanceAs (Decidable (G.Adj p.1 q.1 ∨ (p.1 = q.1 ∧ H.Adj p.2 q.2)))

section
variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj]

/-- The vertex sum `f⁺(u)`. -/
def vertexSum (f : Sym2 V → ℕ) (u : V) : ℕ := ∑ e ∈ Γ.incidenceFinset u, f e

/-- `f` is a local antimagic labeling of `Γ`. -/
def IsLocalAntimagic (f : Sym2 V → ℕ) : Prop :=
  Set.InjOn f Γ.edgeSet ∧ (∀ e ∈ Γ.edgeSet, 1 ≤ f e ∧ f e ≤ Γ.edgeFinset.card) ∧
    ∀ u v, Γ.Adj u v → vertexSum Γ f u ≠ vertexSum Γ f v

/-- The number of colors induced by `f`. -/
def colors (f : Sym2 V → ℕ) : ℕ := (univ.image (vertexSum Γ f)).card

/-- The local antimagic chromatic number `χ_la(Γ)`. -/
noncomputable def chiLa : ℕ := sInf {c | ∃ f, IsLocalAntimagic Γ f ∧ colors Γ f = c}
end

/-- The chromatic number of a finite graph, as a natural number. -/
noncomputable def chi {V : Type} (G : SimpleGraph V) : ℕ := G.chromaticNumber.toNat

/-- The length of a shortest odd cycle of `G` is `m`. -/
def ShortestOddCycle {V : Type} (G : SimpleGraph V) (m : ℕ) : Prop :=
  (∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = m) ∧
    ∀ v, ∀ p : G.Walk v v, p.IsCycle → Odd p.length → m ≤ p.length

theorem main : ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] (k : ℕ),
    1 ≤ k → G.Connected → H.edgeSet.Nonempty → ShortestOddCycle G (2 * k + 1) →
    (∃ f, IsLocalAntimagic (lex G H) f) →
    (chiLa (lex G H) = chi G * chi H ↔ chi G * chi H = 2 * chi H + (chi H + k - 1) / k) := by
  sorry

end OMA.S_arxiv_2208_14707
