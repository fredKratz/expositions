import Mathlib

/-!
# Equivalence of mortality notions for tree amoebas

Source: https://arxiv.org/abs/2401.07484 (Vladimir Gurvich, Matjaž Krnc, and Mikhail Vyalyi,
"Growing Trees and Amoebas' Replications", 2024), Section 2 and Section 4 (Conjecture 2).

An *amoeba* is a pair `A = (H, m)` consisting of a finite tree `H` and a root multiplicity
function `m : V(H) → ℕ`. For a fixed extension parameter `ℓ ≥ 1`, an `ℓ`-extension of `A` is
obtained from `H` by attaching `m(v)` pairwise vertex-disjoint paths of length `ℓ` (i.e., `P_{ℓ+1}`)
at each vertex `v` of `H`.

Given a copy `f` of `A` in a finite tree `T`, an `ℓ`-growth `T'` of `f` in `T` is a finite tree
containing both `T` and an `ℓ`-extension of `f` with the minimum possible number of edges
(equivalently, minimum number of vertices, since every tree on `n` vertices has `n - 1` edges).
A copy `f` is *dead* in `T` if `T` already contains an `ℓ`-extension of `f`, and *alive* otherwise;
strict growths (`T_{i+1} ≠ T_i`) correspond to `T.n < T'.n`.

An `ℓ`-growth sequence starting in `T` is a sequence `T = T_0, T_1, …` where each `T_{i+1}` is a
strict `ℓ`-growth of some alive copy of `A` in `T_i`. Following Section 2:
* `A` is *mortal w.r.t. `T`* if every maximal `ℓ`-growth sequence starting in `T` is finite
  (equivalently, there is no infinite `ℓ`-growth sequence starting in `T`);
* `A` is *immortal w.r.t. `T`* if every maximal `ℓ`-growth sequence starting in `T` is infinite
  (equivalently, there is no finite maximal `ℓ`-growth sequence starting in `T`);
* `A` is *(im)mortal* if `A` is (im)mortal w.r.t. `H`;
* `A` is *mortal w.r.t. any tree* if `A` is mortal w.r.t. every finite tree `T`.

Section 4 (Conjecture 2) conjectures that for every extension parameter `ℓ ≥ 1` and every amoeba
`A`, the three properties "`A` is mortal", "`A` is not immortal", and "`A` is mortal w.r.t. any
tree" are equivalent.
-/

namespace OMA.S_arxiv_2401_07484

/-- A finite tree on `Fin n`. -/
structure FinTree where
  n : ℕ
  G : SimpleGraph (Fin n)
  isTree : G.IsTree

/-- A tree amoeba `A = (H, m)`: a finite tree `H` with root multiplicities `m : Fin n → ℕ`. -/
structure Amoeba where
  n : ℕ
  H : SimpleGraph (Fin n)
  isTree : H.IsTree
  m : Fin n → ℕ

/-- The underlying finite tree `H` of an amoeba `A = (H, m)`. -/
def Amoeba.toFinTree (A : Amoeba) : FinTree :=
  ⟨A.n, A.H, A.isTree⟩

/-- An injective graph homomorphism (subgraph embedding) from `H` into `G`. -/
def IsSubgraphEmb {n N : ℕ} (H : SimpleGraph (Fin n)) (G : SimpleGraph (Fin N))
    (f : Fin n ↪ Fin N) : Prop :=
  ∀ u v, H.Adj u v → G.Adj (f u) (f v)

/-- The finite tree `T` contains an `ℓ`-extension of the copy `f` of `A`: `f` embeds `A.H` as a
subgraph of `T.G`, and for each vertex `u` of `A.H` there are `A.m u` paths of length `ℓ` in `T.G`
starting at `f u` whose remaining `ℓ` vertices are disjoint from `f(V(A.H))` and pairwise disjoint
across all paths. -/
def HasExtension (ℓ : ℕ) (A : Amoeba) (T : FinTree) (f : Fin A.n ↪ Fin T.n) : Prop :=
  IsSubgraphEmb A.H T.G f ∧
    ∃ p : (u : Fin A.n) → Fin (A.m u) → Fin (ℓ + 1) → Fin T.n,
      (∀ u j, p u j 0 = f u) ∧
      (∀ u j (t : Fin ℓ), T.G.Adj (p u j t.castSucc) (p u j t.succ)) ∧
      (∀ u j (t : Fin ℓ) w, p u j t.succ ≠ f w) ∧
      Function.Injective
        (fun x : (u : Fin A.n) × Fin (A.m u) × Fin ℓ => p x.1 x.2.1 x.2.2.succ)

/-- The finite tree `T'` contains `T` (via a subgraph embedding `ι`) together with an `ℓ`-extension
of the copy `f` of `A` inside `T`. -/
def ContainsExtAt (ℓ : ℕ) (A : Amoeba) (T T' : FinTree) (f : Fin A.n ↪ Fin T.n) : Prop :=
  ∃ ι : Fin T.n ↪ Fin T'.n, IsSubgraphEmb T.G T'.G ι ∧ HasExtension ℓ A T' (f.trans ι)

/-- `T'` is a strict `ℓ`-growth (`T' ≠ T`) of some alive copy `f` of `A` in `T`: `T'` contains `T`
and an `ℓ`-extension of `f`, has the minimum possible number of vertices (equivalently edges) among
all such finite trees, and satisfies `T.n < T'.n`. -/
def IsStrictGrowth (ℓ : ℕ) (A : Amoeba) (T T' : FinTree) : Prop :=
  ∃ f : Fin A.n ↪ Fin T.n,
    IsSubgraphEmb A.H T.G f ∧
    ContainsExtAt ℓ A T T' f ∧
    (∀ T'' : FinTree, ContainsExtAt ℓ A T T'' f → T'.n ≤ T''.n) ∧
    T.n < T'.n

/-- There exists an infinite `ℓ`-growth sequence of `A` starting in `T`. -/
def HasInfiniteGrowthSeq (ℓ : ℕ) (A : Amoeba) (T : FinTree) : Prop :=
  ∃ seq : ℕ → FinTree, seq 0 = T ∧ ∀ i, IsStrictGrowth ℓ A (seq i) (seq (i + 1))

/-- There exists a finite maximal `ℓ`-growth sequence of `A` starting in `T`. -/
def HasFiniteMaximalGrowthSeq (ℓ : ℕ) (A : Amoeba) (T : FinTree) : Prop :=
  ∃ (k : ℕ) (seq : Fin (k + 1) → FinTree),
    seq 0 = T ∧
    (∀ i : Fin k, IsStrictGrowth ℓ A (seq i.castSucc) (seq i.succ)) ∧
    (∀ T', ¬ IsStrictGrowth ℓ A (seq (Fin.last k)) T')

/-- `A` is mortal w.r.t. `T`: every maximal `ℓ`-growth sequence starting in `T` is finite. -/
def IsMortalWrt (ℓ : ℕ) (A : Amoeba) (T : FinTree) : Prop :=
  ¬ HasInfiniteGrowthSeq ℓ A T

/-- `A` is immortal w.r.t. `T`: every maximal `ℓ`-growth sequence starting in `T` is infinite. -/
def IsImmortalWrt (ℓ : ℕ) (A : Amoeba) (T : FinTree) : Prop :=
  ¬ HasFiniteMaximalGrowthSeq ℓ A T

/-- `A` is mortal (i.e., mortal w.r.t. its own underlying tree `H`). -/
def IsMortal (ℓ : ℕ) (A : Amoeba) : Prop :=
  IsMortalWrt ℓ A A.toFinTree

/-- `A` is immortal (i.e., immortal w.r.t. its own underlying tree `H`). -/
def IsImmortal (ℓ : ℕ) (A : Amoeba) : Prop :=
  IsImmortalWrt ℓ A A.toFinTree

/-- `A` is mortal w.r.t. every finite tree `T`. -/
def IsMortalAllTrees (ℓ : ℕ) (A : Amoeba) : Prop :=
  ∀ T : FinTree, IsMortalWrt ℓ A T

/-- Conjecture 2 of Gurvich–Krnc–Vyalyi (arXiv:2401.07484): for every extension parameter `ℓ ≥ 1`
and every amoeba `A`, the properties "`A` is mortal", "`A` is not immortal", and "`A` is mortal
w.r.t. any tree" are equivalent. -/
theorem main :
    ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ A : Amoeba,
      (IsMortal ℓ A ↔ ¬ IsImmortal ℓ A) ∧
      (IsMortal ℓ A ↔ IsMortalAllTrees ℓ A) := by
  sorry

end OMA.S_arxiv_2401_07484
