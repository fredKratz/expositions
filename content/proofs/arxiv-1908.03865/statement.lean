import Mathlib

/-!
# Linking of three triangles in 3-space

Source: https://arxiv.org/abs/1908.03865 (E. Kogan, v3, 6 Aug 2021)
Credit: @myonlinecode1988

We formalize **Conjecture 6(a)** (Classification Conjecture) of the paper, which the abstract
states as: any unordered triple of pairwise disjoint triangles in 3-space belongs to one of the
5 types of such triples listed in the paper. In the body of the paper:

  (a) Any unordered triple of triangles belongs to one of the types of triples listed in
  Proposition 3(b),

and Proposition 3(b) lists: trivial, Borromean, type 1, type 2 and type 3.
Only item (a) is formalized (not item (b), not Conjecture 4, not the algorithmic claim).

Conventions and definitions of the paper, followed verbatim:
* A triangle is the outline (union of the three edges) of a non-degenerate triangle, as a subset
  of 3-space (vertices unnumbered, triangles unoriented).
* When considering an (ordered or unordered) set of triangles, the triangles are required to be
  disjoint; such sets with 2 and 3 elements are called pairs and triples.
* `⟨X⟩` is the convex hull. Three points always lie in a plane, so `⟨ACC'⟩` and `⟨BCC'⟩` are
  (possibly degenerate) filled planar triangles, as in the paper.
* Elementary move of a set `L`: replace a triangle `ABC` of `L` by `ABC'`, where `C'` is a point
  outside the line `AB` such that `(⟨ACC'⟩ ∪ ⟨BCC'⟩) ∩ Δ = ∅` for every other triangle `Δ` of `L`.
  Two sets are combinatorially isotopic if one can be obtained from the other by a sequence of
  elementary moves. For unordered sets, the triangles of the two sets may be matched in any order.
* A set (pair or triple) is trivial if it is combinatorially isotopic to a set of triangles with
  pairwise disjoint convex hulls.
* An ordered pair `(Δ₁, Δ₂)` is linked if `Δ₁` meets `⟨Δ₂⟩` in exactly one point `P` and the two
  segments of `Δ₁` going out of `P` are on the opposite sides of the plane containing `Δ₂`.
  An unordered pair `{Δ₁, Δ₂}` is linked if both ordered pairs are linked.
* `T^B`: `Δ₀` with vertices `(2,0,0), (-2,±1,0)`; `Δⱼ` is obtained from `Δⱼ₋₁` by the cyclic
  permutation `x → y → z → x` of the coordinates. An unordered triple is Borromean if it is
  combinatorially isotopic to `T^B`. (The two readings of the cyclic permutation only swap
  `Δ₁` and `Δ₂`, giving the same unordered triple.)
* A triple of type `i` (`i = 1, 2, 3`) is an unordered triple such that `i` pairs of its
  triangles are linked and the remaining such pairs are trivial.

Remark (context, not used below): the paper proves (Theorem 2) that every pair is either trivial
or linked, and not both. So the statement below is equivalent to the paper's remark that every
unordered 3-linked triple (all three pairs trivial, but the triple not trivial; this is not
type 3) is combinatorially isotopic to `T^B`. No general position is assumed, as in the paper.

An unordered triple is represented by an indexing `L : Fin 3 → Set E`; all notions below for
unordered triples are invariant under re-indexing.
-/

namespace OMA.S_arxiv_1908_03865

/-- Euclidean 3-space. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The outline of the triangle with vertices `A B C`. -/
def outline (A B C : E) : Set E :=
  segment ℝ A B ∪ segment ℝ B C ∪ segment ℝ C A

/-- `S` is (the outline of) a non-degenerate triangle. -/
def IsTriangle (S : Set E) : Prop :=
  ∃ A B C : E, AffineIndependent ℝ ![A, B, C] ∧ S = outline A B C

/-- An (indexed) set of `n` triangles: non-degenerate triangles, pairwise disjoint. -/
def IsTriangleSet {n : ℕ} (L : Fin n → Set E) : Prop :=
  (∀ i, IsTriangle (L i)) ∧ ∀ i j, i ≠ j → Disjoint (L i) (L j)

/-- An elementary move transforms the set of triangles `L` into `L'`: some triangle `L j`, with
its vertices labelled `A, B, C` in any way, is replaced by `ABC'`, where `C'` is outside the line
`AB` and `⟨ACC'⟩ ∪ ⟨BCC'⟩` misses every other triangle of `L`. -/
def ElementaryMove {n : ℕ} (L L' : Fin n → Set E) : Prop :=
  IsTriangleSet L ∧
  ∃ (j : Fin n) (A B C C' : E),
    AffineIndependent ℝ ![A, B, C] ∧ L j = outline A B C ∧
    C' ∉ line[ℝ, A, B] ∧
    (∀ i, i ≠ j →
      Disjoint (convexHull ℝ {A, C, C'} ∪ convexHull ℝ {B, C, C'}) (L i)) ∧
    L' = Function.update L j (outline A B C')

/-- Combinatorial isotopy of ordered sets of triangles: one can be obtained from the other by a
(finite, possibly empty) sequence of elementary moves. -/
def CombIsotopic {n : ℕ} (L M : Fin n → Set E) : Prop :=
  Relation.ReflTransGen ElementaryMove L M ∨ Relation.ReflTransGen ElementaryMove M L

/-- Combinatorial isotopy of unordered sets of triangles (each indexed by `Fin n`): the sets are
combinatorially isotopic after matching their triangles in some order. -/
def UCombIsotopic {n : ℕ} (L M : Fin n → Set E) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), CombIsotopic L (M ∘ σ)

/-- An unordered set of triangles is trivial if it is combinatorially isotopic to a set of
triangles with pairwise disjoint convex hulls. -/
def IsTrivial {n : ℕ} (L : Fin n → Set E) : Prop :=
  ∃ M : Fin n → Set E, IsTriangleSet M ∧
    (∀ i j, i ≠ j → Disjoint (convexHull ℝ (M i)) (convexHull ℝ (M j))) ∧
    UCombIsotopic L M

/-- The ordered pair `(Δ₁, Δ₂)` is linked: `Δ₁ ∩ ⟨Δ₂⟩ = {P}` and the two segments of `Δ₁`
going out of `P` lie on opposite sides of the plane of `Δ₂`. The vertices of `Δ₁` may be
labelled `A, B, C` in any way, so `P` is either a vertex, called `A`, or an interior point of an
edge, called `AB`. If `P = A`, the two segments going out of `P` are `AB` and `AC`; if `P` is inside
the edge `AB`, they are `PA` and `PB`. As `P` lies on the plane, a segment `PX` lies (except for
`P`) strictly on one side of the plane iff `X` does. (Since `P` is not on `Δ₂` and is the only
point of `Δ₁` in `⟨Δ₂⟩`, no segment of `Δ₁` going out of `P` can lie in the plane of `Δ₂`, so the
strict and the weak readings of opposite sides agree.) -/
def IsLinkedOrd (Δ₁ Δ₂ : Set E) : Prop :=
  ∃ P : E, Δ₁ ∩ convexHull ℝ Δ₂ = {P} ∧
    ∃ A B C : E, AffineIndependent ℝ ![A, B, C] ∧ Δ₁ = outline A B C ∧
      ((P = A ∧ (affineSpan ℝ Δ₂).SOppSide B C) ∨
        (P ∈ openSegment ℝ A B ∧ (affineSpan ℝ Δ₂).SOppSide A B))

/-- An unordered pair `{Δ₁, Δ₂}` is linked if both ordered pairs are linked. -/
def IsLinkedPair (Δ₁ Δ₂ : Set E) : Prop :=
  IsLinkedOrd Δ₁ Δ₂ ∧ IsLinkedOrd Δ₂ Δ₁

/-- The unordered pair `{Δ₁, Δ₂}`, as a set of two triangles by itself, is trivial. -/
def IsTrivialPair (Δ₁ Δ₂ : Set E) : Prop :=
  IsTrivial ![Δ₁, Δ₂]

/-- The triple `T^B`: `Δ₀` with vertices `(2,0,0), (-2,1,0), (-2,-1,0)`, and its images under
the cyclic permutation of coordinates `(a, b, c) ↦ (c, a, b)` and its square. -/
def TB : Fin 3 → Set E :=
  ![outline !₂[2, 0, 0] !₂[-2, 1, 0] !₂[-2, -1, 0],
    outline !₂[0, 2, 0] !₂[0, -2, 1] !₂[0, -2, -1],
    outline !₂[0, 0, 2] !₂[1, 0, -2] !₂[-1, 0, -2]]

/-- An unordered triple is Borromean if it is combinatorially isotopic to `T^B`. -/
def IsBorromean (L : Fin 3 → Set E) : Prop :=
  UCombIsotopic L TB

/-- An unordered triple is of type `i`: exactly `i` of its three (unordered) pairs are linked
and each of the remaining pairs is trivial. -/
def IsOfType (i : ℕ) (L : Fin 3 → Set E) : Prop :=
  {p : Fin 3 × Fin 3 | p.1 < p.2 ∧ IsLinkedPair (L p.1) (L p.2)}.ncard = i ∧
    ∀ j k : Fin 3, j < k → ¬ IsLinkedPair (L j) (L k) → IsTrivialPair (L j) (L k)

/-- **Conjecture 6(a)** (Kogan, Classification Conjecture): every unordered triple of pairwise
disjoint non-degenerate triangles in 3-space is trivial, Borromean, or of type 1, 2 or 3. -/
theorem main : ∀ L : Fin 3 → Set E, IsTriangleSet L →
    IsTrivial L ∨ IsBorromean L ∨ IsOfType 1 L ∨ IsOfType 2 L ∨ IsOfType 3 L := by
  sorry

end OMA.S_arxiv_1908_03865
