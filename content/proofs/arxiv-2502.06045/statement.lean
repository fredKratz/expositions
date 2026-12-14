import Mathlib

/-!
# Hardness of hypergraph edge deletion

Source: https://arxiv.org/html/2502.06045v1, Conjecture 1.3 (the NP-hardness part)
Credit: @leyanpan

For each fixed uniform hypergraph F with two intersecting edges, we state NP-hardness
in the decision form of the deletion problem. An instance is a uniform hypergraph G
and a threshold t. Acceptance means that deleting at most t edges from G leaves no
copy of F. Copies are subgraphs, so extra edges between the selected vertices are allowed.

For fixed uniformity k, the input writes the order and edge count in unary, followed
by the k vertex indices of each edge in increasing order, each in unary. The final
threshold is written in binary. This encoding is polynomially related to an ordinary
explicit encoding that lists the vertices and edges. NP-hardness uses polynomial-time
many-one reductions on binary inputs.
-/

namespace OMA.S_arxiv_2502_06045

/-- A simple k-uniform hypergraph on `Fin order`, presented by an edge list. -/
structure Hypergraph (k : ℕ) where
  order : ℕ
  edges : List (Finset (Fin order))
  nodup : edges.Nodup
  uniform : ∀ e ∈ edges, e.card = k

/-- A matching is a vertex-disjoint family of edges. -/
def IsMatching {k : ℕ} (F : Hypergraph k) : Prop :=
  ∀ e ∈ F.edges, ∀ f ∈ F.edges, e ≠ f → Disjoint e f

/-- The injective image of every edge of F is among the host edges. -/
def HasCopy {k n : ℕ} (F : Hypergraph k) (E : Finset (Finset (Fin n))) : Prop :=
  ∃ embed : Fin F.order ↪ Fin n, ∀ e ∈ F.edges, e.map embed ∈ E

/-- Order, edges, and deletion threshold for an instance. -/
abbrev Instance (k : ℕ) := Hypergraph k × ℕ

/-- A yes instance admits a set of at most the specified number of edge deletions. -/
def CanDelete {k : ℕ} (F : Hypergraph k) (I : Instance k) : Prop :=
  ∃ D : Finset (Finset (Fin I.1.order)),
    D ⊆ I.1.edges.toFinset ∧ D.card ≤ I.2 ∧ ¬ HasCopy F (I.1.edges.toFinset \ D)

/-- Encode a natural number as a sequence of ones terminated by a zero. -/
def unary (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

/-- Binary encoding of the host hypergraph and its deletion threshold. -/
def encodeInstance {k : ℕ} (I : Instance k) : List Bool :=
  unary I.1.order ++ unary I.1.edges.length ++
    I.1.edges.flatMap (fun e =>
      ((List.finRange I.1.order).filter (fun v => decide (v ∈ e))).flatMap
        (fun v => unary v.val)) ++
    Computability.encodeNat I.2

/-- A polynomial-time computation with finite alphabets on all stacks. -/
def PolyTime {α β : Type} (input : α → List Bool) (output : β → List Bool) (f : α → β) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime input output f,
    ∀ s, Finite (machine.tm.Γ s)

/-- Concatenate the input length, input bits, and witness bits. -/
def encodePair (p : List Bool × List Bool) : List Bool :=
  unary p.1.length ++ p.1 ++ p.2

/-- Membership in NP by a polynomial-time verifier and polynomially bounded witnesses. -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ (bound : Polynomial ℕ) (verify : List Bool × List Bool → Bool),
    PolyTime encodePair (fun b => [b]) verify ∧
    ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ bound.eval x.length ∧ verify (x, w) = true

/-- Every NP language has a polynomial-time reduction to the deletion decision problem for F. -/
def DeletionNPHard {k : ℕ} (F : Hypergraph k) : Prop :=
  ∀ L : List Bool → Prop, InNP L →
    ∃ reduce : List Bool → Instance k, PolyTime id encodeInstance reduce ∧
      ∀ x, L x ↔ CanDelete F (reduce x)

/-- The hardness assertion of Conjecture 1.3. -/
theorem main : ∀ k : ℕ, 3 ≤ k → ∀ F : Hypergraph k, ¬ IsMatching F → DeletionNPHard F := by
  sorry

end OMA.S_arxiv_2502_06045
