import Mathlib

namespace OMA.S_arxiv_2009_08181

/-! We use the Bratteli-diagram formulation of the generic hyperoctahedral
centralizer conjecture (Wahl, Proposition 5.2 and Conjecture 5.7). A vertex
at level n consists of partitions of k and l with n = 2d + 2k + l. The
Young subgraph is d = k = 0. Central measures are described by the
projective system of their finite-level vertex probabilities. -/

abbrev Shapes (k l : ℕ) := Nat.Partition k × Nat.Partition l

/-- Addition of a single box to a Young diagram written as a multiset of rows. -/
def addBox {i j : ℕ} (a : Nat.Partition i) (b : Nat.Partition j) : Prop :=
  b.parts = 1 ::ₘ a.parts ∨
    ∃ r ∈ a.parts, b.parts = (r + 1) ::ₘ a.parts.erase r

/-- Dimension of the Young-graph vertex, counting standard tableaux. -/
noncomputable def tableaux : (i : ℕ) → Nat.Partition i → ℕ
  | 0, _ => 1
  | i + 1, b => by
    classical
    exact ∑ a : Nat.Partition i, if addBox a b then tableaux i a else 0

def near {i j : ℕ} (a : Nat.Partition i) (b : Nat.Partition j) : Prop :=
  a.parts = b.parts ∨ addBox a b ∨ addBox b a

/-- Relative multiplicities of predecessors within a fixed pair of sizes. -/
noncomputable def weight {k l i j : ℕ} (v : Shapes k l) (w : Shapes i j) : ℝ := by
  classical
  exact if near v.1 w.1 ∧ near v.2 w.2 then
    (tableaux k v.1 : ℝ) * tableaux l v.2 else 0

/-- Given the two predecessor sizes, the cotransition chooses an adjacent
shape pair in proportion to its product of Young dimensions. -/
noncomputable def youngKernel {k l i j : ℕ} (v : Shapes k l) (w : Shapes i j) : ℝ :=
  weight v w / ∑ u : Shapes k l, weight u w

/-- The shape-independent factor K(n,k,l) in the dimension of a vertex,
given by the four branches of the path-count recurrence in Lemma 5.8.
Terms involving a negative predecessor size are omitted. -/
def K : ℕ → ℕ → ℕ → ℕ
  | 0, k, l => if k = 0 ∧ l = 0 then 1 else 0
  | n + 1, k, l =>
    (if l = 0 then 0 else K n k (l-1)) +
    (l+1) * K n k (l+1) +
    (if k = 0 then 0 else (l+1) * K n (k-1) (l+1)) +
    (if l = 0 then 0 else (k+1) * K n (k+1) (l-1))

def level (d k l : ℕ) : ℕ := 2*d + 2*k + l

abbrev Law := (d k l : ℕ) → Shapes k l → ℝ

/-- Divide the endpoint probability by the common multiplicity K. -/
noncomputable def scaled (p : Law) (d k l : ℕ) (v : Shapes k l) : ℝ :=
  p d k l v / K (level d k l) k l

/-- Contribution of one successor size class, before its integer branching
factor. -/
noncomputable def back (p : Law) {k l : ℕ} (v : Shapes k l)
    (d' k' l' : ℕ) : ℝ :=
  ∑ w : Shapes k' l', youngKernel v w * scaled p d' k' l' w

/-- Coherence under the Bratteli cotransitions. The backward probability of
a predecessor size class is its term in the recurrence for K divided by
the successor's K. Within that class it is distributed by youngKernel.
Dividing the coherence equation by the predecessor's K cancels that factor. -/
def Central (p : Law) : Prop :=
  (∀ d k l v, 0 ≤ p d k l v) ∧
  p 0 0 0 default = 1 ∧
  ∀ d k l (v : Shapes k l),
    scaled p d k l v =
      back p v d k (l+1) +
      l * back p v (d+1) k (l-1) +
      l * back p v d (k+1) (l-1) +
      k * back p v (d+1) (k-1) (l+1)

/-- All central measures, including the ergodic ones corresponding to
extremal traces, are supported on the ordinary Young graph inside the
pascalized coupled Young graph. -/
theorem main : ∀ p : Law, Central p →
    ∀ d k l (v : Shapes k l), d ≠ 0 ∨ k ≠ 0 → p d k l v = 0 := by sorry

end OMA.S_arxiv_2009_08181
