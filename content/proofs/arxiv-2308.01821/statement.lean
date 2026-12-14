import Mathlib

/-! Conjecture 5.1 of Drton, Hollering and Wu, arXiv:2308.01821.
Vertices are labeled. A simple digraph has no loops or opposite arcs. -/
namespace OMA.S_arxiv_2308_01821

structure Digraph (n : ℕ) where
  arc : Fin n → Fin n → Bool
  asymm : ∀ i j, arc i j = true → arc j i = false

def neighbors {n} (G : Digraph n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => G.arc i j || G.arc j i

def childrenIn {n} (G : Digraph n) (i : Fin n) (S : Finset (Fin n)) : ℕ :=
  ∑ j ∈ S, (G.arc i j).toNat

def forwardClosed {n} (G : Digraph n) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j, G.arc i j = true → j ∈ S

def sameComponent {n} (G : Digraph n) (i j : Fin n) : Prop :=
  Relation.ReflTransGen (fun u v => G.arc u v = true) i j ∧
  Relation.ReflTransGen (fun u v => G.arc u v = true) j i

def noncomplete {n} (G : Digraph n) : Prop :=
  ∃ i j, i ≠ j ∧ j ∉ neighbors G i

def witness {n} (G H : Digraph n) : Prop :=
  ∃ i L, L ⊆ neighbors G i ∧
    (∀ j ∈ L, ∀ u ∈ neighbors G i, G.arc u j = true → u ∈ L) ∧
    childrenIn H i L < childrenIn G i L

theorem main : ∀ (n : ℕ) (G H : Digraph n), noncomplete G → noncomplete H →
    (∀ i, childrenIn G i Finset.univ = childrenIn H i Finset.univ) →
    (¬ ∀ i j, sameComponent G i j ↔ sameComponent H i j) → witness G H ∨ witness H G := by sorry

end OMA.S_arxiv_2308_01821

