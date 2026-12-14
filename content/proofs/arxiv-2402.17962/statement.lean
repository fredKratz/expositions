import Mathlib

/-!
Fabila-Monroy and collaborators, Conjecture 21. The Section 4 path
decomposition of J(n,k) is conjecturally optimal among tree decompositions.
By complementation one uses the representative k ≤ n/2. Subsets of [n]
are binary masks with element 1 at the most significant bit. For fixed
cardinality, larger masks therefore precede smaller masks lexicographically.
Two different vertices are adjacent exactly when they share a (k-1)-subset.
A Section 4 bag indexed by X contains the k-sets whose first and last
(k-1)-subsets enclose X. The indexing path uses the (k-1)-sets of [n-1].

Any finite tree can be rooted and numbered with parents before children.
A nonempty set of nodes induces a connected subtree exactly when it has
a top node and contains the parent of each of its other nodes. The main
inequality compares bag cardinalities; subtracting one gives widths.

Source: https://arxiv.org/abs/2402.17962
Credit: @marcusbuffett
-/
namespace OMA.S_arxiv_2402_17962

def weight : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, x => x%2 + weight t (x/2)

def sets (n k : ℕ) : List ℕ := (List.range (2^n)).filter (fun v => weight n v == k)
def contains (v f : ℕ) : Bool := v &&& f == f

def paperBag (n k q v : ℕ) : Bool :=
  let faces := (sets n (k-1)).filter (contains v)
  faces.any (fun f => q ≤ f) && faces.any (fun f => f ≤ q)

def load (n k : ℕ) (bag : ℕ → Bool) : ℕ := ((sets n k).filter bag).length

def decomposition (n k count : ℕ) (parent : ℕ → ℕ) (bag : ℕ → ℕ → Bool) : Prop :=
  0 < count ∧ (∀ j, 0 < j → j < count → parent j < j) ∧
    (∀ v ∈ sets n k, ∃ top < count, bag top v ∧
      ∀ j < count, bag j v → j ≠ top → top < j ∧ bag (parent j) v) ∧
    (∀ u ∈ sets n k, ∀ v ∈ sets n k, u ≠ v →
      ∀ f ∈ sets n (k-1), contains u f → contains v f →
        ∃ j < count, bag j u ∧ bag j v)

theorem main : ∀ n k : ℕ, 2 ≤ k → 2*k ≤ n → ∀ q ∈ sets n (k-1), q%2 = 0 →
    ∀ count parent bag, decomposition n k count parent bag →
      ∃ j < count, load n k (paperBag n k q) ≤ load n k (bag j) := by sorry

end OMA.S_arxiv_2402_17962
