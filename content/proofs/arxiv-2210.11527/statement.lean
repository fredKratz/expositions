import Mathlib

/-!
Đokić, Doroslovački and Bodroža-Pantić, arXiv:2210.11527, Conjecture 1.
Equality of the generating functions is expressed coefficientwise at each
positive length n+1. Rows and columns are numbered from zero. At the seam
row r in the first column is identified with row p-1-r in the next copy.
-/
namespace OMA.S_arxiv_2210_11527

/-- A choice of vertical and horizontal edges, indexed by their source. -/
abbrev Edges (m n : ℕ) := ZMod (n+1) → ZMod m → Bool × Bool

/-- A spanning 2-factor has two selected edge ends at every vertex.
This indexing retains parallel edges and counts a loop twice. -/
def Factor (m n : ℕ) (p : ZMod m) :=
  {F : Edges m n // ∀ c r,
    (F c r).1.toNat + (F c (r-1)).1.toNat +
    (F c r).2.toNat + (F (c-1) (if c = 0 then p-1-r else r)).2.toNat = 2}

theorem main : ∀ (m : ℕ), 1 < m → ∀ p q : Fin m,
    (Odd m ∨ (p : ℕ) % 2 = (q : ℕ) % 2) → ∀ n : ℕ,
    Nat.card (Factor m n (p.val : ZMod m)) = Nat.card (Factor m n (q.val : ZMod m)) := by sorry

end OMA.S_arxiv_2210_11527
