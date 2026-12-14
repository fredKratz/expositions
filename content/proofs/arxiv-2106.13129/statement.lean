import Mathlib

namespace OMA.S_arxiv_2106_13129

private def shiftedEdge (edges : List (ℕ × ℕ)) (start u v : ℕ) : Prop :=
  ∃ e ∈ edges, u = start + e.1 ∧ v = start + e.2

/-- Figure 1. The two end blocks are copies of a subdivided K₄, joined
through a chain of k diamonds with an edge between consecutive blocks. -/
private def delta (k : ℕ) : SimpleGraph (Fin (4 * k + 10)) :=
  SimpleGraph.fromRel fun u v =>
    let cap : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)]
    let diamond : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)]
    shiftedEdge cap 0 u.val v.val ∨
    shiftedEdge cap 0 (4 * k + 9 - u.val) (4 * k + 9 - v.val) ∨
    (∃ i : Fin k, shiftedEdge diamond (5 + 4 * i.val) u.val v.val) ∨
    (∃ i : Fin (k + 1), u.val = 4 + 4 * i.val ∧ v.val = 5 + 4 * i.val)

/-- Figures 3 and 4. Each middle block consists of K₄ and two terminals
attached to the two disjoint pairs in K₄. The D₁ caps and consecutive
middle blocks meet at their shared terminals. -/
private def gamma (k : ℕ) : SimpleGraph (Fin (5 * k + 11)) :=
  SimpleGraph.fromRel fun u v =>
    let cap : List (ℕ × ℕ) :=
      [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 5), (4, 5)]
    let middle : List (ℕ × ℕ) :=
      [(0, 1), (0, 2), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)]
    shiftedEdge cap 0 u.val v.val ∨
    shiftedEdge cap 0 (5 * k + 10 - u.val) (5 * k + 10 - v.val) ∨
    (∃ i : Fin k, shiftedEdge middle (5 + 5 * i.val) u.val v.val)

private def IsGap {order : ℕ → ℕ} (G : (k : ℕ) → SimpleGraph (Fin (order k)))
    (interval : Set ℝ) : Prop := by
  classical
  exact Set.OrdConnected interval ∧
    ∀ k : ℕ, Disjoint interval (spectrum ℝ ((G k).adjMatrix ℝ))

/-- Conjectures 5.4 and 5.9 of Abdi and Ghorbani. Maximality is with
respect to inclusion among intervals avoiding the spectra of the whole
sequence. The parameter k is the number of middle blocks. -/
theorem main :
    Maximal (IsGap delta) (Set.Ioc 1 (Real.sqrt 5)) ∧
    Maximal (IsGap gamma) (Set.Icc ((-1 + Real.sqrt 17) / 2) 3) := by
  sorry

end OMA.S_arxiv_2106_13129
