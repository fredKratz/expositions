import Mathlib

/-!
# Counting tilings by translates of a fixed-size tile

Source: https://arxiv.org/abs/2303.06717, Definitions 2–4 and Conjecture 1.
A tiling is an ordered pair (A,B) for which the sets A + b, b ∈ B, partition C.
The paper counts the representatives with 0 ∈ B and all coordinates of B nonnegative.
In particular A is a subset of C. The comparison interval is [1,n] in one dimension.

The finite enumeration below places A at translation zero, then covers the remaining
points. At any chosen uncovered point r, a covering translate must have displacement
r − a for some a ∈ A. Each such translate lying entirely in the uncovered set can be
removed. The recursion records precisely the disjoint covers and terminates because
each placement covers r. Finsets identify repeated descriptions of the same pair.
-/

namespace OMA.S_arxiv_2303_06717

abbrev Point (d : ℕ) := Fin d → ℤ

def pivot {d : ℕ} (R : Finset (Point d)) (h : R.Nonempty) : Point d := by
  letI : LinearOrder (Point d) := LinearOrder.lift' List.ofFn List.ofFn_injective
  exact R.min' h

def covers {d : ℕ} (A : Finset (Point d)) :
    ℕ → Finset (Point d) → Finset (Finset (Point d))
  | 0, R => if R = ∅ then {∅} else ∅
  | fuel + 1, R =>
    if h : R.Nonempty then
      A.biUnion fun a =>
        let b := pivot R h - a
        let tile := A.image (fun x => x + b)
        if (∀ i, 0 ≤ b i) ∧ tile ⊆ R then
          (covers A fuel (R \ tile)).image (insert b)
        else ∅
    else {∅}

def tilings {d : ℕ} (α : ℕ) (C : Finset (Point d)) :
    Finset (Finset (Point d) × Finset (Point d)) :=
  (C.powersetCard α).biUnion fun A =>
    (covers A C.card (C \ A)).image (fun B => (A, insert 0 B))

def interval (n : ℕ) : Finset (Point 1) :=
  (Finset.range n).image fun (i : ℕ) _ => (i : ℤ) + 1

theorem main : ∀ α n d : ℕ, 0 < α → 0 < n → 0 < d →
    ∀ C : Finset (Point d), C.card = n →
      (tilings α C).card ≤ (tilings α (interval n)).card := by sorry

end OMA.S_arxiv_2303_06717
