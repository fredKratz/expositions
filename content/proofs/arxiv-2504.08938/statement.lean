import Mathlib

namespace OMA.S_arxiv_2504_08938

open scoped BigOperators

private abbrev Box (d n : ℕ) :=
  {x : Fin d → ℤ // ∀ i, (x i).natAbs ≤ 2 * n}

private abbrev Edge (d n : ℕ) := Sym2 (Box d n)

private def adjacent {d n : ℕ} (x y : Box d n) : Prop :=
  (∑ i : Fin d, (x.val i - y.val i).natAbs) = 1

private def isGridEdge {d n : ℕ} (e : Edge d n) : Prop :=
  ∃ x y : Box d n, adjacent x y ∧ e = s(x, y)

/-- `true` marks a high-weight edge. Only unordered neighboring pairs
occur in a path, so other values of the assignment are immaterial. -/
private noncomputable def passageTime {d n : ℕ} (a b : ℝ)
    (ω : Edge d n → Bool) (x y : Box d n) : ℝ :=
  sInf {t : ℝ | ∃ p : List (Box d n), p.head? = some x ∧ p.getLast? = some y ∧
    p.Nodup ∧ p.IsChain adjacent ∧
    t = ((p.zip p.tail).map fun uv => if ω (s(uv.1, uv.2)) then b else a).sum}

/-- A term of the mixed difference forces the edges in `T` high and
those in `S \ T` low, with a minus sign for each low assignment. -/
private noncomputable def mixedDifference {d n : ℕ} (a b : ℝ)
    (x y : Box d n) (S : Finset (Edge d n)) (ω : Edge d n → Bool) : ℝ := by
  classical
  exact ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
    passageTime a b (fun e => if e ∈ S then decide (e ∈ T) else ω e) x y

private def normalizedValues (d k : ℕ) (a b : ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (x y : Box d n) (S : Finset (Edge d n)) (ω : Edge d n → Bool),
    0 < n ∧ x ≠ y ∧ S.card = k ∧ (∀ e ∈ S, isGridEdge e) ∧
      r = mixedDifference a b x y S ω / (b - a)}

/-- Matić, Radoičić and Stefanica, arXiv:2504.08938, Conjecture 1.4
(https://arxiv.org/html/2504.08938).
The normalized mixed passage-time differences have the stated extrema
as the box, source and sink, perturbed edge set and environment vary.
This uses the box model of Section 1.1 and the endpoint convention of
Section 3. A positive edge weight allows a minimizing simple path. -/
theorem main :
    ∀ d : ℕ, 3 ≤ d → ∀ k : ℕ, 2 ≤ k → ∀ a b : ℝ, 0 < a → a < b →
      let central : ℝ := ((k - 2).choose ((k - 1) / 2) : ℝ)
      IsGreatest (normalizedValues d k a b) central ∧
        IsLeast (normalizedValues d k a b) (-central) := by
  sorry

end OMA.S_arxiv_2504_08938
