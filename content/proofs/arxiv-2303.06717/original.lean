import OMAStatements.S_arxiv_2303_06717
import Mathlib

/-!
Take an interval of length 18 and, separately, the eight subset sums of 1, 3, 9.
Both pieces can be partitioned into pairs of each of the three differences 1, 3,
and 9. Their disjoint union therefore has at least three tilings by two-point
tiles. The comparison interval of length 26 has just the two differences 1 and 13.
-/


open OMA.S_arxiv_2303_06717

noncomputable def exampleSet : Finset (Point 1) :=
  interval 18 ∪ (({20, 21, 23, 24, 29, 30, 32, 33} : Finset ℤ).image fun z _ => z)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem bounds : exampleSet.card = 26 ∧ 3 ≤ (tilings 2 exampleSet).card ∧
    (tilings 2 (interval 26)).card = 2 := by decide +kernel


theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2303_06717.main) := by
  intro h
  obtain ⟨hc, hl, hr⟩ := bounds
  have := h 2 26 1 (by decide) (by decide) (by decide) exampleSet hc
  omega
