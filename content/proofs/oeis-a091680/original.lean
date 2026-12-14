import OMAStatements.S_oeis_a091680

/-!
A shorter certificate for the existing counterexample, not a new first disproof.
Counterexample and iteration indices from the merged proof credited to @RiverMint78;
statement by @Dugongue. Shorter certificate: @aleksandralekseev78140-star.
The finite universal check below runs in Lean's kernel, with no native decision axiom.
-/

open OMA.S_oeis_a091680 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a091680.main) := by
  intro bound
  let steps : Finset ℕ := {0, 3, 15, 25, 26, 28, 30, 31, 33, 36, 46, 51, 60}
  exact (by decide : ¬ steps.card ≤ 12) (bound 9183438626 (by decide) steps (by
    unfold IsPalin4
    decide +kernel))
