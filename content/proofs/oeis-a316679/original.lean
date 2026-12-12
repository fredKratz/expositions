import OMAStatements.S_oeis_a316679

open OMA.S_oeis_a316679

private def onCycle (n : ℕ) : Prop :=
  n = 1376 ∨ n = 8016 ∨ n = 5346 ∨ n = 2970 ∨ n = 1650

private theorem cycleFacts {n : ℕ} (h : onCycle n) :
    onCycle (step n) ∧ step n ≠ n ∧ n ≤ 8016 := by
  unfold onCycle at h ⊢
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem orbitOnCycle (k : ℕ) : onCycle (orbit 1376 k) := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih => exact (cycleFacts ih).1

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a316679.main) := by
  intro claimed
  rcases claimed 1376 (by decide) with ⟨k, fixed⟩ | grows
  · exact (cycleFacts (orbitOnCycle k)).2.1 fixed
  · obtain ⟨K, above⟩ := grows 8016
    exact (Nat.not_lt_of_ge (cycleFacts (orbitOnCycle K)).2.2) (above K le_rfl)
