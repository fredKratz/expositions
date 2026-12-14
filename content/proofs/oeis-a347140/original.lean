import OMAStatements.S_oeis_a347140

open OMA.S_oeis_a347140

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a347140.main) := by
  intro h
  apply h 38532 (by decide) ⟨[5, 3, 2], by decide, ⟨[3, 8], [], rfl⟩⟩ 6
  exact ⟨[8, 5, 3, 2, 1, 1, 1], [], by decide⟩
