import OMAStatements.S_mo_404383

open OMA.S_mo_404383

theorem OMA.solution : type_of% @OMA.S_mo_404383.main := by
  refine ⟨id, id, ![0, 0, 2], ![1, 1, 2], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    exact Iff.rfl
  · unfold GaloisConnection
    decide
  · intro A B
    rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
