import OMAStatements.S_oeis_a260310
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a260310.main) := fun h =>
  absurd (h 320320 323707 (by unfold OMA.S_oeis_a260310.IsPair; decide +kernel) (by decide) (by norm_num)) (by decide)
