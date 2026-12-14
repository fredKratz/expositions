import OMAStatements.S_oeis_a376466

-- The second supercongruence fails at p = 5, n = 2, r = 1; the kernel evaluates a 9 and a 1 mod 125.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376466.main) := fun h =>
  absurd (h.2 5 (by decide) le_rfl 2 1 one_le_two le_rfl) (by decide +kernel)
