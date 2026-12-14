import OMAStatements.S_mo_55590

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_55590.main) := by
  intro h
  have := h 5 (by decide) ![4, 1, 1, 1, 1] (by intro i; fin_cases i <;> norm_num) 2 (by decide)
  norm_num [OMA.S_mo_55590.powerSum, Fin.sum_univ_succ] at this
