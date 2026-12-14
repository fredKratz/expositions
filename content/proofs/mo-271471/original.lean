import OMAStatements.S_mo_271471

/-! Four trials with `p = 9/40` and `d = 1/20` give a larger
score at threshold one than the proposed choice at threshold two. -/

open OMA.S_mo_271471

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_271471.main) := by
  intro h
  have hle := h 4 ⟨2, by decide⟩ (1 / 20) (by norm_num) (by norm_num)
    (9 / 40) (by norm_num) (by norm_num)
  norm_num [score, mass, Finset.sum_range_succ, Nat.choose] at hle
