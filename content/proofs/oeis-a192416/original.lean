import OMAStatements.S_oeis_a192416

open OMA.S_oeis_a192416

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a192416.main) := by
  intro h
  have e k n (h : Nat.count Squarefree n = k ∧ Squarefree n) : Nat.nth Squarefree k = n :=
    h.1 ▸ Nat.nth_count h.2
  have := congrFun h 6
  simp [forming, a, e 4 6 (by decide +kernel), e 5 7 (by decide +kernel), e 6 10 (by decide +kernel)] at this
