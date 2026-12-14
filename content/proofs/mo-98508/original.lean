import OMAStatements.S_mo_98508

-- H i j = top if i <= j else bot; parts 1-3 by one split_ifs/simp_all/omega tail,
-- and a i = a (max i 0) = a 0 = 1 from naturality with f = 1.
theorem OMA.solution : type_of% @OMA.S_mo_98508.main := by
  refine ⟨(if · ≤ · then ⊤ else ⊥), ?_, ?_, ?_, ⟨1, 0, 1, by simp⟩,
    fun _ _ _ _ _ _ hn i => by ext; have := hn i (i ⊔ 0) 1; have := hn 0 (i ⊔ 0) 1; simp_all⟩ <;>
  dsimp <;> intros <;> split_ifs at * <;> simp_all <;> omega
