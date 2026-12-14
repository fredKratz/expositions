import OMAStatements.S_mo_208467
open OMA.S_mo_208467 Matrix

-- Same witness, all in term mode: entrywise simp for tangency, one entry for nonvanishing, a zero column for the determinant.
theorem OMA.solution : type_of% @OMA.S_mo_208467.main := fun _ _ =>
  ⟨fromRows 0 (single 0 0 1), by ext; simp [standardFrame, mul_apply], ne_of_apply_ne (· (.inr 0) 0) (by simp), det_eq_zero_of_column_eq_zero 1 fun _ => by simp [mul_apply]⟩
