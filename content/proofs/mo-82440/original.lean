import OMAStatements.S_mo_82440

-- The same geometric sequence supplies both witnesses.
theorem OMA.solution : type_of% @OMA.S_mo_82440.main := by
  constructor <;> refine ⟨fun n => 63 * (2 ^ n)^2, fun n => ⟨3969 * (2 ^ n)^3, ?_, ?_⟩⟩
  all_goals first
    | grind [Rat.pow_succ, Int.pow_succ]
    | apply_rules [Rat.mul_pos, Int.mul_pos, Rat.pow_pos, Int.pow_pos] <;> decide
