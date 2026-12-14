import OMAStatements.S_mo_372126

-- Degree-1 counterexample: P = X + 3, gamma = 4 (omitted on the disk since z = 1), z = 0, alpha = 1/2;
-- the factor is 1/2 and (1/2)*3 + (1/2)*1 = (1/2)*4.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372126.main) := fun h => by
  refine h 1 (.X + .C 3) (1 + 3) ?_ ?_ (fun _ _ _ => by simp_all) 0 2⁻¹ ?_ ?_ ?_ <;>
    norm_num [OMA.S_mo_372126.factor]
