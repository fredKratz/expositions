import OMAStatements.S_mo_270237

open OMA.S_mo_270237

-- Split d into 2t or 2t+1, expand with ring_nf, split the if, and finish with omega
-- (omega treats the powers of t as atoms); the three sample dates go by simp.
theorem OMA.solution : type_of% @OMA.S_mo_270237.main :=
  ⟨fun d m y _ => by unfold equation; rcases d.even_or_odd' with ⟨t, rfl | rfl⟩ <;> ring_nf <;> split_ifs <;> omega,
   by simp [validDate, equation]⟩
