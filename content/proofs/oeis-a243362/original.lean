import OMAStatements.S_oeis_a243362

-- 97000006 = 2 * 48500003 is a composite term: its divisors 1, 2, 48500003, 97000006 use each nonzero digit once.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a243362.main) := fun h => by
  simpa using (Set.ext_iff.1 h.2 (2 * 48500003)).1 ⟨⟨by simp, by rw [Nat.divisors_mul, (by norm_num : Nat.Prime 48500003).divisors]; decide +kernel⟩, by norm_num⟩
