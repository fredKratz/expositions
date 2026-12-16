import OMAStatements.S_oeis_a264866

theorem OMA.solution : type_of% @OMA.S_oeis_a264866.main := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨P, hPN, hP⟩ := Nat.exists_infinite_primes (N + 1)
  have := Nat.pow_log_le_self 2 hP.ne_zero
  have := Nat.lt_pow_succ_log_self one_lt_two P
  generalize Nat.log 2 P = x at *
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le ‹2 ^ x ≤ P›
  let Q a := (2 ^ (x + a) + (y - a)).Prime
  have h := Nat.findGreatest_spec (P := Q) y.zero_le (by simpa [Q])
  have m := fun m => @Nat.le_findGreatest m Q _ y
  have := Nat.findGreatest_le (P := Q) y
  generalize Nat.findGreatest Q y = a at *
  have : 2 ^ x + a ≤ 2 ^ (x + a) := by rw [pow_add]; nlinarith [@Nat.one_le_two_pow x, @Nat.lt_two_pow_self a]
  refine ⟨_, ⟨h, x + a, y - a, rfl, by rw [pow_succ] at *; omega, fun b _ _ hp => ?_⟩, by omega⟩
  have := m (a + b) (by omega) (by simpa [Q, add_assoc, Nat.sub_sub] using hp)
  omega
