import OMAStatements.S_oeis_a395721

-- Initial Lean proof: @3e3dev (PR #43704).
open OMA.S_oeis_a395721 UniqueFactorizationMonoid in
theorem OMA.solution : type_of% @OMA.S_oeis_a395721.main := by
  intro n _ oddTerm
  rw [a, dif_neg]
  rintro ⟨k, hk⟩
  obtain ⟨positive, leftDiv, rightDiv⟩ := (Finset.mem_filter.mp hk).2
  have evenDiv (x : ℕ) (hx : x ≠ 0) (h : 2 ∣ x) : 2 ∣ radical x :=
    (dvd_radical_iff_of_irreducible Nat.prime_two hx).2 h
  grind [dvd_trans, Odd.not_two_dvd_nat]
