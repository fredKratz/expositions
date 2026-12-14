import OMAStatements.S_oeis_a306366

theorem OMA.solution : type_of% @OMA.S_oeis_a306366.main := by
  intro K p q a hv hK hp1 hp _ hd hq1 hq ha n hn
  have hg (j : ℕ) : 1 ≤ p (j + 1) := by
    induction j with
    | zero => simp [hp1]
    | succ j ih => rw [hp (j + 1) (by omega)]; omega
  have hr (j : ℕ) : K (p (j + 1)) = j % 2 + 1 := by
    induction j with
    | zero => rw [hp1, hK]
    | succ j ih => have := hd (j + 1) (by omega); have := hv _ (hg (j + 1)); omega
  have hs (j : ℕ) : q (j + 1) = j + j / 2 + 1 := by
    induction j with
    | zero => exact hq1
    | succ j ih => rw [hq (j + 1) (by omega), ih, hr]; omega
  obtain ⟨J, hJ⟩ : ∃ J, (2 * n + 2) / 3 = J + 1 := ⟨(2 * n + 2) / 3 - 1, by omega⟩
  rw [hJ]
  exact ha (J + 1) (by omega) n (by rw [hs]; omega) (by rw [hs]; omega)
