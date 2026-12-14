import OMAStatements.S_arxiv_2011_12591

open OMA.S_arxiv_2011_12591

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2011_12591.main) := by
  intro h
  let u : Fin 4 → Normal 2 := ![![1, 3], ![1, -3], ![-1, 3], ![-1, -3]]
  let a : Fin 4 → ℚ := fun _ => 1
  have pres : facetPresentation u a 1 := ⟨fun j => ⟨⟨![u j 0, 0], by fin_cases j <;> decide⟩, by norm_num⟩,
    fun j => ⟨![![1/2, 1/6], ![1/2, -1/6], ![-1/2, 1/6], ![-1/2, -1/6]] j, by fin_cases j <;> decide +kernel⟩, fun x hx i => by
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
      change pairing ![-1, 3] x ≤ 1 at h2; change pairing ![-1, -3] x ≤ 1 at h3
      norm_num [pairing, Fin.sum_univ_two, u, a] at h0 h1 h2 h3
      fin_cases i <;> constructor <;> norm_num <;> linarith⟩
  obtain ⟨p, hd, hp⟩ := (h 2 4 1 u a pres).2 fun _ => ⟨1, by decide, rfl⟩
  have fm (n : ℕ) : p.coeff 0 + p.coeff 1 * n + p.coeff 2 * (n : ℚ) ^ 2 = count u a 1 n := by
    have he := hp n; rw [p.eval_eq_sum_range' (n := 3) (by omega)] at he
    simpa [Finset.sum_range_succ] using he
  have e0 := fm 0; have e1 := fm 1; have e2 := fm 2; have e3 := fm 3
  rw [show count u a 1 0 = 1 by decide +kernel] at e0
  rw [show count u a 1 1 = 3 by decide +kernel] at e1
  rw [show count u a 1 2 = 5 by decide +kernel] at e2
  rw [show count u a 1 3 = 9 by decide +kernel] at e3
  norm_num at e0 e1 e2 e3; linarith
