import OMAStatements.S_oeis_a299439

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a299439.main) := by
  intro h
  exact (by decide : ¬ 4354 ≤ 1452) (h.1.2
    ⟨Fin.cons 4 (Fin.cons 1452 (fun _ => 1)),
      by simp [Fin.forall_fin_succ], by simp [Fin.prod_univ_succ, Fin.sum_univ_succ]⟩)

