import OMAStatements.S_arxiv_2603_06335

namespace OMA.S_arxiv_2603_06335

private def row77 : Fin 427 :=
  ⟨195, by decide⟩

private def row78 : Fin 427 :=
  ⟨196, by decide⟩

/-- The two EM codes admit a reflection which preserves crossing strands. -/
theorem pairedRows77 : PortIsomorphism true false (table row77) (table row78) := by
  let f : Array ℕ := #[
    0, 1, 2, 5, 4, 3, 12, 11, 10, 13, 6, 9, 8, 7, 26,
    29, 28, 27, 24, 23, 22, 25, 20, 19, 18, 21, 16, 15, 14, 17]
  let g : Array ℕ := #[
    0, 1, 2, 5, 4, 3, 10, 13, 12, 11, 8, 7, 6, 9, 28,
    27, 26, 29, 24, 23, 22, 25, 20, 19, 18, 21, 14, 17, 16, 15]
  exact ⟨fun x => f[x]!, fun x => g[x]!, by decide, by decide⟩

theorem not_classification : ¬ Classification := by
  intro h
  have step : TableStep (table row77) (table row78) :=
    ⟨(h.1 row77).1, (h.1 row78).1, .inl ⟨true, false, pairedRows77⟩⟩
  have eq := h.2.1 row77 row78 (Relation.EqvGen.rel _ _ step)
  exact (show row77 ≠ row78 by decide) eq

end OMA.S_arxiv_2603_06335

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2603_06335.main) :=
  OMA.S_arxiv_2603_06335.not_classification
