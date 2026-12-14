import OMAStatements.S_mo_307079
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307079.main) := by
  intro h
  obtain ⟨g, hg⟩ := h 2 (by norm_num) ⟨⟨(0, 2), by decide⟩, by decide⟩ ⟨(0, 2), by decide⟩
    ⟨(0, 3), by decide⟩ (by decide) (by decide)
  revert hg
  cases g <;> decide
