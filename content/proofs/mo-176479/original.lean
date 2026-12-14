import OMAStatements.S_mo_176479
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_176479

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_176479.main) := by
  intro h
  obtain ⟨η, hη⟩ := h 1 1 1 1 (by decide) 1 1
  have a := hη 0 1 1 (by norm_num) le_rfl
  have b := hη 0 1 (1 / 2) (by norm_num) (by norm_num)
  simp [loss, Matrix.mulVec, dotProduct] at a b
  nlinarith
