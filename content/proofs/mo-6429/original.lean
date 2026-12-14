import OMAStatements.S_mo_6429
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_6429.main := by
  intro h
  obtain ⟨A, hA⟩ := h (fun z => z) 2
  have h0 := hA 0 0
  have h1 := hA 1 1
  rw [Matrix.adjugate_fin_two] at h0 h1
  simp at h0 h1
  have h2 : (1 : ℂ) = 4 := by
    calc (1 : ℂ) = A 0 0 * A 1 1 := by rw [h0]
      _ = A 1 1 * A 0 0 := by ring
      _ = 4 := by rw [h1]; norm_num
  norm_num at h2
