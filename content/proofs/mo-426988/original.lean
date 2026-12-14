import OMAStatements.S_mo_426988
import Mathlib

open OMA.S_mo_426988 in
theorem OMA.solution : type_of% @OMA.S_mo_426988.main := by
  intro n φ rows hrows hcov assignment
  constructor
  · rintro ⟨t, ht, hh⟩
    exact (hrows t ht).2.1 assignment hh
  · rintro ⟨c, hc, hh⟩
    obtain ⟨r, hr, hrc⟩ := hcov c hc
    exact ⟨r, hr, fun lit hl => hh lit (hrc hl)⟩
