import OMAStatements.S_mo_315018
import Mathlib

-- Credit: ＠zanperko (Žan Perko), shorter proof

open OMA.S_mo_315018

theorem OMA.solution : type_of% @OMA.S_mo_315018.main := by
  intro N _
  have h : ∀ k ∈ [2,4,8,16,17,18,19,20,22,24,26,28,30,32,33,34,35,36,37,38,39,40,41,42,44,45,46,48], _ := fun k _ => winning.eq_1 N k
  simp at h
  grind
