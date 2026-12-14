import OMAStatements.S_mo_460930
import Mathlib

open CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460930.main) := by
  rintro ⟨G, ⟨e⟩⟩
  exact Empty.elim (G.ε.app Empty (e.inv.app Empty (0 : Multiset Empty)))
