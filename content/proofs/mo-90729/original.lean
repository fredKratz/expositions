import OMAStatements.S_mo_90729
open OMA.S_mo_90729

-- P = (1, eps) and Q = 0 lie on the curve and form a fiber basis (eps is nilpotent), but eps is not -eps.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_90729.main) := fun h =>
  absurd (congrArg (·.snd) (h (1, .eps) 0 (by simp [OnCurve]) (by simp [OnCurve])
    fun K _ _ f => ⟨IsNilpotent.eq_zero ⟨2, by simp [← map_pow]⟩, by simp⟩).1) (by norm_num)
