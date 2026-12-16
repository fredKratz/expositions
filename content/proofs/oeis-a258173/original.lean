import OMAStatements.S_oeis_a258173

open OMA.S_oeis_a258173

theorem z (h) : walk 0 h false = 1 := by induction h <;> simp [walk, *]

theorem s (u h) : walk (u+1) h false = ∑ j ∈ Finset.range (h+1), walk u (j+1) true := by
  induction h <;> simp [walk, Finset.sum_range_succ, *] <;> ring

theorem t (u) : ∀ h, walk u (h+1) true = table u h := by
  induction u <;> intro h <;> simp [walk, table, z, s, *]

theorem OMA.solution : type_of% @OMA.S_oeis_a258173.main :=
  ⟨by simp [a, walk], fun | n+1, _ => by simp [a, walk, ← t]⟩
