import OMAStatements.S_oeis_a057063

-- Shift lemma by induction on the stage: position i+1 with fixed prefix m behaves as
-- position i with fixed prefix m-1, shifted by one.
open OMA.S_oeis_a057063

lemma L : ∀ r i, afterStages 1 r (i+1) = afterStages 0 r i + 1 :=
  fun r => r.rec (fun _ => rfl) fun r ih i => by
    simp [afterStages, ← ih, sourcePosition]; split_ifs <;> congr 1; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a057063.main :=
  fun
  | 0, h | 1, h => by omega
  | m+2, _ => L (m+1) m
