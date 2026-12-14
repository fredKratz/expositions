import OMAStatements.S_arxiv_2210_11527

open OMA.S_arxiv_2210_11527

namespace KleinGrid

/- Relabeling every row by a translation conjugates the gluing reflection
to the reflection with twist differing by twice the translation. -/
private def shift {m n : ℕ} {p q : ZMod m} (t : ZMod m) (h : p = q + 2*t)
    (F : Factor m n p) : Factor m n q :=
  ⟨fun c r => F.1 c (r+t), by
    intro c r
    have hv : r-1+t = (r+t)-1 := by ring
    have hs : (if c = 0 then q-1-r else r) + t =
        (if c = 0 then p-1-(r+t) else r+t) := by
      split_ifs <;> simp [h] <;> ring
    simpa only [hv, hs] using F.2 c (r+t)⟩

private def rotation {m n : ℕ} {p q : ZMod m} (t : ZMod m) (h : p = q + 2*t) :
    Factor m n p ≃ Factor m n q where
  toFun := shift t h
  invFun := shift (-t) (by rw [h]; ring)
  left_inv F := by apply Subtype.ext; funext c r; simp [shift]
  right_inv F := by apply Subtype.ext; funext c r; simp [shift]

private lemma halfTwist (m p q : ℕ) (h : Odd m ∨ p%2 = q%2) :
    ∃ t : ZMod m, (p : ZMod m) = q + 2*t := by
  rcases h with ⟨k,hk⟩ | he
  · have zero : (m : ZMod m) = 0 := ZMod.natCast_self m
    have hmk := congrArg (fun u : ℕ => (u : ZMod m)) hk
    push_cast at hmk
    have inv : (2 : ZMod m)*(k+1) = 1 := by linear_combination zero - hmk
    use ((p : ZMod m)-q)*(k+1)
    linear_combination -((p : ZMod m)-q)*inv
  · have heq : p + 2*(q/2) = q + 2*(p/2) := by omega
    have hc : (p : ZMod m) + 2*((q/2 : ℕ) : ZMod m) =
        q + 2*((p/2 : ℕ) : ZMod m) := by
      simpa using congrArg (fun u : ℕ => (u : ZMod m)) heq
    use ((p/2 : ℕ) : ZMod m)-((q/2 : ℕ) : ZMod m); linear_combination hc

end KleinGrid

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_11527.main := by
  intro m _ p q h n
  obtain ⟨t, ht⟩ := KleinGrid.halfTwist m p.val q.val h
  exact Nat.card_congr (KleinGrid.rotation (n := n) t ht)

