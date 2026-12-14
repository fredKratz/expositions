import OMAStatements.S_arxiv_2212_05329

open OMA.S_arxiv_2212_05329

def k0 : Fin 7 → ℕ := ![0, 0, 0, 0, 0, 0, 4]
abbrev V0 := Fin 7 ⊕ (Σ i, Fin (k0 i))
abbrev G0 : SimpleGraph V0 := cycleWithPendants 7 k0

instance : DecidableRel G0.Adj := fun x y => by
  unfold G0 cycleWithPendants; rw [SimpleGraph.fromRel_adj]
  rcases x with i | ⟨i, t⟩ <;> rcases y with j | ⟨j, u⟩ <;> simp only <;> infer_instance

instance : Fintype G0.edgeSet := SimpleGraph.fintypeEdgeSet G0

def vL : V0 → ℕ
  | .inl i => ![3, 2, 4, 5, 8, 6, 1] i
  | .inr ⟨_, t⟩ => 7 + if t.1 = 0 then 0 else t.1 + 1

def raw : V0 ⊕ G0.edgeSet → ℕ :=
  Sum.elim vL fun e => 26 - Sym2.lift ⟨fun u v => vL u + vL v, fun _ _ => Nat.add_comm _ _⟩ e.1

def lab (x : V0 ⊕ G0.edgeSet) : Fin 22 := ⟨(raw x - 1) % 22, Nat.mod_lt _ (by decide)⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2212_05329.main) := by
  intro h
  have cV : Nat.card V0 = 11 := by rw [Nat.card_eq_fintype_card]; decide
  have cE : Nat.card G0.edgeSet = 11 := by rw [Nat.card_eq_fintype_card]; decide
  have hm : 26 ∈ magicConstants G0 :=
    ⟨(Equiv.ofBijective lab (by decide)).trans (finCongr (by omega)), fun x => by
      change (lab x).val < Nat.card V0 ↔ x.isLeft; rw [cV]
      exact (by decide : ∀ x : V0 ⊕ G0.edgeSet, (lab x).val < 11 ↔ x.isLeft) x,
    fun u v hadj => (by decide : ∀ u v (h : G0.Adj u v),
      ((lab (.inl u)).val + 1) + ((lab (.inl v)).val + 1) + ((lab (.inr ⟨s(u, v), h⟩)).val + 1) = 26) u v hadj⟩
  have hl := (h 7 k0 (by decide) ⟨3, rfl⟩ ⟨26, hm⟩).2 hm
  rw [cE] at hl; omega