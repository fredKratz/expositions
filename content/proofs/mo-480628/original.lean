import OMAStatements.S_mo_480628

namespace C3M480628

open OMA.S_mo_480628 SimpleGraph

abbrev W := V 1

/-- Left-right reflection of the 3 × 3 grid. -/
def σ (v : W) : W := (Fin.rev v.1, v.2)

lemma σσ (v : W) : σ (σ v) = v := by
  simp [σ]

lemma σ_inj : Function.Injective σ := fun a b h => by
  simpa [σσ] using congrArg σ h

lemma map_map_σ (f : Sym2 W) : Sym2.map σ (Sym2.map σ f) = f := by
  rw [Sym2.map_map]
  have : (σ ∘ σ) = id := funext σσ
  rw [this, Sym2.map_id, id]

/-- The removed edge, inside the left column. -/
def e : Sym2 W := s(((0 : Fin 3), (0 : Fin 3)), ((0 : Fin 3), (1 : Fin 3)))

/-- Its mirror image, inside the right column. -/
def e' : Sym2 W := s(((2 : Fin 3), (0 : Fin 3)), ((2 : Fin 3), (1 : Fin 3)))

lemma map_e : Sym2.map σ e = e' := by
  simp [e, e', σ]

lemma map_e' : Sym2.map σ e' = e := by
  simp [e, e', σ]

lemma e_ne_e' : e ≠ e' := by decide

lemma grid_adj_σ {u v : W} (h : (grid 1).Adj u v) : (grid 1).Adj (σ u) (σ v) := by
  simp only [grid, SimpleGraph.fromRel_adj, σ, ne_eq, Prod.mk.injEq] at h ⊢
  obtain ⟨hne, h⟩ := h
  refine ⟨fun h' => hne (Prod.ext (Fin.rev_injective h'.1) h'.2), ?_⟩
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    simp only [Fin.val_rev, Fin.ext_iff] at h1 h2 ⊢ <;> omega

/-- The edge map: reflect, except on the two fixed column edges. -/
def ψ (f : Sym2 W) : Sym2 W := if f = e ∨ f = e' then f else Sym2.map σ f

lemma ψψ (f : Sym2 W) : ψ (ψ f) = f := by
  by_cases hf : f = e ∨ f = e'
  · simp [ψ, hf]
  · have h1 : ¬ (Sym2.map σ f = e ∨ Sym2.map σ f = e') := by
      rintro (h | h)
      · apply hf; right
        rw [← map_map_σ f, h, map_e]
      · apply hf; left
        rw [← map_map_σ f, h, map_e']
    simp only [ψ, hf, if_false, h1, map_map_σ]

lemma ψ_inj : Function.Injective ψ := Function.LeftInverse.injective ψψ

/-- Cutting a walk at its first visit to the left column: such a prefix never uses `e`. -/
lemma trunc (T : Set (Sym2 W)) :
    ∀ (u v : W) (_ : (fromEdgeSet T).Walk u v), v.1 = 0 →
      ∃ m, (fromEdgeSet (T \ {e})).Reachable u (0, m) := by
  intro u v w
  induction w with
  | nil =>
    intro hv
    exact ⟨_, by rw [show ((0 : Fin 3), _) = _ from Prod.ext hv.symm rfl]⟩
  | @cons a b c hab w ih =>
    intro hc
    by_cases ha : a.1 = 0
    · exact ⟨a.2, by rw [show ((0 : Fin 3), a.2) = a from Prod.ext ha.symm rfl]⟩
    · obtain ⟨m, hm⟩ := ih hc
      refine ⟨m, Reachable.trans (Adj.reachable ?_) hm⟩
      rw [fromEdgeSet_adj] at hab ⊢
      refine ⟨⟨hab.1, ?_⟩, hab.2⟩
      intro hEq
      have hmem : a ∈ e := by
        rw [Set.mem_singleton_iff] at hEq
        rw [← hEq]; exact Sym2.mem_mk_left a b
      simp only [e, Sym2.mem_iff] at hmem
      rcases hmem with rfl | rfl <;> exact ha rfl

/-- Reflection is a graph homomorphism between edge-set graphs. -/
def hom (T : Set (Sym2 W)) : fromEdgeSet T →g fromEdgeSet (Sym2.map σ '' T) where
  toFun := σ
  map_rel' := by
    intro a b h
    rw [fromEdgeSet_adj] at h ⊢
    refine ⟨⟨s(a, b), h.1, by simp⟩, fun h' => h.2 (σ_inj h')⟩

def c : W := ((1 : Fin 3), (1 : Fin 3))

lemma σc : σ c = c := by decide

lemma centre_eq : (((⟨1, by omega⟩ : Fin (2 * 1 + 1))), ((⟨1, by omega⟩ : Fin (2 * 1 + 1)))) = c := rfl

/-- Key lemma: if `S` (not containing `e`) reaches the right column, its image reaches the left. -/
lemma key (S : Finset (Sym2 W)) (he : e ∉ S)
    (h : ReachesColumn S ⟨2 * 1, by omega⟩) : ReachesColumn (S.image ψ) ⟨0, by omega⟩ := by
  obtain ⟨m, hr⟩ := h
  have hr' := hr.map (hom (S : Set (Sym2 W)))
  change (fromEdgeSet _).Reachable (σ c) (σ (2, m)) at hr'
  rw [σc] at hr'
  obtain ⟨w⟩ := hr'
  obtain ⟨m', hm'⟩ := trunc _ _ _ w (by simp [σ])
  refine ⟨m', ?_⟩
  refine Reachable.mono (fromEdgeSet_mono ?_) hm'
  rintro x ⟨⟨f, hf, rfl⟩, hx⟩
  rw [Set.mem_singleton_iff] at hx
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  refine ⟨f, hf, ?_⟩
  have hfe : f ≠ e := fun h => he (h ▸ hf)
  have hfe' : f ≠ e' := fun h => hx (by rw [h, map_e'])
  simp [ψ, hfe, hfe']

/-- Walk closure: a set closed under the edges of `T` contains everything reachable from it. -/
lemma closed (T : Set (Sym2 W)) (C : Set W) (hC : ∀ a ∈ C, ∀ b, s(a, b) ∈ T → b ∈ C) :
    ∀ (u v : W) (_ : (fromEdgeSet T).Walk u v), u ∈ C → v ∈ C := by
  intro u v w
  induction w with
  | nil => exact id
  | @cons a b _ hab _ ih =>
    intro ha
    rw [fromEdgeSet_adj] at hab
    exact ih (hC a ha b hab.1)

def S0 : Finset (Sym2 W) :=
  {s(c, ((2 : Fin 3), (1 : Fin 3))), s(((2 : Fin 3), (1 : Fin 3)), ((2 : Fin 3), (0 : Fin 3))),
    s(((2 : Fin 3), (0 : Fin 3)), ((1 : Fin 3), (0 : Fin 3))),
    s(((1 : Fin 3), (0 : Fin 3)), ((0 : Fin 3), (0 : Fin 3)))}

lemma S0_left : ReachesColumn S0 ⟨0, by omega⟩ := by
  refine ⟨0, ?_⟩
  rw [centre_eq]
  have h1 : (fromEdgeSet (S0 : Set (Sym2 W))).Adj c ((2 : Fin 3), (1 : Fin 3)) := by
    rw [fromEdgeSet_adj]; decide
  have h2 : (fromEdgeSet (S0 : Set (Sym2 W))).Adj ((2 : Fin 3), (1 : Fin 3))
      ((2 : Fin 3), (0 : Fin 3)) := by
    rw [fromEdgeSet_adj]; decide
  have h3 : (fromEdgeSet (S0 : Set (Sym2 W))).Adj ((2 : Fin 3), (0 : Fin 3))
      ((1 : Fin 3), (0 : Fin 3)) := by
    rw [fromEdgeSet_adj]; decide
  have h4 : (fromEdgeSet (S0 : Set (Sym2 W))).Adj ((1 : Fin 3), (0 : Fin 3))
      ((0 : Fin 3), (0 : Fin 3)) := by
    rw [fromEdgeSet_adj]; decide
  exact h1.reachable.trans (h2.reachable.trans (h3.reachable.trans h4.reachable))

lemma S0_not_right : ¬ ReachesColumn (S0.image ψ) ⟨2 * 1, by omega⟩ := by
  rintro ⟨m, hr⟩
  rw [centre_eq] at hr
  obtain ⟨w⟩ := hr
  have hC : ∀ a ∈ ({c, ((0 : Fin 3), (1 : Fin 3))} : Set W), ∀ b,
      s(a, b) ∈ ((S0.image ψ : Finset (Sym2 W)) : Set (Sym2 W)) →
        b ∈ ({c, ((0 : Fin 3), (1 : Fin 3))} : Set W) := by
    intro a ha b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe] at ha hb ⊢
    revert b
    rcases ha with rfl | rfl <;> decide
  have := closed _ _ hC _ _ w (by simp)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, c, Prod.mk.injEq] at this
  rcases this with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

abbrev H : SimpleGraph W := (grid 1).deleteEdges ({e} : Set (Sym2 W))

lemma mem_E {f : Sym2 W} : f ∈ H.edgeSet ↔ f ∈ (grid 1).edgeSet ∧ f ≠ e := by
  simp [H, SimpleGraph.edgeSet_deleteEdges]

lemma σ_edge {f : Sym2 W} (hf : f ∈ (grid 1).edgeSet) : Sym2.map σ f ∈ (grid 1).edgeSet := by
  induction f using Sym2.ind with
  | h a b =>
    rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
    exact grid_adj_σ ((SimpleGraph.mem_edgeSet _).mp hf)

lemma ψ_mem {f : Sym2 W} (hf : f ∈ H.edgeSet) : ψ f ∈ H.edgeSet := by
  rw [mem_E] at hf ⊢
  by_cases h' : f = e'
  · have : ψ f = f := by simp [ψ, h']
    rw [this]; exact hf
  · have : ψ f = Sym2.map σ f := by simp [ψ, hf.2, h']
    rw [this]
    refine ⟨σ_edge hf.1, fun h => h' ?_⟩
    rw [← map_map_σ f, h, map_e]

def φ (S : Finset (Sym2 W)) : Finset (Sym2 W) := S.image ψ

lemma φφ (S : Finset (Sym2 W)) : φ (φ S) = S := by
  simp only [φ, Finset.image_image]
  have : ψ ∘ ψ = id := funext ψψ
  rw [this, Finset.image_id]

lemma φ_card (S : Finset (Sym2 W)) : (φ S).card = S.card :=
  Finset.card_image_of_injective _ ψ_inj

lemma φ_mem {inst : Fintype H.edgeSet} {S : Finset (Sym2 W)} (hS : S ∈ (@SimpleGraph.edgeFinset _ H inst).powerset) :
    φ S ∈ (@SimpleGraph.edgeFinset _ H inst).powerset := by
  rw [Finset.mem_powerset] at hS ⊢
  intro f hf
  simp only [φ, Finset.mem_image] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  rw [SimpleGraph.mem_edgeFinset]
  exact ψ_mem ((SimpleGraph.mem_edgeFinset).mp (hS hg))

lemma e_not_mem {inst : Fintype H.edgeSet} {S : Finset (Sym2 W)} (hS : S ∈ (@SimpleGraph.edgeFinset _ H inst).powerset) :
    e ∉ S := by
  intro he
  have := (SimpleGraph.mem_edgeFinset).mp ((Finset.mem_powerset.mp hS) he)
  exact (mem_E.mp this).2 rfl

lemma S0_mem {inst : Fintype H.edgeSet} : S0 ∈ (@SimpleGraph.edgeFinset _ H inst).powerset := by
  rw [Finset.mem_powerset]
  intro f hf
  rw [SimpleGraph.mem_edgeFinset, mem_E]
  simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    refine ⟨?_, by decide⟩ <;>
    simp [SimpleGraph.mem_edgeSet, grid, c]

lemma main_lt :
    prob H (1 / 2) (fun S => ReachesColumn S ⟨2 * 1, by omega⟩) <
      prob H (1 / 2) (fun S => ReachesColumn S ⟨0, by omega⟩) := by
  unfold prob
  rw [← Finset.sum_nbij' φ φ (fun S hS => φ_mem hS) (fun S hS => φ_mem hS)
    (fun S _ => φφ S) (fun S _ => φφ S) (fun S _ => rfl)]
  apply Finset.sum_lt_sum
  · intro S hS
    rw [φ_card]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases hr : ReachesColumn (φ S) ⟨2 * 1, by omega⟩
    · have hl := key (φ S) (e_not_mem (φ_mem hS)) hr
      have hl' : ReachesColumn S ⟨0, by omega⟩ := by
        have := φφ S; simp only [φ] at this hl; rw [this] at hl; exact hl
      beta_reduce; rw [if_pos hr, if_pos hl']
    · simp only [hr, if_false]
      split_ifs <;> norm_num
  · refine ⟨S0, S0_mem, ?_⟩
    rw [φ_card]
    have hr : ¬ ReachesColumn (φ S0) ⟨2 * 1, by omega⟩ := S0_not_right
    simp only [hr, if_false, S0_left, if_true, mul_zero, mul_one]
    positivity

end C3M480628

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480628.main) := by
  intro h
  have h1 := h 1 {C3M480628.e} (by
    intro f hf v hv
    rw [Set.mem_singleton_iff] at hf
    subst hf
    simp only [C3M480628.e, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> decide) (1 / 2) (by norm_num) (by norm_num)
  exact absurd h1 (not_le.mpr C3M480628.main_lt)
