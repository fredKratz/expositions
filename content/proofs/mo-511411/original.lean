import OMAStatements.S_mo_511411

/-!
# Proof of counterexample for OMA.S_mo_511411

We construct `G` as the strong product `ℤ ⊠ P`, where `P` is the Petersen graph
(represented on the 2-element subsets of `Fin 5`). Every automorphism of `G` preserves
vertical and horizontal edges (distinguished by having 6, 4, or 2 common neighbors),
and therefore acts as `(n, u) ↦ (n₀ + ε * n, σ u)` for `n₀ : ℤ`, `ε ∈ {1, -1}`, and
`σ : P ≃g P`. Since `P` is not a Cayley graph (no subgroup of `Aut(P)` of order 10 acts
transitively), any transitive subgroup `Γ ≤ Aut(G)` contains a nonidentity layer-preserving
element `g` fixing some vertex `u₀` of `P`. Then `g` fixes the maximal 3-separated set
`Z = {(3 * k, u₀) | k : ℤ}` pointwise.
-/

namespace MO511411Proof

open SimpleGraph

/-! ### Part 1: The Petersen graph on 2-element subsets of `Fin 5` -/

private abbrev VP : Type := { s : Finset (Fin 5) // s.card = 2 }

private def P : SimpleGraph VP where
  Adj u v := Disjoint u.1 v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [u.2]; decide)
    exact Finset.disjoint_left.mp h hx hx⟩

private instance : DecidableRel P.Adj := fun u v => inferInstanceAs (Decidable (Disjoint u.1 v.1))

private def vpBase : VP := ⟨{0, 1}, by decide⟩

private lemma vp_card : Fintype.card VP = 10 := by
  classical
  have h : Fintype.card VP = Fintype.card ↥((Finset.univ : Finset (Fin 5)).powersetCard 2) := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun u => ⟨u.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, u.2⟩⟩
        invFun := fun s => ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

private lemma p_adj_card (u : VP) : (Finset.univ.filter (P.Adj u)).card = 3 := by
  classical
  let T : Finset (Finset (Fin 5)) := (Finset.univ \ u.1).powersetCard 2
  have hcard : (Finset.univ.filter (P.Adj u)).card = T.card := by
    refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine Finset.mem_powersetCard.mpr ⟨?_, v.2⟩
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact Finset.disjoint_right.mp hv hx
    · intro v₁ _ v₂ _ h
      exact Subtype.ext h
    · intro s hs
      obtain ⟨hsub, hcard2⟩ := Finset.mem_powersetCard.mp hs
      refine ⟨⟨s, hcard2⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.disjoint_left.mpr fun x hxu hxs =>
        (Finset.mem_sdiff.mp (hsub hxs)).2 hxu
  rw [hcard, Finset.card_powersetCard, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (Finset.subset_univ u.1), Finset.card_univ, Fintype.card_fin, u.2]
  decide

private lemma p_triangle_free {a b c : VP} (hab : P.Adj a b) (hbc : P.Adj b c)
    (hac : P.Adj a c) : False := by
  have hdisj_ab : Disjoint a.1 b.1 := hab
  have hdisj_abc : Disjoint (a.1 ∪ b.1) c.1 := Finset.disjoint_union_left.mpr ⟨hac, hbc⟩
  have hcard : (a.1 ∪ b.1 ∪ c.1).card = 6 := by
    rw [Finset.card_union_of_disjoint hdisj_abc, Finset.card_union_of_disjoint hdisj_ab,
      a.2, b.2, c.2]
  have hle : (a.1 ∪ b.1 ∪ c.1).card ≤ 5 := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (a.1 ∪ b.1 ∪ c.1)
  omega

private lemma p_c4_free {a b c d : VP} (hab : P.Adj a b) (hbc : P.Adj b c)
    (hcd : P.Adj c d) (hda : P.Adj d a) (hbd : b ≠ d) : a = c := by
  have hb_sub : b.1 ⊆ Finset.univ \ a.1 := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hab hx⟩
  have hd_sub : d.1 ⊆ Finset.univ \ a.1 := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hda hx⟩
  have hbd_set : b.1 ≠ d.1 := fun h => hbd (Subtype.ext h)
  have hd_not_sub : ¬ d.1 ⊆ b.1 := fun hsub =>
    hbd_set (Finset.eq_of_subset_of_card_le hsub (by rw [d.2, b.2])).symm
  have hss : b.1 ⊂ b.1 ∪ d.1 := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_union_left, fun heq => hd_not_sub ?_⟩
    rw [heq]
    exact Finset.subset_union_right
  have hb2 : b.1.card = 2 := b.2
  have hlt : 2 < (b.1 ∪ d.1).card := by
    linarith [Finset.card_lt_card hss]
  have hsub_sdiff : b.1 ∪ d.1 ⊆ Finset.univ \ a.1 := Finset.union_subset hb_sub hd_sub
  have hsdiff_card : (Finset.univ \ a.1).card = 3 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, a.2]
  have hcard3 : (b.1 ∪ d.1).card = 3 := by
    have hle := Finset.card_le_card hsub_sdiff
    omega
  have ha_eq : a.1 = Finset.univ \ (b.1 ∪ d.1) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
      rcases Finset.mem_union.mp hmem with hxb | hxd
      · exact Finset.disjoint_left.mp hab hx hxb
      · exact Finset.disjoint_right.mp hda hx hxd
    · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, hcard3, a.2]
  have hc_eq : c.1 = Finset.univ \ (b.1 ∪ d.1) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
      rcases Finset.mem_union.mp hmem with hxb | hxd
      · exact Finset.disjoint_right.mp hbc hx hxb
      · exact Finset.disjoint_left.mp hcd hx hxd
    · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, hcard3, c.2]
  exact Subtype.ext (ha_eq.trans hc_eq.symm)

private lemma p_diam_le_two (u v : VP) :
    u = v ∨ P.Adj u v ∨ ∃ w : VP, P.Adj u w ∧ P.Adj w v := by
  by_cases huv : u = v
  · exact Or.inl huv
  · by_cases hadj : Disjoint u.1 v.1
    · exact Or.inr (Or.inl hadj)
    · right; right
      have hne_inter : (u.1 ∩ v.1).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hadj
      have hge1 : 1 ≤ (u.1 ∩ v.1).card := Finset.card_pos.mpr hne_inter
      have hlt2 : (u.1 ∩ v.1).card < 2 := by
        by_contra hge2
        push Not at hge2
        have h1 : u.1 ∩ v.1 = u.1 := Finset.eq_of_subset_of_card_le
          Finset.inter_subset_left (by rw [u.2]; exact hge2)
        have h2 : u.1 ∩ v.1 = v.1 := Finset.eq_of_subset_of_card_le
          Finset.inter_subset_right (by rw [v.2]; exact hge2)
        exact huv (Subtype.ext (h1.symm.trans h2))
      have hinter1 : (u.1 ∩ v.1).card = 1 := by omega
      have hunion3 : (u.1 ∪ v.1).card = 3 := by
        have h := Finset.card_union_add_card_inter u.1 v.1
        rw [u.2, v.2, hinter1] at h
        omega
      let ws : Finset (Fin 5) := Finset.univ \ (u.1 ∪ v.1)
      have hws : ws.card = 2 := by
        dsimp [ws]
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, hunion3]
      refine ⟨⟨ws, hws⟩, ?_, ?_⟩
      · exact Finset.disjoint_right.mpr fun x hxw hxu =>
          (Finset.mem_sdiff.mp hxw).2 (Finset.mem_union_left _ hxu)
      · exact Finset.disjoint_left.mpr fun x hxw hxv =>
          (Finset.mem_sdiff.mp hxw).2 (Finset.mem_union_right _ hxv)

private def permToPAut (π : Equiv.Perm (Fin 5)) : P ≃g P where
  toFun u := ⟨u.1.map π.toEmbedding, by simp [u.2]⟩
  invFun u := ⟨u.1.map π.symm.toEmbedding, by simp [u.2]⟩
  left_inv u := by
    ext x
    simp
  right_inv u := by
    ext x
    simp
  map_rel_iff' {u v} := by
    change Disjoint (u.1.map π.toEmbedding) (v.1.map π.toEmbedding) ↔ Disjoint u.1 v.1
    exact Finset.disjoint_map _

private lemma exists_perm_from_base (u : VP) :
    ∃ π : Equiv.Perm (Fin 5), permToPAut π vpBase = u := by
  obtain ⟨a, b, hab, hu⟩ := Finset.card_eq_two.mp u.2
  let π₁ : Equiv.Perm (Fin 5) := Equiv.swap 0 a
  let c : Fin 5 := π₁ 1
  have hca : c ≠ a := by
    intro h
    have h01 : (0 : Fin 5) = 1 := π₁.injective (by simp [π₁, c, h])
    exact absurd h01 (by decide)
  let π₂ : Equiv.Perm (Fin 5) := Equiv.swap c b
  let π : Equiv.Perm (Fin 5) := π₂ * π₁
  refine ⟨π, ?_⟩
  apply Subtype.ext
  ext x
  have hπ0 : π 0 = a := by
    change π₂ (π₁ 0) = a
    have h1 : π₁ 0 = a := Equiv.swap_apply_left 0 a
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne hca.symm hab
  have hπ1 : π 1 = b := by
    change π₂ (π₁ 1) = b
    exact Equiv.swap_apply_left c b
  change x ∈ ({0, 1} : Finset (Fin 5)).map π.toEmbedding ↔ x ∈ u.1
  rw [hu, Finset.mem_map]
  simp only [Equiv.toEmbedding_apply, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨y, rfl | rfl, rfl⟩
    · exact Or.inl hπ0
    · exact Or.inr hπ1
  · rintro (rfl | rfl)
    · exact ⟨0, Or.inl rfl, hπ0⟩
    · exact ⟨1, Or.inr rfl, hπ1⟩

private lemma p_transitive (u v : VP) : ∃ σ : P ≃g P, σ u = v := by
  obtain ⟨π₁, h₁⟩ := exists_perm_from_base u
  obtain ⟨π₂, h₂⟩ := exists_perm_from_base v
  refine ⟨(permToPAut π₁).symm.trans (permToPAut π₂), ?_⟩
  change permToPAut π₂ ((permToPAut π₁).toEquiv.symm u) = v
  rw [← h₁]
  change permToPAut π₂ ((permToPAut π₁).toEquiv.symm ((permToPAut π₁).toEquiv vpBase)) = v
  rw [Equiv.symm_apply_apply, h₂]

private lemma p_not_bipartite (O₁ O₂ : Finset VP) (hcover : ∀ u : VP, u ∈ O₁ ∨ u ∈ O₂)
    (h1 : ∀ u ∈ O₁, ∀ v ∈ O₁, ¬ P.Adj u v)
    (h2 : ∀ u ∈ O₂, ∀ v ∈ O₂, ¬ P.Adj u v) : False := by
  let c₀ : VP := ⟨{0, 1}, by decide⟩
  let c₁ : VP := ⟨{2, 3}, by decide⟩
  let c₂ : VP := ⟨{4, 0}, by decide⟩
  let c₃ : VP := ⟨{1, 2}, by decide⟩
  let c₄ : VP := ⟨{3, 4}, by decide⟩
  have a01 : P.Adj c₀ c₁ := by decide
  have a12 : P.Adj c₁ c₂ := by decide
  have a23 : P.Adj c₂ c₃ := by decide
  have a34 : P.Adj c₃ c₄ := by decide
  have a40 : P.Adj c₄ c₀ := by decide
  rcases hcover c₀ with h0 | h0
  · have h1_2 : c₁ ∈ O₂ := (hcover c₁).resolve_left fun h => h1 c₀ h0 c₁ h a01
    have h2_1 : c₂ ∈ O₁ := (hcover c₂).resolve_right fun h => h2 c₁ h1_2 c₂ h a12
    have h3_2 : c₃ ∈ O₂ := (hcover c₃).resolve_left fun h => h1 c₂ h2_1 c₃ h a23
    have h4_1 : c₄ ∈ O₁ := (hcover c₄).resolve_right fun h => h2 c₃ h3_2 c₄ h a34
    exact h1 c₄ h4_1 c₀ h0 a40
  · have h1_1 : c₁ ∈ O₁ := (hcover c₁).resolve_right fun h => h2 c₀ h0 c₁ h a01
    have h2_2 : c₂ ∈ O₂ := (hcover c₂).resolve_left fun h => h1 c₁ h1_1 c₂ h a12
    have h3_1 : c₃ ∈ O₁ := (hcover c₃).resolve_right fun h => h2 c₂ h2_2 c₃ h a23
    have h4_2 : c₄ ∈ O₂ := (hcover c₄).resolve_left fun h => h1 c₃ h3_1 c₄ h a34
    exact h2 c₄ h4_2 c₀ h0 a40

/-! ### Part 2: Strong product `G = ℤ ⊠ P` and its properties -/

private abbrev V : Type := ℤ × VP

private def G : SimpleGraph V where
  Adj x y := x ≠ y ∧ |x.1 - y.1| ≤ 1 ∧ (x.2 = y.2 ∨ P.Adj x.2 y.2)
  symm := ⟨fun _ _ ⟨hne, hdiff, hp⟩ =>
    ⟨hne.symm, by rw [abs_sub_comm]; exact hdiff,
      hp.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private instance : DecidableRel G.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ |x.1 - y.1| ≤ 1 ∧ (x.2 = y.2 ∨ P.Adj x.2 y.2)))

private lemma v_infinite : Infinite V :=
  Infinite.of_injective (fun n : ℤ => (n, vpBase)) (fun _ _ h => (Prod.ext_iff.mp h).1)

private lemma g_reachable_same_layer (n : ℤ) (u v : VP) : G.Reachable (n, u) (n, v) := by
  rcases p_diam_le_two u v with rfl | hadj | ⟨w, huw, hwv⟩
  · exact Reachable.refl _
  · exact Adj.reachable ⟨fun h => hadj.ne (Prod.ext_iff.mp h).2, by simp, Or.inr hadj⟩
  · have h1 : G.Adj (n, u) (n, w) :=
      ⟨fun h => huw.ne (Prod.ext_iff.mp h).2, by simp, Or.inr huw⟩
    have h2 : G.Adj (n, w) (n, v) :=
      ⟨fun h => hwv.ne (Prod.ext_iff.mp h).2, by simp, Or.inr hwv⟩
    exact h1.reachable.trans h2.reachable

private lemma g_reachable_base_layer (n : ℤ) : G.Reachable (n, vpBase) (0, vpBase) := by
  induction n using Int.induction_on with
  | zero => exact Reachable.refl _
  | succ k ih =>
    have hadj : G.Adj ((k : ℤ) + 1, vpBase) ((k : ℤ), vpBase) :=
      ⟨fun h => by have := (Prod.ext_iff.mp h).1; omega, by simp, Or.inl rfl⟩
    exact hadj.reachable.trans ih
  | pred k ih =>
    have hadj : G.Adj (-(k : ℤ) - 1, vpBase) (-(k : ℤ), vpBase) :=
      ⟨fun h => by have := (Prod.ext_iff.mp h).1; omega,
        by rw [abs_le]; constructor <;> omega, Or.inl rfl⟩
    exact hadj.reachable.trans ih

private lemma g_connected : G.Connected := by
  have : Nonempty V := ⟨(0, vpBase)⟩
  refine ⟨fun x y => ?_⟩
  exact ((g_reachable_same_layer x.1 x.2 vpBase).trans (g_reachable_base_layer x.1)).trans
    ((g_reachable_base_layer y.1).symm.trans (g_reachable_same_layer y.1 vpBase y.2))

private def closedNb (x : V) : Finset V :=
  ({x.1 - 1, x.1, x.1 + 1} : Finset ℤ) ×ˢ (Finset.univ : Finset VP)

private lemma mem_closedNb_of_adj {x z : V} (h : G.Adj x z) : z ∈ closedNb x := by
  refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have h1 : |x.1 - z.1| ≤ 1 := h.2.1
  rw [abs_le] at h1
  omega

private lemma g_locally_finite (x : V) : (G.neighborSet x).Finite :=
  (closedNb x).finite_toSet.subset fun _ hz => mem_closedNb_of_adj hz

private def shiftIso (m : ℤ) (σ : P ≃g P) : G ≃g G where
  toFun x := (x.1 + m, σ x.2)
  invFun x := (x.1 - m, σ.symm x.2)
  left_inv x := by apply Prod.ext <;> simp
  right_inv x := by apply Prod.ext <;> simp
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, G, ne_eq, Prod.ext_iff]
    constructor
    · rintro ⟨hne, hdiff, hp⟩
      rw [abs_le] at hdiff
      refine ⟨fun ⟨h1, h2⟩ => hne ⟨by omega, by simp [h2]⟩,
        by rw [abs_le]; constructor <;> omega, ?_⟩
      rcases hp with h | h
      · exact Or.inl (σ.injective h)
      · exact Or.inr (σ.map_rel_iff.mp h)
    · rintro ⟨hne, hdiff, hp⟩
      rw [abs_le] at hdiff
      refine ⟨fun ⟨h1, h2⟩ => hne ⟨by omega, σ.injective h2⟩,
        by rw [abs_le]; constructor <;> omega, ?_⟩
      rcases hp with h | h
      · exact Or.inl (congrArg σ h)
      · exact Or.inr (σ.map_rel_iff.mpr h)

private lemma g_transitive (x y : V) : ∃ g : G ≃g G, g x = y := by
  obtain ⟨σ, hσ⟩ := p_transitive x.2 y.2
  refine ⟨shiftIso (y.1 - x.1) σ, ?_⟩
  apply Prod.ext <;> simp [shiftIso, hσ]

/-! ### Part 3: Automorphism classification via common neighbors -/

private def commonNb (x y : V) : Finset V :=
  (closedNb x).filter (fun z => G.Adj x z ∧ G.Adj y z)

private lemma commonNb_card_iso (g : G ≃g G) (x y : V) :
    (commonNb (g x) (g y)).card = (commonNb x y).card := by
  symm
  refine Finset.card_bij (fun z _ => g z) ?_ ?_ ?_
  · intro z hz
    simp only [commonNb, Finset.mem_filter] at hz ⊢
    exact ⟨mem_closedNb_of_adj (g.map_rel_iff.mpr hz.2.1),
      g.map_rel_iff.mpr hz.2.1, g.map_rel_iff.mpr hz.2.2⟩
  · intro z₁ _ z₂ _ h
    exact g.injective h
  · intro w hw
    simp only [commonNb, Finset.mem_filter] at hw
    refine ⟨g.symm w, ?_, g.apply_symm_apply w⟩
    simp only [commonNb, Finset.mem_filter]
    have hxz : G.Adj x (g.symm w) := by
      rw [← g.map_rel_iff]
      simpa using hw.2.1
    have hyz : G.Adj y (g.symm w) := by
      rw [← g.map_rel_iff]
      simpa using hw.2.2
    exact ⟨mem_closedNb_of_adj hxz, hxz, hyz⟩

private lemma p_closed_nb_card (u : VP) :
    (Finset.univ.filter (fun w : VP => w = u ∨ P.Adj u w)).card = 4 := by
  have heq : Finset.univ.filter (fun w : VP => w = u ∨ P.Adj u w) =
      insert u (Finset.univ.filter (P.Adj u)) := by
    ext w
    simp [eq_comm]
  have hnot : u ∉ Finset.univ.filter (P.Adj u) := fun h =>
    P.loopless.irrefl u (Finset.mem_filter.mp h).2
  rw [heq, Finset.card_insert_of_notMem hnot, p_adj_card]

private lemma card_erase_two {α : Type*} [DecidableEq α] (s : Finset α) {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    (s.filter (fun z => z ≠ x ∧ z ≠ y)).card = s.card - 2 := by
  have heq : s.filter (fun z => z ≠ x ∧ z ≠ y) = (s.erase x).erase y := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
    Finset.card_erase_of_mem hx]
  omega

private lemma commonNb_card_vert {x y : V} (hadj : G.Adj x y) (h2 : x.2 = y.2) :
    (commonNb x y).card = 6 := by
  have h1ne : x.1 ≠ y.1 := fun h => hadj.1 (Prod.ext h h2)
  let I : Finset ℤ := {x.1, y.1}
  let J : Finset VP := Finset.univ.filter (fun w => w = x.2 ∨ P.Adj x.2 w)
  have hI : I.card = 2 := Finset.card_pair h1ne
  have hJ : J.card = 4 := p_closed_nb_card x.2
  have hdiff : |x.1 - y.1| ≤ 1 := hadj.2.1
  rw [abs_le] at hdiff
  have heq : commonNb x y = (I ×ˢ J).filter (fun z => z ≠ x ∧ z ≠ y) := by
    ext z
    simp only [commonNb, Finset.mem_filter, Finset.mem_product,
      closedNb, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, true_and, and_true, I, J]
    constructor
    · rintro ⟨_, hxz, hyz⟩
      have hk : z.1 = x.1 ∨ z.1 = y.1 := by
        have hx1 := hxz.2.1
        have hy1 := hyz.2.1
        rw [abs_le] at hx1 hy1
        omega
      have hw : z.2 = x.2 ∨ P.Adj x.2 z.2 := by
        rcases hxz.2.2 with h | h
        · exact Or.inl h.symm
        · exact Or.inr h
      exact ⟨⟨hk, hw⟩, hxz.1.symm, hyz.1.symm⟩
    · rintro ⟨⟨hk, hw⟩, hzx, hzy⟩
      refine ⟨by omega, ⟨hzx.symm, ?_, ?_⟩, ⟨hzy.symm, ?_, ?_⟩⟩
      · rw [abs_le]; omega
      · exact hw.imp Eq.symm id
      · rw [abs_le]; omega
      · rw [← h2]; exact hw.imp Eq.symm id
  have hxmem : x ∈ I ×ˢ J := Finset.mem_product.mpr ⟨by simp [I], by simp [J]⟩
  have hymem : y ∈ I ×ˢ J := Finset.mem_product.mpr ⟨by simp [I], by simp [J, h2]⟩
  rw [heq, card_erase_two (I ×ˢ J) hxmem hymem hadj.1, Finset.card_product, hI, hJ]

private lemma p_common_of_adj {u v w : VP} (huv : P.Adj u v)
    (hu : w = u ∨ P.Adj u w) (hv : w = v ∨ P.Adj v w) : w = u ∨ w = v := by
  rcases hu with rfl | huw
  · exact Or.inl rfl
  · rcases hv with rfl | hvw
    · exact Or.inr rfl
    · exact absurd hvw (fun h => p_triangle_free huv h huw)

private lemma commonNb_card_horiz {x y : V} (hadj : G.Adj x y) (h1 : x.1 = y.1) :
    (commonNb x y).card = 4 := by
  have h2ne : x.2 ≠ y.2 := fun h => hadj.1 (Prod.ext h1 h)
  have hpadj : P.Adj x.2 y.2 := hadj.2.2.resolve_left h2ne
  let I : Finset ℤ := {x.1 - 1, x.1, x.1 + 1}
  let J : Finset VP := {x.2, y.2}
  have hI : I.card = 3 := by
    have ha : (x.1 - 1 : ℤ) ∉ ({x.1, x.1 + 1} : Finset ℤ) := by simp; omega
    have hb : (x.1 : ℤ) ∉ ({x.1 + 1} : Finset ℤ) := by simp
    simp [I, Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb]
  have hJ : J.card = 2 := Finset.card_pair h2ne
  have heq : commonNb x y = (I ×ˢ J).filter (fun z => z ≠ x ∧ z ≠ y) := by
    ext z
    simp only [commonNb, Finset.mem_filter, Finset.mem_product, closedNb,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, and_true, I, J]
    constructor
    · rintro ⟨hk, hxz, hyz⟩
      have hw : z.2 = x.2 ∨ z.2 = y.2 :=
        p_common_of_adj hpadj (hxz.2.2.imp Eq.symm id) (hyz.2.2.imp Eq.symm id)
      exact ⟨⟨hk, hw⟩, hxz.1.symm, hyz.1.symm⟩
    · rintro ⟨⟨hk, hw⟩, hzx, hzy⟩
      refine ⟨hk, ⟨hzx.symm, ?_, ?_⟩, ⟨hzy.symm, ?_, ?_⟩⟩
      · rw [abs_le]; omega
      · rcases hw with h | h
        · exact Or.inl h.symm
        · exact Or.inr (h ▸ hpadj)
      · rw [abs_le]; omega
      · rcases hw with h | h
        · exact Or.inr (h ▸ hpadj.symm)
        · exact Or.inl h.symm
  have hxmem : x ∈ I ×ˢ J := Finset.mem_product.mpr ⟨by simp [I], by simp [J]⟩
  have hymem : y ∈ I ×ˢ J := Finset.mem_product.mpr ⟨by simp [I, h1], by simp [J]⟩
  rw [heq, card_erase_two (I ×ˢ J) hxmem hymem hadj.1, Finset.card_product, hI, hJ]

private lemma commonNb_card_diag {x y : V} (hadj : G.Adj x y) (h1 : x.1 ≠ y.1) (h2 : x.2 ≠ y.2) :
    (commonNb x y).card = 2 := by
  have hpadj : P.Adj x.2 y.2 := hadj.2.2.resolve_left h2
  let I : Finset ℤ := {x.1, y.1}
  let J : Finset VP := {x.2, y.2}
  have hI : I.card = 2 := Finset.card_pair h1
  have hJ : J.card = 2 := Finset.card_pair h2
  have hdiff : |x.1 - y.1| ≤ 1 := hadj.2.1
  rw [abs_le] at hdiff
  have heq : commonNb x y = (I ×ˢ J).filter (fun z => z ≠ x ∧ z ≠ y) := by
    ext z
    simp only [commonNb, Finset.mem_filter, Finset.mem_product, closedNb,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, and_true, I, J]
    constructor
    · rintro ⟨_, hxz, hyz⟩
      have hk : z.1 = x.1 ∨ z.1 = y.1 := by
        have hx1 := hxz.2.1
        have hy1 := hyz.2.1
        rw [abs_le] at hx1 hy1
        omega
      have hw : z.2 = x.2 ∨ z.2 = y.2 :=
        p_common_of_adj hpadj (hxz.2.2.imp Eq.symm id) (hyz.2.2.imp Eq.symm id)
      exact ⟨⟨hk, hw⟩, hxz.1.symm, hyz.1.symm⟩
    · rintro ⟨⟨hk, hw⟩, hzx, hzy⟩
      refine ⟨by omega, ⟨hzx.symm, ?_, ?_⟩, ⟨hzy.symm, ?_, ?_⟩⟩
      · rw [abs_le]; omega
      · rcases hw with h | h
        · exact Or.inl h.symm
        · exact Or.inr (h ▸ hpadj)
      · rw [abs_le]; omega
      · rcases hw with h | h
        · exact Or.inr (h ▸ hpadj.symm)
        · exact Or.inl h.symm
  have hxmem : x ∈ I ×ˢ J := Finset.mem_product.mpr ⟨by simp [I], by simp [J]⟩
  have hymem : y ∈ I ×ˢ J := Finset.mem_product.mpr ⟨by simp [I], by simp [J]⟩
  rw [heq, card_erase_two (I ×ˢ J) hxmem hymem hadj.1, Finset.card_product, hI, hJ]

private lemma g_iso_preserves_vert (g : G ≃g G) {x y : V} (hadj : G.Adj x y) (h2 : x.2 = y.2) :
    (g x).2 = (g y).2 := by
  by_contra hne
  have hcard : (commonNb (g x) (g y)).card = 6 := by
    rw [commonNb_card_iso, commonNb_card_vert hadj h2]
  have hgxgy : G.Adj (g x) (g y) := g.map_rel_iff.mpr hadj
  by_cases h1 : (g x).1 = (g y).1
  · rw [commonNb_card_horiz hgxgy h1] at hcard; omega
  · rw [commonNb_card_diag hgxgy h1 hne] at hcard; omega

private lemma g_iso_preserves_horiz (g : G ≃g G) {x y : V} (hadj : G.Adj x y) (h1 : x.1 = y.1) :
    (g x).1 = (g y).1 := by
  by_contra hne
  have hcard : (commonNb (g x) (g y)).card = 4 := by
    rw [commonNb_card_iso, commonNb_card_horiz hadj h1]
  have hgxgy : G.Adj (g x) (g y) := g.map_rel_iff.mpr hadj
  by_cases h2 : (g x).2 = (g y).2
  · rw [commonNb_card_vert hgxgy h2] at hcard; omega
  · rw [commonNb_card_diag hgxgy hne h2] at hcard; omega

private lemma g_iso_fst_const_on_layer (g : G ≃g G) (n : ℤ) (u v : VP) :
    (g (n, u)).1 = (g (n, v)).1 := by
  have hadj_horiz : ∀ a b : VP, P.Adj a b → (g (n, a)).1 = (g (n, b)).1 := by
    intro a b hab
    exact g_iso_preserves_horiz g
      ⟨fun h => hab.ne (Prod.ext_iff.mp h).2, by simp, Or.inr hab⟩ rfl
  rcases p_diam_le_two u v with rfl | hab | ⟨w, huw, hwv⟩
  · rfl
  · exact hadj_horiz u v hab
  · exact (hadj_horiz u w huw).trans (hadj_horiz w v hwv)

private lemma g_iso_snd_const_on_col (g : G ≃g G) (n : ℤ) (u : VP) :
    (g (n, u)).2 = (g (0, u)).2 := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    have hadj : G.Adj ((k : ℤ), u) ((k : ℤ) + 1, u) :=
      ⟨fun h => by have := (Prod.ext_iff.mp h).1; omega, by simp, Or.inl rfl⟩
    exact (g_iso_preserves_vert g hadj rfl).symm.trans ih
  | pred k ih =>
    have hadj : G.Adj (-(k : ℤ), u) (-(k : ℤ) - 1, u) :=
      ⟨fun h => by have := (Prod.ext_iff.mp h).1; omega, by simp, Or.inl rfl⟩
    exact (g_iso_preserves_vert g hadj rfl).symm.trans ih

private def gDir (g : G ≃g G) : ℤ := (g (1, vpBase)).1 - (g (0, vpBase)).1

private lemma gDir_abs_eq_one (g : G ≃g G) : gDir g = 1 ∨ gDir g = -1 := by
  have hadj : G.Adj (0, vpBase) (1, vpBase) :=
    ⟨fun h => by simp at h, by simp, Or.inl rfl⟩
  have hgxgy : G.Adj (g (0, vpBase)) (g (1, vpBase)) := g.map_rel_iff.mpr hadj
  have hdiff : |(g (0, vpBase)).1 - (g (1, vpBase)).1| ≤ 1 := hgxgy.2.1
  rw [abs_le] at hdiff
  have hne : (g (0, vpBase)).1 ≠ (g (1, vpBase)).1 := by
    intro h
    have h2 : (g (0, vpBase)).2 = (g (1, vpBase)).2 := (g_iso_snd_const_on_col g 1 vpBase).symm
    have heq : g (0, vpBase) = g (1, vpBase) := Prod.ext h h2
    have h01 := g.injective heq
    simp at h01
  dsimp [gDir]
  omega

private lemma g_iso_fst_linear (g : G ≃g G) (n : ℤ) :
    (g (n, vpBase)).1 = (g (0, vpBase)).1 + gDir g * n := by
  have hne_step : ∀ k₁ k₂ : ℤ, k₁ ≠ k₂ → (g (k₁, vpBase)).1 ≠ (g (k₂, vpBase)).1 := by
    intro k₁ k₂ hk h
    have h2 : (g (k₁, vpBase)).2 = (g (k₂, vpBase)).2 :=
      (g_iso_snd_const_on_col g k₁ vpBase).trans (g_iso_snd_const_on_col g k₂ vpBase).symm
    have h0 := g.injective (Prod.ext h h2)
    exact hk (Prod.ext_iff.mp h0).1
  have hstep : ∀ k : ℤ,
      (g (k + 1, vpBase)).1 - (g (k, vpBase)).1 = gDir g := by
    intro k
    induction k using Int.induction_on with
    | zero => rfl
    | succ m ih =>
      have hadj : G.Adj ((m : ℤ) + 1, vpBase) ((m : ℤ) + 1 + 1, vpBase) :=
        ⟨fun h => by have := (Prod.ext_iff.mp h).1; omega, by simp, Or.inl rfl⟩
      have hdiff : |(g ((m : ℤ) + 1, vpBase)).1 - (g ((m : ℤ) + 1 + 1, vpBase)).1| ≤ 1 :=
        (g.map_rel_iff.mpr hadj).2.1
      rw [abs_le] at hdiff
      have hne1 : (g ((m : ℤ) + 1 + 1, vpBase)).1 ≠ (g ((m : ℤ), vpBase)).1 :=
        hne_step _ _ (by omega)
      have hne2 : (g ((m : ℤ) + 1 + 1, vpBase)).1 ≠ (g ((m : ℤ) + 1, vpBase)).1 :=
        hne_step _ _ (by omega)
      have hdir := gDir_abs_eq_one g
      omega
    | pred m ih =>
      have hadj : G.Adj (-(m : ℤ) - 1, vpBase) (-(m : ℤ) - 1 + 1, vpBase) :=
        ⟨fun h => by have := (Prod.ext_iff.mp h).1; omega,
          by rw [abs_le]; constructor <;> omega, Or.inl rfl⟩
      have hdiff : |(g (-(m : ℤ) - 1, vpBase)).1 - (g (-(m : ℤ) - 1 + 1, vpBase)).1| ≤ 1 :=
        (g.map_rel_iff.mpr hadj).2.1
      rw [abs_le] at hdiff
      have hne1 : (g (-(m : ℤ) - 1, vpBase)).1 ≠ (g (-(m : ℤ) + 1, vpBase)).1 :=
        hne_step _ _ (by omega)
      have hne2 : (g (-(m : ℤ) - 1, vpBase)).1 ≠ (g (-(m : ℤ), vpBase)).1 :=
        hne_step _ _ (by omega)
      have ih' : (g (-(m : ℤ) + 1, vpBase)).1 - (g (-(m : ℤ), vpBase)).1 = gDir g := by
        simpa using ih
      have hstep0 : (-(m : ℤ) - 1 + 1) = -(m : ℤ) := by ring
      rw [hstep0] at hdiff ⊢
      have hdir := gDir_abs_eq_one g
      omega
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have hs := hstep m
    linarith
  | pred m ih =>
    have hs := hstep (-(m : ℤ) - 1)
    have h1 : -(m : ℤ) - 1 + 1 = -(m : ℤ) := by ring
    rw [h1] at hs
    linarith

private lemma g_iso_formula (g : G ≃g G) (x : V) :
    g x = ((g (0, vpBase)).1 + gDir g * x.1, (g (0, x.2)).2) := by
  apply Prod.ext
  · rw [g_iso_fst_const_on_layer g x.1 x.2 vpBase, g_iso_fst_linear g x.1]
  · exact g_iso_snd_const_on_col g x.1 x.2

private def gLayerMap (g : G ≃g G) : VP → VP := fun u => (g (0, u)).2

private lemma gLayerMap_mul (g₁ g₂ : G ≃g G) (u : VP) :
    gLayerMap (g₁ * g₂) u = gLayerMap g₁ (gLayerMap g₂ u) := by
  change (g₁ (g₂ (0, u))).2 = (g₁ (0, (g₂ (0, u)).2)).2
  exact g_iso_snd_const_on_col g₁ (g₂ (0, u)).1 (g₂ (0, u)).2

private lemma gLayerMap_one (u : VP) : gLayerMap (1 : G ≃g G) u = u := rfl

private def layerAut (g : G ≃g G) : P ≃g P where
  toFun := gLayerMap g
  invFun := gLayerMap g⁻¹
  left_inv u := by
    rw [← gLayerMap_mul, inv_mul_cancel, gLayerMap_one]
  right_inv u := by
    rw [← gLayerMap_mul, mul_inv_cancel, gLayerMap_one]
  map_rel_iff' {u v} := by
    have hadj_imp : ∀ (h : G ≃g G) (a b : VP), P.Adj a b → P.Adj (gLayerMap h a) (gLayerMap h b) := by
      intro h a b hab
      have h0 : G.Adj (0, a) (0, b) :=
        ⟨fun heq => hab.ne (Prod.ext_iff.mp heq).2, by simp, Or.inr hab⟩
      have hh : G.Adj (h (0, a)) (h (0, b)) := h.map_rel_iff.mpr h0
      have hne : gLayerMap h a ≠ gLayerMap h b := by
        intro h2
        have h1 : (h (0, a)).1 = (h (0, b)).1 := g_iso_fst_const_on_layer h 0 a b
        exact hh.1 (Prod.ext h1 h2)
      exact hh.2.2.resolve_left hne
    constructor
    · intro h
      have h' := hadj_imp g⁻¹ (gLayerMap g u) (gLayerMap g v) h
      rwa [← gLayerMap_mul, ← gLayerMap_mul, inv_mul_cancel, gLayerMap_one, gLayerMap_one] at h'
    · exact hadj_imp g u v

private def layerAutHom : (G ≃g G) →* (P ≃g P) where
  toFun := layerAut
  map_one' := DFunLike.ext _ _ fun _ => rfl
  map_mul' g₁ g₂ := DFunLike.ext _ _ fun u => gLayerMap_mul g₁ g₂ u

private lemma gDir_mul (g₁ g₂ : G ≃g G) : gDir (g₁ * g₂) = gDir g₁ * gDir g₂ := by
  have h1 : ((g₁ * g₂) (1, vpBase)).1 = (g₁ (g₂ (1, vpBase))).1 := rfl
  have h0 : ((g₁ * g₂) (0, vpBase)).1 = (g₁ (g₂ (0, vpBase))).1 := rfl
  have hg2 : (g₂ (1, vpBase)).1 - (g₂ (0, vpBase)).1 = gDir g₂ := rfl
  calc gDir (g₁ * g₂)
    _ = ((g₁ * g₂) (1, vpBase)).1 - ((g₁ * g₂) (0, vpBase)).1 := rfl
    _ = (g₁ (g₂ (1, vpBase))).1 - (g₁ (g₂ (0, vpBase))).1 := by rw [h1, h0]
    _ = ((g₁ (0, vpBase)).1 + gDir g₁ * (g₂ (1, vpBase)).1) -
        ((g₁ (0, vpBase)).1 + gDir g₁ * (g₂ (0, vpBase)).1) := by
          rw [g_iso_formula g₁ (g₂ (1, vpBase)), g_iso_formula g₁ (g₂ (0, vpBase))]
    _ = gDir g₁ * ((g₂ (1, vpBase)).1 - (g₂ (0, vpBase)).1) := by ring
    _ = gDir g₁ * gDir g₂ := by rw [hg2]

private lemma gDir_one : gDir (1 : G ≃g G) = 1 := rfl

private lemma gDir_inv (g : G ≃g G) : gDir g⁻¹ = gDir g := by
  have hm := gDir_mul g⁻¹ g
  rw [inv_mul_cancel, gDir_one] at hm
  rcases gDir_abs_eq_one g with h | h <;> rcases gDir_abs_eq_one g⁻¹ with hi | hi <;> simp_all

/-! ### Part 4: Petersen graph has no regular automorphism subgroup -/

private lemma card_filter_product_left {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (R : α → β → Prop) [DecidableRel R] :
    ((A ×ˢ B).filter (fun p => R p.1 p.2)).card = ∑ a ∈ A, (B.filter (R a)).card := by
  have heq : (A ×ˢ B).filter (fun p => R p.1 p.2) =
      A.biUnion (fun a => (B.filter (R a)).image (a, ·)) := by
    ext ⟨a, b⟩
    simp [Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, and_assoc]
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a _ =>
      Finset.card_image_of_injective _ fun _ _ h => (Prod.ext_iff.mp h).2
  · intro a₁ _ a₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨_, _, h1'⟩ := h1
    obtain ⟨_, _, h2'⟩ := h2
    exact hne ((Prod.ext_iff.mp h1').1.trans (Prod.ext_iff.mp h2').1.symm)

private lemma card_filter_product_right {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (R : α → β → Prop) [DecidableRel R] :
    ((A ×ˢ B).filter (fun p => R p.1 p.2)).card = ∑ b ∈ B, (A.filter (fun a => R a b)).card := by
  have hbij : ((A ×ˢ B).filter (fun p => R p.1 p.2)).card =
      ((B ×ˢ A).filter (fun p => R p.2 p.1)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      obtain ⟨hb, ha⟩ := Prod.ext_iff.mp h
      exact Prod.ext ha hb
    · rintro ⟨b, a⟩ h
      simp only [Finset.mem_filter, Finset.mem_product] at h
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1.2, h.1.1⟩, h.2⟩, rfl⟩
  rw [hbij, card_filter_product_left B A (fun b a => R a b)]

private lemma petersen_no_regular_subgroup (K : Subgroup (Equiv.Perm VP)) [Fintype K]
    (hK_aut : ∀ k ∈ K, ∀ u v : VP, P.Adj (k u) (k v) ↔ P.Adj u v)
    (hK_trans : ∀ u v : VP, ∃ k ∈ K, k u = v)
    (hK_card : Fintype.card K = 10) : False := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : 5 ∣ Fintype.card K := by rw [hK_card]; decide
  obtain ⟨r0, hr0_ord⟩ := exists_prime_orderOf_dvd_card (p := 5) h5
  have hfree : ∀ (k : K) (u : VP), k.1 u = u → k = 1 := by
    intro k u hku
    have hsurj : Function.Surjective (fun g : K => g.1 u) := by
      intro v
      obtain ⟨g, hg, hgu⟩ := hK_trans u v
      exact ⟨⟨g, hg⟩, hgu⟩
    have hbij : Function.Bijective (fun g : K => g.1 u) :=
      (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, by rw [hK_card, vp_card]⟩
    exact hbij.1 (by simp [hku])
  have hr_pow_inj : ∀ r : K, orderOf r = 5 → ∀ u : VP,
      Function.Injective (fun i : Fin 5 => (r ^ i.1).1 u) := by
    intro r hr_ord u i j hij
    have heq : r ^ i.1 = r ^ j.1 := by
      rw [← mul_inv_eq_one, ← zpow_natCast, ← zpow_natCast, ← zpow_sub]
      apply hfree _ ((r ^ j.1).1 u)
      have h1 : (r ^ ((i.1 : ℤ) - (j.1 : ℤ))).1 ((r ^ j.1).1 u) = (r ^ i.1).1 u := by
        change ((r ^ ((i.1 : ℤ) - (j.1 : ℤ))) * (r ^ (j.1 : ℤ))).1 u = _
        rw [← zpow_add, sub_add_cancel, zpow_natCast]
      exact h1.trans hij
    have hmod : i.1 ≡ j.1 [MOD orderOf r] := pow_eq_pow_iff_modEq.mp heq
    rw [hr_ord] at hmod
    exact Fin.ext (by
      have hi := i.isLt
      have hj := j.isLt
      exact Nat.ModEq.eq_of_lt_of_lt hmod hi hj)
  -- Helper: number of P-neighbors in the r-orbit of x₀ is 2
  let orbitFinset (r : K) (u : VP) : Finset VP :=
    Finset.univ.image (fun i : Fin 5 => (r ^ i.1).1 u)
  have horb_card : ∀ r : K, orderOf r = 5 → ∀ u : VP, (orbitFinset r u).card = 5 := by
    intro r hr_ord u
    rw [Finset.card_image_of_injective _ (hr_pow_inj r hr_ord u), Finset.card_univ, Fintype.card_fin]
  have horb_mem : ∀ r : K, orderOf r = 5 → ∀ u v : VP,
      v ∈ orbitFinset r u → r.1 v ∈ orbitFinset r u := by
    intro r hr_ord u v hv
    simp only [orbitFinset, Finset.mem_image, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨i, rfl⟩ := hv
    refine ⟨⟨(i.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
    have hr5 : r ^ 5 = 1 := by rw [← hr_ord]; exact pow_orderOf_eq_one r
    have hpow : r ^ ((i.1 + 1) % 5) = r ^ (i.1 + 1) := by
      conv_rhs => rw [← Nat.div_add_mod (i.1 + 1) 5, pow_add, pow_mul, hr5, one_pow, one_mul]
    rw [hpow, pow_succ']
    rfl
  have horb_adj_symm : ∀ (r : K), orderOf r = 5 → ∀ (u : VP) (i : Fin 5),
      P.Adj u ((r ^ i.1).1 u) ↔ P.Adj u ((r ^ ((5 - i.1) % 5)).1 u) := by
    intro r hr_ord u i
    have hr5 : r ^ 5 = 1 := by rw [← hr_ord]; exact pow_orderOf_eq_one r
    have hpow : (r ^ ((5 - i.1) % 5)) * (r ^ i.1) = 1 := by
      have hmod : r ^ ((5 - i.1) % 5) = r ^ (5 - i.1) := by
        conv_rhs => rw [← Nat.div_add_mod (5 - i.1) 5, pow_add, pow_mul, hr5, one_pow, one_mul]
      rw [hmod, ← pow_add, Nat.sub_add_cancel i.isLt.le, hr5]
    constructor
    · intro h
      have h1 := (hK_aut (r ^ ((5 - i.1) % 5)).1 (r ^ ((5 - i.1) % 5)).2 u ((r ^ i.1).1 u)).mpr h
      have h2 : (r ^ ((5 - i.1) % 5)).1 ((r ^ i.1).1 u) = u := by
        change ((r ^ ((5 - i.1) % 5)) * (r ^ i.1)).1 u = u
        rw [hpow]; rfl
      rw [h2] at h1
      exact h1.symm
    · intro h
      have h1 := (hK_aut (r ^ i.1).1 (r ^ i.1).2 u ((r ^ ((5 - i.1) % 5)).1 u)).mpr h
      have h2 : (r ^ i.1).1 ((r ^ ((5 - i.1) % 5)).1 u) = u := by
        change ((r ^ i.1) * (r ^ ((5 - i.1) % 5))).1 u = u
        rw [← pow_add, add_comm, pow_add, hpow]; rfl
      rw [h2] at h1
      exact h1.symm
  -- First, O₁ = orbitFinset r0 vpBase cannot be an independent set
  let O₁₀ : Finset VP := orbitFinset r0 vpBase
  let O₂₀ : Finset VP := Finset.univ \ O₁₀
  have hO₁₀_card : O₁₀.card = 5 := horb_card r0 hr0_ord vpBase
  have hO₂₀_card : O₂₀.card = 5 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, vp_card, hO₁₀_card]
  have hO₁₀_has_edge : ∃ i : Fin 5, P.Adj vpBase ((r0 ^ i.1).1 vpBase) := by
    by_contra hno
    push Not at hno
    have hO₁_indep : ∀ u ∈ O₁₀, ∀ v ∈ O₁₀, ¬ P.Adj u v := by
      intro u hu v hv hadj
      simp only [O₁₀, orbitFinset, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
      obtain ⟨i, rfl⟩ := hu
      obtain ⟨j, rfl⟩ := hv
      have h' : P.Adj vpBase (((r0 ^ i.1)⁻¹ * (r0 ^ j.1)).1 vpBase) := by
        have hinv := (hK_aut ((r0 ^ i.1)⁻¹).1 ((r0 ^ i.1)⁻¹).2 ((r0 ^ i.1).1 vpBase) ((r0 ^ j.1).1 vpBase)).mpr hadj
        have hid : ((r0 ^ i.1)⁻¹).1 ((r0 ^ i.1).1 vpBase) = vpBase := by
          change ((r0 ^ i.1)⁻¹ * (r0 ^ i.1)).1 vpBase = vpBase
          rw [inv_mul_cancel]; rfl
        rwa [hid] at hinv
      have hr5 : r0 ^ 5 = 1 := by rw [← hr0_ord]; exact pow_orderOf_eq_one r0
      have hexp : (r0 ^ i.1)⁻¹ * (r0 ^ j.1) = r0 ^ ((5 - i.1 + j.1) % 5) := by
        have h1 : (r0 ^ i.1)⁻¹ * (r0 ^ j.1) = r0 ^ ((5 - i.1) + j.1) := by
          rw [inv_mul_eq_iff_eq_mul, ← pow_add]
          have : i.1 + (5 - i.1 + j.1) = 5 + j.1 := by omega
          rw [this, pow_add, hr5, one_mul]
        rw [h1]
        conv_lhs => rw [← Nat.div_add_mod (5 - i.1 + j.1) 5, pow_add, pow_mul, hr5, one_pow, one_mul]
      rw [hexp] at h'
      exact hno ⟨(5 - i.1 + j.1) % 5, Nat.mod_lt _ (by decide)⟩ h'
    let E₁₂ : Finset (VP × VP) := (O₁₀ ×ˢ O₂₀).filter (fun p => P.Adj p.1 p.2)
    have hE₁₂_1 : E₁₂.card = 15 := by
      have hsplit : E₁₂.card = ∑ u ∈ O₁₀, (O₂₀.filter (P.Adj u)).card :=
        card_filter_product_left O₁₀ O₂₀ P.Adj
      rw [hsplit]
      have hdeg : ∀ u ∈ O₁₀, (O₂₀.filter (P.Adj u)).card = 3 := by
        intro u hu
        have hsub : Finset.univ.filter (P.Adj u) ⊆ O₂₀ := by
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hv1 => hO₁_indep u hu v hv1 hv⟩
        have heq : O₂₀.filter (P.Adj u) = Finset.univ.filter (P.Adj u) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨hsub (by simp [h]), h⟩⟩
        rw [heq, p_adj_card]
      rw [Finset.sum_congr rfl hdeg, Finset.sum_const, hO₁₀_card]
      decide
    have hE₁₂_2 : E₁₂.card = ∑ v ∈ O₂₀, (O₁₀.filter (P.Adj v)).card := by
      rw [show E₁₂.card = ∑ v ∈ O₂₀, (O₁₀.filter (fun u => P.Adj u v)).card from
        card_filter_product_right O₁₀ O₂₀ P.Adj]
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1
      ext u
      simp only [Finset.mem_filter, P.adj_comm]
    have hle_sum : ∑ v ∈ O₂₀, (O₁₀.filter (P.Adj v)).card ≤ ∑ _v ∈ O₂₀, 3 := by
      refine Finset.sum_le_sum fun v _ => ?_
      calc (O₁₀.filter (P.Adj v)).card
        _ ≤ (Finset.univ.filter (P.Adj v)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
        _ = 3 := p_adj_card v
    have h_all3 : ∀ v ∈ O₂₀, (O₁₀.filter (P.Adj v)).card = 3 := by
      intro v hv
      by_contra hne3
      have hlt : (O₁₀.filter (P.Adj v)).card < 3 := by
        have hle : (O₁₀.filter (P.Adj v)).card ≤ 3 := by
          calc (O₁₀.filter (P.Adj v)).card
            _ ≤ (Finset.univ.filter (P.Adj v)).card :=
                Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
            _ = 3 := p_adj_card v
        omega
      have hsum_lt : ∑ w ∈ O₂₀, (O₁₀.filter (P.Adj w)).card < ∑ _w ∈ O₂₀, 3 :=
        Finset.sum_lt_sum (fun w _ => by
          calc (O₁₀.filter (P.Adj w)).card
            _ ≤ (Finset.univ.filter (P.Adj w)).card :=
                Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
            _ = 3 := p_adj_card w) ⟨v, hv, hlt⟩
      rw [← hE₁₂_2, hE₁₂_1, Finset.sum_const, hO₂₀_card, smul_eq_mul] at hsum_lt
      omega
    have hO₂_indep : ∀ u ∈ O₂₀, ∀ v ∈ O₂₀, ¬ P.Adj u v := by
      intro u hu v hv hadj
      have hdisj : Disjoint (O₁₀.filter (P.Adj u)) ({v} : Finset VP) := by
        rw [Finset.disjoint_singleton_right]
        intro hmem
        exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mp hmem).1
      have hsub : O₁₀.filter (P.Adj u) ∪ {v} ⊆ Finset.univ.filter (P.Adj u) := by
        intro w hw
        rcases Finset.mem_union.mp hw with hw1 | hw2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw1).2⟩
        · rw [Finset.mem_singleton.mp hw2]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, h_all3 u hu, Finset.card_singleton, p_adj_card] at hcard_le
      omega
    exact p_not_bipartite O₁₀ O₂₀
      (fun u => by by_cases h : u ∈ O₁₀ <;> [exact Or.inl h; exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)])
      hO₁_indep hO₂_indep
  -- Normalize r so that P.Adj vpBase (r vpBase)
  obtain ⟨i₀, hi₀⟩ := hO₁₀_has_edge
  have hi₀_ne : i₀.1 ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hi₀
    exact P.loopless.irrefl vpBase hi₀
  have hcase : P.Adj vpBase (r0.1 vpBase) ∨ P.Adj vpBase ((r0 ^ 2).1 vpBase) := by
    rcases (show i₀.1 = 1 ∨ i₀.1 = 2 ∨ i₀.1 = 3 ∨ i₀.1 = 4 by omega) with
      h | h | h | h
    · rw [h, pow_one] at hi₀; exact Or.inl hi₀
    · rw [h] at hi₀; exact Or.inr hi₀
    · have h' := (horb_adj_symm r0 hr0_ord vpBase i₀).mp hi₀
      have h2 : (5 - i₀.1) % 5 = 2 := by rw [h]
      rw [h2] at h'
      exact Or.inr h'
    · have h' := (horb_adj_symm r0 hr0_ord vpBase i₀).mp hi₀
      have h1 : (5 - i₀.1) % 5 = 1 := by rw [h]
      rw [h1, pow_one] at h'
      exact Or.inl h'
  obtain ⟨r, hr_ord, hr_adj⟩ : ∃ r : K, orderOf r = 5 ∧ P.Adj vpBase (r.1 vpBase) := by
    rcases hcase with h | h
    · exact ⟨r0, hr0_ord, h⟩
    · refine ⟨r0 ^ 2, ?_, h⟩
      rw [orderOf_pow, hr0_ord]
      decide
  have hr5 : r ^ 5 = 1 := by rw [← hr_ord]; exact pow_orderOf_eq_one r
  let x₀ : VP := vpBase
  let O₁ : Finset VP := orbitFinset r x₀
  let O₂ : Finset VP := Finset.univ \ O₁
  have hO₁_card : O₁.card = 5 := horb_card r hr_ord x₀
  have hO₂_card : O₂.card = 5 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, vp_card, hO₁_card]
  have h_adj1 : P.Adj x₀ (r.1 x₀) := hr_adj
  have h_adj4 : P.Adj x₀ ((r ^ 4).1 x₀) := by
    have h := (horb_adj_symm r hr_ord x₀ ⟨1, by decide⟩).mp (by simpa using h_adj1)
    simpa using h
  -- Check that x₀ has at least 2 neighbors in O₁, hence at most 1 in O₂, and in fact at least 1 in O₂
  have hinj_ne : ∀ a b : ℕ, (ha : a < 5) → (hb : b < 5) → a ≠ b →
      (r ^ a).1 x₀ ≠ (r ^ b).1 x₀ := by
    intro a b ha hb hab h
    have h1 := @hr_pow_inj r hr_ord x₀ ⟨a, ha⟩ ⟨b, hb⟩ h
    exact hab (Fin.ext_iff.mp h1)
  have h_r1_ne_r4 : r.1 x₀ ≠ (r ^ 4).1 x₀ := by
    simpa using hinj_ne 1 4 (by decide) (by decide) (by decide)
  have h_r1_mem : r.1 x₀ ∈ O₁ := by
    simp only [O₁, orbitFinset, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨1, by decide⟩, by simp⟩
  have h_r4_mem : (r ^ 4).1 x₀ ∈ O₁ := by
    simp only [O₁, orbitFinset, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨4, by decide⟩, rfl⟩
  have h_O₁_nb_ge2 : 2 ≤ (O₁.filter (P.Adj x₀)).card := by
    have hsub : ({r.1 x₀, (r ^ 4).1 x₀} : Finset VP) ⊆ O₁.filter (P.Adj x₀) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨h_r1_mem, h_adj1⟩
      · exact Finset.mem_filter.mpr ⟨h_r4_mem, h_adj4⟩
    calc 2 = ({r.1 x₀, (r ^ 4).1 x₀} : Finset VP).card := (Finset.card_pair h_r1_ne_r4).symm
      _ ≤ (O₁.filter (P.Adj x₀)).card := Finset.card_le_card hsub
  have h_O₁_nb_le2 : (O₁.filter (P.Adj x₀)).card ≤ 2 := by
    -- If x₀ had 3 neighbors in O₁, then O₁ would have 0 neighbors in O₂, contradicting p_not_bipartite or connectivity,
    -- or simply count edges from O₁ to O₁: each vertex has even degree in O₁!
    have h_even_subset : O₁.filter (P.Adj x₀) ⊆
        {r.1 x₀, (r ^ 4).1 x₀, (r ^ 2).1 x₀, (r ^ 3).1 x₀} := by
      intro w hw
      simp only [Finset.mem_filter, O₁, orbitFinset, Finset.mem_image, Finset.mem_univ,
        true_and] at hw
      rcases hw with ⟨⟨i, rfl⟩, hadj⟩
      rcases (show i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 by omega) with
        h | h | h | h | h
      · rw [h, pow_zero] at hadj; exact absurd hadj (P.loopless.irrefl x₀)
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]
    by_contra hgt2
    push Not at hgt2
    have hcard_univ : (Finset.univ.filter (P.Adj x₀)).card = 3 := p_adj_card x₀
    have hcard_O1 : (O₁.filter (P.Adj x₀)).card = 3 := by
      have hle3 : (O₁.filter (P.Adj x₀)).card ≤ 3 := by
        rw [← hcard_univ]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      omega
    -- Wait: if (r^2).1 x₀ is adjacent to x₀, then (r^3).1 x₀ is ALSO adjacent to x₀, giving 4 neighbors!
    have h_r2_or_r3 : P.Adj x₀ ((r ^ 2).1 x₀) ∨ P.Adj x₀ ((r ^ 3).1 x₀) := by
      by_contra hneither
      push Not at hneither
      have hsub2 : O₁.filter (P.Adj x₀) ⊆ {r.1 x₀, (r ^ 4).1 x₀} := by
        intro w hw
        have hw4 := h_even_subset hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw4 ⊢
        rcases hw4 with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd (Finset.mem_filter.mp hw).2 hneither.1
        · exact absurd (Finset.mem_filter.mp hw).2 hneither.2
      have hle2 := Finset.card_le_card hsub2
      have : ({r.1 x₀, (r ^ 4).1 x₀} : Finset VP).card ≤ 2 := Finset.card_le_two
      omega
    have h_both23 : P.Adj x₀ ((r ^ 2).1 x₀) ∧ P.Adj x₀ ((r ^ 3).1 x₀) := by
      rcases h_r2_or_r3 with h2 | h3
      · refine ⟨h2, ?_⟩
        have h' := (horb_adj_symm r hr_ord x₀ ⟨2, by decide⟩).mp h2
        simpa using h'
      · refine ⟨?_, h3⟩
        have h' := (horb_adj_symm r hr_ord x₀ ⟨3, by decide⟩).mp h3
        simpa using h'
    have hsub4 : ({r.1 x₀, (r ^ 4).1 x₀, (r ^ 2).1 x₀, (r ^ 3).1 x₀} : Finset VP) ⊆
        Finset.univ.filter (P.Adj x₀) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hw with rfl | rfl | rfl | rfl
      · exact h_adj1
      · exact h_adj4
      · exact h_both23.1
      · exact h_both23.2
    have hcard4 : ({r.1 x₀, (r ^ 4).1 x₀, (r ^ 2).1 x₀, (r ^ 3).1 x₀} : Finset VP).card = 4 := by
      have hn1 : r.1 x₀ ≠ (r ^ 4).1 x₀ := h_r1_ne_r4
      have hn2 : r.1 x₀ ≠ (r ^ 2).1 x₀ := by
        simpa using hinj_ne 1 2 (by decide) (by decide) (by decide)
      have hn3 : r.1 x₀ ≠ (r ^ 3).1 x₀ := by
        simpa using hinj_ne 1 3 (by decide) (by decide) (by decide)
      have hn24 : (r ^ 4).1 x₀ ≠ (r ^ 2).1 x₀ :=
        hinj_ne 4 2 (by decide) (by decide) (by decide)
      have hn34 : (r ^ 4).1 x₀ ≠ (r ^ 3).1 x₀ :=
        hinj_ne 4 3 (by decide) (by decide) (by decide)
      have hn23 : (r ^ 2).1 x₀ ≠ (r ^ 3).1 x₀ :=
        hinj_ne 2 3 (by decide) (by decide) (by decide)
      have hnot1 : r.1 x₀ ∉ ({(r ^ 4).1 x₀, (r ^ 2).1 x₀, (r ^ 3).1 x₀} : Finset VP) := by
        intro h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · exact hn1 h
        · exact hn2 h
        · exact hn3 h
      have hnot2 : (r ^ 4).1 x₀ ∉ ({(r ^ 2).1 x₀, (r ^ 3).1 x₀} : Finset VP) := by
        intro h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · exact hn24 h
        · exact hn34 h
      rw [Finset.card_insert_of_notMem hnot1,
        Finset.card_insert_of_notMem hnot2,
        Finset.card_pair hn23]
    have hle := Finset.card_le_card hsub4
    rw [hcard4, hcard_univ] at hle
    omega
  have h_O₁_nb_eq2 : (O₁.filter (P.Adj x₀)).card = 2 := le_antisymm h_O₁_nb_le2 h_O₁_nb_ge2
  have h_O₂_nb_eq1 : (O₂.filter (P.Adj x₀)).card = 1 := by
    have hdisj : Disjoint (O₁.filter (P.Adj x₀)) (O₂.filter (P.Adj x₀)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw2).1).2 (Finset.mem_filter.mp hw1).1
    have hunion : O₁.filter (P.Adj x₀) ∪ O₂.filter (P.Adj x₀) = Finset.univ.filter (P.Adj x₀) := by
      apply Finset.ext
      intro w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, O₂, Finset.mem_sdiff]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h
        by_cases hw : w ∈ O₁
        · exact Or.inl ⟨hw, h⟩
        · exact Or.inr ⟨hw, h⟩
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, p_adj_card, h_O₁_nb_eq2] at hcard
    omega
  obtain ⟨y₀, hy₀_mem⟩ := Finset.card_pos.mp (by rw [h_O₂_nb_eq1]; decide)
  have hy₀_O₂ : y₀ ∈ O₂ := (Finset.mem_filter.mp hy₀_mem).1
  have hy₀_adj : P.Adj x₀ y₀ := (Finset.mem_filter.mp hy₀_mem).2
  -- Show O₂ = orbitFinset r y₀
  have hO₂_eq_orb : orbitFinset r y₀ = O₂ := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [horb_card r hr_ord y₀, hO₂_card])
    intro w hw
    simp only [orbitFinset, Finset.mem_image, Finset.mem_univ, true_and] at hw
    obtain ⟨i, rfl⟩ := hw
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem1 => ?_⟩
    -- If (r ^ i.1).1 y₀ ∈ O₁, then y₀ ∈ O₁ since r preserves O₁
    have hy_in_O1 : ∀ m : ℕ, (r ^ m).1 y₀ ∈ O₁ → y₀ ∈ O₁ := by
      intro m hm
      have hinv : y₀ = (r ^ ((5 - m % 5) % 5)).1 ((r ^ m).1 y₀) := by
        change y₀ = ((r ^ ((5 - m % 5) % 5)) * (r ^ m)).1 y₀
        have hp : (r ^ ((5 - m % 5) % 5)) * (r ^ m) = 1 := by
          have h1 : r ^ ((5 - m % 5) % 5) = r ^ (5 - m % 5) := by
            conv_rhs => rw [← Nat.div_add_mod (5 - m % 5) 5, pow_add, pow_mul, hr5, one_pow, one_mul]
          have h2 : r ^ m = r ^ (m % 5) := by
            conv_lhs => rw [← Nat.div_add_mod m 5, pow_add, pow_mul, hr5, one_pow, one_mul]
          rw [h1, h2, ← pow_add, Nat.sub_add_cancel (Nat.mod_lt m (by decide)).le, hr5]
        rw [hp]; rfl
      rw [hinv]
      clear hinv
      suffices ∀ k : ℕ, ∀ v ∈ O₁, (r ^ k).1 v ∈ O₁ from this _ _ hm
      intro k
      induction k with
      | zero => intro v hv; simpa using hv
      | succ k ih =>
        intro v hv
        rw [pow_succ']
        exact horb_mem r hr_ord x₀ _ (ih v hv)
    exact (Finset.mem_sdiff.mp hy₀_O₂).2 (hy_in_O1 i.1 hmem1)
  -- Show y₀ cannot be adjacent to r y₀ (by C₄-freeness)
  have hy₀_not_adj_r1 : ¬ P.Adj y₀ (r.1 y₀) := by
    intro h
    have hrx : P.Adj (r.1 x₀) (r.1 y₀) := (hK_aut r.1 r.2 x₀ y₀).mpr hy₀_adj
    have hx0_ne_ry0 : x₀ ≠ r.1 y₀ := by
      intro heq
      have hm1 : x₀ ∈ O₁ := by
        simp only [O₁, orbitFinset, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨⟨0, by decide⟩, by simp⟩
      have hm2 : r.1 y₀ ∈ O₂ := by
        rw [← hO₂_eq_orb]
        simp only [orbitFinset, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨⟨1, by decide⟩, by simp⟩
      rw [← heq] at hm2
      exact (Finset.mem_sdiff.mp hm2).2 hm1
    have hc4 := p_c4_free h_adj1 hrx h.symm hy₀_adj.symm (by
      intro heq
      have hm1 : r.1 x₀ ∈ O₁ := h_r1_mem
      have hm2 : y₀ ∈ O₂ := hy₀_O₂
      rw [← heq] at hm2
      exact (Finset.mem_sdiff.mp hm2).2 hm1)
    exact hx0_ne_ry0 hc4
  -- Count edges between O₁ and O₂ to show y₀ has 1 neighbor in O₁, hence 2 neighbors in O₂
  have hy₀_O₁_nb_eq1 : (O₁.filter (P.Adj y₀)).card = 1 := by
    let E₁₂ : Finset (VP × VP) := (O₁ ×ˢ O₂).filter (fun p => P.Adj p.1 p.2)
    have hE₁₂_1 : E₁₂.card = 5 := by
      have hsplit : E₁₂.card = ∑ u ∈ O₁, (O₂.filter (P.Adj u)).card :=
        card_filter_product_left O₁ O₂ P.Adj
      have hdeg1 : ∀ u ∈ O₁, (O₂.filter (P.Adj u)).card = 1 := by
        intro u hu
        simp only [O₁, orbitFinset, Finset.mem_image, Finset.mem_univ, true_and] at hu
        obtain ⟨i, rfl⟩ := hu
        have hbij : (O₂.filter (P.Adj ((r ^ i.1).1 x₀))).card = (O₂.filter (P.Adj x₀)).card := by
          refine Finset.card_bij (fun w _ => ((r ^ i.1)⁻¹).1 w) ?_ ?_ ?_
          · intro w hw
            simp only [Finset.mem_filter] at hw ⊢
            have hw2 : ((r ^ i.1)⁻¹).1 w ∈ O₂ := by
              rw [← hO₂_eq_orb] at hw ⊢
              simp only [orbitFinset, Finset.mem_image, Finset.mem_univ, true_and] at hw ⊢
              obtain ⟨j, rfl⟩ := hw.1
              refine ⟨⟨(5 - i.1 + j.1) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
              change (r ^ ((5 - i.1 + j.1) % 5)).1 y₀ = ((r ^ i.1)⁻¹ * (r ^ j.1)).1 y₀
              have hexp : (r ^ i.1)⁻¹ * (r ^ j.1) = r ^ ((5 - i.1 + j.1) % 5) := by
                have h1 : (r ^ i.1)⁻¹ * (r ^ j.1) = r ^ (5 - i.1 + j.1) := by
                  rw [inv_mul_eq_iff_eq_mul, ← pow_add]
                  have : i.1 + (5 - i.1 + j.1) = 5 + j.1 := by omega
                  rw [this, pow_add, hr5, one_mul]
                rw [h1]
                conv_lhs => rw [← Nat.div_add_mod (5 - i.1 + j.1) 5, pow_add, pow_mul, hr5, one_pow, one_mul]
              rw [hexp]
            refine ⟨hw2, ?_⟩
            have hadj := (hK_aut ((r ^ i.1)⁻¹).1 ((r ^ i.1)⁻¹).2 ((r ^ i.1).1 x₀) w).mpr hw.2
            have hid : ((r ^ i.1)⁻¹).1 ((r ^ i.1).1 x₀) = x₀ := by
              change ((r ^ i.1)⁻¹ * (r ^ i.1)).1 x₀ = x₀
              rw [inv_mul_cancel]; rfl
            rwa [hid] at hadj
          · intro w₁ _ w₂ _ h
            exact ((r ^ i.1)⁻¹).1.injective h
          · intro w hw
            simp only [Finset.mem_filter] at hw
            refine ⟨(r ^ i.1).1 w, ?_, ?_⟩
            · have hw2 : (r ^ i.1).1 w ∈ O₂ := by
                rw [← hO₂_eq_orb] at hw ⊢
                simp only [orbitFinset, Finset.mem_image, Finset.mem_univ, true_and] at hw ⊢
                obtain ⟨j, rfl⟩ := hw.1
                refine ⟨⟨(i.1 + j.1) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
                change (r ^ ((i.1 + j.1) % 5)).1 y₀ = ((r ^ i.1) * (r ^ j.1)).1 y₀
                rw [← pow_add]
                conv_rhs => rw [← Nat.div_add_mod (i.1 + j.1) 5, pow_add, pow_mul, hr5, one_pow, one_mul]
              refine Finset.mem_filter.mpr ⟨hw2, ?_⟩
              exact (hK_aut (r ^ i.1).1 (r ^ i.1).2 x₀ w).mpr hw.2
            · change ((r ^ i.1)⁻¹ * (r ^ i.1)).1 w = w
              rw [inv_mul_cancel]; rfl
        rw [hbij, h_O₂_nb_eq1]
      rw [hsplit, Finset.sum_congr rfl hdeg1, Finset.sum_const, hO₁_card]
      decide
    have hE₁₂_2 : E₁₂.card = ∑ v ∈ O₂, (O₁.filter (P.Adj v)).card := by
      rw [show E₁₂.card = ∑ v ∈ O₂, (O₁.filter (fun u => P.Adj u v)).card from
        card_filter_product_right O₁ O₂ P.Adj]
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1
      ext u
      simp only [Finset.mem_filter, P.adj_comm]
    have hconst2 : ∀ v ∈ O₂, (O₁.filter (P.Adj v)).card = (O₁.filter (P.Adj y₀)).card := by
      intro v hv
      rw [← hO₂_eq_orb] at hv
      simp only [orbitFinset, Finset.mem_image, Finset.mem_univ, true_and] at hv
      obtain ⟨i, rfl⟩ := hv
      refine Finset.card_bij (fun w _ => ((r ^ i.1)⁻¹).1 w) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter] at hw ⊢
        have hw1 : ((r ^ i.1)⁻¹).1 w ∈ O₁ := by
          simp only [O₁, orbitFinset, Finset.mem_image, Finset.mem_univ, true_and] at hw ⊢
          obtain ⟨j, rfl⟩ := hw.1
          refine ⟨⟨(5 - i.1 + j.1) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
          change (r ^ ((5 - i.1 + j.1) % 5)).1 x₀ = ((r ^ i.1)⁻¹ * (r ^ j.1)).1 x₀
          have hexp : (r ^ i.1)⁻¹ * (r ^ j.1) = r ^ ((5 - i.1 + j.1) % 5) := by
            have h1 : (r ^ i.1)⁻¹ * (r ^ j.1) = r ^ (5 - i.1 + j.1) := by
              rw [inv_mul_eq_iff_eq_mul, ← pow_add]
              have : i.1 + (5 - i.1 + j.1) = 5 + j.1 := by omega
              rw [this, pow_add, hr5, one_mul]
            rw [h1]
            conv_lhs => rw [← Nat.div_add_mod (5 - i.1 + j.1) 5, pow_add, pow_mul, hr5, one_pow, one_mul]
          rw [hexp]
        refine ⟨hw1, ?_⟩
        have hadj := (hK_aut ((r ^ i.1)⁻¹).1 ((r ^ i.1)⁻¹).2 ((r ^ i.1).1 y₀) w).mpr hw.2
        have hid : ((r ^ i.1)⁻¹).1 ((r ^ i.1).1 y₀) = y₀ := by
          change ((r ^ i.1)⁻¹ * (r ^ i.1)).1 y₀ = y₀
          rw [inv_mul_cancel]; rfl
        rwa [hid] at hadj
      · intro w₁ _ w₂ _ h
        exact ((r ^ i.1)⁻¹).1.injective h
      · intro w hw
        simp only [Finset.mem_filter] at hw
        refine ⟨(r ^ i.1).1 w, ?_, ?_⟩
        · have hw1 : (r ^ i.1).1 w ∈ O₁ := by
            simp only [O₁, orbitFinset, Finset.mem_image, Finset.mem_univ, true_and] at hw ⊢
            obtain ⟨j, rfl⟩ := hw.1
            refine ⟨⟨(i.1 + j.1) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
            change (r ^ ((i.1 + j.1) % 5)).1 x₀ = ((r ^ i.1) * (r ^ j.1)).1 x₀
            rw [← pow_add]
            conv_rhs => rw [← Nat.div_add_mod (i.1 + j.1) 5, pow_add, pow_mul, hr5, one_pow, one_mul]
          refine Finset.mem_filter.mpr ⟨hw1, ?_⟩
          exact (hK_aut (r ^ i.1).1 (r ^ i.1).2 y₀ w).mpr hw.2
        · change ((r ^ i.1)⁻¹ * (r ^ i.1)).1 w = w
          rw [inv_mul_cancel]; rfl
    rw [hE₁₂_1, Finset.sum_congr rfl hconst2, Finset.sum_const, hO₂_card, smul_eq_mul] at hE₁₂_2
    omega
  have hy₀_O₂_nb_eq2 : (O₂.filter (P.Adj y₀)).card = 2 := by
    have hdisj : Disjoint (O₁.filter (P.Adj y₀)) (O₂.filter (P.Adj y₀)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw2).1).2 (Finset.mem_filter.mp hw1).1
    have hunion : O₁.filter (P.Adj y₀) ∪ O₂.filter (P.Adj y₀) = Finset.univ.filter (P.Adj y₀) := by
      apply Finset.ext
      intro w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, O₂, Finset.mem_sdiff]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h
        by_cases hw : w ∈ O₁
        · exact Or.inl ⟨hw, h⟩
        · exact Or.inr ⟨hw, h⟩
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, p_adj_card, hy₀_O₁_nb_eq1] at hcard
    omega
  have hy₀_not_adj_r4 : ¬ P.Adj y₀ ((r ^ 4).1 y₀) := by
    intro h
    have h' := (horb_adj_symm r hr_ord y₀ ⟨4, by decide⟩).mp h
    simp only [Nat.reduceSub, Nat.reduceMod, pow_one] at h'
    exact hy₀_not_adj_r1 h'
  -- Wait: if y₀ had a neighbor (r ^ a).1 y₀ in O₂, then a = 2 or a = 3!
  -- Actually let's prove: for i : Fin 5, P.Adj y₀ ((r ^ i.1).1 y₀) → i.1 = 2 ∨ i.1 = 3!
  have hy₀_O₂_only23 : ∀ i : Fin 5, P.Adj y₀ ((r ^ i.1).1 y₀) → i.1 = 2 ∨ i.1 = 3 := by
    intro i hadj
    rcases (show i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 by omega) with
      h | h | h | h | h
    · rw [h, pow_zero] at hadj; exact absurd hadj (P.loopless.irrefl y₀)
    · rw [h, pow_one] at hadj; exact absurd hadj hy₀_not_adj_r1
    · exact Or.inl h
    · exact Or.inr h
    · rw [h] at hadj; exact absurd hadj hy₀_not_adj_r4
  -- Now use index-2 subgroup R = zpowers r in K
  let R : Subgroup K := Subgroup.zpowers r
  have hR_card : Fintype.card R = 5 := by
    rw [Fintype.card_zpowers, hr_ord]
  let R_fin : Finset K := Finset.univ.filter (· ∈ R)
  have hR_fin_card : R_fin.card = 5 := by
    have h : R_fin.card = Fintype.card R := by
      rw [← Fintype.card_coe R_fin]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h, hR_card]
  have hR_normal_and_sq : ∀ k : K, k * r * k⁻¹ ∈ R ∧ k ^ 2 ∈ R := by
    intro k
    by_cases hk : k ∈ R
    · exact ⟨R.mul_mem (R.mul_mem hk (Subgroup.mem_zpowers r)) (R.inv_mem hk),
        R.pow_mem hk 2⟩
    · have hleft_disj : Disjoint R_fin (R_fin.image (k * ·)) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        simp only [R_fin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at ha1 ha2
        obtain ⟨b, hb, rfl⟩ := ha2
        exact hk (by have := R.mul_mem ha1 (R.inv_mem hb); rwa [mul_inv_cancel_right] at this)
      have hleft_card : (R_fin ∪ R_fin.image (k * ·)).card = 10 := by
        rw [Finset.card_union_of_disjoint hleft_disj,
          Finset.card_image_of_injective _ (mul_right_injective k), hR_fin_card]
      have hleft_univ : R_fin ∪ R_fin.image (k * ·) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hleft_card, hK_card])
      have hright_disj : Disjoint R_fin (R_fin.image (· * k)) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        simp only [R_fin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at ha1 ha2
        obtain ⟨b, hb, rfl⟩ := ha2
        exact hk (by have := R.mul_mem (R.inv_mem hb) ha1; rwa [inv_mul_cancel_left] at this)
      have hright_card : (R_fin ∪ R_fin.image (· * k)).card = 10 := by
        rw [Finset.card_union_of_disjoint hright_disj,
          Finset.card_image_of_injective _ (mul_left_injective k), hR_fin_card]
      have hright_univ : R_fin ∪ R_fin.image (· * k) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hright_card, hK_card])
      have hcoset_eq : R_fin.image (k * ·) = R_fin.image (· * k) := by
        have heq1 : R_fin.image (k * ·) = Finset.univ \ R_fin := by
          ext a
          have ha_univ := Finset.mem_univ a
          rw [← hleft_univ, Finset.mem_union] at ha_univ
          have hnot := Finset.disjoint_left.mp hleft_disj
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact ⟨fun h => fun hr => hnot hr h, fun hr => ha_univ.resolve_left hr⟩
        have heq2 : R_fin.image (· * k) = Finset.univ \ R_fin := by
          ext a
          have ha_univ := Finset.mem_univ a
          rw [← hright_univ, Finset.mem_union] at ha_univ
          have hnot := Finset.disjoint_left.mp hright_disj
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact ⟨fun h => fun hr => hnot hr h, fun hr => ha_univ.resolve_left hr⟩
        exact heq1.trans heq2.symm
      constructor
      · have hkr : k * r ∈ R_fin.image (k * ·) :=
          Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subgroup.mem_zpowers r⟩, rfl⟩
        rw [hcoset_eq, Finset.mem_image] at hkr
        obtain ⟨b, hb, hbk⟩ := hkr
        have hbR : b ∈ R := (Finset.mem_filter.mp hb).2
        have heq : k * r * k⁻¹ = b := by rw [← hbk, mul_inv_cancel_right]
        rwa [heq]
      · have hnot_coset : k ^ 2 ∉ R_fin.image (k * ·) := by
          intro hmem
          rw [Finset.mem_image] at hmem
          obtain ⟨b, hb, hbk⟩ := hmem
          have heq : k = b := mul_left_cancel (a := k) (by rw [← sq]; exact hbk.symm)
          exact hk (heq ▸ (Finset.mem_filter.mp hb).2)
        have hmem_univ := Finset.mem_univ (k ^ 2)
        rw [← hleft_univ, Finset.mem_union] at hmem_univ
        exact (Finset.mem_filter.mp (hmem_univ.resolve_right hnot_coset)).2
  obtain ⟨h_raw, hh_mem, hhx⟩ := hK_trans x₀ y₀
  let h : K := ⟨h_raw, hh_mem⟩
  have hconj_in_R : h * r * h⁻¹ ∈ R := (hR_normal_and_sq h).1
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hconj_in_R
  let a_nat : ℕ := (z % 5).toNat
  have ha_lt : a_nat < 5 := by omega
  have ha_z : (a_nat : ℤ) = z % 5 := by omega
  have hr_z : r ^ z = r ^ a_nat := by
    have hz1 : z = 5 * (z / 5) + (a_nat : ℤ) := by omega
    conv_lhs => rw [hz1, zpow_add, zpow_mul, (show (r : K) ^ (5 : ℤ) = 1 by exact_mod_cast hr5),
      one_zpow, one_mul, zpow_natCast]
  let a : Fin 5 := ⟨a_nat, ha_lt⟩
  have hconj : h * r * h⁻¹ = r ^ a.1 := by
    rw [← hz, hr_z]
  have hcomm_conj : h.1 (r.1 x₀) = (r ^ a.1).1 y₀ := by
    have heq : h * r = (r ^ a.1) * h := by
      rw [← hconj, mul_assoc, inv_mul_cancel, mul_one]
    calc h.1 (r.1 x₀)
      _ = (h * r).1 x₀ := rfl
      _ = ((r ^ a.1) * h).1 x₀ := by rw [heq]
      _ = (r ^ a.1).1 (h.1 x₀) := rfl
      _ = (r ^ a.1).1 y₀ := by simp [h, hhx]
  have hy_adj_ra : P.Adj y₀ ((r ^ a.1).1 y₀) := by
    rw [← hcomm_conj, ← hhx]
    exact (hK_aut h.1 h.2 x₀ (r.1 x₀)).mpr h_adj1
  have ha_23 : a.1 = 2 ∨ a.1 = 3 := hy₀_O₂_only23 a hy_adj_ra
  have hsq_conj1 : h ^ 2 * r * (h ^ 2)⁻¹ = r ^ 4 := by
    have hstep1 : ∀ m : ℕ, h * (r ^ m) * h⁻¹ = (h * r * h⁻¹) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, pow_succ, ← ih]
        group
    have hstep2 : h ^ 2 * r * (h ^ 2)⁻¹ = h * (h * r * h⁻¹) * h⁻¹ := by
      simp [sq, mul_assoc]
    rw [hstep2, hconj, hstep1, hconj, ← pow_mul]
    rcases ha_23 with ha2 | ha3
    · rw [ha2]
    · rw [ha3]
      have h9 : r ^ (3 * 3) = r ^ (5 + 4) := by rfl
      rw [h9, pow_add, hr5, one_mul]
  have hsq_conj2 : h ^ 2 * r * (h ^ 2)⁻¹ = r := by
    obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp (hR_normal_and_sq h).2
    rw [← hb]
    have hcomm : r ^ b * r = r * r ^ b := by
      rw [← zpow_add_one, ← zpow_one_add, add_comm]
    rw [hcomm, mul_inv_cancel_right]
  have hr4_eq : r ^ 4 = r := hsq_conj1.symm.trans hsq_conj2
  have hr3_eq : r ^ 3 = 1 := by
    apply mul_right_cancel (b := r)
    calc r ^ 3 * r = r ^ 4 := (pow_succ r 3).symm
      _ = r := hr4_eq
      _ = 1 * r := (one_mul r).symm
  have hdvd : 5 ∣ 3 := by
    rw [← hr_ord]
    exact orderOf_dvd_of_pow_eq_one hr3_eq
  omega

/-! ### Part 5: Main proof for `OMA.S_mo_511411.main` -/

private lemma dist_fst_le {x y : V} (w : G.Walk x y) : |x.1 - y.1| ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab rest ih =>
    have h1 : |a.1 - b.1| ≤ 1 := hab.2.1
    rw [abs_le] at h1 ih ⊢
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

private lemma separated_three_Z (u₀ : VP) :
    OMA.S_mo_511411.Separated G 3 { x : V | ∃ k : ℤ, x = (3 * k, u₀) } := by
  rintro x ⟨k₁, rfl⟩ y ⟨k₂, rfl⟩ hne
  have hk : k₁ ≠ k₂ := fun h => hne (by rw [h])
  have hreach : G.Reachable (3 * k₁, u₀) (3 * k₂, u₀) := g_connected _ _
  obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
  have h1 := dist_fst_le w
  rw [hw, abs_le] at h1
  dsimp at h1
  omega

private lemma maximal_separated_three_Z (u₀ : VP) :
    ∀ Y : Set V, { x : V | ∃ k : ℤ, x = (3 * k, u₀) } ⊆ Y →
      OMA.S_mo_511411.Separated G 3 Y →
      Y ⊆ { x : V | ∃ k : ℤ, x = (3 * k, u₀) } := by
  intro Y hsub hsep y hy
  let k : ℤ := (y.1 + 1) / 3
  have hk_close : |y.1 - 3 * k| ≤ 1 := by
    rw [abs_le]
    omega
  let z : V := (3 * k, u₀)
  have hzZ : z ∈ { x : V | ∃ k : ℤ, x = (3 * k, u₀) } := ⟨k, rfl⟩
  have hzY : z ∈ Y := hsub hzZ
  by_cases hyz : y = z
  · exact hyz ▸ hzZ
  · have hdist_ge : 3 ≤ G.dist y z := hsep hy hzY hyz
    have hdist_le : G.dist y z ≤ 2 := by
      rcases p_diam_le_two y.2 u₀ with hu | hadj | ⟨w, hyw, hwu⟩
      · have hadjG : G.Adj y z := ⟨hyz, hk_close, Or.inl hu⟩
        exact le_trans (SimpleGraph.dist_le hadjG.toWalk) (by simp)
      · have hadjG : G.Adj y z := ⟨hyz, hk_close, Or.inr hadj⟩
        exact le_trans (SimpleGraph.dist_le hadjG.toWalk) (by simp)
      · let mid : V := (y.1, w)
        have h1 : G.Adj y mid :=
          ⟨fun h => hyw.ne (Prod.ext_iff.mp h).2, by simp [mid], Or.inr hyw⟩
        have h2 : G.Adj mid z :=
          ⟨fun h => hwu.ne (Prod.ext_iff.mp h).2, hk_close, Or.inr hwu⟩
        exact le_trans (SimpleGraph.dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))) (by simp)
    omega

theorem main_proof :
    ∃ (V : Type) (G : SimpleGraph V), Infinite V ∧ G.Connected ∧
      (∀ x, (G.neighborSet x).Finite) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y) ∧
      ∀ Γ : Subgroup (G ≃g G), (∀ x y, ∃ g ∈ Γ, g x = y) →
        ∃ (g : G ≃g G) (Z : Set V), g ∈ Γ ∧ g ≠ 1 ∧
          OMA.S_mo_511411.Separated G 3 Z ∧
          (∀ Y : Set V, Z ⊆ Y → OMA.S_mo_511411.Separated G 3 Y → Y ⊆ Z) ∧
          ∀ z ∈ Z, g z = z := by
  classical
  refine ⟨V, G, v_infinite, g_connected, g_locally_finite, g_transitive, ?_⟩
  intro Γ hΓ_trans
  let Γ₀ : Subgroup (G ≃g G) :=
    { carrier := { g ∈ Γ | (g (0, vpBase)).1 = 0 }
      mul_mem' := by
        intro g₁ g₂ hg₁ hg₂
        refine ⟨Γ.mul_mem hg₁.1 hg₂.1, ?_⟩
        change (g₁ (g₂ (0, vpBase))).1 = 0
        rw [g_iso_formula g₁ (g₂ (0, vpBase))]
        simp [hg₁.2, hg₂.2]
      one_mem' := ⟨Γ.one_mem, rfl⟩
      inv_mem' := by
        intro g hg
        refine ⟨Γ.inv_mem hg.1, ?_⟩
        have h0 : g (g⁻¹ (0, vpBase)) = (0, vpBase) := g.apply_symm_apply _
        rw [g_iso_formula g (g⁻¹ (0, vpBase))] at h0
        have h1 := (Prod.ext_iff.mp h0).1
        rw [hg.2, zero_add] at h1
        rcases gDir_abs_eq_one g with hd | hd <;> rw [hd] at h1 <;> omega }
  let Γ₀_plus : Subgroup (G ≃g G) :=
    { carrier := { g ∈ Γ₀ | gDir g = 1 }
      mul_mem' := by
        intro g₁ g₂ hg₁ hg₂
        exact ⟨Γ₀.mul_mem hg₁.1 hg₂.1, by rw [gDir_mul, hg₁.2, hg₂.2, mul_one]⟩
      one_mem' := ⟨Γ₀.one_mem, gDir_one⟩
      inv_mem' := by
        intro g hg
        exact ⟨Γ₀.inv_mem hg.1, by rw [gDir_inv, hg.2]⟩ }
  let toPerm : (P ≃g P) →* Equiv.Perm VP :=
    { toFun := fun σ => σ.toEquiv
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let proj : (G ≃g G) →* Equiv.Perm VP := toPerm.comp layerAutHom
  let H₀ : Subgroup (Equiv.Perm VP) := Γ₀.map proj
  let H₀_plus : Subgroup (Equiv.Perm VP) := Γ₀_plus.map proj
  let : Fintype H₀ := Fintype.ofFinite H₀
  let : Fintype H₀_plus := Fintype.ofFinite H₀_plus
  have hH₀_aut : ∀ k ∈ H₀, ∀ u v : VP, P.Adj (k u) (k v) ↔ P.Adj u v := by
    rintro k ⟨g, _, rfl⟩ u v
    exact (layerAut g).map_rel_iff
  have hH₀_trans : ∀ u v : VP, ∃ k ∈ H₀, k u = v := by
    intro u v
    obtain ⟨g, hgΓ, hguv⟩ := hΓ_trans (0, u) (0, v)
    have hg0 : g ∈ Γ₀ := by
      refine ⟨hgΓ, ?_⟩
      rw [g_iso_fst_const_on_layer g 0 vpBase u, hguv]
    refine ⟨proj g, ⟨g, hg0, rfl⟩, ?_⟩
    exact congrArg Prod.snd hguv
  have hH₀_ne10 : Fintype.card H₀ ≠ 10 := fun hcard =>
    petersen_no_regular_subgroup H₀ hH₀_aut hH₀_trans hcard
  have hH₀_dvd10 : 10 ∣ Fintype.card H₀ := by
    have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H₀ vpBase
    have horb : MulAction.orbit H₀ vpBase = Set.univ := by
      ext v
      simp only [MulAction.mem_orbit_iff, Set.mem_univ, iff_true]
      obtain ⟨k, hk, hkv⟩ := hH₀_trans vpBase v
      exact ⟨⟨k, hk⟩, hkv⟩
    have hcard_orb : Fintype.card (MulAction.orbit H₀ vpBase) = 10 := by
      have hc : Fintype.card (MulAction.orbit H₀ vpBase) = Fintype.card VP := by
        refine Fintype.card_congr ?_
        exact
          { toFun := fun x => x.1
            invFun := fun v => ⟨v, by rw [horb]; trivial⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hc, vp_card]
    rw [hcard_orb] at hmul
    exact ⟨_, hmul.symm⟩
  have hH₀_ge20 : 20 ≤ Fintype.card H₀ := by
    have hpos : 0 < Fintype.card H₀ := Fintype.card_pos
    obtain ⟨m, hm⟩ := hH₀_dvd10
    have hm_ne0 : m ≠ 0 := fun h => by simp [h] at hm
    have hm_ne1 : m ≠ 1 := fun h => by simp [h] at hm; exact hH₀_ne10 hm
    omega
  -- Show 2 * card H₀_plus ≥ card H₀
  have hH₀_plus_ge10 : 10 ≤ Fintype.card H₀_plus := by
    by_cases hfull : ∀ k ∈ H₀, k ∈ H₀_plus
    · have hle : Fintype.card H₀ ≤ Fintype.card H₀_plus :=
        Fintype.card_le_of_injective (fun x : H₀ => (⟨x.1, hfull x.1 x.2⟩ : H₀_plus))
          fun _ _ h => by simpa using Subtype.ext (congrArg (Subtype.val : H₀_plus → Equiv.Perm VP) h)
      omega
    · push Not at hfull
      obtain ⟨k₀, hk₀, hk₀_not⟩ := hfull
      have hcov : ∀ k : H₀, k.1 ∈ H₀_plus ∨ (k₀⁻¹ * k.1) ∈ H₀_plus := by
        rintro ⟨k, g, hg0, rfl⟩
        by_cases hdir : gDir g = 1
        · exact Or.inl ⟨g, ⟨hg0, hdir⟩, rfl⟩
        · have hg_neg : gDir g = -1 := (gDir_abs_eq_one g).resolve_left hdir
          obtain ⟨g₀, hg₀, rfl⟩ := hk₀
          have hg₀_neg : gDir g₀ = -1 := by
            rcases gDir_abs_eq_one g₀ with h1 | h1
            · exact absurd ⟨g₀, ⟨hg₀, h1⟩, rfl⟩ hk₀_not
            · exact h1
          right
          refine ⟨g₀⁻¹ * g, ⟨Γ₀.mul_mem (Γ₀.inv_mem hg₀) hg0, ?_⟩, ?_⟩
          · rw [gDir_mul, gDir_inv, hg₀_neg, hg_neg]
            norm_num
          · rw [map_mul, map_inv]
      let f : H₀ → Bool × H₀_plus := fun k =>
        if hk : k.1 ∈ H₀_plus then (true, ⟨k.1, hk⟩)
        else (false, ⟨k₀⁻¹ * k.1, (hcov k).resolve_left hk⟩)
      have hfinj : Function.Injective f := by
        intro x y hxy
        dsimp [f] at hxy
        by_cases hx : x.1 ∈ H₀_plus <;> by_cases hy : y.1 ∈ H₀_plus
        · simp only [hx, hy, ↓reduceDIte, Prod.mk.injEq, true_and, Subtype.mk.injEq] at hxy
          exact Subtype.ext hxy
        · simp [hx, hy] at hxy
        · simp [hx, hy] at hxy
        · simp only [hx, hy, ↓reduceDIte, Prod.mk.injEq, true_and, Subtype.mk.injEq] at hxy
          exact Subtype.ext (mul_left_cancel hxy)
      have hcard_le := Fintype.card_le_of_injective f hfinj
      rw [Fintype.card_prod, Fintype.card_bool] at hcard_le
      omega
  -- Now find nonidentity element τ ∈ H₀_plus fixing some vertex u₀ : VP
  obtain ⟨τ, hτ_mem, hτ_ne1, u₀, hτ_fix⟩ :
      ∃ τ ∈ H₀_plus, τ ≠ 1 ∧ ∃ u₀ : VP, τ u₀ = u₀ := by
    by_cases htrans : ∀ u v : VP, ∃ τ ∈ H₀_plus, τ u = v
    · have haut : ∀ k ∈ H₀_plus, ∀ u v : VP, P.Adj (k u) (k v) ↔ P.Adj u v :=
        fun k hk => hH₀_aut k (Subgroup.map_mono (show Γ₀_plus ≤ Γ₀ from fun g hg => hg.1) hk)
      have hne10 : Fintype.card H₀_plus ≠ 10 :=
        fun h => petersen_no_regular_subgroup H₀_plus haut htrans h
      have hgt10 : Fintype.card VP < Fintype.card H₀_plus := by
        rw [vp_card]
        omega
      obtain ⟨k₁, k₂, hkne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun k : H₀_plus => k.1 vpBase) hgt10
      refine ⟨k₂.1⁻¹ * k₁.1, H₀_plus.mul_mem (H₀_plus.inv_mem k₂.2) k₁.2, ?_, vpBase, ?_⟩
      · intro h1
        apply hkne
        exact Subtype.ext (eq_of_inv_mul_eq_one h1).symm
      · change (k₂.1)⁻¹ (k₁.1 vpBase) = vpBase
        rw [heq]
        simp
    · push Not at htrans
      obtain ⟨u₀, v₀, hno⟩ := htrans
      let orb := (Finset.univ : Finset H₀_plus).image (fun k : H₀_plus => k.1 u₀)
      have hv₀_not : v₀ ∉ orb := by
        intro hmem
        simp only [orb, Finset.mem_image, Finset.mem_univ, true_and] at hmem
        obtain ⟨⟨k, hk⟩, hku⟩ := hmem
        exact hno k hk hku
      have horb_lt : orb.card < Fintype.card VP := by
        rw [← Fintype.card_coe orb]
        have hss : orb ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun heq => hv₀_not (heq ▸ Finset.mem_univ _))
        simpa [Finset.card_univ] using Finset.card_lt_card hss
      have hlt : Fintype.card orb < Fintype.card H₀_plus := by
        rw [Fintype.card_coe orb]
        rw [vp_card] at horb_lt
        omega
      obtain ⟨k₁, k₂, hkne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun k : H₀_plus => (⟨k.1 u₀, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩ : orb)) hlt
      have heq' : k₁.1 u₀ = k₂.1 u₀ := congrArg Subtype.val heq
      refine ⟨k₂.1⁻¹ * k₁.1, H₀_plus.mul_mem (H₀_plus.inv_mem k₂.2) k₁.2, ?_, u₀, ?_⟩
      · intro h1
        apply hkne
        exact Subtype.ext (eq_of_inv_mul_eq_one h1).symm
      · change (k₂.1)⁻¹ (k₁.1 u₀) = u₀
        rw [heq']
        simp
  obtain ⟨g, ⟨⟨hgΓ, hg0⟩, hgdir⟩, hgproj⟩ := hτ_mem
  refine ⟨g, { x : V | ∃ k : ℤ, x = (3 * k, u₀) }, hgΓ, ?_, separated_three_Z u₀,
    maximal_separated_three_Z u₀, ?_⟩
  · intro hg1
    apply hτ_ne1
    rw [← hgproj, hg1, map_one]
  · rintro z ⟨k, rfl⟩
    rw [g_iso_formula g (3 * k, u₀), hg0, hgdir]
    apply Prod.ext
    · simp
    · change (proj g) u₀ = u₀
      rw [hgproj]
      exact hτ_fix

end MO511411Proof

theorem OMA.solution : type_of% @OMA.S_mo_511411.main :=
  MO511411Proof.main_proof
