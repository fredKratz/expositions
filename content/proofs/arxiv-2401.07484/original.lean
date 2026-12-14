import OMAStatements.S_arxiv_2401_07484

open OMA.S_arxiv_2401_07484

namespace OMA.P_arxiv_2401_07484

/-!
## Disproof of Conjecture 2 of Gurvich–Krnc–Vyalyi (arXiv:2401.07484)

We refute `OMA.S_arxiv_2401_07484.main` at `ℓ = 1` using the 8-vertex caterpillar amoeba
`A0 = (C(0, 1, 0, 1, 0, 0), {4, 5})`:
* Spine `0 - 1 - 2 - 3 - 4 - 5`, pendant leaves `6` at `1` and `7` at `3`.
* Root multiplicities `m(4) = 1`, `m(5) = 1`, and `m(v) = 0` otherwise.

We prove:
1. `IsMortal 1 A0`: every strict `1`-growth step from a subtree of the 11-vertex confining tree
   `G2` (obtained from `A0` by adding leaves `8` at `4`, `9` at `5`, and `10` at `8`) stays a
   subtree of `G2`. Hence any strict `1`-growth sequence starting in `A0` has vertex counts
   strictly increasing and bounded by `11`, so no infinite sequence exists.
2. `¬ IsMortalAllTrees 1 A0`: starting from the 9-vertex caterpillar `T0 = C(0, 1, 1, 1, 0, 0)`,
   the family `Tk k = C(0, 1^{k+3}, 0, 0)` on `2k + 9` vertices forms an infinite strict `1`-growth
   sequence.
-/

/-! ### Part 0: General parent-tree and tree-embedding helpers -/

private def parentGraph {n : ℕ} (par : Fin n → Fin n)
    (hpar : ∀ i : Fin n, i.val ≠ 0 → (par i).val < i.val) : SimpleGraph (Fin n) where
  Adj u v := (u.val ≠ 0 ∧ par u = v) ∨ (v.val ≠ 0 ∧ par v = u)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨hu, hp⟩ | ⟨hu, hp⟩
    · have := hpar u hu; omega
    · have := hpar u hu; omega⟩

private lemma parentGraph_reachable_zero {n : ℕ} (hn : 0 < n) (par : Fin n → Fin n)
    (hpar : ∀ i : Fin n, i.val ≠ 0 → (par i).val < i.val) :
    ∀ i : Fin n, (parentGraph par hpar).Reachable i ⟨0, hn⟩ := by
  intro i
  obtain ⟨v, hv⟩ := i
  induction v using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst hk; exact SimpleGraph.Reachable.refl _
    · have hlt : (par ⟨k, hv⟩).val < k := hpar ⟨k, hv⟩ hk
      have hadj : (parentGraph par hpar).Adj ⟨k, hv⟩ (par ⟨k, hv⟩) := Or.inl ⟨hk, rfl⟩
      exact hadj.reachable.trans (ih (par ⟨k, hv⟩).val hlt (par ⟨k, hv⟩).isLt)

private lemma parentGraph_isTree {n : ℕ} (hn : 0 < n) (par : Fin n → Fin n)
    (hpar : ∀ i : Fin n, i.val ≠ 0 → (par i).val < i.val) :
    (parentGraph par hpar).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine SimpleGraph.Connected.mk fun u v =>
      (parentGraph_reachable_zero hn par hpar u).trans
        (parentGraph_reachable_zero hn par hpar v).symm
  · let eMap : {i : Fin n // i.val ≠ 0} → (parentGraph par hpar).edgeSet :=
      fun i => ⟨s(i.1, par i.1), Or.inl ⟨i.2, rfl⟩⟩
    have hbij : Function.Bijective eMap := by
      refine ⟨?_, ?_⟩
      · intro a b hab
        have hsym : s(a.1, par a.1) = s(b.1, par b.1) := congrArg Subtype.val hab
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Subtype.ext h1
        · have ha := hpar a.1 a.2
          have hb := hpar b.1 b.2
          have h1v : a.1.val = (par b.1).val := congrArg Fin.val h1
          have h2v : (par a.1).val = b.1.val := congrArg Fin.val h2
          omega
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          rcases he with ⟨hu, hp⟩ | ⟨hv, hp⟩
          · refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
            simp [eMap, hp]
          · refine ⟨⟨v, hv⟩, Subtype.ext ?_⟩
            simp [eMap, hp, Sym2.eq_swap]
    have hcard : Nat.card (parentGraph par hpar).edgeSet = Nat.card {i : Fin n // i.val ≠ 0} :=
      (Nat.card_congr (Equiv.ofBijective eMap hbij)).symm
    rw [hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hsub : Fintype.card {i : Fin n // i.val ≠ 0} = n - 1 := by
      have h1 : Fintype.card {i : Fin n // i ≠ ⟨0, hn⟩} = n - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      rw [← h1]
      refine Fintype.card_congr ?_
      exact Equiv.subtypeEquivRight (fun i => by simp [Fin.ext_iff])
    rw [hsub]
    omega

private def sym2MapEmb {α β : Type*} (f : α ↪ β) : Sym2 α ↪ Sym2 β where
  toFun := Sym2.map f
  inj' := by
    intro e1 e2 heq
    induction e1 using Sym2.ind with
    | _ a b =>
      induction e2 using Sym2.ind with
      | _ c d =>
        rw [Sym2.map_pair_eq, Sym2.map_pair_eq, Sym2.eq_iff] at heq
        rw [Sym2.eq_iff]
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨f.injective h1, f.injective h2⟩
        · exact Or.inr ⟨f.injective h1, f.injective h2⟩

private lemma subgraphEmb_adj_iff {T1 T2 : FinTree} {ι : Fin T1.n ↪ Fin T2.n}
    (hι : IsSubgraphEmb T1.G T2.G ι) (u v : Fin T1.n) :
    T2.G.Adj (ι u) (ι v) ↔ T1.G.Adj u v := by
  constructor
  · intro hadj
    by_contra hnot
    obtain ⟨p, hp⟩ := T1.isTree.connected.exists_isPath u v
    let hom : T1.G →g T2.G := ⟨ι, fun h => hι _ _ h⟩
    let p' : T2.G.Walk (ι u) (ι v) := p.map hom
    have hp' : p'.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      exact hp.support_nodup.map ι.injective
    let e : T2.G.Walk (ι u) (ι v) := SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
    have he : e.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by
      simp [hadj.ne])
    have huniq := T2.isTree.existsUnique_path (ι u) (ι v)
    have heq : p' = e := huniq.unique hp' he
    have hlen : p.length = 1 := by
      have : p'.length = e.length := congrArg SimpleGraph.Walk.length heq
      simpa [p', e] using this
    cases p with
    | nil => simp at hlen
    | cons h1 rest =>
      cases rest with
      | nil => exact hnot h1
      | cons _ _ => simp at hlen
  · exact hι u v

private lemma finTree_pos (T : FinTree) : 0 < T.n := by
  have : Nonempty (Fin T.n) := T.isTree.connected.nonempty
  exact Fin.pos (Classical.arbitrary (Fin T.n))

private lemma finTree_card_edgeFinset (T : FinTree) [DecidableRel T.G.Adj] :
    T.G.edgeFinset.card + 1 = T.n := by
  simpa [Fintype.card_fin] using T.isTree.card_edgeFinset

/-! ### Part 1: The 8-vertex amoeba `A0` and 11-vertex confining tree `G2` -/

private def parA0 : Fin 8 → Fin 8
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨2, _⟩ => ⟨1, by omega⟩
  | ⟨3, _⟩ => ⟨2, by omega⟩
  | ⟨4, _⟩ => ⟨3, by omega⟩
  | ⟨5, _⟩ => ⟨4, by omega⟩
  | ⟨6, _⟩ => ⟨1, by omega⟩
  | ⟨7, _⟩ => ⟨3, by omega⟩

private lemma hparA0 : ∀ i : Fin 8, i.val ≠ 0 → (parA0 i).val < i.val := by
  intro i hi; fin_cases i <;> simp_all [parA0]

private def H0 : SimpleGraph (Fin 8) := parentGraph parA0 hparA0

private instance : DecidableRel H0.Adj := fun u v => by
  unfold H0 parentGraph; infer_instance

private def m0 (u : Fin 8) : ℕ :=
  if u = 4 ∨ u = 5 then 1 else 0

private def A0 : Amoeba where
  n := 8
  H := H0
  isTree := parentGraph_isTree (by omega) parA0 hparA0
  m := m0

private def parG2 : Fin 11 → Fin 11
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨2, _⟩ => ⟨1, by omega⟩
  | ⟨3, _⟩ => ⟨2, by omega⟩
  | ⟨4, _⟩ => ⟨3, by omega⟩
  | ⟨5, _⟩ => ⟨4, by omega⟩
  | ⟨6, _⟩ => ⟨1, by omega⟩
  | ⟨7, _⟩ => ⟨3, by omega⟩
  | ⟨8, _⟩ => ⟨4, by omega⟩
  | ⟨9, _⟩ => ⟨5, by omega⟩
  | ⟨10, _⟩ => ⟨8, by omega⟩

private lemma hparG2 : ∀ i : Fin 11, i.val ≠ 0 → (parG2 i).val < i.val := by
  intro i hi; fin_cases i <;> simp_all [parG2]

private def G2graph : SimpleGraph (Fin 11) := parentGraph parG2 hparG2

private instance : DecidableRel G2graph.Adj := fun u v => by
  unfold G2graph parentGraph; infer_instance

private def G2 : FinTree where
  n := 11
  G := G2graph
  isTree := parentGraph_isTree (by omega) parG2 hparG2

private lemma A0_embeds_G2 :
    ∃ ι : Fin A0.n ↪ Fin G2.n, IsSubgraphEmb A0.H G2.G ι := by
  refine ⟨Fin.castLEEmb (by decide : 8 ≤ 11), ?_⟩
  change ∀ u v : Fin 8, H0.Adj u v → G2graph.Adj ((Fin.castLEEmb (by decide : 8 ≤ 11)) u)
    ((Fin.castLEEmb (by decide : 8 ≤ 11)) v)
  decide

private lemma G2_deg3_mem {v a b c : Fin 11}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : G2graph.Adj v a) (h2 : G2graph.Adj v b) (h3 : G2graph.Adj v c) :
    v = 1 ∨ v = 3 ∨ v = 4 := by
  revert v a b c hab hac hbc h1 h2 h3
  decide

private lemma G2_common_nbr_deg3 {v1 v2 v3 : Fin 11}
    (hv1 : v1 = 1 ∨ v1 = 3 ∨ v1 = 4) (hv3 : v3 = 1 ∨ v3 = 3 ∨ v3 = 4)
    (hne : v1 ≠ v3) (h12 : G2graph.Adj v1 v2) (h23 : G2graph.Adj v2 v3) :
    (v1 = 1 ∧ v2 = 2 ∧ v3 = 3) ∨ (v1 = 3 ∧ v2 = 2 ∧ v3 = 1) := by
  revert v1 v2 v3 hv1 hv3 hne h12 h23
  decide

private lemma G2_copy_structure {f : Fin 8 ↪ Fin 11} (hf : IsSubgraphEmb H0 G2graph f) :
    f 1 = 1 ∧ f 2 = 2 ∧ f 3 = 3 ∧ f 4 = 4 ∧ (f 5 = 5 ∨ f 5 = 8) ∧
    (f 0 = 0 ∨ f 0 = 6) ∧ (f 6 = 0 ∨ f 6 = 6) ∧ f 7 = 7 := by
  have h1deg : f 1 = 1 ∨ f 1 = 3 ∨ f 1 = 4 :=
    G2_deg3_mem (f.injective.ne (by decide : (0 : Fin 8) ≠ 2))
      (f.injective.ne (by decide : (0 : Fin 8) ≠ 6))
      (f.injective.ne (by decide : (2 : Fin 8) ≠ 6))
      (hf 1 0 (by decide)) (hf 1 2 (by decide)) (hf 1 6 (by decide))
  have h3deg : f 3 = 1 ∨ f 3 = 3 ∨ f 3 = 4 :=
    G2_deg3_mem (f.injective.ne (by decide : (2 : Fin 8) ≠ 4))
      (f.injective.ne (by decide : (2 : Fin 8) ≠ 7))
      (f.injective.ne (by decide : (4 : Fin 8) ≠ 7))
      (hf 3 2 (by decide)) (hf 3 4 (by decide)) (hf 3 7 (by decide))
  have h123 := G2_common_nbr_deg3 h1deg h3deg (f.injective.ne (by decide : (1 : Fin 8) ≠ 3))
    (hf 1 2 (by decide)) (hf 2 3 (by decide))
  have h123' : f 1 = 1 ∧ f 2 = 2 ∧ f 3 = 3 := by
    rcases h123 with h | ⟨hf1, hf2, hf3⟩
    · exact h
    · exfalso
      have h34 : G2graph.Adj 1 (f 4) := hf3 ▸ hf 3 4 (by decide)
      have h45 : G2graph.Adj (f 4) (f 5) := hf 4 5 (by decide)
      have h4ne2 : f 4 ≠ 2 := hf2 ▸ f.injective.ne (by decide : (4 : Fin 8) ≠ 2)
      have h5ne1 : f 5 ≠ 1 := hf3 ▸ f.injective.ne (by decide : (5 : Fin 8) ≠ 3)
      have : ∀ x y : Fin 11, G2graph.Adj 1 x → x ≠ 2 → G2graph.Adj x y → y ≠ 1 → False := by
        decide
      exact this (f 4) (f 5) h34 h4ne2 h45 h5ne1
  rcases h123' with ⟨hf1, hf2, hf3⟩
  have hf4 : f 4 = 4 := by
    have h34 : G2graph.Adj 3 (f 4) := hf3 ▸ hf 3 4 (by decide)
    have h45 : G2graph.Adj (f 4) (f 5) := hf 4 5 (by decide)
    have h4ne2 : f 4 ≠ 2 := hf2 ▸ f.injective.ne (by decide : (4 : Fin 8) ≠ 2)
    have h5ne3 : f 5 ≠ 3 := hf3 ▸ f.injective.ne (by decide : (5 : Fin 8) ≠ 3)
    have : ∀ x y : Fin 11, G2graph.Adj 3 x → x ≠ 2 → G2graph.Adj x y → y ≠ 3 → x = 4 := by
      decide
    exact this (f 4) (f 5) h34 h4ne2 h45 h5ne3
  have hf5 : f 5 = 5 ∨ f 5 = 8 := by
    have h45 : G2graph.Adj 4 (f 5) := hf4 ▸ hf 4 5 (by decide)
    have h5ne3 : f 5 ≠ 3 := hf3 ▸ f.injective.ne (by decide : (5 : Fin 8) ≠ 3)
    have : ∀ y : Fin 11, G2graph.Adj 4 y → y ≠ 3 → y = 5 ∨ y = 8 := by decide
    exact this (f 5) h45 h5ne3
  have hf0 : f 0 = 0 ∨ f 0 = 6 := by
    have h10 : G2graph.Adj 1 (f 0) := hf1 ▸ hf 1 0 (by decide)
    have h0ne2 : f 0 ≠ 2 := hf2 ▸ f.injective.ne (by decide : (0 : Fin 8) ≠ 2)
    have : ∀ y : Fin 11, G2graph.Adj 1 y → y ≠ 2 → y = 0 ∨ y = 6 := by decide
    exact this (f 0) h10 h0ne2
  have hf6 : f 6 = 0 ∨ f 6 = 6 := by
    have h16 : G2graph.Adj 1 (f 6) := hf1 ▸ hf 1 6 (by decide)
    have h6ne2 : f 6 ≠ 2 := hf2 ▸ f.injective.ne (by decide : (6 : Fin 8) ≠ 2)
    have : ∀ y : Fin 11, G2graph.Adj 1 y → y ≠ 2 → y = 0 ∨ y = 6 := by decide
    exact this (f 6) h16 h6ne2
  have hf7 : f 7 = 7 := by
    have h37 : G2graph.Adj 3 (f 7) := hf3 ▸ hf 3 7 (by decide)
    have h7ne2 : f 7 ≠ 2 := hf2 ▸ f.injective.ne (by decide : (7 : Fin 8) ≠ 2)
    have h7ne4 : f 7 ≠ 4 := hf4 ▸ f.injective.ne (by decide : (7 : Fin 8) ≠ 4)
    have : ∀ y : Fin 11, G2graph.Adj 3 y → y ≠ 2 → y ≠ 4 → y = 7 := by decide
    exact this (f 7) h37 h7ne2 h7ne4
  exact ⟨hf1, hf2, hf3, hf4, hf5, hf0, hf6, hf7⟩

/-- In `G2`, every copy `f` of `A0` has two distinct extension neighbors `w4` (for `f 4`) and
`w5` (for `f 5`) outside `range f`. -/
private lemma G2_has_ext_vertices {f : Fin 8 ↪ Fin 11} (hf : IsSubgraphEmb H0 G2graph f) :
    ∃ w4 w5 : Fin 11,
      G2graph.Adj (f 4) w4 ∧ G2graph.Adj (f 5) w5 ∧
      w4 ≠ w5 ∧ (∀ u : Fin 8, w4 ≠ f u) ∧ (∀ u : Fin 8, w5 ≠ f u) := by
  obtain ⟨hf1, hf2, hf3, hf4, hf5, hf0, hf6, hf7⟩ := G2_copy_structure hf
  rcases hf5 with hf5 | hf5
  · refine ⟨8, 9, ?_, ?_, by decide, ?_, ?_⟩
    · rw [hf4]; decide
    · rw [hf5]; decide
    · intro u; fin_cases u <;> simp_all <;> omega
    · intro u; fin_cases u <;> simp_all <;> omega
  · refine ⟨5, 10, ?_, ?_, by decide, ?_, ?_⟩
    · rw [hf4]; decide
    · rw [hf5]; decide
    · intro u; fin_cases u <;> simp_all <;> omega
    · intro u; fin_cases u <;> simp_all <;> omega

/-- Build a `HasExtension 1 A0 T f` from two distinct neighbors `w4, w5` of `f 4, f 5` outside
`range f`. -/
private lemma hasExtension_A0_of_pair {T : FinTree} {f : Fin 8 ↪ Fin T.n}
    (hf : IsSubgraphEmb H0 T.G f) {w4 w5 : Fin T.n}
    (h4 : T.G.Adj (f 4) w4) (h5 : T.G.Adj (f 5) w5) (hne : w4 ≠ w5)
    (hd4 : ∀ u : Fin 8, w4 ≠ f u) (hd5 : ∀ u : Fin 8, w5 ≠ f u) :
    HasExtension 1 A0 T f := by
  refine ⟨hf, ?_⟩
  let p : (u : Fin 8) → Fin (m0 u) → Fin 2 → Fin T.n := fun u _ s =>
    if s.val = 0 then f u else if u.val = 4 then w4 else w5
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro u j; dsimp only [p]; rfl
  · intro u j t
    fin_cases t
    fin_cases u
    all_goals
      try (exfalso; exact Fin.elim0 (j.cast (by decide)))
    · exact h4
    · exact h5
  · intro u j t w
    fin_cases t
    fin_cases u
    all_goals
      try (exfalso; exact Fin.elim0 (j.cast (by decide)))
    · exact hd4 w
    · exact hd5 w
  · rintro ⟨u1, j1, t1⟩ ⟨u2, j2, t2⟩ heq
    fin_cases t1; fin_cases t2
    fin_cases u1 <;> fin_cases u2
    all_goals
      try (exfalso; exact Fin.elim0 (j1.cast (by decide)))
      try (exfalso; exact Fin.elim0 (j2.cast (by decide)))
    · have hj : j1 = j2 := Fin.ext (by
        have h1 := j1.isLt; have h2 := j2.isLt; simp [A0, m0] at h1 h2; omega)
      subst hj; rfl
    · exfalso; exact hne heq
    · exfalso; exact hne.symm heq
    · have hj : j1 = j2 := Fin.ext (by
        have h1 := j1.isLt; have h2 := j2.isLt; simp [A0, m0] at h1 h2; omega)
      subst hj; rfl

/-- Extract the two distinct extension vertices `w4, w5` from `HasExtension 1 A0 T f`. -/
private lemma pair_of_hasExtension_A0 {T : FinTree} {f : Fin 8 ↪ Fin T.n}
    (h : HasExtension 1 A0 T f) :
    ∃ w4 w5 : Fin T.n,
      T.G.Adj (f 4) w4 ∧ T.G.Adj (f 5) w5 ∧
      w4 ≠ w5 ∧ (∀ u : Fin 8, w4 ≠ f u) ∧ (∀ u : Fin 8, w5 ≠ f u) := by
  rcases h with ⟨_, p, hp0, hadj, hdisj, hinj⟩
  let u4 : Fin A0.n := (4 : Fin 8)
  let u5 : Fin A0.n := (5 : Fin 8)
  let j4 : Fin (A0.m u4) := ⟨0, by decide⟩
  let j5 : Fin (A0.m u5) := ⟨0, by decide⟩
  let t0 : Fin 1 := ⟨0, by decide⟩
  refine ⟨p u4 j4 t0.succ, p u5 j5 t0.succ, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : p u4 j4 t0.castSucc = f 4 := hp0 u4 j4
    rw [← h0]; exact hadj u4 j4 t0
  · have h0 : p u5 j5 t0.castSucc = f 5 := hp0 u5 j5
    rw [← h0]; exact hadj u5 j5 t0
  · intro heq
    have h1 := congrArg Sigma.fst (hinj (a₁ := ⟨u4, j4, t0⟩) (a₂ := ⟨u5, j5, t0⟩) heq)
    exact (by decide : (4 : Fin 8) ≠ 5) h1
  · intro w; exact hdisj u4 j4 t0 w
  · intro w; exact hdisj u5 j5 t0 w

/-- Attach one leaf to vertex `r` of a tree `T`, producing a tree of size `T.n + 1`. -/
private def attachOneLeaf (T : FinTree) (r : Fin T.n) : FinTree := by
  let G' : SimpleGraph (Fin (T.n + 1)) :=
    { Adj := fun x y =>
        (∃ a b : Fin T.n, x = a.castSucc ∧ y = b.castSucc ∧ T.G.Adj a b) ∨
        (x = r.castSucc ∧ y = Fin.last T.n) ∨
        (x = Fin.last T.n ∧ y = r.castSucc)
      symm := ⟨fun x y h => by
        rcases h with ⟨a, b, rfl, rfl, hab⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨b, a, rfl, rfl, hab.symm⟩
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      loopless := ⟨fun x h => by
        rcases h with ⟨a, b, hx, hy, hab⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have : a = b := Fin.castSucc_injective _ (hx.symm.trans hy)
          subst this; exact hab.ne rfl
        · exact Fin.castSucc_ne_last r (hx.symm.trans hy)
        · exact Fin.castSucc_ne_last r (hy.symm.trans hx)⟩ }
  have htree : G'.IsTree := by
    classical
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨?_, ?_⟩
    · haveI : Nonempty (Fin (T.n + 1)) := ⟨r.castSucc⟩
      have hcast : ∀ a b : Fin T.n, G'.Reachable a.castSucc b.castSucc := by
        intro a b
        obtain ⟨w⟩ := T.isTree.connected a b
        exact (w.map ⟨Fin.castSucc, fun h => Or.inl ⟨_, _, rfl, rfl, h⟩⟩).reachable
      have hlast : G'.Reachable (Fin.last T.n) r.castSucc :=
        SimpleGraph.Adj.reachable (Or.inr (Or.inr ⟨rfl, rfl⟩))
      refine SimpleGraph.Connected.mk fun x y => ?_
      refine Fin.lastCases ?_ (fun a => ?_) x
      · refine Fin.lastCases (SimpleGraph.Reachable.refl _) (fun b => ?_) y
        exact hlast.trans (hcast r b)
      · refine Fin.lastCases ?_ (fun b => hcast a b) y
        exact (hcast a r).trans hlast.symm
    · haveI : DecidableRel T.G.Adj := Classical.decRel _
      haveI : DecidableRel G'.Adj := Classical.decRel _
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
      have hedge : G'.edgeFinset =
          insert s(r.castSucc, Fin.last T.n)
            (T.G.edgeFinset.map (sym2MapEmb Fin.castSuccEmb)) := by
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
            Finset.mem_map]
          constructor
          · intro h
            rcases h with ⟨a, b, rfl, rfl, hab⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr ⟨s(a, b), hab, rfl⟩
            · exact Or.inl rfl
            · exact Or.inl Sym2.eq_swap
          · intro h
            rcases h with h | ⟨e0, he0, heq⟩
            · rw [Sym2.eq_iff] at h
              rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · induction e0 using Sym2.ind with
              | _ a b =>
                change Sym2.map Fin.castSuccEmb s(a, b) = s(x, y) at heq
                rw [Sym2.map_pair_eq, Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inl ⟨a, b, rfl, rfl, he0⟩
                · exact Or.inl ⟨b, a, rfl, rfl, he0.symm⟩
      have hnotmem : s(r.castSucc, Fin.last T.n) ∉
          T.G.edgeFinset.map (sym2MapEmb Fin.castSuccEmb) := by
        simp only [Finset.mem_map, not_exists, not_and]
        intro e0 _ heq
        induction e0 using Sym2.ind with
        | _ a b =>
          change Sym2.map Fin.castSuccEmb s(a, b) = s(r.castSucc, Fin.last T.n) at heq
          rw [Sym2.map_pair_eq, Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨h, _⟩
          · exact Fin.castSucc_ne_last b h
          · exact Fin.castSucc_ne_last a h
      have hTcard := finTree_card_edgeFinset T
      have hcard' : Fintype.card G'.edgeSet = G'.edgeFinset.card :=
        (Set.toFinset_card G'.edgeSet).symm
      rw [hcard', hedge, Finset.card_insert_of_notMem hnotmem, Finset.card_map]
      omega
  exact ⟨T.n + 1, G', htree⟩

private lemma attachOneLeaf_emb (T : FinTree) (r : Fin T.n) :
    IsSubgraphEmb T.G (attachOneLeaf T r).G Fin.castSuccEmb := by
  intro u v h
  exact Or.inl ⟨u, v, rfl, rfl, h⟩

private lemma attachOneLeaf_adj_last (T : FinTree) (r : Fin T.n) :
    (attachOneLeaf T r).G.Adj r.castSucc (Fin.last T.n) :=
  Or.inr (Or.inl ⟨rfl, rfl⟩)

private def fin11ToG2 (x : Fin 11) : Fin G2.n := x

/-- For any subtree `T` of `G2`, any strict `1`-growth `T'` of `A0` in `T` also embeds into `G2`. -/
private lemma emb_one_leaf {T T' : FinTree} {ι : Fin T.n ↪ Fin G2.n} {j : Fin T.n ↪ Fin T'.n}
    {u : Fin T.n} {w : Fin T'.n} {g : Fin 11}
    (hι : IsSubgraphEmb T.G G2graph ι) (hj : IsSubgraphEmb T.G T'.G j)
    (hwu : ∀ v : Fin T.n, w ≠ j v) (hgu : ∀ v : Fin T.n, g ≠ ι v)
    (hcard : T'.n = T.n + 1) (hadj : T'.G.Adj (j u) w) (hG : G2graph.Adj (ι u) g) :
    ∃ ι' : Fin T'.n ↪ Fin G2.n, IsSubgraphEmb T'.G G2graph ι' := by
  classical
  have hcover : ∀ x : Fin T'.n, x = w ∨ ∃ v : Fin T.n, j v = x := by
    let S : Finset (Fin T'.n) := insert w (Finset.univ.image j)
    have hScard : S.card = T'.n := by
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ j.injective,
        Finset.card_univ, Fintype.card_fin, hcard]
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro v hv; exact hwu v hv.symm
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa [Fintype.card_fin] using hScard)
    intro x
    have hx : x ∈ S := hSuniv.symm ▸ Finset.mem_univ x
    simpa [S] using hx
  haveI : DecidableRel T.G.Adj := Classical.decRel _
  haveI : DecidableRel T'.G.Adj := Classical.decRel _
  have hedge : T'.G.edgeFinset = insert s(j u, w) (T.G.edgeFinset.map (sym2MapEmb j)) := by
    let E0 : Finset (Sym2 (Fin T'.n)) :=
      insert s(j u, w) (T.G.edgeFinset.map (sym2MapEmb j))
    have hsub : E0 ⊆ T'.G.edgeFinset := by
      intro e he
      simp only [E0, Finset.mem_insert, Finset.mem_map] at he
      rcases he with rfl | ⟨e0, he0, rfl⟩
      · exact SimpleGraph.mem_edgeFinset.mpr hadj
      · induction e0 using Sym2.ind with
        | _ a b => exact SimpleGraph.mem_edgeFinset.mpr (hj a b (SimpleGraph.mem_edgeFinset.mp he0))
    have hnotmem : s(j u, w) ∉ T.G.edgeFinset.map (sym2MapEmb j) := by
      simp only [Finset.mem_map, not_exists, not_and]
      intro e0 _ heq
      induction e0 using Sym2.ind with
      | _ a b =>
        change Sym2.map j s(a, b) = s(j u, w) at heq
        rw [Sym2.map_pair_eq, Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact hwu b h.symm
        · exact hwu a h.symm
    have hEcard : E0.card = T'.G.edgeFinset.card := by
      have hT := finTree_card_edgeFinset T
      have hT' := finTree_card_edgeFinset T'
      simp only [E0, Finset.card_insert_of_notMem hnotmem, Finset.card_map]
      omega
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  let φ : Fin T'.n → Fin G2.n := fun x =>
    if h : ∃ v : Fin T.n, j v = x then ι (Classical.choose h) else fin11ToG2 g
  have hφ_j : ∀ v : Fin T.n, φ (j v) = ι v := by
    intro v
    have hex : ∃ u : Fin T.n, j u = j v := ⟨v, rfl⟩
    dsimp only [φ]
    rw [dif_pos hex]
    exact congrArg ι (j.injective (Classical.choose_spec hex))
  have hφ_w : φ w = fin11ToG2 g := by
    have hno : ¬ ∃ v : Fin T.n, j v = w := by rintro ⟨v, hv⟩; exact hwu v hv.symm
    dsimp only [φ]
    rw [dif_neg hno]
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    rcases hcover x with rfl | ⟨vx, rfl⟩ <;> rcases hcover y with rfl | ⟨vy, rfl⟩
    · rfl
    · exfalso; rw [hφ_w, hφ_j] at hxy; exact hgu vy hxy
    · exfalso; rw [hφ_j, hφ_w] at hxy; exact hgu vx hxy.symm
    · rw [hφ_j, hφ_j] at hxy; exact congrArg j (ι.injective hxy)
  refine ⟨⟨φ, hφ_inj⟩, ?_⟩
  intro x y hxy
  change G2graph.Adj (φ x) (φ y)
  have hmem : s(x, y) ∈ T'.G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
  rw [hedge, Finset.mem_insert, Finset.mem_map] at hmem
  rcases hmem with h | ⟨e0, he0, heq⟩
  · rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hφ_j, hφ_w]; exact hG
    · rw [hφ_j, hφ_w]; exact hG.symm
  · induction e0 using Sym2.ind with
    | _ a b =>
      change Sym2.map j s(a, b) = s(x, y) at heq
      rw [Sym2.map_pair_eq, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hφ_j, hφ_j]; exact hι a b (SimpleGraph.mem_edgeFinset.mp he0)
      · rw [hφ_j, hφ_j]; exact (hι a b (SimpleGraph.mem_edgeFinset.mp he0)).symm

private lemma growth_stays_in_G2 {T T' : FinTree}
    (hT : ∃ ι : Fin T.n ↪ Fin G2.n, IsSubgraphEmb T.G G2.G ι)
    (hstep : IsStrictGrowth 1 A0 T T') :
    ∃ ι' : Fin T'.n ↪ Fin G2.n, IsSubgraphEmb T'.G G2.G ι' := by
  classical
  rcases hT with ⟨ι, hι⟩
  rcases hstep with ⟨f0, hf0, ⟨j, hj, hjext⟩, hmin, hlt⟩
  let f : Fin 8 ↪ Fin T.n := f0
  have hf : IsSubgraphEmb H0 T.G f := hf0
  have hfι : IsSubgraphEmb H0 G2graph (f.trans ι) := fun u v h => hι _ _ (hf u v h)
  obtain ⟨g4, g5, hg4, hg5, hgne, hgd4, hgd5⟩ := G2_has_ext_vertices hfι
  obtain ⟨w4, w5, hw4, hw5, hwne, hwd4, hwd5⟩ := pair_of_hasExtension_A0 hjext
  -- Check whether `f 4` (resp. `f 5`) already has a neighbor in `T` outside `range f`.
  let has4 := ∃ v : Fin T.n, T.G.Adj (f 4) v ∧ ∀ u : Fin 8, v ≠ f u
  let has5 := ∃ v : Fin T.n, T.G.Adj (f 5) v ∧ ∀ u : Fin 8, v ≠ f u
  -- First show: if `¬ has4`, then `w4 ∉ range j` and `g4 ∉ range ι` (and similarly for 5).
  have hnot_in_j4 : ¬ has4 → ∀ v : Fin T.n, w4 ≠ j v := by
    intro hno v heq
    apply hno
    refine ⟨v, ?_, ?_⟩
    · rw [← subgraphEmb_adj_iff hj]
      rw [← heq]; exact hw4
    · intro u hv
      exact hwd4 u (heq.trans (congrArg j hv))
  have hnot_in_j5 : ¬ has5 → ∀ v : Fin T.n, w5 ≠ j v := by
    intro hno v heq
    apply hno
    refine ⟨v, ?_, ?_⟩
    · rw [← subgraphEmb_adj_iff hj]
      rw [← heq]; exact hw5
    · intro u hv
      exact hwd5 u (heq.trans (congrArg j hv))
  have hnot_in_ι4 : ¬ has4 → ∀ v : Fin T.n, g4 ≠ ι v := by
    intro hno v heq
    apply hno
    refine ⟨v, ?_, ?_⟩
    · rw [← subgraphEmb_adj_iff hι]
      rw [← heq]; exact hg4
    · intro u hv
      exact hgd4 u (heq.trans (congrArg ι hv))
  have hnot_in_ι5 : ¬ has5 → ∀ v : Fin T.n, g5 ≠ ι v := by
    intro hno v heq
    apply hno
    refine ⟨v, ?_, ?_⟩
    · rw [← subgraphEmb_adj_iff hι]
      rw [← heq]; exact hg5
    · intro u hv
      exact hgd5 u (heq.trans (congrArg ι hv))
  -- Case split on `has4` and `has5`!
  by_cases h4 : has4 <;> by_cases h5 : has5
  · -- Both `f 4` and `f 5` already have neighbors in `T \ range f`, so `T` already contains a
    -- 1-extension of `f`, contradicting `T.n < T'.n`!
    exfalso
    rcases h4 with ⟨v4, hv4a, hv4d⟩
    rcases h5 with ⟨v5, hv5a, hv5d⟩
    have hvne : v4 ≠ v5 := by
      intro heq; subst heq
      -- `f 4 - v4 - f 5 - f 4` would be a 3-cycle in the tree `T`!
      have h45 : T.G.Adj (f 4) (f 5) := hf 4 5 (by decide)
      let p1 : T.G.Walk (f 4) (f 5) := SimpleGraph.Walk.cons h45 .nil
      let p2 : T.G.Walk (f 4) (f 5) := SimpleGraph.Walk.cons hv4a (SimpleGraph.Walk.cons hv5a.symm .nil)
      have hp1 : p1.IsPath := SimpleGraph.Walk.IsPath.cons .nil (by simp [h45.ne])
      have hp2 : p2.IsPath := by
        refine SimpleGraph.Walk.IsPath.cons (SimpleGraph.Walk.IsPath.cons .nil (by simp [hv5a.ne.symm])) ?_
        simp [hv4a.ne, h45.ne]
      have huniq := T.isTree.existsUnique_path (f 4) (f 5)
      have heq' : p1 = p2 := huniq.unique hp1 hp2
      have := congrArg SimpleGraph.Walk.length heq'
      simp [p1, p2] at this
    have hextT : ContainsExtAt 1 A0 T T f :=
      ⟨Function.Embedding.refl _, fun _ _ h => h, hasExtension_A0_of_pair hf hv4a hv5a hvne hv4d hv5d⟩
    have := hmin T hextT
    omega
  · -- `has4` holds, `¬ has5`: minimal growth attaches 1 leaf to `f 5`, so `T'.n = T.n + 1`!
    rcases h4 with ⟨v4, hv4a, hv4d⟩
    let T1 := attachOneLeaf T (f 5)
    have hcont1 : ContainsExtAt 1 A0 T T1 f := by
      refine ⟨Fin.castSuccEmb, attachOneLeaf_emb T (f 5), ?_⟩
      refine hasExtension_A0_of_pair (fun u v h => attachOneLeaf_emb T (f 5) _ _ (hf u v h))
        (attachOneLeaf_emb T (f 5) _ _ hv4a)
        (attachOneLeaf_adj_last T (f 5))
        (Fin.castSucc_ne_last v4)
        (fun u h => hv4d u (Fin.castSucc_injective _ h))
        (fun u h => (Fin.castSucc_ne_last (f u)) h.symm)
    have hle : T'.n ≤ T.n + 1 := hmin T1 hcont1
    have hneq : T'.n = T.n + 1 := by omega
    have hw5_out : ∀ v : Fin T.n, w5 ≠ j v := hnot_in_j5 h5
    have hg5_out : ∀ v : Fin T.n, g5 ≠ ι v := hnot_in_ι5 h5
    exact emb_one_leaf hι hj hw5_out hg5_out hneq hw5 hg5
  · -- `¬ has4`, `has5` holds: symmetric to previous case, `T'.n = T.n + 1`!
    rcases h5 with ⟨v5, hv5a, hv5d⟩
    let T1 := attachOneLeaf T (f 4)
    have hcont1 : ContainsExtAt 1 A0 T T1 f := by
      refine ⟨Fin.castSuccEmb, attachOneLeaf_emb T (f 4), ?_⟩
      refine hasExtension_A0_of_pair (fun u v h => attachOneLeaf_emb T (f 4) _ _ (hf u v h))
        (attachOneLeaf_adj_last T (f 4))
        (attachOneLeaf_emb T (f 4) _ _ hv5a)
        (Fin.castSucc_ne_last v5).symm
        (fun u h => (Fin.castSucc_ne_last (f u)) h.symm)
        (fun u h => hv5d u (Fin.castSucc_injective _ h))
    have hle : T'.n ≤ T.n + 1 := hmin T1 hcont1
    have hneq : T'.n = T.n + 1 := by omega
    have hw4_out : ∀ v : Fin T.n, w4 ≠ j v := hnot_in_j4 h4
    have hg4_out : ∀ v : Fin T.n, g4 ≠ ι v := hnot_in_ι4 h4
    exact emb_one_leaf hι hj hw4_out hg4_out hneq hw4 hg4
  · -- Neither `has4` nor `has5`: minimal growth attaches 2 leaves, so `T'.n = T.n + 2`!
    let T1 := attachOneLeaf T (f 4)
    let T2 := attachOneLeaf T1 (f 5).castSucc
    let emb12 : Fin T.n ↪ Fin T2.n := Fin.castSuccEmb.trans Fin.castSuccEmb
    have hemb12 : IsSubgraphEmb T.G T2.G emb12 := fun u v h =>
      attachOneLeaf_emb T1 (f 5).castSucc _ _ (attachOneLeaf_emb T (f 4) _ _ h)
    have hcont2 : ContainsExtAt 1 A0 T T2 f := by
      refine ⟨emb12, hemb12, ?_⟩
      refine hasExtension_A0_of_pair (fun u v h => hemb12 _ _ (hf u v h))
        (attachOneLeaf_emb T1 (f 5).castSucc _ _ (attachOneLeaf_adj_last T (f 4)))
        (attachOneLeaf_adj_last T1 (f 5).castSucc)
        (Fin.castSucc_ne_last (Fin.last T.n))
        (fun u h => by
          have : (f u).castSucc = Fin.last T.n := Fin.castSucc_injective _ h.symm
          exact Fin.castSucc_ne_last (f u) this)
        (fun u h => (Fin.castSucc_ne_last (f u).castSucc) h.symm)
    have hle : T'.n ≤ T.n + 2 := hmin T2 hcont2
    have hw4_out : ∀ v : Fin T.n, w4 ≠ j v := hnot_in_j4 h4
    have hw5_out : ∀ v : Fin T.n, w5 ≠ j v := hnot_in_j5 h5
    have hg4_out : ∀ v : Fin T.n, g4 ≠ ι v := hnot_in_ι4 h4
    have hg5_out : ∀ v : Fin T.n, g5 ≠ ι v := hnot_in_ι5 h5
    let S : Finset (Fin T'.n) := insert w4 (insert w5 (Finset.univ.image j))
    have hScard : S.card = T.n + 2 := by
      have hw5nm : w5 ∉ Finset.univ.image j := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro v hv; exact hw5_out v hv.symm
      have hw4nm : w4 ∉ insert w5 (Finset.univ.image j) := by
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
        exact ⟨hwne, fun v hv => hw4_out v hv.symm⟩
      rw [Finset.card_insert_of_notMem hw4nm, Finset.card_insert_of_notMem hw5nm,
        Finset.card_image_of_injective _ j.injective, Finset.card_univ, Fintype.card_fin]
    have hge : T.n + 2 ≤ T'.n := by
      have := Finset.card_le_univ S
      simpa [hScard, Fintype.card_fin] using this
    have hneq : T'.n = T.n + 2 := by omega
    have hcover : ∀ x : Fin T'.n, x = w4 ∨ x = w5 ∨ ∃ v : Fin T.n, j v = x := by
      have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa [hScard, Fintype.card_fin] using hneq.symm)
      intro x
      have hx : x ∈ S := hSuniv.symm ▸ Finset.mem_univ x
      simpa [S] using hx
    haveI : DecidableRel T.G.Adj := Classical.decRel _
    haveI : DecidableRel T'.G.Adj := Classical.decRel _
    have hedge : T'.G.edgeFinset =
        insert s(j (f 4), w4) (insert s(j (f 5), w5) (T.G.edgeFinset.map (sym2MapEmb j))) := by
      let E0 : Finset (Sym2 (Fin T'.n)) :=
        insert s(j (f 4), w4) (insert s(j (f 5), w5) (T.G.edgeFinset.map (sym2MapEmb j)))
      have hsub : E0 ⊆ T'.G.edgeFinset := by
        intro e he
        simp only [E0, Finset.mem_insert, Finset.mem_map] at he
        rcases he with rfl | rfl | ⟨e0, he0, rfl⟩
        · exact SimpleGraph.mem_edgeFinset.mpr hw4
        · exact SimpleGraph.mem_edgeFinset.mpr hw5
        · induction e0 using Sym2.ind with
          | _ a b => exact SimpleGraph.mem_edgeFinset.mpr (hj a b (SimpleGraph.mem_edgeFinset.mp he0))
      have hnm5 : s(j (f 5), w5) ∉ T.G.edgeFinset.map (sym2MapEmb j) := by
        simp only [Finset.mem_map, not_exists, not_and]
        intro e0 _ heq
        induction e0 using Sym2.ind with
        | _ a b =>
          change Sym2.map j s(a, b) = s(j (f 5), w5) at heq
          rw [Sym2.map_pair_eq, Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨h, _⟩
          · exact hw5_out b h.symm
          · exact hw5_out a h.symm
      have hnm4 : s(j (f 4), w4) ∉ insert s(j (f 5), w5) (T.G.edgeFinset.map (sym2MapEmb j)) := by
        simp only [Finset.mem_insert, Finset.mem_map, not_or, not_exists, not_and]
        refine ⟨?_, ?_⟩
        · rw [Sym2.eq_iff]
          rintro (⟨_, h⟩ | ⟨h, _⟩)
          · exact hwne h
          · exact hw5_out (f 4) h.symm
        · intro e0 _ heq
          induction e0 using Sym2.ind with
          | _ a b =>
            change Sym2.map j s(a, b) = s(j (f 4), w4) at heq
            rw [Sym2.map_pair_eq, Sym2.eq_iff] at heq
            rcases heq with ⟨_, h⟩ | ⟨h, _⟩
            · exact hw4_out b h.symm
            · exact hw4_out a h.symm
      have hEcard : E0.card = T'.G.edgeFinset.card := by
        have hT := finTree_card_edgeFinset T
        have hT' := finTree_card_edgeFinset T'
        simp only [E0, Finset.card_insert_of_notMem hnm4, Finset.card_insert_of_notMem hnm5, Finset.card_map]
        omega
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    let φ : Fin T'.n → Fin G2.n := fun x =>
      if h : ∃ v : Fin T.n, j v = x then ι (Classical.choose h)
      else if x = w4 then fin11ToG2 g4 else fin11ToG2 g5
    have hφ_j : ∀ v : Fin T.n, φ (j v) = ι v := by
      intro v
      have hex : ∃ u : Fin T.n, j u = j v := ⟨v, rfl⟩
      dsimp only [φ]
      rw [dif_pos hex]
      exact congrArg ι (j.injective (Classical.choose_spec hex))
    have hφ_w4 : φ w4 = fin11ToG2 g4 := by
      have hno : ¬ ∃ v : Fin T.n, j v = w4 := by rintro ⟨v, hv⟩; exact hw4_out v hv.symm
      dsimp only [φ]
      rw [dif_neg hno, if_pos rfl]
    have hφ_w5 : φ w5 = fin11ToG2 g5 := by
      have hno : ¬ ∃ v : Fin T.n, j v = w5 := by rintro ⟨v, hv⟩; exact hw5_out v hv.symm
      dsimp only [φ]
      rw [dif_neg hno, if_neg hwne.symm]
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      rcases hcover x with rfl | rfl | ⟨vx, rfl⟩ <;> rcases hcover y with rfl | rfl | ⟨vy, rfl⟩
      · rfl
      · exfalso; rw [hφ_w4, hφ_w5] at hxy; exact hgne hxy
      · exfalso; rw [hφ_w4, hφ_j] at hxy; exact hg4_out vy hxy
      · exfalso; rw [hφ_w5, hφ_w4] at hxy; exact hgne hxy.symm
      · rfl
      · exfalso; rw [hφ_w5, hφ_j] at hxy; exact hg5_out vy hxy
      · exfalso; rw [hφ_j, hφ_w4] at hxy; exact hg4_out vx hxy.symm
      · exfalso; rw [hφ_j, hφ_w5] at hxy; exact hg5_out vx hxy.symm
      · rw [hφ_j, hφ_j] at hxy; exact congrArg j (ι.injective hxy)
    refine ⟨⟨φ, hφ_inj⟩, ?_⟩
    intro x y hxy
    change G2graph.Adj (φ x) (φ y)
    have hmem : s(x, y) ∈ T'.G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
    rw [hedge, Finset.mem_insert, Finset.mem_insert, Finset.mem_map] at hmem
    rcases hmem with h | h | ⟨e0, he0, heq⟩
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hφ_j, hφ_w4]; exact hg4
      · rw [hφ_j, hφ_w4]; exact hg4.symm
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hφ_j, hφ_w5]; exact hg5
      · rw [hφ_j, hφ_w5]; exact hg5.symm
    · induction e0 using Sym2.ind with
      | _ a b =>
        change Sym2.map j s(a, b) = s(x, y) at heq
        rw [Sym2.map_pair_eq, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hφ_j, hφ_j]; exact hι a b (SimpleGraph.mem_edgeFinset.mp he0)
        · rw [hφ_j, hφ_j]; exact (hι a b (SimpleGraph.mem_edgeFinset.mp he0)).symm

private lemma A0_isMortal : IsMortal 1 A0 := by
  rintro ⟨seq, h0, hstep⟩
  have hemb : ∀ i : ℕ, ∃ ι : Fin (seq i).n ↪ Fin G2.n, IsSubgraphEmb (seq i).G G2.G ι := by
    intro i
    induction i with
    | zero => rw [h0]; exact A0_embeds_G2
    | succ k ih => exact growth_stays_in_G2 ih (hstep k)
  have hgrow : ∀ i : ℕ, i ≤ (seq i).n := by
    intro i
    induction i with
    | zero => omega
    | succ k ih =>
      have hlt : (seq k).n < (seq (k + 1)).n := by
        rcases hstep k with ⟨_, _, _, _, hlt⟩; exact hlt
      omega
  obtain ⟨ι, _⟩ := hemb 12
  have hle : (seq 12).n ≤ 11 := by
    have h := Fintype.card_le_of_injective ι ι.injective
    rw [Fintype.card_fin, Fintype.card_fin] at h
    exact h
  have hge := hgrow 12
  omega

/-! ### Part 2: Infinite strict `1`-growth sequence starting in `T0 = C(0, 1, 1, 1, 0, 0)` -/

/-- Parent function for `Tk k` on `2k + 9` vertices:
* `0` is root (`x_0`), `1` has parent `0` (`x_1`),
* odd `2j + 1` (`j ≥ 1`, up to `2k + 7`) is spine vertex `x_{j+1}` with parent `2j - 1`,
* even `2j` (`2 ≤ 2j ≤ 2k + 6`) is pendant leaf `y_j` attached to `2j - 1`,
* `2k + 8` is the right endpoint `x_{k+5}` attached to `2k + 7`. -/
private def parTk (k : ℕ) (i : Fin (2 * k + 9)) : Fin (2 * k + 9) :=
  if h0 : i.val = 0 then ⟨0, by omega⟩
  else if h1 : i.val = 1 then ⟨0, by omega⟩
  else if hev : i.val % 2 = 0 then ⟨i.val - 1, by omega⟩
  else ⟨i.val - 2, by omega⟩

private lemma hparTk (k : ℕ) : ∀ i : Fin (2 * k + 9), i.val ≠ 0 → (parTk k i).val < i.val := by
  intro i hi
  unfold parTk
  split_ifs <;> simp only [Fin.val_mk] <;> omega

private def Tk (k : ℕ) : FinTree where
  n := 2 * k + 9
  G := parentGraph (parTk k) (hparTk k)
  isTree := parentGraph_isTree (by omega) (parTk k) (hparTk k)

/-- Embedding `Tk k ↪ Tk (k + 1)` sending `i < 2k + 8` to `i` and `2k + 8` to `2k + 9`. -/
private def embTk (k : ℕ) : Fin (2 * k + 9) ↪ Fin (2 * (k + 1) + 9) where
  toFun i := if h : i.val < 2 * k + 8 then ⟨i.val, by omega⟩ else ⟨2 * k + 9, by omega⟩
  inj' := by
    intro a b hab
    dsimp only at hab
    split_ifs at hab with ha hb hb
    · exact Fin.ext (by simpa using congrArg Fin.val hab)
    · exfalso; have hv := congrArg Fin.val hab; simp at hv; omega
    · exfalso; have hv := congrArg Fin.val hab; simp at hv; omega
    · exact Fin.ext (by omega)

private lemma embTk_val (k : ℕ) (i : Fin (2 * k + 9)) :
    (embTk k i).val = if i.val < 2 * k + 8 then i.val else 2 * k + 9 := by
  change (if h : i.val < 2 * k + 8 then (⟨i.val, by omega⟩ : Fin (2 * (k + 1) + 9))
    else ⟨2 * k + 9, by omega⟩).val = _
  split_ifs <;> rfl

private lemma parTk_val (k : ℕ) (i : Fin (2 * k + 9)) :
    (parTk k i).val =
      if i.val = 0 then 0
      else if i.val = 1 then 0
      else if i.val % 2 = 0 then i.val - 1
      else i.val - 2 := by
  unfold parTk
  split_ifs <;> rfl

private lemma embTk_isSubgraphEmb (k : ℕ) : IsSubgraphEmb (Tk k).G (Tk (k + 1)).G (embTk k) := by
  intro u v huv
  have hpar_pres : ∀ a : Fin (2 * k + 9), a.val ≠ 0 →
      (embTk k a).val ≠ 0 ∧ parTk (k + 1) (embTk k a) = embTk k (parTk k a) := by
    intro a ha
    refine ⟨?_, ?_⟩
    · rw [embTk_val]; split_ifs <;> omega
    · apply Fin.ext
      have halt : a.val < 2 * k + 9 := a.isLt
      have hplt : (parTk k a).val < a.val := hparTk k a ha
      by_cases h : a.val < 2 * k + 8
      · have hp : (parTk k a).val < 2 * k + 8 := by omega
        rw [embTk_val, if_pos hp, parTk_val, embTk_val, if_pos h, parTk_val]
      · have haeq : a.val = 2 * k + 8 := by omega
        rw [parTk_val, embTk_val, embTk_val, parTk_val, haeq]
        simp
  rcases huv with ⟨hu, hp⟩ | ⟨hv, hp⟩
  · left
    obtain ⟨h1, h2⟩ := hpar_pres u hu
    exact ⟨h1, h2.trans (congrArg (embTk k) hp)⟩
  · right
    obtain ⟨h1, h2⟩ := hpar_pres v hv
    exact ⟨h1, h2.trans (congrArg (embTk k) hp)⟩

/-- Copy `fk k : Fin 8 ↪ Fin (2k + 9)` of `A0` at the right end of `Tk k`. -/
private def fkFun (k : ℕ) : Fin 8 → Fin (2 * k + 9)
  | ⟨0, _⟩ => ⟨if k = 0 then 0 else 2 * k - 1, by split_ifs <;> omega⟩
  | ⟨1, _⟩ => ⟨2 * k + 1, by omega⟩
  | ⟨2, _⟩ => ⟨2 * k + 3, by omega⟩
  | ⟨3, _⟩ => ⟨2 * k + 5, by omega⟩
  | ⟨4, _⟩ => ⟨2 * k + 7, by omega⟩
  | ⟨5, _⟩ => ⟨2 * k + 8, by omega⟩
  | ⟨6, _⟩ => ⟨2 * k + 2, by omega⟩
  | ⟨7, _⟩ => ⟨2 * k + 6, by omega⟩

private def fk (k : ℕ) : Fin 8 ↪ Fin (2 * k + 9) where
  toFun := fkFun k
  inj' := by
    intro a b hab
    have hval : (fkFun k a).val = (fkFun k b).val := congrArg Fin.val hab
    fin_cases a <;> fin_cases b <;> (try rfl) <;>
      (simp [fkFun] at hval; try split_ifs at hval) <;> omega

private lemma fk_isSubgraphEmb (k : ℕ) : IsSubgraphEmb A0.H (Tk k).G (fk k) := by
  change ∀ u v : Fin 8, H0.Adj u v → (Tk k).G.Adj (fkFun k u) (fkFun k v)
  intro u v huv
  have h1 : ∀ a b : Fin (2 * k + 9), a.val ≠ 0 → (parTk k a).val = b.val → (Tk k).G.Adj a b := by
    intro a b ha hp; exact Or.inl ⟨ha, Fin.ext hp⟩
  have h2 : ∀ a b : Fin (2 * k + 9), b.val ≠ 0 → (parTk k b).val = a.val → (Tk k).G.Adj a b := by
    intro a b hb hp; exact Or.inr ⟨hb, Fin.ext hp⟩
  fin_cases u <;> fin_cases v
  all_goals
    try (exfalso; revert huv; decide)
  · -- (0, 1)
    apply h2; · simp [fkFun]
    rw [parTk_val]; simp [fkFun]
  · -- (1, 0)
    apply h1; · simp [fkFun]
    rw [parTk_val]; simp [fkFun]
  · -- (1, 2)
    apply h2; · simp [fkFun]
    rw [parTk_val]; simp [fkFun]
  · -- (1, 6)
    apply h2; · simp [fkFun]
    rw [parTk_val]; simp [fkFun]
  · -- (2, 1)
    apply h1; · simp [fkFun]
    rw [parTk_val]; simp [fkFun]
  · -- (2, 3)
    apply h2; · simp [fkFun]
    rw [parTk_val]; simp [fkFun]
  · -- (3, 2)
    apply h1; · simp [fkFun]
    rw [parTk_val]; simp [fkFun]
  · -- (3, 4)
    apply h2; · simp [fkFun]
    rw [parTk_val]; simp [fkFun]
  · -- (3, 7)
    apply h2; · simp [fkFun]
    rw [parTk_val]; simp [fkFun]
  · -- (4, 3)
    apply h1; · simp [fkFun]
    rw [parTk_val]; simp [fkFun]
  · -- (4, 5)
    apply h2; · simp [fkFun]
    rw [parTk_val]; simp [fkFun]
  · -- (5, 4)
    apply h1; · simp [fkFun]
    rw [parTk_val]; simp [fkFun]
  · -- (6, 1)
    apply h1; · simp [fkFun]
    rw [parTk_val]; simp [fkFun]
  · -- (7, 3)
    apply h1; · simp [fkFun]
    rw [parTk_val]; simp [fkFun]

private lemma Tk_adj_last2 (k : ℕ) (v : Fin (2 * k + 9))
    (h : (parentGraph (parTk k) (hparTk k)).Adj ⟨2 * k + 7, by omega⟩ v) :
    v.val = 2 * k + 5 ∨ v.val = 2 * k + 8 := by
  rcases h with ⟨_, hp⟩ | ⟨hv, hp⟩
  · left
    have hval := congrArg Fin.val hp
    simp only [parTk] at hval
    split_ifs at hval <;> simp at * <;> omega
  · right
    have hval := congrArg Fin.val hp
    simp only [parTk] at hval
    split_ifs at hval <;> simp at * <;> omega

private lemma Tk_adj_last1 (k : ℕ) (v : Fin (2 * k + 9))
    (h : (parentGraph (parTk k) (hparTk k)).Adj ⟨2 * k + 8, by omega⟩ v) :
    v.val = 2 * k + 7 := by
  rcases h with ⟨_, hp⟩ | ⟨hv, hp⟩
  · have hval := congrArg Fin.val hp
    simp only [parTk] at hval
    split_ifs at hval <;> simp at * <;> omega
  · exfalso
    have hval := congrArg Fin.val hp
    simp only [parTk] at hval
    split_ifs at hval <;> simp at * <;> omega

private lemma Tk_step (k : ℕ) : IsStrictGrowth 1 A0 (Tk k) (Tk (k + 1)) := by
  refine ⟨fk k, fk_isSubgraphEmb k, ?_, ?_, by simp [Tk]⟩
  · -- `ContainsExtAt 1 A0 (Tk k) (Tk (k + 1)) (fk k)` using new leaves `2k + 8` and `2k + 10`
    refine ⟨embTk k, embTk_isSubgraphEmb k, ?_⟩
    let g : Fin 8 ↪ Fin (Tk (k + 1)).n := (fk k).trans (embTk k)
    let w4 : Fin (Tk (k + 1)).n := ⟨2 * k + 8, by simp only [Tk]; omega⟩
    let w5 : Fin (Tk (k + 1)).n := ⟨2 * k + 10, by simp only [Tk]; omega⟩
    have hf4 : g 4 = ⟨2 * k + 7, by simp only [Tk]; omega⟩ := by
      apply Fin.ext
      change (embTk k (fkFun k 4)).val = 2 * k + 7
      rw [embTk_val]
      simp [fkFun]
    have hf5 : g 5 = ⟨2 * k + 9, by simp only [Tk]; omega⟩ := by
      apply Fin.ext
      change (embTk k (fkFun k 5)).val = 2 * k + 9
      rw [embTk_val]
      simp [fkFun]
    refine hasExtension_A0_of_pair (T := Tk (k + 1)) (f := g)
      (fun u v h => embTk_isSubgraphEmb k _ _ (fk_isSubgraphEmb k u v h))
      (w4 := w4) (w5 := w5) ?_ ?_ ?_ ?_ ?_
    · rw [hf4]; right; refine ⟨by simp [w4], Fin.ext ?_⟩
      simp only [w4, parTk]
      split_ifs <;> (try simp) <;> omega
    · rw [hf5]; right; refine ⟨by simp [w5], Fin.ext ?_⟩
      simp only [w5, parTk]
      split_ifs <;> (try simp) <;> omega
    · intro h; have := congrArg Fin.val h; simp [w4, w5] at this
    · intro u h
      have hv : 2 * k + 8 = (embTk k (fkFun k u)).val := congrArg Fin.val h
      rw [embTk_val] at hv
      fin_cases u <;> (simp [fkFun] at hv; try split_ifs at hv) <;> omega
    · intro u h
      have hv : 2 * k + 10 = (embTk k (fkFun k u)).val := congrArg Fin.val h
      rw [embTk_val] at hv
      fin_cases u <;> (simp [fkFun] at hv; try split_ifs at hv) <;> omega
  · -- Minimality: any `T''` containing `Tk k` and a 1-extension of `fk k` has `T''.n ≥ 2k + 11`
    rintro T'' ⟨ι, hι, hext⟩
    obtain ⟨w4, w5, hw4, hw5, hwne, hwd4, hwd5⟩ := pair_of_hasExtension_A0 hext
    have hw4_out : ∀ v : Fin (Tk k).n, w4 ≠ ι v := by
      intro v heq
      let u4 : Fin (Tk k).n := fk k 4
      have hadj : (Tk k).G.Adj u4 v :=
        (subgraphEmb_adj_iff hι u4 v).mp (by rw [← heq]; exact hw4)
      rcases Tk_adj_last2 k v hadj with hv | hv
      · exact hwd4 3 (heq.trans (congrArg ι (Fin.ext (by change v.val = (fkFun k 3).val; simp [fkFun, hv]))))
      · exact hwd4 5 (heq.trans (congrArg ι (Fin.ext (by change v.val = (fkFun k 5).val; simp [fkFun, hv]))))
    have hw5_out : ∀ v : Fin (Tk k).n, w5 ≠ ι v := by
      intro v heq
      let u5 : Fin (Tk k).n := fk k 5
      have hadj : (Tk k).G.Adj u5 v :=
        (subgraphEmb_adj_iff hι u5 v).mp (by rw [← heq]; exact hw5)
      have hv := Tk_adj_last1 k v hadj
      exact hwd5 4 (heq.trans (congrArg ι (Fin.ext (by change v.val = (fkFun k 4).val; simp [fkFun, hv]))))
    classical
    let S : Finset (Fin T''.n) := insert w4 (insert w5 (Finset.univ.image ι))
    have hnm5 : w5 ∉ Finset.univ.image ι := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro v hv; exact hw5_out v hv.symm
    have hnm4 : w4 ∉ insert w5 (Finset.univ.image ι) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨hwne, fun v hv => hw4_out v hv.symm⟩
    have hcard : S.card = (Tk (k + 1)).n := by
      rw [Finset.card_insert_of_notMem hnm4, Finset.card_insert_of_notMem hnm5,
        Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_fin]
      simp [Tk]; omega
    have hle := Finset.card_le_univ S
    simpa [hcard, Fintype.card_fin] using hle

private lemma A0_not_mortalAllTrees : ¬ IsMortalAllTrees 1 A0 := by
  intro hall
  exact hall (Tk 0) ⟨Tk, rfl, Tk_step⟩

end OMA.P_arxiv_2401_07484

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2401_07484.main) := by
  intro hmain
  have h1 := (hmain 1 (le_refl 1) OMA.P_arxiv_2401_07484.A0).2
  exact OMA.P_arxiv_2401_07484.A0_not_mortalAllTrees (h1.mp OMA.P_arxiv_2401_07484.A0_isMortal)
