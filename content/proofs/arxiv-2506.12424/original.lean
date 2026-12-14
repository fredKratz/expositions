/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @romechenko (upstream commit deb78dbb72d2aefeb93675ea2de6b5601eb0ddaf).
Proof from @bufoproover (PR #196944, commit 5fb36c652214cc80a0743f437a601ca52ddb0055).
Source: https://github.com/bufoproover/open-math-agents/blob/5fb36c652214cc80a0743f437a601ca52ddb0055/proofs/arxiv-2506.12424.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_arxiv_2506_12424

open SimpleGraph Finset OMA.S_arxiv_2506_12424
namespace OMAFrag

noncomputable abbrev cf {A : Type*} (s : Finset A) (p : A → Prop) : Finset A := @Finset.filter A p (Classical.decPred p) s

lemma mem_cf {A : Type*} {s : Finset A} {p : A → Prop} {x : A} : x ∈ cf s p ↔ x ∈ s ∧ p x :=
  @Finset.mem_filter A p (Classical.decPred p) s x

structure OrderTree (U : Type*) where
  anc : U → U → Prop
  dep : U → ℕ
  refl : ∀ x, anc x x
  trans : ∀ {x y z}, anc x y → anc y z → anc x z
  lt : ∀ {x y}, anc x y → x ≠ y → dep x < dep y
  cmp : ∀ {x y z}, anc x z → anc y z → anc x y ∨ anc y x

lemma OrderTree.le {U : Type*} (R : OrderTree U) {x y : U} (h : R.anc x y) : R.dep x ≤ R.dep y := by
  by_cases e : x = y
  · simp [e]
  · exact (R.lt h e).le

lemma OrderTree.ordered {U : Type*} (R : OrderTree U) {x y z : U}
    (hx : R.anc x z) (hy : R.anc y z) (h : R.dep x ≤ R.dep y) : R.anc x y := by
  rcases R.cmp hx hy with hxy | hyx
  · exact hxy
  by_cases e : y = x
  · subst y; exact R.refl x
  · exact (Nat.not_lt_of_ge h (R.lt hyx e)).elim

lemma prefix_cmp {U : Type*} {a b c : List U} (ha : a <+: c) (hb : b <+: c) : a <+: b ∨ b <+: a := by
  induction a generalizing b c with
  | nil => exact Or.inl ⟨b, rfl⟩
  | cons x a ih =>
    cases b with
    | nil => exact Or.inr ⟨x :: a, rfl⟩
    | cons y b =>
      obtain ⟨sa, hsa⟩ := ha
      obtain ⟨sb, hsb⟩ := hb
      have hh : x :: (a ++ sa) = y :: (b ++ sb) := hsa.trans hsb.symm
      obtain ⟨rfl, he⟩ := List.cons.inj hh
      rcases ih (b := b) (c := a ++ sa) ⟨sa,rfl⟩ ⟨sb,he.symm⟩ with ⟨s,h⟩ | ⟨s,h⟩
      · exact Or.inl ⟨s, congrArg (List.cons x) h⟩
      · exact Or.inr ⟨s, congrArg (List.cons x) h⟩

lemma rooted {U : Type*} {T : SimpleGraph U} (ht : T.IsTree) : ∃ R : OrderTree U,
    (∀ {S : Set U}, (T.induce S).Connected → ∃ a ∈ S, ∀ z ∈ S, R.anc a z) ∧
    (∀ {S : Set U}, (T.induce S).Connected → ∀ {a b c}, a ∈ S → c ∈ S → R.anc a b → R.anc b c → b ∈ S) := by
  classical
  obtain ⟨r⟩ := (isTree_iff_existsUnique_path.mp ht).1
  choose p hp huniq using fun a b => ht.existsUnique_path a b
  let R : U → U → Prop := fun a b => a ∈ (p r b).support
  let d : U → ℕ := fun a => (p r a).length
  have pre : ∀ {a b} (h : R a b), (p r b).takeUntil a h = p r a := by
    intro a b h
    exact huniq r a _ ((hp r b).takeUntil h)
  have rflR (a : U) : R a a := (p r a).end_mem_support
  have tr : ∀ {a b c}, R a b → R b c → R a c := by
    intro a b c h1 h2
    change a ∈ (p r b).support at h1
    rw [← pre h2] at h1
    exact ((p r c).support_takeUntil_prefix_support h2).sublist.subset h1
  have lt : ∀ {a b}, R a b → a ≠ b → d a < d b := by
    intro a b h hn
    change (p r a).length < (p r b).length
    rw [← pre h]
    exact (p r b).length_takeUntil_lt_length h hn
  have cmp : ∀ {a b c}, R a c → R b c → R a b ∨ R b a := by
    intro a b c ha hb
    have hpa : (p r a).support <+: (p r c).support := by
      rw [← pre ha]
      exact (p r c).support_takeUntil_prefix_support ha
    have hpb : (p r b).support <+: (p r c).support := by
      rw [← pre hb]
      exact (p r c).support_takeUntil_prefix_support hb
    rcases prefix_cmp hpa hpb with hh | hh
    · exact Or.inl (hh.sublist.subset (rflR a))
    · exact Or.inr (hh.sublist.subset (rflR b))
  let O : OrderTree U := ⟨R,d,rflR,tr,lt,cmp⟩
  refine ⟨O, ?_, ?_⟩
  · intro S hs
    have hn : ∃ n : ℕ, ∃ a ∈ S, d a = n := by
      obtain ⟨a⟩ := hs.nonempty
      exact ⟨d a,a,a.property,rfl⟩
    obtain ⟨a,ha,he⟩ := Nat.find_spec hn
    have minD (y : U) (hy : y ∈ S) : d a ≤ d y := he.trans_le (Nat.find_min' hn ⟨y,hy,rfl⟩)
    refine ⟨a,ha,?_⟩
    intro z hz
    have step : ∀ {x y : U}, T.Adj x y → y ∈ S → R a x → R a y := by
      intro x y hxy hy hx
      by_cases h : R x y
      · exact tr hx h
      · have h' : R y x := ht.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath (hp r x) (hp r y) hxy h
        have hh := ht.isAcyclic.path_concat (hp r y) (hp r x) hxy.symm h'
        change a ∈ (p r x).support at hx
        rw [hh, Walk.support_concat, List.mem_append] at hx
        rcases hx with hi | hi
        · exact hi
        · have eq : a = x := List.mem_singleton.mp hi
          exact (Nat.not_lt_of_ge (minD y hy) (eq ▸ lt h' (Ne.symm hxy.ne))).elim
    have aux : ∀ {x y : S}, (w : (T.induce S).Walk x y) → R a x.val → R a y.val := by
      intro x y w
      induction w with
      | nil => exact id
      | @cons x y z h _ ih => exact fun hb => ih (step h y.property hb)
    obtain ⟨w⟩ := hs.preconnected ⟨a,ha⟩ ⟨z,hz⟩
    exact aux w (rflR a)
  · intro S hs a b c ha hc hab hbc
    by_cases h : R b a
    · by_cases e : a = b
      · exact e ▸ ha
      · exact (Nat.not_lt_of_ge (O.le h) (lt hab e)).elim
    obtain ⟨w⟩ := hs.preconnected ⟨a,ha⟩ ⟨c,hc⟩
    let q := (p r a).append (w.map (Embedding.induce S).toHom)
    have he := huniq r c q.toPath.val q.toPath.property
    have hh : b ∈ q.support := q.support_toPath_subset_support (he.symm ▸ hbc)
    rcases (Walk.mem_support_append_iff _ _).mp hh with hb | hb
    · exact (h hb).elim
    · change b ∈ (w.map (Embedding.induce S).toHom).support at hb
      rw [Walk.support_map] at hb
      obtain ⟨i, -, hi⟩ := List.mem_map.mp hb
      exact hi ▸ i.property

section
variable {U A : Type*} (R : OrderTree U)

def reg (M : Finset U) (a x : U) : Prop := R.anc a x ∧ ∀ b ∈ M, R.anc a b → ¬ R.anc b x

def first (M : Finset U) (a b : U) : Prop := b ∈ M ∧ R.anc a b ∧
  ∀ c ∈ M, R.anc a c → R.anc c b → c = b

def headAt (M : Finset U) (x a : U) : Prop := reg R M a x ∧
  ∀ c, reg R M c x → R.dep a ≤ R.dep c

lemma exists_head (M : Finset U) {x : U} (hx : x ∉ M) : ∃ a, headAt R M x a := by
  classical
  have hr : reg R M x x := by
    refine ⟨R.refl x, ?_⟩
    intro b hb hxb hbx
    by_cases e : x = b
    · exact hx (e.symm ▸ hb)
    · exact Nat.not_lt_of_ge (R.le hbx) (R.lt hxb e)
  have he : ∃ n, ∃ a, reg R M a x ∧ R.dep a = n := ⟨_,x,hr,rfl⟩
  obtain ⟨a,ha,hd⟩ := Nat.find_spec he
  exact ⟨a,ha,fun c hc => hd.trans_le (Nat.find_min' he ⟨c,hc,rfl⟩)⟩

lemma reg_join {M : Finset U} {a x y : U} (h : reg R M a x)
    (h' : reg R M x y) : reg R M a y := by
  refine ⟨R.trans h.1 h'.1, ?_⟩
  intro b hb hab hby
  rcases R.cmp h'.1 hby with hxb | hbx
  · exact h'.2 b hb hxb hby
  · exact h.2 b hb hab hbx

lemma first_exists {M : Finset U} {a z : U}
    (h : ∃ b ∈ M, R.anc a b ∧ R.anc b z) : ∃ b, first R M a b ∧ R.anc b z := by
  classical
  have he : ∃ n, ∃ b ∈ M, R.anc a b ∧ R.anc b z ∧ R.dep b = n := by
    obtain ⟨b,hb,hab,hbz⟩ := h
    exact ⟨_,b,hb,hab,hbz,rfl⟩
  obtain ⟨b,hb,hab,hbz,hd⟩ := Nat.find_spec he
  refine ⟨b, ⟨hb,hab,?_⟩, hbz⟩
  intro c hc hac hcb
  by_contra hn
  exact Nat.not_lt_of_ge (hd.trans_le (Nat.find_min' he ⟨c,hc,hac,R.trans hcb hbz,rfl⟩)) (R.lt hcb hn)

lemma first_unique {M : Finset U} {a x a' x' b : U}
    (ha : headAt R M x a) (ha' : headAt R M x' a')
    (hb : first R M a b) (hb' : first R M a' b) : a = a' := by
  suffices ord : ∀ {u y v z : U}, headAt R M y u → headAt R M z v →
      first R M u b → first R M v b → R.anc u v → u = v by
    rcases R.cmp hb.2.1 hb'.2.1 with h | h
    · exact ord ha ha' hb hb' h
    · exact (ord ha' ha hb' hb h).symm
  intro u y v z hu hv hbu hbv huv
  have hvb : v ≠ b := fun e => hv.1.2 b hbv.1 (e ▸ R.refl v) (e ▸ hv.1.1)
  have huv' : reg R M u v := by
    refine ⟨huv, ?_⟩
    intro c hc huc hcv
    have hcb := hbu.2.2 c hc huc (R.trans hcv hbv.2.1)
    subst c
    exact Nat.not_lt_of_ge (R.le hcv) (R.lt hbv.2.1 hvb)
  have h := hv.2 u (reg_join R huv' hv.1)
  by_contra hn
  exact Nat.not_lt_of_ge h (R.lt huv hn)

lemma upper_boundary {M : Finset U} {a v : U} (ha : headAt R M v a) : ∃ u,
    ∀ {x z}, reg R M a z → R.anc x z → ¬ R.anc a x → R.anc x u ∧ R.anc u z := by
  classical
  let Q := M.filter (fun b => R.anc b a)
  by_cases hn : Q.Nonempty
  · obtain ⟨u,hu,hm⟩ := Finset.exists_max_image Q R.dep hn
    refine ⟨u, ?_⟩
    intro x z hz hx hnax
    have hxa := (R.cmp hx hz.1).resolve_right hnax
    have hnreg : ¬ reg R M x a := by
      intro h
      exact (Nat.not_lt_of_ge (ha.2 x (reg_join R h ha.1))) (R.lt hxa (fun e => hnax (e ▸ R.refl a)))
    obtain ⟨b,hb,hxb,hba⟩ : ∃ b ∈ M, R.anc x b ∧ R.anc b a := by
      by_contra! h
      exact hnreg ⟨hxa,h⟩
    have hbu := R.ordered hba (mem_filter.mp hu).2 (hm b (mem_filter.mpr ⟨hb,hba⟩))
    exact ⟨R.trans hxb hbu, R.trans (mem_filter.mp hu).2 hz.1⟩
  · exact ⟨a, fun hz hx hnax => ⟨(R.cmp hx hz.1).resolve_right hnax,hz.1⟩⟩

lemma separators [Fintype U] (p : A → U) (s : Finset A) (L : ℕ) :
    (by classical exact ∃ M : Finset U,
    (L+1)*M.card ≤ s.card ∧ ∀ a, (s.filter (fun i => reg R M a (p i))).card ≤ L) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let H := (univ : Finset U).filter fun b => L < (s.filter fun i => R.anc b (p i)).card
    by_cases heavy : H.Nonempty
    · obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image H R.dep heavy
      let K := s.filter fun i => R.anc b (p i)
      have hK : L < K.card := (mem_filter.mp hb).2
      have hKsub : K ⊆ s := filter_subset _ _
      have hKeq : (s \ K).card + K.card = s.card := by
        rw [card_sdiff_of_subset hKsub]
        exact Nat.sub_add_cancel (card_le_card hKsub)
      have hlt : s \ K ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun e => by rw [e] at hKeq; omega⟩
      obtain ⟨M,hMc,hM⟩ := ih (s \ K) hlt
      refine ⟨insert b M, ?_, ?_⟩
      · calc
          (L+1) * (insert b M).card ≤ (L+1) * (M.card+1) := Nat.mul_le_mul_left _ (card_insert_le _ _)
          _ ≤ s.card := by rw [Nat.mul_succ]; omega
      · intro a
        by_cases hba : R.anc b a
        · by_cases hab : a = b
          · subst a
            have hem : (s.filter fun i => reg R (insert b M) b (p i)) = ∅ := by
              ext i
              simp only [mem_filter, notMem_empty, iff_false]
              exact fun h => h.2.2 b (mem_insert_self _ _) (R.refl b) h.2.1
            simp [hem]
          · have hna : ¬ a ∈ H := fun h => (Nat.not_lt_of_ge (hmax a h)) (R.lt hba (Ne.symm hab))
            have hc : (s.filter fun i => R.anc a (p i)).card ≤ L := by
              by_contra! hn
              exact hna (mem_filter.mpr ⟨mem_univ _,hn⟩)
            exact (card_le_card (fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩)).trans hc
        · refine (card_le_card ?_).trans (hM a)
          intro i hi
          obtain ⟨his,hir⟩ := mem_filter.mp hi
          have hni : i ∉ K := by
            intro hi'
            have hbi := (mem_filter.mp hi').2
            have hab := (R.cmp hir.1 hbi).resolve_right hba
            exact hir.2 b (mem_insert_self _ _) hab hbi
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨his,hni⟩,hir.1,fun x hx => hir.2 x (mem_insert_of_mem hx)⟩
    · refine ⟨∅, by simp, ?_⟩
      intro a
      have hle : (s.filter fun i => R.anc a (p i)).card ≤ L := by
        by_contra! h
        exact heavy ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      simpa [reg] using hle
end

lemma cap {U W A : Type*} {G : SimpleGraph W} {bag : U → Set W} {k : ℕ}
    (hcap : ∀ i (s : Finset W), (↑s : Set W) ⊆ bag i → G.IsIndepSet ↑s → s.card ≤ k)
    {f : A → W} (hi : Function.Injective f) {s : Finset A}
    (hind : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ G.Adj (f x) (f y)) (M : Finset U) :
    (cf s (fun a => ∃ i ∈ M, f a ∈ bag i)).card ≤ M.card*k := by
  classical
  have sub : cf s (fun a => ∃ i ∈ M, f a ∈ bag i) ⊆
      M.biUnion (fun i => s.filter (fun a => f a ∈ bag i)) := by
    intro a ha
    obtain ⟨ha,i,hm,hb⟩ := mem_cf.mp ha
    exact Finset.mem_biUnion.mpr ⟨i,hm,Finset.mem_filter.mpr ⟨ha,hb⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    (∑ i ∈ M, (s.filter (fun a => f a ∈ bag i)).card) ≤ ∑ _i ∈ M, k := by
      apply sum_le_sum
      intro i _
      let t := s.filter (fun a => f a ∈ bag i)
      rw [← card_image_of_injective t hi]
      apply hcap i
      · intro x hx
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp ha).2
      · intro x hx y hy hxy
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
        exact hind a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 (ne_of_apply_ne f hxy)
    _ = M.card*k := by simp

lemma largelyGood {U A : Type*} (s E : Finset A) (hEs : E ⊆ s)
    (M : Finset U) (a : A → U) (N : U → Finset U) (k : ℕ)
    (hm : (4*k+1)*M.card ≤ s.card) (hmark : s.card ≤ E.card + M.card*k)
    (hsub : ∀ x ∈ E, N (a x) ⊆ M)
    (hdis : ∀ x ∈ E, ∀ y ∈ E, a x ≠ a y → Disjoint (N (a x)) (N (a y)))
    (hsmall : ∀ u, (cf E (fun x => a x = u)).card ≤ 4*k) :
    ∃ good : Finset A, good ⊆ E ∧ s.card ≤ 2*good.card ∧ ∀ x ∈ good, (N (a x)).card ≤ 3 := by
  classical
  let B := E.filter fun x => 3 < (N (a x)).card
  let J := B.image a
  have bsub : B ⊆ E := filter_subset _ _
  have hJ (u : U) (hu : u ∈ J) : ∃ x ∈ E, a x = u ∧ 4 ≤ (N u).card := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact ⟨x,bsub hx,rfl,(mem_filter.mp hx).2⟩
  have hd : (↑J : Set U).PairwiseDisjoint N := by
    intro u hu v hv hn
    obtain ⟨x,hx,rfl,-⟩ := hJ u hu
    obtain ⟨y,hy,rfl,-⟩ := hJ v hv
    exact hdis x hx y hy hn
  have hJc : 4*J.card ≤ M.card := by
    calc
      4*J.card = ∑ _u ∈ J, 4 := by simp [Nat.mul_comm]
      _ ≤ ∑ u ∈ J, (N u).card := sum_le_sum (fun u hu => (hJ u hu).choose_spec.2.2)
      _ = (J.biUnion N).card := (card_biUnion hd).symm
      _ ≤ M.card := by
        apply card_le_card
        intro b hb
        obtain ⟨u,hu,hb'⟩ := mem_biUnion.mp hb
        obtain ⟨x,hx,rfl,-⟩ := hJ u hu
        exact hsub x hx hb'
  have hBc : B.card ≤ (4*k)*J.card := by
    apply card_le_mul_card_image_of_maps_to (f := a) (t := J) (fun x hx => mem_image_of_mem _ hx) (4*k)
    intro u hu
    refine (card_le_card ?_).trans (hsmall u)
    intro x hx
    exact mem_cf.mpr ⟨bsub (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  have hb : 4*B.card ≤ s.card := by
    calc
      4*B.card ≤ (4*k)*(4*J.card) := by
        rw [mul_left_comm (4*k) 4]
        exact Nat.mul_le_mul_left _ hBc
      _ ≤ (4*k)*M.card := Nat.mul_le_mul_left _ hJc
      _ ≤ (4*k+1)*M.card := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ s.card := hm
  have he : 4*(M.card*k) ≤ s.card := by
    calc
      4*(M.card*k) = (4*k)*M.card := by ring
      _ ≤ (4*k+1)*M.card := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ s.card := hm
  refine ⟨E \ B, sdiff_subset, ?_, ?_⟩
  · rw [card_sdiff_of_subset bsub]
    have h := card_le_card hEs
    have h' := card_le_card bsub
    omega
  · intro x hx
    exact Nat.le_of_not_gt (fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩))

lemma rowBound {U V : Type*} {G : SimpleGraph V} {bag : U → Set V} {Y : Set V} {k q L : ℕ}
    (R : OrderTree U) (M : Finset U) (p : V → U)
    (htop : ∀ v ∈ Y, v ∈ bag (p v) ∧ ∀ i, v ∈ bag i → R.anc (p v) i)
    (hbt : ∀ {v a b c}, v ∈ Y → v ∈ bag a → v ∈ bag c → R.anc a b → R.anc b c → v ∈ bag b)
    (hedge : ∀ {v w}, v ∈ Y → w ∈ Y → G.Adj v w → ∃ i, v ∈ bag i ∧ w ∈ bag i)
    (hcap : ∀ i (s : Finset V), (↑s : Set V) ⊆ bag i → G.IsIndepSet ↑s → s.card ≤ k)
    {v : V} (hv : v ∈ Y) (hvm : ∀ i ∈ M, v ∉ bag i)
    (a : U) (ha : headAt R M (p v) a)
    (N : Finset U) (hN : ∀ b, first R M a b → b ∈ N) (hNc : N.card ≤ 3)
    (j g : Fin q → V) (hj : Function.Injective j) (hg : Function.Injective g)
    (hjI : ∀ i l, i ≠ l → ¬ G.Adj (j i) (j l)) (hgI : ∀ i l, i ≠ l → ¬ G.Adj (g i) (g l))
    (hAdj : ∀ i, G.Adj v (j i) ∧ G.Adj (j i) (g i))
    (J : Finset (Fin q)) (hJ : ∀ i ∈ J, j i ∈ Y ∧ g i ∈ Y)
    (hc : (cf J (fun i => reg R M a (p (g i)))).card ≤ L) :
    J.card ≤ L+5*k := by
  classical
  obtain ⟨u,hup⟩ := upper_boundary R ha
  let D := insert u N
  let A := cf J (fun i => ∃ b ∈ D, j i ∈ bag b)
  let B := cf J (fun i => ∃ b ∈ ({u} : Finset U), g i ∈ bag b)
  let C := cf J (fun i => reg R M a (p (g i)))
  have hA : A.card ≤ 4*k := (cap hcap hj (fun x _ y _ => hjI x y) D).trans <|
    Nat.mul_le_mul_right k ((card_insert_le _ _).trans (by omega))
  have hB : B.card ≤ k := by
    have hh : B.card ≤ ({u} : Finset U).card*k := cap hcap hg (fun x _ y _ => hgI x y) {u}
    rwa [card_singleton, one_mul] at hh
  have hC : C.card ≤ L := hc
  have hsub : J ⊆ (A ∪ B) ∪ C := by
    intro i hi
    have hji := (hJ i hi).1
    have hgi := (hJ i hi).2
    obtain ⟨z,hzv,hzj⟩ := hedge hv hji (hAdj i).1
    have hvz := (htop v hv).2 z hzv
    have hz : reg R M a z := by
      refine ⟨R.trans ha.1.1 hvz, ?_⟩
      intro b hb hab hbz
      rcases R.cmp hvz hbz with hpvb | hbpv
      · exact hvm b hb (hbt hv (htop v hv).1 hzv hpvb hbz)
      · exact ha.1.2 b hb hab hbpv
    have hjz := (htop (j i) hji).2 z hzj
    by_cases haj : R.anc a (p (j i))
    · have hjreg : reg R M a (p (j i)) := ⟨haj,fun b hb hab hbj => hz.2 b hb hab (R.trans hbj hjz)⟩
      obtain ⟨w,hwj,hwg⟩ := hedge hji hgi (hAdj i).2
      have hjw := (htop (j i) hji).2 w hwj
      have hgw := (htop (g i) hgi).2 w hwg
      by_cases hw : reg R M a w
      · by_cases hag : R.anc a (p (g i))
        · exact mem_union.mpr (Or.inr (mem_cf.mpr ⟨hi,hag,fun b hb hab hbg => hw.2 b hb hab (R.trans hbg hgw)⟩))
        · have hu := hup hw hgw hag
          have hgu := hbt hgi (htop (g i) hgi).1 hwg hu.1 hu.2
          exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_cf.mpr ⟨hi,u,mem_singleton_self _,hgu⟩))))
      · obtain ⟨b,hb,hbw⟩ := first_exists R (a := a) (z := w) (M := M) (by
          by_contra! h
          exact hw ⟨R.trans haj hjw,fun b hb hab hbw => h b hb hab hbw⟩)
        have hjb := (R.cmp hjw hbw).resolve_right (hjreg.2 b hb.1 hb.2.1)
        have hbj := hbt hji (htop (j i) hji).1 hwj hjb hbw
        exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_cf.mpr ⟨hi,b,mem_insert_of_mem (hN b hb),hbj⟩))))
    · have hu := hup hz hjz haj
      have hju := hbt hji (htop (j i) hji).1 hzj hu.1 hu.2
      exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_cf.mpr ⟨hi,u,mem_insert_self _ _,hju⟩))))
  have h := (card_le_card hsub).trans (card_union_le _ _)
  have h' := card_union_le A B
  omega

lemma rowCard {A B : Type*} [Fintype A] [Fintype B] (P : A → B → Prop) (a : A) :
    (cf (cf univ (fun x : A × B => P x.1 x.2)) (fun x => x.1 = a)).card = (cf univ (P a)).card := by
  classical
  let e : B ↪ A × B := ⟨fun b => (a,b),fun _ _ h => congrArg Prod.snd h⟩
  rw [← card_map e]
  congr 1
  ext ⟨x,y⟩
  simp only [mem_cf, mem_univ, true_and, mem_map]
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨y,h,rfl⟩
  · rintro ⟨z,h,hz⟩
    change (a,z) = (x,y) at hz
    cases hz
    exact ⟨h,rfl⟩

lemma sampleBound {A : Type*} [Fintype A] {q B : ℕ}
    (sq : 2*B ≤ q) (s good : Finset A) (hgs : good ⊆ s) (hgc : s.card ≤ 2*good.card)
    (P : A → Fin q → Prop) (hp : ∀ a b, P a b → a ∈ s)
    (hg : ∀ a ∈ good, (cf univ (P a)).card ≤ B) :
    4*(cf univ (fun x : A × Fin q => P x.1 x.2)).card ≤ 3*Fintype.card A*q := by
  classical
  let F := cf univ (fun x : A × Fin q => P x.1 x.2)
  let g := F.filter (fun x => x.1 ∈ good)
  let b := F \ g
  have hs : b.card + g.card = F.card := by
    rw [card_sdiff_of_subset (filter_subset _ _)]
    exact Nat.sub_add_cancel (card_le_card (filter_subset _ _))
  have hgg : g.card ≤ B*good.card := by
    apply card_le_mul_card_image_of_maps_to (f := Prod.fst) (t := good) (fun a ha => (mem_filter.mp ha).2) B
    intro a ha
    calc
      _ ≤ (cf F (fun x => x.1 = a)).card := by
        apply card_le_card
        intro x hx
        exact mem_cf.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
      _ = (cf univ (P a)).card := rowCard P a
      _ ≤ B := hg a ha
  have hbb : b.card ≤ (s \ good).card*q := by
    calc
      b.card ≤ ((s \ good) ×ˢ (univ : Finset (Fin q))).card := by
        apply card_le_card
        intro a ha
        obtain ⟨hap,hang⟩ := mem_sdiff.mp ha
        exact mem_product.mpr ⟨mem_sdiff.mpr ⟨hp a.1 a.2 (mem_cf.mp hap).2,fun h => hang (mem_filter.mpr ⟨hap,h⟩)⟩,mem_univ _⟩
      _ = _ := by simp
  have h1 : 2*g.card ≤ good.card*q := by
    calc
      2*g.card ≤ 2*(B*good.card) := Nat.mul_le_mul_left _ hgg
      _ = good.card*(2*B) := by ring
      _ ≤ good.card*q := Nat.mul_le_mul_left _ sq
  have h2 : 4*b.card ≤ (4*(s \ good).card)*q := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ hbb
  have h3 : (s \ good).card + good.card = s.card := by
    rw [card_sdiff_of_subset hgs]
    exact Nat.sub_add_cancel (card_le_card hgs)
  have h4 : 4*(s \ good).card + 2*good.card ≤ 3*Fintype.card A := by
    have h := card_le_univ s
    omega
  change 4*F.card ≤ _
  calc
    4*F.card = 4*b.card + 2*(2*g.card) := by omega
    _ ≤ (4*(s \ good).card)*q + 2*(good.card*q) := Nat.add_le_add h2 (Nat.mul_le_mul_left _ h1)
    _ = (4*(s \ good).card + 2*good.card)*q := by ring
    _ ≤ 3*Fintype.card A*q := Nat.mul_le_mul_right _ h4

set_option maxHeartbeats 800000 in
lemma sample {U V : Type*} [Fintype U] {T : SimpleGraph U} (ht : T.IsTree)
    {G : SimpleGraph V} {bag : U → Set V} {Y : Set V} {k q : ℕ} (hq : 18*k ≤ q)
    (hcon : ∀ v ∈ Y, (T.induce {i | v ∈ bag i}).Connected)
    (hedge : ∀ {v w}, v ∈ Y → w ∈ Y → G.Adj v w → ∃ i, v ∈ bag i ∧ w ∈ bag i)
    (hcap : ∀ i (s : Finset V), (↑s : Set V) ⊆ bag i → G.IsIndepSet ↑s → s.card ≤ k)
    (I : Finset V) (hI : G.IsIndepSet ↑I) (j : I → Fin q → V) (g : I → Fin q → I)
    (hw : ∀ v, Function.Injective (j v) ∧ Function.Injective (g v) ∧
        (∀ a b, a ≠ b → ¬ G.Adj (j v a) (j v b)) ∧
        ∀ a, G.Adj v.val (j v a) ∧ G.Adj (j v a) (g v a).val) :
    4*(cf univ (fun x : I × Fin q => x.1.val ∈ Y ∧ j x.1 x.2 ∈ Y ∧ (g x.1 x.2).val ∈ Y)).card ≤ 3*Fintype.card I*q := by
  classical
  obtain ⟨R,htop,hbetween⟩ := rooted ht
  obtain ⟨u0⟩ := (isTree_iff_existsUnique_path.mp ht).1
  have ht' (v : V) : ∃ a, v ∈ Y → v ∈ bag a ∧ ∀ i, v ∈ bag i → R.anc a i := by
    by_cases hv : v ∈ Y
    · obtain ⟨a,ha,hh⟩ := htop (hcon v hv)
      exact ⟨a,fun _ => ⟨ha,hh⟩⟩
    · exact ⟨u0,fun h => (hv h).elim⟩
  choose p hp using ht'
  let s := (univ : Finset I).filter fun v => v.val ∈ Y
  obtain ⟨M,hm,hreg⟩ := separators R (fun v : I => p v.val) s (4*k)
  let E := s.filter fun v => ∀ i ∈ M, v.val ∉ bag i
  have hEs : E ⊆ s := filter_subset _ _
  have hvY {v : I} (hv : v ∈ E) : v.val ∈ Y := (mem_filter.mp (hEs hv)).2
  have hvM {v : I} (hv : v ∈ E) : ∀ i ∈ M, v.val ∉ bag i := (mem_filter.mp hv).2
  have hmark : s.card ≤ E.card + M.card*k := by
    have hh : (s \ E).card ≤ M.card*k := by
      refine (card_le_card ?_).trans (cap hcap Subtype.val_injective (s := s) ?_ M)
      · intro v hv
        obtain ⟨hs,he⟩ := mem_sdiff.mp hv
        apply mem_cf.mpr
        refine ⟨hs, ?_⟩
        by_contra! hn
        exact he (mem_filter.mpr ⟨hs,hn⟩)
      · intro x _ y _ hxy
        exact hI x.property y.property (fun h => hxy (Subtype.ext h))
    rw [card_sdiff_of_subset hEs] at hh
    omega
  have ha' (v : I) : ∃ a, v ∈ E → headAt R M (p v.val) a := by
    by_cases hv : v ∈ E
    · obtain ⟨a,ha⟩ := exists_head R M (fun hm => hvM hv _ hm (hp v.val (hvY hv)).1)
      exact ⟨a,fun _ => ha⟩
    · exact ⟨u0,fun h => (hv h).elim⟩
  choose a ha using ha'
  let N (u : U) := M.filter (first R M u)
  have hsmall (u : U) : (cf E (fun v => a v = u)).card ≤ 4*k := by
    refine (card_le_card ?_).trans (hreg u)
    intro v hv
    obtain ⟨he,rfl⟩ := mem_cf.mp hv
    exact mem_filter.mpr ⟨hEs he,(ha v he).1⟩
  have hd : ∀ x ∈ E, ∀ y ∈ E, a x ≠ a y → Disjoint (N (a x)) (N (a y)) := by
    intro x hx y hy hne
    rw [Finset.disjoint_left]
    intro b hb hb'
    exact hne (first_unique R (ha x hx) (ha y hy) (mem_filter.mp hb).2 (mem_filter.mp hb').2)
  obtain ⟨good,hgood,hgc,hNg⟩ := largelyGood s E hEs M a N k hm hmark
    (fun _ _ => filter_subset _ _) hd hsmall
  apply sampleBound (B := 4*k+5*k) (by omega) s good (hgood.trans hEs) hgc
    (fun v i => v.val ∈ Y ∧ j v i ∈ Y ∧ (g v i).val ∈ Y)
    (fun v i h => mem_filter.mpr ⟨mem_univ _,h.1⟩)
  intro v hv
  have he := hgood hv
  let J := cf (univ : Finset (Fin q)) (fun i => v.val ∈ Y ∧ j v i ∈ Y ∧ (g v i).val ∈ Y)
  have hc : (cf J (fun i => reg R M (a v) (p (g v i).val))).card ≤ 4*k := by
    refine (card_le_card_of_injOn (g v) ?_ (hw v).2.1.injOn).trans (hreg (a v))
    intro i hi
    obtain ⟨hi,hir⟩ := mem_cf.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_cf.mp hi).2.2.2⟩,hir⟩
  have hgI : ∀ i l, i ≠ l → ¬ G.Adj (g v i).val (g v l).val := fun i l hn =>
    hI (g v i).property (g v l).property (fun h => hn ((hw v).2.1 (Subtype.ext h)))
  exact rowBound R M p hp (fun {v a b c} hv h1 h2 h3 h4 => hbetween (hcon v hv) h1 h2 h3 h4)
    hedge hcap (hvY he) (hvM he) (a v) (ha v he) (N (a v))
    (fun b hb => mem_filter.mpr ⟨hb.1,hb⟩) (hNg v hv) (j v) (fun i => (g v i).val)
    (hw v).1 (Subtype.val_injective.comp (hw v).2.1) (hw v).2.2.1 hgI (hw v).2.2.2 J
    (fun i hi => (mem_cf.mp hi).2.2) hc

lemma witnesses {W : Type*} [Finite W] (G : SimpleGraph W) (I : Finset W)
    (hI : G.IsMaximumIndepSet I) (q : ℕ)
    (h : ∀ v : I, q ≤ (G.induce (G.neighborSet v.val)).indepNum) :
    ∃ j : I → Fin q → W, ∃ g : I → Fin q → I,
      ∀ v, Function.Injective (j v) ∧ Function.Injective (g v) ∧
        (∀ a b, a ≠ b → ¬ G.Adj (j v a) (j v b)) ∧
        ∀ a, G.Adj v.val (j v a) ∧ G.Adj (j v a) (g v a).val := by
  classical
  have aux : ∀ v : I, ∃ j : Fin q → W, ∃ g : Fin q → I,
      Function.Injective j ∧ Function.Injective g ∧
        (∀ a b, a ≠ b → ¬ G.Adj (j a) (j b)) ∧
        ∀ a, G.Adj v.val (j a) ∧ G.Adj (j a) (g a).val := by
    intro v
    obtain ⟨J,hJ⟩ := (G.induce (G.neighborSet v.val)).exists_isNIndepSet_indepNum
    obtain ⟨J',hsub,hcard⟩ := Finset.exists_subset_card_eq (hJ.2 ▸ h v)
    let e : Fin q ≃ J' := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
    let j : Fin q → W := fun i => (e i).val.val
    have hj : Function.Injective j := fun _ _ h => e.injective (Subtype.ext (Subtype.ext h))
    have hadj (i : Fin q) : G.Adj v.val (j i) := (e i).val.property
    have hind (a b : Fin q) (hab : a ≠ b) : ¬ G.Adj (j a) (j b) :=
      hJ.1 (hsub (e a).property) (hsub (e b).property) (fun h => hab (e.injective (Subtype.ext h)))
    have hd (a : Fin q) : j a ∉ I := fun ha => hI.1 v.property ha (hadj a).ne (hadj a)
    let P : Fin q → I → Prop := fun a z => G.Adj (j a) z.val
    have hall : ∀ (s : Finset (Fin q)), s.card ≤ (univ.filter (fun z : I => ∃ a ∈ s, P a z)).card := by
      intro s
      let B := univ.filter (fun z : I => ∃ a ∈ s, P a z)
      let B' := B.image Subtype.val
      let S := s.image j
      have hb : B' ⊆ I := by
        intro x hx
        obtain ⟨z,_,rfl⟩ := mem_image.mp hx
        exact z.property
      have hdj : Disjoint (I \ B') S := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        obtain ⟨a,_,rfl⟩ := mem_image.mp h2
        exact hd a (mem_sdiff.mp h1).1
      have hs : G.IsIndepSet (↑((I \ B') ∪ S) : Set W) := by
        intro x hx y hy hxy hxy'
        rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
        · exact hI.1 (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 hxy hxy'
        · obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
          exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨⟨x,(mem_sdiff.mp hx).1⟩,mem_filter.mpr ⟨mem_univ _,a,ha,hxy'.symm⟩,rfl⟩)
        · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
          exact (mem_sdiff.mp hy).2 (mem_image.mpr ⟨⟨y,(mem_sdiff.mp hy).1⟩,mem_filter.mpr ⟨mem_univ _,a,ha,hxy'⟩,rfl⟩)
        · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
          obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
          exact hind a b (fun e => hxy (congrArg j e)) hxy'
      have hmax := hI.2 _ hs
      rw [card_union_of_disjoint hdj, card_sdiff_of_subset hb, card_image_of_injective s hj,
        card_image_of_injective B Subtype.val_injective] at hmax
      have hle : B.card ≤ I.card := by
        rw [← card_image_of_injective B Subtype.val_injective]
        exact card_le_card hb
      change s.card ≤ B.card
      omega
    let bs (a : Fin q) := univ.filter (P a)
    have hh (s : Finset (Fin q)) : s.card ≤ (s.biUnion bs).card := by
      refine (hall s).trans (card_le_card ?_)
      intro z hz
      obtain ⟨_,a,ha,hp⟩ := mem_filter.mp hz
      exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
    obtain ⟨g,hg,hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective bs).mp hh
    exact ⟨j,g,hj,hg,hind,fun a => ⟨hadj a,(mem_filter.mp (hm a)).2⟩⟩
  choose j g h using aux
  exact ⟨j,g,h⟩

lemma restrict {n : ℕ} {V : Type*} {G : SimpleGraph (Fin n)} {X : Set (Fin n)} {k : ℕ}
    (h : TreeIndependenceAtMost G X k) (e : V ↪ Fin n) :
    ∃ (t : ℕ) (T : SimpleGraph (Fin t)) (bag : Fin t → Set V), T.IsTree ∧
      (∀ v : V, e v ∈ X → (T.induce {i | v ∈ bag i}).Connected) ∧
      (∀ {v w : V}, e v ∈ X → e w ∈ X → G.Adj (e v) (e w) → ∃ i, v ∈ bag i ∧ w ∈ bag i) ∧
      (∀ i (s : Finset V), (↑s : Set V) ⊆ bag i → (G.comap e).IsIndepSet ↑s → s.card ≤ k) := by
  classical
  obtain ⟨t,T,B,hT,hB,hCover,hEdge,hConn⟩ := h
  let bag (i : Fin t) : Set V := e ⁻¹' B i
  refine ⟨t,T,bag,hT,?_,?_,?_⟩
  · intro v hv
    obtain ⟨i,hi⟩ := hCover (e v) hv
    apply (connected_iff _).mpr
    exact ⟨hConn (e v) hv, ⟨⟨i,hi⟩⟩⟩
  · exact fun {v w} hv hw h => hEdge (e v) hv (e w) hw h
  · intro i s hs hI
    have he := (hB i).2 (↑(s.map e)) ?_ ?_
    · simpa using he
    · intro x hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
      exact hs hv
    · intro x hx y hy hxy
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hy
      exact hI hv hw (fun h => hxy (congrArg e h))

lemma localBound {n : ℕ} (G : SimpleGraph (Fin n)) (S : Set (Fin n)) (v : S) (k : ℕ)
    (h : ((G.induce S).induce ((G.induce S).neighborSet v)).indepNum ≤ k) :
    IndependenceAtMost G (S ∩ G.neighborSet v.val) k := by
  classical
  intro A hA hI
  let H := G.induce S
  let e : A ↪ H.neighborSet v := ⟨fun a => ⟨⟨a.val,(hA a.property).1⟩,(hA a.property).2⟩,
    fun a b hab => Subtype.ext (congrArg (fun z : H.neighborSet v => z.val.val) hab)⟩
  let : Fintype A := Fintype.ofFinite A
  have hi : (H.induce (H.neighborSet v)).IsIndepSet (↑(univ.map e) : Set (H.neighborSet v)) := by
    intro a ha b hb hab
    obtain ⟨x,_,rfl⟩ := mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := mem_map.mp hb
    exact hI x.property y.property (fun he => hab (congrArg e (Subtype.ext he)))
  have hh := hi.card_le_indepNum.trans h
  simpa [Set.ncard_eq_toFinset_card, Set.toFinset_card] using hh

lemma countSamples {A : Type*} [Fintype A] [Nonempty A] {m q : ℕ}
    (hm : 0 < m) (hq : 0 < q) (P : Fin m → A × Fin q → Prop)
    (lo : ∀ a, 13*m ≤ 16*(cf univ (fun i => P i a)).card)
    (hi : ∀ i, 4*(cf univ (P i)).card ≤ 3*Fintype.card A*q) : False := by
  classical
  let F := cf univ (fun p : Fin m × (A × Fin q) => P p.1 p.2)
  have hrow (i : Fin m) : (F.filter (fun x => x.1 = i)).card = (cf univ (P i)).card := by
    calc
      _ = (cf F (fun x => x.1 = i)).card := by congr 1; ext x; simp [cf]
      _ = _ := rowCard P i
  have hcol (a : A × Fin q) : (F.filter (fun x => x.2 = a)).card = (cf univ (fun i => P i a)).card := by
    let e : Fin m ↪ (Fin m × (A × Fin q)) := ⟨fun i => (i,a),fun _ _ h => congrArg Prod.fst h⟩
    rw [← card_map e]
    congr 1
    ext ⟨x,y⟩
    simp only [F, cf, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨x,h,rfl⟩
    · rintro ⟨z,h,hz⟩
      change (z,a) = (x,y) at hz
      cases hz
      exact ⟨h,rfl⟩
  have hel : 13*m*(Fintype.card A*q) ≤ 16*F.card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (fun x _ => mem_univ _), mul_sum]
    calc
      13*m*(Fintype.card A*q) = ∑ _a : A × Fin q, 13*m := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum (fun a _ => by rw [hcol]; exact lo a)
  have heu : 4*F.card ≤ m*(3*Fintype.card A*q) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun x _ => mem_univ _), mul_sum]
    calc
      _ ≤ ∑ _i : Fin m, 3*Fintype.card A*q := sum_le_sum (fun i _ => by rw [hrow]; exact hi i)
      _ = _ := by simp
  have hpos : 0 < m*(Fintype.card A*q) := Nat.mul_pos hm (Nat.mul_pos Fintype.card_pos hq)
  have he1 : 13*(m*(Fintype.card A*q)) ≤ 16*F.card := by convert hel using 1 ; ring
  have he2 : 4*F.card ≤ 3*(m*(Fintype.card A*q)) := by convert heu using 1 ; ring
  omega

lemma keepsTriple {m : ℕ} (P Q R : Fin m → Prop)
    (hp : 15*m ≤ 16*(cf univ P).card) (hq : 15*m ≤ 16*(cf univ Q).card)
    (hr : 15*m ≤ 16*(cf univ R).card) :
    13*m ≤ 16*(cf univ (fun i => P i ∧ Q i ∧ R i)).card := by
  classical
  have aux (A B : Fin m → Prop) : (cf univ A).card + (cf univ B).card ≤
      m + (cf univ (fun i => A i ∧ B i)).card := by
    have eq : cf univ (fun i => A i ∧ B i) = (cf univ A) ∩ (cf univ B) := by ext i; simp [cf]
    rw [eq, ← card_union_add_card_inter]
    exact Nat.add_le_add_right (by simpa using card_le_univ ((cf univ A) ∪ (cf univ B))) _
  have h1 := aux Q R
  have h2 := aux P (fun i => Q i ∧ R i)
  omega

lemma cardCover {V : Type*} {m : ℕ} (X : Fin m → Set V) (v : V)
    (h : (16-1)*m ≤ 16 * Set.ncard {i : Fin m | v ∈ X i}) :
    15*m ≤ 16*(cf univ (fun i => v ∈ X i)).card := by
  classical
  have he : Set.ncard {i : Fin m | v ∈ X i} = (cf univ (fun i => v ∈ X i)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp [cf]
  rw [he] at h
  exact h

lemma nonemptyInd {W : Type*} [Finite W] [Nonempty W] (G : SimpleGraph W) {I : Finset W}
    (hI : G.IsMaximumIndepSet I) : Nonempty I := by
  classical
  obtain ⟨w⟩ := ‹Nonempty W›
  have hs : G.IsIndepSet (↑({w} : Finset W) : Set W) := by simp
  have h := hI.2 _ hs
  have hp : 0 < I.card := by simpa using h
  obtain ⟨v,hv⟩ := card_pos.mp hp
  exact ⟨⟨v,hv⟩⟩

end OMAFrag

open OMAFrag

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_12424.main := by
  classical
  intro C hf
  obtain ⟨f,hf⟩ := hf
  refine ⟨18 * f 16, ?_⟩
  intro n G hG S hS
  suffices hex : ∃ v : S, ((G.induce S).induce ((G.induce S).neighborSet v)).indepNum ≤ 18 * f 16 by
    obtain ⟨v,hv⟩ := hex
    exact ⟨v.val,v.property,localBound G S v (18 * f 16) hv⟩
  by_contra! hn
  let H := G.induce S
  have : Nonempty S := ⟨⟨hS.choose,hS.choose_spec⟩⟩
  obtain ⟨I,hI⟩ := H.maximumIndepSet_exists
  have : Nonempty I := nonemptyInd H hI
  obtain ⟨m,X,hm,hX,hdec⟩ := hf 16 (by decide) n G hG
  let q := 18 * f 16 + 1
  have hq (v : I) : q ≤ (H.induce (H.neighborSet v.val)).indepNum := hn v.val
  obtain ⟨j,g,hw⟩ := witnesses H I hI q hq
  let P (i : Fin m) (a : I × Fin q) : Prop :=
    a.1.val.val ∈ X i ∧ (j a.1 a.2).val ∈ X i ∧ (g a.1 a.2).val.val ∈ X i
  refine countSamples hm (by dsimp [q]; omega) P ?_ ?_
  · intro a
    exact keepsTriple (fun i => a.1.val.val ∈ X i) (fun i => (j a.1 a.2).val ∈ X i)
      (fun i => (g a.1 a.2).val.val ∈ X i) (cardCover X _ (hX _)) (cardCover X _ (hX _)) (cardCover X _ (hX _))
  · intro i
    obtain ⟨t,T,b,ht,hco,he,hcap⟩ := restrict (hdec i) (Function.Embedding.subtype S)
    exact sample (Y := {v : S | v.val ∈ X i}) ht (by dsimp [q]; omega) hco he hcap I hI.1 j g hw