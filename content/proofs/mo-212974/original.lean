import OMAStatements.S_mo_212974

-- Problem: mo-212974
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- The extra lifting test is the fold of the indiscrete two-point space.
-- It forces topologically indistinguishable points in each fiber to coincide.

open CategoryTheory HomotopicalAlgebra Topology
open OMA.S_mo_212974
open scoped unitInterval

universe u

namespace OMA.Mo212974
noncomputable section

private abbrev W := weakHomotopyEquivalences
private abbrev H := hurewiczFibrations

private lemma continuous_choose {D X Y : Type*} [TopologicalSpace D] [TopologicalSpace X]
    [TopologicalSpace Y] {q : X → Y} (hq : IsInducing q)
    {a : D → X} {b : D → Y} (hb : Continuous b) (eq : ∀ z, q (a z) = b z) :
    Continuous a :=
  hq.continuous_iff.mpr (hb.congr (fun z => (eq z).symm))

private lemma induced_surj_weak {X Y : TopCat.{u}} (q : X ⟶ Y)
    (hq : IsInducing q.hom) (hs : Function.Surjective q.hom) : W q := by
  classical
  let s := fun y => (hs y).choose
  have sq (y) : q.hom (s y) = y := (hs y).choose_spec
  refine ⟨?_, ?_, ?_⟩
  · intro x x'
    constructor
    · rintro ⟨p⟩
      let a : I → X := fun t => if t = 0 then x else if t = 1 then x' else s (p t)
      have e (t : I) : q.hom (a t) = p t := by
        dsimp only [a]
        split_ifs with h h
        · rw [h, p.source]
        · rw [h, p.target]
        · exact sq _
      exact ⟨⟨⟨a, continuous_choose hq p.continuous e⟩, by simp [a], by simp [a]⟩⟩
    · exact fun h => h.map q.hom.continuous
  · intro y
    exact ⟨s y, by rw [sq y]⟩
  · intro n x hn
    constructor
    · intro a b
      constructor
      · rintro ⟨K⟩
        let L : I × (Fin n → I) → X := fun z =>
          if z.1 = 0 then a z.2 else if z.1 = 1 then b z.2
          else if z.2 ∈ Cube.boundary (Fin n) then x else s (K z)
        have e (z : I × (Fin n → I)) : q.hom (L z) = K z := by
          rcases z with ⟨t, z⟩
          dsimp only [L]
          split_ifs with h h hb
          · subst t
            exact (K.apply_zero z).symm
          · subst t
            exact (K.apply_one z).symm
          · exact (K.eq_fst t hb ▸ congrArg q.hom (GenLoop.boundary a z hb)).symm
          · exact sq _
        refine ⟨⟨⟨⟨L, continuous_choose hq K.continuous e⟩, ?_, ?_⟩, ?_⟩⟩
        · intro z
          change L (0, z) = a z
          simp [L]
        · intro z
          change L (1, z) = b z
          simp [L]
        · intro t z hz
          change L (t, z) = a z
          simp [L, hz, GenLoop.boundary a z hz, GenLoop.boundary b z hz]
      · exact fun h => h.comp_continuousMap q.hom
    · intro b
      let a : (Fin n → I) → X := fun z =>
        if z ∈ Cube.boundary (Fin n) then x else s (b z)
      have e (z : Fin n → I) : q.hom (a z) = b z := by
        dsimp only [a]
        split_ifs with h
        · exact (GenLoop.boundary b z h).symm
        · exact sq _
      let l : GenLoop (Fin n) X x := ⟨⟨a, continuous_choose hq b.val.continuous e⟩,
        by intro z hz; simp [a, hz]⟩
      have he : q.hom.comp l.val = b.val := ContinuousMap.ext e
      exact ⟨l, he.symm ▸ ContinuousMap.HomotopicRel.refl _⟩

private lemma cylinder_iff {X Y : TopCat.{u}} (p : X ⟶ Y) :
    H p ↔ ∀ (Z : TopCat.{u}) (a : C(Z, X)) (b : C(Z × I, Y)),
      (∀ z, p.hom (a z) = b (z, 0)) →
      ∃ l : C(Z × I, X), (∀ z, l (z, 0) = a z) ∧ ∀ z, p.hom (l z) = b z := by
  constructor
  · intro h Z a b e
    haveI := h Z
    let sq : CommSq (TopCat.ofHom a) (cylinderInclusion Z) p (TopCat.ofHom b) :=
      ⟨TopCat.ext e⟩
    exact ⟨sq.lift.hom, fun z => congrArg (fun f : Z ⟶ X => f.hom z) sq.fac_left,
      fun z => congrArg (fun f : TopCat.of (Z × I) ⟶ Y => f.hom z) sq.fac_right⟩
  · intro h Z
    constructor
    intro a b sq
    obtain ⟨l, hl, hp⟩ := h Z a.hom b.hom (fun z =>
      congrArg (fun f : Z ⟶ Y => f.hom z) sq.w)
    exact ⟨⟨TopCat.ofHom l, TopCat.ext hl, TopCat.ext hp⟩⟩

private lemma hurewicz_comp {X Y Z : TopCat.{u}} {p : X ⟶ Y} {q : Y ⟶ Z}
    (hp : H p) (hq : H q) : H (p ≫ q) := by
  apply (cylinder_iff _).mpr
  intro T a b e
  obtain ⟨c, c0, hc⟩ := (cylinder_iff q).mp hq T (p.hom.comp a) b e
  obtain ⟨d, d0, hd⟩ := (cylinder_iff p).mp hp T a c (fun z => (c0 z).symm)
  exact ⟨d, d0, fun z => (congrArg q.hom (hd z)).trans (hc z)⟩

private def TwoPt := ULift.{u} Bool

private instance : TopologicalSpace TwoPt.{u} := ⊤
private instance : IndiscreteTopology TwoPt.{u} := ⟨rfl⟩

private abbrev Two : TopCat.{u} := TopCat.of TwoPt.{u}
private abbrev One : TopCat.{u} := TopCat.of (ULift.{u} Unit)

private def fold : Two.{u} ⟶ One.{u} :=
  TopCat.ofHom (ContinuousMap.const TwoPt.{u} (ULift.up ()))

private lemma indiscrete_two : ∀ (a b : Two.{u}), Inseparable a b := Inseparable.all

private lemma fiberT0_iff {X Y : TopCat.{u}} (p : X ⟶ Y) :
    HasLiftingProperty fold p ↔
    ∀ x x' : X, Inseparable x x' → p.hom x = p.hom x' → x = x' := by
  constructor
  · intro hp x x' h e
    let a : Two.{u} ⟶ X := TopCat.ofHom
      ⟨fun b => if b.down then x' else x,
        (continuous_congr_of_inseparable (g := fun _ => x) (by
          intro b
          split_ifs
          · exact h.symm
          · rfl)).mpr continuous_const⟩
    let b : One.{u} ⟶ Y := TopCat.ofHom (ContinuousMap.const _ (p.hom x))
    let sq : CommSq a fold p b := ⟨by
      apply TopCat.ext
      intro c
      change p.hom (if c.down then x' else x) = p.hom x
      split_ifs <;> simp [e]⟩
    letI := hp
    have h₁ := congrArg (fun f : Two.{u} ⟶ X => f.hom (ULift.up false)) sq.fac_left
    have h₂ := congrArg (fun f : Two.{u} ⟶ X => f.hom (ULift.up true)) sq.fac_left
    exact h₁.symm.trans h₂
  · intro hp
    constructor
    intro a b sq
    let x := a.hom (ULift.up false)
    have e (z : Two.{u}) : a.hom z = x := by
      apply hp
      · exact (indiscrete_two z _).map a.hom.continuous
      · exact (congrArg (fun f : Two.{u} ⟶ Y => f.hom z) sq.w).trans
          (congrArg (fun f : Two.{u} ⟶ Y => f.hom (ULift.up false)) sq.w).symm
    refine ⟨⟨TopCat.ofHom (ContinuousMap.const _ x), TopCat.ext (fun z => (e z).symm), ?_⟩⟩
    apply TopCat.ext
    intro z
    have hz : z = ULift.up () := Subsingleton.elim _ _
    exact hz.symm ▸ congrArg (fun f : Two.{u} ⟶ Y => f.hom (ULift.up false)) sq.w

private lemma fold_hurewicz : H fold.{u} := by
  apply (cylinder_iff _).mpr
  intro Z a b _
  exact ⟨a.comp ContinuousMap.fst, fun _ => rfl, fun _ => Subsingleton.elim _ _⟩

private lemma fold_weak : W fold.{u} :=
  induced_surj_weak _ ⟨by
    change (⊤ : TopologicalSpace TwoPt.{u}) = TopologicalSpace.induced fold.hom (inferInstance : TopologicalSpace (ULift.{u} Unit))
    have he : (inferInstance : TopologicalSpace (ULift.{u} Unit)) = ⊤ := Subsingleton.elim _ _
    rw [he, induced_top]⟩ (fun x => ⟨ULift.up false, Subsingleton.elim _ _⟩)

private lemma fold_not_mixed : ¬mixedCofibrations fold.{u} := by
  intro h
  have e := (fiberT0_iff fold.{u}).mp (h _ ⟨fold_hurewicz, fold_weak⟩)
    (ULift.up false) (ULift.up true) (indiscrete_two _ _) rfl
  cases e

private def newFib : MorphismProperty TopCat.{u} :=
  fun _ _ p => H p ∧ HasLiftingProperty fold p

private lemma fold_new_cof : (newFib ⊓ W).llp fold.{u} := by
  intro X Y p hp
  exact hp.1.2

private lemma mixed_lt_new : mixedCofibrations < (newFib ⊓ W).llp (C := TopCat.{u}) :=
  lt_of_le_not_ge (fun _ _ _ h _ _ p hp => h p ⟨hp.1.1, hp.2⟩)
    (fun h => fold_not_mixed (h _ fold_new_cof))

private lemma fiber_separate {X Y : TopCat.{u}} (p : X ⟶ Y) (hp : H p) :
    Nonempty ((newFib.llp ⊓ W).MapFactorizationData newFib p) := by
  let m : X → SeparationQuotient X × Y := fun x => (SeparationQuotient.mk x, p.hom x)
  have hm : Continuous m := SeparationQuotient.continuous_mk.prodMk p.hom.continuous
  let Q := TopCat.of (Set.range m)
  let q : X ⟶ Q := TopCat.ofHom ⟨fun x => ⟨m x, x, rfl⟩, hm.subtype_mk _⟩
  let r : Q ⟶ Y := TopCat.ofHom ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩
  have sur (z : Q) : ∃ x, q.hom x = z := by
    obtain ⟨x, e⟩ := z.property
    exact ⟨x, Subtype.ext e⟩
  have ind : IsInducing q.hom :=
    IsInducing.of_comp q.hom.continuous (g := fun z : Q => z.val.1)
      (continuous_fst.comp continuous_subtype_val) SeparationQuotient.isInducing_mk
  let s : C(Q, X) := ⟨fun z => (sur z).choose,
    continuous_choose ind continuous_id (fun z => (sur z).choose_spec)⟩
  have sr (z : Q) : q.hom (s z) = z := (sur z).choose_spec
  refine ⟨⟨Q, q, r, TopCat.ext (fun _ => rfl), ⟨?_, induced_surj_weak _ ind sur⟩, ⟨?_, ?_⟩⟩⟩
  · intro A B v hv
    constructor
    intro a b sq
    let l := TopCat.ofHom (a.hom.comp s)
    have e (x : X) : a.hom (s (q.hom x)) = a.hom x := by
      apply (fiberT0_iff _).mp hv.2
      · apply Inseparable.map _ a.hom.continuous
        apply ind.inseparable_iff.mp
        rw [sr]
      · exact (congrArg (fun f : X ⟶ B => f.hom (s (q.hom x))) sq.w).trans
          (by
            change b.hom (q.hom (s (q.hom x))) = v.hom (a.hom x)
            rw [sr]
            exact (congrArg (fun f : X ⟶ B => f.hom x) sq.w).symm)
    exact ⟨⟨l, TopCat.ext e, TopCat.ext (fun z => by
      change v.hom (a.hom (s z)) = b.hom z
      simpa only [TopCat.hom_comp, ContinuousMap.comp_apply, sr] using
        congrArg (fun f : X ⟶ B => f.hom (s z)) sq.w)⟩⟩
  · apply (cylinder_iff _).mpr
    intro Z a b e
    obtain ⟨k, k0, hk⟩ := (cylinder_iff _).mp hp Z (s.comp a) b (fun z => by
      change r.hom (q.hom (s (a z))) = b (z, 0)
      rw [sr]
      exact e z)
    exact ⟨q.hom.comp k, fun z => by simp [k0, sr], hk⟩
  · apply (fiberT0_iff _).mpr
    intro z z' hz e
    exact Subtype.ext (Prod.ext ((hz.map
      (continuous_fst.comp continuous_subtype_val)).eq) e)

private lemma paste_two {A B D Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D] [TopologicalSpace Y] (i : A → D) (j : B → D)
    (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j)
    (cover : ∀ d, d ∈ Set.range i ∨ d ∈ Set.range j)
    (a : C(A, Y)) (b : C(B, Y)) (agree : ∀ x y, i x = j y → a x = b y) :
    ∃ f : C(D, Y), (∀ x, f (i x) = a x) ∧ ∀ y, f (j y) = b y := by
  classical
  let f : D → Y := fun d => if h : d ∈ Set.range i then a h.choose
    else b ((cover d).resolve_left h).choose
  have fi (x : A) : f (i x) = a x := by
    unfold f
    rw [dif_pos (Set.mem_range_self x)]
    exact congrArg a (hi.isEmbedding.injective (Set.mem_range_self x).choose_spec)
  have fj (y : B) : f (j y) = b y := by
    unfold f
    split_ifs with h
    · exact agree _ _ h.choose_spec
    · exact congrArg b (hj.isEmbedding.injective ((cover (j y)).resolve_left h).choose_spec)
  refine ⟨⟨f, continuous_iff_isClosed.mpr fun S hS => ?_⟩, fi, fj⟩
  have e : f ⁻¹' S = i '' (a ⁻¹' S) ∪ j '' (b ⁻¹' S) := by
    ext d
    constructor
    · intro hd
      rcases cover d with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl ⟨x, by simpa [fi] using hd, rfl⟩
      · exact Or.inr ⟨y, by simpa [fj] using hd, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · simpa [fi] using hx
      · simpa [fj] using hy
  exact e ▸ (hi.isClosedMap _ (hS.preimage a.continuous)).union
    (hj.isClosedMap _ (hS.preimage b.continuous))

private abbrev Cub (J : Type*) := J → I

private lemma boundary_closed (J : Type*) [Finite J] : IsClosed (Cube.boundary J) := by
  have e : Cube.boundary J = ⋃ j : J, (fun x : Cub J => x j) ⁻¹' ({0, 1} : Set I) := by
    ext x
    simp [Cube.boundary]
  rw [e]
  exact isClosed_iUnion_of_finite fun j => (isClosed_singleton.union isClosed_singleton).preimage (continuous_apply j)

private def front {D : Type*} (S : Set D) : Set (I × D) :=
  {z | z.1 = 0 ∨ z.2 ∈ S}

private lemma front_closed {D : Type*} [TopologicalSpace D] {S : Set D} (hS : IsClosed S) :
    IsClosed (front S) :=
  (isClosed_singleton.preimage continuous_fst).union (hS.preimage continuous_snd)

private def sideVal {J : Type*} (i : Option J) (z : I × Cub J) : ℝ :=
  match i with
  | none => 1 - (z.1 : ℝ) / 2
  | some j => |2 * (z.2 j : ℝ) - 1|

private lemma sideVal_cont {J : Type*} (i : Option J) : Continuous (sideVal i) := by
  cases i with
  | none =>
    change Continuous (fun z : I × Cub J => 1 - (z.1 : ℝ) / 2)
    fun_prop
  | some j =>
    change Continuous (fun z : I × Cub J => |2 * (z.2 j : ℝ) - 1|)
    fun_prop

private def sidesMax {J : Type*} [Fintype J] (z : I × Cub J) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty (α := Option J)) (fun i => sideVal i z)

private lemma sidesMax_cont {J : Type*} [Fintype J] :
    Continuous (sidesMax (J := J)) :=
  Continuous.finset_sup'_apply _ (fun i _ => sideVal_cont i)

private lemma sideVal_le {J : Type*} [Fintype J] (i : Option J) (z : I × Cub J) :
    sideVal i z ≤ sidesMax z := Finset.le_sup' (fun j => sideVal j z) (Finset.mem_univ i)

private lemma sidesMax_le_one {J : Type*} [Fintype J] (z : I × Cub J) :
    sidesMax z ≤ 1 := by
  apply Finset.sup'_le
  intro i hi
  cases i with
  | none =>
    have h := z.1.2.1
    dsimp [sideVal]
    linarith
  | some i =>
    have h := (z.2 i).2
    dsimp [sideVal]
    exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma sidesMax_pos {J : Type*} [Fintype J] (z : I × Cub J) :
    0 < sidesMax z := by
  have e := sideVal_le none z
  have h := z.1.2.2
  dsimp [sideVal] at e
  linarith

private def cubFrontAux {J : Type*} [Fintype J] (z : I × Cub J) : I × Cub J :=
  (⟨2 + ((z.1 : ℝ) - 2) / sidesMax z, by
    have hp := sidesMax_pos z
    have ht := z.1.2.2
    have e := sideVal_le none z
    dsimp [sideVal] at e
    constructor
    · change 0 ≤ 2 + _
      have h := (le_div_iff₀ hp).mpr (show (-2 : ℝ) * sidesMax z ≤ (z.1 : ℝ) - 2 by linarith)
      linarith
    · change 2 + _ ≤ 1
      have h := (div_le_iff₀ hp).mpr (show (z.1 : ℝ) - 2 ≤ (-1) * sidesMax z by
        linarith [sidesMax_le_one z])
      linarith⟩,
   fun i => ⟨1/2 + ((z.2 i : ℝ) - 1/2) / sidesMax z, by
     have hp := sidesMax_pos z
     have e := abs_le.mp (show |2 * (z.2 i : ℝ) - 1| ≤ sidesMax z from sideVal_le (some i) z)
     have h₁ := (le_div_iff₀ hp).mpr (show (-1/2 : ℝ) * sidesMax z ≤ (z.2 i : ℝ) - 1/2 by linarith [e.1])
     have h₂ := (div_le_iff₀ hp).mpr (show (z.2 i : ℝ) - 1/2 ≤ (1/2 : ℝ) * sidesMax z by linarith [e.2])
     exact ⟨by change 0 ≤ 1/2 + _; linarith, by change 1/2 + _ ≤ 1; linarith⟩⟩)

private lemma cubFront_mem {J : Type*} [Fintype J] (z : I × Cub J) :
    cubFrontAux z ∈ front (Cube.boundary J) := by
  obtain ⟨j, -, e⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Option J)) (fun i => sideVal i z)
  change sidesMax z = sideVal j z at e
  have hp := sidesMax_pos z
  cases j with
  | none =>
    left
    apply Subtype.ext
    change 2 + ((z.1 : ℝ) - 2) / sidesMax z = 0
    have h := (div_eq_iff hp.ne').mpr (show (z.1 : ℝ) - 2 = (-2) * sidesMax z by
      dsimp [sideVal] at e
      linarith)
    linarith
  | some i =>
    right
    refine ⟨i, ?_⟩
    dsimp [sideVal] at e
    by_cases h : 0 ≤ 2 * (z.2 i : ℝ) - 1
    · right
      apply Subtype.ext
      change 1/2 + ((z.2 i : ℝ) - 1/2) / sidesMax z = 1
      rw [abs_of_nonneg h] at e
      have := (div_eq_iff hp.ne').mpr (show (z.2 i : ℝ) - 1/2 = (1/2) * sidesMax z by linarith)
      linarith
    · left
      apply Subtype.ext
      change 1/2 + ((z.2 i : ℝ) - 1/2) / sidesMax z = 0
      rw [abs_of_neg (lt_of_not_ge h)] at e
      have := (div_eq_iff hp.ne').mpr (show (z.2 i : ℝ) - 1/2 = (-1/2) * sidesMax z by linarith)
      linarith

private lemma cubFront_fix {J : Type*} [Fintype J] (z : I × Cub J)
    (hz : z ∈ front (Cube.boundary J)) : cubFrontAux z = z := by
  have h : sidesMax z = 1 := by
    apply le_antisymm (sidesMax_le_one z)
    rcases hz with h | ⟨i, hi | hi⟩
    · simpa [sideVal, h] using sideVal_le none z
    · have h := sideVal_le (some i) z
      norm_num [sideVal, hi] at h
      exact h
    · have h := sideVal_le (some i) z
      norm_num [sideVal, hi] at h
      exact h
  apply Prod.ext
  · apply Subtype.ext
    change 2 + ((z.1 : ℝ) - 2) / sidesMax z = z.1
    rw [h, div_one]
    ring
  · funext i
    apply Subtype.ext
    change 1/2 + ((z.2 i : ℝ) - 1/2) / sidesMax z = z.2 i
    rw [h, div_one]
    ring

private def cubFrontRet {J : Type*} [Fintype J] : C(I × Cub J, front (Cube.boundary J)) :=
  ⟨fun z => ⟨cubFrontAux z, cubFront_mem z⟩, by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_const.add ((continuous_subtype_val.comp continuous_fst).sub continuous_const |>.div
        sidesMax_cont fun z => (sidesMax_pos z).ne')
    · apply continuous_pi
      intro i
      apply Continuous.subtype_mk
      exact continuous_const.add (((continuous_subtype_val.comp (continuous_apply i)).comp continuous_snd).sub
        continuous_const |>.div sidesMax_cont fun z => (sidesMax_pos z).ne')⟩

private structure FrontRet {D : Type*} [TopologicalSpace D] (S : Set D) where
  closed : IsClosed S
  ret : C(I × D, front S)
  fixPt : ∀ (z : front S), ret z.val = z

private def cubHEP (J : Type*) [Fintype J] : FrontRet (Cube.boundary J) :=
  ⟨boundary_closed J, cubFrontRet, fun z => Subtype.ext (cubFront_fix _ z.property)⟩

private lemma bottom_closedEmb {D : Type*} [TopologicalSpace D] :
    IsClosedEmbedding (fun x : D => ((0 : I), x)) := by
  refine ⟨isEmbedding_prodMkRight _, ?_⟩
  have e : Set.range (fun x : D => ((0 : I), x)) = Prod.fst ⁻¹' ({0} : Set I) := by
    ext ⟨t, x⟩
    simp only [Set.mem_range, Prod.mk.injEq, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h, _⟩ => h.symm, fun h => ⟨x, h.symm, rfl⟩⟩
  rw [e]
  exact isClosed_singleton.preimage continuous_fst

private lemma front_extend {D Y : Type*} [TopologicalSpace D] [TopologicalSpace Y]
    {S : Set D} (R : FrontRet S) (a : C(D, Y)) (b : C(I × S, Y))
    (e : ∀ x : S, a x.val = b (0, x)) :
    ∃ F : C(I × D, Y), (∀ x, F (0, x) = a x) ∧ ∀ t (x : S), F (t, x.val) = b (t, x) := by
  let i : D → front S := fun x => ⟨(0, x), Or.inl rfl⟩
  let j : I × S → front S := fun z => ⟨(z.1, z.2.val), Or.inr z.2.property⟩
  have hi : IsClosedEmbedding i := IsClosedEmbedding.of_comp IsEmbedding.subtypeVal bottom_closedEmb
  have hj : IsClosedEmbedding j := IsClosedEmbedding.of_comp IsEmbedding.subtypeVal
    (IsClosedEmbedding.id.prodMap (IsClosedEmbedding.subtypeVal R.closed))
  obtain ⟨h, h₀, hS⟩ := paste_two i j hi hj
    (fun ⟨⟨t, x⟩, hx⟩ => by
      rcases hx with h | h
      · left; exact ⟨x, Subtype.ext (Prod.ext h.symm rfl)⟩
      · exact Or.inr ⟨(t, ⟨x, h⟩), rfl⟩)
    a b (fun x ⟨t, y⟩ eq => by
      have eq' : ((0 : I), x) = (t, y.val) := congrArg Subtype.val eq
      have ht := (congrArg Prod.fst eq').symm
      change t = 0 at ht
      subst t
      exact (congrArg a (congrArg Prod.snd eq')).trans (e y))
  refine ⟨h.comp R.ret, ?_, ?_⟩
  · intro x
    change h (R.ret (i x).val) = a x
    rw [R.fixPt, h₀]
  · intro t x
    change h (R.ret (j (t, x)).val) = b (t, x)
    rw [R.fixPt, hS]

private def full {D : Type*} (S : Set D) : Set (I × D) :=
  {z | z.1 = 0 ∨ z.1 = 1 ∨ z.2 ∈ S}

private def optionCub (J : Type*) : Cub (Option J) ≃ₜ I × Cub J where
  toFun f := (f none, fun j => f (some j))
  invFun z j := match j with
    | none => z.1
    | some k => z.2 k
  left_inv f := by funext j; cases j <;> rfl
  right_inv z := rfl
  continuous_toFun := (continuous_apply none).prodMk (continuous_pi fun _ => continuous_apply _)
  continuous_invFun := continuous_pi fun j => by
    cases j
    · exact continuous_fst
    · exact (continuous_apply _).comp continuous_snd

private lemma optionCub_boundary {J : Type*} (a : Cub (Option J)) :
    a ∈ Cube.boundary (Option J) ↔ optionCub J a ∈ full (Cube.boundary J) := by
  constructor
  · rintro ⟨i, h⟩
    cases i with
    | none => exact h.imp_right Or.inl
    | some i => exact Or.inr (Or.inr ⟨i, h⟩)
  · rintro (h | h | ⟨i, h⟩)
    · exact ⟨none, Or.inl h⟩
    · exact ⟨none, Or.inr h⟩
    · exact ⟨some i, h⟩

private def FrontRet.transport {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {S : Set A} {T : Set B} (R : FrontRet S) (e : A ≃ₜ B)
    (he : ∀ x, x ∈ S ↔ e x ∈ T) : FrontRet T := by
  have h (y : B) : e.symm y ∈ S ↔ y ∈ T := by simpa only [e.apply_symm_apply] using he (e.symm y)
  let m := (Homeomorph.refl I).prodCongr e
  let j : C(front S, front T) :=
    ⟨fun z => ⟨m z.val, z.property.imp id (he z.val.2).mp⟩,
      (m.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨by
    have eq : T = e.symm ⁻¹' S := Set.ext fun y => (h y).symm
    rw [eq]
    exact R.closed.preimage e.symm.continuous, j.comp (R.ret.comp (⟨m.symm, m.symm.continuous⟩)), ?_⟩
  intro z
  have hz : m.symm z.val ∈ front S := z.property.imp id (h z.val.2).mpr
  change j (R.ret (m.symm z.val)) = z
  rw [R.fixPt ⟨m.symm z.val, hz⟩]
  exact Subtype.ext (m.apply_symm_apply z.val)

private def fullCubHEP (J : Type*) [Fintype J] : FrontRet (full (Cube.boundary J)) :=
  (cubHEP (Option J)).transport (optionCub J) optionCub_boundary

private def nextCub (n : ℕ) : Cub (Fin (n+1)) ≃ₜ I × Cub (Fin n) :=
  (Homeomorph.piCongrLeft (Y := fun _ => I) (finSuccEquiv n)).trans (optionCub _)

private lemma nextCub_boundary (n : ℕ) (x : Cub (Fin (n+1))) :
    x ∈ Cube.boundary (Fin (n+1)) ↔ nextCub n x ∈ full (Cube.boundary (Fin n)) := by
  change _ ↔ optionCub (Fin n) (fun i => x ((finSuccEquiv n).symm i)) ∈ _
  rw [← optionCub_boundary]
  constructor
  · rintro ⟨j, h⟩
    exact ⟨finSuccEquiv n j, by simpa using h⟩
  · rintro ⟨j, h⟩
    exact ⟨(finSuccEquiv n).symm j, h⟩

private lemma delay {D Y : Type*} [TopologicalSpace D] [TopologicalSpace Y]
    (d : C(D, I)) (K : C(I × D, Y))
    (fixed : ∀ x, d x = 0 → ∀ t : I, K (t, x) = K (0, x)) :
    ∃ L : C(I × D, Y), (∀ x, L (0, x) = K (0, x)) ∧
      ∀ x, L (d x, x) = K (1, x) := by
  let s : I × D → I := fun z => ⟨min 1 ((z.1 : ℝ) / (d z.2 : ℝ)),
    le_min zero_le_one (div_nonneg z.1.property.1 (d z.2).property.1), min_le_left _ _⟩
  let L : I × D → Y := fun z => K (s z, z.2)
  have hL : Continuous L := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : d z.2 = 0
    · rw [continuousAt_def]
      intro V hV
      obtain ⟨O, hOV, hO, hzO⟩ := mem_nhds_iff.mp hV
      have hzO' (t : I) : K (t, z.2) ∈ O := by
        change K (s z, z.2) ∈ O at hzO
        rwa [fixed _ hz t, ← fixed _ hz (s z)]
      let T : Set (D × I) := (fun z : D × I => K (z.2,z.1)) ⁻¹' O
      have hT : IsOpen T := hO.preimage (K.continuous.comp (continuous_snd.prodMk continuous_fst))
      obtain ⟨U, P, hU, hP, hUz, hPI, hUP⟩ :=
        generalized_tube_lemma (isCompact_singleton (x := z.2)) (isCompact_univ (X := I)) hT
          (by
            rintro ⟨x, t⟩ ⟨hx, -⟩
            have hx' : x = z.2 := Set.mem_singleton_iff.mp hx
            subst x
            exact hzO' t)
      apply Filter.mem_of_superset (continuous_snd.continuousAt.preimage_mem_nhds
        (hU.mem_nhds (hUz rfl)))
      intro w hw
      exact hOV (hUP (show (w.2, s w) ∈ U ×ˢ P from ⟨hw, hPI (Set.mem_univ _)⟩))
    · have hs : ContinuousAt s z := by
        have hb : (d z.2 : ℝ) ≠ 0 := fun h => hz (Subtype.ext h)
        apply (IsInducing.subtypeVal.continuousAt_iff).mpr
        exact continuousAt_const.min
          ((continuous_subtype_val.comp continuous_fst).continuousAt.div
            ((continuous_subtype_val.comp d.continuous).comp continuous_snd).continuousAt hb)
      exact K.continuous.continuousAt.comp (hs.prodMk continuous_snd.continuousAt)
  refine ⟨⟨L, hL⟩, ?_, ?_⟩
  · intro x
    have e : s (0, x) = 0 := Subtype.ext (by simp [s])
    change K (s (0, x), x) = _
    rw [e]
  · intro x
    change K (s (d x, x), x) = _
    by_cases hx : d x = 0
    · rw [fixed _ hx, fixed _ hx 1]
    · have e : s (d x, x) = 1 := Subtype.ext (by
        have hb : (d x : ℝ) ≠ 0 := fun h => hx (Subtype.ext h)
        change min 1 ((d x : ℝ) / (d x : ℝ)) = 1
        simp [hb])
      rw [e]

private def CHLP (D : Type*) [TopologicalSpace D] {X Y : TopCat.{u}} (p : X ⟶ Y) : Prop :=
  ∀ (a : C(D, X)) (b : C(I × D, Y)), (∀ x, p.hom (a x) = b (0, x)) →
    ∃ l : C(I × D, X), (∀ x, l (0, x) = a x) ∧ ∀ z, p.hom (l z) = b z

private lemma cylCHLP {X Y : TopCat.{u}} {p : X ⟶ Y} (hp : H p)
    (D : TopCat.{u}) : CHLP D p := by
  intro a b eq
  obtain ⟨l, hl, hp⟩ := (cylinder_iff _).mp hp D a (b.comp ContinuousMap.prodSwap) eq
  exact ⟨l.comp ContinuousMap.prodSwap, hl, fun z => hp z.swap⟩

private lemma cylCHLP_small {X Y : TopCat.{u}} {p : X ⟶ Y} (hp : H p)
    (D : Type) [TopologicalSpace D] : CHLP D p := by
  intro a b eq
  let down : C(ULift.{u} D, D) := ⟨ULift.down, continuous_uliftDown⟩
  let up : C(D, ULift.{u} D) := ⟨ULift.up, Homeomorph.ulift.continuous_symm⟩
  let m := (ContinuousMap.id I).prodMap down
  let j := (ContinuousMap.id I).prodMap up
  obtain ⟨l, hl, hpl⟩ := cylCHLP hp (TopCat.of (ULift.{u} D)) (a.comp down) (b.comp m)
    (fun x => eq x.down)
  exact ⟨l.comp j, fun x => hl (ULift.up x), fun z => hpl (j z)⟩

private lemma lift_delayed {D : Type*} [TopologicalSpace D] {X Y : TopCat.{u}}
    {p : X ⟶ Y} (hp : CHLP D p) (d : C(D, I)) (a : C(D, X)) (K : C(I × D, Y))
    (e : ∀ x, p.hom (a x) = K (0, x))
    (fixed : ∀ x, d x = 0 → ∀ t : I, K (t, x) = K (0, x)) :
    ∃ l : C(D, X), (∀ x, p.hom (l x) = K (1, x)) ∧ ∀ x, d x = 0 → l x = a x := by
  obtain ⟨L, L₀, L₁⟩ := delay d K fixed
  obtain ⟨v, v₀, vp⟩ := hp a L (fun x => (e x).trans (L₀ x).symm)
  refine ⟨v.comp (d.prodMk (ContinuousMap.id D)), fun x => (vp (d x, x)).trans (L₁ x), ?_⟩
  intro x hx
  change v (d x, x) = a x
  rw [hx, v₀]

private def mapLoop {J X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} (a : GenLoop J X x) : GenLoop J Y (f x) :=
  ⟨f.comp a.val, fun z hz => congrArg f (GenLoop.boundary a z hz)⟩

private lemma weak_deform {X Y : TopCat.{u}} (i : X ⟶ Y) (r : C(Y, X))
    (hr : ∀ x, r (i.hom x) = x) (K : C(I × Y, Y))
    (K₀ : ∀ y, K (0, y) = i.hom (r y)) (K₁ : ∀ y, K (1, y) = y)
    (fixPt : ∀ t x, K (t, i.hom x) = i.hom x) : W i := by
  refine ⟨fun x x' => ⟨fun h => by simpa [hr] using h.map r.continuous,
    fun h => h.map i.hom.continuous⟩, ?_, ?_⟩
  · intro y
    exact ⟨r y, ⟨⟨K.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I y)),
      K₀ y, K₁ y⟩⟩⟩
  · intro n x hn
    constructor
    · intro a b
      have ea : (r.comp i.hom).comp a.val = a.val := ContinuousMap.ext (fun z => hr (a z))
      have eb : (r.comp i.hom).comp b.val = b.val := ContinuousMap.ext (fun z => hr (b z))
      refine ⟨fun h => ?_, fun h => h.comp_continuousMap i.hom⟩
      have h' := h.comp_continuousMap r
      change ContinuousMap.HomotopicRel ((r.comp i.hom).comp a.val) ((r.comp i.hom).comp b.val) _ at h'
      simpa only [GenLoop.Homotopic, ea, eb] using h'
    · intro b
      have eb : r (i.hom x) = x := hr x
      let a : GenLoop (Fin n) X x := ⟨r.comp b.val, fun z hz =>
        (congrArg r (GenLoop.boundary b z hz)).trans eb⟩
      let M : C(I × Cub (Fin n), Y) :=
        K.comp ((ContinuousMap.id I).prodMap b.val)
      refine ⟨a, ⟨⟨⟨M, fun z => K₀ (b z), fun z => K₁ (b z)⟩, ?_⟩⟩⟩
      intro t z hz
      change K (t, b z) = i.hom (r (b z))
      rw [GenLoop.boundary b z hz, eb, fixPt]

open scoped NNReal

-- Moore path factorization, with the deformation obtained by truncating paths.
-- See Barthel and Riehl, On the construction of functorial factorizations for model categories, 2013.
private abbrev Moore {X Y : TopCat.{u}} (f : X ⟶ Y) :=
  {z : X × ℝ≥0 × C(ℝ, Y) //
    (∀ v : ℝ, v ≤ 0 → z.2.2 v = f.hom z.1) ∧
    (∀ v : ℝ, (z.2.1 : ℝ) ≤ v → z.2.2 v = z.2.2 z.2.1)}

private def mooreIn {X Y : TopCat.{u}} (f : X ⟶ Y) : X ⟶ TopCat.of (Moore f) :=
  TopCat.ofHom ⟨fun x => ⟨(x, 0, ContinuousMap.const ℝ (f.hom x)), by simp⟩, by
    apply Continuous.subtype_mk
    exact continuous_id.prodMk (continuous_const.prodMk
      ((ContinuousMap.continuous_const' (X := ℝ) (Y := Y)).comp f.hom.continuous))⟩

private def mooreOut {X Y : TopCat.{u}} (f : X ⟶ Y) : TopCat.of (Moore f) ⟶ Y :=
  TopCat.ofHom ⟨fun z => z.val.2.2 z.val.2.1, by fun_prop⟩

private def mooreTrunc {X Y : TopCat.{u}} {f : X ⟶ Y} (t : I) (z : Moore f) : ℝ≥0 :=
  let a : ℝ≥0 := ⟨t.val, t.property.1⟩
  a * z.val.2.1

private lemma mooreTrunc_cont {X Y : TopCat.{u}} {f : X ⟶ Y} :
    Continuous (fun z : I × Moore f => mooreTrunc z.1 z.2) := by
  unfold mooreTrunc
  fun_prop

private def mooreShort {X Y : TopCat.{u}} {f : X ⟶ Y} (t : I) (z : Moore f) : C(ℝ, Y) :=
  z.val.2.2.comp ⟨fun s => min s (mooreTrunc t z : ℝ), continuous_id.min continuous_const⟩

private def mooreHom {X Y : TopCat.{u}} (f : X ⟶ Y) : C(I × Moore f, Moore f) :=
  ⟨fun z => ⟨(z.2.val.1, mooreTrunc z.1 z.2, mooreShort z.1 z.2), by
    constructor
    · intro v hv
      apply z.2.property.1
      exact (min_le_left _ _).trans hv
    · intro v hv
      change z.2.val.2.2 (min v _) = z.2.val.2.2 (min (mooreTrunc z.1 z.2 : ℝ) _)
      rw [min_eq_right hv, min_self]⟩, by
    apply Continuous.subtype_mk
    apply Continuous.prodMk (by fun_prop)
    apply Continuous.prodMk mooreTrunc_cont
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun w : (I × Moore f) × ℝ =>
      w.1.2.val.2.2 (min w.2 (mooreTrunc w.1.1 w.1.2 : ℝ)))
    unfold mooreTrunc
    fun_prop⟩

private lemma mooreHom_zero {X Y : TopCat.{u}} (f : X ⟶ Y) (z : Moore f) :
    mooreHom f (0, z) = (mooreIn f).hom z.val.1 := by
  apply Subtype.ext
  refine Prod.ext (by rfl) ?_
  have e : mooreTrunc (0 : I) z = 0 := zero_mul _
  apply Prod.ext e
  ext s
  change z.val.2.2 (min s (mooreTrunc (0 : I) z : ℝ)) = f.hom z.val.1
  rw [e]
  exact z.property.1 _ (min_le_right _ _)

private lemma mooreHom_one {X Y : TopCat.{u}} (f : X ⟶ Y) (z : Moore f) :
    mooreHom f (1, z) = z := by
  apply Subtype.ext
  refine Prod.ext (by rfl) ?_
  have e : mooreTrunc (1 : I) z = z.val.2.1 := by
    change (1 : ℝ≥0) * z.val.2.1 = z.val.2.1
    simp
  apply Prod.ext e
  ext s
  change z.val.2.2 (min s (mooreTrunc (1 : I) z : ℝ)) = z.val.2.2 s
  rw [e]
  by_cases h : s ≤ (z.val.2.1 : ℝ)
  · rw [min_eq_left h]
  · rw [min_eq_right (le_of_not_ge h), z.property.2 s (le_of_not_ge h)]

private lemma moore_len_zero {X Y : TopCat.{u}} (f : X ⟶ Y) (z : Moore f)
    (h : z.val.2.1 = 0) : z = (mooreIn f).hom z.val.1 := by
  apply Subtype.ext
  refine Prod.ext (by rfl) ?_
  apply Prod.ext h
  ext s
  change z.val.2.2 s = f.hom z.val.1
  by_cases hs : s ≤ 0
  · exact z.property.1 s hs
  · have he : (z.val.2.1 : ℝ) = 0 := congrArg NNReal.toReal h
    rw [z.property.2 s (by rw [he]; exact le_of_not_ge hs)]
    simpa only [he] using z.property.1 0 le_rfl

private lemma mooreHom_fix {X Y : TopCat.{u}} (f : X ⟶ Y) (t : I) (x : X) :
    mooreHom f (t, (mooreIn f).hom x) = (mooreIn f).hom x := by
  apply Subtype.ext
  refine Prod.ext (by rfl) ?_
  apply Prod.ext
  · exact mul_zero (⟨t.val, t.property.1⟩ : ℝ≥0)
  · ext s
    rfl

private def mooreDial {X Y : TopCat.{u}} (f : X ⟶ Y) : C(Moore f, I) :=
  ⟨fun z => ⟨min 1 (z.val.2.1 : ℝ), le_min zero_le_one NNReal.zero_le_coe, min_le_left _ _⟩, by fun_prop⟩

private lemma mooreDial_zero {X Y : TopCat.{u}} (f : X ⟶ Y) (z : Moore f)
    (h : mooreDial f z = 0) : z.val.2.1 = 0 := by
  have e : min 1 (z.val.2.1 : ℝ) = 0 := congrArg Subtype.val h
  apply NNReal.eq
  rcases min_choice (1 : ℝ) (z.val.2.1 : ℝ) with h₁ | h₂
  · linarith
  · exact h₂.symm.trans e

private def appendTime (t : I) (l : ℝ≥0) (s : ℝ) : I :=
  ⟨min (t : ℝ) (max 0 (s - l)), le_min t.property.1 (le_max_left _ _),
    (min_le_left _ _).trans t.property.2⟩

private lemma appendTime_cont :
    Continuous (fun p : I × ℝ≥0 × ℝ => appendTime p.1 p.2.1 p.2.2) := by
  unfold appendTime
  fun_prop

private lemma appendTime_eq (t : I) (l : ℝ≥0) (s : ℝ)
    (h : (l : ℝ) + (t : ℝ) ≤ s) : appendTime t l s = t := by
  apply Subtype.ext
  change min (t : ℝ) (max 0 (s - l)) = t.val
  exact min_eq_left ((show (t : ℝ) ≤ s - l by linarith).trans (le_max_right _ _))

private lemma appendTime_zero (t : I) (l : ℝ≥0) : appendTime t l l = 0 :=
  Subtype.ext (by simp [appendTime, min_eq_right t.property.1])

private lemma appendTime_tzero (l : ℝ≥0) (s : ℝ) : appendTime 0 l s = 0 :=
  Subtype.ext (by simp [appendTime, min_eq_left (le_max_left (0 : ℝ) (s - l))])

private lemma mooreOut_hurewicz {X Y : TopCat.{u}} (f : X ⟶ Y) : H (mooreOut f) := by
  apply (cylinder_iff _).mpr
  intro Z a b e
  let old : C(Z × I, Moore f) := a.comp ContinuousMap.fst
  let len : C(Z × I, ℝ≥0) := ⟨fun z => (old z).val.2.1, by fun_prop⟩
  let tick : C(Z × I, ℝ≥0) := ⟨fun z => ⟨z.2.val, z.2.property.1⟩, by fun_prop⟩
  let newLen : C(Z × I, ℝ≥0) := ⟨fun z => len z + tick z, by fun_prop⟩
  let tail : C((Z × I) × ℝ, I) :=
    ⟨fun w => appendTime w.1.2 (len w.1) w.2,
      appendTime_cont.comp (show Continuous (fun w : (Z × I) × ℝ =>
        (w.1.2, len w.1, w.2)) by fun_prop)⟩
  let F : C((Z × I) × ℝ, Y) := ⟨fun w =>
    if w.2 ≤ (len w.1 : ℝ) then (old w.1).val.2.2 w.2 else b (w.1.1, tail w), by
      apply Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      intro w hw
      have htail : tail w = 0 := by
        change appendTime w.1.2 (len w.1) w.2 = 0
        rw [hw]
        exact appendTime_zero _ _
      rw [hw, htail]
      exact e w.1.1⟩
  have start (z : Z × I) (s : ℝ) (hs : s ≤ 0) : F (z, s) = f.hom (old z).val.1 := by
    change (if s ≤ (len z : ℝ) then _ else _) = _
    rw [if_pos (hs.trans NNReal.zero_le_coe)]
    exact (old z).property.1 s hs
  have value (z : Z × I) (s : ℝ) (hs : (newLen z : ℝ) ≤ s) : F (z, s) = b z := by
    have hh : (len z : ℝ) + (z.2 : ℝ) ≤ s := hs
    change (if s ≤ (len z : ℝ) then _ else _) = _
    split_ifs with h
    · have h' : s = (len z : ℝ) := le_antisymm h (by linarith [z.2.property.1])
      have h0 : z.2 = 0 := Subtype.ext (show (z.2 : ℝ) = 0 by linarith [z.2.property.1])
      rw [h', show z = (z.1, 0) from Prod.ext rfl h0]
      exact e z.1
    · have hv := appendTime_eq z.2 (len z) s hh
      change b (z.1, appendTime z.2 (len z) s) = _
      rw [hv]
  let l : C(Z × I, Moore f) := ⟨fun z => ⟨((old z).val.1, newLen z, F.curry z),
    start z, fun s hs => (value z s hs).trans (value z _ le_rfl).symm⟩, by
      apply Continuous.subtype_mk
      exact (show Continuous (fun z => (old z).val.1) by fun_prop).prodMk
        (newLen.continuous.prodMk F.curry.continuous)⟩
  refine ⟨l, ?_, fun z => value z _ le_rfl⟩
  intro z
  apply Subtype.ext
  refine Prod.ext (by rfl) ?_
  have eh : tick (z, 0) = 0 := rfl
  apply Prod.ext (show newLen (z, 0) = (a z).val.2.1 by simp [newLen, eh, len]; rfl)
  ext s
  change (if s ≤ (len (z, 0) : ℝ) then _ else _) = (a z).val.2.2 s
  split_ifs with h
  · rfl
  · change b (z, appendTime 0 (a z).val.2.1 s) = (a z).val.2.2 s
    rw [appendTime_tzero, (a z).property.2 s (le_of_not_ge h)]
    exact (e z).symm

private lemma mooreIn_llp {X Y : TopCat.{u}} (f : X ⟶ Y) : H.llp (mooreIn f) := by
  intro A B p hp
  constructor
  intro a b sq
  have e (z : Moore f) : p.hom (a.hom z.val.1) = b.hom (mooreHom f (0, z)) := by
    rw [mooreHom_zero]
    exact congrArg (fun m : X ⟶ B => m.hom z.val.1) sq.w
  obtain ⟨l, lp, l₀⟩ := lift_delayed (cylCHLP hp (TopCat.of (Moore f))) (mooreDial f)
    (a.hom.comp ⟨fun z : Moore f => z.val.1, by fun_prop⟩) (b.hom.comp (mooreHom f)) e
    (fun z hz t => by
      have h := moore_len_zero f z (mooreDial_zero f z hz)
      simp only [ContinuousMap.comp_apply, mooreHom_zero]
      rw [← h, h, mooreHom_fix])
  exact ⟨⟨TopCat.ofHom l, TopCat.ext (fun x => l₀ ((mooreIn f).hom x) (Subtype.ext (min_eq_right zero_le_one))),
    TopCat.ext (fun z => (lp z).trans (congrArg b.hom (mooreHom_one f z)))⟩⟩

private lemma mooreIn_weak {X Y : TopCat.{u}} (f : X ⟶ Y) : W (mooreIn f) :=
  weak_deform (mooreIn f) ⟨fun z => z.val.1, by fun_prop⟩ (fun _ => rfl)
    (mooreHom f) (mooreHom_zero f) (mooreHom_one f) (mooreHom_fix f)

private lemma factor_hurewicz : (H.llp ⊓ W).HasFactorization H (C := TopCat.{u}) :=
  ⟨fun f => ⟨⟨_, mooreIn f, mooreOut f, TopCat.ext (fun _ => rfl),
    ⟨mooreIn_llp f, mooreIn_weak f⟩, mooreOut_hurewicz f⟩⟩⟩

private lemma full_paste {D T Y : Type*} [TopologicalSpace D] [TopologicalSpace T]
    [TopologicalSpace Y] {S : Set D} (hS : IsClosed S)
    (a₀ a₁ : C(T × D, Y)) (c : C(T × (I × S), Y))
    (e₀ : ∀ t (x : S), a₀ (t, x.val) = c (t, (0,x)))
    (e₁ : ∀ t (x : S), a₁ (t, x.val) = c (t, (1,x))) :
    ∃ b : C(T × full S, Y),
      (∀ t x, b (t, ⟨(0,x), Or.inl rfl⟩) = a₀ (t,x)) ∧
      (∀ t x, b (t, ⟨(1,x), Or.inr (Or.inl rfl)⟩) = a₁ (t,x)) ∧
      ∀ t s (x : S), b (t, ⟨(s,x.val), Or.inr (Or.inr x.property)⟩) = c (t,(s,x)) := by
  let A₀ : Set (T × full S) := {w | w.2.val.1 = 0}
  let A₁ : Set (T × full S) := {w | w.2.val.1 = 1}
  let B : Set (T × full S) := {w | w.2.val.2 ∈ S}
  have cla₀ : IsClosed A₀ := isClosed_singleton.preimage
    (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  have cla₁ : IsClosed A₁ := isClosed_singleton.preimage
    (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  have clb : IsClosed B := hS.preimage (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  classical
  let f : (T × full S) → Y := fun w =>
    if h₀ : w.2.val.1 = 0 then a₀ (w.1, w.2.val.2)
    else if h₁ : w.2.val.1 = 1 then a₁ (w.1, w.2.val.2)
    else c (w.1, (w.2.val.1, ⟨w.2.val.2, (w.2.property.resolve_left h₀).resolve_left h₁⟩))
  have fa₀ {w : T × full S} (h : w ∈ A₀) : f w = a₀ (w.1, w.2.val.2) := by
    simp [f, show w.2.val.1 = 0 from h]
  have fa₁ {w : T × full S} (h : w ∈ A₁) : f w = a₁ (w.1, w.2.val.2) := by
    simp [f, show w.2.val.1 = 1 from h]
  have fb {w : T × full S} (h : w ∈ B) : f w = c (w.1, (w.2.val.1, ⟨w.2.val.2, h⟩)) := by
    dsimp [f]
    split_ifs with h₀ h₁
    · rw [h₀]; exact e₀ w.1 ⟨w.2.val.2,h⟩
    · rw [h₁]; exact e₁ w.1 ⟨w.2.val.2,h⟩
    · rfl
  refine ⟨⟨f, ?_⟩, fun _ _ => fa₀ rfl, fun _ _ => fa₁ rfl, fun _ _ x => fb x.property⟩
  have ca₀ : ContinuousOn f A₀ :=
    (a₀.continuous.comp (by fun_prop : Continuous (fun w : T × full S => (w.1,w.2.val.2)))).continuousOn.congr
      (fun _ h => fa₀ h)
  have ca₁ : ContinuousOn f A₁ :=
    (a₁.continuous.comp (by fun_prop : Continuous (fun w : T × full S => (w.1,w.2.val.2)))).continuousOn.congr
      (fun _ h => fa₁ h)
  have cb : ContinuousOn f B := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun w : B => c (w.val.1, (w.val.2.val.1, ⟨w.val.2.val.2, w.property⟩))) := by fun_prop
    exact hc.congr (fun w => (fb w.property).symm)
  have cov : A₀ ∪ A₁ ∪ B = Set.univ := by
    apply Set.eq_univ_of_forall
    intro w
    rw [Set.mem_union, Set.mem_union, or_assoc]
    exact w.2.property
  exact continuousOn_univ.mp (cov ▸
    (ca₀.union_of_isClosed ca₁ cla₀ cla₁).union_of_isClosed cb (cla₀.union cla₁) clb)

private def Moving {J X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y)
    (a : GenLoop J X x) (b : GenLoop J X y) : Prop :=
  ∃ K : C(I × Cub J, X), (∀ z, K (0,z) = a z) ∧ (∀ z, K (1,z) = b z) ∧
    ∀ t z, z ∈ Cube.boundary J → K (t,z) = p t

private lemma Moving.exists_end {J X : Type*} [Fintype J] [TopologicalSpace X] {x y : X}
    (p : Path x y) (a : GenLoop J X x) : ∃ b : GenLoop J X y, Moving p a b := by
  let b : C(I × Cube.boundary J, X) := p.toContinuousMap.comp ContinuousMap.fst
  obtain ⟨K, h₀, hb⟩ := front_extend (cubHEP J) a.val b
    (fun z => (GenLoop.boundary a _ z.property).trans p.source.symm)
  have hs (t : I) (z : Cub J) (hz : z ∈ Cube.boundary J) : K (t,z) = p t := hb t ⟨z,hz⟩
  exact ⟨⟨K.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)),
    fun z hz => (hs 1 z hz).trans p.target⟩, K, h₀, fun _ => rfl, hs⟩

private lemma Moving.symm {J X : Type*} [TopologicalSpace X] {x y : X}
    {p : Path x y} {a : GenLoop J X x} {b : GenLoop J X y} (h : Moving p a b) :
    Moving p.symm b a := by
  obtain ⟨K, h₀, h₁, hS⟩ := h
  let M : C(I × Cub J, I × Cub J) := (⟨unitInterval.symm, unitInterval.continuous_symm⟩ : C(I,I)).prodMap (ContinuousMap.id _)
  exact ⟨K.comp M, fun z => by simpa [M] using h₁ z, fun z => by simpa [M] using h₀ z,
    fun t z hz => hS (unitInterval.symm t) z hz⟩

private lemma Moving.map {J X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x y : X}
    {p : Path x y} {a : GenLoop J X x} {b : GenLoop J X y} (h : Moving p a b) (f : C(X,Y)) :
    Moving (p.map f.continuous) (mapLoop f a) (mapLoop f b) := by
  obtain ⟨K, h₀, h₁, hS⟩ := h
  exact ⟨f.comp K, fun z => congrArg f (h₀ z), fun z => congrArg f (h₁ z), fun t z hz => congrArg f (hS t z hz)⟩

private lemma Moving.congr {J X : Type*} [Fintype J] [TopologicalSpace X] {x y : X}
    {p : Path x y} {a a' : GenLoop J X x} {b b' : GenLoop J X y}
    (h : Moving p a b) (h' : Moving p a' b') (e : GenLoop.Homotopic a a') :
    GenLoop.Homotopic b b' := by
  obtain ⟨K, K₀, K₁, KS⟩ := h
  obtain ⟨L, L₀, L₁, LS⟩ := h'
  obtain ⟨E⟩ := e
  let c : C(I × (I × Cube.boundary J), X) := p.toContinuousMap.comp ContinuousMap.fst
  obtain ⟨d, d₀, d₁, dS⟩ := full_paste (boundary_closed J) K L c
    (fun t z => KS t _ z.property) (fun t z => LS t _ z.property)
  have agree (z : full (Cube.boundary J)) : E.toContinuousMap z.val = d (0,z) := by
    rcases z with ⟨⟨s,w⟩,h⟩
    rcases h with h | h | h
    · change s = 0 at h
      subst s
      exact (E.apply_zero w).trans ((K₀ w).symm.trans (d₀ 0 w).symm)
    · change s = 1 at h
      subst s
      exact (E.apply_one w).trans ((L₀ w).symm.trans (d₁ 0 w).symm)
    · exact (E.eq_fst s h).trans ((GenLoop.boundary a w h).trans
        (p.source.symm.trans (dS 0 s ⟨w,h⟩).symm))
  obtain ⟨F, -, FS⟩ := front_extend (fullCubHEP J) E.toContinuousMap d agree
  let T : C(I × Cub J,X) := F.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
  refine ⟨⟨⟨T, fun z => ?_, fun z => ?_⟩, fun t z hz => ?_⟩⟩
  · exact (FS 1 ⟨(0,z),Or.inl rfl⟩).trans ((d₀ 1 z).trans (K₁ z))
  · exact (FS 1 ⟨(1,z),Or.inr (Or.inl rfl)⟩).trans ((d₁ 1 z).trans (L₁ z))
  · exact (FS 1 ⟨(t,z),Or.inr (Or.inr hz)⟩).trans ((dS 1 t ⟨z,hz⟩).trans
      (p.target.trans (GenLoop.boundary b z hz).symm))

private def Good {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (x : X) : Prop :=
  ∀ n : ℕ, 0 < n →
    (∀ a b : GenLoop (Fin n) X x,
      GenLoop.Homotopic (mapLoop f a) (mapLoop f b) ↔ GenLoop.Homotopic a b) ∧
    ∀ b : GenLoop (Fin n) Y (f x), ∃ a : GenLoop (Fin n) X x,
      GenLoop.Homotopic (mapLoop f a) b

private lemma Good.along {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X,Y)} {x y : X} (g : Good f x) (p : Path x y) : Good f y := by
  intro n hn
  obtain ⟨inj,sur⟩ := g n hn
  constructor
  · intro a b
    constructor
    · intro e
      obtain ⟨a',ha⟩ := Moving.exists_end p.symm a
      obtain ⟨b',hb⟩ := Moving.exists_end p.symm b
      exact ha.symm.congr hb.symm ((inj _ _).mp ((ha.map f).congr (hb.map f) e))
    · exact fun e => e.comp_continuousMap f
  · intro b
    obtain ⟨b', hb⟩ := Moving.exists_end (p.map f.continuous).symm b
    obtain ⟨a', ha⟩ := sur b'
    obtain ⟨a, h⟩ := Moving.exists_end p a'
    exact ⟨a, (h.map f).congr (by simpa only [Path.symm_symm] using hb.symm) ha⟩

private lemma Good.comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X,Y)} {g : C(Y,Z)} {x : X} (hf : Good f x) (hg : Good g (f x)) :
    Good (g.comp f) x := by
  intro n hn
  obtain ⟨if',sf⟩ := hf n hn
  obtain ⟨ig,sg⟩ := hg n hn
  refine ⟨fun a b => (ig _ _).trans (if' _ _), ?_⟩
  intro b
  obtain ⟨c,hc⟩ := sg b
  obtain ⟨a,ha⟩ := sf c
  exact ⟨a, (ha.comp_continuousMap g).trans hc⟩

private lemma Good.cancel_right {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : C(X,Y)} {g : C(Y,Z)} {x : X} (hg : Good g (f x))
    (hfg : Good (g.comp f) x) : Good f x := by
  intro n hn
  obtain ⟨ig,sg⟩ := hg n hn
  obtain ⟨ic,sc⟩ := hfg n hn
  refine ⟨fun a b => (ig (mapLoop f a) (mapLoop f b)).symm.trans (ic a b), ?_⟩
  intro b
  obtain ⟨a,ha⟩ := sc (mapLoop g b)
  exact ⟨a, (ig (mapLoop f a) b).mp ha⟩

private lemma Good.cancel_left {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : C(X,Y)} {g : C(Y,Z)} {x : X} (hf : Good f x)
    (hfg : Good (g.comp f) x) : Good g (f x) := by
  intro n hn
  obtain ⟨if',sf⟩ := hf n hn
  obtain ⟨ic,sc⟩ := hfg n hn
  constructor
  · intro a b
    refine ⟨fun e => ?_, fun h => h.comp_continuousMap g⟩
    obtain ⟨a',ha⟩ := sf a
    obtain ⟨b',hb⟩ := sf b
    have eq := (ic a' b').mp ((ha.comp_continuousMap g).trans
      (e.trans (hb.comp_continuousMap g).symm))
    exact ha.symm.trans (((if' a' b').mpr eq).trans hb)
  · intro b
    obtain ⟨a,ha⟩ := sc b
    exact ⟨mapLoop f a,ha⟩

private lemma weak_comp {X Y Z : TopCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : W f) (hg : W g) : W (f ≫ g) := by
  refine ⟨fun a b => (hg.1 _ _).trans (hf.1 a b), ?_, ?_⟩
  · intro z
    obtain ⟨y,hy⟩ := hg.2.1 z
    obtain ⟨x,hx⟩ := hf.2.1 y
    exact ⟨x, (hx.map g.hom.continuous).trans hy⟩
  · intro n x hn
    have e : Good (g.hom.comp f.hom) x := Good.comp
      (fun j hj => hf.2.2 j x hj) (fun j hj => hg.2.2 j (f.hom x) hj)
    exact e n hn

private lemma weak_cancel_right {X Y Z : TopCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : W g) (hfg : W (f ≫ g)) : W f := by
  refine ⟨fun a b => (hg.1 (f.hom a) (f.hom b)).symm.trans (hfg.1 a b), ?_, ?_⟩
  · intro y
    obtain ⟨x,hx⟩ := hfg.2.1 (g.hom y)
    exact ⟨x, (hg.1 _ _).mp hx⟩
  · intro n x hn
    have e : Good f.hom x := Good.cancel_right
      (g := g.hom) (fun j hj => hg.2.2 j (f.hom x) hj) (fun j hj => hfg.2.2 j x hj)
    exact e n hn

private lemma weak_cancel_left {X Y Z : TopCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : W f) (hfg : W (f ≫ g)) : W g := by
  refine ⟨?_, ?_, ?_⟩
  · intro y y'
    refine ⟨fun e => ?_, fun h => h.map g.hom.continuous⟩
    obtain ⟨x,hx⟩ := hf.2.1 y
    obtain ⟨x',hx'⟩ := hf.2.1 y'
    have h := (hfg.1 x x').mp ((hx.map g.hom.continuous).trans
      (e.trans (hx'.map g.hom.continuous).symm))
    exact hx.symm.trans (((hf.1 x x').mpr h).trans hx')
  · intro z
    obtain ⟨x,hx⟩ := hfg.2.1 z
    exact ⟨f.hom x,hx⟩
  · intro n y hn
    obtain ⟨x,⟨p⟩⟩ := hf.2.1 y
    have q : Good g.hom (f.hom x) := Good.cancel_left
      (f := f.hom) (fun j hj => hf.2.2 j x hj) (fun j hj => hfg.2.2 j x hj)
    exact q.along p n hn

private instance weak_two_three : W.HasTwoOutOfThreeProperty (C := TopCat.{u}) where
  comp_mem _ _ := weak_comp
  of_postcomp _ _ := weak_cancel_right
  of_precomp _ _ := weak_cancel_left

private lemma good_retract {X Y U V : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace U] [TopologicalSpace V]
    {f : C(X,Y)} {g : C(U,V)} (a : C(X,U)) (b : C(Y,V)) (c : C(U,X)) (d : C(V,Y))
    (ca : ∀ x, c (a x) = x) (db : ∀ y, d (b y) = y)
    (sq : ∀ x, g (a x) = b (f x)) (sq' : ∀ x, f (c x) = d (g x))
    {x : X} (hg : Good g (a x)) : Good f x := by
  intro n hn
  obtain ⟨ig,sg⟩ := hg n hn
  constructor
  · intro A B
    refine ⟨fun h => ?_, fun h => h.comp_continuousMap f⟩
    have eA : (g.comp a).comp A.val = (b.comp f).comp A.val :=
      ContinuousMap.ext (fun z => sq (A z))
    have eB : (g.comp a).comp B.val = (b.comp f).comp B.val :=
      ContinuousMap.ext (fun z => sq (B z))
    have h' := h.comp_continuousMap b
    change ContinuousMap.HomotopicRel ((b.comp f).comp A.val) ((b.comp f).comp B.val) _ at h'
    have hb : GenLoop.Homotopic (mapLoop g (mapLoop a A)) (mapLoop g (mapLoop a B)) := by
      change ContinuousMap.HomotopicRel ((g.comp a).comp A.val) ((g.comp a).comp B.val) _
      rwa [eA, eB]
    have ha := ((ig (mapLoop a A) (mapLoop a B)).mp hb).comp_continuousMap c
    have caA : (c.comp a).comp A.val = A.val := ContinuousMap.ext (fun z => ca (A z))
    have caB : (c.comp a).comp B.val = B.val := ContinuousMap.ext (fun z => ca (B z))
    change ContinuousMap.HomotopicRel ((c.comp a).comp A.val) ((c.comp a).comp B.val) _ at ha
    simpa only [GenLoop.Homotopic, caA,caB] using ha
  · intro B
    let h : g (a x) = b (f x) := sq x
    let bB : GenLoop (Fin n) V (g (a x)) := ⟨b.comp B.val,
      fun z hz => (congrArg b (GenLoop.boundary B z hz)).trans h.symm⟩
    obtain ⟨A,hA⟩ := sg bB
    let aA : GenLoop (Fin n) X x := ⟨c.comp A.val,
      fun z hz => (congrArg c (GenLoop.boundary A z hz)).trans (ca x)⟩
    have eA : (f.comp c).comp A.val = (d.comp g).comp A.val :=
      ContinuousMap.ext (fun z => sq' (A z))
    have eB : (d.comp b).comp B.val = B.val := ContinuousMap.ext (fun z => db (B z))
    refine ⟨aA, ?_⟩
    have hA' := hA.comp_continuousMap d
    change ContinuousMap.HomotopicRel ((d.comp g).comp A.val) ((d.comp b).comp B.val) _ at hA'
    change ContinuousMap.HomotopicRel ((f.comp c).comp A.val) B.val _
    rwa [eA, ← eB]

private instance weak_retract : W.IsStableUnderRetracts (C := TopCat.{u}) where
  of_retract {X Y U V f g} h hg := by
    let a := h.i.left.hom
    let b := h.i.right.hom
    let c := h.r.left.hom
    let d := h.r.right.hom
    have ca (x : X) : c (a x) = x :=
      congrArg (fun q : Arrow.mk f ⟶ Arrow.mk f => q.left.hom x) h.retract
    have db (x : Y) : d (b x) = x :=
      congrArg (fun q : Arrow.mk f ⟶ Arrow.mk f => q.right.hom x) h.retract
    have sq (x : X) : g.hom (a x) = b (f.hom x) :=
      congrArg (fun q : X ⟶ V => q.hom x) (Arrow.w h.i)
    have sq' (x : U) : f.hom (c x) = d (g.hom x) :=
      congrArg (fun q : U ⟶ Y => q.hom x) (Arrow.w h.r)
    refine ⟨?_, ?_, fun n x hn => good_retract a b c d ca db sq sq' (fun j hj => hg.2.2 j (a x) hj) n hn⟩
    · intro x y
      refine ⟨fun h => ?_, fun h => h.map f.hom.continuous⟩
      have hb : Joined (g.hom (a x)) (g.hom (a y)) := by
        rw [sq, sq]
        exact h.map b.continuous
      simpa only [ca] using ((hg.1 _ _).mp hb).map c.continuous
    · intro y
      obtain ⟨x,hx⟩ := hg.2.1 (b y)
      exact ⟨c x, by rw [sq', ← db y]; exact hx.map d.continuous⟩

private def lerpI (t a b : I) : I :=
  ⟨(1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ), by
    have ha := a.property
    have hb := b.property
    have ht := t.property
    have ht' : 0 ≤ 1-(t:ℝ) := sub_nonneg.mpr ht.2
    exact ⟨add_nonneg (mul_nonneg ht' ha.1) (mul_nonneg ht.1 hb.1),
      by
        have h₀ := mul_le_mul_of_nonneg_left ha.2 ht'
        have h₁ := mul_le_mul_of_nonneg_left hb.2 ht.1
        linarith⟩⟩

private lemma lerpI_cont : Continuous (fun z : I × I × I => lerpI z.1 z.2.1 z.2.2) := by
  unfold lerpI
  fun_prop

private lemma lerpI_zero (a b : I) : lerpI 0 a b = a := Subtype.ext (by simp [lerpI])
private lemma lerpI_one (a b : I) : lerpI 1 a b = b := Subtype.ext (by simp [lerpI])
private lemma lerpI_same (t a : I) : lerpI t a a = a := Subtype.ext (by dsimp [lerpI]; ring)

private def lerpCub {J : Type*} (t : I) (a b : I × Cub J) : I × Cub J :=
  (lerpI t a.1 b.1, fun j => lerpI t (a.2 j) (b.2 j))

private lemma lerpCub_zero {J : Type*} (a b : I × Cub J) : lerpCub 0 a b = a :=
  Prod.ext (lerpI_zero _ _) (funext fun _ => lerpI_zero _ _)
private lemma lerpCub_one {J : Type*} (a b : I × Cub J) : lerpCub 1 a b = b :=
  Prod.ext (lerpI_one _ _) (funext fun _ => lerpI_one _ _)
private lemma lerpCub_same {J : Type*} (t : I) (a : I × Cub J) : lerpCub t a a = a :=
  Prod.ext (lerpI_same _ _) (funext fun _ => lerpI_same _ _)

private lemma lerpCub_cont {J : Type*} :
    Continuous (fun z : I × (I × Cub J) × (I × Cub J) => lerpCub z.1 z.2.1 z.2.2) := by
  apply Continuous.prodMk
  · exact lerpI_cont.comp (show Continuous (fun z : I × (I × Cub J) × (I × Cub J) =>
      (z.1,z.2.1.1,z.2.2.1)) by fun_prop)
  · apply continuous_pi
    intro j
    exact lerpI_cont.comp (show Continuous (fun z : I × (I × Cub J) × (I × Cub J) =>
      (z.1,z.2.1.2 j,z.2.2.2 j)) by fun_prop)

private def cubDial (J : Type*) [Fintype J] : C(I × Cub J,I) :=
  ⟨fun z => ⟨1 - sidesMax z, sub_nonneg.mpr (sidesMax_le_one z), by linarith [sidesMax_pos z]⟩,
    (continuous_const.sub sidesMax_cont).subtype_mk _⟩

private lemma cubDial_zero {J : Type*} [Fintype J] (z : I × Cub J) :
    cubDial J z = 0 ↔ z ∈ front (Cube.boundary J) := by
  have e : cubDial J z = 0 ↔ sidesMax z = 1 := by
    constructor
    · intro h
      have eq : 1 - sidesMax z = 0 := congrArg Subtype.val h
      linarith
    · intro h
      exact Subtype.ext (by change 1 - sidesMax z = 0; rw [h, sub_self])
  rw [e]
  constructor
  · intro h
    obtain ⟨j, -, eq⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Option J)) (fun i => sideVal i z)
    change sidesMax z = sideVal j z at eq
    rw [h] at eq
    cases j with
    | none =>
      exact Or.inl (Subtype.ext (show (z.1 : ℝ) = 0 by dsimp [sideVal] at eq; linarith))
    | some j =>
      right
      change 1 = |2 * (z.2 j : ℝ) - 1| at eq
      rcases (abs_eq (zero_le_one : (0:ℝ) ≤ 1)).mp eq.symm with h | h
      · exact ⟨j, Or.inr (Subtype.ext (show (z.2 j : ℝ) = 1 by linarith))⟩
      · exact ⟨j, Or.inl (Subtype.ext (show (z.2 j : ℝ) = 0 by linarith))⟩
  · intro h
    apply le_antisymm (sidesMax_le_one z)
    rcases h with h | ⟨i, h | h⟩
    · simpa [sideVal, h] using sideVal_le none z
    · have he := sideVal_le (some i) z
      norm_num [sideVal, h] at he
      exact he
    · have he := sideVal_le (some i) z
      norm_num [sideVal, h] at he
      exact he

private def RelCHLP {D : Type*} [TopologicalSpace D] {X Y : TopCat.{u}}
    (S : Set D) (p : X ⟶ Y) : Prop :=
  ∀ (a : C(D,X)) (b : C(I × S,X)) (K : C(I × D,Y)),
    (∀ x, p.hom (a x) = K (0,x)) →
    (∀ t (x : S), p.hom (b (t,x)) = K (t,x.val)) →
    (∀ x : S, a x.val = b (0,x)) →
    ∃ L : C(I × D,X), (∀ x, L (0,x) = a x) ∧
      (∀ t (x : S), L (t,x.val) = b (t,x)) ∧ ∀ z, p.hom (L z) = K z

private lemma relative_cub {J : Type} [Fintype J] {X Y : TopCat.{u}}
    {p : X ⟶ Y} (hp : H p) : RelCHLP (Cube.boundary J) p := by
  intro a b K ea eb e
  obtain ⟨L, L₀, LS⟩ := front_extend (cubHEP J) a b e
  let r : C(I × Cub J, I × Cub J) := ⟨fun z => (cubFrontRet z).val,
    continuous_subtype_val.comp cubFrontRet.continuous⟩
  have rh (z : I × Cub J) : r z ∈ front (Cube.boundary J) := (cubFrontRet z).property
  have fix (z : I × Cub J) (hz : z ∈ front (Cube.boundary J)) : r z = z := cubFront_fix z hz
  let R : C(I × (I × Cub J), I × Cub J) := ⟨fun w => lerpCub w.1 (r w.2) w.2,
    lerpCub_cont.comp (show Continuous (fun w : I × (I × Cub J) => (w.1,r w.2,w.2)) by fun_prop)⟩
  have eq (z : I × Cub J) : p.hom ((L.comp r) z) = (K.comp R) (0,z) := by
    change p.hom (L (r z)) = K (lerpCub 0 (r z) z)
    rw [lerpCub_zero]
    have he := rh z
    generalize hq : r z = q at he ⊢
    rcases q with ⟨t,x⟩
    rcases he with ht | hx
    · change t = 0 at ht
      subst t
      rw [L₀]
      exact ea x
    · rw [LS t ⟨x,hx⟩]
      exact eb t ⟨x,hx⟩
  obtain ⟨F, FY, F₀⟩ := lift_delayed (cylCHLP_small hp (I × Cub J))
    (cubDial J) (L.comp r) (K.comp R) eq (fun z hz t => by
      change K (lerpCub t (r z) z) = K (lerpCub 0 (r z) z)
      rw [fix z ((cubDial_zero z).mp hz), lerpCub_same, lerpCub_zero])
  have hF (z : I × Cub J) (hz : z ∈ front (Cube.boundary J)) : F z = L z := by
    simpa only [ContinuousMap.comp_apply, fix z hz] using F₀ z ((cubDial_zero z).mpr hz)
  exact ⟨F, fun x => (hF (0,x) (Or.inl rfl)).trans (L₀ x),
    fun t x => (hF (t,x.val) (Or.inr x.property)).trans (LS t x),
    fun z => (FY z).trans (congrArg K (lerpCub_one (r z) z))⟩

private lemma RelCHLP.transport {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {X Y : TopCat.{u}} {p : X ⟶ Y} {S : Set A} {T : Set B} (h : RelCHLP S p)
    (e : A ≃ₜ B) (he : ∀ x, x ∈ S ↔ e x ∈ T) : RelCHLP T p := by
  let E : C(A,B) := ⟨e, e.continuous⟩
  let E' : C(B,A) := ⟨e.symm,e.symm.continuous⟩
  let F : C(S,T) := ⟨fun x => ⟨e x.val,(he _).mp x.property⟩, by fun_prop⟩
  intro a b K ea eb eq
  obtain ⟨L,L₀,LS,LY⟩ := h (a.comp E) (b.comp ((ContinuousMap.id I).prodMap F))
    (K.comp ((ContinuousMap.id I).prodMap E))
    (fun x => ea (e x)) (fun t x => eb t (F x)) (fun x => eq (F x))
  refine ⟨L.comp ((ContinuousMap.id I).prodMap E'), ?_, ?_, ?_⟩
  · intro x
    simpa [E,E'] using L₀ (e.symm x)
  · intro t x
    have hx : e.symm x.val ∈ S := (he _).mpr (by simpa using x.property)
    have ex : F ⟨e.symm x.val,hx⟩ = x := Subtype.ext (e.apply_symm_apply x.val)
    have H : L (t,e.symm x.val) = b (t,F ⟨e.symm x.val,hx⟩) := LS t ⟨e.symm x.val,hx⟩
    rw [ex] at H
    exact H
  · intro ⟨t,x⟩
    simpa [E,E'] using LY (t,e.symm x)

private lemma relative_full {J : Type} [Fintype J] {X Y : TopCat.{u}}
    {p : X ⟶ Y} (hp : H p) : RelCHLP (full (Cube.boundary J)) p :=
  (relative_cub (J := Option J) hp).transport (optionCub J) optionCub_boundary

private def DiskLift {D : Type*} [TopologicalSpace D] {X Y : TopCat.{u}}
    (S : Set D) (p : X ⟶ Y) : Prop :=
  ∀ (a : C(S,X)) (b : C(D,Y)), (∀ z : S, p.hom (a z) = b z.val) →
    ∃ F : C(D,X), (∀ z : S, F z.val = a z) ∧ ∀ z, p.hom (F z) = b z

private def cubRLP : MorphismProperty TopCat.{u} :=
  fun _ _ p => ∀ n : ℕ, DiskLift (Cube.boundary (Fin n)) p

private lemma DiskLift.transport {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {X Y : TopCat.{u}} {p : X ⟶ Y} {S : Set A} {T : Set B} (h : DiskLift S p)
    (e : A ≃ₜ B) (he : ∀ x, x ∈ S ↔ e x ∈ T) : DiskLift T p := by
  let E : C(A,B) := ⟨e, e.continuous⟩
  let E' : C(B,A) := ⟨e.symm,e.symm.continuous⟩
  let F : C(S,T) := ⟨fun x => ⟨e x.val,(he _).mp x.property⟩, by fun_prop⟩
  intro a b eq
  obtain ⟨L,LS,LY⟩ := h (a.comp F) (b.comp E) (fun x => eq (F x))
  refine ⟨L.comp E', ?_, ?_⟩
  · intro x
    have hx : e.symm x.val ∈ S := (he _).mpr (by simpa using x.property)
    have ex : F ⟨e.symm x.val,hx⟩ = x := Subtype.ext (e.apply_symm_apply x.val)
    have H : L (e.symm x.val) = a (F ⟨e.symm x.val,hx⟩) := LS ⟨e.symm x.val,hx⟩
    rw [ex] at H
    exact H
  · intro x
    simpa [E,E'] using LY (e.symm x)

private lemma lift_full_of_cub {X Y : TopCat.{u}} {p : X ⟶ Y} (hp : cubRLP p) (n : ℕ) :
    DiskLift (full (Cube.boundary (Fin n))) p :=
  (hp (n+1)).transport (nextCub n) (nextCub_boundary n)

private lemma reduce_square {D : Type*} [TopologicalSpace D] {X Y : TopCat.{u}} {p : X ⟶ Y}
    {S : Set D} (R : FrontRet S) (h : RelCHLP S p)
    (a : C(S,X)) (b : C(D,Y)) (e : ∀ z : S, p.hom (a z) = b z.val)
    (A : C(I × S,X)) (A₀ : ∀ z, A (0,z) = a z)
    (cont : ∀ B : C(I × D,Y), (∀ z, B (0,z) = b z) →
      (∀ t (z : S), B (t,z.val) = p.hom (A (t,z))) →
      ∃ L : C(D,X), (∀ z : S, L z.val = A (1,z)) ∧ ∀ z, p.hom (L z) = B (1,z)) :
    ∃ L : C(D,X), (∀ z : S, L z.val = a z) ∧ ∀ z, p.hom (L z) = b z := by
  obtain ⟨B, B₀, BS⟩ := front_extend R b (p.hom.comp A) (fun z => by rw [ContinuousMap.comp_apply,A₀, e])
  obtain ⟨L, LS, LY⟩ := cont B B₀ BS
  let rev : C(I,I) := ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  obtain ⟨F, -, FS, FY⟩ := h L
    (A.comp (rev.prodMap (ContinuousMap.id S))) (B.comp (rev.prodMap (ContinuousMap.id D)))
    (fun z => by simpa [rev] using LY z)
    (fun t z => (BS (unitInterval.symm t) z).symm)
    (fun z => by simpa [rev] using LS z)
  let j : C(D,I × D) := (ContinuousMap.const D 1).prodMk (ContinuousMap.id D)
  exact ⟨F.comp j, fun z => by simpa [rev, j, A₀] using FS 1 z,
    fun z => by simpa [rev,j,B₀] using FY (1,z)⟩

private def botF {D : Type*} (S : Set D) (x : D) : full S := ⟨(0,x),Or.inl rfl⟩
private def topF {D : Type*} (S : Set D) (x : D) : full S := ⟨(1,x),Or.inr (Or.inl rfl)⟩
private def sideF {D : Type*} (S : Set D) (t : I) (x : S) : full S :=
  ⟨(t,x.val),Or.inr (Or.inr x.property)⟩

private lemma full_ind {D : Type*} {S : Set D} {P : full S → Prop}
    (b : ∀ x, P (botF S x)) (t : ∀ x, P (topF S x)) (s : ∀ i x, P (sideF S i x))
    (z : full S) : P z := by
  rcases z with ⟨⟨i,x⟩,h⟩
  rcases h with h | h | h
  · change i = 0 at h
    subst i
    exact b x
  · change i = 1 at h
    subst i
    exact t x
  · exact s i ⟨x,h⟩

private lemma zero_boundary_empty (z : Cube.boundary (Fin 0)) : False := by
  rcases z.property with ⟨i,-⟩
  exact Fin.elim0 i

private lemma cubRLP_weak {X Y : TopCat.{u}} {p : X ⟶ Y} (hp : cubRLP p) : W p := by
  refine ⟨?_, ?_, ?_⟩
  · intro x x'
    refine ⟨?_, fun h => h.map p.hom.continuous⟩
    rintro ⟨P⟩
    let S := Cube.boundary (Fin 0)
    let E : C(Unit × (I × S), X) := ContinuousMap.const _ x
    obtain ⟨a, a₀, a₁, -⟩ := full_paste (boundary_closed (Fin 0))
      (ContinuousMap.const (Unit × Cub (Fin 0)) x)
      (ContinuousMap.const (Unit × Cub (Fin 0)) x') E
      (fun _ z => (zero_boundary_empty z).elim) (fun _ z => (zero_boundary_empty z).elim)
    let A : C(full S,X) := a.comp ((ContinuousMap.const _ ()).prodMk (ContinuousMap.id _))
    let B : C(I × Cub (Fin 0),Y) := P.toContinuousMap.comp ContinuousMap.fst
    have eq (z : full S) : p.hom (A z) = B z.val := by
      apply full_ind (S := S) (P := fun z => p.hom (A z) = B z.val) _ _ _ z
      · intro q
        change p.hom (a ((),botF S q)) = P 0
        exact (congrArg p.hom (a₀ () q)).trans (P.source.symm)
      · intro q
        change p.hom (a ((),topF S q)) = P 1
        exact (congrArg p.hom (a₁ () q)).trans (P.target.symm)
      · exact fun _ z => (zero_boundary_empty z).elim
    obtain ⟨L,LS,-⟩ := lift_full_of_cub hp 0 A B eq
    let q : Cub (Fin 0) := fun i => Fin.elim0 i
    refine ⟨⟨L.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I q)), ?_, ?_⟩⟩
    · exact (LS (botF S q)).trans (a₀ () q)
    · exact (LS (topF S q)).trans (a₁ () q)
  · intro y
    let a : C(Cube.boundary (Fin 0),X) := ⟨fun z => (zero_boundary_empty z).elim,
      continuous_iff_continuousAt.mpr (fun z => (zero_boundary_empty z).elim)⟩
    obtain ⟨L,-,LY⟩ := hp 0 a (ContinuousMap.const _ y) (fun z => (zero_boundary_empty z).elim)
    let q : Cub (Fin 0) := fun i => Fin.elim0 i
    exact ⟨L q, by rw [LY q]; exact Joined.refl y⟩
  · intro n x hn
    constructor
    · intro a b
      refine ⟨?_,fun h => h.comp_continuousMap p.hom⟩
      rintro ⟨K⟩
      let S := Cube.boundary (Fin n)
      let w := (ContinuousMap.const (Unit × (I × S)) x)
      let A := a.val.comp (ContinuousMap.snd : C(Unit × Cub (Fin n),Cub (Fin n)))
      let B := b.val.comp (ContinuousMap.snd : C(Unit × Cub (Fin n),Cub (Fin n)))
      obtain ⟨C, C₀,C₁,CS⟩ := full_paste (boundary_closed (Fin n)) A B w
        (fun _ z => GenLoop.boundary a _ z.property) (fun _ z => GenLoop.boundary b _ z.property)
      let k : C(full S,X) := C.comp ((ContinuousMap.const _ ()).prodMk (ContinuousMap.id _))
      have eq (z : full S) : p.hom (k z) = K z.val := by
        apply full_ind (P := fun z => p.hom (k z) = K z.val) _ _ _ z
        · intro q
          change p.hom (C ((),botF S q)) = K (0,q)
          exact (congrArg p.hom (C₀ () q)).trans (K.apply_zero q).symm
        · intro q
          change p.hom (C ((),topF S q)) = K (1,q)
          exact (congrArg p.hom (C₁ () q)).trans (K.apply_one q).symm
        · intro t q
          change p.hom (C ((),sideF S t q)) = K (t,q.val)
          exact (congrArg p.hom (CS () t q)).trans
            ((congrArg p.hom (GenLoop.boundary a _ q.property)).symm.trans (K.eq_fst t q.property).symm)
      obtain ⟨L,LS,-⟩ := lift_full_of_cub hp n k K.toContinuousMap eq
      refine ⟨⟨⟨L,fun z => ?_,fun z => ?_⟩,fun t z hz => ?_⟩⟩
      · exact (LS (botF S z)).trans (C₀ () z)
      · exact (LS (topF S z)).trans (C₁ () z)
      · exact (LS (sideF S t ⟨z,hz⟩)).trans
          ((CS () t ⟨z,hz⟩).trans (GenLoop.boundary a z hz).symm)
    · intro b
      obtain ⟨L,LS,LY⟩ := hp n (ContinuousMap.const _ x) b.val
        (fun z => (GenLoop.boundary b z.val z.property).symm)
      refine ⟨⟨L,fun z hz => LS ⟨z,hz⟩⟩, ?_⟩
      have e : p.hom.comp L = b.val := ContinuousMap.ext LY
      rw [show (⟨L, fun z hz => LS ⟨z,hz⟩⟩ : GenLoop (Fin n) X x).val = L from rfl, e]
      exact ContinuousMap.HomotopicRel.refl _

private lemma hurewicz_weak_surj {X Y : TopCat.{u}} {p : X ⟶ Y} (hp : H p) (hw : W p) :
    Function.Surjective p.hom := by
  intro y
  obtain ⟨x,⟨P⟩⟩ := hw.2.1 y
  obtain ⟨L,-,LY⟩ := cylCHLP_small hp Unit (ContinuousMap.const _ x)
    (P.toContinuousMap.comp ContinuousMap.fst) (fun _ => P.source.symm)
  exact ⟨L (1,()), (LY (1,())).trans P.target⟩

private lemma horn_deform {J : Type*} [Fintype J] {X : Type*} [TopologicalSpace X]
    (a : C(full (Cube.boundary J),X)) :
    ∃ x : X, ∃ A : C(I × full (Cube.boundary J),X),
      (∀ z, A (0,z) = a z) ∧
      (∀ z, A (1,botF (Cube.boundary J) z) = x) ∧
      ∀ t z, A (1,sideF (Cube.boundary J) t z) = x := by
  let S := Cube.boundary J
  let o : I × Cub J := (0,fun _ => 0)
  let xo := a (botF S o.2)
  let incl : C(front S, full S) := ⟨fun z => ⟨z.val,z.property.imp id Or.inr⟩,by fun_prop⟩
  let A : C(I × front S,X) := a.comp (incl.comp (cubFrontRet.comp
    ⟨fun z => lerpCub z.1 z.2.val o,
      lerpCub_cont.comp (show Continuous (fun z : I × front S => (z.1,z.2.val,o)) by fun_prop)⟩))
  have A₀ (z : front S) : A (0,z) = a (incl z) := by
    change a (incl (cubFrontRet (lerpCub 0 z.val o))) = a (incl z)
    have he : cubFrontRet z.val = z := (cubHEP J).fixPt z
    rw [lerpCub_zero, he]
  have A₁ (z : front S) : A (1,z) = xo := by
    change a (incl (cubFrontRet (lerpCub 1 z.val o))) = xo
    have he : cubFrontRet o = ⟨o, Or.inl rfl⟩ := (cubHEP J).fixPt ⟨o,Or.inl rfl⟩
    rw [lerpCub_one, he]
    rfl
  let sb : C(I × S,X) := A.comp ⟨fun z => (z.1,⟨(1,z.2.val),Or.inr z.2.property⟩), by fun_prop⟩
  let tp : C(Cub J,X) := a.comp ⟨topF S,by
    apply Continuous.subtype_mk
    exact continuous_const.prodMk continuous_id⟩
  obtain ⟨T,T₀,TS⟩ := front_extend (cubHEP J) tp sb (fun z => (A₀ ⟨(1,z.val),Or.inr z.property⟩).symm)
  let b₀ : C(I × Cub J,X) := A.comp ⟨fun z => (z.1,⟨(0,z.2),Or.inl rfl⟩), by fun_prop⟩
  let s : C(I × (I × S),X) := A.comp ⟨fun z => (z.1,⟨(z.2.1,z.2.2.val),Or.inr z.2.2.property⟩),by fun_prop⟩
  obtain ⟨F,F₀,F₁,FS⟩ := full_paste (boundary_closed J) b₀ T s
    (fun _ _ => rfl) (fun t z => TS t z)
  refine ⟨xo,F,?_,fun z => (F₀ 1 z).trans (A₁ ⟨(0,z),Or.inl rfl⟩),
    fun t z => (FS 1 t z).trans (A₁ ⟨(t,z.val),Or.inr z.property⟩)⟩
  apply full_ind
  · exact fun z => (F₀ 0 z).trans (A₀ ⟨(0,z),Or.inl rfl⟩)
  · exact fun z => (F₁ 0 z).trans (T₀ z)
  · exact fun t z => (FS 0 t z).trans (A₀ ⟨(t,z.val),Or.inr z.property⟩)

private lemma normalized_top_null {X Y : TopCat.{u}} {p : X ⟶ Y} (hw : W p) (n : ℕ)
    (a : C(full (Cube.boundary (Fin n)),X)) (b : C(I × Cub (Fin n),Y))
    (e : ∀ z : full (Cube.boundary (Fin n)), p.hom (a z) = b z.val)
    (x : X) (bot : ∀ z, a (botF (Cube.boundary (Fin n)) z) = x)
    (side : ∀ t z, a (sideF (Cube.boundary (Fin n)) t z) = x) :
    ∃ T : C(I × Cub (Fin n),X), (∀ z, T (0,z) = a (topF (Cube.boundary (Fin n)) z)) ∧
      (∀ z, T (1,z) = x) ∧ ∀ t (z : Cube.boundary (Fin n)), T (t,z.val) = x := by
  let S := Cube.boundary (Fin n)
  by_cases h : n = 0
  · subst n
    let z : Cub (Fin 0) := fun i => Fin.elim0 i
    have q : Path (p.hom x) (p.hom (a (topF (Cube.boundary (Fin 0)) z))) :=
      ⟨b.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I z)),
        (e (botF _ z)).symm.trans (congrArg p.hom (bot z)), (e (topF _ z)).symm⟩
    obtain ⟨P⟩ := (hw.1 _ _).mp ⟨q⟩
    exact ⟨P.symm.toContinuousMap.comp ContinuousMap.fst,
      fun w => P.symm.source.trans (congrArg (fun v => a (topF _ v)) (Subsingleton.elim z w)),
      fun _ => P.symm.target, fun _ z => (zero_boundary_empty z).elim⟩
  · let tp : C(Cub (Fin n),X) := a.comp ⟨topF S,by
      exact (continuous_const.prodMk continuous_id).subtype_mk _⟩
    let l : GenLoop (Fin n) X x := ⟨tp, fun z hz => side 1 ⟨z,hz⟩⟩
    let c : GenLoop (Fin n) X x := GenLoop.const
    have E : (p.hom.comp c.val).HomotopicRel (p.hom.comp l.val) S := by
      refine ⟨⟨⟨b,fun z => ?_,fun z => (e (topF S z)).symm⟩,fun t z hz => ?_⟩⟩
      · exact (e (botF S z)).symm.trans (congrArg p.hom (bot z))
      · exact (e (sideF S t ⟨z,hz⟩)).symm.trans (congrArg p.hom (side t ⟨z,hz⟩))
    obtain ⟨T⟩ := (hw.2.2 n x (Nat.pos_of_ne_zero h)).1 l c |>.mp E.symm
    exact ⟨T.toContinuousMap,T.apply_zero,T.apply_one,fun t z => T.eq_snd t z.property⟩

private lemma lift_const_boundary {X Y : TopCat.{u}} {p : X ⟶ Y} (hp : H p) (hw : W p)
    {n : ℕ} (hn : 0 < n)
    (x : X) (b : C(Cub (Fin n),Y))
    (e : ∀ z ∈ Cube.boundary (Fin n), b z = p.hom x) :
    ∃ L : C(Cub (Fin n),X), (∀ z ∈ Cube.boundary (Fin n), L z = x) ∧
      ∀ z, p.hom (L z) = b z := by
  let l : GenLoop (Fin n) Y (p.hom x) := ⟨b,e⟩
  obtain ⟨a,⟨K⟩⟩ := (hw.2.2 n x hn).2 l
  obtain ⟨L,-,LS,LY⟩ := relative_cub hp a.val (ContinuousMap.const _ x) K.toContinuousMap
    (fun z => (K.apply_zero z).symm)
    (fun t z => (e z.val z.property).symm.trans (K.eq_snd t z.property).symm)
    (fun z => GenLoop.boundary a z.val z.property)
  exact ⟨L.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)),
    fun z hz => LS 1 ⟨z,hz⟩, fun z => (LY (1,z)).trans (K.apply_one z)⟩

private lemma hurewicz_weak_cub {X Y : TopCat.{u}} {p : X ⟶ Y} (hp : H p) (hw : W p) : cubRLP p := by
  intro n
  cases n with
  | zero =>
    intro a b _
    let z : Cub (Fin 0) := fun i => Fin.elim0 i
    obtain ⟨x,hx⟩ := hurewicz_weak_surj hp hw (b z)
    exact ⟨ContinuousMap.const _ x, fun w => (zero_boundary_empty w).elim,
      fun w => hx.trans (congrArg b (Subsingleton.elim z w))⟩
  | succ n =>
    let S := Cube.boundary (Fin n)
    have disk : DiskLift (full S) p := by
      intro a b e
      obtain ⟨x,A,A₀,bot,side⟩ := horn_deform a
      apply reduce_square (fullCubHEP (Fin n)) (relative_full hp) a b e A A₀
      intro B _ BS
      let a' : C(full S,X) := A.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
      let b' : C(I × Cub (Fin n),Y) := B.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
      have e' (z : full S) : p.hom (a' z) = b' z.val := (BS 1 z).symm
      obtain ⟨T,T₀,T₁,TS⟩ := normalized_top_null hw n a' b' e' x bot side
      obtain ⟨C,C₀,C₁,CS⟩ := full_paste (boundary_closed (Fin n))
        (ContinuousMap.const (I × Cub (Fin n)) x) T
        (ContinuousMap.const (I × (I × S)) x) (fun _ _ => rfl) (fun t z => TS t z)
      have e₀ : ∀ z, C (0,z) = a' z := by
        apply full_ind
        · exact fun z => (C₀ 0 z).trans (bot z).symm
        · exact fun z => (C₁ 0 z).trans (T₀ z)
        · exact fun t z => (CS 0 t z).trans (side t z).symm
      have e₁ : ∀ z, C (1,z) = x := by
        apply full_ind
        · exact fun z => C₀ 1 z
        · exact fun z => (C₁ 1 z).trans (T₁ z)
        · exact fun t z => CS 1 t z
      apply reduce_square (fullCubHEP (Fin n)) (relative_full hp) a' b' e' C e₀
      intro D _ DS
      let E : C(Cub (Fin (n+1)), I × Cub (Fin n)) := ⟨nextCub n, (nextCub n).continuous⟩
      let F : C(I × Cub (Fin n), Cub (Fin (n+1))) := ⟨(nextCub n).symm, (nextCub n).symm.continuous⟩
      let K : C(Cub (Fin (n+1)),Y) := D.comp ((ContinuousMap.const _ 1).prodMk E)
      have bK (z) (hz : z ∈ Cube.boundary (Fin (n+1))) : K z = p.hom x :=
        (DS 1 ⟨E z,(nextCub_boundary n z).mp hz⟩).trans (congrArg p.hom (e₁ _))
      obtain ⟨L,LS,LY⟩ := lift_const_boundary hp hw (Nat.succ_pos n) x K bK
      have EF (z) : E (F z) = z := (nextCub n).apply_symm_apply z
      refine ⟨L.comp F, ?_, ?_⟩
      · intro z
        have hz : F z.val ∈ Cube.boundary (Fin (n+1)) :=
          (nextCub_boundary n (F z.val)).mpr (by change E (F z.val) ∈ _; rw [EF]; exact z.property)
        exact (LS _ hz).trans (e₁ z).symm
      · intro z
        exact (LY (F z)).trans (congrArg (fun y => D (1,y)) (EF z))
    exact disk.transport (nextCub n).symm (fun z => by
      simpa only [Homeomorph.apply_symm_apply] using (nextCub_boundary n ((nextCub n).symm z)).symm)

private structure Cell {X Y : TopCat.{u}} (p : X ⟶ Y) where
  n : ℕ
  attaching : C(Cube.boundary (Fin n), X)
  down : C(Cub (Fin n), Y)
  comm : ∀ z : Cube.boundary (Fin n), p.hom (attaching z) = down z.val

private def Attach {X Y : TopCat.{u}} (p : X ⟶ Y) : Type u :=
  X ⊕ (Σ s : Cell p, {z : Cub (Fin s.n) // z ∉ Cube.boundary (Fin s.n)})

private def inclOld {X Y : TopCat.{u}} {p : X ⟶ Y} (x : X) : Attach p := Sum.inl x

private def inclNew {X Y : TopCat.{u}} {p : X ⟶ Y}
    (s : Cell p) (z : {z : Cub (Fin s.n) // z ∉ Cube.boundary (Fin s.n)}) : Attach p :=
  Sum.inr ⟨s,z⟩

private def cellMap {X Y : TopCat.{u}} {p : X ⟶ Y} (s : Cell p)
    (z : Cub (Fin s.n)) : Attach p := by
  classical
  exact if h : z ∈ Cube.boundary (Fin s.n) then inclOld (s.attaching ⟨z,h⟩)
    else inclNew s ⟨z,h⟩

private lemma cellMap_bd {X Y : TopCat.{u}} {p : X ⟶ Y} (s : Cell p)
    (z : Cube.boundary (Fin s.n)) :
    cellMap s z.val = inclOld (s.attaching z) := by
  classical
  simp [cellMap,z.property]

private lemma cellMap_int {X Y : TopCat.{u}} {p : X ⟶ Y} (s : Cell p)
    (z : {z : Cub (Fin s.n) // z ∉ Cube.boundary (Fin s.n)}) :
    cellMap s z.val = inclNew s z := by
  classical
  simp [cellMap,z.property]

private abbrev attachPart {X Y : TopCat.{u}} {p : X ⟶ Y} :
    Option (Cell p) → TopologicalSpace (Attach p)
  | none => TopologicalSpace.coinduced inclOld X.str
  | some s => TopologicalSpace.coinduced (cellMap s) inferInstance

private instance {X Y : TopCat.{u}} {p : X ⟶ Y} : TopologicalSpace (Attach p) :=
  ⨆ i, attachPart i

private lemma inclOld_cont {X Y : TopCat.{u}} {p : X ⟶ Y} :
    Continuous (inclOld (p := p)) :=
  continuous_iSup_rng (i := none) continuous_coinduced_rng

private lemma cellMap_cont {X Y : TopCat.{u}} {p : X ⟶ Y} (s : Cell p) :
    Continuous (cellMap s) :=
  continuous_iSup_rng (i := some s) continuous_coinduced_rng

private lemma attach_closed {X Y : TopCat.{u}} {p : X ⟶ Y} {S : Set (Attach p)}
    (h : IsClosed (inclOld ⁻¹' S)) (hc : ∀ s : Cell p, IsClosed (cellMap s ⁻¹' S)) :
    IsClosed S := by
  apply isClosed_iSup_iff.mpr
  intro i
  cases i with
  | none => exact isClosed_coinduced.mpr h
  | some s => exact isClosed_coinduced.mpr (hc s)

private lemma inclOld_closedEmb {X Y : TopCat.{u}} (p : X ⟶ Y) :
    IsClosedEmbedding (inclOld (p := p)) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap inclOld_cont Sum.inl_injective ?_
  intro S hS
  apply attach_closed
  · have hi : Function.Injective (inclOld (p := p)) := Sum.inl_injective
    rwa [Set.preimage_image_eq _ hi]
  · intro s
    have eq : cellMap s ⁻¹' (inclOld '' S) =
        Subtype.val '' (s.attaching ⁻¹' S) := by
      ext z
      classical
      by_cases hz : z ∈ Cube.boundary (Fin s.n)
      · rw [Set.mem_preimage, cellMap_bd s ⟨z,hz⟩]
        constructor
        · rintro ⟨x,hx,he⟩
          exact ⟨⟨z,hz⟩, by change s.attaching ⟨z,hz⟩ ∈ S; rwa [← Sum.inl.inj he], rfl⟩
        · rintro ⟨y,hy,he⟩
          have eq : y = (⟨z,hz⟩ : Cube.boundary (Fin s.n)) := Subtype.ext he
          exact ⟨s.attaching y,hy, congrArg (inclOld ∘ s.attaching) eq⟩
      · rw [Set.mem_preimage, cellMap_int s ⟨z,hz⟩]
        constructor
        · rintro ⟨x,hx,he⟩
          cases he
        · rintro ⟨y,hy,rfl⟩
          exact (hz y.property).elim
    rw [eq]
    exact (IsClosedEmbedding.subtypeVal (boundary_closed (Fin s.n))).isClosedMap _
      (hS.preimage s.attaching.continuous)

private lemma inclNew_closed {X Y : TopCat.{u}} {p : X ⟶ Y} (s : Cell p)
    (z : {z : Cub (Fin s.n) // z ∉ Cube.boundary (Fin s.n)}) :
    IsClosed ({inclNew s z} : Set (Attach p)) := by
  apply attach_closed
  · have e : inclOld ⁻¹' ({inclNew s z} : Set (Attach p)) = ∅ := by
      ext w
      change (Sum.inl w : X ⊕ (Σ c : Cell p, {z : Cub (Fin c.n) // z ∉ Cube.boundary (Fin c.n)})) =
        Sum.inr ⟨s,z⟩ ↔ False
      exact ⟨(fun e => nomatch e), False.elim⟩
    rw [e]
    exact isClosed_empty
  · intro t
    by_cases h : t = s
    · subst t
      have e : cellMap s ⁻¹' ({inclNew s z} : Set (Attach p)) = {z.val} := by
        ext w
        constructor
        · intro hw
          change cellMap s w = inclNew s z at hw
          by_cases h : w ∈ Cube.boundary (Fin s.n)
          · have he := (cellMap_bd s ⟨w,h⟩).symm.trans hw
            cases he
          · have he := (cellMap_int s ⟨w,h⟩).symm.trans hw
            have he' : HEq (⟨w,h⟩ : {z : Cub (Fin s.n) // z ∉ Cube.boundary (Fin s.n)}) z :=
              (Sigma.mk.inj_iff.mp (Sum.inr.inj he)).2
            exact congrArg Subtype.val (eq_of_heq he')
        · intro hw
          change w = z.val at hw
          exact hw.symm ▸ cellMap_int s z
      rw [e]
      exact isClosed_singleton
    · have e : cellMap t ⁻¹' ({inclNew s z} : Set (Attach p)) = ∅ := by
        ext w
        constructor
        · intro hw
          change cellMap t w = inclNew s z at hw
          by_cases ht : w ∈ Cube.boundary (Fin t.n)
          · have he := (cellMap_bd t ⟨w,ht⟩).symm.trans hw
            cases he
          · have he := (cellMap_int t ⟨w,ht⟩).symm.trans hw
            exact (h (congrArg Sigma.fst (Sum.inr.inj he))).elim
        · exact False.elim
      rw [e]
      exact isClosed_empty

private def attachDescFun {X Y : TopCat.{u}} {p : X ⟶ Y} {Z : Type*}
    (a : X → Z) (b : ∀ s : Cell p, Cub (Fin s.n) → Z) : Attach p → Z
  | .inl x => a x
  | .inr ⟨s,z⟩ => b s z.val

private lemma attachDesc_cell {X Y : TopCat.{u}} {p : X ⟶ Y} {Z : Type*}
    (a : X → Z) (b : ∀ s : Cell p, Cub (Fin s.n) → Z)
    (e : ∀ (s : Cell p) (z : Cube.boundary (Fin s.n)), a (s.attaching z) = b s z.val)
    (s : Cell p) (z : Cub (Fin s.n)) : attachDescFun a b (cellMap s z) = b s z := by
  by_cases hz : z ∈ Cube.boundary (Fin s.n)
  · rw [cellMap_bd s ⟨z,hz⟩]
    exact e s ⟨z,hz⟩
  · rw [cellMap_int s ⟨z,hz⟩]
    rfl

private def attachDesc {X Y : TopCat.{u}} {p : X ⟶ Y} {Z : Type*} [TopologicalSpace Z]
    (a : C(X,Z)) (b : ∀ s : Cell p, C(Cub (Fin s.n),Z))
    (e : ∀ (s : Cell p) (z : Cube.boundary (Fin s.n)), a (s.attaching z) = b s z.val) :
    C(Attach p,Z) :=
  ⟨attachDescFun a (fun s => b s), continuous_iSup_dom.mpr fun i => by
    cases i with
    | none => exact continuous_coinduced_dom.mpr a.continuous
    | some s => exact continuous_coinduced_dom.mpr ((b s).continuous.congr (fun z => (attachDesc_cell a _ e s z).symm))⟩

private def stageIn {X Y : TopCat.{u}} (p : X ⟶ Y) : X ⟶ TopCat.of (Attach p) :=
  TopCat.ofHom ⟨inclOld,inclOld_cont⟩

private def stageOut {X Y : TopCat.{u}} (p : X ⟶ Y) : TopCat.of (Attach p) ⟶ Y :=
  TopCat.ofHom (attachDesc p.hom Cell.down Cell.comm)

private lemma stageOut_cell {X Y : TopCat.{u}} {p : X ⟶ Y} (s : Cell p) (z : Cub (Fin s.n)) :
    (stageOut p).hom (cellMap s z) = s.down z := attachDesc_cell p.hom _ Cell.comm s z

private lemma stage_llp {X Y : TopCat.{u}} (p : X ⟶ Y) : cubRLP.llp (stageIn p) := by
  intro U V q hq
  constructor
  intro a b sq
  have lifts (s : Cell p) : ∃ F : C(Cub (Fin s.n),U),
      (∀ z : Cube.boundary (Fin s.n), F z.val = a.hom (s.attaching z)) ∧
      ∀ z, q.hom (F z) = b.hom (cellMap s z) := by
    apply hq s.n (a.hom.comp s.attaching) (b.hom.comp ⟨cellMap s,cellMap_cont s⟩)
    intro z
    change q.hom (a.hom (s.attaching z)) = b.hom (cellMap s z.val)
    rw [cellMap_bd]
    exact congrArg (fun m : X ⟶ V => m.hom (s.attaching z)) sq.w
  let F : ∀ s : Cell p, C(Cub (Fin s.n),U) := fun s => (lifts s).choose
  let L := attachDesc a.hom F (fun s z => ((lifts s).choose_spec.1 z).symm)
  refine ⟨⟨TopCat.ofHom L,TopCat.ext (fun _ => rfl),TopCat.ext ?_⟩⟩
  intro z
  change (X ⊕ (Σ s : Cell p, {z : Cub (Fin s.n) // z ∉ Cube.boundary (Fin s.n)})) at z
  rcases z with x | ⟨s,w⟩
  · exact congrArg (fun m : X ⟶ V => m.hom x) sq.w
  · change q.hom (F s w.val) = b.hom (inclNew s w)
    exact ((lifts s).choose_spec.2 w.val).trans (congrArg b.hom (cellMap_int s w))

open CategoryTheory.Limits in
private lemma seq_map_closed {F : ℕ ⥤ TopCat.{u}}
    (H : ∀ n, IsClosedEmbedding (F.map (homOfLE (Nat.le_succ n))).hom)
    {m n : ℕ} (h : m ≤ n) : IsClosedEmbedding (F.map (homOfLE h)).hom := by
  apply Nat.le_induction (m := m) (P := fun n h => IsClosedEmbedding (F.map (homOfLE h)).hom) _ _ n h
  · have e : homOfLE (show m ≤ m from le_rfl) = 𝟙 m := Subsingleton.elim _ _
    rw [e, F.map_id]
    exact IsClosedEmbedding.id
  · intro n h ih
    have e : homOfLE (h.trans (Nat.le_succ n)) = homOfLE h ≫ homOfLE (Nat.le_succ n) :=
      Subsingleton.elim _ _
    rw [e, Functor.map_comp]
    exact (H n).comp ih

open CategoryTheory.Limits

private lemma seq_ι_eq (F : ℕ ⥤ TopCat.{u}) {m n : ℕ} (h : m ≤ n) (x : F.obj m) :
    (colimit.ι F m).hom x = (colimit.ι F n).hom ((F.map (homOfLE h)).hom x) :=
  (congrArg (fun f : F.obj m ⟶ colimit F => f.hom x) (colimit.w F (homOfLE h))).symm

private lemma seq_ι_emb (F : ℕ ⥤ TopCat.{u})
    (H : ∀ n, IsClosedEmbedding (F.map (homOfLE (Nat.le_succ n))).hom) (n : ℕ) :
    IsClosedEmbedding (colimit.ι F n).hom := by
  have inj (i : ℕ) : Function.Injective (colimit.ι F i).hom := by
    intro x y eq
    obtain ⟨j,f,e⟩ := ((colimit.isColimit F).eq_iff' x y).mp eq
    have h : f = homOfLE (leOfHom f) := Subsingleton.elim _ _
    exact (seq_map_closed H (leOfHom f)).injective (h ▸ e)
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (colimit.ι F n).hom.continuous (inj n) ?_
  intro S hS
  apply (TopCat.isClosed_iff_of_isColimit _ (colimit.isColimit F) _).mpr
  intro m
  change IsClosed ((colimit.ι F m).hom ⁻¹' ((colimit.ι F n).hom '' S))
  rcases le_total n m with h | h
  · have eq : (colimit.ι F m).hom ⁻¹' ((colimit.ι F n).hom '' S) =
        (F.map (homOfLE h)).hom '' S := by
      ext y
      constructor
      · rintro ⟨x,hx,ex⟩
        exact ⟨x, hx, inj m ((seq_ι_eq F h x).symm.trans ex)⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,hx,seq_ι_eq F h x⟩
    rw [eq]
    exact (seq_map_closed H h).isClosedMap _ hS
  · have eq : (colimit.ι F m).hom ⁻¹' ((colimit.ι F n).hom '' S) =
        (F.map (homOfLE h)).hom ⁻¹' S := by
      ext y
      constructor
      · rintro ⟨x,hx,ex⟩
        have e := inj n (ex.trans (seq_ι_eq F h y))
        change (F.map (homOfLE h)).hom y ∈ S
        rwa [← e]
      · intro hy
        exact ⟨_,hy,(seq_ι_eq F h y).symm⟩
    rw [eq]
    exact hS.preimage (F.map (homOfLE h)).hom.continuous

private def seqRange (F : ℕ ⥤ TopCat.{u}) (n : ℕ) : Set ↑(colimit F) :=
  Set.range (colimit.ι F n).hom

private lemma seqRange_mono (F : ℕ ⥤ TopCat.{u}) : Monotone (seqRange F) := by
  intro i j h y hy
  obtain ⟨x,rfl⟩ := hy
  exact ⟨_, (seq_ι_eq F h x).symm⟩

private lemma seq_finite_stage (F : ℕ ⥤ TopCat.{u}) {S : Set ↑(colimit F)}
    (hS : S.Finite) : ∃ n, S ⊆ seqRange F n := by
  refine Set.Finite.induction_on (motive := fun A _ => ∃ n, A ⊆ seqRange F n) S hS
    ⟨0, Set.empty_subset _⟩ ?_
  intro y A _ _ ih
  obtain ⟨n,hn⟩ := ih
  obtain ⟨m,x,eq⟩ := Concrete.colimit_exists_rep F y
  exact ⟨max n m, Set.insert_subset_iff.mpr
    ⟨seqRange_mono F (le_max_right n m) ⟨x,eq⟩, hn.trans (seqRange_mono F (le_max_left n m))⟩⟩

private lemma seq_compact_stage (F : ℕ ⥤ TopCat.{u})
    (H : ∀ n, IsClosedEmbedding (F.map (homOfLE (Nat.le_succ n))).hom)
    (fresh : ∀ n (x : F.obj (n+1)), x ∉ Set.range (F.map (homOfLE (Nat.le_succ n))).hom →
      IsClosed ({x} : Set (F.obj (n+1))))
    {S : Set ↑(colimit F)} (hS : IsCompact S) : ∃ n, S ⊆ seqRange F n := by
  classical
  by_contra h
  have picks (n : ℕ) : ∃ x, x ∈ S ∧ x ∉ seqRange F n :=
    Set.not_subset.mp (not_exists.mp h n)
  choose x inS xout using picks
  have closed_point (y : ↑(colimit F)) (hy : y ∉ seqRange F 0) : IsClosed ({y} : Set ↑(colimit F)) := by
    obtain ⟨n,x,eq⟩ := Concrete.colimit_exists_rep F y
    have hyn : y ∈ seqRange F n := ⟨x,eq⟩
    clear eq x
    induction n with
    | zero => exact (hy hyn).elim
    | succ n ih =>
      by_cases h : y ∈ seqRange F n
      · exact ih h
      · obtain ⟨z,rfl⟩ := hyn
        have hz : z ∉ Set.range (F.map (homOfLE (Nat.le_succ n))).hom := by
          rintro ⟨w,rfl⟩
          exact h ⟨w,seq_ι_eq F (Nat.le_succ n) w⟩
        simpa only [Set.image_singleton] using (seq_ι_emb F H (n+1)).isClosedMap _ (fresh n z hz)
  have cx (i : ℕ) : IsClosed ({x i} : Set ↑(colimit F)) :=
    closed_point _ (fun hx => xout i (seqRange_mono F (Nat.zero_le i) hx))
  let T := Set.range x
  have allClosed (U : Set ↑(colimit F)) (hU : U ⊆ T) : IsClosed U := by
    apply (TopCat.isClosed_iff_of_isColimit _ (colimit.isColimit F) _).mpr
    intro n
    change IsClosed ((colimit.ι F n).hom ⁻¹' U)
    have eq : (colimit.ι F n).hom ⁻¹' U =
        ⋃ i : Fin n, (colimit.ι F n).hom ⁻¹' ({x i.val} ∩ U) := by
      ext z
      constructor
      · intro hz
        obtain ⟨i,hi⟩ := hU hz
        have hin : x i ∈ seqRange F n := ⟨z,hi.symm⟩
        have hlt : i < n := Nat.lt_of_not_ge (fun h => xout i (seqRange_mono F h hin))
        exact Set.mem_iUnion.mpr ⟨⟨i,hlt⟩,⟨hi.symm,hz⟩⟩
      · intro hz
        obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
        exact hi.2
    rw [eq]
    apply isClosed_iUnion_of_finite
    intro i
    apply IsClosed.preimage (colimit.ι F n).hom.continuous
    by_cases hxi : x i.val ∈ U
    · rw [Set.singleton_inter_of_mem hxi]
      exact cx _
    · rw [Set.singleton_inter_of_notMem hxi]
      exact isClosed_empty
  have Tcomp : IsCompact T := hS.of_isClosed_subset (allClosed T (Set.Subset.rfl))
    (by rintro _ ⟨i,rfl⟩; exact inS i)
  have Tdisc : IsDiscrete T := isDiscrete_iff_forall_mem_exists_isClosed.mpr
    (fun U hU => ⟨U,allClosed U hU,Set.inter_eq_left.mpr hU⟩)
  obtain ⟨n,hn⟩ := seq_finite_stage F (Tcomp.finite Tdisc)
  exact xout n (hn (Set.mem_range_self n))

private lemma seq_factor_compact (F : ℕ ⥤ TopCat.{u})
    (H : ∀ n, IsClosedEmbedding (F.map (homOfLE (Nat.le_succ n))).hom)
    (fresh : ∀ n (x : F.obj (n+1)), x ∉ Set.range (F.map (homOfLE (Nat.le_succ n))).hom →
      IsClosed ({x} : Set (F.obj (n+1))))
    {D : Type*} [TopologicalSpace D] [CompactSpace D] (a : C(D,↑(colimit F))) :
    ∃ n, ∃ b : C(D,F.obj n), ∀ d, (colimit.ι F n).hom (b d) = a d := by
  obtain ⟨n,hn⟩ := seq_compact_stage F H fresh (isCompact_range a.continuous)
  have e (d : D) : ∃ x, (colimit.ι F n).hom x = a d := hn (Set.mem_range_self d)
  exact ⟨n,⟨fun d => (e d).choose, continuous_choose (seq_ι_emb F H n).isInducing
    a.continuous (fun d => (e d).choose_spec)⟩,fun d => (e d).choose_spec⟩

private structure Stage (Y : TopCat.{u}) where
  pt : TopCat.{u}
  map : pt ⟶ Y

private def grow {Y : TopCat.{u}} (S : Stage Y) : Stage Y :=
  ⟨TopCat.of (Attach S.map), stageOut S.map⟩

private def stages {X Y : TopCat.{u}} (f : X ⟶ Y) : ℕ → Stage Y
  | 0 => ⟨X,f⟩
  | n+1 => grow (stages f n)

private def stageF {X Y : TopCat.{u}} (f : X ⟶ Y) : ℕ ⥤ TopCat.{u} :=
  Functor.ofSequence (fun n => stageIn (stages f n).map)

private lemma stageF_succ {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    (stageF f).map (homOfLE (Nat.le_succ n)) = stageIn (stages f n).map :=
  Functor.ofSequence_map_homOfLE_succ _ _

private lemma stageF_closed {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    IsClosedEmbedding ((stageF f).map (homOfLE (Nat.le_succ n))).hom := by
  rw [stageF_succ]
  exact inclOld_closedEmb _

private lemma stageF_fresh {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ)
    (z : (stageF f).obj (n+1))
    (h : z ∉ Set.range ((stageF f).map (homOfLE (Nat.le_succ n))).hom) :
    IsClosed ({z} : Set ↑((stageF f).obj (n+1))) := by
  rw [stageF_succ] at h
  change Attach (stages f n).map at z
  change IsClosed ({z} : Set (Attach (stages f n).map))
  change ((_ : TopCat.{u}) : Type u) ⊕ (Σ c : Cell (stages f n).map,
    {z : Cub (Fin c.n) // z ∉ Cube.boundary (Fin c.n)}) at z
  rcases z with z | ⟨c,z⟩
  · exact (h ⟨z,rfl⟩).elim
  · exact inclNew_closed c z

private def stagesTarget {X Y : TopCat.{u}} (f : X ⟶ Y) : Cocone (stageF f) :=
  ⟨Y, NatTrans.ofSequence (fun n => (stages f n).map) (fun n => by
    rw [stageF_succ]
    change stageIn (stages f n).map ≫ stageOut (stages f n).map =
      (stages f n).map ≫ 𝟙 Y
    rw [Category.comp_id]
    exact TopCat.ext (fun _ => rfl))⟩

private lemma seq_llp {F : ℕ ⥤ TopCat.{u}} (P : MorphismProperty TopCat.{u})
    (H : ∀ n, P.llp (F.map (homOfLE (Nat.le_succ n)))) :
    P.llp (colimit.ι F 0) := by
  intro U V q hq
  constructor
  intro a b sq
  let mk : ∀ n, {l : F.obj n ⟶ U // l ≫ q = colimit.ι F n ≫ b} →
      {l : F.obj (n+1) ⟶ U // l ≫ q = colimit.ι F (n+1) ≫ b} := fun n l =>
    let h : CommSq l.val (F.map (homOfLE (Nat.le_succ n))) q (colimit.ι F (n+1) ≫ b) :=
      ⟨by rw [l.property, ← Category.assoc, colimit.w]⟩
    haveI := H n q hq
    ⟨h.lift,h.fac_right⟩
  let lift : ∀ n, {l : F.obj n ⟶ U // l ≫ q = colimit.ι F n ≫ b} :=
    Nat.rec ⟨a,sq.w⟩ mk
  have natural (n : ℕ) : F.map (homOfLE (Nat.le_succ n)) ≫ (lift (n+1)).val =
      (lift n).val ≫ 𝟙 U := by
    let h : CommSq (lift n).val (F.map (homOfLE (Nat.le_succ n))) q (colimit.ι F (n+1) ≫ b) :=
      ⟨by rw [(lift n).property, ← Category.assoc, colimit.w]⟩
    haveI := H n q hq
    rw [Category.comp_id]
    exact h.fac_left
  let d : Cocone F := ⟨U,NatTrans.ofSequence (fun n => (lift n).val) natural⟩
  refine ⟨⟨colimit.desc F d, ?_, ?_⟩⟩
  · exact colimit.ι_desc d 0
  · apply colimit.hom_ext
    intro n
    rw [← Category.assoc, colimit.ι_desc]
    exact (lift n).property

private lemma stages_rlp {X Y : TopCat.{u}} (f : X ⟶ Y) :
    cubRLP (colimit.desc (stageF f) (stagesTarget f)) := by
  intro n a b eq
  letI : CompactSpace (Cube.boundary (Fin n)) :=
    isCompact_iff_compactSpace.mp (boundary_closed (Fin n)).isCompact
  obtain ⟨k,c,hc⟩ := seq_factor_compact (stageF f) (stageF_closed f) (stageF_fresh f) a
  have down_val (k : ℕ) (z : (stageF f).obj k) :
      (colimit.desc (stageF f) (stagesTarget f)).hom ((colimit.ι (stageF f) k).hom z) =
        (stages f k).map.hom z :=
    congrArg (fun g : (stageF f).obj k ⟶ Y => g.hom z) (colimit.ι_desc (stagesTarget f) k)
  let s : Cell (stages f k).map := ⟨n,c,b,fun z =>
    (down_val k (c z)).symm.trans ((congrArg _ (hc z)).trans (eq z))⟩
  let d : C(Cub (Fin n), (stageF f).obj (k+1)) := ⟨cellMap s,cellMap_cont s⟩
  refine ⟨(colimit.ι (stageF f) (k+1)).hom.comp d, ?_, ?_⟩
  · intro z
    have e := seq_ι_eq (stageF f) (Nat.le_succ k) (c z)
    rw [stageF_succ] at e
    change (colimit.ι (stageF f) (k+1)).hom (cellMap s z.val) = a z
    rw [cellMap_bd]
    exact e.symm.trans (hc z)
  · intro z
    exact (down_val (k+1) (d z)).trans (stageOut_cell s z)

private lemma factor_cub : cubRLP.llp.HasFactorization cubRLP (C := TopCat.{u}) := by
  constructor
  intro X Y f
  refine ⟨⟨colimit (stageF f), colimit.ι (stageF f) 0, colimit.desc _ (stagesTarget f),
    colimit.ι_desc (stagesTarget f) 0, seq_llp _ ?_, stages_rlp f⟩⟩
  intro n
  rw [stageF_succ]
  exact stage_llp _

private abbrev NewCof : MorphismProperty TopCat.{u} := (newFib ⊓ W).llp

private lemma factor_newFib {X Y : TopCat.{u}} (f : X ⟶ Y) :
    Nonempty ((newFib.llp ⊓ W).MapFactorizationData newFib f) := by
  obtain ⟨d⟩ := factor_hurewicz.{u}.1 f
  obtain ⟨e⟩ := fiber_separate d.p d.hp
  refine ⟨⟨e.Z, d.i ≫ e.i, e.p, by rw [Category.assoc, e.fac, d.fac],
    ⟨?_, weak_comp d.hi.2 e.hi.2⟩, e.hp⟩⟩
  exact MorphismProperty.comp_mem newFib.llp _ _ (fun _ _ p hp => d.hi.1 p hp.1) e.hi.1

private lemma new_triv_lift {A B X Y : TopCat.{u}} {i : A ⟶ B} {p : X ⟶ Y}
    (hi : NewCof i) (hw : W i) (hp : newFib p) : HasLiftingProperty i p := by
  obtain ⟨d⟩ := factor_newFib i
  have hd : W d.p := weak_cancel_left d.hi.2 (by rwa [d.fac])
  have := hi d.p ⟨d.hp, hd⟩
  have := d.hi.1 p hp
  exact (RetractArrow.ofLeftLiftingProperty d.fac).leftLiftingProperty p

private lemma factor_newCof {X Y : TopCat.{u}} (f : X ⟶ Y) :
    Nonempty (NewCof.MapFactorizationData (newFib ⊓ W) f) := by
  obtain ⟨d⟩ := factor_cub.{u}.1 f
  obtain ⟨e⟩ := factor_newFib d.p
  refine ⟨⟨e.Z, d.i ≫ e.i, e.p, by rw [Category.assoc, e.fac, d.fac], ?_,
    ⟨e.hp, weak_cancel_left e.hi.2 (by rw [e.fac]; exact cubRLP_weak d.hp)⟩⟩⟩
  exact MorphismProperty.comp_mem NewCof _ _
    (fun _ _ p hp => d.hi p (hurewicz_weak_cub hp.1.1 hp.2)) (fun _ _ p hp => e.hi.1 p hp.1)

private abbrev newModel : ModelCategory TopCat.{u} where
  categoryWithFibrations := ⟨newFib⟩
  categoryWithCofibrations := ⟨NewCof⟩
  categoryWithWeakEquivalences := ⟨W⟩
  cm2 := weak_two_three
  cm3a := weak_retract
  cm3b := ⟨fun h hp => ⟨fun Z => by
    have := hp.1 Z
    exact h.rightLiftingProperty (cylinderInclusion Z), by
    have := hp.2
    exact h.rightLiftingProperty fold⟩⟩
  cm3c := MorphismProperty.llp_isStableUnderRetracts _
  cm4a i p hi hw hp := new_triv_lift (i := i) hi.mem hw.mem hp.mem
  cm4b i p hi hp hw := hi.mem p ⟨hp.mem, hw.mem⟩
  cm5a := ⟨fun f => by
    obtain ⟨d⟩ := factor_newFib f
    exact ⟨⟨d.Z, d.i, d.p, d.fac, ⟨fun _ _ p hp => d.hi.1 p hp.1, d.hi.2⟩, d.hp⟩⟩⟩
  cm5b := ⟨factor_newCof⟩

end
end OMA.Mo212974

theorem OMA.solution : type_of% @OMA.S_mo_212974.main := by
  exact ⟨OMA.Mo212974.newModel, rfl, OMA.Mo212974.mixed_lt_new⟩
