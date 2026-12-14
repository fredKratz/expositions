import OMAStatements.S_mo_149912

/-
Crux: Let T = {(a,b,c) ∈ ℂ³ | c ≠ 0 ∧ b² = a²c} with the subspace
analytic topology, U = {(a,b,c) ∈ T | a ≠ 0}, and V = {(a,b,c) ∈ T | a = 0}.
For the inclusions i : U → T and j : V → T and every ℂ-module M, there is
no isomorphism j⁻¹ i₊ ℂ_U ≅ M_V, where i₊ is ordinary sheaf direct image
and subscripts denote constant sheaves. The two branches at (0,0,1) are
interchanged by going once around c = 0. A local section can distinguish
these branches, but the pullback of a global section to the connected space
of pairs (c,s) with s² = c must have equal values at s = 1 and s = −1.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open scoped CategoryTheory.MonObj Topology
open OMA.S_mo_149912

namespace MonodromySheaves

private def lcPresheaf (T : TopCat.{0}) (M : Coeff) : T.Presheaf Coeff where
  obj U := ModuleCat.of ℂ (LocallyConstant (↑U.unop) M)
  map f := ModuleCat.ofHom (LocallyConstant.comapₗ ℂ
    ⟨f.unop, (Opens.isOpenEmbedding_of_le f.unop.le).continuous⟩)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private def locallyConstantSheaf (T : TopCat.{0}) (M : Coeff) : T.Sheaf Coeff := by
  refine ⟨lcPresheaf T M, ?_⟩
  apply (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget Coeff)).2
  letI : TopologicalSpace M := ⊥
  letI : DiscreteTopology M := discreteTopology_bot M
  let Q := TopCat.continuousLocal T M
  have e : lcPresheaf T M ⋙ forget Coeff ≅ TopCat.subpresheafToTypes Q.toPrelocalPredicate :=
    NatIso.ofComponents (fun U =>
      { hom := ↾fun f => by
          change LocallyConstant (↑U.unop) M at f
          exact ⟨f, (IsLocallyConstant.iff_continuous _).mp f.isLocallyConstant⟩
        inv := ↾fun f => ⟨f.1, (IsLocallyConstant.iff_continuous _).mpr f.2⟩
        hom_inv_id := by ext; rfl
        inv_hom_id := by ext; rfl })
      (by intros; ext; rfl)
  exact TopCat.Presheaf.isSheaf_of_iso e.symm (TopCat.subsheafToTypes Q).property

private def constantToLC (T : TopCat.{0}) (M : Coeff) :
    (Functor.const (Opens T)ᵒᵖ).obj M ⟶ lcPresheaf T M where
  app _ := ModuleCat.ofHom (LocallyConstant.constₗ ℂ)
  naturality _ _ _ := by ext; rfl

private lemma lcInjective (T : TopCat.{0}) (M : Coeff) :
    CategoryTheory.Presheaf.IsLocallyInjective (Opens.grothendieckTopology T) (constantToLC T M) := by
  constructor
  intro O u v h x hx
  have e : u = v := congrArg (fun f : LocallyConstant (↑O.unop) M => f ⟨x, hx⟩) h
  subst v
  refine ⟨O.unop, 𝟙 _, ?_, hx⟩
  rfl

private lemma lcSurjective (T : TopCat.{0}) (M : Coeff) :
    CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology T) (constantToLC T M) := by
  apply (TopCat.Presheaf.isLocallySurjective_iff _).2
  intro U f x hx
  change LocallyConstant (↑U) M at f
  let V : Opens T := ⟨Subtype.val '' {y : U | f y = f ⟨x, hx⟩},
    U.isOpenEmbedding'.isOpenMap _ (f.isLocallyConstant {f ⟨x, hx⟩})⟩
  have hVU : V ≤ U := by rintro _ ⟨y, -, rfl⟩; exact y.property
  refine ⟨V, hVU, ⟨f ⟨x,hx⟩, ?_⟩, ⟨⟨x, hx⟩, rfl, rfl⟩⟩
  apply LocallyConstant.ext
  intro y
  obtain ⟨z, hz, hzy⟩ := y.property
  change f ⟨x, hx⟩ = f ⟨y.val, hVU y.property⟩
  simpa only [← hzy] using hz.symm

private def constantLCIso (T : TopCat.{0}) (M : Coeff) :
    constantSheaf T M ≅ locallyConstantSheaf T M := by
  let J := Opens.grothendieckTopology T
  haveI := lcInjective T M
  haveI := lcSurjective T M
  let F := locallyConstantSheaf T M
  let φ := (presheafToSheaf J Coeff).map (constantToLC T M)
  let ψ := (sheafificationAdjunction J Coeff).counit.app F
  haveI hφ : IsIso φ := (J.W_iff _).mp (J.W_of_isLocallyBijective _)
  haveI hψ : IsIso ψ := isIso_sheafificationAdjunction_counit F
  exact (@asIso _ _ _ _ φ hφ) ≪≫ (@asIso _ _ _ _ ψ hψ)

private lemma constantLCIso_factor (T : TopCat.{0}) (M : Coeff) :
    toSheafify (Opens.grothendieckTopology T) _ ≫ (constantLCIso T M).hom.hom =
      constantToLC T M := by
  let J := Opens.grothendieckTopology T
  let F : Sheaf J Coeff := locallyConstantSheaf T M
  let c := (Functor.const (Opens T)ᵒᵖ).obj M
  change toSheafify J c ≫ sheafifyMap J (constantToLC T M) ≫
    ((sheafificationAdjunction J Coeff).counit.app F).hom = constantToLC T M
  rw [sheafificationAdjunction_counit_app_val]
  let E := lcPresheaf T M
  let k : c ⟶ E := constantToLC T M
  have H : CategoryTheory.Presheaf.IsSheaf J E := F.property
  change toSheafify J c ≫ sheafifyMap J k ≫ sheafifyLift J (𝟙 E) H = k
  calc
    _ = toSheafify J c ≫ sheafifyLift J (k ≫ 𝟙 E) H :=
      congrArg (toSheafify J c ≫ ·) (sheafifyMap_sheafifyLift J k (𝟙 E) H)
    _ = k ≫ 𝟙 E := toSheafify_sheafifyLift J _ H
    _ = k := Category.comp_id k

private def lcAlong {B V : TopCat.{0}} (s : B ⟶ V) {M N : Coeff} (L : M →ₗ[ℂ] N) :
    locallyConstantSheaf V M ⟶ (TopCat.Sheaf.pushforward Coeff s).obj (locallyConstantSheaf B N) :=
  ⟨{ app := fun O => ModuleCat.ofHom
        ((LocallyConstant.mapₗ ℂ L).comp (LocallyConstant.comapₗ ℂ
          ⟨fun b : ((Opens.map s).obj O.unop) => ⟨s b, b.property⟩,
            (s.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩))
     naturality := by intros; ext; rfl }⟩

set_option maxHeartbeats 650000 in
private lemma constant_morphism_fiber {B V : TopCat.{0}} [PreconnectedSpace B]
    (s : B ⟶ V) (b₀ : B) (M N : Coeff)
    (φ : constantSheaf V M ⟶ (TopCat.Sheaf.pushforward Coeff s).obj (locallyConstantSheaf B N))
    (O : Opens V) (b b' : (Opens.map s).obj O) (hb : s b = s b')
    (f : (constantSheaf V M).obj.obj (op O)) :
    (show LocallyConstant ((Opens.map s).obj O) N from φ.hom.app (op O) f) b =
      (show LocallyConstant ((Opens.map s).obj O) N from φ.hom.app (op O) f) b' := by
  let J := Opens.grothendieckTopology V
  let φ₀ : (Functor.const (Opens V)ᵒᵖ).obj M ⟶ _ := toSheafify J _ ≫ φ.hom
  let L : M →ₗ[ℂ] N :=
    (LocallyConstant.evalₗ ℂ ⟨b₀, trivial⟩).comp (φ₀.app (op ⊤)).hom
  let ψ := (constantLCIso V M).hom ≫ lcAlong s L
  have he : φ = ψ := by
    apply Sheaf.hom_ext
    apply sheafify_hom_ext J _ _ ((TopCat.Sheaf.pushforward Coeff s).obj
      (locallyConstantSheaf B N)).property
    change φ₀ = toSheafify J _ ≫ (constantLCIso V M).hom.hom ≫ (lcAlong s L).hom
    rw [← Category.assoc (toSheafify J _) (constantLCIso V M).hom.hom (lcAlong s L).hom,
      constantLCIso_factor]
    apply NatTrans.ext
    funext P
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply LocallyConstant.ext
    intro y
    have h := congrArg (fun u => u x) (φ₀.naturality (homOfLE (show P.unop ≤ ⊤ from le_top)).op)
    change (show LocallyConstant ((Opens.map s).obj P.unop) N from φ₀.app P x) y =
      _
    change (show LocallyConstant ((Opens.map s).obj P.unop) N from φ₀.app P x) y = L x
    let u : LocallyConstant ((Opens.map s).obj ⊤) N := φ₀.app (op ⊤) x
    have h' := congrArg (fun z : LocallyConstant ((Opens.map s).obj P.unop) N => z y) h
    change (show LocallyConstant ((Opens.map s).obj P.unop) N from φ₀.app P x) y =
      u ⟨y, trivial⟩ at h'
    let e : C(B, (Opens.map s).obj ⊤) :=
      ⟨fun b => ⟨b, trivial⟩, continuous_id.subtype_mk _⟩
    exact h'.trans ((u.isLocallyConstant.comp_continuous e.continuous).apply_eq_of_preconnectedSpace
      y b₀)
  rw [he]
  change L ((show LocallyConstant O M from (constantLCIso V M).hom.hom.app (op O) f) ⟨s b, b.property⟩) =
    L ((show LocallyConstant O M from (constantLCIso V M).hom.hom.app (op O) f) ⟨s b', b'.property⟩)
  have hs : (⟨s b, b.property⟩ : O) = ⟨s b', b'.property⟩ := Subtype.ext hb
  rw [hs]

end MonodromySheaves
namespace MonodromyRays
open Set


section Basic

variable {B M : Type} [TopologicalSpace B]
variable {Ω : Set (ℝ × B)}

private def positivePart (Ω : Set (ℝ × B)) : Set (ℝ × B) :=
  {p | p ∈ Ω ∧ 0 < p.1}

private def boundaryPart (Ω : Set (ℝ × B)) : Set B := {b | (0, b) ∈ Ω}

private def IsRayValue (f : LocallyConstant (positivePart Ω) M) (b : B) (c : M) : Prop :=
  ∃ δ > (0 : ℝ), ∀ t ∈ Ioo 0 δ, ∃ ht : (t, b) ∈ positivePart Ω, f ⟨(t, b), ht⟩ = c

private lemma rayValue_unique {f : LocallyConstant (positivePart Ω) M} {b : B} {c d : M}
    (hc : IsRayValue f b c) (hd : IsRayValue f b d) : c = d := by
  obtain ⟨δ, hδ, hc⟩ := hc
  obtain ⟨ε, hε, hd⟩ := hd
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 (lt_min hδ hε)
  obtain ⟨_, htc⟩ := hc t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  obtain ⟨_, htd⟩ := hd t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  exact htc.symm.trans htd

private lemma rayRectangle (hΩ : IsOpen Ω) {b : B} (hb : b ∈ boundaryPart Ω) :
    ∃ V : Set B, IsOpen V ∧ b ∈ V ∧
      ∃ δ > (0 : ℝ), ∀ b' ∈ V, ∀ t ∈ Ioo 0 δ, (t, b') ∈ positivePart Ω := by
  obtain ⟨U, V, hU, hV, h0, hbV, hUV⟩ := isOpen_prod_iff.1 hΩ 0 b hb
  obtain ⟨l, δ, h0', hU'⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hU.mem_nhds h0)
  exact ⟨V, hV, hbV, δ, h0'.2, fun b' hb' t ht =>
    ⟨hUV ⟨hU' ⟨h0'.1.trans ht.1, ht.2⟩, hb'⟩, ht.1⟩⟩

private lemma rayValue_at {f : LocallyConstant (positivePart Ω) M}
    {b : B} {δ t : ℝ} (h : ∀ u ∈ Ioo 0 δ, (u, b) ∈ positivePart Ω)
    (ht : t ∈ Ioo 0 δ) : IsRayValue f b (f ⟨(t, b), h t ht⟩) := by
  let e : Ioo (0 : ℝ) δ → positivePart Ω := fun u => ⟨(u, b), h u u.property⟩
  have he : Continuous e := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  letI : PreconnectedSpace (Ioo (0 : ℝ) δ) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  refine ⟨δ, ht.1.trans ht.2, fun u hu => ⟨h u hu, ?_⟩⟩
  exact (f.isLocallyConstant.comp_continuous he).apply_eq_of_preconnectedSpace ⟨u, hu⟩ ⟨t, ht⟩

private lemma exists_rayValue (hΩ : IsOpen Ω) (f : LocallyConstant (positivePart Ω) M)
    (b : boundaryPart Ω) : ∃ c, IsRayValue f b c := by
  obtain ⟨V, _, hbV, δ, hδ, h⟩ := rayRectangle hΩ b.property
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 hδ
  exact ⟨_, rayValue_at (h b hbV) ht⟩

private def rayValue (hΩ : IsOpen Ω) (f : LocallyConstant (positivePart Ω) M)
    (b : boundaryPart Ω) : M :=
  (exists_rayValue hΩ f b).choose

private lemma isRayValue_rayValue (hΩ : IsOpen Ω) (f : LocallyConstant (positivePart Ω) M)
    (b : boundaryPart Ω) : IsRayValue f b (rayValue hΩ f b) :=
  (exists_rayValue hΩ f b).choose_spec

private def rayLC (hΩ : IsOpen Ω) (f : LocallyConstant (positivePart Ω) M) :
    LocallyConstant (boundaryPart Ω) M where
  toFun := rayValue hΩ f
  isLocallyConstant := by
    apply (IsLocallyConstant.iff_exists_open _).2
    intro b
    obtain ⟨V, hV, hbV, δ, hδ, h⟩ := rayRectangle hΩ b.property
    obtain ⟨t, ht⟩ := nonempty_Ioo.2 hδ
    let e : V → positivePart Ω := fun b' => ⟨(t, b'), h b' b'.property t ht⟩
    have he : Continuous e := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
    have hv (b' : boundaryPart Ω) (hb' : b'.val ∈ V) :
        rayValue hΩ f b' = f (e ⟨b', hb'⟩) :=
      rayValue_unique (isRayValue_rayValue _ _ _) (rayValue_at (h b' hb') ht)
    let W : Set V := {b' | f (e b') = f (e ⟨b, hbV⟩)}
    have hW : IsOpen W := (f.isLocallyConstant.comp_continuous he).isOpen_fiber _
    refine ⟨Subtype.val ⁻¹' (Subtype.val '' W), ?_, ⟨⟨b, hbV⟩, rfl, rfl⟩, ?_⟩
    · exact continuous_subtype_val.isOpen_preimage _
        ((hV.isOpenEmbedding_subtypeVal).isOpenMap _ hW)
    · rintro b' ⟨w, hw, hw'⟩
      have hb' : b'.val ∈ V := hw' ▸ w.property
      rw [hv b' hb', hv b hbV]
      exact (congrArg (fun q : V => f (e q)) (Subtype.ext hw')).symm.trans hw

private lemma rayValue_binary {M N P : Type} (op' : M → N → P)
    {f : LocallyConstant (positivePart Ω) M} {g : LocallyConstant (positivePart Ω) N}
    {h : LocallyConstant (positivePart Ω) P} (hh : ∀ x, h x = op' (f x) (g x))
    {b : B} {c : M} {d : N} (hf : IsRayValue f b c) (hg : IsRayValue g b d) :
    IsRayValue h b (op' c d) := by
  obtain ⟨δ, hδ, hf⟩ := hf
  obtain ⟨ε, hε, hg⟩ := hg
  refine ⟨min δ ε, lt_min hδ hε, fun t ht => ?_⟩
  obtain ⟨h1, hf'⟩ := hf t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  obtain ⟨h2, hg'⟩ := hg t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  exact ⟨h1, by rw [hh, hf', hg']⟩

private def rayLinear (hΩ : IsOpen Ω) (M : Coeff) :
    LocallyConstant (positivePart Ω) M →ₗ[ℂ] LocallyConstant (boundaryPart Ω) M where
  toFun := rayLC hΩ
  map_add' f g := by
    apply LocallyConstant.ext
    intro b
    exact rayValue_unique (isRayValue_rayValue hΩ (f + g) b)
      (rayValue_binary (· + ·) (fun _ => rfl)
        (isRayValue_rayValue hΩ f b) (isRayValue_rayValue hΩ g b))
  map_smul' a f := by
    apply LocallyConstant.ext
    intro b
    obtain ⟨δ, hδ, h⟩ := isRayValue_rayValue hΩ f b
    apply rayValue_unique (isRayValue_rayValue hΩ (a • f) b)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    obtain ⟨h1, h'⟩ := h t ht
    exact ⟨h1, congrArg (a • ·) h'⟩

private lemma ray_restrict {Ω' : Set (ℝ × B)} {f : LocallyConstant (positivePart Ω) M}
    {g : LocallyConstant (positivePart Ω') M} (hle : Ω' ⊆ Ω)
    (hg : ∀ x : positivePart Ω', g x = f ⟨x, hle x.property.1, x.property.2⟩)
    {b : B} (hb : b ∈ boundaryPart Ω') (hΩ' : IsOpen Ω') {c : M}
    (hc : IsRayValue f b c) : IsRayValue g b c := by
  obtain ⟨δ, hδ, h⟩ := hc
  obtain ⟨V, _, hbV, ε, hε, h'⟩ := rayRectangle hΩ' hb
  refine ⟨min δ ε, lt_min hδ hε, fun t ht => ?_⟩
  obtain ⟨_, he⟩ := h t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  refine ⟨h' b hbV t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩, ?_⟩
  rw [hg]
  exact he

end Basic

open MonodromySheaves Set

section

variable {B T U V : TopCat.{0}} (i : U ⟶ T) (j : V ⟶ T)
variable (n : C(ℝ × B, T)) (p : TopCat.of {v : ℝ × B | 0 < v.1} ⟶ U) (s : B ⟶ V)
variable (hp : ∀ v, i (p v) = n v) (hs : ∀ b, j (s b) = n (0, b))
variable (M : Coeff)

private abbrev rayOmega (O : Opens T) : Set (ℝ × B) := n ⁻¹' O

private def rayIn {B T U : TopCat.{0}} (i : U ⟶ T) (n : C(ℝ × B, T))
    (p : TopCat.of {v : ℝ × B | 0 < v.1} ⟶ U) (hp : ∀ v, i (p v) = n v) (O : Opens T) :
    C(positivePart (rayOmega n O), (Opens.map i).obj O) :=
  ⟨fun v : positivePart (rayOmega n O) => ⟨p ⟨v.val, v.property.2⟩, by
      change i (p ⟨v.val, v.property.2⟩) ∈ O
      rw [hp]
      exact v.property.1⟩,
    (p.hom.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩

private def rayOut {B T V : TopCat.{0}} (j : V ⟶ T) (n : C(ℝ × B, T)) (s : B ⟶ V)
    (hs : ∀ b, j (s b) = n (0, b)) (O : Opens T) :
    C((Opens.map s).obj ((Opens.map j).obj O), boundaryPart (rayOmega n O)) :=
  ⟨fun b : (Opens.map s).obj ((Opens.map j).obj O) => ⟨b.val, by
      change n (0, ↑b) ∈ O
      rw [← hs]
      exact b.property⟩, continuous_subtype_val.subtype_mk _⟩

private def rayComponent {B T U V : TopCat.{0}} (i : U ⟶ T) (j : V ⟶ T)
    (n : C(ℝ × B, T)) (p : TopCat.of {v : ℝ × B | 0 < v.1} ⟶ U) (s : B ⟶ V)
    (hp : ∀ v, i (p v) = n v) (hs : ∀ b, j (s b) = n (0, b)) (M : Coeff) (O : Opens T) :
    LocallyConstant ((Opens.map i).obj O) M →ₗ[ℂ]
      LocallyConstant ((Opens.map s).obj ((Opens.map j).obj O)) M :=
  (LocallyConstant.comapₗ ℂ (rayOut j n s hs O)).comp
    ((rayLinear (n.continuous.isOpen_preimage _ O.isOpen) M).comp
      (LocallyConstant.comapₗ ℂ (rayIn i n p hp O)))

set_option maxHeartbeats 650000 in
private def rayPushforward :
    (TopCat.Sheaf.pushforward Coeff i).obj (locallyConstantSheaf U M) ⟶
      (TopCat.Sheaf.pushforward Coeff j).obj
        ((TopCat.Sheaf.pushforward Coeff s).obj (locallyConstantSheaf B M)) :=
  ⟨{ app := fun O => ModuleCat.ofHom (rayComponent i j n p s hp hs M O.unop)
     naturality := by
      intro O P e
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      apply LocallyConstant.ext
      intro b
      let a := (rayOut j n s hs P.unop) b
      let a' := (rayOut j n s hs O.unop) ⟨b, ((Opens.map s).map ((Opens.map j).map e.unop)).le b.property⟩
      let g := (LocallyConstant.comapₗ ℂ (rayIn i n p hp O.unop)) f
      let f' := (lcPresheaf U M).map ((Opens.map i).map e.unop).op f
      let g' := (LocallyConstant.comapₗ ℂ (rayIn i n p hp P.unop)) f'
      change rayValue (n.continuous.isOpen_preimage _ P.unop.isOpen) g' a =
        rayValue (n.continuous.isOpen_preimage _ O.unop.isOpen) g a'
      apply rayValue_unique (isRayValue_rayValue (n.continuous.isOpen_preimage _ P.unop.isOpen) g' a)
      exact ray_restrict (fun _ h => e.unop.le h) (fun _ => rfl) a.property (n.continuous.isOpen_preimage _ P.unop.isOpen)
        (isRayValue_rayValue (n.continuous.isOpen_preimage _ O.unop.isOpen) g a') }⟩

set_option maxHeartbeats 650000 in
private lemma rayPushforward_fiber [PreconnectedSpace B] (b₀ : B) (N : Coeff)
    (e : (TopCat.Sheaf.pullback Coeff j).obj
      ((TopCat.Sheaf.pushforward Coeff i).obj (locallyConstantSheaf U M)) ≅ constantSheaf V N)
    (O : Opens T) (b b' : (Opens.map s).obj ((Opens.map j).obj O)) (hb : s b = s b')
    (f : LocallyConstant ((Opens.map i).obj O) M) :
    rayComponent i j n p s hp hs M O f b = rayComponent i j n p s hp hs M O f b' := by
  let F := (TopCat.Sheaf.pushforward Coeff i).obj (locallyConstantSheaf U M)
  let H := (TopCat.Sheaf.pushforward Coeff s).obj (locallyConstantSheaf B M)
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction Coeff j
  let α := rayPushforward i j n p s hp hs M
  let β := (adj.homEquiv F H).symm α
  have hα : α = adj.unit.app F ≫ (TopCat.Sheaf.pushforward Coeff j).map β := by
    exact ((adj.homEquiv F H).apply_symm_apply α).symm.trans
      (adj.homEquiv_unit F H β)
  let downstream := e.inv ≫ β
  have hg : β = e.hom ≫ downstream := by
    simp [downstream]
  let g := (e.hom.hom.app (op ((Opens.map j).obj O)))
    ((adj.unit.app F).hom.app (op O) f)
  have h := constant_morphism_fiber s b₀ N M downstream ((Opens.map j).obj O) b b' hb g
  change (show LocallyConstant ((Opens.map s).obj ((Opens.map j).obj O)) M from α.hom.app (op O) f) b =
    (show LocallyConstant ((Opens.map s).obj ((Opens.map j).obj O)) M from α.hom.app (op O) f) b'
  rw [hα, hg]
  exact h

end

end MonodromyRays

namespace MonodromyCounterexample

local instance : CartesianMonoidalCategory (Over ComplexBase) :=
  Over.cartesianMonoidalCategory ComplexBase

private def exponents : AddSubmonoid (ℤ × ℤ) where
  carrier := {v | 0 ≤ v.1 ∧ (v.1 = 0 → Even v.2)}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨add_nonneg ha hb, ?_⟩
    intro hab
    change a.1 + b.1 = 0 at hab
    exact (ha' (by omega)).add (hb' (by omega))

private def expA : exponents := ⟨(1, 0), by change 0 ≤ (1 : ℤ) ∧ (1 = 0 → Even (0 : ℤ)); norm_num⟩
private def expB : exponents := ⟨(1, 1), by change 0 ≤ (1 : ℤ) ∧ (1 = 0 → Even (1 : ℤ)); norm_num⟩
private def expC : exponents := ⟨(0, 2), by change 0 ≤ (0 : ℤ) ∧ (0 = 0 → Even (2 : ℤ)); norm_num⟩
private def expD : exponents := ⟨(0, -2), by change 0 ≤ (0 : ℤ) ∧ (0 = 0 → Even (-2 : ℤ)); norm_num⟩

private lemma int_axis_mem {M : Type} [AddMonoid M] (P : AddSubmonoid M)
    (f : ℤ →+ M) (hp : f 1 ∈ P) (hn : f (-1) ∈ P) (k : ℤ) : f k ∈ P := by
  induction k using Int.induction_on with
  | zero => simpa
  | succ n ih => simpa only [Int.natCast_succ, map_add] using P.add_mem ih hp
  | pred n ih =>
    rw [sub_eq_add_neg, map_add]
    exact P.add_mem ih hn

private lemma surfaceExponents_generate :
    AddSubmonoid.closure ({expA, expB, expC, expD} : Set exponents) = ⊤ := by
  let P := AddSubmonoid.closure ({expA, expB, expC, expD} : Set exponents)
  have ha : expA ∈ P := AddSubmonoid.subset_closure (by simp)
  have hb : expB ∈ P := AddSubmonoid.subset_closure (by simp)
  have hc : expC ∈ P := AddSubmonoid.subset_closure (by simp)
  have hd : expD ∈ P := AddSubmonoid.subset_closure (by simp)
  let f : ℤ →+ exponents :=
    { toFun := fun t => ⟨(0, 2 * t), by
        change 0 ≤ (0 : ℤ) ∧ (0 = 0 → Even (2 * t))
        constructor
        · omega
        · intro _
          exact ⟨t, by omega⟩⟩
      map_zero' := by apply Subtype.ext; change ((0, 2 * 0) : ℤ × ℤ) = (0, 0); norm_num
      map_add' := by
        intro t u
        apply Subtype.ext
        change ((0, 2 * (t + u)) : ℤ × ℤ) = (0, 2 * t + 2 * u)
        rw [mul_add] }
  have hpos : f 1 = expC := by apply Subtype.ext; change ((0, 2 * 1) : ℤ × ℤ) = (0, 2); norm_num
  have hneg : f (-1) = expD := by apply Subtype.ext; change ((0, 2 * (-1)) : ℤ × ℤ) = (0, -2); norm_num
  have hf (t : ℤ) : f t ∈ P := int_axis_mem P f (hpos ▸ hc) (hneg ▸ hd) t
  refine top_unique fun v _ => ?_
  rcases v with ⟨⟨n, m⟩, h⟩
  change 0 ≤ n ∧ (n = 0 → Even m) at h
  have hEven (l : ℤ) (hm : m = 2 * l) : (⟨(n, m), h⟩ : exponents) ∈ P := by
    have heq : (⟨(n, m), h⟩ : exponents) = n.toNat • expA + f l := by
      apply Subtype.ext
      change ((n, m) : ℤ × ℤ) = ((n.toNat : ℤ) * 1 + 0, (n.toNat : ℤ) * 0 + 2 * l)
      simp [Int.toNat_of_nonneg h.1, hm]
    rw [heq]
    exact P.add_mem (P.nsmul_mem ha _) (hf l)
  by_cases hm : Even m
  · obtain ⟨l, hl⟩ := hm
    exact hEven l (by omega)
  · have hn : 0 < n := by
      by_contra! hn
      exact hm (h.2 (by omega))
    have hpar : m = 2 * (m / 2) + 1 := by
      by_contra! hpar
      exact hm ⟨m / 2, by omega⟩
    have heq : (⟨(n, m), h⟩ : exponents) = (n - 1).toNat • expA + expB + f (m / 2) := by
      apply Subtype.ext
      change ((n, m) : ℤ × ℤ) =
        (((n - 1).toNat : ℤ) * 1 + 1 + 0, ((n - 1).toNat : ℤ) * 0 + 1 + 2 * (m / 2))
      simp only [Int.toNat_of_nonneg (show 0 ≤ n - 1 by omega), mul_one, mul_zero,
        add_zero, zero_add, Prod.mk.injEq]
      omega
    rw [heq]
    exact P.add_mem (P.add_mem (P.nsmul_mem ha _) hb) (hf _)

private lemma torusExponents_generate :
    AddSubmonoid.closure ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Set (ℤ × ℤ)) = ⊤ := by
  let P := AddSubmonoid.closure ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Set (ℤ × ℤ))
  let f : ℤ →+ ℤ × ℤ := { toFun := fun n => (n, 0), map_zero' := rfl,
                          map_add' := fun n m => by simp }
  let g : ℤ →+ ℤ × ℤ := { toFun := fun n => (0, n), map_zero' := rfl,
                          map_add' := fun n m => by simp }
  have hf (n : ℤ) : f n ∈ P := int_axis_mem P f
    (AddSubmonoid.subset_closure (by simp [f])) (AddSubmonoid.subset_closure (by simp [f])) n
  have hg (n : ℤ) : g n ∈ P := int_axis_mem P g
    (AddSubmonoid.subset_closure (by simp [g])) (AddSubmonoid.subset_closure (by simp [g])) n
  refine top_unique ?_
  rintro ⟨n, m⟩ _
  simpa [f, g] using P.add_mem (hf n) (hg m)

private abbrev TorusRing := AddMonoidAlgebra ℂ (ℤ × ℤ)
private abbrev SurfaceRing := AddMonoidAlgebra ℂ exponents

private abbrev affineOver (A : Type) [CommRing A] [Algebra ℂ A] : Over ComplexBase :=
  (Spec (CommRingCat.of A)).asOver ComplexBase

private abbrev torus : Over ComplexBase := affineOver TorusRing
private abbrev surface : Over ComplexBase := affineOver SurfaceRing

private def torusToSurface : torus ⟶ surface :=
  ((bialgSpec (CommRingCat.of ℂ)).map
    (CommBialgCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom ℂ exponents.subtype)).op).hom

local instance : IsMonHom torusToSurface := by
  exact ((bialgSpec (CommRingCat.of ℂ)).map
    (CommBialgCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom ℂ exponents.subtype)).op).isMonHom_hom

local instance surfaceAction : ModObj torus surface :=
  letI : ModObj surface surface := ModObj.regular surface
  Mod.scalarRestriction torusToSurface surface

private def pointBase : Over.mk (𝟙 ComplexBase) ≅ affineOver ℂ :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 ComplexBase ≫ (Spec (CommRingCat.of ℂ) ↘ ComplexBase) = 𝟙 ComplexBase
    rw [Category.id_comp, specOverSpec_over]
    exact Spec.map_id _)

private def pointOfAlg {A : Type} [CommRing A] [Algebra ℂ A] (f : A →ₐ[ℂ] ℂ) :
    ComplexPoint (affineOver A) :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change _ ≫ (Spec (CommRingCat.of A) ↘ ComplexBase) = _
    rw [specOverSpec_over, ← Spec.map_comp]
    have h : (CommRingCat.ofHom (algebraMap ℂ A)) ≫ CommRingCat.ofHom f.toRingHom =
        𝟙 (CommRingCat.of ℂ) := by ext c; exact f.commutes c
    rw [h, Spec.map_id]
    rfl)

private def charPointEquiv (E : Type) [AddCommMonoid E] :
    (Multiplicative E →* ℂ) ≃* ComplexPoint (affineOver (AddMonoidAlgebra ℂ E)) :=
  (AddMonoidAlgebra.liftMulEquiv (R := ℂ) (M := E) (A := ℂ)).trans <|
    (Spec.mapMulEquiv (R := ℂ) (S := AddMonoidAlgebra ℂ E) (T := ℂ)).trans
    { toFun := fun p => pointBase.hom ≫ p
      invFun := fun p => pointBase.inv ≫ p
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      map_mul' := by intro p q; exact MonObj.comp_mul _ _ _ }

private lemma charPoint_eq {E : Type} [AddCommMonoid E] (f : Multiplicative E →* ℂ) :
    charPointEquiv E f = pointOfAlg (AddMonoidAlgebra.lift ℂ ℂ E f) := by
  apply Over.OverMorphism.ext
  exact Category.id_comp (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift ℂ ℂ E f).toRingHom))

private def restrictChar (f : Multiplicative (ℤ × ℤ) →* ℂ) : Multiplicative exponents →* ℂ :=
  f.comp exponents.subtype.toMultiplicative

private lemma charPoint_restrict (f : Multiplicative (ℤ × ℤ) →* ℂ) :
    charPointEquiv (ℤ × ℤ) f ≫ torusToSurface = charPointEquiv exponents (restrictChar f) := by
  simp only [charPoint_eq]
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift ℂ ℂ (ℤ × ℤ) f).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom ℂ exponents.subtype).toAlgHom.toRingHom) =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift ℂ ℂ exponents (restrictChar f)).toRingHom)
  rw [← Spec.map_comp, Spec.map_inj]
  have h : (AddMonoidAlgebra.lift ℂ ℂ (ℤ × ℤ) f).comp
      (AddMonoidAlgebra.mapDomainBialgHom ℂ exponents.subtype).toAlgHom =
      AddMonoidAlgebra.lift ℂ ℂ exponents (restrictChar f) := by
    apply AddMonoidAlgebra.algHom_ext
    · intro m
      simp [restrictChar, AddMonoidAlgebra.lift_single]
    · apply Subsingleton.elim
  exact congrArg (fun g : SurfaceRing →ₐ[ℂ] ℂ => CommRingCat.ofHom g.toRingHom) h

private lemma point_action (g : ComplexPoint torus) (p : ComplexPoint surface) :
    g • p = (g ≫ torusToSurface) * p := by
  rw [Hom.smul_def, Hom.mul_def]
  change CartesianMonoidalCategory.lift g p ≫
      (MonoidalCategory.whiskerRight torusToSurface surface ≫ μ[surface]) = _
  rw [CartesianMonoidalCategory.lift_whiskerRight_assoc]

private lemma charPoint_action (g : Multiplicative (ℤ × ℤ) →* ℂ)
    (p : Multiplicative exponents →* ℂ) :
    charPointEquiv (ℤ × ℤ) g • charPointEquiv exponents p =
      charPointEquiv exponents (restrictChar g * p) := by
  rw [point_action, charPoint_restrict, map_mul]

private lemma algFiniteType {E : Type} [AddCommMonoid E] {S : Set E}
    (hS : S.Finite) (hgen : AddSubmonoid.closure S = ⊤) :
    Algebra.FiniteType ℂ (AddMonoidAlgebra ℂ E) := by
  let monomial (e : E) : AddMonoidAlgebra ℂ E := AddMonoidAlgebra.single e 1
  let P := Algebra.adjoin ℂ (monomial '' S)
  refine ⟨Subalgebra.fg_def.mpr ⟨monomial '' S, hS.image _, top_unique ?_⟩⟩
  have hm (e : E) : monomial e ∈ P := by
    have he : e ∈ AddSubmonoid.closure S := by simp [hgen]
    induction he using AddSubmonoid.closure_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | zero => rw [show monomial 0 = 1 from rfl]; exact P.one_mem
    | add x y _ _ hx hy =>
      simpa [monomial, AddMonoidAlgebra.single_mul_single] using P.mul_mem hx hy
  intro x _
  exact AddMonoidAlgebra.induction_on (motive := fun y => y ∈ P) x hm
    (fun _ _ => P.add_mem) (fun r _ hx => P.smul_mem hx r)

private lemma specVariety (A : Type) [CommRing A] [alg : Algebra ℂ A]
    [_root_.IsReduced A] [ht : Algebra.FiniteType ℂ A] : ComplexVariety (affineOver A) := by
  change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of A)) ∧
    IsSeparated (Spec (CommRingCat.of A) ↘ ComplexBase) ∧
    LocallyOfFiniteType (Spec (CommRingCat.of A) ↘ ComplexBase) ∧
    QuasiCompact (Spec (CommRingCat.of A) ↘ ComplexBase)
  haveI : _root_.IsReduced (CommRingCat.of A) := ‹_root_.IsReduced A›
  refine ⟨inferInstance, inferInstance, ?_, inferInstance⟩
  exact @locallyOfFiniteType_specOverSpec (CommRingCat.of ℂ) (CommRingCat.of A) alg ht

private lemma torusVariety : ComplexVariety torus := by
  letI : Algebra.FiniteType ℂ TorusRing := algFiniteType (by simp) torusExponents_generate
  exact specVariety TorusRing

private lemma surfaceVariety : ComplexVariety surface := by
  letI : Algebra.FiniteType ℂ SurfaceRing := algFiniteType (by simp) surfaceExponents_generate
  letI : _root_.IsReduced SurfaceRing := isReduced_of_injective
    (AddMonoidAlgebra.mapDomainBialgHom ℂ exponents.subtype)
    (AddMonoidAlgebra.mapDomain_injective Subtype.val_injective)
  exact specVariety SurfaceRing

private def surfaceChar (a s : ℂ) (hs : s ≠ 0) : Multiplicative exponents →* ℂ where
  toFun m := a ^ (m.toAdd.val.1.toNat) * s ^ m.toAdd.val.2
  map_one' := by simp
  map_mul' m n := by
    change a ^ ((m.toAdd.val.1 + n.toAdd.val.1).toNat) * s ^ (m.toAdd.val.2 + n.toAdd.val.2) = _
    rw [Int.toNat_add m.toAdd.property.1 n.toAdd.property.1, pow_add, zpow_add₀ hs]
    ac_rfl

private def torusChar (a s : ℂ) (ha : a ≠ 0) (hs : s ≠ 0) : Multiplicative (ℤ × ℤ) →* ℂ where
  toFun m := a ^ m.toAdd.1 * s ^ m.toAdd.2
  map_one' := by simp
  map_mul' m n := by
    change a ^ (m.toAdd.1 + n.toAdd.1) * s ^ (m.toAdd.2 + n.toAdd.2) = _
    rw [zpow_add₀ ha, zpow_add₀ hs]
    ac_rfl

private def atExp (f : Multiplicative exponents →* ℂ) (v : exponents) : ℂ := f (.ofAdd v)

private lemma atExp_add (f : Multiplicative exponents →* ℂ) (v w : exponents) :
    atExp f (v + w) = atExp f v * atExp f w := f.map_mul _ _

private lemma atExp_eq_of_generators {f g : Multiplicative exponents →* ℂ}
    (ha : atExp f expA = atExp g expA) (hb : atExp f expB = atExp g expB)
    (hc : atExp f expC = atExp g expC) (hd : atExp f expD = atExp g expD) : f = g := by
  ext v
  have hv : v ∈ AddSubmonoid.closure ({expA, expB, expC, expD} : Set exponents) := by
    simp [surfaceExponents_generate]
  change atExp f v = atExp g v
  induction hv using AddSubmonoid.closure_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  | zero => exact f.map_one.trans g.map_one.symm
  | add x y _ _ hx hy => rw [atExp_add, atExp_add, hx, hy]

private lemma surfaceChar_a (a s : ℂ) (hs : s ≠ 0) : atExp (surfaceChar a s hs) expA = a := by
  change a ^ (1 : ℕ) * s ^ (0 : ℤ) = a
  simp

private lemma surfaceChar_b (a s : ℂ) (hs : s ≠ 0) : atExp (surfaceChar a s hs) expB = a * s := by
  change a ^ (1 : ℕ) * s ^ (1 : ℤ) = a * s
  simp

private lemma surfaceChar_c (a s : ℂ) (hs : s ≠ 0) : atExp (surfaceChar a s hs) expC = s ^ (2 : ℕ) := by
  change a ^ (0 : ℕ) * s ^ (2 : ℤ) = s ^ (2 : ℕ)
  simp

private lemma atExp_c_mul_d (f : Multiplicative exponents →* ℂ) :
    atExp f expC * atExp f expD = 1 := by
  rw [← atExp_add]
  change f 1 = 1
  exact f.map_one

private lemma atExp_b_sq (f : Multiplicative exponents →* ℂ) :
    atExp f expB ^ 2 = atExp f expA ^ 2 * atExp f expC := by
  simp only [pow_two, ← atExp_add]
  rfl

private lemma surfaceChar_surjective (f : Multiplicative exponents →* ℂ) :
    ∃ s : ℂ, ∃ hs : s ≠ 0, f = surfaceChar (atExp f expA) s hs := by
  let a := atExp f expA
  let b := atExp f expB
  let c := atExp f expC
  have hc : c ≠ 0 := left_ne_zero_of_mul_eq_one (atExp_c_mul_d f)
  have hb : b ^ 2 = a ^ 2 * c := atExp_b_sq f
  have h : ∃ s : ℂ, s ^ 2 = c ∧ a * s = b := by
    by_cases ha : a = 0
    · have hb0 : b = 0 := by simpa [ha] using hb
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq c zero_lt_two
      exact ⟨s, hs, by simp [ha, hb0]⟩
    · refine ⟨b / a, ?_, ?_⟩
      · rw [div_pow, hb, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ ha)]
      · rw [mul_div_left_comm, div_self ha, mul_one]
  obtain ⟨s, hsc, hsb⟩ := h
  have hs : s ≠ 0 := by
    intro he
    apply hc
    simp [← hsc, he]
  refine ⟨s, hs, atExp_eq_of_generators ?_ ?_ ?_ ?_⟩
  · exact (surfaceChar_a _ _ _).symm
  · rw [surfaceChar_b, hsb]
  · rw [surfaceChar_c, hsc]
  · have hf := atExp_c_mul_d f
    have hg := atExp_c_mul_d (surfaceChar a s hs)
    rw [surfaceChar_c, hsc] at hg
    exact mul_left_cancel₀ hc (hf.trans hg.symm)

private def surfacePoint (a s : ℂ) (hs : s ≠ 0) : ComplexPoint surface :=
  charPointEquiv exponents (surfaceChar a s hs)

private def openPoint : ComplexPoint surface := surfacePoint 1 1 one_ne_zero
private def closedPoint : ComplexPoint surface := surfacePoint 0 1 one_ne_zero

private def coord (v : exponents) (p : ComplexPoint surface) : ℂ :=
  atExp ((charPointEquiv exponents).symm p) v

private lemma coord_surfacePoint (v : exponents) (a s : ℂ) (hs : s ≠ 0) :
    coord v (surfacePoint a s hs) = atExp (surfaceChar a s hs) v := by
  simp [coord, surfacePoint]

private lemma torusChar_open (a s : ℂ) (ha : a ≠ 0) (hs : s ≠ 0) :
    charPointEquiv (ℤ × ℤ) (torusChar a s ha hs) • openPoint = surfacePoint a s hs := by
  unfold openPoint surfacePoint
  rw [charPoint_action]
  congr 1
  ext v
  change (a ^ v.val.1 * s ^ v.val.2) * (1 ^ v.val.1.toNat * 1 ^ v.val.2) =
    a ^ v.val.1.toNat * s ^ v.val.2
  have h : a ^ v.val.1 = a ^ v.val.1.toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg v.property.1]
  simp [h]

private lemma torusChar_closed (s : ℂ) (hs : s ≠ 0) :
    charPointEquiv (ℤ × ℤ) (torusChar 1 s one_ne_zero hs) • closedPoint =
      surfacePoint 0 s hs := by
  unfold closedPoint surfacePoint
  rw [charPoint_action]
  congr 1
  ext v
  change ((1 : ℂ) ^ v.val.1 * s ^ v.val.2) * (0 ^ v.val.1.toNat * 1 ^ v.val.2) =
    0 ^ v.val.1.toNat * s ^ v.val.2
  simp [mul_comm]

private lemma mem_openOrbit (p : ComplexPoint surface) :
    p ∈ MulAction.orbit (ComplexPoint torus) openPoint ↔ coord expA p ≠ 0 := by
  constructor
  · rw [MulAction.mem_orbit_iff]
    rintro ⟨g, rfl⟩
    obtain ⟨f, rfl⟩ := (charPointEquiv (ℤ × ℤ)).surjective g
    unfold openPoint surfacePoint
    rw [charPoint_action]
    simp only [coord, MulEquiv.symm_apply_apply]
    change f (Multiplicative.ofAdd (1, 0)) * atExp (surfaceChar 1 1 one_ne_zero) expA ≠ 0
    rw [surfaceChar_a, mul_one]
    apply left_ne_zero_of_mul_eq_one (b := f (Multiplicative.ofAdd (-1, 0)))
    rw [← map_mul]
    exact f.map_one
  · intro hp
    let f := (charPointEquiv exponents).symm p
    obtain ⟨s, hs, h⟩ := surfaceChar_surjective f
    refine MulAction.mem_orbit_iff.mpr ⟨charPointEquiv (ℤ × ℤ)
      (torusChar (coord expA p) s hp hs), (torusChar_open _ _ hp hs).trans ?_⟩
    exact (congrArg (charPointEquiv exponents) h).symm.trans
      ((charPointEquiv exponents).apply_symm_apply p)

private lemma mem_closedOrbit (p : ComplexPoint surface) :
    p ∈ MulAction.orbit (ComplexPoint torus) closedPoint ↔ coord expA p = 0 := by
  constructor
  · rw [MulAction.mem_orbit_iff]
    rintro ⟨g, rfl⟩
    obtain ⟨f, rfl⟩ := (charPointEquiv (ℤ × ℤ)).surjective g
    unfold closedPoint surfacePoint
    rw [charPoint_action]
    simp only [coord, MulEquiv.symm_apply_apply]
    change atExp (restrictChar f) expA * atExp (surfaceChar 0 1 one_ne_zero) expA = 0
    rw [surfaceChar_a, mul_zero]
  · intro hp
    let f := (charPointEquiv exponents).symm p
    obtain ⟨s, hs, h⟩ := surfaceChar_surjective f
    change atExp f expA = 0 at hp
    rw [hp] at h
    refine MulAction.mem_orbit_iff.mpr ⟨charPointEquiv (ℤ × ℤ)
      (torusChar 1 s one_ne_zero hs), (torusChar_closed s hs).trans ?_⟩
    exact (congrArg (charPointEquiv exponents) h).symm.trans
      ((charPointEquiv exponents).apply_symm_apply p)

private abbrev openOrbit := MulAction.orbit (ComplexPoint torus) openPoint
private abbrev closedOrbit := MulAction.orbit (ComplexPoint torus) closedPoint

set_option maxHeartbeats 650000 in
private lemma finiteOrbits :
    Set.Finite (Set.range (MulAction.orbit (ComplexPoint torus) :
      ComplexPoint surface → Set (ComplexPoint surface))) := by
  let P : Set (Set (ComplexPoint surface)) := {openOrbit, closedOrbit}
  have hP : P.Finite := (Set.finite_singleton closedOrbit).insert openOrbit
  apply hP.subset
  rintro _ ⟨p, rfl⟩
  show MulAction.orbit (ComplexPoint torus) p ∈ P
  change MulAction.orbit (ComplexPoint torus) p ∈ {openOrbit, closedOrbit}
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases h : coord expA p = 0
  · exact Or.inr ((MulAction.orbit_eq_iff (G := ComplexPoint torus) (a := p) (b := closedPoint)).mpr ((mem_closedOrbit p).2 h))
  · exact Or.inl ((MulAction.orbit_eq_iff (G := ComplexPoint torus) (a := p) (b := openPoint)).mpr ((mem_openOrbit p).2 h))



private def evalHom {X : Over ComplexBase} (p : ComplexPoint X) : Γ(X.left, ⊤) →+* ℂ :=
  ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom).comp p.left.appTop.hom

private lemma continuous_evalSection {X : Over ComplexBase} (r : Γ(X.left, ⊤)) :
    Continuous (fun p : ComplexPoint X => evalSection p r) := by
  refine continuous_def.2 fun W hW => TopologicalSpace.GenerateOpen.basic _ ?_
  refine ⟨X, 𝟙 X, inferInstanceAs (IsOpenImmersion (𝟙 X.left)), r, W, hW, ?_⟩
  ext p
  exact ⟨fun hp => ⟨p, Category.comp_id p, hp⟩, fun ⟨q, hq, hqW⟩ => by have := (Category.comp_id q).symm.trans hq; rwa [← this]⟩

private lemma eval_comp {U X : Over ComplexBase} (q : ComplexPoint U) (e : U ⟶ X)
    (r : Γ(X.left, ⊤)) : evalSection (q ≫ e) r = evalSection q (e.left.appTop r) := rfl

private lemma mem_basicOpen_iff_eval {X : Over ComplexBase} (p : ComplexPoint X)
    (r : Γ(X.left, ⊤)) (x : ComplexBase) :
    p.left x ∈ X.left.basicOpen r ↔ evalSection p r ≠ 0 := by
  change x ∈ p.left ⁻¹ᵁ X.left.basicOpen r ↔ _
  rw [Scheme.preimage_basicOpen_top]
  let e := Scheme.ΓSpecIso (CommRingCat.of ℂ)
  by_cases h : evalSection p r = 0
  · have he : e.hom (p.left.appTop r) = e.hom 0 := by simpa [e, evalSection] using h
    have hs : p.left.appTop r = 0 := (ConcreteCategory.bijective_of_isIso e.hom).1 he
    simp [h, hs]
  · have hr : IsUnit (p.left.appTop r) := by
      have hu : IsUnit (e.hom (p.left.appTop r)) := isUnit_iff_ne_zero.mpr h
      simpa using hu.map e.inv.hom
    rw [Scheme.basicOpen_of_isUnit _ hr]
    simp [h]

private def overLift {U X : Over ComplexBase} (e : U ⟶ X) [IsOpenImmersion e.left]
    (p : ComplexPoint X) (h : Set.range p.left ⊆ Set.range e.left) : ComplexPoint U :=
  Over.homMk (IsOpenImmersion.lift e.left p.left h) (by
    rw [← Over.w e, ← Category.assoc, IsOpenImmersion.lift_fac, Over.w])

private lemma overLift_comp {U X : Over ComplexBase} (e : U ⟶ X) [IsOpenImmersion e.left]
    (p : ComplexPoint X) (h : Set.range p.left ⊆ Set.range e.left) :
    overLift e p h ≫ e = p := by
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac _ _ _

private lemma continuous_analytic_of_affine {T : Type} [TopologicalSpace T]
    {X : Over ComplexBase} [IsAffine X.left] (f : T → ComplexPoint X)
    (hf : ∀ r : Γ(X.left, ⊤), Continuous (fun t => evalSection (f t) r)) : Continuous f := by
  apply continuous_generateFrom_iff.2
  rintro Z ⟨U, e, he, z, W, hW, rfl⟩
  apply isOpen_iff_forall_mem_open.2
  rintro t ⟨q, hq, hqW⟩
  let x : ComplexBase := ⟨⊥, Ideal.bot_prime⟩
  have htx : (f t).left x ∈ e.left.opensRange := by
    rw [← hq]
    exact ⟨q.left x, rfl⟩
  obtain ⟨r, hrle, hrx⟩ := (isAffineOpen_top X.left).exists_basicOpen_le
    ⟨(f t).left x, htx⟩ (by trivial)
  let D := X.left.basicOpen r
  let I : Over ComplexBase := Over.mk (D.ι ≫ X.hom)
  let d : I ⟶ X := Over.homMk D.ι rfl
  let l : I.left ⟶ U.left := IsOpenImmersion.lift e.left D.ι
    (by simpa only [← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι] using (show (D : Set X.left) ⊆ e.left.opensRange from hrle))
  have hl : l ≫ e.left = D.ι := IsOpenImmersion.lift_fac _ _ _
  let l' : I ⟶ U := Over.homMk l (by rw [← Over.w e, ← Category.assoc, hl]; rfl)
  have hld : l' ≫ e = d := Over.OverMorphism.ext hl
  haveI : IsOpenImmersion d.left := inferInstanceAs (IsOpenImmersion D.ι)
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hfrac⟩ :=
    IsLocalization.surj (Submonoid.powers r) (show Γ(X.left.basicOpen r, ⊤) from l.appTop z)
  have hfrac' : (show Γ(D, ⊤) from l.appTop z) * D.ι.appTop (r ^ n) = D.ι.appTop a := hfrac
  have hrat (u : T) (hu : evalSection (f u) r ≠ 0) :
      ∃ q' : ComplexPoint U, q' ≫ e = f u ∧
        evalSection q' z = evalSection (f u) a / evalSection (f u) r ^ n := by
    have hdu : Set.range (f u).left ⊆ Set.range d.left := by
      rintro _ ⟨y, rfl⟩
      exact ⟨⟨(f u).left y, (mem_basicOpen_iff_eval _ _ y).2 hu⟩, rfl⟩
    let p := overLift d (f u) hdu
    have hp : p ≫ d = f u := overLift_comp _ _ _
    refine ⟨p ≫ l', by rw [Category.assoc, hld, hp], ?_⟩
    apply (eq_div_iff (pow_ne_zero _ hu)).2
    have h := congrArg (evalHom p) hfrac'
    simp only [map_mul, map_pow] at h
    rw [eval_comp, ← hp, eval_comp p d, eval_comp p d]
    change evalHom p (l.appTop z) * evalHom p (d.left.appTop r) ^ n =
      evalHom p (d.left.appTop a)
    exact h
  have hrt : evalSection (f t) r ≠ 0 := (mem_basicOpen_iff_eval _ _ x).1 hrx
  obtain ⟨q', hq', hval⟩ := hrat t hrt
  haveI : Mono e := by
    constructor
    intro A a b h
    apply Over.OverMorphism.ext
    exact (cancel_mono e.left).mp (congrArg Over.Hom.left h)
  have heq : q' = q := (cancel_mono e).mp (hq'.trans hq.symm)
  have htW : evalSection (f t) a / evalSection (f t) r ^ n ∈ W := by
    rwa [← hval, heq]
  let g := fun u => evalSection (f u) a / evalSection (f u) r ^ n
  have hgt : ContinuousAt g t := (hf a).continuousAt.div ((hf r).continuousAt.pow n)
    (pow_ne_zero _ hrt)
  have hn : ∀ᶠ u in 𝓝 t, evalSection (f u) r ≠ 0 :=
    (hf r).continuousAt.eventually_ne hrt
  apply mem_nhds_iff.1
  filter_upwards [hgt (hW.mem_nhds htW), hn] with u huW hur
  obtain ⟨p, hp, hv⟩ := hrat u hur
  exact ⟨p, hp, hv.symm ▸ huW⟩

private abbrev T := TopCat.of (ComplexPoint surface)
private abbrev U := TopCat.of openOrbit
private abbrev V := TopCat.of closedOrbit
private abbrev B := TopCat.of ℂˣ
private abbrev i : U ⟶ T := orbitInclusion openOrbit
private abbrev j : V ⟶ T := orbitInclusion closedOrbit

private lemma eval_charPoint {E : Type} [AddCommMonoid E]
    (f : Multiplicative E →* ℂ) (r : Γ((affineOver (AddMonoidAlgebra ℂ E)).left, ⊤)) :
    evalSection (charPointEquiv E f) r =
      AddMonoidAlgebra.lift ℂ ℂ E f ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ E))).hom r) := by
  rw [charPoint_eq]
  change ((Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift ℂ ℂ E f).toRingHom)).appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) r = _
  rw [Scheme.ΓSpecIso_naturality]
  rfl

private lemma continuous_coord (v : exponents) : Continuous (coord v) := by
  let r : Γ(surface.left, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of SurfaceRing)).inv (AddMonoidAlgebra.single v 1)
  have h (p : ComplexPoint surface) : evalSection p r = coord v p := by
    let f := (charPointEquiv exponents).symm p
    rw [← (charPointEquiv exponents).apply_symm_apply p, eval_charPoint]
    change AddMonoidAlgebra.lift ℂ ℂ exponents f
      (((Scheme.ΓSpecIso (CommRingCat.of SurfaceRing)).inv ≫
        (Scheme.ΓSpecIso (CommRingCat.of SurfaceRing)).hom) (AddMonoidAlgebra.single v 1)) =
          coord v (charPointEquiv exponents f)
    simp [coord, atExp, AddMonoidAlgebra.lift_single]
  simpa only [h] using continuous_evalSection (X := surface) r

private def normalized : C(ℝ × B, T) := by
  haveI : IsAffine surface.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of SurfaceRing)))
  let f (v : ℝ × B) : ComplexPoint surface := surfacePoint v.1 v.2 v.2.ne_zero
  refine ⟨f, continuous_analytic_of_affine f fun r => ?_⟩
  simp only [f, surfacePoint, eval_charPoint]
  generalize (Scheme.ΓSpecIso (CommRingCat.of SurfaceRing)).hom r = z
  induction z using AddMonoidAlgebra.induction_on with
  | of v =>
    have hc : Continuous (fun w : ℝ × B => (w.1 : ℂ) ^ v.val.1.toNat * (w.2 : ℂ) ^ v.val.2) :=
      ((Complex.continuous_ofReal.comp continuous_fst).pow _).mul
        ((Units.continuous_val.comp continuous_snd).zpow₀ _ (fun w => Or.inl w.2.ne_zero))
    convert hc using 1
    funext w
    change AddMonoidAlgebra.lift ℂ ℂ exponents (surfaceChar w.1 w.2 w.2.ne_zero)
      (AddMonoidAlgebra.single v 1) = _
    rw [AddMonoidAlgebra.lift_single, one_smul]
    rfl
  | add x y hx hy =>
    convert hx.add hy using 1
    funext w
    exact map_add (AddMonoidAlgebra.lift ℂ ℂ exponents (surfaceChar w.1 w.2 w.2.ne_zero)) x y
  | smul c x hx =>
    convert (continuous_const (y := c)).smul hx using 1
    funext w
    exact map_smul (AddMonoidAlgebra.lift ℂ ℂ exponents (surfaceChar w.1 w.2 w.2.ne_zero)) c x

private def positiveRay : TopCat.of {v : ℝ × B | 0 < v.1} ⟶ U :=
  TopCat.ofHom ⟨fun v => ⟨normalized v, (mem_openOrbit _).2 (by
    change coord expA (surfacePoint _ _ _) ≠ 0
    rw [coord_surfacePoint, surfaceChar_a]
    exact_mod_cast ne_of_gt v.property)⟩,
    (normalized.continuous.comp continuous_subtype_val).subtype_mk _⟩

private def boundaryRay : B ⟶ V :=
  TopCat.ofHom ⟨fun b => ⟨normalized (0, b), (mem_closedOrbit _).2 (by
    change coord expA (surfacePoint _ _ _) = 0
    rw [coord_surfacePoint, surfaceChar_a, Complex.ofReal_zero])⟩,
    (normalized.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

private lemma boundaryRay_sign : boundaryRay (1 : ℂˣ) = boundaryRay (-1 : ℂˣ) := by
  apply Subtype.ext
  change surfacePoint 0 1 _ = surfacePoint 0 (-1) _
  apply congrArg (charPointEquiv exponents)
  apply atExp_eq_of_generators
  · simp [surfaceChar_a]
  · simp [surfaceChar_b]
  · norm_num [surfaceChar_c]
  · have h₁ := atExp_c_mul_d (surfaceChar 0 1 one_ne_zero)
    have h₂ := atExp_c_mul_d (surfaceChar 0 (-1) (by norm_num))
    rw [surfaceChar_c] at h₁ h₂
    norm_num at h₁ h₂
    exact h₁.trans h₂.symm

private def branchOpen : Opens T :=
  ⟨{p | 0 < (coord expC p).re}, isOpen_lt continuous_const
    (Complex.continuous_re.comp (continuous_coord expC))⟩

private def branchSign (q : (Opens.map i).obj branchOpen) : ℝ :=
  (coord expB q.val.val / coord expA q.val.val).re

private lemma branchSign_cont : Continuous branchSign := by
  let f : (Opens.map i).obj branchOpen → ComplexPoint surface := fun q => q.val.val
  have hf : Continuous f := continuous_subtype_val.comp continuous_subtype_val
  exact Complex.continuous_re.comp (((continuous_coord expB).comp hf).div
    ((continuous_coord expA).comp hf) (fun q => (mem_openOrbit _).1 q.val.property))

private lemma branchSign_ne (q : (Opens.map i).obj branchOpen) : branchSign q ≠ 0 := by
  let f := (charPointEquiv exponents).symm q.val.val
  have h : (coord expB q.val.val / coord expA q.val.val) ^ 2 = coord expC q.val.val := by
    have hA : atExp f expA ≠ 0 := (mem_openOrbit _).1 q.val.property
    change (atExp f expB / atExp f expA) ^ 2 = atExp f expC
    rw [div_pow, atExp_b_sq, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hA)]
  have hC : 0 < (coord expC q.val.val).re := q.property
  rw [← h, pow_two, Complex.mul_re] at hC
  intro hz
  change (coord expB q.val.val / coord expA q.val.val).re = 0 at hz
  rw [hz, zero_mul, zero_sub] at hC
  nlinarith

private def branchMarker : LocallyConstant ((Opens.map i).obj branchOpen) ℂ where
  toFun q := if 0 < branchSign q then 1 else 0
  isLocallyConstant := by
    apply (IsLocallyConstant.iff_exists_open _).2
    intro q
    rcases lt_or_gt_of_ne (branchSign_ne q) with h | h
    · refine ⟨{q' | branchSign q' < 0}, isOpen_lt branchSign_cont continuous_const, h, ?_⟩
      intro q' h'
      change (if 0 < branchSign q' then (1 : ℂ) else 0) =
        (if 0 < branchSign q then (1 : ℂ) else 0)
      rw [if_neg (not_lt_of_gt (show branchSign q' < 0 from h')), if_neg (not_lt_of_gt h)]
    · refine ⟨{q' | 0 < branchSign q'}, isOpen_lt continuous_const branchSign_cont, h, ?_⟩
      intro q' h'
      simp [show 0 < branchSign q' from h', h]

private def ordinaryDegreeZero {T U V : TopCat.{0}} (i : U ⟶ T) (j : V ⟶ T) :
    cohomologyRestriction i j 0 ≅
      (TopCat.Sheaf.pullback Coeff j).obj
        ((TopCat.Sheaf.pushforward Coeff i).obj (constantSheaf U (ModuleCat.of ℂ ℂ))) := by
  let F := TopCat.Sheaf.pushforward Coeff i
  letI : F.Additive := Functor.additive_of_preserves_binary_products F
  exact (TopCat.Sheaf.pullback Coeff j).mapIso
    (F.rightDerivedZeroIsoSelf.app (constantSheaf U (ModuleCat.of ℂ ℂ)))

open MonodromySheaves MonodromyRays

private abbrev scalars : Coeff := ModuleCat.of ℂ ℂ

private def paramOpen (w : ℝ × B) (hw : (w.2 : ℂ) ^ 2 = 1) :
    normalized w ∈ branchOpen := by
  change 0 < (coord expC (surfacePoint _ _ _)).re
  rw [coord_surfacePoint, surfaceChar_c, hw]
  norm_num

private def branchLift (b : B) (hb : (b : ℂ) ^ 2 = 1) :
    (Opens.map boundaryRay).obj ((Opens.map j).obj branchOpen) :=
  ⟨b, paramOpen (0, b) hb⟩

private lemma branchSign_ray (b : B) (t : ℝ) (ht : 0 < t)
    (hmem : (t, b) ∈ positivePart (rayOmega normalized branchOpen)) :
    branchSign ((rayIn i normalized positiveRay (fun _ => rfl) branchOpen) ⟨(t, b), hmem⟩) =
      (b : ℂ).re := by
  change (coord expB (surfacePoint t b b.ne_zero) /
    coord expA (surfacePoint t b b.ne_zero)).re = _
  rw [coord_surfacePoint, coord_surfacePoint, surfaceChar_b, surfaceChar_a,
    mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast ne_of_gt ht)]

private lemma rayComponent_branch (b : B) (hb : (b : ℂ) ^ 2 = 1) :
    rayComponent i j normalized positiveRay boundaryRay (fun _ => rfl) (fun _ => rfl)
      scalars branchOpen branchMarker (branchLift b hb) =
        (if 0 < (b : ℂ).re then 1 else 0) := by
  let Ω := rayOmega normalized branchOpen
  let hΩ : IsOpen Ω := normalized.continuous.isOpen_preimage _ branchOpen.isOpen
  let f := LocallyConstant.comapₗ ℂ
    (rayIn i normalized positiveRay (fun _ => rfl) branchOpen) branchMarker
  let b' : boundaryPart Ω := ⟨b, paramOpen (0, b) hb⟩
  change rayValue hΩ f b' = _
  apply rayValue_unique (isRayValue_rayValue hΩ f b')
  refine ⟨1, zero_lt_one, fun t ht => ?_⟩
  have hm : (t, b) ∈ positivePart Ω := ⟨paramOpen (t, b) hb, ht.1⟩
  refine ⟨hm, ?_⟩
  change (if 0 < branchSign ((rayIn i normalized positiveRay (fun _ => rfl) branchOpen)
    ⟨(t, b), hm⟩) then 1 else 0) = _
  rw [branchSign_ray b t ht.1 hm]

set_option maxHeartbeats 650000 in
private lemma not_constant (M : Coeff) (e : cohomologyRestriction i j 0 ≅ constantSheaf V M) :
    False := by
  let L := TopCat.Sheaf.pullback Coeff j
  let P := TopCat.Sheaf.pushforward Coeff i
  let e' := (L.mapIso (P.mapIso (constantLCIso U scalars))).symm ≪≫
    (ordinaryDegreeZero i j).symm ≪≫ e
  let b := branchLift (1 : ℂˣ) (by norm_num)
  let b' := branchLift (-1 : ℂˣ) (by norm_num)
  have he := rayPushforward_fiber i j normalized positiveRay boundaryRay
    (fun _ => rfl) (fun _ => rfl) scalars (1 : B) M e' branchOpen b b'
    boundaryRay_sign branchMarker
  change rayComponent i j normalized positiveRay boundaryRay (fun _ => rfl) (fun _ => rfl)
      scalars branchOpen branchMarker b =
    rayComponent i j normalized positiveRay boundaryRay (fun _ => rfl) (fun _ => rfl)
      scalars branchOpen branchMarker b' at he
  dsimp [b, b'] at he
  rw [rayComponent_branch, rayComponent_branch] at he
  norm_num at he

end MonodromyCounterexample

open MonodromyCounterexample in
set_option maxHeartbeats 650000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_149912.main) := by
  letI : CartesianMonoidalCategory (Over ComplexBase) := Over.cartesianMonoidalCategory ComplexBase
  intro h
  obtain ⟨r, ⟨e⟩⟩ := @h torus surface (inferInstanceAs (GrpObj torus)) surfaceAction torusVariety
    (inferInstanceAs (IsAffine (Spec (CommRingCat.of TorusRing))))
    (inferInstanceAs (ConnectedSpace (Spec (CommRingCat.of TorusRing))))
    surfaceVariety finiteOrbits openPoint closedPoint 0
  exact not_constant (ModuleCat.of ℂ (Fin r → ℂ)) e
