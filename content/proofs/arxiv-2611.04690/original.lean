import OMAStatements.S_arxiv_2611_04690

/-!
# Relative generation for a commutative noetherian ring

The support form of the relative telescope conjecture of Liangyu Zhu,
arXiv:2611.04690, in arbitrary dimension.

* The coproduct and reverse-inclusion lemmas are credited below.
* The weighted shift argument uses two diagonals on a sum of successive
  truncations. The second diagonal consists of partial products of the first.
  Both have cones in the given subcategory by admissibility.
* A maximal image of cycles in each degree gives a map from a sum of
  bounded objects, leaving a cone with degreewise torsion.
* Use a bounded-below injective resolution I. Prove the assertion for
  Hom(M,I) by noetherian induction on the annihilator of a cyclic M.
  All triangles and coproducts stay over the original ring.
-/

-- Coproducts and reverse direction adapted from dynamicwebpaige, pending PR #218745.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ce3206b65a0d0f12c572122bd517daf9d743be80/reductions/arxiv-2611.04690.R1.lean#L29-L716
namespace Telescope

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated OMA.S_arxiv_2611_04690
open scoped TensorProduct DirectSum ChangeOfRings ZeroObject

universe u

section Coproducts

lemma shortComplex_homologyFunctor_preservesColimitsOfShape
    {C : Type*} [Category* C] [Abelian C]
    {J : Type*} [Category* J] [HasColimitsOfShape J C] [HasExactColimitsOfShape J C] :
    PreservesColimitsOfShape J (ShortComplex.homologyFunctor C) := by
  have : (colim : (J ⥤ C) ⥤ C).PreservesHomology :=
    Functor.preservesHomologyOfExact colim
  constructor
  intro F
  refine preservesColimit_of_preserves_colimit_cocone (ShortComplex.isColimitColimitCocone F) ?_
  let S : ShortComplex (J ⥤ C) := (ShortComplex.functorEquivalence J C).inverse.obj F
  let τ : ∀ j : J, (evaluation J C).obj j ⟶ colim := fun j =>
    { app := fun G => colimit.ι G j
      naturality := fun G₁ G₂ φ => by
        dsimp
        exact (colimit.ι_map φ j).symm }
  let eObj : ∀ j : J, F.obj j ≅ S.map ((evaluation J C).obj j) := fun j =>
    (((ShortComplex.functorEquivalence J C).counitIso.app F).symm).app j
  let eF : F ⋙ ShortComplex.homologyFunctor C ≅ S.homology :=
    NatIso.ofComponents
      (fun j => ShortComplex.homologyMapIso (eObj j) ≪≫ S.mapHomologyIso ((evaluation J C).obj j))
      (fun {j₁ j₂} f => by
        change ShortComplex.homologyMap (F.map f) ≫
            (ShortComplex.homologyMapIso (eObj j₂)).hom ≫
              (S.mapHomologyIso ((evaluation J C).obj j₂)).hom =
          ((ShortComplex.homologyMapIso (eObj j₁)).hom ≫
            (S.mapHomologyIso ((evaluation J C).obj j₁)).hom) ≫ S.homology.map f
        have h := ShortComplex.homologyMap_mapNatTrans (S := S) ((evaluation J C).map f)
        have hcomp : F.map f ≫ (eObj j₂).hom = (eObj j₁).hom ≫ S.mapNatTrans ((evaluation J C).map f) :=
          (((ShortComplex.functorEquivalence J C).counitIso.app F).inv).naturality f
        have hhom := congrArg (ShortComplex.homologyFunctor C).map hcomp
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hhom
        change ShortComplex.homologyMap (F.map f) ≫ (ShortComplex.homologyMapIso (eObj j₂)).hom =
          (ShortComplex.homologyMapIso (eObj j₁)).hom ≫
            ShortComplex.homologyMap (S.mapNatTrans ((evaluation J C).map f)) at hhom
        rw [h] at hhom
        calc ShortComplex.homologyMap (F.map f) ≫
              (ShortComplex.homologyMapIso (eObj j₂)).hom ≫
                (S.mapHomologyIso ((evaluation J C).obj j₂)).hom
            = (ShortComplex.homologyMap (F.map f) ≫ (ShortComplex.homologyMapIso (eObj j₂)).hom) ≫
                (S.mapHomologyIso ((evaluation J C).obj j₂)).hom := by rw [Category.assoc]
          _ = ((ShortComplex.homologyMapIso (eObj j₁)).hom ≫
                (S.mapHomologyIso ((evaluation J C).obj j₁)).hom ≫
                  ((evaluation J C).map f).app S.homology ≫
                    (S.mapHomologyIso ((evaluation J C).obj j₂)).inv) ≫
                (S.mapHomologyIso ((evaluation J C).obj j₂)).hom := by
              rw [hhom]
          _ = ((ShortComplex.homologyMapIso (eObj j₁)).hom ≫
                (S.mapHomologyIso ((evaluation J C).obj j₁)).hom) ≫ S.homology.map f := by
              rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
                ← Category.assoc]
              rfl)
  let hcolim : IsColimit ((Cocone.precompose eF.hom).obj (colimit.cocone S.homology)) :=
    (IsColimit.precomposeHomEquiv eF _).symm (colimit.isColimit S.homology)
  let ePt : (ShortComplex.colimitCocone F).pt ≅ S.map colim :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by
        change 𝟙 _ ≫ colimMap (F.whiskerLeft ShortComplex.π₁Toπ₂) =
          colimMap (F.whiskerLeft ShortComplex.π₁Toπ₂) ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id])
      (by
        change 𝟙 _ ≫ colimMap (F.whiskerLeft ShortComplex.π₂Toπ₃) =
          colimMap (F.whiskerLeft ShortComplex.π₂Toπ₃) ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id])
  let cIso : (ShortComplex.homologyFunctor C).mapCocone (ShortComplex.colimitCocone F) ≅
      (Cocone.precompose eF.hom).obj (colimit.cocone S.homology) :=
    Cocone.ext (ShortComplex.homologyMapIso ePt ≪≫ S.mapHomologyIso colim) (fun j => by
      change ShortComplex.homologyMap ((ShortComplex.colimitCocone F).ι.app j) ≫
          (ShortComplex.homologyMapIso ePt).hom ≫ (S.mapHomologyIso colim).hom =
        ((ShortComplex.homologyMapIso (eObj j)).hom ≫
          (S.mapHomologyIso ((evaluation J C).obj j)).hom) ≫ colimit.ι S.homology j
      have h := ShortComplex.homologyMap_mapNatTrans (S := S) (τ j)
      have hcomp : (ShortComplex.colimitCocone F).ι.app j ≫ ePt.hom =
          (eObj j).hom ≫ S.mapNatTrans (τ j) := by
        ext
        · change colimit.ι (F ⋙ ShortComplex.π₁) j ≫ 𝟙 _ = 𝟙 _ ≫ colimit.ι (F ⋙ ShortComplex.π₁) j
          rw [Category.comp_id, Category.id_comp]
        · change colimit.ι (F ⋙ ShortComplex.π₂) j ≫ 𝟙 _ = 𝟙 _ ≫ colimit.ι (F ⋙ ShortComplex.π₂) j
          rw [Category.comp_id, Category.id_comp]
        · change colimit.ι (F ⋙ ShortComplex.π₃) j ≫ 𝟙 _ = 𝟙 _ ≫ colimit.ι (F ⋙ ShortComplex.π₃) j
          rw [Category.comp_id, Category.id_comp]
      have hhom := congrArg (ShortComplex.homologyFunctor C).map hcomp
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hhom
      change ShortComplex.homologyMap ((ShortComplex.colimitCocone F).ι.app j) ≫
            (ShortComplex.homologyMapIso ePt).hom =
          (ShortComplex.homologyMapIso (eObj j)).hom ≫ ShortComplex.homologyMap (S.mapNatTrans (τ j)) at hhom
      rw [h] at hhom
      calc ShortComplex.homologyMap ((ShortComplex.colimitCocone F).ι.app j) ≫
            (ShortComplex.homologyMapIso ePt).hom ≫ (S.mapHomologyIso colim).hom
          = (ShortComplex.homologyMap ((ShortComplex.colimitCocone F).ι.app j) ≫
              (ShortComplex.homologyMapIso ePt).hom) ≫ (S.mapHomologyIso colim).hom := by
            rw [Category.assoc]
        _ = ((ShortComplex.homologyMapIso (eObj j)).hom ≫
              (S.mapHomologyIso ((evaluation J C).obj j)).hom ≫
                (τ j).app S.homology ≫ (S.mapHomologyIso colim).inv) ≫
              (S.mapHomologyIso colim).hom := by
            rw [hhom]
        _ = ((ShortComplex.homologyMapIso (eObj j)).hom ≫
              (S.mapHomologyIso ((evaluation J C).obj j)).hom) ≫ colimit.ι S.homology j := by
            rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
              ← Category.assoc])
  exact IsColimit.ofIsoColimit hcolim cIso.symm

lemma homologicalComplex_shortComplexFunctor_preservesColimitsOfShape
    {C : Type*} [Category* C] [Abelian C]
    {J : Type*} [Category* J] [HasColimitsOfShape J C] (n : ℤ) :
    PreservesColimitsOfShape J (HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) n) := by
  constructor
  intro F
  constructor
  intro c hc
  refine ⟨ShortComplex.isColimitOfIsColimitπ _ ?_ ?_ ?_⟩
  · exact isColimitOfPreserves (HomologicalComplex.eval C (ComplexShape.up ℤ) _) hc
  · exact isColimitOfPreserves (HomologicalComplex.eval C (ComplexShape.up ℤ) _) hc
  · exact isColimitOfPreserves (HomologicalComplex.eval C (ComplexShape.up ℤ) _) hc

lemma homologicalComplex_homologyFunctor_preservesColimitsOfShape
    {C : Type*} [Category* C] [Abelian C]
    {J : Type*} [Category* J] [HasColimitsOfShape J C] [HasExactColimitsOfShape J C] (n : ℤ) :
    PreservesColimitsOfShape J (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n) := by
  have := shortComplex_homologyFunctor_preservesColimitsOfShape (C := C) (J := J)
  have := homologicalComplex_shortComplexFunctor_preservesColimitsOfShape (C := C) (J := J) n
  have := comp_preservesColimitsOfShape
    (HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) n)
    (ShortComplex.homologyFunctor C) (J := J)
  exact preservesColimitsOfShape_of_natIso
    (HomologicalComplex.homologyFunctorIso C (ComplexShape.up ℤ) n).symm

lemma isColimit_cofan_of_mapCocone {C D : Type*} [Category* C] [Category* D]
    {I : Type*} {X : I → C} {Y : C} {incl : ∀ j, X j ⟶ Y}
    (F : C ⥤ D) (h : IsColimit (F.mapCocone (Cofan.mk Y incl))) :
    Nonempty (IsColimit (Cofan.mk (F.obj Y) (fun j => F.map (incl j)))) := by
  let e : Discrete.functor (fun j => F.obj (X j)) ≅ Discrete.functor X ⋙ F :=
    Discrete.natIso (fun ⟨j⟩ => Iso.refl _)
  let h' : IsColimit ((Cocone.precompose e.hom).obj (F.mapCocone (Cofan.mk Y incl))) :=
    (IsColimit.precomposeHomEquiv e _).symm h
  let cIso : (Cocone.precompose e.hom).obj (F.mapCocone (Cofan.mk Y incl)) ≅
      Cofan.mk (F.obj Y) (fun j => F.map (incl j)) :=
    Cocone.ext (Iso.refl _) (fun ⟨j⟩ => by simp [e])
  exact ⟨IsColimit.ofIsoColimit h' cIso⟩

lemma sigma_ι_comp_map {C : Type*} [Category* C] {I : Type*} {K L : I → C}
    [HasCoproduct K] [HasCoproduct L] (u : ∀ j, K j ⟶ L j) (j : I) :
    Sigma.ι K j ≫ Limits.Sigma.map u = u j ≫ Sigma.ι L j := by
  simp [Limits.Sigma.map]

lemma quasiIso_sigmaMap {R : Type u} [CommRing R] {I : Type u}
    {K L : I → CochainComplex (ModuleCat.{u} R) ℤ}
    (u : ∀ j, K j ⟶ L j) (hu : ∀ j, QuasiIso (u j)) :
    QuasiIso (Limits.Sigma.map u) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have := homologicalComplex_homologyFunctor_preservesColimitsOfShape
    (C := ModuleCat.{u} R) (J := Discrete I) n
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) n
  have h1' : IsColimit (H.mapCocone (Cofan.mk (∐ K) (Sigma.ι K))) :=
    isColimitOfPreserves H (coproductIsCoproduct K)
  have h2' : IsColimit (H.mapCocone (Cofan.mk (∐ L) (Sigma.ι L))) :=
    isColimitOfPreserves H (coproductIsCoproduct L)
  obtain ⟨h1⟩ := isColimit_cofan_of_mapCocone H h1'
  obtain ⟨h2⟩ := isColimit_cofan_of_mapCocone H h2'
  have hnat : ∀ j : I,
      H.map (Sigma.ι K j) ≫ H.map (Limits.Sigma.map u) = H.map (u j) ≫ H.map (Sigma.ι L j) := by
    intro j
    rw [← H.map_comp, ← H.map_comp, sigma_ι_comp_map]
  have hiso : ∀ j : I, IsIso (H.map (u j)) := fun j =>
    (quasiIsoAt_iff_isIso_homologyMap (u j) n).mp ((quasiIso_iff (u j)).mp (hu j) n)
  let c : Cofan (fun j => H.obj (L j)) :=
    Cofan.mk (H.obj (∐ K)) (fun j => inv (H.map (u j)) ≫ H.map (Sigma.ι K j))
  let invMap : H.obj (∐ L) ⟶ H.obj (∐ K) := h2.desc c
  refine ⟨⟨invMap, ?_, ?_⟩⟩
  · refine h1.hom_ext fun ⟨j⟩ => ?_
    change H.map (Sigma.ι K j) ≫ (H.map (Limits.Sigma.map u) ≫ invMap) =
      H.map (Sigma.ι K j) ≫ 𝟙 _
    rw [← Category.assoc, hnat j, Category.assoc]
    have hfac : H.map (Sigma.ι L j) ≫ invMap = inv (H.map (u j)) ≫ H.map (Sigma.ι K j) :=
      h2.fac c ⟨j⟩
    rw [hfac, IsIso.hom_inv_id_assoc, Category.comp_id]
  · refine h2.hom_ext fun ⟨j⟩ => ?_
    change H.map (Sigma.ι L j) ≫ (invMap ≫ H.map (Limits.Sigma.map u)) =
      H.map (Sigma.ι L j) ≫ 𝟙 _
    have hfac : H.map (Sigma.ι L j) ≫ invMap = inv (H.map (u j)) ≫ H.map (Sigma.ι K j) :=
      h2.fac c ⟨j⟩
    rw [← Category.assoc, hfac, Category.assoc, hnat j, IsIso.inv_hom_id_assoc, Category.comp_id]

lemma derived_coproduct_isColimit {R : Type u} [CommRing R] {I : Type u}
    (K : I → CochainComplex (ModuleCat.{u} R) ℤ) :
    letI : HasDerivedCategory (ModuleCat.{u} R) := HasDerivedCategory.standard _
    Nonempty (IsColimit (Cofan.mk (DerivedCategory.Q.obj (∐ K))
      (fun j => DerivedCategory.Q.map (Sigma.ι K j)))) := by
  let _ : HasDerivedCategory (ModuleCat.{u} R) := HasDerivedCategory.standard _
  let descFun (s : Cocone (Discrete.functor fun j => DerivedCategory.Q.obj (K j))) :
      DerivedCategory.Q.obj (∐ K) ⟶ s.pt := by
    let L := DerivedCategory.Q.objPreimage s.pt
    let eL : DerivedCategory.Q.obj L ≅ s.pt := DerivedCategory.Q.objObjPreimageIso s.pt
    have fac : ∀ j : I, ∃ (K' : CochainComplex (ModuleCat.{u} R) ℤ) (u : K' ⟶ K j)
        (_ : IsIso (DerivedCategory.Q.map u)) (g : K' ⟶ L),
        (s.ι.app (Discrete.mk j) : DerivedCategory.Q.obj (K j) ⟶ s.pt) ≫ eL.inv =
          inv (DerivedCategory.Q.map u) ≫ DerivedCategory.Q.map g :=
      fun j => DerivedCategory.right_fac ((s.ι.app (Discrete.mk j) : DerivedCategory.Q.obj (K j) ⟶ s.pt) ≫ eL.inv)
    let K' : I → CochainComplex (ModuleCat.{u} R) ℤ := fun j => (fac j).choose
    let u : ∀ j, K' j ⟶ K j := fun j => (fac j).choose_spec.choose
    have hu_iso : ∀ j, IsIso (DerivedCategory.Q.map (u j)) := fun j =>
      (fac j).choose_spec.choose_spec.choose
    let g : ∀ j, K' j ⟶ L := fun j =>
      (fac j).choose_spec.choose_spec.choose_spec.choose
    have hu_qi : QuasiIso (Limits.Sigma.map u) :=
      quasiIso_sigmaMap u (fun j => (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := u j)).mp (hu_iso j))
    have : IsIso (DerivedCategory.Q.map (Limits.Sigma.map u)) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := Limits.Sigma.map u)).mpr hu_qi
    exact inv (DerivedCategory.Q.map (Limits.Sigma.map u)) ≫ DerivedCategory.Q.map (Sigma.desc g) ≫ eL.hom
  refine ⟨{
    desc := descFun
    fac := fun s ⟨j⟩ => by
      dsimp only [Cofan.mk_pt, Cofan.mk_ι_app, Discrete.functor_obj_eq_as, descFun]
      let L := DerivedCategory.Q.objPreimage s.pt
      let eL : DerivedCategory.Q.obj L ≅ s.pt := DerivedCategory.Q.objObjPreimageIso s.pt
      have fac : ∀ k : I, ∃ (K' : CochainComplex (ModuleCat.{u} R) ℤ) (u : K' ⟶ K k)
          (_ : IsIso (DerivedCategory.Q.map u)) (g : K' ⟶ L),
          (s.ι.app (Discrete.mk k) : DerivedCategory.Q.obj (K k) ⟶ s.pt) ≫ eL.inv =
            inv (DerivedCategory.Q.map u) ≫ DerivedCategory.Q.map g :=
        fun k => DerivedCategory.right_fac ((s.ι.app (Discrete.mk k) : DerivedCategory.Q.obj (K k) ⟶ s.pt) ≫ eL.inv)
      let K' : I → CochainComplex (ModuleCat.{u} R) ℤ := fun k => (fac k).choose
      let u : ∀ k, K' k ⟶ K k := fun k => (fac k).choose_spec.choose
      have hu_iso : ∀ k, IsIso (DerivedCategory.Q.map (u k)) := fun k =>
        (fac k).choose_spec.choose_spec.choose
      let g : ∀ k, K' k ⟶ L := fun k =>
        (fac k).choose_spec.choose_spec.choose_spec.choose
      have hfac_eq : ∀ k, (s.ι.app (Discrete.mk k) : DerivedCategory.Q.obj (K k) ⟶ s.pt) ≫ eL.inv =
          inv (DerivedCategory.Q.map (u k)) ≫ DerivedCategory.Q.map (g k) := fun k =>
        (fac k).choose_spec.choose_spec.choose_spec.choose_spec
      have hu_qi : QuasiIso (Limits.Sigma.map u) :=
        quasiIso_sigmaMap u (fun k => (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := u k)).mp (hu_iso k))
      have : IsIso (DerivedCategory.Q.map (Limits.Sigma.map u)) :=
        (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := Limits.Sigma.map u)).mpr hu_qi
      have hcomm : DerivedCategory.Q.map (u j) ≫ DerivedCategory.Q.map (Sigma.ι K j) =
          DerivedCategory.Q.map (Sigma.ι K' j) ≫ DerivedCategory.Q.map (Limits.Sigma.map u) := by
        rw [← Functor.map_comp, ← Functor.map_comp, sigma_ι_comp_map]
      have hswap : DerivedCategory.Q.map (Sigma.ι K j) ≫ inv (DerivedCategory.Q.map (Limits.Sigma.map u)) =
          inv (DerivedCategory.Q.map (u j)) ≫ DerivedCategory.Q.map (Sigma.ι K' j) := by
        rw [IsIso.comp_inv_eq, Category.assoc, ← hcomm, IsIso.inv_hom_id_assoc]
      rw [← Category.assoc, hswap, Category.assoc, ← Category.assoc (DerivedCategory.Q.map (Sigma.ι K' j)),
        ← Functor.map_comp, Sigma.ι_desc, ← Category.assoc, ← hfac_eq j, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    uniq := fun s m hm => by
      let m' : DerivedCategory.Q.obj (∐ K) ⟶ s.pt := m
      set L := DerivedCategory.Q.objPreimage s.pt
      set eL : DerivedCategory.Q.obj L ≅ s.pt := DerivedCategory.Q.objObjPreimageIso s.pt
      set fac := fun k => DerivedCategory.right_fac ((s.ι.app ⟨k⟩ : DerivedCategory.Q.obj (K k) ⟶ s.pt) ≫ eL.inv)
      set K' : I → CochainComplex (ModuleCat.{u} R) ℤ := fun k => (fac k).choose
      set u : ∀ k, K' k ⟶ K k := fun k => (fac k).choose_spec.choose
      have hu_iso : ∀ k, IsIso (DerivedCategory.Q.map (u k)) := fun k =>
        (fac k).choose_spec.choose_spec.choose
      set g0 : ∀ k, K' k ⟶ L := fun k =>
        (fac k).choose_spec.choose_spec.choose_spec.choose
      have hfac_eq : ∀ k, (s.ι.app ⟨k⟩ : DerivedCategory.Q.obj (K k) ⟶ s.pt) ≫ eL.inv =
          inv (DerivedCategory.Q.map (u k)) ≫ DerivedCategory.Q.map (g0 k) := fun k =>
        (fac k).choose_spec.choose_spec.choose_spec.choose_spec
      have hu_qi : QuasiIso (Limits.Sigma.map u) :=
        quasiIso_sigmaMap u (fun k => (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := u k)).mp (hu_iso k))
      have : IsIso (DerivedCategory.Q.map (Limits.Sigma.map u)) :=
        (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := Limits.Sigma.map u)).mpr hu_qi
      let d : DerivedCategory.Q.obj (∐ K) ⟶ s.pt :=
        inv (DerivedCategory.Q.map (Limits.Sigma.map u)) ≫ DerivedCategory.Q.map (Sigma.desc g0) ≫ eL.hom
      have hd : ∀ j : I, DerivedCategory.Q.map (Sigma.ι K j) ≫ d = s.ι.app ⟨j⟩ := by
        intro j
        have hcomm : DerivedCategory.Q.map (u j) ≫ DerivedCategory.Q.map (Sigma.ι K j) =
            DerivedCategory.Q.map (Sigma.ι K' j) ≫ DerivedCategory.Q.map (Limits.Sigma.map u) := by
          rw [← Functor.map_comp, ← Functor.map_comp, sigma_ι_comp_map]
        have hswap : DerivedCategory.Q.map (Sigma.ι K j) ≫ inv (DerivedCategory.Q.map (Limits.Sigma.map u)) =
            inv (DerivedCategory.Q.map (u j)) ≫ DerivedCategory.Q.map (Sigma.ι K' j) := by
          rw [IsIso.comp_inv_eq, Category.assoc, ← hcomm, IsIso.inv_hom_id_assoc]
        dsimp [d]
        rw [← Category.assoc, hswap, Category.assoc, ← Category.assoc (DerivedCategory.Q.map (Sigma.ι K' j)),
          ← Functor.map_comp, Sigma.ι_desc, ← Category.assoc, ← hfac_eq j, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
      let Δ : DerivedCategory.Q.obj (∐ K) ⟶ DerivedCategory.Q.obj L := (m' - d) ≫ eL.inv
      suffices hΔ : Δ = 0 by
        have hsub : m' - d = 0 := by
          rw [← Category.comp_id (m' - d), ← eL.inv_hom_id, ← Category.assoc]
          change Δ ≫ eL.hom = 0
          rw [hΔ, Limits.zero_comp]
        exact sub_eq_zero.mp hsub
      obtain ⟨L', g, t, ht, hΔ_eq⟩ := DerivedCategory.left_fac Δ
      rw [hΔ_eq]
      suffices hg : DerivedCategory.Q.map g = 0 by rw [hg, Limits.zero_comp]
      have hιg : ∀ j : I, DerivedCategory.Q.map (Sigma.ι K j ≫ g) = 0 := by
        intro j
        have h1 : DerivedCategory.Q.map (Sigma.ι K j) ≫ Δ = 0 := by
          dsimp [Δ]
          rw [← Category.assoc, Preadditive.comp_sub, hd j]
          have hmj : DerivedCategory.Q.map (Sigma.ι K j) ≫ m' = s.ι.app ⟨j⟩ := hm ⟨j⟩
          rw [hmj, sub_self, Limits.zero_comp]
        rw [hΔ_eq, ← Category.assoc, ← Functor.map_comp] at h1
        exact (cancel_mono (inv (DerivedCategory.Q.map t))).mp (by simpa using h1)
      have hpre : ∀ j : I, ∃ (M : CochainComplex (ModuleCat.{u} R) ℤ) (v : M ⟶ K j),
          QuasiIso v ∧ Nonempty (Homotopy (v ≫ Sigma.ι K j ≫ g) 0) := by
        intro j
        have hqh : DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map (Sigma.ι K j ≫ g)) =
            DerivedCategory.Qh.map 0 := by
          have hnat := DerivedCategory.quotientCompQhIso_hom_naturality (Sigma.ι K j ≫ g)
          rw [hιg j, Limits.comp_zero] at hnat
          have h0 : DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map (Sigma.ι K j ≫ g)) = 0 :=
            (cancel_mono ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app L')).mp
              (hnat.trans Limits.zero_comp.symm)
          rw [h0, Functor.map_zero]
        rw [MorphismProperty.map_eq_iff_precomp DerivedCategory.Qh
          (HomotopyCategory.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))] at hqh
        obtain ⟨M_h, v_h, hv_h, hcomp⟩ := hqh
        obtain ⟨M, rfl⟩ := HomotopyCategory.quotient_obj_surjective M_h
        obtain ⟨v, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective v_h
        rw [Limits.comp_zero, ← Functor.map_comp] at hcomp
        have hv_qi : QuasiIso v := by
          rw [← DerivedCategory.isIso_Q_map_iff_quasiIso (φ := v)]
          have hv_iso : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map v)) :=
            (DerivedCategory.isIso_Qh_map_iff _).mpr hv_h
          have hnat := DerivedCategory.quotientCompQhIso_hom_naturality v
          have : DerivedCategory.Q.map v =
              (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).inv.app M ≫
              DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map v) ≫
              (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app (K j) := by
            rw [hnat, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
          rw [this]
          infer_instance
        exact ⟨M, v, hv_qi, (HomotopyCategory.quotient_map_eq_zero_iff _).mp hcomp⟩
      choose M v hv_qi hhom_ne using hpre
      let h : ∀ j, Homotopy (v j ≫ Sigma.ι K j ≫ g) 0 := fun j => Classical.choice (hhom_ne j)
      have hv_sum_qi : QuasiIso (Limits.Sigma.map v) := quasiIso_sigmaMap v hv_qi
      have : IsIso (DerivedCategory.Q.map (Limits.Sigma.map v)) :=
        (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := Limits.Sigma.map v)).mpr hv_sum_qi
      have hc' : ∀ i : ℤ, IsColimit
          ((HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℤ) i).mapCocone
            (Cofan.mk (∐ M) (Sigma.ι M))) := fun i =>
        isColimitOfPreserves (HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℤ) i)
          (coproductIsCoproduct M)
      let hc : ∀ i : ℤ, IsColimit
          (Cofan.mk ((∐ M).X i) (fun j => (Sigma.ι M j).f i)) := fun i =>
        Classical.choice (isColimit_cofan_of_mapCocone _ (hc' i))
      let H_hom : ∀ i k : ℤ, (∐ M).X i ⟶ L'.X k := fun i k =>
        (hc i).desc (Cofan.mk (L'.X k) (fun j => (h j).hom i k))
      have hH_fac : ∀ (i k : ℤ) (j : I), (Sigma.ι M j).f i ≫ H_hom i k = (h j).hom i k := by
        intro i k j
        exact (hc i).fac (Cofan.mk (L'.X k) (fun j => (h j).hom i k)) ⟨j⟩
      let H_tot : Homotopy (Limits.Sigma.map v ≫ g) 0 :=
        { hom := H_hom
          zero := fun i k hrel => by
            refine (hc i).hom_ext fun ⟨j⟩ => ?_
            change (Sigma.ι M j).f i ≫ H_hom i k = (Sigma.ι M j).f i ≫ 0
            rw [hH_fac, (h j).zero i k hrel, Limits.comp_zero]
          comm := fun i => by
            refine (hc i).hom_ext fun ⟨j⟩ => ?_
            change (Sigma.ι M j).f i ≫ (Limits.Sigma.map v ≫ g).f i =
              (Sigma.ι M j).f i ≫ (dNext i H_hom + prevD i H_hom + (0 : (∐ M) ⟶ L').f i)
            have hlhs : (Sigma.ι M j).f i ≫ (Limits.Sigma.map v ≫ g).f i =
                (v j ≫ Sigma.ι K j ≫ g).f i := by
              have hcomp : Sigma.ι M j ≫ Limits.Sigma.map v ≫ g = v j ≫ Sigma.ι K j ≫ g := by
                rw [← Category.assoc, sigma_ι_comp_map, Category.assoc]
              exact congrArg (fun φ : M j ⟶ L' => φ.f i) hcomp
            rw [hlhs, (h j).comm i]
            simp only [HomologicalComplex.zero_f_apply, add_zero, Preadditive.comp_add]
            congr 1
            · change (M j).d i ((ComplexShape.up ℤ).next i) ≫ (h j).hom ((ComplexShape.up ℤ).next i) i =
                (Sigma.ι M j).f i ≫ ((∐ M).d i ((ComplexShape.up ℤ).next i) ≫ H_hom ((ComplexShape.up ℤ).next i) i)
              calc (M j).d i ((ComplexShape.up ℤ).next i) ≫ (h j).hom ((ComplexShape.up ℤ).next i) i
                  = (M j).d i ((ComplexShape.up ℤ).next i) ≫
                      ((Sigma.ι M j).f ((ComplexShape.up ℤ).next i) ≫ H_hom ((ComplexShape.up ℤ).next i) i) :=
                    congrArg ((M j).d i ((ComplexShape.up ℤ).next i) ≫ ·) (hH_fac ((ComplexShape.up ℤ).next i) i j).symm
                _ = ((M j).d i ((ComplexShape.up ℤ).next i) ≫ (Sigma.ι M j).f ((ComplexShape.up ℤ).next i)) ≫
                      H_hom ((ComplexShape.up ℤ).next i) i := (Category.assoc _ _ _).symm
                _ = ((Sigma.ι M j).f i ≫ (∐ M).d i ((ComplexShape.up ℤ).next i)) ≫
                      H_hom ((ComplexShape.up ℤ).next i) i :=
                    congrArg (· ≫ H_hom ((ComplexShape.up ℤ).next i) i)
                      ((Sigma.ι M j).comm i ((ComplexShape.up ℤ).next i)).symm
                _ = (Sigma.ι M j).f i ≫ ((∐ M).d i ((ComplexShape.up ℤ).next i) ≫
                      H_hom ((ComplexShape.up ℤ).next i) i) := Category.assoc _ _ _
            · change (h j).hom i ((ComplexShape.up ℤ).prev i) ≫ L'.d ((ComplexShape.up ℤ).prev i) i =
                (Sigma.ι M j).f i ≫ (H_hom i ((ComplexShape.up ℤ).prev i) ≫ L'.d ((ComplexShape.up ℤ).prev i) i)
              calc (h j).hom i ((ComplexShape.up ℤ).prev i) ≫ L'.d ((ComplexShape.up ℤ).prev i) i
                  = ((Sigma.ι M j).f i ≫ H_hom i ((ComplexShape.up ℤ).prev i)) ≫ L'.d ((ComplexShape.up ℤ).prev i) i :=
                    congrArg (· ≫ L'.d ((ComplexShape.up ℤ).prev i) i) (hH_fac i ((ComplexShape.up ℤ).prev i) j).symm
                _ = (Sigma.ι M j).f i ≫ (H_hom i ((ComplexShape.up ℤ).prev i) ≫ L'.d ((ComplexShape.up ℤ).prev i) i) :=
                    Category.assoc _ _ _ }
      have hq_zero : DerivedCategory.Q.map (Limits.Sigma.map v ≫ g) = 0 := by
        have h1 : (HomotopyCategory.quotient _ _).map (Limits.Sigma.map v ≫ g) = 0 :=
          (HomotopyCategory.quotient_map_eq_zero_iff _).mpr ⟨H_tot⟩
        have hnat := DerivedCategory.quotientCompQhIso_hom_naturality (Limits.Sigma.map v ≫ g)
        rw [h1, Functor.map_zero, Limits.zero_comp] at hnat
        exact (cancel_epi ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app (∐ M))).mp
          (hnat.symm.trans Limits.comp_zero.symm)
      rw [Functor.map_comp] at hq_zero
      exact (cancel_epi (DerivedCategory.Q.map (Limits.Sigma.map v))).mp
        (hq_zero.trans Limits.comp_zero.symm)
  }⟩

lemma homologyFunctor_preservesCoproduct {R : Type u} [CommRing R] {I : Type u}
    (X : I → Derived R) (Y : Derived R) (inclusion : ∀ j, X j ⟶ Y)
    (hY : Nonempty (IsColimit (Cofan.mk Y inclusion))) (n : ℤ) :
    letI : HasDerivedCategory (ModuleCat.{u} R) := HasDerivedCategory.standard _
    Nonempty (IsColimit (Cofan.mk (cohomology Y n)
      (fun j => (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map (inclusion j)))) := by
  let _ : HasDerivedCategory (ModuleCat.{u} R) := HasDerivedCategory.standard _
  obtain ⟨hYc⟩ := hY
  let K : I → CochainComplex (ModuleCat.{u} R) ℤ := fun j => DerivedCategory.Q.objPreimage (X j)
  let eX : ∀ j, DerivedCategory.Q.obj (K j) ≅ X j := fun j =>
    DerivedCategory.Q.objObjPreimageIso (X j)
  obtain ⟨hQ⟩ := derived_coproduct_isColimit K
  let eNat : Discrete.functor (fun j => DerivedCategory.Q.obj (K j)) ≅ Discrete.functor X :=
    Discrete.natIso (fun ⟨j⟩ => eX j)
  let cY' : IsColimit ((Cocone.precompose eNat.hom).obj (Cofan.mk Y inclusion)) :=
    (IsColimit.precomposeHomEquiv eNat _).symm hYc
  let ePt : DerivedCategory.Q.obj (∐ K) ≅ Y :=
    hQ.coconePointUniqueUpToIso cY'
  have hePt : ∀ j : I, DerivedCategory.Q.map (Sigma.ι K j) ≫ ePt.hom = (eX j).hom ≫ inclusion j := by
    intro j
    exact hQ.comp_coconePointUniqueUpToIso_hom cY' ⟨j⟩
  have := homologicalComplex_homologyFunctor_preservesColimitsOfShape
    (C := ModuleCat.{u} R) (J := Discrete I) n
  let H_K := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.up ℤ) n
  obtain ⟨hH⟩ := isColimit_cofan_of_mapCocone H_K
    (isColimitOfPreserves H_K (coproductIsCoproduct K))
  let H_D := DerivedCategory.homologyFunctor (ModuleCat.{u} R) n
  let facIso := DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n
  let eHNat : Discrete.functor (fun j => cohomology (X j) n) ≅
      Discrete.functor (fun j => (K j).homology n) :=
    Discrete.natIso (fun ⟨j⟩ => H_D.mapIso (eX j).symm ≪≫ facIso.app (K j))
  let hH' : IsColimit ((Cocone.precompose eHNat.hom).obj
      (Cofan.mk ((∐ K).homology n) (fun j => H_K.map (Sigma.ι K j)))) :=
    (IsColimit.precomposeHomEquiv eHNat _).symm hH
  let cIso : Cofan.mk (cohomology Y n) (fun j => H_D.map (inclusion j)) ≅
      (Cocone.precompose eHNat.hom).obj
        (Cofan.mk ((∐ K).homology n) (fun j => H_K.map (Sigma.ι K j))) :=
    Cocone.ext (H_D.mapIso ePt.symm ≪≫ facIso.app (∐ K)) (fun ⟨j⟩ => by
      change H_D.map (inclusion j) ≫ H_D.map ePt.inv ≫ facIso.hom.app (∐ K) =
        (H_D.map (eX j).inv ≫ facIso.hom.app (K j)) ≫ H_K.map (Sigma.ι K j)
      have h1 : H_D.map (DerivedCategory.Q.map (Sigma.ι K j)) ≫ H_D.map ePt.hom =
          H_D.map (eX j).hom ≫ H_D.map (inclusion j) := by
        rw [← H_D.map_comp, ← H_D.map_comp, hePt j]
      have h2 : H_D.map (inclusion j) ≫ H_D.map ePt.inv =
          H_D.map (eX j).inv ≫ H_D.map (DerivedCategory.Q.map (Sigma.ι K j)) := by
        have hstep1 : H_D.map (eX j).inv ≫ H_D.map (eX j).hom = 𝟙 _ := by
          rw [← H_D.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
        have hstep2 : H_D.map ePt.hom ≫ H_D.map ePt.inv = 𝟙 _ := by
          rw [← H_D.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
        calc H_D.map (inclusion j) ≫ H_D.map ePt.inv
            = (H_D.map (eX j).inv ≫ H_D.map (eX j).hom) ≫ H_D.map (inclusion j) ≫ H_D.map ePt.inv := by
              rw [hstep1, Category.id_comp]
          _ = H_D.map (eX j).inv ≫ (H_D.map (eX j).hom ≫ H_D.map (inclusion j)) ≫ H_D.map ePt.inv := by
              rw [Category.assoc, Category.assoc]
          _ = H_D.map (eX j).inv ≫ (H_D.map (DerivedCategory.Q.map (Sigma.ι K j)) ≫ H_D.map ePt.hom) ≫
                H_D.map ePt.inv := by rw [← h1]
          _ = H_D.map (eX j).inv ≫ H_D.map (DerivedCategory.Q.map (Sigma.ι K j)) ≫
                (H_D.map ePt.hom ≫ H_D.map ePt.inv) := by rw [Category.assoc]
          _ = H_D.map (eX j).inv ≫ H_D.map (DerivedCategory.Q.map (Sigma.ι K j)) := by
              rw [hstep2, Category.comp_id]
      rw [← Category.assoc, h2, Category.assoc, Category.assoc]
      exact congrArg (H_D.map (eX j).inv ≫ ·)
        (DerivedCategory.homologyFunctorFactors_hom_naturality (Sigma.ι K j) n))
  exact ⟨IsColimit.ofIsoColimit hH' cIso.symm⟩

end Coproducts

section ReverseDirection

lemma module_finite_of_exact {R : Type u} [CommRing R] [IsNoetherianRing R]
    {A B C : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hex : Function.Exact f g)
    [Module.Finite R A] [Module.Finite R C] : Module.Finite R B := by
  have hrf : Module.Finite R (LinearMap.range f) := Module.Finite.range f
  have hker : Module.Finite R (LinearMap.ker g) := by
    rw [LinearMap.exact_iff.mp hex]
    exact hrf
  have hrg : Module.Finite R (LinearMap.range g) := inferInstance
  have hquot : Module.Finite R (B ⧸ LinearMap.ker g) :=
    Module.Finite.equiv g.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

lemma module_support_of_exact_subset {R : Type u} [CommRing R]
    {A B C : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hex : Function.Exact f g) :
    Module.support R B ⊆ Module.support R A ∪ Module.support R C := by
  intro p
  contrapose
  simp only [Set.mem_union, not_or, and_imp, Module.notMem_support_iff']
  intro hA hC b
  obtain ⟨r, hr, hgb⟩ := hC (g b)
  rw [← map_smul, hex] at hgb
  obtain ⟨a, ha⟩ := hgb
  obtain ⟨s, hs, hsa⟩ := hA a
  refine ⟨s * r, p.asIdeal.primeCompl.mul_mem hs hr, ?_⟩
  rw [mul_smul, ← ha, ← map_smul, hsa, map_zero]

lemma module_support_directSum_subset {R : Type u} [CommRing R]
    {I : Type u} [DecidableEq I] {M : I → Type u}
    [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)] :
    Module.support R (⨁ j, M j) ⊆ ⋃ j, Module.support R (M j) := by
  classical
  intro p
  contrapose
  simp only [Set.mem_iUnion, not_exists, Module.notMem_support_iff']
  intro hM v
  have hstep : ∀ j : I, ∃ r : R, r ∉ p.asIdeal ∧ r • v j = 0 := fun j => hM j (v j)
  choose r hr hr0 using hstep
  refine ⟨∏ j ∈ v.support, r j, p.asIdeal.primeCompl.prod_mem (fun j _ => hr j), ?_⟩
  ext j
  rw [DirectSum.smul_apply, DirectSum.zero_apply]
  by_cases hj : j ∈ v.support
  · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem r hj
    rw [hc, mul_comm, mul_smul, hr0 j, smul_zero]
  · rw [DFinsupp.notMem_support_iff.mp hj, smul_zero]

lemma module_finite_directSum_of_finite_support {R : Type u} [CommRing R]
    {I : Type u} [DecidableEq I] {M : I → Type u}
    [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]
    (hfin : ∀ j, Module.Finite R (M j))
    (hsupp : {j : I | ¬ Subsingleton (M j)}.Finite) :
    Module.Finite R (⨁ j, M j) := by
  classical
  let J : Finset I := hsupp.toFinset
  let φ : (∀ j : J, M j.1) →ₗ[R] (⨁ j, M j) :=
    { toFun := fun f => ∑ j : J, DirectSum.lof R I M j.1 (f j)
      map_add' := fun f g => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] }
  have hsurj : Function.Surjective φ := by
    intro v
    refine ⟨fun j => v j.1, ?_⟩
    dsimp [φ]
    symm
    calc v = ∑ j ∈ v.support, DirectSum.lof R I M j (v j) := (DirectSum.sum_support_of v).symm
      _ = ∑ j ∈ J, DirectSum.lof R I M j (v j) := by
          refine Finset.sum_subset ?_ ?_
          · intro j hj
            rw [Set.Finite.mem_toFinset]
            intro hsub
            exact DFinsupp.mem_support_iff.mp hj (Subsingleton.elim _ 0)
          · intro j _ hj
            rw [DFinsupp.notMem_support_iff.mp hj, map_zero]
      _ = ∑ j : J, DirectSum.lof R I M j.1 (v j.1) := (Finset.sum_coe_sort J _).symm
  have : ∀ j : J, Module.Finite R (M j.1) := fun j => hfin j.1
  exact Module.Finite.of_surjective φ hsurj

lemma good_localizing {R : Type u} [CommRing R] [IsNoetherianRing R]
    (W : Set (PrimeSpectrum R)) :
    RelativelyLocalizing (fun X : Derived R => IsBelowFinite X ∧ IsSupported W X) := by
  let _ : HasDerivedCategory (ModuleCat.{u} R) := HasDerivedCategory.standard _
  let S : ObjectProperty (Derived R) := fun Z => IsBelowFinite Z ∧ IsSupported W Z
  have hS_iso : S.IsClosedUnderIsomorphisms :=
    { of_iso := fun {A B} e ⟨⟨⟨b, hb⟩, hfin⟩, hsupp⟩ => by
        refine ⟨⟨⟨b, DerivedCategory.TStructure.t.isGE_of_iso e b⟩, ?_⟩, ?_⟩
        · intro i
          have := hfin i
          exact Module.Finite.equiv
            ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapIso e).toLinearEquiv
        · intro i
          have hEq := (((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapIso e).toLinearEquiv).support_eq
          rw [← hEq]
          exact hsupp i }
  have hS_zero : S.ContainsZero := by
    refine ⟨⟨0, Limits.isZero_zero _, ?_⟩⟩
    refine ⟨⟨⟨0, ?_⟩, ?_⟩, ?_⟩
    · rw [DerivedCategory.isGE_iff]
      intro i _
      exact (Limits.isZero_zero _).of_iso
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapZeroObject)
    · intro i
      have h0 : IsZero (cohomology (0 : Derived R) i) :=
        (Limits.isZero_zero _).of_iso
          ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapZeroObject)
      have : Subsingleton (cohomology (0 : Derived R) i) := ModuleCat.subsingleton_of_isZero h0
      exact inferInstance
    · intro i
      have h0 : IsZero (cohomology (0 : Derived R) i) :=
        (Limits.isZero_zero _).of_iso
          ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapZeroObject)
      have : Subsingleton (cohomology (0 : Derived R) i) := ModuleCat.subsingleton_of_isZero h0
      rw [Module.support_eq_empty]
      exact Set.empty_subset W
  have hS_shift : S.IsStableUnderShift ℤ := by
    refine ⟨fun n => ⟨fun Z ⟨⟨⟨b, hb⟩, hfin⟩, hsupp⟩ => ?_⟩⟩
    refine ⟨⟨⟨b - n, ?_⟩, ?_⟩, ?_⟩
    · rw [DerivedCategory.isGE_iff] at hb ⊢
      intro i hi
      let e : cohomology ((shiftFunctor (Derived R) n).obj Z) i ≅ cohomology Z (n + i) :=
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).shiftIso n i (n + i) rfl).app Z
      exact (hb (n + i) (by omega)).of_iso e
    · intro i
      let e : cohomology ((shiftFunctor (Derived R) n).obj Z) i ≅ cohomology Z (n + i) :=
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).shiftIso n i (n + i) rfl).app Z
      have := hfin (n + i)
      exact Module.Finite.equiv e.symm.toLinearEquiv
    · intro i
      let e : cohomology ((shiftFunctor (Derived R) n).obj Z) i ≅ cohomology Z (n + i) :=
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).shiftIso n i (n + i) rfl).app Z
      rw [e.toLinearEquiv.support_eq]
      exact hsupp (n + i)
  have hS_ext : S.IsTriangulatedClosed₂ := by
    refine ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT ⟨⟨⟨b₁, hb₁⟩, hfin₁⟩, hsupp₁⟩
        ⟨⟨⟨b₃, hb₃⟩, hfin₃⟩, hsupp₃⟩ => ?_
    refine ⟨⟨⟨min b₁ b₃, ?_⟩, ?_⟩, ?_⟩
    · rw [DerivedCategory.isGE_iff] at hb₁ hb₃ ⊢
      intro i hi
      have h1 : Subsingleton (cohomology T.obj₁ i) :=
        ModuleCat.subsingleton_of_isZero (hb₁ i (lt_of_lt_of_le hi (min_le_left b₁ b₃)))
      have h3 : Subsingleton (cohomology T.obj₃ i) :=
        ModuleCat.subsingleton_of_isZero (hb₃ i (lt_of_lt_of_le hi (min_le_right b₁ b₃)))
      have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (DerivedCategory.HomologySequence.exact₂ T hT i)
      have : Subsingleton (cohomology T.obj₂ i) := subsingleton_of_forall_eq 0 fun y => by
        have hy : ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map T.mor₂) y = 0 :=
          Subsingleton.elim _ 0
        obtain ⟨x, hx⟩ := (hex y).mp hy
        rw [← hx, Subsingleton.elim x 0, map_zero]
      exact ModuleCat.isZero_of_subsingleton _
    · intro i
      have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (DerivedCategory.HomologySequence.exact₂ T hT i)
      have := hfin₁ i
      have := hfin₃ i
      exact module_finite_of_exact hex
    · intro i
      have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (DerivedCategory.HomologySequence.exact₂ T hT i)
      exact (module_support_of_exact_subset hex).trans (Set.union_subset (hsupp₁ i) (hsupp₃ i))
  have hS_tri : S.IsTriangulated := ⟨⟩
  have hS_ret : S.IsStableUnderRetracts :=
    { of_retract := fun {A B} ret ⟨⟨⟨b, hb⟩, hfin⟩, hsupp⟩ => by
        have hsurj : ∀ i : ℤ, Function.Surjective
            ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map ret.r).hom := by
          intro i a
          refine ⟨((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map ret.i) a, ?_⟩
          have hr := congrArg (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map ret.retract
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at hr
          exact congrArg (fun f : cohomology A i ⟶ cohomology A i => f a) hr
        refine ⟨⟨⟨b, ?_⟩, ?_⟩, ?_⟩
        · rw [DerivedCategory.isGE_iff] at hb ⊢
          intro i hi
          have hsubB : Subsingleton (cohomology B i) := ModuleCat.subsingleton_of_isZero (hb i hi)
          have : Subsingleton (cohomology A i) := subsingleton_of_forall_eq 0 fun a => by
            obtain ⟨y, rfl⟩ := hsurj i a
            rw [Subsingleton.elim y 0, map_zero]
          exact ModuleCat.isZero_of_subsingleton _
        · intro i
          have := hfin i
          exact Module.Finite.of_surjective _ (hsurj i)
        · intro i
          exact (Module.support_subset_of_surjective _ (hsurj i)).trans (hsupp i) }
  have hS_rel : RelativelyLocalizing S := by
    refine ⟨fun _ h => h.1, hS_iso, hS_tri, hS_ret, ?_⟩
    intro I Z hSZ ⟨⟨b, hb⟩, hfin_supp⟩ Y incl hY
    classical
    refine ⟨⟨⟨b, ?_⟩, ?_⟩, ?_⟩
    · rw [DerivedCategory.isGE_iff]
      intro i hi
      obtain ⟨hc⟩ := homologyFunctor_preservesCoproduct Z Y incl hY i
      let eIso : cohomology Y i ≅ ModuleCat.of R (⨁ j : I, cohomology (Z j) i) :=
        hc.coconePointUniqueUpToIso (ModuleCat.coproductCoconeIsColimit (fun j => cohomology (Z j) i))
      have : ∀ j : I, Subsingleton (cohomology (Z j) i) := fun j =>
        ModuleCat.subsingleton_of_isZero ((DerivedCategory.isGE_iff (Z j) b).mp (hb j) i hi)
      have : Subsingleton (⨁ j : I, cohomology (Z j) i) := by
        refine subsingleton_of_forall_eq 0 fun v => ?_
        ext j
        exact Subsingleton.elim _ 0
      exact (ModuleCat.isZero_of_subsingleton _).of_iso eIso
    · intro i
      obtain ⟨hc⟩ := homologyFunctor_preservesCoproduct Z Y incl hY i
      let eIso : cohomology Y i ≅ ModuleCat.of R (⨁ j : I, cohomology (Z j) i) :=
        hc.coconePointUniqueUpToIso (ModuleCat.coproductCoconeIsColimit (fun j => cohomology (Z j) i))
      have hsupp' : {j : I | ¬ Subsingleton (cohomology (Z j) i)}.Finite := by
        refine (hfin_supp i).subset ?_
        intro j hj hzero
        exact hj (ModuleCat.subsingleton_of_isZero hzero)
      have := module_finite_directSum_of_finite_support (fun j => (hSZ j).1.2 i) hsupp'
      exact Module.Finite.equiv eIso.symm.toLinearEquiv
    · intro i
      obtain ⟨hc⟩ := homologyFunctor_preservesCoproduct Z Y incl hY i
      let eIso : cohomology Y i ≅ ModuleCat.of R (⨁ j : I, cohomology (Z j) i) :=
        hc.coconePointUniqueUpToIso (ModuleCat.coproductCoconeIsColimit (fun j => cohomology (Z j) i))
      rw [eIso.toLinearEquiv.support_eq]
      exact module_support_directSum_subset.trans (Set.iUnion_subset fun j => (hSZ j).2 i)
  exact hS_rel

lemma reverse_direction {R : Type u} [CommRing R] [IsNoetherianRing R]
    (W : Set (PrimeSpectrum R)) (X : Derived R)
    (hX : InGeneratedSubcategory W X) :
    IsBelowFinite X ∧ IsSupported W X := by
  exact hX _ (good_localizing W) (fun _ h => ⟨h.1, h.2.1⟩)

end ReverseDirection
end Telescope

namespace Telescope

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
  CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  CategoryTheory.Category OMA.S_arxiv_2611_04690
open scoped ZeroObject

universe u
noncomputable section

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C] {S : ObjectProperty C} [S.IsTriangulated] [S.IsClosedUnderIsomorphisms]

lemma trW_of_precomp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : S.trW f) (hfg : S.trW (f ≫ g)) : S.trW g := by
  obtain ⟨_, _, _, h₁, s₁⟩ := hf
  obtain ⟨_, _, _, h₃, s₃⟩ := hfg
  obtain ⟨_, _, _, h₂⟩ := distinguished_cocone_triangle g
  exact ⟨_, _, _, h₂, S.ext_of_isTriangulatedClosed₃ _ (someOctahedron rfl h₁ h₂ h₃).mem s₁ s₃⟩

lemma trW_of_postcomp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : S.trW g) (hfg : S.trW (f ≫ g)) : S.trW f := by
  obtain ⟨_, _, _, h₂, s₂⟩ := hg
  obtain ⟨_, _, _, h₃, s₃⟩ := hfg
  obtain ⟨_, _, _, h₁⟩ := distinguished_cocone_triangle f
  exact ⟨_, _, _, h₁, S.ext_of_isTriangulatedClosed₁ _ (someOctahedron rfl h₁ h₂ h₃).mem s₃ s₂⟩

lemma trW_scalar_transfer {R : Type*} [CommRing R] [CategoryTheory.Linear R C]
    {X Y : C} {f : X ⟶ Y} (hf : S.trW f) (c : R)
    (hx : S.trW (c • 𝟙 X)) : S.trW (c • 𝟙 Y) := by
  apply trW_of_precomp hf
  rw [Linear.comp_smul, comp_id, ← id_comp f, ← Linear.smul_comp]
  exact S.trW.comp_mem _ _ hx hf

/-- Cancel a weighted shift using a diagonal map of partial products. -/
lemma weighted_cancellation [S.IsStableUnderRetracts] {X U : C}
    (T G D A : U ⟶ U) (e : X ⟶ U) (r : U ⟶ X) (her : e ≫ r = 𝟙 X)
    (hT : IsIso (𝟙 U - T)) (hG : IsIso (G - 𝟙 U))
    (hTG : T ≫ G = A) (heG : e ≫ G = 0)
    (hD : D ≫ G = G ≫ D ≫ A) (hd : S.trW D) (ha : S.trW A) : S X := by
  have hw : S.trW (G - A) := by
    apply trW_of_precomp hd
    have he : D ≫ (G - A) = (G - 𝟙 U) ≫ D ≫ A := by
      rw [comp_sub, sub_comp, id_comp, hD]
    rw [he]
    exact S.trW.comp_mem _ _ (S.trW_of_isIso _) (S.trW.comp_mem _ _ hd ha)
  have hg : S.trW G := by
    apply trW_of_precomp (S.trW_of_isIso (𝟙 U - T))
    rw [sub_comp, id_comp, hTG]
    exact hw
  obtain ⟨Z, f, g, h, hz⟩ := (S.trW_iff' G).mp hg
  obtain ⟨i, hi⟩ := Triangle.coyoneda_exact₂ _ h e heG
  change X ⟶ Z at i
  change e = i ≫ f at hi
  exact S.prop_of_retract ⟨i, f ≫ r, by rw [← assoc, ← hi, her]⟩ hz

end
end Telescope

namespace Telescope

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
  CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  CategoryTheory.Category OMA.S_arxiv_2611_04690
open scoped ZeroObject

universe u
noncomputable section

variable {C : Type*} [Category* C]


lemma cofan_ext {I : Type*} {X : I → C} {U : C}
    {e : ∀ i, X i ⟶ U} (h : IsColimit (Cofan.mk U e))
    {V : C} {f g : U ⟶ V} (he : ∀ i, e i ≫ f = e i ≫ g) : f = g :=
  h.hom_ext fun ⟨i⟩ => he i

lemma cofan_desc {I : Type*} {X : I → C} {U : C}
    {e : ∀ i, X i ⟶ U} (h : IsColimit (Cofan.mk U e))
    {V : C} (f : ∀ i, X i ⟶ V) : ∃ g : U ⟶ V, ∀ i, e i ≫ g = f i :=
  ⟨h.desc (Cofan.mk V f), fun i => h.fac _ ⟨i⟩⟩

variable [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The cone of a diagonal map is a coproduct of cones. -/
lemma sum_cones {I : Type*} {X Z : I → C} {U V : C}
    {e : ∀ i, X i ⟶ U} (hu : IsColimit (Cofan.mk U e))
    {A : U ⟶ U} {B : U ⟶ V} {D : V ⟶ U⟦(1 : ℤ)⟧}
    (ht : Triangle.mk A B D ∈ distTriang C)
    {a : ∀ i, X i ⟶ X i} {b : ∀ i, X i ⟶ Z i} {d : ∀ i, Z i ⟶ (X i)⟦(1 : ℤ)⟧}
    (hts : ∀ i, Triangle.mk (a i) (b i) (d i) ∈ distTriang C)
    (ha : ∀ i, a i ≫ e i = e i ≫ A) :
    ∃ j : ∀ i, Z i ⟶ V, Nonempty (IsColimit (Cofan.mk V j)) := by
  have hcomp (i : I) : ∃ j : Z i ⟶ V, b i ≫ j = e i ≫ B ∧ d i ≫ (e i)⟦1⟧' = j ≫ D :=
    complete_distinguished_triangle_morphism _ _ (hts i) ht (e i) (e i) (ha i)
  choose j hj hk using hcomp
  obtain ⟨hs⟩ := isColimit_cofan_of_mapCocone (shiftFunctor C (1 : ℤ))
    (isColimitOfPreserves _ hu)
  have hda : D ≫ A⟦1⟧' = 0 := comp_distTriang_mor_zero₃₁ _ ht
  have hdesc (s : Cofan Z) : ∃ m : V ⟶ s.pt, ∀ i, j i ≫ m = s.inj i := by
    obtain ⟨v, hv⟩ := cofan_desc hu (fun i => b i ≫ s.inj i)
    have hAv : A ≫ v = 0 := by
      apply cofan_ext hu
      intro i
      have h0 : a i ≫ b i = 0 := comp_distTriang_mor_zero₁₂ _ (hts i)
      rw [← assoc, ← ha, assoc, hv, ← assoc, h0, zero_comp, comp_zero]
    obtain ⟨w, hw⟩ : ∃ w : V ⟶ s.pt, v = B ≫ w := Triangle.yoneda_exact₂ _ ht v hAv
    have hres (i : I) : ∃ l : (X i)⟦(1 : ℤ)⟧ ⟶ s.pt, s.inj i - j i ≫ w = d i ≫ l := by
      refine Triangle.yoneda_exact₃ _ (hts i) _ ?_
      change b i ≫ (s.inj i - j i ≫ w) = 0
      rw [comp_sub, ← assoc, hj, assoc, ← hw, hv, sub_self]
    choose l hl using hres
    obtain ⟨l', hl'⟩ := cofan_desc hs l
    refine ⟨D ≫ l' + w, fun i => ?_⟩
    rw [comp_add, ← assoc, ← hk, assoc, hl', ← hl, sub_add_cancel]
  choose m hm using hdesc
  refine ⟨j, ⟨Cofan.IsColimit.mk _ m hm ?_⟩⟩
  intro s w hw
  change V ⟶ s.pt at w
  change ∀ i, j i ≫ w = s.inj i at hw
  let f := w - m s
  have hjf : ∀ i, j i ≫ f = 0 := fun i => by
    unfold f
    rw [comp_sub, hw, hm, sub_self]
  have hBf : B ≫ f = 0 := by
    apply cofan_ext hu
    intro i
    rw [← assoc, ← hj, assoc, hjf, comp_zero, comp_zero]
  obtain ⟨v, hv⟩ : ∃ v : U⟦(1 : ℤ)⟧ ⟶ s.pt, f = D ≫ v := Triangle.yoneda_exact₃ _ ht f hBf
  have hfac (i : I) : ∃ l : (X i)⟦(1 : ℤ)⟧ ⟶ s.pt, (e i)⟦1⟧' ≫ v = (-(a i)⟦1⟧') ≫ l := by
    refine Triangle.yoneda_exact₃ _ (rot_of_distTriang _ (hts i)) _ ?_
    change d i ≫ (e i)⟦1⟧' ≫ v = 0
    rw [← assoc, hk, assoc, ← hv, hjf]
  choose l hl using hfac
  obtain ⟨l', hl'⟩ := cofan_desc hs l
  have hv' : v = (-A⟦1⟧') ≫ l' := by
    apply cofan_ext hs
    intro i
    rw [hl, ← assoc, comp_neg, neg_comp, neg_comp, ← Functor.map_comp, ← ha, Functor.map_comp, assoc, hl']
  apply sub_eq_zero.mp
  change f = 0
  rw [hv, hv', ← assoc, comp_neg, neg_comp, hda, zero_comp, neg_zero]

end
end Telescope

namespace Telescope

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
  CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  CategoryTheory.Category OMA.S_arxiv_2611_04690
open scoped ZeroObject

universe u
noncomputable section

section

variable {C : Type*} [Category* C] [Preadditive C]
  {X : ℕ → C} {U : C} (e : ∀ i, X i ⟶ U)
  (ext : ∀ {f g : U ⟶ U}, (∀ i, e i ≫ f = e i ≫ g) → f = g)
  (N : ℕ) (van : ∀ i, N ≤ i → IsZero (X i))

include ext van

lemma forward_nilpotent {T : U ⟶ U} (q : ∀ i, X i ⟶ X (i+1))
    (h : ∀ i, e i ≫ T = q i ≫ e (i+1)) : IsNilpotent (End.of T) := by
  have hpow (m i : ℕ) (hm : N ≤ i + m) : e i ≫ (End.of T)^m = 0 := by
    induction m generalizing i with
    | zero => exact (van i (by omega)).eq_of_src _ _
    | succ m ih =>
      rw [pow_succ, End.mul_def]
      change e i ≫ T ≫ (End.of T)^m = 0
      rw [← assoc, h, assoc, ih (i+1) (by omega), comp_zero]
  refine ⟨N, End.ext (ext ?_)⟩
  intro i
  change e i ≫ (End.of T)^N = e i ≫ 0
  rw [hpow N i (by omega), comp_zero]

lemma backward_nilpotent {G : U ⟶ U} (v : ∀ i, X (i+1) ⟶ X i)
    (hz : e 0 ≫ G = 0) (h : ∀ i, e (i+1) ≫ G = v i ≫ e i) : IsNilpotent (End.of G) := by
  have hpow (m i : ℕ) (hm : i < m) : e i ≫ (End.of G)^m = 0 := by
    induction m generalizing i with
    | zero => omega
    | succ m ih =>
      rw [pow_succ, End.mul_def]
      change e i ≫ G ≫ (End.of G)^m = 0
      rw [← assoc]
      cases i with
      | zero => rw [hz, zero_comp]
      | succ i => rw [h, assoc, ih i (by omega), comp_zero]
  refine ⟨N, End.ext (ext ?_)⟩
  intro i
  rcases lt_or_ge i N with hi | hi
  · change e i ≫ (End.of G)^N = e i ≫ 0
    rw [hpow N i hi, comp_zero]
  · exact (van i hi).eq_of_src _ _

end

local instance (R : Type u) [CommRing R] : HasDerivedCategory (ModuleCat.{u} R) :=
  HasDerivedCategory.standard _

lemma shift_iso {R : Type u} [CommRing R] {X : ℕ → Derived R} {U : Derived R}
    {e : ∀ i, X i ⟶ U} (hu : IsColimit (Cofan.mk U fun i : ULift.{u} ℕ => e i.down))
    {T G : U ⟶ U} (q : ∀ i, X i ⟶ X (i+1)) (v : ∀ i, X (i+1) ⟶ X i)
    (ht : ∀ i, e i ≫ T = q i ≫ e (i+1))
    (hz : e 0 ≫ G = 0) (hg : ∀ i, e (i+1) ≫ G = v i ≫ e i)
    (b : ℤ) (hb : ∀ i, (X i).IsGE (b+i)) :
    IsIso (𝟙 U - T) ∧ IsIso (G - 𝟙 U) := by
  rw [DerivedCategory.isIso_iff, DerivedCategory.isIso_iff, ← forall_and]
  intro n
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} R) n
  let N := (n-b).toNat+1
  let F := fun i => H.map (e i)
  have ext {f g : H.obj U ⟶ H.obj U} (he : ∀ i, F i ≫ f = F i ≫ g) : f = g := by
    obtain ⟨hc⟩ := homologyFunctor_preservesCoproduct (fun i : ULift.{u} ℕ => X i.down) U
      (fun i => e i.down) ⟨hu⟩ n
    exact cofan_ext hc fun i => he i.down
  have van (i : ℕ) (hi : N ≤ i) : IsZero (H.obj (X i)) :=
    (DerivedCategory.isGE_iff _ _).mp (hb i) n (by unfold N at hi; omega)
  have nilT : IsNilpotent (End.of (H.map T)) :=
    forward_nilpotent F ext N van (fun i => H.map (q i)) (fun i => by
      unfold F
      rw [← Functor.map_comp, ht, Functor.map_comp])
  have nilG : IsNilpotent (End.of (H.map G)) :=
    backward_nilpotent F ext N van (fun i => H.map (v i)) (by
      unfold F
      rw [← Functor.map_comp, hz, Functor.map_zero]) (fun i => by
      unfold F
      rw [← Functor.map_comp, hg, Functor.map_comp])
  rw [Functor.map_sub, Functor.map_sub, CategoryTheory.Functor.map_id]
  exact ⟨(isUnit_iff_isIso (1 - End.of (H.map T))).mp nilT.isUnit_one_sub,
    (isUnit_iff_isIso (End.of (H.map G) - 1)).mp nilG.isUnit_sub_one⟩

end
end Telescope

namespace Telescope

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
  CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  CategoryTheory.Category OMA.S_arxiv_2611_04690
open scoped ZeroObject

universe u
noncomputable section

local instance (R : Type u) [CommRing R] : HasDerivedCategory (ModuleCat.{u} R) :=
  HasDerivedCategory.standard _

variable {R : Type u} [CommRing R]


lemma sum_exists (X : ℕ → Derived R) :
    ∃ (U : Derived R) (e : ∀ i, X i ⟶ U),
    Nonempty (IsColimit (Cofan.mk U fun i : ULift.{u} ℕ => e i.down)) := by
  let K : ULift.{u} ℕ → CochainComplex (ModuleCat.{u} R) ℤ :=
    fun i => DerivedCategory.Q.objPreimage (X i.down)
  let E : ∀ i : ULift.{u} ℕ, DerivedCategory.Q.obj (K i) ≅ X i.down :=
    fun i => DerivedCategory.Q.objObjPreimageIso (X i.down)
  let U := DerivedCategory.Q.obj (∐ K)
  let e : ∀ i, X i ⟶ U :=
    fun i => (E ⟨i⟩).inv ≫ DerivedCategory.Q.map (Sigma.ι K ⟨i⟩)
  let α : Discrete.functor (fun i => DerivedCategory.Q.obj (K i)) ≅
      Discrete.functor (fun i : ULift.{u} ℕ => X i.down) := Discrete.natIso fun ⟨i⟩ => E i
  obtain ⟨hu⟩ := derived_coproduct_isColimit K
  refine ⟨U, e, ⟨IsColimit.precomposeHomEquiv α _ ?_⟩⟩
  refine IsColimit.ofIsoColimit hu (Cocone.ext (Iso.refl _) ?_)
  rintro ⟨⟨i⟩⟩
  change DerivedCategory.Q.map (Sigma.ι K ⟨i⟩) ≫ 𝟙 U = (E ⟨i⟩).hom ≫ e i
  unfold e
  rw [comp_id, Iso.hom_inv_id_assoc]

lemma trW_sum {S : ObjectProperty (Derived R)} (hs : RelativelyLocalizing S)
    {X : ℕ → Derived R} {U : Derived R} {e : ∀ i, X i ⟶ U}
    (hu : IsColimit (Cofan.mk U fun i : ULift.{u} ℕ => e i.down))
    (b : ℤ) (hb : ∀ i, (X i).IsGE (b+i))
    (a : ∀ i, X i ⟶ X i) (A : U ⟶ U)
    (ha : ∀ i, a i ≫ e i = e i ≫ A) (hw : ∀ i, S.trW (a i)) :
    S.trW A := by
  have hc (i : ℕ) := (S.trW_iff (a i)).mp (hw i)
  choose Z f g hf hz using hc
  obtain ⟨V, F, G, ht⟩ := distinguished_cocone_triangle A
  obtain ⟨j, hj⟩ := sum_cones (X := fun i : ULift.{u} ℕ => X i.down)
    (Z := fun i => Z i.down) (a := fun i => a i.down)
    (b := fun i => f i.down) (d := fun i => g i.down)
    hu ht (fun i => hf i.down) (fun i => ha i.down)
  refine ⟨V, F, G, ht, hs.2.2.2.2 (ULift.{u} ℕ) (fun i => Z i.down)
    (fun i => hz i.down) ?_ V j hj⟩
  have zero (i : ℕ) (n : ℤ) (hn : n < b + i - 1) : IsZero (cohomology (Z i) n) := by
    have HX := (DerivedCategory.isGE_iff _ _).mp (hb i)
    exact (DerivedCategory.HomologySequence.exact₃ _ (hf i) n (n+1) rfl).isZero_X₂
      ((HX n (by omega)).eq_of_src _ _) ((HX (n+1) (by omega)).eq_of_tgt _ _)
  refine ⟨⟨b-1, fun i => (DerivedCategory.isGE_iff _ _).mpr fun n hn =>
    zero i.down n (by omega)⟩, ?_⟩
  intro n
  refine ((Set.finite_Iic (n-b+1).toNat).image (ULift.up : ℕ → ULift.{u} ℕ)).subset ?_
  rintro ⟨i⟩ hi
  change ¬ IsZero (cohomology (Z i) n) at hi
  refine ⟨i, ?_, rfl⟩
  change i ≤ (n-b+1).toNat
  by_contra hn
  exact hi (zero i n (by omega))

end
end Telescope

namespace Telescope

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
  CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  CategoryTheory.Category OMA.S_arxiv_2611_04690
open scoped ZeroObject

universe u
noncomputable section

local instance (R : Type u) [CommRing R] : HasDerivedCategory (ModuleCat.{u} R) :=
  HasDerivedCategory.standard _

variable {R : Type u} [CommRing R]


lemma ulift_desc {X : ℕ → Derived R} {U : Derived R} {e : ∀ i, X i ⟶ U}
    (hu : IsColimit (Cofan.mk U fun i : ULift.{u} ℕ => e i.down))
    {V : Derived R} (f : ∀ i, X i ⟶ V) :
    ∃ m : U ⟶ V, ∀ i, e i ≫ m = f i := by
  obtain ⟨m, hm⟩ := cofan_desc hu (fun i => f i.down)
  exact ⟨m, fun i => hm ⟨i⟩⟩

lemma weighted_tower {S : ObjectProperty (Derived R)} (hs : RelativelyLocalizing S)
    (X : ℕ → Derived R) (b : ℤ) (hb : ∀ i, (X i).IsGE (b+i))
    (q : ∀ i, X i ⟶ X (i+1)) (v : ∀ i, X (i+1) ⟶ X i)
    (c : ℕ → R) (hq : ∀ i, q i ≫ v i = c i • 𝟙 (X i))
    (p : PrimeSpectrum R) (hp : ∀ i, c i ∉ p.asIdeal)
    (hw : ∀ i, ∀ t : R, t ∉ p.asIdeal → S.trW (t • 𝟙 (X i))) :
    S (X 0) := by
  have : S.IsClosedUnderIsomorphisms := hs.2.1
  have : S.IsTriangulated := hs.2.2.1
  have : S.IsStableUnderRetracts := hs.2.2.2.1
  obtain ⟨U, e, ⟨hu⟩⟩ := sum_exists X
  obtain ⟨T, ht⟩ := ulift_desc hu (fun i => q i ≫ e (i+1))
  obtain ⟨G, hg⟩ := ulift_desc hu
    (Nat.rec (motive := fun i => X i ⟶ U) 0 (fun i _ => v i ≫ e i))
  obtain ⟨r, hr⟩ := ulift_desc hu
    (Nat.rec (motive := fun i => X i ⟶ X 0) (𝟙 _) (fun _ _ => 0))
  have hgz : e 0 ≫ G = 0 := hg 0
  have hgs (i : ℕ) : e (i+1) ≫ G = v i ≫ e i := hg (i+1)
  obtain ⟨hT, hG⟩ := shift_iso hu q v ht hgz hgs b hb
  have diag (z : ℕ → R) (hz : ∀ i, z i ∉ p.asIdeal) :
      ∃ D : U ⟶ U, (∀ i, e i ≫ D = z i • e i) ∧ S.trW D := by
    obtain ⟨D, hd⟩ := ulift_desc hu (fun i => z i • e i)
    refine ⟨D, hd, trW_sum hs hu b hb (fun i => z i • 𝟙 (X i)) D ?_ (fun i => hw i _ (hz i))⟩
    intro i
    rw [Linear.smul_comp, id_comp, hd]
  let d (i : ℕ) := ∏ j ∈ Finset.range i, c j
  have hd' (i : ℕ) : d (i+1) = d i * c i := Finset.prod_range_succ c i
  have hpd (i : ℕ) : d i ∉ p.asIdeal := by
    induction i with
    | zero =>
      unfold d
      rw [Finset.range_zero, Finset.prod_empty]
      exact p.isPrime.one_notMem
    | succ i ih =>
      rw [hd']
      exact p.isPrime.mul_notMem ih (hp i)
  obtain ⟨D, hd, hwd⟩ := diag d hpd
  obtain ⟨A, ha, hwa⟩ := diag c hp
  refine weighted_cancellation T G D A (e 0) r (hr 0) hT hG ?_ hgz ?_ hwd hwa
  · apply cofan_ext hu
    rintro ⟨i⟩
    change e i ≫ T ≫ G = e i ≫ A
    rw [← assoc, ht, assoc, hgs, ← assoc, hq, Linear.smul_comp, id_comp, ha]
  · apply cofan_ext hu
    rintro ⟨i⟩
    change e i ≫ D ≫ G = e i ≫ G ≫ D ≫ A
    rw [← assoc, hd, Linear.smul_comp, ← assoc]
    cases i with
    | zero => rw [hgz, smul_zero, zero_comp]
    | succ i =>
      rw [hgs, assoc, ← assoc (e i), hd, Linear.smul_comp, ha, hd', mul_smul,
        Linear.comp_smul, Linear.comp_smul]

end
end Telescope

namespace Telescope

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Category OMA.S_arxiv_2611_04690 DerivedCategory
open scoped ZeroObject

universe u
noncomputable section

local instance (R : Type u) [CommRing R] : HasDerivedCategory (ModuleCat.{u} R) :=
  HasDerivedCategory.standard _

variable {R : Type u} [CommRing R] {S : ObjectProperty (Derived R)}
  {W : Set (PrimeSpectrum R)}

namespace LiftStep

open DerivedCategory.HomologySequence

lemma low (T : Triangle (Derived R)) (hT : T ∈ distTriang _) (b : ℤ)
    (hZ : T.obj₃.IsGE (b+1)) (n : ℤ) (hn : n ≤ b) :
    Nonempty (cohomology T.obj₁ n ≅ cohomology T.obj₂ n) := by
  let F := homologyFunctor (ModuleCat.{u} R) n
  rw [DerivedCategory.isGE_iff] at hZ
  have hmono : Mono (F.map T.mor₁) :=
    (exact₁ T hT (n-1) n (by omega)).mono_g ((hZ (n-1) (by omega)).eq_of_src _ _)
  have hepi : Epi (F.map T.mor₁) :=
    (exact₂ T hT n).epi_f ((hZ n (by omega)).eq_of_tgt _ _)
  have hiso := isIso_of_mono_of_epi (F.map T.mor₁)
  exact ⟨asIso (F.map T.mor₁)⟩

lemma high (T : Triangle (Derived R)) (hT : T ∈ distTriang _) (b : ℤ)
    (hX : T.obj₁.IsLE b) (n : ℤ) (hn : b < n) :
    Nonempty (cohomology T.obj₃ n ≅ cohomology T.obj₂ n) := by
  let F := homologyFunctor (ModuleCat.{u} R) n
  rw [DerivedCategory.isLE_iff] at hX
  have hmono : Mono (F.map T.mor₂) :=
    (exact₂ T hT n).mono_g ((hX n hn).eq_of_src _ _)
  have hepi : Epi (F.map T.mor₂) :=
    (exact₃ T hT n (n+1) rfl).epi_f ((hX (n+1) (by omega)).eq_of_tgt _ _)
  have hiso := isIso_of_mono_of_epi (F.map T.mor₂)
  exact ⟨(asIso (F.map T.mor₂)).symm⟩

lemma killed {X : Derived R} {b : ℤ} (hx : X.IsGE b) (hx' : X.IsLE b)
    {P : ModuleCat.{u} R} (e : cohomology X b ≅ P) (c : R) (hc : c • 𝟙 P = 0) :
    c • 𝟙 X = 0 := by
  obtain ⟨M,⟨u⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X b
  let F := singleFunctor (ModuleCat.{u} R) b
  let t : P ≅ M := e.symm ≪≫ (homologyFunctor (ModuleCat.{u} R) b).mapIso u ≪≫
    (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) b).app M
  let j : X ≅ F.obj P := u ≪≫ F.mapIso t.symm
  have hz : c • 𝟙 (F.obj P) = 0 := by
    rw [← F.map_id,← F.map_smul,hc,F.map_zero]
  rw [← cancel_mono j.hom,Linear.smul_comp,id_comp,← comp_id j.hom,← Linear.comp_smul,
    hz,comp_zero,zero_comp]

lemma shifted_bound {X : Derived R} {b : ℤ} (hx : X.IsGE b) (hx' : X.IsLE b)
    (hf : Module.Finite R (cohomology X b)) (hs : Module.support R (cohomology X b) ⊆ W) :
    IsBoundedSupported W (X⟦(1:ℤ)⟧) := by
  let e (i : ℤ) : cohomology (X⟦(1:ℤ)⟧) i ≅ cohomology X (1+i) :=
    ((homologyFunctor (ModuleCat.{u} R) 0).shiftIso 1 i (1+i) rfl).app X
  rw [DerivedCategory.isGE_iff] at hx
  rw [DerivedCategory.isLE_iff] at hx'
  have hz (i : ℤ) (hi : i ≠ b) : IsZero (cohomology X i) := by
    rcases lt_or_gt_of_ne hi with h|h
    · exact hx i h
    · exact hx' i h
  refine ⟨⟨⟨b-1,?_⟩,?_⟩,?_, b-1, ?_⟩
  · rw [DerivedCategory.isGE_iff]
    intro n hn
    exact (hx (1+n) (by omega)).of_iso (e n)
  · intro n
    have hfin : Module.Finite R (cohomology X (1+n)) := by
      by_cases he : 1+n = b
      · rw [he]
        exact hf
      · let : Subsingleton (cohomology X (1+n)) := ModuleCat.subsingleton_of_isZero (hz _ he)
        exact Module.Finite.of_surjective (0 : R →ₗ[R] cohomology X (1+n))
          (fun y => ⟨0,Subsingleton.elim _ _⟩)
    exact Module.Finite.equiv (e n).symm.toLinearEquiv
  · intro n
    rw [(e n).toLinearEquiv.support_eq]
    by_cases he : 1+n = b
    · rw [he]
      exact hs
    · let : Subsingleton (cohomology X (1+n)) := ModuleCat.subsingleton_of_isZero (hz _ he)
      rw [Module.support_eq_empty]
      exact Set.empty_subset _
  · rw [DerivedCategory.isLE_iff]
    intro n hn
    exact (hx' (1+n) (by omega)).of_iso (e n)

end LiftStep

/-- A scalar killing the lowest remaining cohomology factors through the next truncation.
The discarded piece, shifted by one degree, is a bounded supported cone. -/
lemma lift_step (hb : ∀ X, IsBoundedSupported W X → S X) {Y : Derived R} {b : ℤ}
    (hbY : Y.IsGE b) (hy : IsBelowFinite Y) (hw : IsSupported W Y)
    (c : R) (hc : c • 𝟙 (cohomology Y b) = 0) :
    ∃ (Z : Derived R) (q : Y ⟶ Z) (v : Z ⟶ Y), q ≫ v = c • 𝟙 Y ∧
      S.trW q ∧ Z.IsGE (b+1) ∧ (∀ n : ℤ, b < n → Nonempty (cohomology Z n ≅ cohomology Y n)) := by
  obtain ⟨X,Z,hX,hZ,f,q,g,hT⟩ := DerivedCategory.TStructure.t.exists_triangle Y b (b+1) rfl
  have hX' : X.IsLE b := ⟨hX⟩
  have hZ' : Z.IsGE (b+1) := ⟨hZ⟩
  have hlow (n : ℤ) (hn : n ≤ b) : Nonempty (cohomology X n ≅ cohomology Y n) :=
    LiftStep.low _ hT b hZ' n hn
  have hge : X.IsGE b := by
    rw [DerivedCategory.isGE_iff] at hbY ⊢
    intro i hi
    obtain ⟨e⟩ := hlow i hi.le
    exact (hbY i hi).of_iso e
  obtain ⟨e⟩ := hlow b le_rfl
  have hkill := LiftStep.killed hge hX' e c hc
  have he : f ≫ (c • 𝟙 Y) = 0 := by
    rw [Linear.comp_smul,comp_id,← id_comp f,← Linear.smul_comp,hkill,zero_comp]
  obtain ⟨v,hv⟩ := Triangle.yoneda_exact₂ _ hT (c • 𝟙 Y) he
  refine ⟨Z,q,v,hv.symm,?_,hZ',LiftStep.high _ hT b hX'⟩
  have hfin : Module.Finite R (cohomology X b) := by
    have := hy.2 b
    exact Module.Finite.equiv e.symm.toLinearEquiv
  have hs : Module.support R (cohomology X b) ⊆ W := by
    rw [e.toLinearEquiv.support_eq]
    exact hw b
  exact ⟨_,_,_,rot_of_distTriang _ hT,hb _ (LiftStep.shifted_bound hge hX' hfin hs)⟩

end
end Telescope

namespace Telescope

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
  CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  CategoryTheory.Category OMA.S_arxiv_2611_04690
open scoped ZeroObject

universe u
noncomputable section

local instance (R : Type u) [CommRing R] : HasDerivedCategory (ModuleCat.{u} R) :=
  HasDerivedCategory.standard _

variable {R : Type u} [CommRing R]


def TailCondition (S : ObjectProperty (Derived R)) (W : Set (PrimeSpectrum R)) (p : PrimeSpectrum R)
    (b : ℤ) (X : Derived R) : Prop :=
  X.IsGE b ∧ IsBelowFinite X ∧ IsSupported W X ∧
    (∀ i, ∃ c : R, c ∉ p.asIdeal ∧ c • 𝟙 (cohomology X i) = 0) ∧
    ∀ c : R, c ∉ p.asIdeal → S.trW (c • 𝟙 X)

variable {S : ObjectProperty (Derived R)} {W : Set (PrimeSpectrum R)} {p : PrimeSpectrum R}

lemma next_tail (hs : RelativelyLocalizing S) {b : ℤ} {Y Z : Derived R}
    (hy : TailCondition S W p b Y) {q : Y ⟶ Z} (hq : S.trW q)
    (hZ : Z.IsGE (b+1))
    (h : ∀ n : ℤ, b < n → Nonempty (cohomology Z n ≅ cohomology Y n)) :
    TailCondition S W p (b+1) Z := by
  have := hs.2.1
  have := hs.2.2.1
  obtain ⟨_, hyf, hyw, hyt, hyc⟩ := hy
  refine ⟨hZ, ⟨⟨_, hZ⟩, ?_⟩, ?_, ?_, fun c hc => trW_scalar_transfer hq c (hyc c hc)⟩
  · intro i
    rcases le_or_gt i b with hi | hi
    · have : Subsingleton (cohomology Z i) :=
        ModuleCat.subsingleton_of_isZero ((DerivedCategory.isGE_iff _ _).mp hZ i (by omega))
      infer_instance
    · obtain ⟨e⟩ := h i hi
      have := hyf.2 i
      exact Module.Finite.equiv e.symm.toLinearEquiv
  · intro i
    rcases le_or_gt i b with hi | hi
    · have : Subsingleton (cohomology Z i) :=
        ModuleCat.subsingleton_of_isZero ((DerivedCategory.isGE_iff _ _).mp hZ i (by omega))
      rw [Module.support_eq_empty]
      exact Set.empty_subset _
    · obtain ⟨e⟩ := h i hi
      rw [e.toLinearEquiv.support_eq]
      exact hyw i
  · intro i
    obtain ⟨c, hc, h0⟩ := hyt i
    refine ⟨c, hc, ?_⟩
    rcases le_or_gt i b with hi | hi
    · exact ((DerivedCategory.isGE_iff _ _).mp hZ i (by omega)).eq_of_src _ _
    · obtain ⟨e⟩ := h i hi
      apply (cancel_mono e.hom).mp
      rw [Linear.smul_comp, id_comp, zero_comp]
      simpa only [Linear.comp_smul, comp_id, comp_zero] using
        congrArg (fun t => e.hom ≫ t) h0

lemma tower_from_tails {b : ℤ} (hs : RelativelyLocalizing S)
    (step : ∀ n : ℤ, ∀ Y : Derived R, TailCondition S W p n Y →
      ∃ (Z : Derived R) (q : Y ⟶ Z) (v : Z ⟶ Y) (c : R),
      TailCondition S W p (n+1) Z ∧ q ≫ v = c • 𝟙 Y ∧ c ∉ p.asIdeal)
    (Y : Derived R) (hy : TailCondition S W p b Y) : S Y := by
  let A (i : ℕ) := {X : Derived R // TailCondition S W p (b+i) X}
  have nxt (i : ℕ) (X : A i) :
      ∃ (Z : A (i+1)) (q : X.val ⟶ Z.val) (v : Z.val ⟶ X.val) (c : R),
      q ≫ v = c • 𝟙 X.val ∧ c ∉ p.asIdeal := by
    obtain ⟨Z, q, v, c, hz, he, hc⟩ := step _ _ X.property
    rw [show b + (i:ℤ) + 1 = b + ((i+1:ℕ) : ℤ) by omega] at hz
    exact ⟨⟨Z, hz⟩, q, v, c, he, hc⟩
  choose F q v c he hc using nxt
  let X : ∀ i, A i := Nat.rec (motive := A) ⟨Y, by simpa using hy⟩ F
  exact weighted_tower hs (fun i => (X i).val) b (fun i => (X i).property.1)
    (fun i => q i (X i)) (fun i => v i (X i)) (fun i => c i (X i)) (fun i => he i (X i))
    p (fun i => hc i (X i)) (fun i => (X i).property.2.2.2.2)


/-- Eliminate cohomological torsion using only admissible sums and triangles. -/
lemma torsion_telescope (hs : RelativelyLocalizing S)
    (hb : ∀ X, IsBoundedSupported W X → S X) (P : PrimeSpectrum R)
    {Y : Derived R} (hy : IsBelowFinite Y) (hw : IsSupported W Y)
    (hto : ∀ i, ∃ c : R, c ∉ P.asIdeal ∧ c • 𝟙 (cohomology Y i) = 0)
    (hc : ∀ c : R, c ∉ P.asIdeal → S.trW (c • 𝟙 Y)) : S Y := by
  obtain ⟨b, hge⟩ := hy.1
  refine tower_from_tails (p := P) (W := W) (b := b) hs ?_ Y ⟨hge, hy, hw, hto, hc⟩
  intro n X hx
  obtain ⟨c, hp, h0⟩ := hx.2.2.2.1 n
  obtain ⟨Z, q, v, he, hq, hZ, hi⟩ := lift_step hb hx.1 hx.2.1 hx.2.2.1 c h0
  exact ⟨Z, q, v, c, next_tail hs hx hq hZ hi, he, hp⟩

end
end Telescope

namespace Telescope
open CategoryTheory CategoryTheory.Limits OMA.S_arxiv_2611_04690
open CategoryTheory.Pretriangulated
universe u
noncomputable section

local instance (R : Type u) [CommRing R] : HasDerivedCategory (ModuleCat.{u} R) :=
  HasDerivedCategory.standard _

namespace Generic

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {W : Set (PrimeSpectrum R)} {S : ObjectProperty (Derived R)}

/-- A surjection from a module killed by a prime ideal onto a finite module has an injective
restriction whose cokernel vanishes at that prime. Maximizing its image uses only noetherianity
of the target. -/
lemma generic_restriction {Z H : Type u} [AddCommGroup Z] [Module R Z]
    [AddCommGroup H] [Module R H] [Module.Finite R H] (J : Ideal R) [J.IsPrime]
    (hJ : ∀ r ∈ J, ∀ z : Z, r • z = 0) (f : Z →ₗ[R] H) (hf : Function.Surjective f) :
    ∃ A : Submodule R Z, Function.Injective (f.comp A.subtype) ∧
      ∃ c ∉ J, ∀ y : H, ∃ a : A, f a = c • y := by
  let T : Set (Submodule R H) := {N | ∃ A : Submodule R Z, Disjoint A (LinearMap.ker f) ∧
    A.map f = N}
  have hT : T.Nonempty := ⟨_, ⊥, disjoint_bot_left, rfl⟩
  obtain ⟨N,⟨A,hA,rfl⟩,hm⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R H) T hT
  refine ⟨A, ?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact Submodule.disjoint_def.mp hA _ (A.sub_mem x.prop y.prop)
      (LinearMap.mem_ker.mpr (by rw [map_sub]; exact sub_eq_zero.mpr hxy))
  · have ht (y : H) : ∃ c ∉ J, c • y ∈ A.map f := by
      by_contra! hn
      obtain ⟨z,rfl⟩ := hf y
      let B := A ⊔ Submodule.span R {z}
      have hB : Disjoint B (LinearMap.ker f) := by
        apply Submodule.disjoint_def.mpr
        intro x hx hxf
        obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
        obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hb
        have he := LinearMap.mem_ker.mp hxf
        have hr : r ∈ J := by
          by_contra h
          apply hn r h
          refine Submodule.mem_map.mpr ⟨-a,A.neg_mem ha,?_⟩
          rw [map_add,map_smul] at he
          rw [map_neg, neg_eq_iff_add_eq_zero]
          exact he
        rw [hJ r hr, add_zero] at he ⊢
        exact Submodule.disjoint_def.mp hA a ha (LinearMap.mem_ker.mpr he)
      apply hm (B.map f) ⟨B,hB,rfl⟩
      refine lt_iff_le_not_ge.mpr ⟨Submodule.map_mono le_sup_left, ?_⟩
      intro hle
      apply hn 1 (Ideal.IsPrime.one_notMem inferInstance)
      rw [one_smul]
      exact hle (Submodule.mem_map_of_mem (show z ∈ B from
        (le_sup_right : Submodule.span R {z} ≤ B) (Submodule.mem_span_singleton_self z)))
    let q : PrimeSpectrum R := ⟨J,inferInstance⟩
    let M := A.map f
    have hq : q ∉ Module.support R (H ⧸ M) := by
      apply Module.notMem_support_iff'.mpr
      intro m
      obtain ⟨y,rfl⟩ := M.mkQ_surjective m
      obtain ⟨r,hr,hy⟩ := ht y
      refine ⟨r,hr,?_⟩
      rw [← map_smul,← LinearMap.mem_ker,Submodule.ker_mkQ]
      exact hy
    rw [Module.mem_support_iff_of_finite,SetLike.le_def] at hq
    push Not at hq
    obtain ⟨c,hc,hc'⟩ := hq
    refine ⟨c,hc',fun y => ?_⟩
    have hy := Module.mem_annihilator.mp hc (M.mkQ y)
    rw [← map_smul,← LinearMap.mem_ker,Submodule.ker_mkQ] at hy
    obtain ⟨a,ha,he⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨a,ha⟩,he⟩

variable {P Q T : ModuleCat.{u} R}

/-- Injective, with cokernel killed by a scalar outside the chosen prime. -/
def FullAt (J : Ideal R) (f : P ⟶ Q) : Prop :=
  Function.Injective f.hom ∧ ∃ c ∉ J, ∀ y : Q, ∃ x : P, f x = c • y

omit [IsNoetherianRing R] in
lemma FullAt.pre {J : Ideal R} {f : Q ⟶ T} (h : FullAt J f) (g : P ⟶ Q)
    [IsIso g] : FullAt J (g ≫ f) := by
  obtain ⟨hin,c,hc,hh⟩ := h
  refine ⟨hin.comp ((ModuleCat.mono_iff_injective g).mp inferInstance), c,hc,fun y => ?_⟩
  obtain ⟨x,hx⟩ := hh y
  obtain ⟨w,hw⟩ := (ModuleCat.epi_iff_surjective g).mp inferInstance x
  exact ⟨w,show f.hom (g.hom w) = _ by rw [hw]; exact hx⟩

omit [IsNoetherianRing R] in
lemma FullAt.cancel {J : Ideal R} {f : Q ⟶ T} {g : P ⟶ Q} (h : FullAt J (g ≫ f))
    (hg : Epi g) : FullAt J f := by
  obtain ⟨hin,c,hc,hh⟩ := h
  refine ⟨?_, c,hc,fun y => ?_⟩
  · intro x y hxy
    obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective g).mp hg x
    obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective g).mp hg y
    exact congrArg g.hom (hin hxy)
  · obtain ⟨w,hw⟩ := hh y
    exact ⟨g w,hw⟩

lemma full_restriction (J : Ideal R) [J.IsPrime] (hJ : ∀ r ∈ J, ∀ z : P, r • z = 0)
    (f : P ⟶ Q) [Epi f] [Module.Finite R Q] :
    ∃ (A : ModuleCat.{u} R) (g : A ⟶ P), FullAt J (g ≫ f) := by
  obtain ⟨A,hin,c,hc,hh⟩ := generic_restriction J hJ f.hom
    ((ModuleCat.epi_iff_surjective f).mp inferInstance)
  exact ⟨ModuleCat.of R A, ModuleCat.ofHom A.subtype, hin, c,hc,hh⟩

end Generic
end
end Telescope

namespace Telescope
open CategoryTheory CategoryTheory.Limits OMA.S_arxiv_2611_04690
open CategoryTheory.Pretriangulated
universe u
noncomputable section

local instance (R : Type u) [CommRing R] : HasDerivedCategory (ModuleCat.{u} R) :=
  HasDerivedCategory.standard _

namespace Generic

variable {R : Type u} [CommRing R]
variable {W : Set (PrimeSpectrum R)} {S : ObjectProperty (Derived R)}

open HomologicalComplex

abbrev H (R : Type u) [CommRing R] (i : ℤ) :=
  DerivedCategory.homologyFunctor (ModuleCat.{u} R) i

abbrev atOne (P : ModuleCat.{u} R) (i : ℤ) : CochainComplex (ModuleCat.{u} R) ℤ :=
  (single (ModuleCat.{u} R) (.up ℤ) i).obj P

variable {U : CochainComplex (ModuleCat.{u} R) ℤ}

def byCycle {P : ModuleCat.{u} R} {i : ℤ} (g : P ⟶ U.cycles i) : atOne P i ⟶ U :=
  mkHomFromSingle (g ≫ U.iCycles i) (fun j _ => by simp)

lemma cycle_map {P : ModuleCat.{u} R} {i : ℤ} (g : P ⟶ U.cycles i) :
    homologyMap (byCycle g) i = (singleObjHomologySelfIso (.up ℤ) i P).hom ≫
      g ≫ U.homologyπ i := by
  have he : cyclesMap (byCycle g) i = (singleObjCyclesSelfIso (.up ℤ) i P).hom ≫ g := by
    rw [← cancel_mono (U.iCycles i),cyclesMap_i,byCycle,mkHomFromSingle_f,
      singleObjCyclesSelfIso_hom, Category.assoc,Category.assoc]
  rw [← cancel_epi ((atOne P i).homologyπ i),homologyπ_naturality,he,
    Category.assoc,homologyπ_singleObjHomologySelfIso_hom_assoc]

def factor (U : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ) :
    cohomology (DerivedCategory.Q.obj U) i ≅ U.homology i :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).app U

lemma derived_cycle_map {P : ModuleCat.{u} R} {i : ℤ} (g : P ⟶ U.cycles i) :
    (H R i).map (DerivedCategory.Q.map (byCycle g)) =
      (factor (atOne P i) i).hom ≫ (singleObjHomologySelfIso (.up ℤ) i P).hom ≫
        g ≫ U.homologyπ i ≫ (factor U i).inv := by
  have he : (H R i).map (DerivedCategory.Q.map (byCycle g)) ≫ (factor U i).hom =
      (factor (atOne P i) i).hom ≫ homologyMap (byCycle g) i :=
    DerivedCategory.homologyFunctorFactors_hom_naturality _ _
  rw [← cancel_mono (factor U i).hom,he,cycle_map]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]

lemma atOne_off (P : ModuleCat.{u} R) (i j : ℤ) (hji : j ≠ i) :
    IsZero (cohomology (DerivedCategory.Q.obj (atOne P i)) j) :=
  (isZero_single_obj_homology (.up ℤ) i P j hji).of_iso (factor (atOne P i) j)

lemma single_full [IsNoetherianRing R] (U : CochainComplex (ModuleCat.{u} R) ℤ) (J : Ideal R) [J.IsPrime]
    (hJ : ∀ i : ℤ, ∀ r ∈ J, ∀ x : U.X i, r • x = 0)
    (hU : IsBelowFinite (DerivedCategory.Q.obj U)) (i : ℤ) :
    ∃ (K : CochainComplex (ModuleCat.{u} R) ℤ) (f : K ⟶ U),
      (∀ j : ℤ, j ≠ i → IsZero (cohomology (DerivedCategory.Q.obj K) j)) ∧
        FullAt J ((H R i).map (DerivedCategory.Q.map f)) := by
  have hJ' (r : R) (hr : r ∈ J) (x : U.cycles i) : r • x = 0 := by
    apply (ModuleCat.mono_iff_injective (U.iCycles i)).mp inferInstance
    rw [map_smul,hJ _ r hr,map_zero]
  let : Module.Finite R (cohomology (DerivedCategory.Q.obj U) i) := hU.2 i
  obtain ⟨P,g,hg⟩ := full_restriction J hJ' (U.homologyπ i ≫ (factor U i).inv)
  refine ⟨atOne P i, byCycle g, atOne_off P i, ?_⟩
  rw [derived_cycle_map]
  exact (hg.pre (singleObjHomologySelfIso (.up ℤ) i P).hom).pre (factor (atOne P i) i).hom

end Generic
end
end Telescope

namespace Telescope
open CategoryTheory CategoryTheory.Limits OMA.S_arxiv_2611_04690
open CategoryTheory.Pretriangulated
universe u
noncomputable section

local instance (R : Type u) [CommRing R] : HasDerivedCategory (ModuleCat.{u} R) :=
  HasDerivedCategory.standard _

namespace Generic

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {W : Set (PrimeSpectrum R)} {S : ObjectProperty (Derived R)}

/-- Modules concentrated in one degree take all their finiteness, support and lower
bounds from an injection on cohomology into the original object. -/
lemma bounded_source {J : Ideal R} {X Y : Derived R}
    (hY : IsBelowFinite Y) (hsY : IsSupported W Y) (b : ℤ) (hb : Y.IsGE b)
    (i : ℤ) (ho : ∀ m : ℤ, m ≠ i → IsZero (cohomology X m))
    (f : X ⟶ Y) (hf : FullAt J ((H R i).map f)) :
    X.IsGE b ∧ IsBoundedSupported W X := by
  have hi (m : ℤ) : Function.Injective ((H R m).map f).hom := by
    by_cases he : m=i
    · subst m
      exact hf.1
    · let : Subsingleton (cohomology X m) := ModuleCat.subsingleton_of_isZero (ho m he)
      exact Function.injective_of_subsingleton _
  have hge : X.IsGE b := by
    rw [DerivedCategory.isGE_iff] at hb ⊢
    intro m hm
    let : Subsingleton (cohomology Y m) := ModuleCat.subsingleton_of_isZero (hb m hm)
    let : Subsingleton (cohomology X m) := ⟨fun x y => hi m (Subsingleton.elim _ _)⟩
    exact ModuleCat.isZero_of_subsingleton _
  refine ⟨hge,⟨⟨b,hge⟩,?_⟩,?_,i,?_⟩
  · intro m
    let : Module.Finite R (cohomology Y m) := hY.2 m
    exact Module.Finite.of_injective ((H R m).map f).hom (hi m)
  · intro m
    exact (Module.support_subset_of_injective ((H R m).map f).hom (hi m)).trans (hsY m)
  · rw [DerivedCategory.isLE_iff]
    exact fun m hm => ho m hm.ne'

omit [IsNoetherianRing R] in
lemma diagonal_epi {I : Type u} (X : I → Derived R) (Y : Derived R)
    (incl : ∀ j, X j ⟶ Y) (hc : Nonempty (IsColimit (Cofan.mk Y incl))) (n : ℤ)
    (j : I) (ho : ∀ l : I, l ≠ j → IsZero (cohomology (X l) n)) :
    Epi ((H R n).map (incl j)) := by
  obtain ⟨h⟩ := homologyFunctor_preservesCoproduct X Y incl hc n
  constructor
  intro T f g hfg
  apply Cofan.IsColimit.hom_ext h f g
  intro l
  by_cases he : l=j
  · subst l
    exact hfg
  · exact (ho l he).eq_of_src _ _

lemma all_degrees (U : CochainComplex (ModuleCat.{u} R) ℤ) (J : Ideal R) [J.IsPrime]
    (hJ : ∀ i : ℤ, ∀ r ∈ J, ∀ x : U.X i, r • x = 0)
    (hU : IsBelowFinite (DerivedCategory.Q.obj U))
    (hsU : IsSupported W (DerivedCategory.Q.obj U))
    (hS : RelativelyLocalizing S) (hgen : ∀ Y, IsBoundedSupported W Y → S Y) :
    ∃ (A : Derived R) (f : A ⟶ DerivedCategory.Q.obj U), S A ∧
      IsBelowFinite A ∧ IsSupported W A ∧ ∀ i : ℤ, FullAt J ((H R i).map f) := by
  choose K φ ho hf using single_full U J hJ hU
  obtain ⟨b,hb⟩ := hU.1
  let X (j : ULift.{u} ℤ) := DerivedCategory.Q.obj (K j.down)
  let K' (j : ULift.{u} ℤ) := K j.down
  let A := DerivedCategory.Q.obj (∐ K')
  let incl (j : ULift.{u} ℤ) : X j ⟶ A := DerivedCategory.Q.map (Sigma.ι K' j)
  have hX (j : ULift.{u} ℤ) : (X j).IsGE b ∧ IsBoundedSupported W (X j) :=
    bounded_source hU hsU b hb j.down (ho j.down) (DerivedCategory.Q.map (φ j.down)) (hf j.down)
  have hadm : IsAdmissible X := by
    refine ⟨⟨b,fun j => (hX j).1⟩, fun i => ?_⟩
    apply (Set.finite_singleton (ULift.up.{u} i)).subset
    intro j hj
    have he : i = j.down := by
      by_contra hh
      exact hj (ho j.down i hh)
    exact Set.mem_singleton_iff.mpr (by rw [he])
  have hcol : Nonempty (IsColimit (Cofan.mk A incl)) := derived_coproduct_isColimit K'
  have hSA := hS.2.2.2.2 _ X (fun j => hgen _ (hX j).2) hadm A incl hcol
  have hGA := (good_localizing W).2.2.2.2 _ X
    (fun j => ⟨(hX j).2.1,(hX j).2.2.1⟩) hadm A incl hcol
  let ψ : (∐ K') ⟶ U := Sigma.desc fun j => φ j.down
  refine ⟨A,DerivedCategory.Q.map ψ,hSA,hGA.1,hGA.2,fun i => ?_⟩
  let j := ULift.up.{u} i
  have hepi := diagonal_epi X A incl hcol i j (fun l hl => ho l.down i (fun h =>
    hl (by dsimp [j]; rw [h])))
  apply FullAt.cancel _ hepi
  rw [← Functor.map_comp]
  change FullAt J ((H R i).map
    (DerivedCategory.Q.map (Sigma.ι K' j) ≫ DerivedCategory.Q.map ψ))
  rw [← Functor.map_comp,show Sigma.ι K' j ≫ ψ = φ j.down by simp [ψ]]
  exact hf i

open DerivedCategory.HomologySequence in
omit [IsNoetherianRing R] in
lemma cone_annihilated (J : Ideal R) (T : Triangle (Derived R)) (hT : T ∈ distTriang _)
    (hf : ∀ i : ℤ, FullAt J ((H R i).map T.mor₁)) (i : ℤ) :
    ∃ c ∉ J, c • 𝟙 (cohomology T.obj₃ i) = 0 := by
  obtain ⟨_,c,hc,hr⟩ := hf i
  have hmono : Mono ((H R (i+1)).map T.mor₁) :=
    (ModuleCat.mono_iff_injective _).mpr (hf (i+1)).1
  have hd : δ T i (i+1) rfl = 0 := by
    rw [← cancel_mono ((H R (i+1)).map T.mor₁), CategoryTheory.Limits.zero_comp]
    exact δ_comp T hT i (i+1) rfl
  have h₂ := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (exact₂ T hT i)
  have h₃ := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (exact₃ T hT i (i+1) rfl)
  refine ⟨c,hc,?_⟩
  ext x
  change c • x = (0 : cohomology T.obj₃ i)
  have hx : (δ T i (i+1) rfl) x = 0 := by rw [hd]; rfl
  obtain ⟨y,hy⟩ := (h₃ x).mp hx
  obtain ⟨a,ha⟩ := hr y
  rw [← hy, ← map_smul]
  exact (h₂ _).mpr ⟨a,ha⟩

theorem generic (U : CochainComplex (ModuleCat.{u} R) ℤ) (J : Ideal R) [J.IsPrime]
    (hJ : ∀ i : ℤ, ∀ r ∈ J, ∀ x : U.X i, r • x = 0)
    (hU : IsBelowFinite (DerivedCategory.Q.obj U))
    (hsU : IsSupported W (DerivedCategory.Q.obj U))
    (hS : RelativelyLocalizing S) (hgen : ∀ Y, IsBoundedSupported W Y → S Y) :
    ∃ (A Y : Derived R) (f : A ⟶ DerivedCategory.Q.obj U) (g : DerivedCategory.Q.obj U ⟶ Y)
      (h : Y ⟶ A⟦(1:ℤ)⟧),
      Triangle.mk f g h ∈ distTriang _ ∧ S A ∧ IsBelowFinite Y ∧ IsSupported W Y ∧
        ∀ i : ℤ, ∃ c ∉ J, c • 𝟙 (cohomology Y i) = 0 := by
  obtain ⟨A,f,hA,hfin,hs,hf⟩ := all_degrees U J hJ hU hsU hS hgen
  let G : ObjectProperty (Derived R) := fun X => IsBelowFinite X ∧ IsSupported W X
  let : G.IsTriangulated := (good_localizing W).2.2.1
  obtain ⟨Y,hY,g,h,hT⟩ := G.distinguished_cocone_triangle f ⟨hfin,hs⟩ ⟨hU,hsU⟩
  exact ⟨A,Y,f,g,h,hT,hA,hY.1,hY.2,cone_annihilated J _ hT hf⟩

end Generic
end
end Telescope

namespace Telescope

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated OMA.S_arxiv_2611_04690
open scoped ZeroObject
universe u
noncomputable section
local instance (R : Type u) [CommRing R] : HasDerivedCategory (ModuleCat.{u} R) :=
  HasDerivedCategory.standard _
variable {R : Type u} [CommRing R]

variable {M N : ModuleCat.{u} R}

abbrev HC (M : ModuleCat.{u} R) (I : CochainComplex (ModuleCat.{u} R) ℤ) :=
  (((linearCoyoneda R (ModuleCat.{u} R)).obj (Opposite.op M)).mapHomologicalComplex
    (.up ℤ)).obj I

def pre (I : CochainComplex (ModuleCat.{u} R) ℤ) (f : M ⟶ N) : HC N I ⟶ HC M I where
  f i := ModuleCat.ofHom (Linear.leftComp R (I.X i) f)
  comm' i j _ := by
    ext (g : N ⟶ I.X i)
    change (f ≫ g) ≫ I.d i j = f ≫ g ≫ I.d i j
    rw [Category.assoc]

def dualSequence (I : CochainComplex (ModuleCat.{u} R) ℤ)
    (s : ShortComplex (ModuleCat.{u} R)) :
    ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ) :=
  ShortComplex.mk (pre I s.g) (pre I s.f) (by
    ext i (g : s.X₃ ⟶ I.X i)
    change s.f ≫ s.g ≫ g = 0
    rw [← Category.assoc,s.zero,zero_comp])

theorem dual_shortExact {I : CochainComplex (ModuleCat.{u} R) ℤ}
    (hI : ∀ i, Injective (I.X i)) {s : ShortComplex (ModuleCat.{u} R)}
    (hs : s.ShortExact) : (dualSequence I s).ShortExact := by
  have := hs.epi_g
  have := hs.mono_f
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  have := hI i
  apply ShortComplex.ShortExact.mk'
  · rw [ShortComplex.moduleCat_exact_iff]
    intro g hg
    exact hs.exact.desc' (show s.X₂ ⟶ I.X i from g) hg
  · rw [ModuleCat.mono_iff_injective]
    intro x y h
    exact (cancel_epi s.g).mp (show s.g ≫ (x : s.X₃ ⟶ I.X i) = s.g ≫ y from h)
  · rw [ModuleCat.epi_iff_surjective]
    intro x
    exact ⟨Injective.factorThru (show s.X₁ ⟶ I.X i from x) s.f, by
      exact Injective.comp_factorThru (show s.X₁ ⟶ I.X i from x) s.f⟩

def dualRingIso (I : CochainComplex (ModuleCat.{u} R) ℤ) :
    HC (ModuleCat.of R R) I ≅ I :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => LinearEquiv.toModuleIso
      ((ModuleCat.homLinearEquiv (S := R) (M := ModuleCat.of R R) (N := I.X i)).trans
        (LinearMap.ringLmapEquivSelf R R (I.X i))))
    (by intro i j _; ext; rfl)

lemma pre_scalar (I : CochainComplex (ModuleCat.{u} R) ℤ) (r : R) :
    pre I (r • 𝟙 M) = r • 𝟙 (HC M I) := by
  ext i (g : M ⟶ I.X i)
  change (r • 𝟙 M) ≫ g = r • g
  rw [Linear.smul_comp, Category.id_comp]

lemma resolution (X : Derived R) (n : ℤ) [X.IsGE n] :
    ∃ (I : CochainComplex (ModuleCat.{u} R) ℤ) (_ : ∀ i, Injective (I.X i))
      (_ : I.IsStrictlyGE n), Nonempty (X ≅ DerivedCategory.Q.obj I) := by
  obtain ⟨K, _, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE X n
  obtain ⟨I, f, hf, hI, hb⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K n
  exact ⟨I, hI, hb, ⟨e ≪≫ asIso (DerivedCategory.Q.map f)⟩⟩

end
end Telescope

namespace Telescope

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated OMA.S_arxiv_2611_04690
open scoped ZeroObject
universe u
noncomputable section
local instance (R : Type u) [CommRing R] : HasDerivedCategory (ModuleCat.{u} R) :=
  HasDerivedCategory.standard _
variable {R : Type u} [CommRing R]


variable {M N : ModuleCat.{u} R}

def annGen (M : ModuleCat.{u} R) (b : M) : Ideal R :=
  LinearMap.ker (LinearMap.toSpanSingleton R M b)

def gen (M : ModuleCat.{u} R) (b : M) : Prop := ∀ z : M, ∃ t : R, t • b = z

lemma gen_kill {b : M} (hb : gen M b) (r : R) (hr : r ∈ annGen M b) (z : M) :
    r • z = 0 := by
  obtain ⟨s,rfl⟩ := hb z
  change r • b = 0 at hr
  rw [smul_comm, hr, smul_zero]

lemma gen_finite {b : M} (hb : gen M b) : Module.Finite R M :=
  Module.Finite.of_surjective (LinearMap.toSpanSingleton R M b) hb

lemma gen_dualKilled (I : CochainComplex (ModuleCat.{u} R) ℤ)
    {b : M} (hb : gen M b) (i : ℤ) (r : R) (hr : r ∈ annGen M b)
    (x : (HC M I).X i) : r • x = 0 := by
  suffices ∀ y : M ⟶ I.X i, r • y = 0 from this x
  intro y
  ext z
  change r • y.hom z = 0
  rw [← map_smul, gen_kill hb r hr z, map_zero]

lemma gen_inj {b : M} (hb : gen M b) (hp : (annGen M b).IsPrime)
    {x : R} (hx : x ∉ annGen M b) :
    Function.Injective (x • 𝟙 M : M ⟶ M) := by
  apply (injective_iff_map_eq_zero (x • 𝟙 M : M ⟶ M).hom).2
  intro z hz
  obtain ⟨t,rfl⟩ := hb z
  change x • t • b = 0 at hz
  rw [← mul_smul] at hz
  exact (hp.mem_or_mem (show x * t ∈ annGen M b from hz)).resolve_left hx

/-- Split a cyclic module at the image of a scalar, tracking the two new annihilators. -/
lemma gen_split {b : M} (hb : gen M b)
    {x : R} (hx : x ∉ annGen M b) (f : N ⟶ M) (hf : Function.Injective f)
    (himage : LinearMap.range f.hom = LinearMap.range (x • 𝟙 M : M ⟶ M).hom) :
    ∃ (L : ModuleCat.{u} R) (c : L) (g : M ⟶ L) (e : f ≫ g = 0),
      (ShortComplex.mk f g e).ShortExact ∧ gen L c ∧ annGen M b < annGen L c := by
  let P := LinearMap.range f.hom
  let g : M ⟶ ModuleCat.of R (M ⧸ P) := ModuleCat.ofHom P.mkQ
  have he : f ≫ g = 0 := by
    ext z
    exact (Submodule.Quotient.mk_eq_zero P).mpr ⟨z,rfl⟩
  refine ⟨_,g b,g,he,?_,?_,?_⟩
  · apply ShortComplex.ShortExact.mk'
    · rw [ShortComplex.moduleCat_exact_iff]
      intro z hz
      exact (Submodule.Quotient.mk_eq_zero P).mp hz
    · exact (ModuleCat.mono_iff_injective f).mpr hf
    · exact (ModuleCat.epi_iff_surjective g).mpr P.mkQ_surjective
  · intro z
    obtain ⟨a,rfl⟩ := P.mkQ_surjective z
    obtain ⟨r,rfl⟩ := hb a
    exact ⟨r, (map_smul g.hom r b).symm⟩
  · refine lt_of_le_not_ge ?_ (fun h => hx (h ?_))
    · intro r hr
      change r • b = 0 at hr
      change r • g.hom b = 0
      rw [← map_smul, hr, map_zero]
    · change x • g.hom b = 0
      rw [← map_smul]
      apply (Submodule.Quotient.mk_eq_zero P).mpr
      change x • b ∈ LinearMap.range f.hom
      rw [himage]
      exact ⟨b,rfl⟩

lemma gen_nonprime {b : M} (hb : gen M b)
    {x y : R} (hy : y ∉ annGen M b) (hxy : x * y ∈ annGen M b) :
    ∃ (N : ModuleCat.{u} R) (c : N) (f : N ⟶ M), Function.Injective f ∧
      LinearMap.range f.hom = LinearMap.range (x • 𝟙 M : M ⟶ M).hom ∧
      gen N c ∧ annGen M b < annGen N c := by
  let P := LinearMap.range (x • 𝟙 M : M ⟶ M).hom
  let c : P := ⟨x • b, b, rfl⟩
  refine ⟨ModuleCat.of R P, c, ModuleCat.ofHom P.subtype, P.injective_subtype,
    P.range_subtype, ?_, ?_⟩
  · intro z
    obtain ⟨a,ha⟩ := z.property
    obtain ⟨t,rfl⟩ := hb a
    refine ⟨t,Subtype.ext ?_⟩
    change t • x • b = (z : M)
    rw [smul_comm]
    exact ha
  · refine lt_of_le_not_ge ?_ (fun h => hy (h ?_))
    · intro t ht
      change t • c = 0
      exact Subtype.ext (gen_kill hb t ht (x • b))
    · change y • c = 0
      apply Subtype.ext
      change y • x • b = 0
      rw [← mul_smul, mul_comm]
      exact hxy

end
end Telescope

namespace Telescope

open CategoryTheory CategoryTheory.Limits OMA.S_arxiv_2611_04690
universe u
noncomputable section

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {W : Set (PrimeSpectrum R)} {I : CochainComplex (ModuleCat.{u} R) ℤ}

/-- The two finiteness and support assertions needed at a single degree. -/
private def htGood (W : Set (PrimeSpectrum R)) (A : ModuleCat.{u} R) : Prop :=
  Module.Finite R A ∧ Module.support R A ⊆ W

private lemma htGood_exact {s : ShortComplex (ModuleCat.{u} R)} (hs : s.Exact)
    (h₁ : htGood W s.X₁) (h₃ : htGood W s.X₃) : htGood W s.X₂ := by
  have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hs
  have := h₁.1
  have := h₃.1
  exact ⟨module_finite_of_exact he,
    (module_support_of_exact_subset he).trans (Set.union_subset h₁.2 h₃.2)⟩

omit [IsNoetherianRing R] in
private lemma htGood_ring (h : ∀ i, htGood W (I.homology i)) (i : ℤ) :
    htGood W ((HC (ModuleCat.of R R) I).homology i) := by
  let e := HomologicalComplex.homologyMapIso (dualRingIso I) i
  have := (h i).1
  refine ⟨Module.Finite.equiv e.symm.toLinearEquiv, ?_⟩
  rw [e.toLinearEquiv.support_eq]
  exact (h i).2

private lemma htGood_prod (hI : ∀ i, Injective (I.X i)) (F : ModuleCat.{u} R)
    (hr : ∀ i, htGood W ((HC (ModuleCat.of R R) I).homology i))
    (hf : ∀ i, htGood W ((HC F I).homology i)) (i : ℤ) :
    htGood W ((HC (ModuleCat.of R (R × F)) I).homology i) := by
  let s : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (ModuleCat.ofHom (LinearMap.inr R R F))
      (ModuleCat.ofHom (LinearMap.fst R R F)) (by ext x; rfl)
  have hs : s.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
        Function.Exact.inr_fst
    · exact (ModuleCat.mono_iff_injective _).mpr LinearMap.inr_injective
    · exact (ModuleCat.epi_iff_surjective _).mpr LinearMap.fst_surjective
  exact htGood_exact ((dual_shortExact hI hs).homology_exact₂ i) (hr i) (hf i)

/-- Construct the free cover one generator at a time. Its dual is controlled
by the split exact sequence adding one copy of the ground ring. -/
private lemma ht_cover (hI : ∀ i, Injective (I.X i))
    (hr : ∀ i, htGood W ((HC (ModuleCat.of R R) I).homology i))
    (M : ModuleCat.{u} R) (s : Finset M) :
    ∃ (F : ModuleCat.{u} R) (f : F →ₗ[R] M),
      Module.Finite R F ∧ (∀ i, htGood W ((HC F I).homology i)) ∧
      (s : Set M) ⊆ LinearMap.range f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨ModuleCat.of R R, 0, show Module.Finite R R from inferInstance, hr, by simp⟩
  | insert x s _ ih =>
    obtain ⟨F, f, hF, hf, hs⟩ := ih
    refine ⟨ModuleCat.of R (R × F), (LinearMap.toSpanSingleton R M x).coprod f,
      show Module.Finite R (R × F) from inferInstance, htGood_prod hI F hr hf, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨(1,0), by simp⟩
    · obtain ⟨z,hz⟩ := hs hy
      exact ⟨(0,z), by simpa using hz⟩

private lemma ht_step (hI : ∀ i, Injective (I.X i))
    (hr : ∀ i, htGood W ((HC (ModuleCat.of R R) I).homology i)) (i : ℤ)
    (ih : ∀ (N : ModuleCat.{u} R) [Module.Finite R N], htGood W ((HC N I).homology i))
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    htGood W ((HC M I).homology (i+1)) := by
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := R) (M := M))
  obtain ⟨F, f, hF, hf, h⟩ := ht_cover hI hr M s
  have he : Function.Surjective f :=
    LinearMap.range_eq_top.mp (top_unique (hs ▸ Submodule.span_le.mpr h))
  let seq : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (ModuleCat.ofHom f.ker.subtype) (ModuleCat.ofHom f)
      (by ext x; exact x.2)
  have hseq : seq.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
        (LinearMap.exact_subtype_ker_map f)
    · exact (ModuleCat.mono_iff_injective _).mpr f.ker.subtype_injective
    · exact (ModuleCat.epi_iff_surjective _).mpr he
  have hk : Module.Finite R (ModuleCat.of R f.ker) :=
    show Module.Finite R f.ker from inferInstance
  exact htGood_exact ((dual_shortExact hI hseq).homology_exact₁ i (i+1) rfl)
    (ih (ModuleCat.of R f.ker)) (hf _)

omit [IsNoetherianRing R] in
private lemma ht_lower {b : ℤ} (hb : I.IsStrictlyGE b) (M : ModuleCat.{u} R) :
    CochainComplex.IsStrictlyGE (HC M I) b := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  apply ModuleCat.isZero_iff_subsingleton.mpr
  change Subsingleton (M ⟶ I.X i)
  exact ⟨fun x y => (I.isZero_of_isStrictlyGE b i hi).eq_of_tgt x y⟩

omit [IsNoetherianRing R] in
private lemma ht_zero {b i : ℤ} (hb : I.IsStrictlyGE b) (hi : i < b) (M : ModuleCat.{u} R) :
    htGood W ((HC M I).homology i) := by
  have := ht_lower hb M
  have := ModuleCat.subsingleton_of_isZero (CochainComplex.isZero_of_isGE (HC M I) b i hi)
  refine ⟨?_, by rw [Module.support_eq_empty]; exact Set.empty_subset _⟩
  exact Module.Finite.of_surjective (0 : R →ₗ[R] (HC M I).homology i)
    fun x => ⟨0, Subsingleton.elim _ _⟩

/-- Hom out of a finite module into a bounded-below complex of injectives
preserves finite cohomology and does not enlarge its support. -/
theorem homFinite {b : ℤ} (hI : ∀ i, Injective (I.X i)) (hb : I.IsStrictlyGE b)
    (hfin : ∀ i, Module.Finite R (I.homology i))
    (hsup : ∀ i, Module.support R (I.homology i) ⊆ W)
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    CochainComplex.IsStrictlyGE (HC M I) b ∧ (∀ i, Module.Finite R ((HC M I).homology i)) ∧
      ∀ i, Module.support R ((HC M I).homology i) ⊆ W := by
  have hr := htGood_ring (I := I) (W := W) fun i => ⟨hfin i, hsup i⟩
  have hall (i : ℤ) : ∀ (N : ModuleCat.{u} R) [Module.Finite R N],
      htGood W ((HC N I).homology i) := by
    rcases lt_or_ge i (b-1) with hi | hi
    · exact fun N _ => ht_zero hb (by omega) N
    induction i, hi using Int.leInduction with
    | base => exact fun N _ => ht_zero hb (by omega) N
    | succ j _ ih => exact ht_step hI hr j ih
  exact ⟨ht_lower hb M, fun i => (hall i M).1, fun i => (hall i M).2⟩

end
end Telescope

namespace Telescope

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated OMA.S_arxiv_2611_04690
open scoped ZeroObject
universe u
noncomputable section
local instance (R : Type u) [CommRing R] : HasDerivedCategory (ModuleCat.{u} R) :=
  HasDerivedCategory.standard _
variable {R : Type u} [CommRing R]


variable [IsNoetherianRing R] {W : Set (PrimeSpectrum R)} {S : ObjectProperty (Derived R)}

abbrev DB (I : CochainComplex (ModuleCat.{u} R) ℤ) (M : ModuleCat.{u} R) : Derived R :=
  DerivedCategory.Q.obj (HC M I)

omit [IsNoetherianRing R] in
lemma DB_triangle (I : CochainComplex (ModuleCat.{u} R) ℤ)
    (hI : ∀ i, Injective (I.X i)) {A B C : ModuleCat.{u} R}
    {f : A ⟶ B} {g : B ⟶ C} {e : f ≫ g = 0} (hs : (ShortComplex.mk f g e).ShortExact) :
    ∃ (h : DB I A ⟶ (DB I C)⟦(1:ℤ)⟧),
      Triangle.mk (DerivedCategory.Q.map (pre I g)) (DerivedCategory.Q.map (pre I f)) h ∈
        distTriang (Derived R) :=
  ⟨_, DerivedCategory.triangleOfSES_distinguished (dual_shortExact hI hs)⟩

omit [IsNoetherianRing R] in
lemma DB_zero (I : CochainComplex (ModuleCat.{u} R) ℤ)
    {M : ModuleCat.{u} R} {b : M} (hb : gen M b) (ht : annGen M b = ⊤) :
    IsZero (DB I M) := by
  apply DerivedCategory.Q.map_isZero
  rw [IsZero.iff_id_eq_zero]
  ext i x
  change x = 0
  simpa only [one_smul] using gen_dualKilled I hb i 1 (by rw [ht]; trivial) x

/-- Noetherian induction on the annihilator, entirely in the ambient module category. -/
theorem cyclic_generation (I : CochainComplex (ModuleCat.{u} R) ℤ)
    (hI : ∀ i, Injective (I.X i))
    (hfin : ∀ (M : ModuleCat.{u} R) [Module.Finite R M],
      IsBelowFinite (DB I M) ∧ IsSupported W (DB I M))
    (hs : RelativelyLocalizing S) (hgen : ∀ Y, IsBoundedSupported W Y → S Y)
    (htor : ∀ (p : PrimeSpectrum R) (Y : Derived R), IsBelowFinite Y → IsSupported W Y →
      (∀ i, ∃ c : R, c ∉ p.asIdeal ∧ c • 𝟙 (cohomology Y i) = 0) →
      (∀ c : R, c ∉ p.asIdeal → S.trW (c • 𝟙 Y)) → S Y) :
    S (DerivedCategory.Q.obj I) := by
  have := hs.2.1
  have := hs.2.2.1
  suffices H : ∀ J : Ideal R, ∀ (M : ModuleCat.{u} R) (b : M), gen M b →
      annGen M b = J → S (DB I M) by
    apply S.prop_of_iso (DerivedCategory.Q.mapIso (dualRingIso I))
    exact H _ (ModuleCat.of R R) 1 (fun z => ⟨z,mul_one z⟩) rfl
  intro J
  induction J using WellFoundedGT.induction with
  | ind J ih =>
    intro M b hb he
    subst J
    by_cases hp : (annGen M b).IsPrime
    · have := gen_finite hb
      obtain ⟨hu,wu⟩ := hfin M
      obtain ⟨A,Y,f,g,h,hT,ha,hy,wy,ht⟩ :=
        Generic.generic (HC M I) (annGen M b) (gen_dualKilled I hb) hu wu hs hgen
      apply S.ext_of_isTriangulatedClosed₂ _ hT ha
      apply htor ⟨annGen M b,hp⟩ Y hy wy ht
      intro x hx
      apply trW_scalar_transfer (ObjectProperty.trW.mk' S hT ha) x
      obtain ⟨L,c,k,e,he,hc,hlt⟩ := gen_split hb hx (x • 𝟙 M) (gen_inj hb hp hx) rfl
      obtain ⟨d,hd⟩ := DB_triangle I hI he
      rw [pre_scalar, Functor.map_smul, CategoryTheory.Functor.map_id] at hd
      exact ObjectProperty.trW.mk' S hd (ih _ hlt L c hc rfl)
    · rcases Ideal.not_isPrime_iff.mp hp with ht | ⟨x,hx,y,hy,hxy⟩
      · exact S.prop_of_isZero (DB_zero I hb ht)
      obtain ⟨N,a,f,hf,hi,ha,hn⟩ := gen_nonprime hb hy hxy
      obtain ⟨L,c,g,e,he,hc,hl⟩ := gen_split hb hx f hf hi
      obtain ⟨d,hd⟩ := DB_triangle I hI he
      exact S.ext_of_isTriangulatedClosed₂ _ hd (ih _ hl L c hc rfl) (ih _ hn N a ha rfl)

end
end Telescope

namespace Telescope

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated OMA.S_arxiv_2611_04690
open scoped ZeroObject
universe u
noncomputable section
local instance (R : Type u) [CommRing R] : HasDerivedCategory (ModuleCat.{u} R) :=
  HasDerivedCategory.standard _
variable {R : Type u} [CommRing R]


variable [IsNoetherianRing R] {W : Set (PrimeSpectrum R)} {S : ObjectProperty (Derived R)}

/-- Transfer the degreewise estimates along an injective resolution. -/
lemma DB_finite {I : CochainComplex (ModuleCat.{u} R) ℤ}
    {b : ℤ} (hI : ∀ i, Injective (I.X i)) (hb : I.IsStrictlyGE b)
    {X : Derived R} (e : X ≅ DerivedCategory.Q.obj I)
    (hf : ∀ i, Module.Finite R (cohomology X i)) (hw : IsSupported W X)
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    IsBelowFinite (DB I M) ∧ IsSupported W (DB I M) := by
  let E (i : ℤ) : cohomology X i ≅ I.homology i :=
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapIso e ≪≫
      (DerivedCategory.homologyFunctorFactors _ i).app I
  have hf' (i : ℤ) : Module.Finite R (I.homology i) := by
    have := hf i
    exact Module.Finite.equiv (E i).toLinearEquiv
  have hw' (i : ℤ) : Module.support R (I.homology i) ⊆ W := by
    rw [← (E i).toLinearEquiv.support_eq]
    exact hw i
  obtain ⟨hl,hg,hs⟩ := homFinite hI hb hf' hw' M
  let F (i : ℤ) : cohomology (DB I M) i ≅ (HC M I).homology i :=
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).app _
  refine ⟨⟨⟨b, ?_⟩, fun i => ?_⟩, fun i => ?_⟩
  · exact inferInstanceAs ((DerivedCategory.Q.obj (HC M I)).IsGE b)
  · have := hg i
    exact Module.Finite.equiv (F i).symm.toLinearEquiv
  · rw [(F i).toLinearEquiv.support_eq]
    exact hs i

theorem forward {X : Derived R} (h : IsBelowFinite X ∧ IsSupported W X)
    (hs : RelativelyLocalizing S) (hgen : ∀ Y, IsBoundedSupported W Y → S Y)
    (htor : ∀ (p : PrimeSpectrum R) (Y : Derived R), IsBelowFinite Y → IsSupported W Y →
      (∀ i, ∃ c : R, c ∉ p.asIdeal ∧ c • 𝟙 (cohomology Y i) = 0) →
      (∀ c : R, c ∉ p.asIdeal → S.trW (c • 𝟙 Y)) → S Y) :
    S X := by
  have := hs.2.1
  obtain ⟨b,hb⟩ := h.1.1
  obtain ⟨I,hI,hl,⟨e⟩⟩ := resolution X b
  exact S.prop_of_iso e.symm
    (cyclic_generation I hI (DB_finite hI hl e h.1.2 h.2) hs hgen htor)

end
end Telescope

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_04690.main := by
  intro R _ _ W _ X
  refine ⟨?_, Telescope.reverse_direction W X⟩
  intro h S hs hb
  exact Telescope.forward h hs hb (fun p _ => Telescope.torsion_telescope hs hb p)
