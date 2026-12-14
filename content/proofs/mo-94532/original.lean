import OMAStatements.S_mo_94532
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Algebra.Category.Grp.LargeColimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Ulift

/- Crux. For every countable abelian group F, every additive homomorphism
p : F →+ ZMod 2, and every proof that doubling on F is injective, there is
a sequence b : ℕ → ZMod 2 such that there do not exist y : F and x : ℕ → F
with p y = 1, p (x n) = b n for every n : ℕ, and
x n = (b n).val • y + 2 • x (n + 1) for every n : ℕ. -/

open CategoryTheory Limits OMA.S_mo_94532

namespace CountableCounterexample

private def FlatAt.{w,u,v} {D : Type u} [Category.{v} D] (X : D) : Prop :=
  ∀ ⦃E : D⦄ (p : E ⟶ X), Epi p →
    ∀ ⦃K : D⦄, IsFinitelyPresentable.{w} K →
      ∀ f : K ⟶ X, ∃ g : K ⟶ E, g ≫ p = f

universe w u v u' v'

private theorem digitObstruction {F : Type} [AddCommGroup F] [Countable F]
    (p : F →+ ZMod 2) (h₂ : Function.Injective (fun x : F => (2 : ℕ) • x)) :
    ∃ b : ℕ → ZMod 2, ¬ ∃ (y : F) (x : ℕ → F),
      p y = 1 ∧ (∀ n, p (x n) = b n) ∧
        (∀ n, x n = (b n).val • y + (2 : ℕ) • x (n + 1)) := by
  classical
  by_contra! h
  choose y x hy hx hstep using h
  have hi : Function.Injective (fun b => (y b, x b 0)) := by
    intro b c heq
    have hyc : y b = y c := congrArg Prod.fst heq
    have hxc (n : ℕ) : x b n = x c n := by
      induction n with
      | zero => exact congrArg Prod.snd heq
      | succ n ih =>
          have hd : b n = c n := (hx b n).symm.trans ((congrArg p ih).trans (hx c n))
          apply h₂
          apply add_left_cancel (a := (c n).val • y c)
          rw [← hstep c n, ← ih, hstep b n, hd, hyc]
    funext n
    exact (hx b n).symm.trans ((congrArg p (hxc n)).trans (hx c n))
  let := hi.countable
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → ZMod 2)
  obtain ⟨n, hn⟩ := hg (fun i => g i i + 1)
  have h := congrFun hn n
  exact one_ne_zero (add_left_cancel (show g n n + 1 = g n n + 0 by simpa using h.symm))

private def P : ObjectProperty AddCommGrpCat.{0} := fun X => Countable X

private abbrev C := P.FullSubcategory

private abbrev pack (G : Type) [AddCommGroup G] [Countable G] : C :=
  ⟨AddCommGrpCat.of G, inferInstanceAs (Countable G)⟩

private instance : P.IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ h := by
    let : Countable Y := h
    exact (AddCommGrpCat.mono_iff_injective f).mp inferInstance |>.countable

private instance : P.IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ h := by
    let : Countable X := h
    exact (AddCommGrpCat.epi_iff_surjective f).mp inferInstance |>.countable

private instance : P.ContainsZero :=
  ⟨⟨AddCommGrpCat.of PUnit, AddCommGrpCat.isZero_of_subsingleton _,
    inferInstanceAs (Countable PUnit)⟩⟩

private instance : P.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := by
    constructor
    rintro X ⟨q⟩
    have (j : J) : Countable (q.diag.obj ⟨j⟩) := q.prop_diag_obj ⟨j⟩
    have hc := isLimitOfPreserves (forget AddCommGrpCat.{0}) q.isLimit
    refine Function.Injective.countable (f := fun (x : X) (j : J) => q.cone.π.app ⟨j⟩ x) ?_
    intro a b heq
    apply (Types.isLimitEquivSections hc).injective
    apply Subtype.ext
    funext j
    exact congrFun heq j.as

private theorem surj_epi {X Y : C} (f : X ⟶ Y) (hf : Function.Surjective f.hom) : Epi f := by
  have : Epi (P.ι.map f) := (AddCommGrpCat.epi_iff_surjective _).mpr hf
  exact Functor.epi_of_epi_map P.ι inferInstance

private theorem surj_of_epi {X Y : C} (f : X ⟶ Y) [Epi f] :
    Function.Surjective f.hom := by
  let := P.preservesEpimorphisms_ι_of_isNormalMonoCategory
  exact (AddCommGrpCat.epi_iff_surjective (P.ι.map f)).mp inferInstance

private instance : Countable (AddCircle (1 : ℚ)) :=
  (QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℚ))).countable

-- Testing against the countable character group detects ambient colimits.
open AddCommGrpCat.Colimits in
private noncomputable def ambientColimit {J : Type*} [Category* J] {D : J ⥤ C}
    {c : Cocone D} (hc : IsColimit c) : IsColimit (P.ι.mapCocone c) := by
  classical
  let F := D ⋙ P.ι
  let t := P.ι.mapCocone c
  apply isColimit_of_bijective_desc F t
  change Function.Bijective (Quot.desc F t).toIntLinearMap
  rw [← CharacterModule.dual_bijective_iff_bijective]
  refine ⟨fun χ ψ eq => ?_, fun χ => ?_⟩
  · let Q := pack (AddCircle (1 : ℚ))
    have hh : P.homMk (Y := Q) (AddCommGrpCat.ofHom χ) =
        P.homMk (Y := Q) (AddCommGrpCat.ofHom ψ) := by
      apply hc.hom_ext
      intro j
      apply P.ι.map_injective
      ext x
      change χ (t.ι.app j x) = ψ (t.ι.app j x)
      rw [← Quot.ι_desc F t j x]
      exact DFunLike.congr_fun eq (Quot.ι F j x)
    exact CharacterModule.ext _ (fun x => congrArg (fun f : c.pt ⟶ Q => f.hom x) hh)
  · let c' : Cocone D :=
      { pt := pack (AddCircle (1 : ℚ))
        ι :=
          { app j := P.homMk (AddCommGrpCat.ofHom (χ.comp (Quot.ι F j)))
            naturality {j j'} u := by
              apply P.ι.map_injective
              ext x
              change χ (Quot.ι F j' (F.map u x)) = χ (Quot.ι F j x)
              rw [Quot.map_ι F (f := u)] } }
    refine ⟨(hc.desc c').hom.hom, ?_⟩
    refine Quot.addMonoidHom_ext _ (fun j x => ?_)
    change (hc.desc c').hom (Quot.desc F t (Quot.ι F j x)) = χ (Quot.ι F j x)
    rw [Quot.ι_desc]
    exact DFunLike.congr_fun (congrArg (fun f => f.hom.hom) (hc.fac c' j)) x

private abbrev Two := pack (ZMod 2)

private theorem twice_zmod (x : ZMod 2) : (2 : ℕ) • x = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private def twoHom {A : Type*} [AddCommGroup A] (x : A) (h : (2 : ℕ) • x = 0) :
    ZMod 2 →+ A :=
  ZMod.lift 2 ⟨zmultiplesHom A x, by simpa [two_zsmul, two_nsmul] using h⟩

private theorem twoHom_one {A : Type*} [AddCommGroup A] (x : A) (h : (2 : ℕ) • x = 0) :
    twoHom x h 1 = x := by
  simpa [twoHom] using ZMod.lift_coe 2 ⟨zmultiplesHom A x, by simpa [two_zsmul, two_nsmul] using h⟩ (1 : ℤ)

private theorem two_ext {Y : C} {f g : Two ⟶ Y} (h : f.hom 1 = g.hom 1) : f = g := by
  apply P.ι.map_injective
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro z
  change ZMod 2 at z
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective z
  change f.hom (i : ZMod 2) = g.hom (i : ZMod 2)
  rw [← zsmul_one, map_zsmul, map_zsmul, h]

private abbrev under : C ⥤ Type := P.ι ⋙ forget AddCommGrpCat.{0}

private noncomputable def underlyingColimit {J : Type w} [SmallCategory J] [IsFiltered J]
    {D : J ⥤ C} {c : Cocone D} (hc : IsColimit c) :
    IsColimit (under.mapCocone c) := by
  apply isColimitOfReflects (CategoryTheory.uliftFunctor.{w,0})
  exact isColimitOfPreserves (forget AddCommGrpCat.{w})
    (isColimitOfPreserves AddCommGrpCat.uliftFunctor.{w,0} (ambientColimit hc))

-- A map out of ZMod 2 is determined by one element killed by doubling.
private theorem twoPresentable : IsFinitelyPresentable.{w} Two := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  constructor
  intro J _ _
  constructor
  intro D
  constructor
  intro c hc
  refine ⟨Types.FilteredColimit.isColimitOf _ _ ?_ ?_⟩
  · intro f
    have ht := underlyingColimit hc
    obtain ⟨i, (x : (D.obj _).obj), hx⟩ :=
      Types.jointly_surjective_of_isColimit ht (f.hom (1 : ZMod 2))
    have hx' : (c.ι.app i).hom x = f.hom 1 := hx
    have hzero : (c.ι.app i).hom ((2 : ℕ) • x) = (c.ι.app i).hom 0 := by
      rw [map_nsmul, hx', ← map_nsmul, twice_zmod, map_zero, map_zero]
    obtain ⟨j, a, ha⟩ := (Types.FilteredColimit.isColimit_eq_iff' ht ((2 : ℕ) • x) (0 : (D.obj i).obj)).mp hzero
    have hz : (2 : ℕ) • (D.map a).hom x = 0 := by
      change (D.map a).hom ((2 : ℕ) • x) = (D.map a).hom 0 at ha
      simpa only [map_zero, map_nsmul] using ha
    refine ⟨j, P.homMk (AddCommGrpCat.ofHom (twoHom ((D.map a).hom x) hz)), ?_⟩
    apply two_ext
    change f.hom 1 = (c.ι.app j).hom (twoHom ((D.map a).hom x) hz 1)
    rw [twoHom_one, ← hx']
    exact (DFunLike.congr_fun (congrArg (fun m => m.hom.hom) (c.w a)) x).symm
  · intro i j f g hfg
    have ht := underlyingColimit hc
    have h : (c.ι.app i).hom (f.hom 1) = (c.ι.app j).hom (g.hom 1) :=
      congrArg (fun m : Two ⟶ c.pt => m.hom 1) hfg
    obtain ⟨k, a, b, eq⟩ := (Types.FilteredColimit.isColimit_eq_iff _ ht).mp h
    exact ⟨k, a, b, two_ext eq⟩


private theorem free_lift {J : Type} [Countable J] {E X : C}
    (p : E ⟶ X) [Epi p] (f : pack (FreeAbelianGroup J) ⟶ X) :
    ∃ g : pack (FreeAbelianGroup J) ⟶ E, g ≫ p = f := by
  classical
  let k (j : J) := (surj_of_epi p (f.hom (FreeAbelianGroup.of j))).choose
  refine ⟨P.homMk (AddCommGrpCat.ofHom (FreeAbelianGroup.lift k)), ?_⟩
  apply P.ι.map_injective
  apply AddCommGrpCat.hom_ext
  apply FreeAbelianGroup.lift_ext
  intro j
  change p.hom (FreeAbelianGroup.lift k (FreeAbelianGroup.of j)) = f.hom (FreeAbelianGroup.of j)
  simpa only [FreeAbelianGroup.lift_apply_of] using
    (surj_of_epi p (f.hom (FreeAbelianGroup.of j))).choose_spec

private abbrev freeOn (X : C) : C :=
  letI : Countable X.obj := X.property
  pack (FreeAbelianGroup X.obj)

private def freeOnto (X : C) : freeOn X ⟶ X :=
  P.homMk (AddCommGrpCat.ofHom (FreeAbelianGroup.lift (fun x : X.obj => x)))

private theorem freeOnto_epi (X : C) : Epi (freeOnto X) := by
  apply surj_epi
  intro x
  exact ⟨FreeAbelianGroup.of x, FreeAbelianGroup.lift_apply_of _ _⟩

private theorem freeOn_flat (X : C) : FlatAt.{w} (freeOn X) := by
  let : Countable X.obj := X.property
  intro E p hp K hK f
  obtain ⟨s, hs⟩ := free_lift p (𝟙 (freeOn X))
  exact ⟨f ≫ s, by simp [hs]⟩

private theorem flat_two_injective {X : C} (hX : FlatAt.{w} X) :
    Function.Injective (fun x : X.obj => (2 : ℕ) • x) := by
  let : Countable X.obj := X.property
  let e := FreeAbelianGroup.equivFinsupp X.obj
  have hn (x : X.obj) (hx : (2 : ℕ) • x = 0) : x = 0 := by
    obtain ⟨g, hg⟩ := hX (freeOnto X) (freeOnto_epi X) twoPresentable.{w}
      (P.homMk (AddCommGrpCat.ofHom (twoHom x hx)))
    have h : (2 : ℕ) • e (g.hom 1) = 0 := by
      rw [← map_nsmul, ← map_nsmul, twice_zmod, map_zero, map_zero]
    have h' : g.hom 1 = 0 := by
      apply e.injective
      rw [map_zero]
      exact (IsAddTorsionFree.nsmul_right_injective (show (2 : ℕ) ≠ 0 by decide))
        (h.trans (nsmul_zero _).symm)
    have hg' := congrArg (fun m : Two ⟶ X => m.hom 1) hg
    change (freeOnto X).hom (g.hom 1) = twoHom x hx 1 at hg'
    simpa only [h', map_zero, twoHom_one] using hg'.symm
  intro a b hab
  apply sub_eq_zero.mp
  apply hn
  change (2 : ℕ) • a = (2 : ℕ) • b at hab
  rw [nsmul_sub, hab, sub_self]

private def pairHom {X : Type} [AddCommGroup X] (a b : X) : (ℤ × ℤ) →+ X where
  toFun z := z.1 • a + z.2 • b
  map_zero' := by simp
  map_add' z w := by simp only [Prod.fst_add, Prod.snd_add, add_zsmul]; abel

private theorem pairHom_ext {X : Type} [AddCommGroup X] {f g : (ℤ × ℤ) →+ X}
    (h₁ : f (1, 0) = g (1, 0)) (h₂ : f (0, 1) = g (0, 1)) : f = g := by
  ext z
  have hz : z = z.1 • (1, 0) + z.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [hz]
  conv_rhs => rw [hz]
  simp only [map_add, map_zsmul, h₁, h₂]

private abbrev Plane := pack (ℤ × ℤ)

private theorem plane_lift {X Y : C} (p : X ⟶ Y) [Epi p] (f : Plane ⟶ Y) :
    ∃ g : Plane ⟶ X, g ≫ p = f := by
  obtain ⟨a, ha⟩ := surj_of_epi p (f.hom (1, 0))
  obtain ⟨b, hb⟩ := surj_of_epi p (f.hom (0, 1))
  refine ⟨P.homMk (AddCommGrpCat.ofHom (pairHom a b)), ?_⟩
  apply P.ι.map_injective
  apply AddCommGrpCat.hom_ext
  apply pairHom_ext
  · simpa [pairHom] using ha
  · simpa [pairHom] using hb

private def step (b : ZMod 2) : Plane ⟶ Plane :=
  P.homMk (AddCommGrpCat.ofHom (pairHom (1, 0) ((b.val : ℤ), 2)))

-- Both generators are written in the standard basis at every stage.
private abbrev chain (b : ℕ → ZMod 2) : ℕ ⥤ C :=
  Functor.ofSequence (fun n => step (b n))

private theorem chain_step (b : ℕ → ZMod 2) (n : ℕ) :
    (chain b).map (homOfLE (n.le_add_right 1)) = step (b n) :=
  Functor.ofSequence_map_homOfLE_succ _ _

private noncomputable def chainCocone (b : ℕ → ZMod 2) : Cocone (chain b) := by
  let t := AddCommGrpCat.FilteredColimits.colimitCocone.{0,0} (chain b ⋙ P.ι)
  haveI : Countable t.pt := by
    change Countable (Quot _)
    refine Function.Surjective.countable
      (f := fun z : ℕ × (ℤ × ℤ) => Quot.mk _ ⟨z.1, z.2⟩) ?_
    rintro ⟨⟨n, z⟩⟩
    exact ⟨(n, z), rfl⟩
  exact ⟨⟨t.pt, inferInstanceAs (Countable t.pt)⟩,
    { app n := P.homMk (t.ι.app n)
      naturality {_ _} f := P.ι.map_injective (t.ι.naturality f) }⟩

private noncomputable def chainIsColimit (b : ℕ → ZMod 2) :
    IsColimit (chainCocone b) := by
  apply isColimitOfReflects P.ι
  exact AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit.{0,0} (chain b ⋙ P.ι)

private theorem chainFlat (b : ℕ → ZMod 2) : FlatAt.{w} (chainCocone b).pt := by
  intro E p hp K hK f
  let : IsFinitelyPresentable.{w} K := hK
  let : Fact (Cardinal.IsRegular (Cardinal.aleph0 : Cardinal.{w})) :=
    Cardinal.fact_isRegular_aleph0
  let : IsCardinalFiltered ℕ (Cardinal.aleph0 : Cardinal.{w}) :=
    (isCardinalFiltered_aleph0_iff.{w} ℕ).mpr inferInstance
  obtain ⟨n, g, rfl⟩ := IsCardinalPresentable.exists_hom_of_isColimit
    (Cardinal.aleph0 : Cardinal.{w}) (chainIsColimit b) f
  let i : Plane ⟶ (chainCocone b).pt := (chainCocone b).ι.app n
  let : Epi (pullback.snd p i) := Abelian.epi_snd_of_isLimit p i (pullback.isLimit p i)
  obtain ⟨s, hs⟩ := plane_lift (pullback.snd p i) (𝟙 Plane)
  let g' : K ⟶ Plane := g
  have h : (s ≫ pullback.fst p i) ≫ p = i := by
    calc
      (s ≫ pullback.fst p i) ≫ p = s ≫ (pullback.fst p i ≫ p) :=
        Category.assoc _ _ _
      _ = s ≫ (pullback.snd p i ≫ i) :=
        congrArg (s ≫ ·) (pullback.condition (f := p) (g := i))
      _ = (s ≫ pullback.snd p i) ≫ i := (Category.assoc _ _ _).symm
      _ = i := by rw [hs, Category.id_comp]
  exact ⟨g' ≫ (s ≫ pullback.fst p i), (Category.assoc _ _ _).trans (congrArg (g' ≫ ·) h)⟩

private def digitMap (b : ZMod 2) : Plane ⟶ Two :=
  P.homMk (AddCommGrpCat.ofHom (pairHom 1 b))

private def digitCocone (b : ℕ → ZMod 2) : Cocone (chain b) where
  pt := Two
  ι := NatTrans.ofSequence (fun n => digitMap (b n)) (by
    intro n
    change (chain b).map (homOfLE (n.le_add_right 1)) ≫ digitMap (b (n + 1)) = digitMap (b n)
    rw [chain_step]
    apply P.ι.map_injective
    apply AddCommGrpCat.hom_ext
    apply pairHom_ext
    · change pairHom (1 : ZMod 2) (b (n + 1)) (pairHom (1, 0) (((b n).val : ℤ), 2) (1, 0)) =
        pairHom (1 : ZMod 2) (b n) (1, 0)
      simp [pairHom]
    · change pairHom (1 : ZMod 2) (b (n + 1)) (pairHom (1, 0) (((b n).val : ℤ), 2) (0, 1)) =
        pairHom (1 : ZMod 2) (b n) (0, 1)
      have htwo : (2 : ZMod 2) = 0 := by decide
      simp [pairHom, htwo])

private theorem noPrecover {F : C} (p : F ⟶ Two) (hF : FlatAt.{w} F)
    (hlift : ∀ ⦃G : C⦄, FlatAt.{w} G → ∀ f : G ⟶ Two, ∃ g : G ⟶ F, g ≫ p = f) :
    False := by
  let : Countable F.obj := F.property
  obtain ⟨b, hb⟩ := digitObstruction p.hom.hom (flat_two_injective hF)
  let q : (chainCocone b).pt ⟶ Two := (chainIsColimit b).desc (digitCocone b)
  obtain ⟨g, hg⟩ := hlift (chainFlat b) q
  let a (n : ℕ) : Plane ⟶ (chainCocone b).pt := (chainCocone b).ι.app n
  let j (n : ℕ) : Plane ⟶ F := a n ≫ g
  have hj (n : ℕ) : j n ≫ p = (digitCocone b).ι.app n :=
    (Category.assoc (a n) g p).trans
      ((congrArg (a n ≫ ·) hg).trans ((chainIsColimit b).fac (digitCocone b) n))
  have hind (n : ℕ) : step (b n) ≫ j (n + 1) = j n := by
    let d : Plane ⟶ Plane := (chain b).map (homOfLE (n.le_add_right 1))
    have hd : d = step (b n) := chain_step b n
    have ha : d ≫ a (n + 1) = a n := (chainCocone b).w (homOfLE (n.le_add_right 1))
    rw [← hd]
    exact (Category.assoc d (a (n + 1)) g).symm.trans (congrArg (· ≫ g) ha)
  have heval (n : ℕ) (z : ℤ × ℤ) :
      (j (n + 1)).hom (pairHom (1, 0) (((b n).val : ℤ), 2) z) = (j n).hom z := by
    exact congrArg (fun m : Plane ⟶ F => m.hom z) (hind n)
  have hy (n : ℕ) : (j n).hom (1, 0) = (j 0).hom (1, 0) := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [pairHom, ih] using heval n (1, 0)
  apply hb
  refine ⟨(j 0).hom (1, 0), fun n => (j n).hom (0, 1), ?_, ?_, ?_⟩
  · exact (congrArg (fun m : Plane ⟶ Two => m.hom (1, 0)) (hj 0)).trans
      (by
        change pairHom (1 : ZMod 2) (b 0) (1, 0) = 1
        simp [pairHom])
  · intro n
    exact (congrArg (fun m : Plane ⟶ Two => m.hom (0, 1)) (hj n)).trans
      (by
        change pairHom (1 : ZMod 2) (b n) (0, 1) = b n
        simp [pairHom])
  · intro n
    have h := (heval n (0, 1)).symm
    have hz : pairHom (1, 0) (((b n).val : ℤ), 2) (0, 1) =
        (b n).val • ((1, 0) : ℤ × ℤ) + (2 : ℕ) • ((0, 1) : ℤ × ℤ) := by
      ext <;> simp [pairHom]
    rw [hz] at h
    change (j n).hom.hom (0, 1) = (j (n + 1)).hom.hom
      ((b n).val • ((1, 0) : ℤ × ℤ) + (2 : ℕ) • ((0, 1) : ℤ × ℤ)) at h
    rw [map_add, map_nsmul, map_nsmul] at h
    have hy' : (j (n + 1)).hom.hom (1, 0) = (j 0).hom.hom (1, 0) := hy (n + 1)
    rw [hy'] at h
    exact h

section Equivalence

variable {D : Type u} [Category.{v} D] {B : Type u'} [Category.{v'} B]

private theorem flat_iso {X Y : D} (i : X ≅ Y) (hX : FlatAt.{w} X) : FlatAt.{w} Y := by
  intro E p hp K hK f
  obtain ⟨g, hg⟩ := hX (p ≫ i.inv) inferInstance hK (f ≫ i.inv)
  exact ⟨g, by simpa using congrArg (fun k => k ≫ i.hom) hg⟩

private theorem flat_map (T : D ⥤ B) [T.IsEquivalence] {X : D} (hX : FlatAt.{w} X) :
    FlatAt.{w} (T.obj X) := by
  intro E p hp K hK f
  let e := T.objObjPreimageIso E
  let k := T.objObjPreimageIso K
  let p' := T.preimage (e.hom ≫ p)
  have hp' : Epi p' := by
    apply Functor.epi_of_epi_map T
    simpa [p'] using (inferInstance : Epi (e.hom ≫ p))
  let f' := T.preimage (k.hom ≫ f)
  have : Fact (Cardinal.IsRegular (Cardinal.aleph0 : Cardinal.{w})) :=
    Cardinal.fact_isRegular_aleph0
  have hK' : IsFinitelyPresentable.{w} (T.objPreimage K) :=
    (isCardinalPresentable_iff_of_isEquivalence _ _ T).mp
      (isCardinalPresentable_of_iso k.symm (Cardinal.aleph0 : Cardinal.{w}))
  obtain ⟨g, hg⟩ := hX p' hp' hK' f'
  refine ⟨k.inv ≫ T.map g ≫ e.hom, ?_⟩
  calc
    (k.inv ≫ T.map g ≫ e.hom) ≫ p = k.inv ≫ T.map (g ≫ p') := by simp [p']
    _ = f := by
      rw [hg]
      simp [f']

private theorem flat_of_map (T : D ⥤ B) [T.IsEquivalence] {X : D}
    (hX : FlatAt.{w} (T.obj X)) : FlatAt.{w} X :=
  flat_iso (T.asEquivalence.unitIso.symm.app X) (flat_map T.inv hX)

private theorem enough_map (T : C ⥤ D) [T.IsEquivalence] : HasEnoughFlatObjects D := by
  intro X
  let Y := T.objPreimage X
  have : Epi (freeOnto Y) := freeOnto_epi Y
  exact ⟨T.obj (freeOn Y), T.map (freeOnto Y) ≫ (T.objObjPreimageIso X).hom,
    flat_map T (freeOn_flat.{max u v} Y), inferInstance⟩

private theorem noCover_map (T : C ⥤ D) [T.IsEquivalence] :
    ¬ ∃ (F : D) (p : F ⟶ T.obj Two), IsFlatCover p := by
  rintro ⟨F, p, hF, hlift, _⟩
  let i := T.objObjPreimageIso F
  let q := T.preimage (i.hom ≫ p)
  apply noPrecover.{max u v} q
    (flat_of_map T (flat_iso i.symm (show FlatAt.{max u v} F from hF)))
  intro G hG f
  obtain ⟨g, hg⟩ := hlift (show IsFlatObject (T.obj G) from flat_map T hG) (T.map f)
  refine ⟨T.preimage (g ≫ i.inv), T.map_injective ?_⟩
  simpa [q] using hg

end Equivalence

-- Quotients of one countable free group give a small category of representatives.
private abbrev Relations := AddSubgroup (FreeAbelianGroup ℕ)

private def quotientObj (R : Relations) : C :=
  ⟨AddCommGrpCat.of (FreeAbelianGroup ℕ ⧸ R),
    (QuotientAddGroup.mk_surjective (s := R)).countable⟩

private abbrev SmallGroups : Type := InducedCategory C quotientObj

private abbrev smallToCountable : SmallGroups ⥤ C := inducedFunctor quotientObj

private instance : smallToCountable.EssSurj where
  mem_essImage X := by
    let : Countable X.obj := X.property
    obtain ⟨s, hs⟩ := exists_surjective_nat X.obj
    let f := FreeAbelianGroup.lift s
    have hf : Function.Surjective f := by
      intro x
      obtain ⟨n, rfl⟩ := hs x
      exact ⟨FreeAbelianGroup.of n, FreeAbelianGroup.lift_apply_of s n⟩
    refine ⟨(f.ker : SmallGroups), ⟨P.isoMk ?_⟩⟩
    change AddCommGrpCat.of (FreeAbelianGroup ℕ ⧸ f.ker) ≅ X.obj
    exact (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toAddCommGrpIso

private instance : smallToCountable.IsEquivalence where

private noncomputable def liftedEquivalence :
    C ≌ ULiftHom.{v} (ULift.{u} SmallGroups) :=
  smallToCountable.asEquivalence.symm.trans (ULiftHomULiftCategory.equiv SmallGroups)

private theorem universalCounterexample :
    ¬ (∀ (A : Type u) [Category.{v} A] [Abelian A], HasEnoughFlatObjects A →
      ∀ X : A, ∃ (F : A) (p : F ⟶ X), IsFlatCover p) := by
  intro h
  let D := ULiftHom.{v} (ULift.{u} SmallGroups)
  let e : C ≌ D := liftedEquivalence
  let : Preadditive D := .ofFullyFaithful e.fullyFaithfulInverse
  let : HasFiniteLimits D := ⟨fun _ _ _ => Adjunction.hasLimitsOfShape_of_equivalence e.inverse⟩
  let : Abelian D := abelianOfEquivalence e.inverse
  exact noCover_map e.functor (h D (enough_map e.functor) (e.functor.obj Two))

end CountableCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_94532.main) :=
  CountableCounterexample.universalCounterexample
