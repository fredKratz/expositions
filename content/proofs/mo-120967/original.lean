import OMAStatements.S_mo_120967
open CategoryTheory AlgebraicGeometry Opposite
universe u v
namespace Hull
noncomputable section
abbrev K := ULift.{u} (ZMod 2)
abbrev D := DualNumber K.{u}
abbrev B := DualNumber D.{u}
abbrev S := Spec (CommRingCat.of K.{u})
abbrev C := Over S.{u}
abbrev P (R : Type u) [CommRing R] (f : K.{u} →+* R) : C.{u} := Over.mk (Spec.map (CommRingCat.ofHom f))
abbrev dmap := algebraMap K.{u} D.{u}
abbrev inc := algebraMap D.{u} B.{u}
abbrev G := P B.{u} (inc.comp dmap)
abbrev H := P D.{u} dmap
lemma primeext {T : Type u} [CommRing T] (f g : K.{u} →+* T) : f=g := by
  let e : ZMod 2 ≃+* K.{u} := ULift.ringEquiv.symm
  have he : f.comp e.toRingHom = g.comp e.toRingHom := Subsingleton.elim ..
  ext x; simpa [RingHom.comp_apply] using DFunLike.congr_fun he (e.symm x)
abbrev res {X : Scheme.{u}} {R : Type u} [CommRing R] (f : X ⟶ Spec (CommRingCat.of R)) : R →+* Γ(X,⊤) := ((Scheme.ΓSpecIso _).inv ≫ f.appTop).hom
lemma uniqueK (X : Scheme.{u}) : Subsingleton (X ⟶ S.{u}) := ⟨fun f g => ext_to_Spec (CommRingCat.hom_ext (primeext (res f) (res g)))⟩
abbrev overMk {T U : C.{u}} (f : T.left ⟶ U.left) : T ⟶ U := Over.homMk f ((uniqueK _).elim ..)
abbrev Rt (T : C.{u}ᵒᵖ) := Γ(T.unop.left,⊤)
instance twoT (T : C.{u}ᵒᵖ) : Fact ((2:Rt T)=0) := by
  have h : (2:K.{u})=0 := by exact_mod_cast CharP.cast_eq_zero K 2
  exact ⟨by simpa only [map_ofNat,map_zero] using congrArg (res T.unop.hom) h⟩
instance dfin {R : Type u} [Finite R] : Finite (DualNumber R) := Finite.of_injective (fun x : DualNumber R => (x.fst,x.snd)) fun _ _ h => TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
lemma fin_of_fin {R T : Type u} [CommRing R] [CommRing T] [Finite T] (f : R →+* T) : f.Finite := by letI := f.toAlgebra; exact Module.Finite.of_finite
lemma hfin : IsFinite G.{u}.hom := (IsFinite.SpecMap_iff _).mpr (fin_of_fin _)
instance dualSub {R : Type u} [CommRing R] [Subsingleton (PrimeSpectrum R)] : Subsingleton (PrimeSpectrum (DualNumber R)) := by
  constructor; intro p q
  have h : PrimeSpectrum.comap (algebraMap R _) p = PrimeSpectrum.comap (algebraMap R _) q := Subsingleton.elim ..
  apply PrimeSpectrum.ext; ext x
  have z (p : PrimeSpectrum (DualNumber R)) : TrivSqZeroExt.inr x.snd ∈ p.asIdeal := p.isPrime.mem_of_pow_mem 2 (by rw [pow_two,TrivSqZeroExt.inr_mul_inr]; exact p.asIdeal.zero_mem)
  rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x,p.asIdeal.add_mem_iff_left (z p),q.asIdeal.add_mem_iff_left (z q)]
  exact Iff.of_eq (congrArg (fun t : PrimeSpectrum R => x.fst ∈ t.asIdeal) h)
lemma hconn : ConnectedSpace G.{u}.left := by change ConnectedSpace (PrimeSpectrum B); infer_instance
abbrev proj : B.{u} →+* D.{u} := (TrivSqZeroExt.fstHom D D D).toRingHom
abbrev i : H.{u} ⟶ G.{u} := overMk (Spec.map (CommRingCat.ofHom proj))
lemma hclosed : IsClosedImmersion i.{u}.left := by apply IsClosedImmersion.spec_of_surjective; exact fun x => ⟨TrivSqZeroExt.inl x,rfl⟩
abbrev liftR {A T : Type u} [CommRing A] [CommRing T] (f : A →+* T) (x : T) (hx : x*x=0) : DualNumber A →+* T := by
  letI := f.toAlgebra
  exact (DualNumber.lift ⟨(Algebra.ofId A T,x),hx,fun _ => Commute.all ..⟩).toRingHom
@[simp] lemma liftR_eps {A T : Type u} [CommRing A] [CommRing T] (f : A →+* T) (x : T) (hx : x*x=0) : liftR f x hx DualNumber.eps = x := by simp [liftR,DualNumber.lift_apply_apply]
@[simp] lemma liftR_inl {A T : Type u} [CommRing A] [CommRing T] (f : A →+* T) (x : T) (hx : x*x=0) (a : A) : liftR f x hx (TrivSqZeroExt.inl a) = f a := by simp [liftR,DualNumber.lift_apply_apply]; rfl
lemma homBij (T : C.{u}) {R : Type u} [CommRing R] (j : K.{u} →+* R) : Function.Bijective (fun m : T ⟶ P R j => res m.left) := by
  refine ⟨fun h k he => Over.OverMorphism.ext (ext_to_Spec (CommRingCat.hom_ext he)), fun f => ?_⟩
  let a : CommRingCat.of R ⟶ Γ(T.left,⊤) := CommRingCat.ofHom f
  exact ⟨overMk ((ΓSpec.adjunction.homEquiv T.left (op (CommRingCat.of R))) a.op),congrArg CommRingCat.Hom.hom (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv a)⟩
lemma dualext {A : Type u} [CommRing A] {p q : D.{u} →+* A} (h : p DualNumber.eps=q DualNumber.eps) : p=q := DualNumber.ringHom_ext (primeext ..) h
lemma biext {A : Type u} [CommRing A] {p q : B.{u} →+* A} (h : p (inc DualNumber.eps)=q (inc DualNumber.eps)) (h' : p DualNumber.eps=q DualNumber.eps) : p=q := DualNumber.ringHom_ext (dualext h) h'
structure Aff (R : Type u) [CommRing R] where
  s : R
  b : R
  hs : s*s=1
  hb : b*b=0
variable {R : Type u} [CommRing R]
lemma extAff {a b : Aff R} (hs : a.s = b.s) (hb : a.b = b.b) : a=b := by cases a; cases b; congr
lemma epssq {A V : Type u} [CommRing A] [CommRing V] (f : DualNumber A →+* V) : f DualNumber.eps * f DualNumber.eps=0 := by rw [← map_mul,DualNumber.eps_mul_eps,map_zero]
def bval (h2 : (2:R)=0) (r : B.{u} →+* R) : Aff R :=
  let x := (r.comp inc) DualNumber.eps
  ⟨1-x,r DualNumber.eps,by linear_combination epssq (r.comp inc) - x*h2,epssq r⟩
lemma bbij (h2 : (2:R)=0) (a : K.{u} →+* R) : Function.Bijective (bval h2) := by
  constructor
  · intro p q h; apply biext
    · exact (sub_right_inj (a:= (1:R))).mp (congrArg Aff.s h)
    · exact congrArg Aff.b h
  · intro t
    have hx : (1-t.s)*(1-t.s)=0 := by linear_combination t.hs + (1-t.s)*h2
    refine ⟨liftR (A:=D.{u}) (T:=R) (liftR a (1-t.s) hx) t.b t.hb,extAff ?_ ?_⟩
    · change 1-liftR (liftR a (1-t.s) hx) t.b t.hb (TrivSqZeroExt.inl (DualNumber.eps : D.{u}))=t.s; rw [liftR_inl,liftR_eps]; abel
    · exact liftR_eps ..
def dval (h2 : (2:R)=0) (r : D.{u} →+* R) : {t : Aff R // t.b=0} := ⟨⟨1-r DualNumber.eps,0,by linear_combination epssq r - r DualNumber.eps*h2,by simp⟩,rfl⟩
lemma dbij (h2 : (2:R)=0) (a : K.{u} →+* R) : Function.Bijective (dval h2) := by
  constructor
  · intro p q h; apply dualext; exact (sub_right_inj (a:= (1:R))).mp (congrArg (fun x : {t : Aff R // t.b=0} => x.val.s) h)
  · intro ⟨t,ht⟩; have hx : (1-t.s)*(1-t.s)=0 := by linear_combination t.hs + (1-t.s)*h2
    exact ⟨liftR a (1-t.s) hx, Subtype.ext (extAff (by change 1-(liftR a _ hx) DualNumber.eps=t.s; simp) ht.symm)⟩
instance [h2 : Fact ((2:R)=0)] : Group (Aff R) where
  one := ⟨1,0,by simp,by simp⟩
  mul a b := ⟨a.s*b.s,a.s*b.b+a.b,by linear_combination b.s^2*a.hs+b.hs, by linear_combination a.s^2*b.hb+a.hb+(a.s*b.b*a.b)*h2.out⟩
  inv a := ⟨a.s,-(a.s*a.b),a.hs,by linear_combination a.s^2*a.hb⟩
  mul_assoc a b c := extAff (mul_assoc ..) (by change a.s*b.s*c.b+(a.s*b.b+a.b)=a.s*(b.s*c.b+b.b)+a.b; ring)
  one_mul a := extAff (one_mul _) (by change 1*a.b+0=a.b; ring)
  mul_one a := extAff (mul_one _) (by change a.s*0+a.b=a.b; ring)
  inv_mul_cancel a := extAff a.hs (by change a.s*a.b+ -(a.s*a.b)=0; ring)
section
variable [Fact ((2:R)=0)]
def diag : Subgroup (Aff R) where
  carrier := {x | x.b=0}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by change a.s*b.b+a.b=0; simp_all only [Set.mem_setOf_eq,mul_zero,add_zero]
  inv_mem' {a} ha := by change -(a.s*a.b)=0; simp_all only [Set.mem_setOf_eq,mul_zero,neg_zero]
def amap {A : Type u} [CommRing A] [Fact ((2:A)=0)] (f : R →+* A) : Aff R →* Aff A where
  toFun a := ⟨f a.s, f a.b,by simpa only [map_mul,map_one] using congrArg f a.hs,by simpa only [map_mul,map_zero] using congrArg f a.hb⟩
  map_one' := extAff (map_one f) (map_zero f)
  map_mul' a b := extAff (map_mul f ..) (by change f (a.s*b.b+a.b)=_; rw [map_add,map_mul]; rfl)
def dmap' {A : Type u} [CommRing A] [Fact ((2:A)=0)] (f : R →+* A) : diag (R:=R) →* diag (R:=A) where
  toFun x := ⟨amap f x.val,by change f x.val.b=0; rw [show x.val.b=0 from x.prop,map_zero]⟩
  map_mul' _ _ := Subtype.ext (map_mul _ ..)
  map_one' := Subtype.ext (map_one _)
end
def FG : C.{u}ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (Aff (Rt T))
  map f := GrpCat.ofHom (amap f.unop.left.appTop.hom)
  map_id _ := by ext a : 2; rfl
  map_comp _ _ := by ext a : 2; rfl
def FH : C.{u}ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (diag (R:=Rt T))
  map f := GrpCat.ofHom (dmap' f.unop.left.appTop.hom)
  map_id _ := by ext a : 2; rfl
  map_comp _ _ := by ext a : 2; rfl
def incl : FH.{u} ⟶ FG.{u} where
  app _ := GrpCat.ofHom diag.subtype
  naturality _ _ _ := rfl
abbrev elt {R : CommRingCat.{u}} (x : R) : Γ(Spec R,⊤) := (Scheme.ΓSpecIso R).inv x
lemma mapElt {R A : CommRingCat.{u}} (f : R ⟶ A) (x : R) : (Spec.map f).appTop (elt x) = elt (f x) := (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality f) x).symm
lemma undo {R : CommRingCat.{u}} (x : R) : (Scheme.ΓSpecIso R).hom.hom (elt x) = x := ConcreteCategory.congr_hom (Scheme.ΓSpecIso R).inv_hom_id x
lemma resRight {X : Scheme.{u}} {R A : Type u} [CommRing R] [CommRing A] (f : X ⟶ Spec (CommRingCat.of A)) (g : R →+* A) (x : R) : res (f ≫ Spec.map (CommRingCat.ofHom g)) x = res f (g x) := congrArg f.appTop (mapElt (CommRingCat.ofHom g) x)
def gNat : yoneda.obj G.{u} ⟶ FG ⋙ forget _ where
  app T := ↾fun m => bval (twoT T).out (res (R:=B.{u}) m.left)
  naturality {T U} f := by
    ext m; apply extAff
    · change 1-f.unop.left.appTop (res m.left (inc DualNumber.eps)) = f.unop.left.appTop (1-_); rw [map_sub,map_one]; rfl
    · rfl
def hNat : yoneda.obj H.{u} ⟶ FH ⋙ forget _ where
  app T := ↾fun m => dval (twoT T).out (res (R:=D.{u}) m.left)
  naturality {T U} f := by
    ext m; apply Subtype.ext; apply extAff
    · change 1-f.unop.left.appTop (res m.left DualNumber.eps) = f.unop.left.appTop (1-_); rw [map_sub,map_one]
    · exact (map_zero _).symm
set_option maxHeartbeats 1200000 in
instance : IsIso gNat.{u} := by
  haveI (T : C.{u}ᵒᵖ) : IsIso (gNat.app T) := by
    apply (isIso_iff_bijective _).mpr
    have a := bbij (R:=Rt T) (twoT T).out (res (R:=K.{u}) T.unop.hom)
    have b := homBij T.unop (R:=B.{u}) (inc.comp dmap)
    exact a.comp b
  exact NatIso.isIso_of_isIso_app _
instance : IsIso hNat.{u} := by
  haveI (T : C.{u}ᵒᵖ) : IsIso (hNat.app T) := by
    apply (isIso_iff_bijective _).mpr
    have a := dbij (R:=Rt T) (twoT T).out (res (R:=K.{u}) T.unop.hom)
    have b := homBij T.unop (R:=D.{u}) dmap
    exact a.comp b
  exact NatIso.isIso_of_isIso_app _
lemma compat : yoneda.map i.{u} ≫ gNat = hNat ≫ Functor.whiskerRight incl (forget _) := by
  apply NatTrans.ext; funext T; ext m; apply extAff
  · have he := resRight (R:=B.{u}) (A:=D.{u}) m.left proj (inc DualNumber.eps)
    exact congrArg (fun x : Rt T => 1-x) he
  · have he := resRight (R:=B.{u}) (A:=D.{u}) m.left proj DualNumber.eps
    exact he.trans ((res (R:=D.{u}) m.left).map_zero)
abbrev FA := FG.{u} ⋙ forget _
abbrev pre := OMA.S_mo_120967.pointwiseNormalClosure incl.{u}
abbrev hull := pre.{u}.sheafify (Scheme.fppfTopology.over S)
lemma memPre (T : C.{u}ᵒᵖ) (a : Aff (Rt T)) : a ∈ pre.obj T ↔ a ∈ Subgroup.normalClosure (diag (R:=Rt T) : Set (Aff (Rt T))) := by
  change _ ∈ Subgroup.normalClosure (Set.range (fun x : diag (R:=Rt T) => x.val)) ↔ _
  rw [show Set.range (fun x : diag (R:=Rt T) => x.val) = (diag (R:=Rt T) : Set (Aff (Rt T))) from Subtype.range_coe]
inductive Quadratic (R : Type u) [CommRing R] : R → Prop
  | zero : Quadratic R 0
  | ins (t x y : R) (h : Quadratic R t) (hx : x*x=0) (hy : y*y=0) : Quadratic R (t+x*y)
lemma qadd {t u : R} (ht : Quadratic R t) (hu : Quadratic R u) : Quadratic R (t+u) := by
  induction hu with
  | zero => simpa using ht
  | ins u x y _ hx hy ih => simpa [add_assoc] using Quadratic.ins (t+u) x y ih hx hy
lemma qmul (c : R) {u : R} (hu : Quadratic R u) : Quadratic R (c*u) := by
  induction hu with
  | zero => simpa using (Quadratic.zero : Quadratic R 0)
  | ins u x y _ hx hy ih => simpa only [mul_add,mul_assoc] using Quadratic.ins (c*u) (c*x) y ih (by linear_combination c^2*hx) hy
lemma qprod (x y : R) (hx : x*x=0) (hy : y*y=0) : Quadratic R (x*y) := by simpa using Quadratic.ins 0 x y .zero hx hy
lemma qmap {A : Type u} [CommRing A] (f : R →+* A) {t : R} (ht : Quadratic R t) : Quadratic A (f t) := by
  induction ht with
  | zero => simpa using (Quadratic.zero : Quadratic A 0)
  | ins t x y _ hx hy ih => simpa only [map_add,map_mul] using Quadratic.ins (f t) (f x) (f y) ih (by rw [←map_mul,hx,map_zero]) (by rw [←map_mul,hy,map_zero])
def tr (a : R) (ha : a*a=0) : Aff R := ⟨1,a,by simp,ha⟩
section
variable [Fact ((2:R)=0)]
def qb : Subgroup (Aff R) where
  carrier := {x | Quadratic R x.b}
  one_mem' := Quadratic.zero
  mul_mem' {a b} ha hb := qadd (qmul a.s hb) ha
  inv_mem' {a} ha := by change Quadratic R (-(a.s*a.b)); simpa using qmul (-a.s) ha
instance : (qb (R:=R)).Normal where
  conj_mem n hn g := by
    change Quadratic R (g.s*n.s* -(g.s*g.b)+(g.s*n.b+g.b))
    have h := qadd (qmul g.s (show Quadratic R n.b from hn)) (qprod (1-n.s) g.b (by linear_combination n.hs + (1-n.s)*(Fact.out : (2:R)=0)) g.hb)
    convert h using 1; linear_combination -n.s*g.b*g.hs
lemma hullBound : Subgroup.normalClosure (diag (R:=R) : Set (Aff R)) ≤ qb := by
  apply Subgroup.normalClosure_le_normal; intro x hx; change Quadratic R x.b; rw [show x.b=0 from hx]; exact .zero
lemma hullProd (x y : R) (hx : x*x=0) (hy : y*y=0) : tr (x*y) (by linear_combination y^2*hx) ∈ Subgroup.normalClosure (diag (R:=R) : Set (Aff R)) := by
  let n : Aff R := ⟨1-x,0,by linear_combination hx - x*(Fact.out : (2:R)=0),by simp⟩
  let g : Aff R := ⟨1,y,by simp,hy⟩
  let H := Subgroup.normalClosure (diag (R:=R) : Set (Aff R))
  have hn : n ∈ H := Subgroup.subset_normalClosure (show n ∈ diag from rfl)
  have h := H.mul_mem (Subgroup.Normal.conj_mem (inferInstance : H.Normal) n hn g) hn
  convert h using 1; apply extAff
  · change 1=1*(1-x)*1*(1-x); linear_combination -hx + x*(Fact.out : (2:R)=0)
  · change x*y=1*(1-x)*1*0+(1*(1-x)* -(1*y)+(1*0+y)); ring
end
def ExactMul (e : R) : Prop := ∀ a, e*a=0 → ∃ b, a=e*b
lemma exact_flat' {S : Type u} [CommRing S] [Algebra R S] [Module.Flat R S] (t : R) (ht : ExactMul t) : ExactMul (algebraMap R S t) := by
  intro s hs
  obtain ⟨k,c,y,h₁,h₂⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := fun _ : Unit => t) (x := fun _ => s) (by simpa [Algebra.smul_def] using hs)
  choose d hd using fun j => ht (c () j) (by simpa using h₂ j)
  refine ⟨∑ j, algebraMap R S (d j)*y j,(h₁ ()).trans ?_⟩
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj; rw [hd j,Algebra.smul_def,map_mul,mul_assoc]
lemma exact_flat {S : Type u} [CommRing S] (f : R →+* S) (hf : f.Flat) (t : R) (ht : ExactMul t) : ExactMul (f t) := by
  letI := f.toAlgebra; letI : Module.Flat R S := hf; exact exact_flat' t ht
lemma exact_eps : ExactMul (DualNumber.eps : DualNumber R) := by
  intro a ha; have h := congrArg TrivSqZeroExt.snd ha
  simp only [DualNumber.snd_mul,DualNumber.fst_eps,DualNumber.snd_eps,zero_mul,one_mul,zero_add,TrivSqZeroExt.snd_zero] at h
  refine ⟨TrivSqZeroExt.inl a.snd, TrivSqZeroExt.ext ?_ ?_⟩ <;> simp [h]
lemma removeProduct (h2 : (2:R)=0) (t x y : R) (hx : x*x=0) (hy : y*y=0) (h : ExactMul (t+x*y)) : ExactMul t := by
  have step (a : R) (ha : t*a=0) : ∃ c b, t*c=0 ∧ a=y*c+t*b := by
    obtain ⟨c,hc⟩ := h (x*a) (by linear_combination x*ha+y*a*hx)
    obtain ⟨b,hb⟩ := h (a-y*c) (by linear_combination ha+y*hc)
    refine ⟨c-x*b,b,?_,?_⟩
    · linear_combination -hc+x*hb+y*b*hx
    · linear_combination hb+x*y*b*h2
  intro a ha; obtain ⟨c,b,hc,hab⟩ := step a ha; obtain ⟨d,e,_,hce⟩ := step c hc
  exact ⟨y*e+b,by linear_combination hab+y*hce+d*hy⟩
lemma noQuadratic [Nontrivial R] (h2 : (2:R)=0) {t : R} (hq : Quadratic R t) : ¬ExactMul t := by
  induction hq with
  | zero => intro he; obtain ⟨b,hb⟩ := he 1 (by simp); simp at hb
  | ins t x y _ hx hy ih => exact fun h => ih (removeProduct h2 t x y hx hy h)
lemma obs [Nontrivial R] (f : D.{u} →+* R) (hf : f.Flat) : ¬ Quadratic R (f DualNumber.eps) := by
  have h : (2:K.{u})=0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have h2 := congrArg (f.comp dmap) h
  intro hq
  exact noQuadratic (by simpa only [map_ofNat,map_zero] using h2) hq (exact_flat f hf _ exact_eps)
lemma flat_point {D : CommRingCat.{u}} [Nontrivial D] (S : Sieve (Spec D)) (hs : S ∈ Scheme.fppfTopology _) : ∃ (A : CommRingCat.{u}) (_ : Nontrivial A) (φ : D ⟶ A), φ.hom.Flat ∧ S (Spec.map φ) := by
  have le : Scheme.fppfTopology.{u} ≤ Scheme.grothendieckTopology (@Flat) := Precoverage.toGrothendieck_mono (Scheme.precoverage_mono (P:=@Flat ⊓ @LocallyOfFinitePresentation) (Q:=@Flat) inf_le_left)
  obtain ⟨c,hc⟩ := Scheme.exists_cover_of_mem_grothendieckTopology (P:=@Flat) (le _ hs)
  let x : PrimeSpectrum D := Classical.ofNonempty
  obtain ⟨t,y,hy⟩ := ((Scheme.presieve₀_mem_precoverage_iff c.toPreZeroHypercover).mp c.mem₀).1 x
  have hflat : Flat (c.f t) := c.map_prop t
  obtain ⟨A,j,hj,z,hz⟩ := Scheme.exists_Spec_apply_eq y
  let φ := Spec.preimage (j ≫ c.f t)
  have he : Spec.map φ = j ≫ c.f t := by simp [φ]
  have hflat' : Flat (Spec.map φ) := he ▸ inferInstance
  have h₁ := S.downward_closed (hc _ _ (Presieve.ofArrows.mk t)) j
  have hn : Nontrivial A := by by_contra! h; haveI : Subsingleton A := h; exact (show PrimeSpectrum A from z).isPrime.ne_top (Subsingleton.elim ..)
  exact ⟨A,hn,φ,(HasRingHomProperty.Spec_iff (P:=@Flat)).mp hflat',he ▸ h₁⟩
lemma sqelt {R : CommRingCat.{u}} {x : R} (h : x*x=0) : elt x * elt x=0 := by change (Scheme.ΓSpecIso R).inv x * _ = _; rw [←map_mul,h,map_zero]
abbrev epsD : D.{u} := DualNumber.eps
abbrev xp : B.{u} := inc epsD
abbrev yp : B.{u} := DualNumber.eps
lemma xx : xp.{u}*xp.{u}=0 := by change inc.{u} epsD * inc.{u} epsD = 0; rw [←map_mul,DualNumber.eps_mul_eps,map_zero]
abbrev xPt : FA.obj (op H.{u}) := tr (elt (R:=CommRingCat.of D) epsD) (sqelt DualNumber.eps_mul_eps)
lemma excluded : xPt.{u} ∉ hull.obj (op H) := by
  intro hx
  let V := pre.sieveOfSection xPt.{u}
  obtain ⟨A,hA,φ,hφ,hv⟩ := flat_point (D:=CommRingCat.of D) (Sieve.overEquiv _ V) hx
  have hw := (Sieve.overEquiv_iff V _).mp hv
  let T := Over.mk (Spec.map φ ≫ H.hom)
  let l : T ⟶ H := Over.homMk (Spec.map φ) rfl
  letI : Fact ((2 : Rt (op T))=0) := twoT (op T)
  have hb : Quadratic (Rt (op T)) (FA.map l.op xPt : Aff _).b := hullBound (R:=Rt (op T)) ((memPre (op T) (FA.map l.op xPt)).mp hw)
  change Quadratic _ ((Spec.map φ).appTop (elt (R:=CommRingCat.of D) epsD)) at hb
  rw [mapElt] at hb
  exact obs (R:=A) φ.hom hφ (undo (φ epsD) ▸ qmap (Scheme.ΓSpecIso A).hom.hom hb)
lemma mapSecInj {R A : CommRingCat.{u}} (f : R ⟶ A) (h : Function.Injective f) : Function.Injective (Spec.map f).appTop := by
  let e := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  let d := (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv
  intro x y hxy; obtain ⟨a,rfl⟩ := e.surjective x; obtain ⟨b,rfl⟩ := e.surjective y
  exact congrArg e (h (d.injective ((mapElt f a).symm.trans (hxy.trans (mapElt f b)))))
def dn (r s : R) : DualNumber R := ⟨r,s⟩
@[simp] lemma fst_dn (r s : R) : (dn r s).fst = r := rfl
@[simp] lemma snd_dn (r s : R) : (dn r s).snd = s := rfl
def soc : DualNumber R →+* DualNumber (DualNumber R) where
  toFun t := dn (dn t.fst 0) (dn 0 t.snd)
  map_one' := rfl
  map_zero' := rfl
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [DualNumber.snd_mul]
def shear : DualNumber (DualNumber R) →+* DualNumber (DualNumber R) where
  toFun t := dn (dn t.fst.fst 0) (dn t.fst.snd t.snd.fst)
  map_one' := rfl
  map_zero' := rfl
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [DualNumber.snd_mul]
def origin : DualNumber (DualNumber R) →+* DualNumber (DualNumber R) where
  toFun t := dn (dn t.fst.fst 0) 0
  map_one' := rfl
  map_zero' := rfl
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [DualNumber.snd_mul]
lemma soc_inj : Function.Injective (soc (R:=R)) := fun _ _ h => TrivSqZeroExt.ext (congrArg (fun t : DualNumber (DualNumber R) => t.fst.fst) h) (congrArg (fun t : DualNumber (DualNumber R) => t.snd.snd) h)
lemma soc_lift {A : Type u} [CommRing A] (f : A →+* DualNumber (DualNumber R)) (hf : shear.comp f = origin.comp f) : ∃ g : A →+* DualNumber R, soc.comp g = f := by
  let a (x : A) := dn (f x).fst.fst (f x).snd.snd
  have h (x : A) : soc (a x) = f x := by
    have h₁ := congrArg (fun t : DualNumber (DualNumber R) => t.snd.fst) (DFunLike.congr_fun hf x)
    have h₂ := congrArg (fun t : DualNumber (DualNumber R) => t.snd.snd) (DFunLike.congr_fun hf x)
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
    exacts [rfl,h₁.symm,h₂.symm,rfl]
  exact ⟨{toFun := a, map_one' := soc_inj (by rw [h,map_one,map_one]), map_zero' := soc_inj (by rw [h,map_zero,map_zero]), map_mul' := fun x y => soc_inj (by rw [h,map_mul,map_mul,h,h]), map_add' := fun x y => soc_inj (by rw [h,map_add,map_add,h,h])},RingHom.ext h⟩
lemma descend {B D : CommRingCat.{u}} (s o : B ⟶ B) (j : D ⟶ B) (h : ∀ {R : CommRingCat.{u}} (f : R ⟶ B), f ≫ s = f ≫ o → ∃ g : R ⟶ D, g ≫ j = f) [Subsingleton (PrimeSpectrum B)] [Nontrivial B] {Y : Scheme.{u}} (f : Spec B ⟶ Y) (hf : Spec.map s ≫ f = Spec.map o ≫ f) : ∃ g : Spec D ⟶ Y, Spec.map j ≫ g = f := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (PrimeSpectrum B))
  obtain ⟨A,i,hi,z,hz⟩ := Scheme.exists_Spec_apply_eq (f x)
  have hr : Set.range f ⊆ Set.range i := by rintro _ ⟨t,rfl⟩; exact ⟨z,hz.trans (congrArg f (Subsingleton.elim x t))⟩
  let F := IsOpenImmersion.lift i f hr
  have eqF : F ≫ i = f := IsOpenImmersion.lift_fac i f hr
  have he : Spec.map s ≫ F = Spec.map o ≫ F := by rw [← cancel_mono i,Category.assoc,Category.assoc,eqF]; exact hf
  let φ := Spec.preimage F
  have hφ : Spec.map φ = F := by simp [φ]
  have eqφ : φ ≫ s = φ ≫ o := by simpa [φ] using congrArg Spec.preimage he
  obtain ⟨ψ,hψ⟩ := h φ eqφ
  exact ⟨Spec.map ψ ≫ i,by rw [←Category.assoc,←Spec.map_comp,hψ,hφ,eqF]⟩
lemma force {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type v} (N : Subfunctor F) (hr : N.toFunctor.IsRepresentable) {A B : C} (l : B ⟶ A) (s o : B ⟶ B) (w : s ≫ l = o ≫ l) (desc : ∀ {X : C} (f : B ⟶ X), s ≫ f = o ≫ f → ∃ g : A ⟶ X, l ≫ g = f) (x : F.obj (op A)) (inj : Function.Injective (F.map l.op)) (hx : F.map l.op x ∈ N.obj (op B)) : x ∈ N.obj (op A) := by
  let e := N.toFunctor.representableBy
  let a : N.toFunctor.obj (op B) := ⟨_,hx⟩
  let f := e.homEquiv.symm a
  have hf : e.homEquiv f = a := e.homEquiv.apply_symm_apply _
  have hso : F.map s.op (F.map l.op x) = F.map o.op (F.map l.op x) := by simp only [←Functor.map_comp_apply,←op_comp,w]
  obtain ⟨g,hg⟩ := desc f (e.homEquiv.injective (by rw [e.homEquiv_comp,e.homEquiv_comp,hf]; exact Subtype.ext hso))
  let b := e.homEquiv g
  have he : N.toFunctor.map l.op b = a := by rw [← e.homEquiv_comp,hg,hf]
  exact (show b.val=x from inj (congrArg Subtype.val he)) ▸ b.prop
lemma notRep (hr : hull.{u}.toFunctor.IsRepresentable) : False := by
  let p : CommRingCat.of D.{u} ⟶ CommRingCat.of B.{u} := CommRingCat.ofHom soc
  let s : CommRingCat.of B.{u} ⟶ CommRingCat.of B.{u} := CommRingCat.ofHom shear
  let o : CommRingCat.of B.{u} ⟶ CommRingCat.of B.{u} := CommRingCat.ofHom origin
  let l : G ⟶ H := overMk (Spec.map p)
  let m : G ⟶ G := overMk (Spec.map s)
  let n : G ⟶ G := overMk (Spec.map o)
  apply excluded.{u}
  apply force hull hr l m n _ _ xPt
  · intro a b hab; apply extAff
    · apply mapSecInj p soc_inj; exact congrArg Aff.s hab
    · apply mapSecInj p soc_inj; exact congrArg Aff.b hab
  · apply pre.le_sheafify _ _
    apply (memPre _ _).mpr
    let e := (Scheme.ΓSpecIso (CommRingCat.of B.{u})).inv
    letI : Fact ((2 : Rt (op G.{u}))=0) := twoT (op G)
    have h := hullProd (R:=Rt (op G.{u})) (e xp) (e yp) (sqelt xx) (sqelt DualNumber.eps_mul_eps)
    suffices eq : FA.map l.op xPt = tr (e xp * e yp) (by linear_combination (e yp)^2*(sqelt (R:=CommRingCat.of B.{u}) xx)) by rwa [eq]
    apply extAff
    · exact map_one _
    · change (Spec.map p).appTop (elt (R:=CommRingCat.of D) epsD) = e xp * e yp
      rw [mapElt,←map_mul]; apply congrArg e
      change dn (dn 0 0) (dn 0 1) = (TrivSqZeroExt.inl epsD : B.{u}) * DualNumber.eps
      apply TrivSqZeroExt.ext <;> simp [DualNumber.snd_mul] <;> rfl
  · apply Over.OverMorphism.ext; change Spec.map s ≫ Spec.map p = Spec.map o ≫ Spec.map p
    rw [←Spec.map_comp,←Spec.map_comp]; rfl
  · intro X f hf
    obtain ⟨g,hg⟩ := descend s o p (fun φ h => by obtain ⟨ψ,hψ⟩ := soc_lift φ.hom (congrArg CommRingCat.Hom.hom h); exact ⟨CommRingCat.ofHom ψ,CommRingCat.hom_ext hψ⟩) f.left (congrArg Over.Hom.left hf)
    exact ⟨overMk g,Over.OverMorphism.ext hg⟩
end
end Hull

open Hull in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_120967.main) := by
  intro h
  exact notRep (h K G H i hfin hconn hclosed FG FH (asIso gNat) (asIso hNat) incl compat)