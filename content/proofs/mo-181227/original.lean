import OMAStatements.S_mo_181227

/-
Crux: for every profinite group G, let R be the intersection of all open
normal subgroups U of G for which G/U is a 3-group. Then for every
homomorphism f : R → Multiplicative (ZMod 3) whose underlying function
is locally constant, and every x : R, f x = 1.

The counterexample takes R in the free profinite group on two generators.
The joint quotient by R and an independent dihedral quotient retains a
cyclic subgroup of order three in the kernel of the map to G/R.
-/

open CategoryTheory
open OMA.S_mo_181227

namespace OMA.MO181227

universe u

private theorem pGroup_prod {A B : Type*} [Group A] [Group B]
    (hA : IsPGroup 3 A) (hB : IsPGroup 3 B) : IsPGroup 3 (A × B) := by
  intro x
  obtain ⟨a, ha⟩ := hA x.1
  obtain ⟨b, hb⟩ := hB x.2
  refine ⟨a + b, Prod.ext ?_ ?_⟩
  · change x.1 ^ 3 ^ (a + b) = 1
    rw [pow_add, pow_mul, ha, one_pow]
  · change x.2 ^ 3 ^ (a + b) = 1
    rw [add_comm a b, pow_add, pow_mul, hb, one_pow]

private theorem pGroup_quotient_of_ker {G A : Type*} [Group G] [Group A]
    (f : G →* A) (hA : IsPGroup 3 A) :
    IsPGroup 3 (G ⧸ f.ker) :=
  (hA.to_subgroup f.range).of_equiv (QuotientGroup.quotientKerEquivRange f).symm

private abbrev PKernel (G : ProfiniteGrp) :=
  {U : OpenNormalSubgroup G // IsPGroup 3 (G ⧸ U.toSubgroup)}

private def residual (G : ProfiniteGrp) : Subgroup G :=
  ⨅ U : PKernel G, U.val.toSubgroup

private instance (G : ProfiniteGrp) : (residual G).Normal :=
  Subgroup.normal_iInf_normal fun U => inferInstanceAs U.val.toSubgroup.Normal

private theorem residual_le (G : ProfiniteGrp) (U : PKernel G) :
    residual G ≤ U.val.toSubgroup :=
  iInf_le _ U

private theorem residual_closed (G : ProfiniteGrp) : IsClosed (residual G : Set G) := by
  simpa only [residual, Subgroup.coe_iInf] using
    (isClosed_iInter fun U : PKernel G =>
      U.val.toSubgroup.isClosed_of_isOpen U.val.isOpen')

private def topPKernel (G : ProfiniteGrp) : PKernel G :=
  ⟨{ toSubgroup := ⊤, isOpen' := isOpen_univ }, by
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (⊤ : Subgroup G) x
    exact ⟨0, by
      rw [pow_zero, pow_one]
      exact (QuotientGroup.eq_one_iff y).mpr trivial⟩⟩

private theorem pKernel_below (G : ProfiniteGrp) {W : Set G} (hW : IsOpen W)
    (hRW : (residual G : Set G) ⊆ W) :
    ∃ U : PKernel G, (U.val.toSubgroup : Set G) ⊆ W := by
  classical
  letI : Nonempty (PKernel G) := ⟨topPKernel G⟩
  let S : PKernel G → Set G := fun U => U.val.toSubgroup
  have hS : Directed (· ⊇ ·) S := by
    intro U V
    let f := (QuotientGroup.mk' U.val.toSubgroup).prod (QuotientGroup.mk' V.val.toSubgroup)
    have hf : f.ker = U.val.toSubgroup ⊓ V.val.toSubgroup := by
      simp [f, MonoidHom.ker_prod, QuotientGroup.ker_mk']
    let X : OpenNormalSubgroup G :=
      { toSubgroup := f.ker
        isOpen' := by rw [hf]; exact U.val.isOpen'.inter V.val.isOpen' }
    let Z : PKernel G := ⟨X, pGroup_quotient_of_ker f (pGroup_prod U.property V.property)⟩
    exact ⟨Z, fun x hx => (show x ∈ f.ker from hx) |> fun h => (hf ▸ h).1,
      fun x hx => (show x ∈ f.ker from hx) |> fun h => (hf ▸ h).2⟩
  have hinters : Wᶜ ∩ ⋂ U, S U = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hx.1 (hRW (Subgroup.mem_iInf.mpr (Set.mem_iInter.mp hx.2)))
  obtain ⟨U, hU⟩ := hW.isClosed_compl.isCompact.elim_directed_family_closed S
    (fun U => U.val.toSubgroup.isClosed_of_isOpen U.val.isOpen') hinters hS
  refine ⟨U, fun x hx => ?_⟩
  by_contra h
  have hx' : x ∈ Wᶜ ∩ S U := ⟨h, hx⟩
  rw [hU] at hx'
  exact hx'

private theorem residual_quotient_pGroup (G : ProfiniteGrp)
    (V : Subgroup G) [V.Normal] (hV : IsOpen (V : Set G)) (hRV : residual G ≤ V) :
    IsPGroup 3 (G ⧸ V) := by
  obtain ⟨U, hU⟩ := pKernel_below G hV hRV
  exact U.property.of_surjective (QuotientGroup.map _ _ (MonoidHom.id G) hU)
    (by
      intro y
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective V y
      exact ⟨QuotientGroup.mk' U.val.toSubgroup x, rfl⟩)

private theorem cyclic_three_pow (x : Multiplicative (ZMod 3)) : x ^ 3 = 1 := by
  change (3 : ℕ) • x.toAdd = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private theorem residual_no_hom (G : ProfiniteGrp)
    (f : residual G →* Multiplicative (ZMod 3)) (hf : IsLocallyConstant f) :
    ∀ x, f x = 1 := by
  classical
  let H := residual G
  let K : Subgroup G := f.ker.map H.subtype
  have hk : K ≤ H := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  have hfo : IsOpen (f.ker : Set H) := hf.isOpen_fiber 1
  obtain ⟨W, hW, hWeq⟩ := isOpen_induced_iff.mp hfo
  have hW1 : (1 : G) ∈ W := by
    have hx : (1 : H) ∈ (f.ker : Set H) := f.ker.one_mem
    rwa [← hWeq] at hx
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW hW1
  let D : Subgroup G := K ⊔ U.toSubgroup
  have hd : D ⊓ H ≤ K := by
    intro x hx
    obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup_of_normal_right.mp hx.1
    have hzH : z ∈ H := by
      have heq : z = y⁻¹ * x := by rw [← hyz, inv_mul_cancel_left]
      rw [heq]
      exact H.mul_mem (H.inv_mem (hk hy)) hx.2
    have hzK : z ∈ K := by
      refine ⟨⟨z, hzH⟩, ?_, rfl⟩
      rw [← hWeq]
      exact hU hz
    rw [← hyz]
    exact K.mul_mem hy hzK
  let V := D.normalCore
  have hUV : U.toSubgroup ≤ V := Subgroup.normal_le_normalCore.mpr le_sup_right
  have hVo : IsOpen (V : Set G) :=
    V.isOpen_of_mem_nhds (Filter.mem_of_superset (U.isOpen'.mem_nhds U.toSubgroup.one_mem) hUV)
  have hpow : ∀ x ∈ H, x ^ 3 ∈ V := by
    intro x hx
    rw [show V = D.normalCore from rfl, Subgroup.normalCore_eq_iInf_comap_conj]
    apply Subgroup.mem_iInf.mpr
    intro g
    change (MulAut.conj g) (x ^ 3) ∈ D
    rw [map_pow]
    apply (show K ≤ D from le_sup_left)
    have hm : (MulAut.conj g) x ∈ H :=
      (inferInstance : H.Normal).conj_mem x hx g
    refine ⟨⟨(MulAut.conj g) x, hm⟩ ^ 3, ?_, rfl⟩
    exact (map_pow f _ _).trans (cyclic_three_pow _)
  have hHVo : IsOpen ((H ⊔ V : Subgroup G) : Set G) :=
    (H ⊔ V).isOpen_of_mem_nhds (Filter.mem_of_superset (hVo.mem_nhds V.one_mem) (show V ≤ H ⊔ V from le_sup_right))
  have hpHV := residual_quotient_pGroup G (H ⊔ V) hHVo le_sup_left
  have hpV : IsPGroup 3 (G ⧸ V) := by
    intro a
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective V a
    obtain ⟨k, hk⟩ := hpHV (QuotientGroup.mk' (H ⊔ V) x)
    have hx : x ^ 3 ^ k ∈ H ⊔ V := by
      rw [← map_pow] at hk
      exact (QuotientGroup.eq_one_iff _).mp hk
    obtain ⟨h, hh, v, hv, he⟩ := Subgroup.mem_sup_of_normal_right.mp hx
    refine ⟨k + 1, ?_⟩
    have hv' : QuotientGroup.mk' V v = 1 := (QuotientGroup.eq_one_iff v).mpr hv
    rw [pow_succ, pow_mul, ← map_pow, ← he, map_mul, hv', mul_one, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (hpow h hh)
  have hHV : H ≤ V := residual_le G ⟨{ toSubgroup := V, isOpen' := hVo }, hpV⟩
  intro x
  have hx := hd ⟨D.normalCore_le (hHV x.property), x.property⟩
  obtain ⟨y, hy, he⟩ := hx
  exact (congrArg f (Subtype.ext he)).symm.trans hy

private abbrev FreeAbstract :=
  GrpCat.of (FreeGroup (ULift.{u} (Fin 2)))

private abbrev FreeCompact : ProfiniteGrp.{u} :=
  ProfiniteGrp.ProfiniteCompletion.completion (FreeAbstract.{u})

private def freeBasis (i : Fin 2) : FreeCompact.{u} :=
  ProfiniteGrp.ProfiniteCompletion.etaFn FreeAbstract (FreeGroup.of (ULift.up i))

private theorem freeBasis_lift (K : ProfiniteGrp.{u}) (f : Fin 2 → K) :
    ∃! lift : FreeCompact.{u} →ₜ* K, ∀ i, lift (freeBasis i) = f i := by
  let e := ProfiniteGrp.ProfiniteCompletion.homEquiv FreeAbstract K
  let f' : FreeAbstract ⟶ GrpCat.of K :=
    GrpCat.ofHom (FreeGroup.lift fun i : ULift.{u} (Fin 2) => f i.down)
  let h := e.symm f'
  have heval (g : FreeCompact ⟶ K) (i : Fin 2) :
      (e g) (FreeGroup.of (ULift.up i)) = g.hom (freeBasis i) := rfl
  have hh (i : Fin 2) : h.hom (freeBasis i) = f i := by
    rw [← heval, show e h = f' from e.apply_symm_apply f']
    exact FreeGroup.lift_apply_of
  refine ⟨h.hom, hh, ?_⟩
  intro g hg
  let g' : FreeCompact ⟶ K := ConcreteCategory.ofHom g
  suffices g' = h by exact congrArg ProfiniteGrp.Hom.hom this
  apply e.injective
  rw [show e h = f' from e.apply_symm_apply f']
  ext x
  exact FreeGroup.lift_unique (e g').hom (fun ⟨i⟩ => (heval g' i).trans (hg i))

private theorem freeCompact_free : IsFiniteRankFreeProfinite FreeCompact.{u} :=
  ⟨2, freeBasis, freeBasis_lift⟩

private abbrev finiteProfinite (G : Type) [Group G] [Finite G] : ProfiniteGrp.{u} :=
  ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (ULift.{u} G))

private instance finiteProfinite_discrete (G : Type) [Group G] [Finite G] :
    DiscreteTopology (finiteProfinite.{u} G) := ⟨rfl⟩

private theorem free_finite_map (G : Type) [Group G] [Finite G] (a : Fin 2 → G) :
    ∃ s : FreeCompact.{u} →* G, IsLocallyConstant s ∧ ∀ i, s (freeBasis i) = a i := by
  obtain ⟨f, hf, _⟩ := freeBasis_lift (finiteProfinite.{u} G)
    (fun i => ULift.up (a i))
  let down : finiteProfinite.{u} G →* G := { toFun := ULift.down, map_one' := rfl, map_mul' := fun _ _ => rfl }
  exact ⟨down.comp f.toMonoidHom, ((IsLocallyConstant.iff_continuous _).2 f.continuous).comp down,
    fun i => congrArg ULift.down (hf i)⟩

private abbrev C (n : ℕ) := Multiplicative (ZMod n)

private theorem cyclic_gen {n : ℕ} [NeZero n] (x : C n) :
    Multiplicative.ofAdd (1 : ZMod n) ^ x.toAdd.val = x := by
  apply Multiplicative.toAdd.injective
  change x.toAdd.val • (1 : ZMod n) = x.toAdd
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

private theorem cyclic_pGroup (k : ℕ) : IsPGroup 3 (C (3 ^ k)) := by
  intro x
  refine ⟨k, ?_⟩
  change (3 ^ k : ℕ) • x.toAdd = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private theorem residual_infinite : Infinite (FreeCompact.{u} ⧸ residual FreeCompact.{u}) := by
  classical
  by_contra h
  letI : Finite (FreeCompact.{u} ⧸ residual FreeCompact.{u}) := not_infinite_iff_finite.mp h
  let k := Nat.card (FreeCompact.{u} ⧸ residual FreeCompact.{u})
  obtain ⟨f, hf, hgens⟩ := free_finite_map.{u} (C (3 ^ k)) (fun _ => Multiplicative.ofAdd 1)
  have hs : Function.Surjective f := by
    intro x
    refine ⟨freeBasis 0 ^ x.toAdd.val, ?_⟩
    rw [map_pow, hgens, cyclic_gen]
  let U : PKernel FreeCompact.{u} :=
    ⟨{ toSubgroup := f.ker, isOpen' := hf.isOpen_fiber 1 },
      pGroup_quotient_of_ker f (cyclic_pGroup k)⟩
  let q := QuotientGroup.lift (residual FreeCompact.{u}) f (residual_le _ U)
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨g, rfl⟩ := hs x
    exact ⟨QuotientGroup.mk' _ g, rfl⟩
  have hc : 3 ^ k ≤ k := by
    have hc := Nat.card_le_card_of_surjective q hq
    simpa [k, C, Nat.card_eq_fintype_card] using hc
  exact (Nat.lt_pow_self (by decide : 1 < 3) : k < 3 ^ k).not_ge hc

private theorem residual_cohom (G : ProfiniteGrp.{u}) :
    ∃ m : ℕ, 0 < m ∧
      ∃ (action : residual G →* Multiplicative (AddAut (Fin m → ZMod 3)))
        (hAction : ∀ a, IsLocallyConstant (fun g => (action g).toAdd a)),
        Finite (FirstCohomology action hAction) := by
  let action : residual G →* Multiplicative (AddAut (Fin 1 → ZMod 3)) := 1
  have hAction (a : Fin 1 → ZMod 3) : IsLocallyConstant (fun g => (action g).toAdd a) :=
    IsLocallyConstant.const a
  refine ⟨1, by decide, action, hAction, ?_⟩
  have hc (c : Cocycles action) : c = 0 := by
    let f : residual G →* C 3 := MonoidHom.mk'
      (fun g => Multiplicative.ofAdd (c.val g 0)) (by
        intro x y
        exact congrFun (c.property.2 x y) 0)
    have hf : IsLocallyConstant f := c.property.1.comp (fun a => Multiplicative.ofAdd (a 0))
    apply Subtype.ext
    funext g i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact congrArg Multiplicative.toAdd (residual_no_hom G f hf g)
  letI : Subsingleton (Cocycles action) := ⟨fun a b => (hc a).trans (hc b).symm⟩
  exact Finite.of_surjective _ (QuotientAddGroup.mk'_surjective (coboundary action hAction).range)

private abbrev D3 := DihedralGroup 3

private def sign : D3 →* C 2 where
  toFun := fun d => match d with | .r _ => 1 | .sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' := by
    rintro (a | a) (b | b)
    · rw [DihedralGroup.r_mul_r]
      rfl
    · rw [DihedralGroup.r_mul_sr]
      rfl
    · rw [DihedralGroup.sr_mul_r]
      rfl
    · rw [DihedralGroup.sr_mul_sr]
      change (0 : ZMod 2) = 1 + 1
      decide

private def rotation (d : D3) : C 3 :=
  match d with | .r i => Multiplicative.ofAdd i | .sr _ => 1

private theorem rotation_spec {d : D3} (h : sign d = 1) :
    DihedralGroup.r (rotation d).toAdd = d := by
  cases d with
  | r => rfl
  | sr => exact False.elim ((by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) h)

private theorem dihedral_generates (s : FreeCompact.{u} →* D3)
    (hs : ∀ i : Fin 2, s (freeBasis i) = DihedralGroup.sr (i.val : ZMod 3)) :
    Function.Surjective s := by
  let a := freeBasis.{u} 0
  let b := freeBasis.{u} 1
  have ha : s a = DihedralGroup.sr 0 := hs 0
  have hb : s b = DihedralGroup.sr 1 := hs 1
  have hab : s (a * b) = DihedralGroup.r 1 := by
    rw [map_mul, ha, hb, DihedralGroup.sr_mul_sr, sub_zero]
  have hrot (i : ZMod 3) : s ((a * b) ^ i.val) = DihedralGroup.r i := by
    rw [map_pow, hab, DihedralGroup.r_pow, one_mul, ZMod.natCast_zmod_val]
  rintro (i | i)
  · exact ⟨_, hrot i⟩
  · refine ⟨a * (a * b) ^ i.val, ?_⟩
    rw [map_mul, ha, hrot, DihedralGroup.sr_mul_r, zero_add]

private theorem dihedral_no_pGroup {B : Type*} [Group B] (hB : IsPGroup 3 B)
    (f : D3 →* B) (d : D3) : f d = 1 := by
  have hr (i : ZMod 3) : f (DihedralGroup.sr i) = 1 := by
    apply (hB.powEquiv (by decide : Nat.Coprime 3 2)).injective
    change f (DihedralGroup.sr i) ^ 2 = (1 : B) ^ 2
    rw [← map_pow, pow_two, DihedralGroup.sr_mul_sr, sub_self]
    simp
  cases d with
  | sr i => exact hr i
  | r i =>
    have he : DihedralGroup.sr (0 : ZMod 3) * DihedralGroup.sr i = DihedralGroup.r i := by
      rw [DihedralGroup.sr_mul_sr, sub_zero]
    rw [← he, map_mul, hr, hr, mul_one]

private theorem residual_maps_onto (G : ProfiniteGrp) (s : G →* D3)
    (hsc : IsLocallyConstant s) (hs : Function.Surjective s) :
    Function.Surjective (s.comp (residual G).subtype) := by
  let I := (residual G).map s
  letI : I.Normal := Subgroup.Normal.map inferInstance s hs
  let q := QuotientGroup.mk' I
  let f := q.comp s
  have hfc : IsLocallyConstant f := hsc.comp q
  have hRf : residual G ≤ f.ker := by
    intro x hx
    exact (QuotientGroup.eq_one_iff (s x)).mpr ⟨x, hx, rfl⟩
  have hp := residual_quotient_pGroup G f.ker (hfc.isOpen_fiber 1) hRf
  have he := QuotientGroup.quotientKerEquivOfSurjective f ((QuotientGroup.mk'_surjective I).comp hs)
  have hp' := hp.of_equiv he
  intro d
  have hd : d ∈ I := (QuotientGroup.eq_one_iff d).mp (dihedral_no_pGroup hp' q d)
  obtain ⟨x, hx, hxd⟩ := hd
  exact ⟨⟨x, hx⟩, hxd⟩

private theorem sign_onto : Function.Surjective sign := by
  intro x
  have h : x.toAdd.val < 2 := ZMod.val_lt _
  have he := ZMod.natCast_zmod_val x.toAdd
  interval_cases hv : x.toAdd.val
  · exact ⟨DihedralGroup.r 0, congrArg Multiplicative.ofAdd he⟩
  · exact ⟨DihedralGroup.sr 0, congrArg Multiplicative.ofAdd he⟩

private def rotationHom {G : Type*} [Group G] (s : G →* D3) :
    (sign.comp s).ker →* C 3 where
  toFun := fun g => rotation (s g)
  map_one' := by
    change rotation (s 1) = 1
    rw [map_one]
    rfl
  map_mul' := by
    intro x y
    apply Multiplicative.toAdd.injective
    apply DihedralGroup.r.inj
    change DihedralGroup.r (rotation (s (x * y))).toAdd =
      DihedralGroup.r ((rotation (s x)).toAdd + (rotation (s y)).toAdd)
    rw [rotation_spec (show sign (s (x * y)) = 1 from (x * y).property),
      ← DihedralGroup.r_mul_r, rotation_spec (show sign (s x) = 1 from x.property),
      rotation_spec (show sign (s y) = 1 from y.property)]
    exact map_mul s (x : G) (y : G)

private theorem rotation_ker {G : Type*} [Group G] (s : G →* D3) :
    (rotationHom s).ker = s.ker.subgroupOf (sign.comp s).ker := by
  ext x
  change rotation (s x) = 1 ↔ s x = 1
  constructor
  · intro hx
    rw [← rotation_spec (show sign (s x) = 1 from x.property), hx]
    rfl
  · intro hx
    rw [hx]
    rfl

private theorem finiteProfinite_proP (G : Type) [Group G] [Finite G] (hG : IsPGroup 3 G) :
    IsProP 3 (finiteProfinite.{u} G) := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun U _ _ => ?_⟩
  have hp : IsPGroup 3 (finiteProfinite.{u} G) := hG.of_equiv MulEquiv.ulift.symm
  exact hp.of_surjective (QuotientGroup.mk' U) (QuotientGroup.mk'_surjective U)

private def reduceC : finiteProfinite.{u} (C 9) →* finiteProfinite.{u} (C 3) where
  toFun z := ULift.up (Multiplicative.ofAdd (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) z.down.toAdd))
  map_one' := by
    change ULift.up (Multiplicative.ofAdd (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) 0)) = _
    rw [map_zero]
    rfl
  map_mul' x y := by
    change ULift.up (Multiplicative.ofAdd (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) (x.down.toAdd + y.down.toAdd))) = _
    rw [map_add]
    rfl

private theorem reduceC_pow (z : finiteProfinite.{u} (C 9)) (hz : z ^ 3 = 1) : reduceC z = 1 := by
  have h : (3 : ℕ) • z.down.toAdd = 0 := congrArg (fun x => x.down.toAdd) hz
  let n := z.down.toAdd.val
  have hn : (n : ZMod 9) = z.down.toAdd := ZMod.natCast_zmod_val _
  have hdiv : 9 ∣ 3 * n := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_mul, hn]
    exact (nsmul_eq_mul 3 z.down.toAdd).symm ▸ h
  have hn3 : 3 ∣ n := by omega
  change ULift.up (Multiplicative.ofAdd
    (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) z.down.toAdd)) = _
  rw [← hn, map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hn3]
  rfl

private theorem cyclic_nine_proP : IsProP 3 (finiteProfinite.{u} (C 9)) :=
  finiteProfinite_proP (C 9) (cyclic_pGroup 2)

private theorem cyclic_three_proP : IsProP 3 (finiteProfinite.{u} (C 3)) :=
  finiteProfinite_proP (C 3) (cyclic_pGroup 1)

private theorem torsion_obstruction {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (q : G →ₜ* finiteProfinite.{u} (C 3)) (x : G) (hx : x ^ 3 = 1)
    (hq : q x ≠ 1) : ¬ IsFreeProP 3 G := by
  intro h
  obtain ⟨_, ι, basis, hb, lift⟩ := h
  let sectionFn (z : finiteProfinite.{u} (C 3)) : finiteProfinite.{u} (C 9) :=
    ULift.up (Multiplicative.ofAdd (z.down.toAdd.val : ZMod 9))
  have hsec (z : finiteProfinite.{u} (C 3)) : reduceC (sectionFn z) = z := by
    change ULift.up (Multiplicative.ofAdd (ZMod.castHom (by decide : 3 ∣ 9)
      (ZMod 3) (z.down.toAdd.val : ZMod 9))) = z
    rw [map_natCast, ZMod.natCast_zmod_val]
    rfl
  have hco (K : ProfiniteGrp.{u}) (f : G → K) (hfc : Continuous f) (hf1 : f 1 = 1) :
      CofinitelyTendsToOne (f ∘ basis) := by
    intro U hU hU1
    exact hb (f ⁻¹' U) (hfc.isOpen_preimage _ hU) (by simpa only [Set.mem_preimage, hf1] using hU1)
  have hqco := hco _ q q.continuous (map_one q)
  have hlco := hco _ (sectionFn ∘ q) (continuous_of_discreteTopology.comp q.continuous) (by
    rw [Function.comp_apply, map_one]
    rfl)
  obtain ⟨g, hg, _⟩ := lift _ cyclic_nine_proP _ hlco
  let red : finiteProfinite.{u} (C 9) →ₜ* finiteProfinite.{u} (C 3) :=
    ⟨reduceC, continuous_of_discreteTopology⟩
  obtain ⟨Q, _, hQ⟩ := lift _ cyclic_three_proP _ hqco
  have he : red.comp g = q := (hQ _ (fun i => by
    change reduceC (g (basis i)) = q (basis i)
    rw [hg]
    exact hsec _)).trans (hQ q (fun _ => rfl)).symm
  apply hq
  rw [← he]
  exact reduceC_pow _ ((map_pow g x 3).symm.trans (by rw [hx, map_one]))

private theorem joint_quotient_proP (G : ProfiniteGrp) (s : G →* D3)
    (hsc : IsLocallyConstant s) :
    IsProP 3 ((sign.comp s).ker ⧸
      (residual G ⊓ s.ker).subgroupOf (sign.comp s).ker) := by
  let L := (sign.comp s).ker
  let J := (residual G ⊓ s.ker).subgroupOf L
  change IsProP 3 (L ⧸ J)
  have hL : IsOpen (L : Set G) := (hsc.comp sign).isOpen_fiber 1
  have hK : IsOpen (s.ker : Set G) := hsc.isOpen_fiber 1
  have hLc := L.isClosed_of_isOpen hL
  have hKc := s.ker.isClosed_of_isOpen hK
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hLc.isCompact
  letI : IsClosed (J : Set L) :=
    ((residual_closed G).inter hKc).preimage continuous_subtype_val
  let f (U : PKernel G) := ((QuotientGroup.mk' U.val.toSubgroup).comp L.subtype).prod (rotationHom s)
  let V (U : PKernel G) := (f U).ker
  haveI (U : PKernel G) : (V U).Normal := inferInstanceAs (f U).ker.Normal
  have hV (U : PKernel G) : V U = (U.val.toSubgroup ⊓ s.ker).subgroupOf L := by
    dsimp only [V, f]
    rw [MonoidHom.ker_prod, rotation_ker]
    ext x
    change (QuotientGroup.mk' U.val.toSubgroup (x : G) = 1 ∧ (x : G) ∈ s.ker) ↔
      (x : G) ∈ U.val.toSubgroup ∧ (x : G) ∈ s.ker
    exact and_congr (QuotientGroup.eq_one_iff _) Iff.rfl
  have hVo (U : PKernel G) : IsOpen (V U : Set L) := by
    rw [hV]
    exact (U.val.isOpen'.inter hK).preimage continuous_subtype_val
  have hpV (U : PKernel G) : IsPGroup 3 (L ⧸ V U) :=
    pGroup_quotient_of_ker (f U) (pGroup_prod U.property (cyclic_pGroup 1))
  have hJV (U : PKernel G) : J ≤ V U := by
    rw [hV]
    exact fun x hx => ⟨residual_le G U hx.1, hx.2⟩
  let q (U : PKernel G) := QuotientGroup.map J (V U) (MonoidHom.id L) (hJV U)
  have hqc (U : PKernel G) : Continuous (q U) := by
    apply (QuotientGroup.isQuotientMap_mk J).continuous_iff.mpr
    exact QuotientGroup.continuous_mk (N := V U)
  refine ⟨inferInstance, inferInstance, ⟨?_⟩, ?_⟩
  · intro A _ hconn x hx y hy
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective J x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective J y
    have hm (U : PKernel G) : x / y ∈ V U := by
      letI : DiscreteTopology (L ⧸ V U) := QuotientGroup.discreteTopology (hVo U)
      have hl := (IsLocallyConstant.iff_continuous _).mpr (hqc U)
      exact QuotientGroup.eq_iff_div_mem.mp (hl.apply_eq_of_isPreconnected hconn hx hy)
    apply QuotientGroup.eq_iff_div_mem.mpr
    refine ⟨Subgroup.mem_iInf.mpr (fun U => ?_), ?_⟩
    · have h := hm U
      rw [hV] at h
      exact h.1
    · have h := hm (topPKernel G)
      rw [hV] at h
      exact h.2
  · intro W hWnorm hW
    let R := W.comap (QuotientGroup.mk' J)
    have hR : IsOpen (R : Set L) := hW.preimage QuotientGroup.continuous_mk
    obtain ⟨S, hS, hSeq⟩ := isOpen_induced_iff.mp hR
    have hS' := (hS.union hKc.isOpen_compl).union hLc.isOpen_compl
    have hHS : (residual G : Set G) ⊆ S ∪ (s.ker : Set G)ᶜ ∪ (L : Set G)ᶜ := by
      intro x hx
      by_cases hxL : x ∈ L
      · by_cases hxK : x ∈ s.ker
        · apply Or.inl ∘ Or.inl
          have he : (⟨x, hxL⟩ : L) ∈ J := ⟨hx, hxK⟩
          have he' : (⟨x, hxL⟩ : L) ∈ (R : Set L) := by
            change QuotientGroup.mk' J ⟨x, hxL⟩ ∈ W
            rw [show QuotientGroup.mk' J ⟨x, hxL⟩ = 1 from (QuotientGroup.eq_one_iff _).mpr he]
            exact W.one_mem
          rwa [← hSeq] at he'
        · exact Or.inl (Or.inr hxK)
      · exact Or.inr hxL
    obtain ⟨U, hU⟩ := pKernel_below G hS' hHS
    have hVR : V U ≤ R := by
      rw [hV]
      intro x hx
      change x ∈ (R : Set L)
      rw [← hSeq]
      exact ((hU hx.1).resolve_right (fun h => h x.property)).resolve_right (fun h => h hx.2)
    let j := (QuotientGroup.mk' W).comp (QuotientGroup.mk' J)
    have hj : V U ≤ j.ker := by
      intro x hx
      exact (QuotientGroup.eq_one_iff _).mpr (hVR hx)
    let j' := QuotientGroup.lift (V U) j hj
    apply (hpV U).of_surjective j'
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective W x
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective J y
    exact ⟨QuotientGroup.mk' (V U) z, rfl⟩

private theorem counterexample :
    ¬ (type_of% @OMA.S_mo_181227.main.{u}) := by
  classical
  intro claim
  let F := FreeCompact.{u}
  obtain ⟨s, hsc, hgens⟩ := free_finite_map.{u} D3
    (fun i => DihedralGroup.sr (i.val : ZMod 3))
  have hs := dihedral_generates s hgens
  let H := residual F
  let L := (sign.comp s).ker
  let N := H ⊓ s.ker
  have hnoncomm : ∃ x y : F, x * y ≠ y * x := by
    refine ⟨freeBasis 0, freeBasis 1, ?_⟩
    intro he
    have he' := congrArg s he
    rw [map_mul, map_mul, hgens, hgens, DihedralGroup.sr_mul_sr, DihedralGroup.sr_mul_sr] at he'
    exact (by decide : DihedralGroup.r (1 : ZMod 3) ≠ DihedralGroup.r (-1 : ZMod 3)) he'
  have hL : IsOpen (L : Set F) := (hsc.comp sign).isOpen_fiber 1
  have hN : IsClosed (N : Set F) :=
    (residual_closed F).inter (s.ker.isClosed_of_isOpen (hsc.isOpen_fiber 1))
  have hNL : N ≤ L := by
    intro x hx
    change sign (s x) = 1
    rw [show s x = 1 from hx.2, map_one]
  have hidx : L.index.Coprime 3 := by
    rw [show L.index = 2 from ?_]
    · decide
    · change Nat.card (FreeCompact.{u} ⧸ (sign.comp s).ker) = 2
      have hz : Function.Surjective (sign.comp s) := by
        intro x
        obtain ⟨y, rfl⟩ := sign_onto x
        obtain ⟨z, rfl⟩ := hs y
        exact ⟨z, rfl⟩
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hz).toEquiv]
      simp [C, Nat.card_eq_fintype_card]
  have hHI : Infinite (F ⧸ H) := residual_infinite
  have hNI : Infinite (F ⧸ N) := by
    letI : Infinite (F ⧸ H) := hHI
    let j := QuotientGroup.map N H (MonoidHom.id F) (show N ≤ H from inf_le_left)
    apply Infinite.of_surjective j
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective H x
    exact ⟨QuotientGroup.mk' N y, rfl⟩
  have hfree := claim F freeCompact_free hnoncomm 3 (by decide) L N H hL hidx
    hN hNI (residual_closed F) hHI hNL inf_le_left
    (joint_quotient_proP F s hsc) (residual_cohom F)
  obtain ⟨a, ha⟩ := residual_maps_onto F s hsc hs (DihedralGroup.r 1)
  change s (a : F) = DihedralGroup.r 1 at ha
  have haL : (a : F) ∈ L := by
    change sign (s (a : F)) = 1
    rw [ha]
    rfl
  let b : L := ⟨a, haL⟩
  let J := N.subgroupOf L
  let x := QuotientGroup.mk' J b
  have hx : x ^ 3 = 1 := by
    change (QuotientGroup.mk' J b) ^ 3 = 1
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    refine ⟨H.pow_mem a.property 3, ?_⟩
    change s ((a : F) ^ 3) = 1
    rw [map_pow, ha]
    decide
  let up : C 3 →* finiteProfinite.{u} (C 3) :=
    { toFun := ULift.up, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let q0 := up.comp (rotationHom s)
  have hq0 : IsLocallyConstant q0 :=
    ((hsc.comp_continuous continuous_subtype_val).comp rotation).comp up
  have hJq : J ≤ q0.ker := by
    intro z hz
    have he : rotationHom s z = 1 := by
      change z ∈ (rotationHom s).ker
      rw [rotation_ker]
      exact hz.2
    change up (rotationHom s z) = 1
    rw [he, map_one]
  let q : L ⧸ J →ₜ* finiteProfinite.{u} (C 3) :=
    ⟨QuotientGroup.lift J q0 hJq,
      (QuotientGroup.isQuotientMap_mk J).continuous_iff.mpr hq0.continuous⟩
  have hqx : q x ≠ 1 := by
    change ULift.up (rotation (s (a : F))) ≠ _
    rw [ha]
    intro he
    exact one_ne_zero (congrArg (fun z : ULift.{u} (C 3) => z.down.toAdd) he)
  exact torsion_obstruction q x hx hqx hfree

end OMA.MO181227

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181227.main) :=
  OMA.MO181227.counterexample
