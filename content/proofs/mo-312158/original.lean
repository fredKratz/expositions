import OMAStatements.S_mo_312158

/-!
Let $V$ be the countable product of groups of order two, and let $K$ be its
subgroup of finitely supported sequences. Choose a character $χ$ that vanishes on $K$
and is one on the constant sequence of ones. The middle term consists of pairs
$(x,y)$ for which $y$ differs from the constant sequence with value $χ(x)$ by an element of $K$.

By Baire's theorem, the identity cocycle has no continuous lift through projection onto
the first coordinate. Every one-cocycle that has a continuous cochain lift also has a
continuous cocycle lift. Thus the induced map in degree one is nonsurjective and the
inclusion of $K$ induces an injection in degree two.
-/

open OMA.S_mo_312158
open Set Topology

namespace ContinuousCohomologyCounterexample

private abbrev trivialAction (G : ProfiniteGrp) (A : Type) [AddCommGroup A] :
    DistribMulAction G A where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

private def trivialModule (G : ProfiniteGrp) (A : Type) [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] : TopGModule G where
  carrier := A
  addCommGroup := inferInstance
  top := inferInstance
  isTopAddGroup := inferInstance
  action := trivialAction G A
  contSMul := @ContinuousSMul.mk G A (trivialAction G A).toSMul _ _ continuous_snd

private def trivialHom {G : ProfiniteGrp} {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalAddGroup A]
    [IsTopologicalAddGroup B] (f : A →+ B) (hf : Continuous f) :
    ContGModuleHom G (trivialModule G A) (trivialModule G B) :=
  ⟨f, hf, fun _ _ => rfl⟩

private lemma dZero {G : ProfiniteGrp} {A : Type} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] (f : ContCochain G (trivialModule G A) 0) :
    contCoboundary G (trivialModule G A) 0 f = 0 := by
  ext g
  change f (g ∘ Fin.succ) + (∑ i : Fin 0, (-1 : ℤ) ^ (i.val + 1) • f (faceMerge i g)) +
      (-1 : ℤ) ^ (0 + 1) • f (g ∘ Fin.castSucc) = 0
  rw [Subsingleton.elim (g ∘ Fin.succ) (g ∘ Fin.castSucc)]
  simp

private lemma dOne {G : ProfiniteGrp} {A : Type} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] (f : ContCochain G (trivialModule G A) 1) (g : Fin 2 → G) :
    contCoboundary G (trivialModule G A) 1 f g =
      f (fun _ => g 1) - f (fun _ => g 0 * g 1) + f (fun _ => g 0) := by
  change f (g ∘ Fin.succ) + (∑ i : Fin 1, (-1 : ℤ) ^ (i.val + 1) • f (faceMerge i g)) +
      (-1 : ℤ) ^ (1 + 1) • f (g ∘ Fin.castSucc) = _
  rw [Fin.sum_univ_one]
  have hs : g ∘ Fin.succ = (fun _ : Fin 1 => g 1) := by
    funext j
    fin_cases j
    rfl
  have hc : g ∘ Fin.castSucc = (fun _ : Fin 1 => g 0) := by
    funext j
    fin_cases j
    rfl
  have hm : faceMerge (0 : Fin 1) g = (fun _ : Fin 1 => g 0 * g 1) := by
    funext j
    fin_cases j
    rfl
  rw [hs, hc, hm]
  simp [sub_eq_add_neg]

private lemma oneCocycle_iff {G : ProfiniteGrp} {A : Type} [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A]
    (f : ContCochain G (trivialModule G A) 1) :
    contCoboundary G (trivialModule G A) 1 f = 0 ↔
      ∀ x y : G, f (fun _ => x * y) = f (fun _ => x) + f (fun _ => y) := by
  constructor
  · intro h x y
    have hz := congrArg (fun c : ContCochain G (trivialModule G A) 2 => c ![x, y]) h
    rw [dOne] at hz
    change f (fun _ => y) - f (fun _ => x * y) + f (fun _ => x) = 0 at hz
    calc
      f (fun _ => x * y) =
          f (fun _ => x) + f (fun _ => y) -
            (f (fun _ => y) - f (fun _ => x * y) + f (fun _ => x)) := by abel
      _ = _ := by rw [hz, sub_zero]
  · intro h
    ext g
    rw [dOne, h]
    change f (fun _ => g 1) - (f (fun _ => g 0) + f (fun _ => g 1)) +
      f (fun _ => g 0) = 0
    abel

private lemma oneTuple_eta {G : Type} (g : Fin 1 → G) :
    (fun _ : Fin 1 => g 0) = g := by
  funext j
  rw [Subsingleton.elim j 0]

private lemma map_d {G : ProfiniteGrp} {A B : TopGModule G}
    (p : ContGModuleHom G A B) (n : ℕ) (f : ContCochain G A n) :
    contCoboundary G B n (contCochainMap p n f) =
      contCochainMap p (n + 1) (contCoboundary G A n f) := by
  ext g
  simp only [contCoboundary, contCochainMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    ContinuousMap.coe_mk, map_add, map_sum, map_zsmul, p.map_smul']

private def cohomClass {G : ProfiniteGrp} {A : TopGModule G} {n : ℕ}
    (f : ContCocycle G A n) : ContCohomology G A n :=
  QuotientAddGroup.mk' _ f

private lemma class_eq_zero {G : ProfiniteGrp} {A : TopGModule G} {n : ℕ}
    (f : ContCocycle G A n) :
    cohomClass f = 0 ↔ f.val ∈ ContCoboundarySub G A n :=
  QuotientAddGroup.eq_zero_iff _

private lemma cohom_induction {G : ProfiniteGrp} {A : TopGModule G} {n : ℕ}
    {P : ContCohomology G A n → Prop} (h : ∀ f, P (cohomClass f)) (x : ContCohomology G A n) :
    P x :=
  let ⟨f, hf⟩ := QuotientAddGroup.mk'_surjective _ x
  hf ▸ h f

private def mapCycle {G : ProfiniteGrp} {A B : TopGModule G}
    (p : ContGModuleHom G A B) {n : ℕ} (f : ContCocycle G A n) : ContCocycle G B n :=
  ⟨contCochainMap p n f.val, by
    change contCoboundary G B n (contCochainMap p n f.val) = 0
    rw [map_d, show contCoboundary G A n f.val = 0 from f.property, map_zero]⟩

private lemma map_class {G : ProfiniteGrp} {A B : TopGModule G}
    (p : ContGModuleHom G A B) {n : ℕ} (f : ContCocycle G A n) :
    contCohomologyMap p n (cohomClass f) = cohomClass (mapCycle p f) := rfl

/-- If every liftable one-cocycle has a lift which is a cocycle, a two-cocycle
in the kernel which becomes a coboundary already has a primitive in the kernel. -/
private lemma ker_two_eq_bot {G : ProfiniteGrp} {K E Q : TopGModule G}
    (i : ContGModuleHom G K E) (p : ContGModuleHom G E Q) (h : IsShortExactTopGModule i p)
    (lift : ∀ f : ContCochain G E 1, contCoboundary G Q 1 (contCochainMap p 1 f) = 0 →
      ∃ l : ContCochain G E 1, contCochainMap p 1 l = contCochainMap p 1 f ∧
        contCoboundary G E 1 l = 0) :
    (contCohomologyMap i 2).ker = ⊥ := by
  apply le_antisymm _ bot_le
  intro x
  refine cohom_induction (P := fun y => y ∈ (contCohomologyMap i 2).ker → y ∈ ⊥)
    (fun z hz => ?_) x
  change contCohomologyMap i 2 (cohomClass z) = 0 at hz
  rw [map_class, class_eq_zero] at hz
  obtain ⟨f, hf : contCoboundary G E 1 f = contCochainMap i 2 z.val⟩ := hz
  have hpi (a : K.carrier) : p.toAddMonoidHom (i.toAddMonoidHom a) = 0 := by
    change i.toAddMonoidHom a ∈ p.toAddMonoidHom.ker
    rw [h.2.2.1]
    exact ⟨a, rfl⟩
  have hq : contCoboundary G Q 1 (contCochainMap p 1 f) = 0 := by
    rw [map_d, hf]
    ext g
    exact hpi (z.val g)
  obtain ⟨l, hl, hdl⟩ := lift f hq
  have hex (g : Fin 1 → G) : ∃ a : K.carrier, i.toAddMonoidHom a = (f - l) g := by
    change (f - l) g ∈ i.toAddMonoidHom.range
    rw [← h.2.2.1]
    change p.toAddMonoidHom ((f - l) g) = 0
    have he := congrArg (fun c : ContCochain G Q 1 => c g) hl
    change p.toAddMonoidHom (l g) = p.toAddMonoidHom (f g) at he
    change p.toAddMonoidHom (f g - l g) = 0
    rw [map_sub, he, sub_self]
  choose a ha using hex
  let k : ContCochain G K 1 := ⟨a, h.2.2.2.1.continuous_iff.mpr (by
    convert (f - l).continuous using 1
    exact funext ha)⟩
  have hk : contCochainMap i 1 k = f - l := ContinuousMap.ext ha
  change cohomClass z = 0
  rw [class_eq_zero]
  refine ⟨k, ?_⟩
  have hd : contCochainMap i 2 (contCoboundary G K 1 k) = contCochainMap i 2 z.val := by
    rw [← map_d, hk, map_sub, hf, hdl, sub_zero]
  exact ContinuousMap.ext fun g => h.1 (congrArg (fun c : ContCochain G E 2 => c g) hd)


private abbrev V := ℕ → ZMod 2

private abbrev G₀ : ProfiniteGrp := ProfiniteGrp.of (Multiplicative V)

private def finiteSupport : Submodule (ZMod 2) V where
  carrier := {x | ∃ N : ℕ, ∀ n ≥ N, x n = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨Nx, hx⟩ ⟨Ny, hy⟩
    refine ⟨max Nx Ny, fun n hn => ?_⟩
    change x n + y n = 0
    rw [hx n (le_trans (le_max_left _ _) hn), hy n (le_trans (le_max_right _ _) hn), add_zero]
  smul_mem' := by
    rintro b x ⟨N, hx⟩
    refine ⟨N, fun n hn => ?_⟩
    change b • x n = 0
    rw [hx n hn, smul_zero]

private def extendZero (N : ℕ) (u : Fin N → ZMod 2) : V :=
  fun n => if h : n < N then u ⟨n, h⟩ else 0

private lemma extendZero_mem (N : ℕ) (u : Fin N → ZMod 2) :
    extendZero N u ∈ finiteSupport :=
  ⟨N, fun _n hn => dif_neg (Nat.not_lt.mpr hn)⟩

private lemma countable_finiteSupport : Countable finiteSupport := by
  apply Set.Countable.to_subtype
  refine (countable_iUnion (fun N => countable_range (extendZero N))).mono ?_
  rintro x ⟨N, hx⟩
  refine mem_iUnion.mpr ⟨N, ⟨fun i => x i, ?_⟩⟩
  funext n
  by_cases hn : n < N
  · simp [extendZero, hn]
  · simp [extendZero, hn, hx n (Nat.le_of_not_gt hn)]

private lemma dense_finiteSupport : Dense (finiteSupport : Set V) := by
  intro x
  refine mem_closure_of_tendsto
    (f := fun N => extendZero N (fun j => x j)) (b := Filter.atTop) ?_
    (Filter.Eventually.of_forall fun N => extendZero_mem N _)
  apply tendsto_pi_nhds.mpr
  intro n
  rw [nhds_discrete, Filter.tendsto_pure]
  filter_upwards [Filter.eventually_gt_atTop n] with N hn
  simp [extendZero, hn]

private def constantSeq : ZMod 2 →+ V where
  toFun b := fun _ => b
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma exists_character :
    ∃ χ : V →ₗ[ZMod 2] ZMod 2, χ (constantSeq 1) = 1 ∧ finiteSupport ≤ LinearMap.ker χ := by
  have hn : constantSeq 1 ∉ finiteSupport := by
    rintro ⟨N, hN⟩
    exact one_ne_zero (hN N le_rfl)
  obtain ⟨χ, hχ, hker⟩ := Submodule.exists_le_ker_of_notMem hn
  refine ⟨χ, ?_, hker⟩
  generalize he : χ (constantSeq 1) = b at *
  fin_cases b
  · exact (hχ rfl).elim
  · rfl

private lemma character_not_continuous (χ : V →ₗ[ZMod 2] ZMod 2)
    (hχ : χ (constantSeq 1) = 1) (hker : finiteSupport ≤ LinearMap.ker χ) :
    ¬ Continuous χ := by
  intro hc
  have hclosed : IsClosed (χ ⁻¹' ({0} : Set (ZMod 2))) := isClosed_singleton.preimage hc
  have hsub : (finiteSupport : Set V) ⊆ χ ⁻¹' ({0} : Set (ZMod 2)) := fun x hx => hker hx
  have hz : constantSeq 1 ∈ χ ⁻¹' ({0} : Set (ZMod 2)) :=
    closure_minimal hsub hclosed (dense_finiteSupport _)
  exact one_ne_zero (hχ.symm.trans hz)

private def middle (χ : V →ₗ[ZMod 2] ZMod 2) : AddSubgroup (V × V) :=
  finiteSupport.toAddSubgroup.comap
    (AddMonoidHom.snd V V - constantSeq.comp (χ.toAddMonoidHom.comp (AddMonoidHom.fst V V)))

private def sectionHom (χ : V →ₗ[ZMod 2] ZMod 2) : V →+ middle χ :=
  ((AddMonoidHom.id V).prod (constantSeq.comp χ.toAddMonoidHom)).codRestrict (middle χ) fun x => by
    change constantSeq (χ x) - constantSeq (χ x) ∈ finiteSupport
    rw [sub_self]
    exact finiteSupport.zero_mem

private def inclusion (χ : V →ₗ[ZMod 2] ZMod 2) : finiteSupport →+ middle χ :=
  ((AddMonoidHom.inr V V).comp finiteSupport.toAddSubgroup.subtype).codRestrict (middle χ)
    fun x => by
      change x.val - constantSeq (χ 0) ∈ finiteSupport
      simp

private def projection (χ : V →ₗ[ZMod 2] ZMod 2) : middle χ →+ V :=
  (AddMonoidHom.fst V V).comp (middle χ).subtype

private lemma inclusion_continuous (χ : V →ₗ[ZMod 2] ZMod 2) : Continuous (inclusion χ) :=
  (continuous_const.prodMk continuous_subtype_val).subtype_mk _

private lemma projection_continuous (χ : V →ₗ[ZMod 2] ZMod 2) : Continuous (projection χ) :=
  continuous_fst.comp continuous_subtype_val

private lemma projection_open (χ : V →ₗ[ZMod 2] ZMod 2) : IsOpenMap (projection χ) := by
  intro U hU
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hU
  have heq : projection χ '' (Subtype.val ⁻¹' W) = Prod.fst '' W := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.val, hz, rfl⟩
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩
      let U' : Set V := (fun z => (x, z + constantSeq (χ x))) ⁻¹' W
      have hU' : IsOpen U' :=
        hW.preimage (continuous_const.prodMk (continuous_id.add continuous_const))
      have hne : U'.Nonempty := ⟨y - constantSeq (χ x), by simpa [U'] using hxy⟩
      obtain ⟨z, hz, hzU⟩ := dense_finiteSupport.exists_mem_open hU' hne
      refine ⟨⟨(x, z + constantSeq (χ x)), ?_⟩, hzU, rfl⟩
      change z + constantSeq (χ x) - constantSeq (χ x) ∈ finiteSupport
      simpa using hz
  rw [heq]
  exact isOpenMap_fst W hW

private abbrev incl (χ : V →ₗ[ZMod 2] ZMod 2) :
    ContGModuleHom G₀ (trivialModule G₀ finiteSupport) (trivialModule G₀ (middle χ)) :=
  trivialHom (inclusion χ) (inclusion_continuous χ)

private abbrev proj (χ : V →ₗ[ZMod 2] ZMod 2) :
    ContGModuleHom G₀ (trivialModule G₀ (middle χ)) (trivialModule G₀ V) :=
  trivialHom (projection χ) (projection_continuous χ)

private lemma graph_exact (χ : V →ₗ[ZMod 2] ZMod 2) :
    IsShortExactTopGModule (incl χ) (proj χ) := by
  have hs : Function.Surjective (projection χ) := fun x => ⟨sectionHom χ x, rfl⟩
  refine ⟨?_, hs, ?_, ?_, (projection_open χ).isQuotientMap (projection_continuous χ) hs⟩
  · intro a b hab
    exact Subtype.ext (congrArg (fun z : middle χ => z.val.2) hab)
  · ext z
    constructor
    · intro hz
      change z.val.1 = 0 at hz
      have hzK := z.property
      change z.val.2 - constantSeq (χ z.val.1) ∈ finiteSupport at hzK
      rw [hz, map_zero, map_zero, sub_zero] at hzK
      exact ⟨⟨z.val.2, hzK⟩, Subtype.ext (Prod.ext hz.symm rfl)⟩
    · rintro ⟨a, rfl⟩
      rfl
  · apply IsInducing.subtypeVal.of_comp_iff.mp
    change IsInducing (fun a : finiteSupport => ((0 : V), a.val))
    exact isInducing_const_prod.mpr IsInducing.subtypeVal


private lemma character_constant (χ : V →ₗ[ZMod 2] ZMod 2)
    (hχ : χ (constantSeq 1) = 1) (b : ZMod 2) : χ (constantSeq b) = b := by
  have hb : constantSeq b = b • constantSeq 1 := by
    funext n
    change b = b * 1
    rw [mul_one]
  rw [hb, map_smul, hχ, smul_eq_mul, mul_one]

private lemma character_on_graph (χ : V →ₗ[ZMod 2] ZMod 2)
    (hχ : χ (constantSeq 1) = 1) (hker : finiteSupport ≤ LinearMap.ker χ)
    (z : middle χ) : χ z.val.2 = χ z.val.1 := by
  have hz : z.val.2 - constantSeq (χ z.val.1) ∈ finiteSupport := z.property
  have h := LinearMap.mem_ker.mp (hker hz)
  rwa [map_sub, character_constant χ hχ, sub_eq_zero] at h

/-- A homomorphism constant on the fibers of a continuous map with countable range
is continuous, since some fiber has interior and can be translated to zero. -/
private lemma continuous_of_countable_factor {B : Type} [TopologicalSpace B] [T2Space B]
    (a : V →+ ZMod 2) (u : V → B) (hu : Continuous u) (hc : (range u).Countable)
    (ha : ∀ x y, u x = u y → a x = a y) : Continuous a := by
  let : Countable (range u) := hc.to_subtype
  let fibers : range u → Set V := fun b => u ⁻¹' {b.val}
  have hclosed (b : range u) : IsClosed (fibers b) := isClosed_singleton.preimage hu
  have hcover : ⋃ b, fibers b = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨⟨u x, mem_range_self x⟩, rfl⟩
  obtain ⟨b, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  apply continuous_of_continuousAt_zero a
  change Filter.Tendsto a (𝓝 0) (𝓝 (a 0))
  rw [nhds_discrete (ZMod 2), Filter.tendsto_pure, map_zero]
  let W : Set V := (fun z => x + z) ⁻¹' interior (fibers b)
  have hopen : IsOpen W := isOpen_interior.preimage (continuous_const.add continuous_id)
  have hzero : (0 : V) ∈ W := by
    change x + 0 ∈ interior (fibers b)
    simpa only [add_zero] using hx
  filter_upwards [hopen.mem_nhds hzero] with z hz
  have h₁ : x + z ∈ fibers b :=
    interior_subset (show x + z ∈ interior (fibers b) from hz)
  have h₂ : x ∈ fibers b := interior_subset hx
  change u (x + z) = b.val at h₁
  change u x = b.val at h₂
  have he := ha (x + z) x (h₁.trans h₂.symm)
  rw [map_add, add_eq_left] at he
  exact he

private lemma continuous_character_comp (χ : V →ₗ[ZMod 2] ZMod 2)
    (hχ : χ (constantSeq 1) = 1) (hker : finiteSupport ≤ LinearMap.ker χ)
    (f : V → middle χ) (hf : Continuous f) (q : V →+ V)
    (hq : ∀ x, projection χ (f x) = q x) : Continuous (χ ∘ q) := by
  let u : V → V := fun x => (f x).val.2
  have hu : Continuous u := continuous_snd.comp (continuous_subtype_val.comp hf)
  have hu_eq (x : V) : χ (u x) = χ (q x) := by
    rw [← hq x]
    exact character_on_graph χ hχ hker (f x)
  let : Countable finiteSupport := countable_finiteSupport
  refine continuous_of_countable_factor (χ.toAddMonoidHom.comp q) u hu ?_ ?_
  · refine (countable_range fun b : finiteSupport × ZMod 2 =>
        b.1.val + constantSeq b.2).mono ?_
    rintro _ ⟨x, rfl⟩
    let z := f x
    let b := χ z.val.1
    have hz : z.val.2 - constantSeq b ∈ finiteSupport := z.property
    exact ⟨(⟨z.val.2 - constantSeq b, hz⟩, b), sub_add_cancel _ _⟩
  · intro x y he
    change χ (q x) = χ (q y)
    rw [← hu_eq x, ← hu_eq y, he]

private def oneCochain {A : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    (f : V → A) (hf : Continuous f) : ContCochain G₀ (trivialModule G₀ A) 1 :=
  ⟨fun g => f (Multiplicative.toAdd (g 0)), hf.comp (continuous_apply 0)⟩

private lemma oneCochain_d_eq_zero {A : Type} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] (f : V →+ A) (hf : Continuous f) :
    contCoboundary G₀ (trivialModule G₀ A) 1 (oneCochain f hf) = 0 := by
  refine (oneCocycle_iff _).mpr fun x y => ?_
  exact f.map_add (Multiplicative.toAdd x) (Multiplicative.toAdd y)

private lemma graph_cocycle_lift (χ : V →ₗ[ZMod 2] ZMod 2)
    (hχ : χ (constantSeq 1) = 1) (hker : finiteSupport ≤ LinearMap.ker χ)
    (f : ContCochain G₀ (trivialModule G₀ (middle χ)) 1)
    (hf : contCoboundary G₀ (trivialModule G₀ V) 1 (contCochainMap (proj χ) 1 f) = 0) :
    ∃ l : ContCochain G₀ (trivialModule G₀ (middle χ)) 1,
      contCochainMap (proj χ) 1 l = contCochainMap (proj χ) 1 f ∧
        contCoboundary G₀ (trivialModule G₀ (middle χ)) 1 l = 0 := by
  let f₀ : V → middle χ := fun x => f (fun _ => Multiplicative.ofAdd x)
  have hf₀ : Continuous f₀ := f.continuous.comp (continuous_pi fun _ => continuous_id)
  let q : V →+ V := AddMonoidHom.mk' (fun x => projection χ (f₀ x))
    (fun x y => (oneCocycle_iff _).mp hf (Multiplicative.ofAdd x) (Multiplicative.ofAdd y))
  have hq : Continuous q := (projection_continuous χ).comp hf₀
  have hχq : Continuous (χ ∘ q) := continuous_character_comp χ hχ hker f₀ hf₀ q (fun _ => rfl)
  let l : V →+ middle χ := (sectionHom χ).comp q
  have hc : Continuous (constantSeq : ZMod 2 → V) := continuous_of_discreteTopology
  have hl : Continuous l := (hq.prodMk (hc.comp hχq)).subtype_mk (fun x => (l x).property)
  refine ⟨oneCochain l hl, ?_, oneCochain_d_eq_zero l hl⟩
  ext g
  change projection χ (f (fun _ => g 0)) = projection χ (f g)
  rw [oneTuple_eta]

private lemma class_injective_one {G : ProfiniteGrp} {A : Type} [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] :
    Function.Injective (@cohomClass G (trivialModule G A) 1) := by
  intro f g h
  have hm : f - g ∈ (ContCoboundarySub G (trivialModule G A) 1).comap
      (ContCocycle G (trivialModule G A) 1).subtype :=
    QuotientAddGroup.eq_iff_sub_mem.mp h
  obtain ⟨u, hu : contCoboundary G (trivialModule G A) 0 u = (f - g).val⟩ := hm
  apply sub_eq_zero.mp
  apply Subtype.ext
  rw [← hu, dZero]
  rfl

private lemma graph_hOne_not_surjective (χ : V →ₗ[ZMod 2] ZMod 2)
    (hχ : χ (constantSeq 1) = 1) (hker : finiteSupport ≤ LinearMap.ker χ) :
    ¬ Function.Surjective (contCohomologyMap (proj χ) 1) := by
  intro hs
  let z : ContCocycle G₀ (trivialModule G₀ V) 1 :=
    ⟨oneCochain (AddMonoidHom.id V) continuous_id,
      oneCochain_d_eq_zero (AddMonoidHom.id V) continuous_id⟩
  obtain ⟨x, hx⟩ := hs (cohomClass z)
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective
    ((ContCoboundarySub G₀ (trivialModule G₀ (middle χ)) 1).comap
      (ContCocycle G₀ (trivialModule G₀ (middle χ)) 1).subtype) x
  change contCohomologyMap (proj χ) 1 (cohomClass w) = cohomClass z at hx
  rw [map_class] at hx
  have hw := class_injective_one hx
  let f : V → middle χ := fun x => w.val (fun _ => Multiplicative.ofAdd x)
  have hf : Continuous f := w.val.continuous.comp (continuous_pi fun _ => continuous_id)
  have hp (x : V) : projection χ (f x) = (AddMonoidHom.id V) x :=
    congrArg (fun c : ContCocycle G₀ (trivialModule G₀ V) 1 =>
      c.val (fun _ => Multiplicative.ofAdd x)) hw
  exact character_not_continuous χ hχ hker
    (continuous_character_comp χ hχ hker f hf (AddMonoidHom.id V) hp)

end ContinuousCohomologyCounterexample

open ContinuousCohomologyCounterexample in
theorem OMA.solution : type_of% @OMA.S_mo_312158.main := by
  obtain ⟨χ, hχ, hker⟩ := exists_character
  have he := graph_exact χ
  refine ⟨G₀, trivialModule G₀ finiteSupport, trivialModule G₀ (middle χ), trivialModule G₀ V,
    incl χ, proj χ, ?_, ?_, ?_, he, ?_⟩
  · exact inferInstanceAs (T2Space finiteSupport)
  · exact inferInstanceAs (T2Space (middle χ))
  · exact inferInstanceAs (T2Space V)
  · rintro ⟨δ, _, hδ⟩
    have hr : (δ 1).range = ⊥ := (hδ 1).2.2.trans
      (ker_two_eq_bot (incl χ) (proj χ) he (graph_cocycle_lift χ hχ hker))
    apply graph_hOne_not_surjective χ hχ hker
    intro x
    have hx : δ 1 x ∈ (δ 1).range := ⟨x, rfl⟩
    rw [hr] at hx
    have hkerδ : x ∈ (δ 1).ker := hx
    rw [← (hδ 1).2.1] at hkerδ
    exact hkerδ
