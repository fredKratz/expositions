import OMAStatements.S_mo_289923

namespace OMA.CompactClifford
open SemidirectProduct Topology Filter
abbrev F := ZMod 3
abbrev K := Multiplicative (ℕ → ZMod 2)
abbrev V := LocallyConstant K F
abbrev N := Vˣ

instance : TopologicalSpace V := ⊥
instance : DiscreteTopology V := ⟨rfl⟩
instance : TopologicalSpace N := ⊥
instance : DiscreteTopology N := ⟨rfl⟩

abbrev tr (x : K) : C(K, K) := ⟨fun y => x⁻¹ * y, continuous_const.mul continuous_id⟩
abbrev shift (x : K) : V →+* V := LocallyConstant.comapRingHom (tr x)
@[simp] lemma shift_apply (x y : K) (f : V) : shift x f y = f (x⁻¹ * y) := rfl

abbrev aut (x : K) : MulAut N where
  toFun := Units.map (shift x).toMonoidHom
  invFun := Units.map (shift x⁻¹).toMonoidHom
  left_inv n := by apply Units.ext; ext y; simp
  right_inv n := by apply Units.ext; ext y; simp
  map_mul' := (Units.map (shift x).toMonoidHom).map_mul

abbrev act : K →* MulAut N where
  toFun := aut
  map_one' := by ext n : 1; apply Units.ext; ext y; simp
  map_mul' x y := by ext n : 1; apply Units.ext; ext z; simp [mul_inv_rev, mul_assoc]

lemma ev_shift (f : V) (x : K) : ∀ᶠ y in 𝓝 x, shift y f = shift x f := by
  have h := isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun y z : K => f (y⁻¹ * z) = f (x⁻¹ * z)) (x₀ := x)
  apply Filter.Eventually.mono (h ?_) (fun y hy => LocallyConstant.ext (fun z => hy z (Set.mem_univ z)))
  intro z _
  have hc : Continuous (fun p : K × K => f (p.1⁻¹ * p.2)) :=
    f.continuous.comp (continuous_fst.inv.mul continuous_snd)
  have hd : Continuous (fun p : K × K => f (x⁻¹ * p.2)) :=
    f.continuous.comp (continuous_const.mul continuous_snd)
  exact (IsLocallyConstant.iff_continuous _).2 (hc.sub hd) |>.eventually_eq (x, z) |>.mono (by
    intro p hp
    change f (p.1⁻¹ * p.2) - f (x⁻¹ * p.2) = f (x⁻¹ * z) - f (x⁻¹ * z) at hp
    exact sub_eq_zero.mp (by simpa using hp))

lemma cont_shift (f : V) : Continuous (fun x : K => shift x f) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (continuousAt_const (y := shift x f)).congr ((ev_shift f x).mono (fun _ h => h.symm))

lemma cont_act : Continuous (fun p : K × N => act p.1 p.2) := by
  apply continuous_prod_of_discrete_right.mpr
  intro n
  rw [continuous_iff_continuousAt]
  intro x
  exact (continuousAt_const (y := act x n)).congr ((ev_shift (n : V) x).mono (fun y hy => (Units.ext hy).symm))

abbrev G := N ⋊[act] K
instance : TopologicalSpace G := TopologicalSpace.induced (equivProd : G ≃ N × K) inferInstance

def prodHomeo : G ≃ₜ N × K where
  toEquiv := equivProd
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 (continuous_fst.prodMk continuous_snd)

instance : T2Space G := prodHomeo.isEmbedding.t2Space
instance : LocallyCompactSpace G := prodHomeo.locallyCompactSpace_iff.mpr inferInstance
instance : TotallyDisconnectedSpace G := prodHomeo.symm.totallyDisconnectedSpace

lemma cont_left : Continuous (fun g : G => g.left) := continuous_fst.comp prodHomeo.continuous
lemma cont_right : Continuous (fun g : G => g.right) := continuous_snd.comp prodHomeo.continuous

instance : IsTopologicalGroup G where
  continuous_mul := by
    apply prodHomeo.isInducing.continuous_iff.mpr
    exact ((cont_left.comp continuous_fst).mul
      (cont_act.comp ((cont_right.comp continuous_fst).prodMk (cont_left.comp continuous_snd)))).prodMk
      ((cont_right.comp continuous_fst).mul (cont_right.comp continuous_snd))
  continuous_inv := by
    apply prodHomeo.isInducing.continuous_iff.mpr
    exact (cont_act.comp (cont_right.inv.prodMk cont_left.inv)).prodMk cont_right.inv

abbrev H : Subgroup G := MonoidHom.ker SemidirectProduct.rightHom

abbrev rho : Representation F G V where
  toFun g :=
    { toFun := fun f => (g.left : V) * shift g.right f
      map_add' := by intro f h; rw [map_add, mul_add]
      map_smul' := by intro c f; ext y; simp [mul_left_comm] }
  map_one' := by ext f y; simp
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    ext y
    change ((g.left : V) * shift g.right (h.left : V)) y * f ((g.right * h.right)⁻¹ * y) =
      (g.left : V) y * ((h.left : V) (g.right⁻¹ * y) * f (h.right⁻¹ * (g.right⁻¹ * y)))
    simp [mul_assoc, mul_inv_rev]

lemma rho_inl (n : N) (f : V) : rho (inl n) f = (n : V) * f := by ext y; simp [rho]
lemma rho_inr (x : K) (f : V) : rho (inr x) f = shift x f := by ext y; simp [rho]

lemma smooth (f : V) : IsOpen {g : G | rho g f = f} := by
  have hc : Continuous (fun g : G => (g.left : V) * shift g.right f) :=
    ((continuous_of_discreteTopology : Continuous (fun n : N => (n : V))).comp cont_left).mul
      ((cont_shift f).comp cont_right)
  exact (isOpen_discrete ({f} : Set V)).preimage hc

noncomputable def asUnit (f : V) (h : ∀ x, f x ≠ 0) : N where
  val := f
  inv := LocallyConstant.map Inv.inv f
  val_inv := by ext x; exact mul_inv_cancel₀ (h x)
  inv_val := by ext x; exact inv_mul_cancel₀ (h x)

lemma mul_mem_of_units (W : Submodule F V)
    (hu : ∀ (n : N) (f : V), f ∈ W → (n : V) * f ∈ W)
    (a f : V) (hf : f ∈ W) : a * f ∈ W := by
  let b : V := LocallyConstant.map (fun t : F => if t = 1 then -1 else 1) a
  have hb (x : K) : b x ≠ 0 := by
    change (if a x = 1 then (-1 : F) else 1) ≠ 0
    split <;> simp
  have hc (x : K) : (a - b) x ≠ 0 := by
    change a x - (if a x = 1 then (-1 : F) else 1) ≠ 0
    split
    · rename_i h; rw [h]; decide
    · exact sub_ne_zero.mpr (by assumption)
  have h₁ : b * f ∈ W := hu (asUnit b hb) f hf
  have h₂ : (a - b) * f ∈ W := hu (asUnit (a - b) hc) f hf
  simpa [sub_mul] using W.add_mem h₂ h₁

lemma irred : Representation.IsIrreducible rho := by
  classical
  have h10 : (1 : V) ≠ 0 := by
    intro e
    exact one_ne_zero (congrArg (fun f : V => f 1) e)
  letI : Nontrivial (Subrepresentation rho) := ⟨⟨⊥, ⊤, by
    intro e
    apply h10
    have h : (1 : V) ∈ (⊤ : Subrepresentation rho).toSubmodule := Submodule.mem_top
    rw [← e] at h
    exact (Submodule.mem_bot F).mp h⟩⟩
  apply IsSimpleOrder.of_forall_eq_top
  intro W hW
  have hm (a f : V) (hf : f ∈ W.toSubmodule) : a * f ∈ W.toSubmodule := by
    apply mul_mem_of_units W.toSubmodule _ a f hf
    intro n g hg
    rw [← rho_inl]
    exact W.apply_mem_toSubmodule _ hg
  obtain ⟨f, hf, hf0⟩ : ∃ f : V, f ∈ W.toSubmodule ∧ f ≠ 0 := by
    by_contra! hh
    apply hW
    apply le_bot_iff.mp
    intro g hg
    exact (Submodule.mem_bot F).mpr (hh g hg)
  obtain ⟨p, hp⟩ : ∃ p : K, f p ≠ 0 := by
    by_contra! hh
    exact hf0 (LocallyConstant.ext hh)
  let e (x : K) : V := LocallyConstant.map Inv.inv (shift x f) * shift x f
  have he (x : K) : e x ∈ W.toSubmodule := by
    apply hm
    rw [← rho_inr]
    exact W.apply_mem_toSubmodule _ hf
  let U (x : K) : Set K := {y | e x y = 1}
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun x => (isOpen_discrete ({1} : Set F)).preimage (e x).continuous) (by
      intro y _
      apply Set.mem_iUnion.mpr
      refine ⟨y * p⁻¹, ?_⟩
      change (f ((y * p⁻¹)⁻¹ * y))⁻¹ * f ((y * p⁻¹)⁻¹ * y) = 1
      simpa [mul_inv_rev, mul_assoc] using inv_mul_cancel₀ hp)
  have hprod (t : Finset K) : 1 - ∏ x ∈ t, (1 - e x) ∈ W.toSubmodule := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert x t hxt ih =>
      rw [Finset.prod_insert hxt]
      convert W.toSubmodule.add_mem ih (hm (∏ j ∈ t, (1 - e j)) (e x) (he x)) using 1 <;> ring
  have hp0 : (∏ x ∈ s, (1 - e x)) = 0 := by
    ext y
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ y))
    obtain ⟨hxs, hxy⟩ := Set.mem_iUnion.mp hx
    change e x y = 1 at hxy
    change LocallyConstant.evalRingHom y (∏ x ∈ s, (1 - e x)) = 0
    rw [map_prod]
    apply Finset.prod_eq_zero hxs
    change (1 : F) - e x y = 0
    rw [hxy, sub_self]
  apply top_unique
  intro g _
  have h1 : (1 : V) ∈ W.toSubmodule := by simpa [hp0] using hprod s
  change g ∈ W.toSubmodule
  simpa using hm g 1 h1

abbrev res : Representation F H V := rho.comp H.subtype

abbrev vanishing : Subrepresentation res where
  toSubmodule := LinearMap.ker (LocallyConstant.evalₐ F (1 : K)).toLinearMap
  apply_mem_toSubmodule h f hf := by
    have hh : (h : G).right = 1 := h.property
    change f 1 = 0 at hf
    change (↑(h : G).left * shift (h : G).right f) (1 : K) = 0
    simp [hh, hf]

lemma no_open_singleton : ¬ IsOpen ({1} : Set K) := by
  intro ho
  change IsOpen ({(0 : ℕ → ZMod 2)} : Set (ℕ → ZMod 2)) at ho
  obtain ⟨s, u, hu, hsub⟩ := isOpen_pi_iff.mp ho 0 (Set.mem_singleton _)
  obtain ⟨j, hj⟩ := s.exists_notMem
  let y : ℕ → ZMod 2 := fun i => if i = j then 1 else 0
  have hy : y ∈ (↑s : Set ℕ).pi u := by
    intro i hi
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    simpa [y, hij] using (hu i hi).2
  have e : y = 0 := hsub hy
  have ee := congrFun e j
  simp [y] at ee

lemma not_semisimple : ¬ Representation.IsSemisimpleRepresentation res := by
  intro h
  obtain ⟨W, hW⟩ := exists_isCompl vanishing
  have hsup : vanishing.toSubmodule ⊔ W.toSubmodule = ⊤ := by
    change (vanishing ⊔ W).toSubmodule = _
    rw [hW.sup_eq_top]
    rfl
  have h1 : (1 : V) ∈ vanishing.toSubmodule ⊔ W.toSubmodule := by rw [hsup]; exact Submodule.mem_top
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp h1
  have hw1 : w 1 = 1 := by
    change u 1 = 0 at hu
    simpa [hu] using congrArg (fun f : V => f 1) huw
  have hm (a f : V) (hf : f ∈ W.toSubmodule) : a * f ∈ W.toSubmodule := by
    apply mul_mem_of_units W.toSubmodule _ a f hf
    intro n g hg
    rw [← rho_inl]
    let hn : H := ⟨inl n, rightHom_inl n⟩
    exact W.apply_mem_toSubmodule hn hg
  have hzero (x : K) (hx : x ≠ 1) : w x = 0 := by
    have hx0 : x.toAdd ≠ 0 := hx
    obtain ⟨i, hi⟩ : ∃ i : ℕ, x.toAdd i ≠ 0 := by
      by_contra! hh
      exact hx0 (funext hh)
    let c : LocallyConstant K (ZMod 2) := ⟨fun y => y.toAdd i,
      (IsLocallyConstant.iff_continuous _).mpr
        (continuous_apply i : Continuous (fun y : ℕ → ZMod 2 => y i))⟩
    let a : V := c.map (fun t => if t = 0 then 0 else 1)
    have ha0 : a 1 = 0 := by change (if (0 : ZMod 2) = 0 then (0 : F) else 1) = 0; simp
    have ha1 : a x = 1 := by change (if x.toAdd i = 0 then (0 : F) else 1) = 1; simp [hi]
    have hm₁ : a * w ∈ vanishing.toSubmodule := by change (a * w) 1 = 0; simp [ha0]
    have hm₂ : a * w ∈ W.toSubmodule := hm a w hw
    have hint : a * w ∈ (vanishing ⊓ W).toSubmodule := ⟨hm₁, hm₂⟩
    rw [hW.inf_eq_bot] at hint
    have he : a * w = 0 := (Submodule.mem_bot F).mp hint
    simpa [ha1] using congrArg (fun f : V => f x) he
  apply no_open_singleton
  have he : w ⁻¹' ({1} : Set F) = ({1} : Set K) := by
    ext x
    change w x = 1 ↔ x = 1
    by_cases hx : x = 1
    · simp [hx, hw1]
    · simp [hx, hzero x hx]
  rw [← he]
  exact (isOpen_discrete _).preimage w.continuous

end OMA.CompactClifford

namespace OMA.CliffordLift
open Topology
universe a b c d e f

section
variable {R : Type a} [Field R] {M : Type b} [AddCommGroup M] [Module R M]
variable {Q : Type c} [Group Q] {L : Type d} [Group L]

instance liftedModule : Module (ULift.{e} R) (ULift.{f} M) :=
  Module.compHom (ULift.{f} M) ULift.ringEquiv.toRingHom

abbrev liftRep (r : Representation R Q M) (π : L →* Q) :
    Representation (ULift.{e} R) L (ULift.{f} M) where
  toFun g :=
    { toFun := fun x => ⟨r (π g) x.down⟩
      map_add' := by intro x y; exact congrArg ULift.up (map_add (r (π g)) x.down y.down)
      map_smul' := by intro s x; exact congrArg ULift.up (map_smul (r (π g)) s.down x.down) }
  map_one' := by ext x : 1; apply ULift.ext; simp
  map_mul' g h := by
    ext x : 1
    apply ULift.ext
    change r (π (g * h)) x.down = r (π g) (r (π h) x.down)
    rw [map_mul, map_mul]
    rfl

abbrev upSub (r : Representation R Q M) (π : L →* Q) (U : Subrepresentation r) :
    Subrepresentation (liftRep.{a,b,c,d,e,f} r π) where
  toSubmodule := {
    carrier := {x | x.down ∈ U.toSubmodule}
    zero_mem' := U.toSubmodule.zero_mem
    add_mem' := U.toSubmodule.add_mem
    smul_mem' := fun s => U.toSubmodule.smul_mem s.down }
  apply_mem_toSubmodule g x hx := U.apply_mem_toSubmodule (π g) (v := x.down) hx

abbrev downSub (r : Representation R Q M) (π : L →* Q) (hπ : Function.Surjective π)
    (U : Subrepresentation (liftRep.{a,b,c,d,e,f} r π)) : Subrepresentation r where
  toSubmodule := {
    carrier := {x | ULift.up x ∈ U.toSubmodule}
    zero_mem' := U.toSubmodule.zero_mem
    add_mem' := U.toSubmodule.add_mem
    smul_mem' := fun s => U.toSubmodule.smul_mem ⟨s⟩ }
  apply_mem_toSubmodule g x hx := by
    obtain ⟨l, rfl⟩ := hπ g
    exact U.apply_mem_toSubmodule l hx

def iso (r : Representation R Q M) (π : L →* Q) (hπ : Function.Surjective π) :
    Subrepresentation (liftRep.{a,b,c,d,e,f} r π) ≃o Subrepresentation r where
  toFun := downSub r π hπ
  invFun := upSub r π
  left_inv U := by apply Subrepresentation.ext; ext x; rfl
  right_inv U := by apply Subrepresentation.ext; ext x; rfl
  map_rel_iff' {U W} := by
    constructor
    · intro h x hx
      exact h (x := x.down) hx
    · intro h x hx
      exact h (x := ULift.up x) hx

lemma liftIrred (r : Representation R Q M) (π : L →* Q) (hπ : Function.Surjective π)
    (hr : Representation.IsIrreducible r) : Representation.IsIrreducible (liftRep.{a,b,c,d,e,f} r π) :=
  (iso r π hπ).isSimpleOrder

lemma downSemi (r : Representation R Q M) (π : L →* Q) (hπ : Function.Surjective π)
    (hr : Representation.IsSemisimpleRepresentation (liftRep.{a,b,c,d,e,f} r π)) :
    Representation.IsSemisimpleRepresentation r := by
  let E := iso r π hπ
  constructor
  intro x
  obtain ⟨y, hy⟩ := exists_isCompl (E.symm x)
  refine ⟨E y, ?_⟩
  have h₁ := congrArg E hy.inf_eq_bot
  have h₂ := congrArg E hy.sup_eq_top
  exact ⟨disjoint_iff_inf_le.mpr (le_of_eq (by simpa using h₁)),
    codisjoint_iff_le_sup.mpr (ge_of_eq (by simpa using h₂))⟩
end

section
variable {Q : Type a} [Group Q] [TopologicalSpace Q] {P : Type b} [Group P] [TopologicalSpace P]
variable (π : Q →* P) (s : P → Q) (hs : Function.RightInverse s π)

noncomputable def quotHomeo (hp : Continuous π) (hc : Continuous s) : (Q ⧸ π.ker) ≃ₜ P where
  toEquiv := (QuotientGroup.quotientKerEquivOfSurjective π hs.surjective).toEquiv
  continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr hp
  continuous_invFun := by
    let E := QuotientGroup.quotientKerEquivOfSurjective π hs.surjective
    have he : (fun x => E.symm x) = fun x => QuotientGroup.mk (s x) := by
      funext x
      apply E.injective
      rw [MulEquiv.apply_symm_apply]
      exact (hs x).symm
    change Continuous (fun x => E.symm x)
    rw [he]
    exact QuotientGroup.continuous_mk.comp hc
end
end OMA.CliffordLift

open OMA.CompactClifford OMA.CliffordLift SemidirectProduct

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289923.main) := by
  intro h
  let L := ULift G
  let φ : L →* G := MulEquiv.ulift.toMonoidHom
  have hφ : Function.Surjective φ := fun g => ⟨ULift.up g, rfl⟩
  let π : L →* K := (rightHom : G →* K).comp φ
  let J := π.ker
  have hcont : Continuous π := cont_right.comp Homeomorph.ulift.continuous
  have hclosed : IsClosed (J : Set L) := isClosed_singleton.preimage hcont
  let s (x : K) : L := ULift.up (inr x)
  have hs : Function.RightInverse s π := by
    intro x
    change (rightHom : G →* K) (inr x) = x
    simp
  have hinr : Continuous (fun x : K => (inr x : G)) :=
    prodHomeo.isInducing.continuous_iff.mpr (continuous_const.prodMk continuous_id)
  have hcs : Continuous s := Homeomorph.ulift.symm.continuous.comp hinr
  let E := quotHomeo π s hs hcont hcs
  letI : CompactSpace (L ⧸ J) := E.symm.compactSpace
  letI : T2Space (L ⧸ J) := E.isEmbedding.t2Space
  letI : TotallyDisconnectedSpace (L ⧸ J) := E.symm.totallyDisconnectedSpace
  letI : T2Space L := Homeomorph.ulift.isEmbedding.t2Space
  letI : LocallyCompactSpace L := Homeomorph.ulift.locallyCompactSpace_iff.mpr (inferInstance : LocallyCompactSpace G)
  letI : TotallyDisconnectedSpace L := (Homeomorph.ulift : L ≃ₜ G).symm.totallyDisconnectedSpace
  have hr := h L J hclosed (ULift F) (ULift V) (liftRep rho φ) (liftIrred rho φ hφ irred) (by
    intro v
    have he : {g : L | liftRep rho φ g v = v} = φ ⁻¹' {g : G | rho g v.down = v.down} := by
      ext g
      exact ⟨fun hg => congrArg ULift.down hg, fun hg => ULift.ext _ _ hg⟩
    rw [he]
    exact (smooth v.down).preimage Homeomorph.ulift.continuous)
  let χ : J →* H := (φ.comp J.subtype).codRestrict H (fun x => x.property)
  have hχ : Function.Surjective χ := fun x => ⟨⟨ULift.up x.val, x.property⟩, Subtype.ext rfl⟩
  exact not_semisimple (downSemi res χ hχ hr)
