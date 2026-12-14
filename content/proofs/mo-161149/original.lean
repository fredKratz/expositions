import OMAStatements.S_mo_161149
import Mathlib
-- Credit: @pankajarm
namespace OMA.X161149

open OMA.S_mo_161149

noncomputable def mkN (I : Finset (FiniteIndexNormalAddSubgroup V)) : FiniteIndexNormalAddSubgroup V where
  toAddSubgroup := ⨅ i ∈ I, i.toAddSubgroup
  isNormal' := inferInstance
  isFiniteIndex' := AddSubgroup.finiteIndex_iInf' _ (fun i _ => i.isFiniteIndex')

theorem mkN_le (I : Finset (FiniteIndexNormalAddSubgroup V)) (i : FiniteIndexNormalAddSubgroup V)
    (hi : i ∈ I) : mkN I ≤ i := by
  intro x hx
  have hx' : x ∈ (⨅ i ∈ I, i.toAddSubgroup) := hx
  rw [AddSubgroup.mem_iInf] at hx'
  have := hx' i
  rw [AddSubgroup.mem_iInf] at this
  exact this hi

theorem compat (k : Khat) {ι κ : FiniteIndexNormalAddSubgroup V} (h : ι ≤ κ) :
    qmap h (k.1 ι) = k.1 κ := k.2 h

theorem nbhd_basic (k : Khat) (U : Set Khat) (hU : U ∈ nhds k) :
    ∃ N : FiniteIndexNormalAddSubgroup V, ∀ k' : Khat, k'.1 N = k.1 N → k' ∈ U := by
  rw [nhds_subtype, Filter.mem_comap] at hU
  obtain ⟨t, ht, htU⟩ := hU
  rw [nhds_pi, Filter.mem_pi'] at ht
  obtain ⟨I, u, hu, hIu⟩ := ht
  refine ⟨mkN I, fun k' hk' => htU (hIu ?_)⟩
  intro i hi
  have hle := mkN_le I i hi
  have h1 := compat k' hle
  have h2 := compat k hle
  rw [hk', h2] at h1
  rw [← h1]
  have := hu i
  rw [nhds_discrete, Filter.mem_pure] at this
  exact this

theorem dense_iota : DenseRange iota := by
  intro k
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨N, hN⟩ := nbhd_basic k U hU
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (k.1 N)
  exact ⟨iota x, hN _ hx, x, rfl⟩

theorem nbhd_zero (U : Set Khat) (hU : U ∈ nhds (0 : Khat)) :
    ∃ N : AddSubgroup V, N.FiniteIndex ∧ ∀ x ∈ N, iota x ∈ U := by
  obtain ⟨M, hM⟩ := nbhd_basic 0 U hU
  refine ⟨M.toAddSubgroup, M.isFiniteIndex', fun x hx => hM _ ?_⟩
  show (QuotientAddGroup.mk x : V ⧸ M.toAddSubgroup) = 0
  exact (QuotientAddGroup.eq_zero_iff x).mpr hx

theorem continuous_evalS (s : ℕ → ZMod 2) : Continuous (evalS s : Khat → ZMod 2) := by
  have hp : Continuous (fun k : Khat => k.1 (NS s)) :=
    (continuous_apply (NS s)).comp continuous_subtype_val
  exact Continuous.comp (g := ⇑(QuotientAddGroup.lift (NS s).toAddSubgroup (phiOf s)
    (fun x hx => hx))) continuous_of_discreteTopology hp

theorem evalS_iota (s : ℕ → ZMod 2) (x : V) : evalS s (iota x) = phiOf s x := rfl

theorem shift_prop (f : Khat → ZMod 2) (hf : f ∈ Aprime) :
    ∃ L : Khat →+ ZMod 2, Continuous L ∧ ∀ t k, f (t + k) = f t + L k := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with hf | hf
    · simp only [Set.mem_singleton_iff] at hf
      subst hf
      exact ⟨0, continuous_const, fun t k => by simp⟩
    · obtain ⟨s, rfl⟩ := hf
      exact ⟨evalS s, continuous_evalS s, fun t k => map_add _ _ _⟩
  | zero => exact ⟨0, continuous_const, fun t k => by simp⟩
  | add f g _ _ ihf ihg =>
    obtain ⟨L1, h1, e1⟩ := ihf
    obtain ⟨L2, h2, e2⟩ := ihg
    refine ⟨L1 + L2, Continuous.comp (g := fun p : ZMod 2 × ZMod 2 => p.1 + p.2)
      continuous_of_discreteTopology (h1.prodMk h2), fun t k => ?_⟩
    simp only [Pi.add_apply, AddMonoidHom.add_apply, e1, e2]; ring
  | smul a f _ ih =>
    obtain ⟨L1, h1, e1⟩ := ih
    refine ⟨a • L1, Continuous.comp (g := fun y : ZMod 2 => a * y)
      continuous_of_discreteTopology h1, fun t k => ?_⟩
    simp only [Pi.smul_apply, AddMonoidHom.smul_apply, e1, smul_eq_mul]; ring

theorem open_stab (f : ↥Aprime) : IsOpen {k | rhoAprime k f = f} := by
  obtain ⟨L, hL, e⟩ := shift_prop f.1 f.2
  have : {k | rhoAprime k f = f} = L ⁻¹' {0} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      have h1 := congrArg (fun g : ↥Aprime => g.1 0) h
      simp only [rhoAprime, e] at h1
      simpa using h1
    · intro h
      apply Subtype.ext
      funext t
      show f.1 (t + k) = f.1 t
      rw [e, h, add_zero]
  rw [this]
  exact (isOpen_discrete _).preimage hL

end OMA.X161149
namespace OMA.X161149

open OMA.S_mo_161149

theorem c0_add_left (x x' y : V) : c0 (x + x') y = c0 x y + c0 x' y := by
  unfold c0
  exact Finsupp.sum_add_index' (fun i => by simp) (fun i a b => by ring)

theorem c0_add_right (x y y' : V) : c0 x (y + y') = c0 x y + c0 x y' := by
  unfold c0
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro i _
  simp only [Finsupp.add_apply]
  split_ifs <;> ring

theorem c0_single (i : ℕ) (a : ZMod 2) (y : V) :
    c0 (Finsupp.single i a) y = a * (if Even i then y (i + 1) else 0) := by
  unfold c0
  exact Finsupp.sum_single_index (by simp)

theorem V_neg (v : V) : -v = v := by
  ext n
  simp only [Finsupp.neg_apply]
  exact ZMod.neg_eq_self_mod_two _

theorem cocycle_c0 : Cocycle2 (fun _ a => a) c0 := by
  intro x y z
  show c0 y z - c0 (x + y) z + c0 x (y + z) - c0 x y = 0
  rw [c0_add_left, c0_add_right]; ring

theorem key_pair (N : AddSubgroup V) (hN : N.FiniteIndex) :
    ∃ x ∈ N, ∃ y ∈ N, c0 x y ≠ c0 y x := by
  haveI : Finite (V ⧸ N) := AddSubgroup.finite_quotient_of_finiteIndex
  let e : ℕ → V := fun n => Finsupp.single n 1
  let F : ℕ → (V ⧸ N) × (V ⧸ N) := fun n =>
    ((QuotientAddGroup.mk (e (2 * n)) : V ⧸ N), (QuotientAddGroup.mk (e (2 * n + 1)) : V ⧸ N))
  obtain ⟨p, hp⟩ := Finite.exists_infinite_fiber F
  have hS : (F ⁻¹' {p}).Infinite := Set.infinite_coe_iff.mp hp
  obtain ⟨i, hi, -⟩ := hS.exists_gt 0
  obtain ⟨j, hj, hij⟩ := hS.exists_gt i
  obtain ⟨k, hk, hjk⟩ := hS.exists_gt j
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hi hj hk
  have mem_of : ∀ a b : V, (QuotientAddGroup.mk a : V ⧸ N) = QuotientAddGroup.mk b → a + b ∈ N := by
    intro a b h
    rw [QuotientAddGroup.eq] at h
    rwa [V_neg] at h
  have hx : e (2 * i) + e (2 * j) ∈ N := mem_of _ _ (by
    have h1 := congrArg Prod.fst hi
    have h2 := congrArg Prod.fst hj
    exact h1.trans h2.symm)
  have hy : e (2 * i + 1) + e (2 * k + 1) ∈ N := mem_of _ _ (by
    have h1 := congrArg Prod.snd hi
    have h2 := congrArg Prod.snd hk
    exact h1.trans h2.symm)
  refine ⟨_, hx, _, hy, ?_⟩
  simp only [e, c0_add_left, c0_single, Finsupp.add_apply, Finsupp.single_apply]
  have e1 : Even (2 * i) := even_two_mul i
  have e2 : Even (2 * j) := even_two_mul j
  have o1 : ¬ Even (2 * i + 1) := by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one i
  have o2 : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one k
  rw [if_pos e1, if_pos e2, if_neg o1, if_neg o2]
  have a1 : (2 * i + 1 = 2 * i + 1) := rfl
  have a2 : ¬ (2 * k + 1 = 2 * i + 1) := by omega
  have a3 : ¬ (2 * i + 1 = 2 * j + 1) := by omega
  have a4 : ¬ (2 * k + 1 = 2 * j + 1) := by omega
  simp only [a2, a3, a4, if_true, if_false]
  decide

theorem part_d (B : Type) [AddCommGroup B] [Finite B] (ρ : Khat → B → B)
      (hρ : IsFinCont B ρ) (i : ZMod 2 →+ B) (hi : Function.Injective i)
      (_hfix : ∀ k a, ρ k (i a) = i a) :
      ¬ Coboundary2 (fun x b => ρ (iota x) b) (fun x y => i (c0 x y)) := by
  rintro ⟨b, hb⟩
  have hNb : ∀ β : B, ∃ N : AddSubgroup V, N.FiniteIndex ∧ ∀ x ∈ N, ρ (iota x) β = β := by
    intro β
    have hU : {k | ρ k β = β} ∈ nhds (0 : Khat) :=
      (hρ.2.2.2 β).mem_nhds (hρ.1 β)
    exact nbhd_zero _ hU
  choose Nf hNf1 hNf2 using hNb
  let N := ⨅ β, Nf β
  have hN : N.FiniteIndex := AddSubgroup.finiteIndex_iInf hNf1
  obtain ⟨x, hx, y, hy, hxy⟩ := key_pair N hN
  have fix : ∀ z ∈ N, ∀ β, ρ (iota z) β = β := by
    intro z hz β
    exact hNf2 β z (AddSubgroup.mem_iInf.mp hz β)
  apply hxy
  apply hi
  have h1 := hb x y
  have h2 := hb y x
  simp only at h1 h2
  rw [fix x hx] at h1
  rw [fix y hy] at h2
  rw [h1, h2, add_comm y x]; abel

theorem part_e (z : Khat → Khat → ZMod 2) (hz : Continuous (fun p : Khat × Khat => z p.1 p.2))
      (_hc : Cocycle2 (fun _ a => a) z) :
      ¬ Coboundary2 (fun _ a => a) (fun x y => c0 x y - z (iota x) (iota y)) := by
  rintro ⟨b, hb⟩
  have hW : {p : Khat × Khat | z p.1 p.2 = z 0 0} ∈ nhds ((0 : Khat), (0 : Khat)) := by
    have ho : IsOpen {p : Khat × Khat | z p.1 p.2 = z 0 0} :=
      (isOpen_discrete {z 0 0}).preimage hz
    exact ho.mem_nhds rfl
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hW
  obtain ⟨t1, ht1, t2, ht2, hsub⟩ := hW
  obtain ⟨N, hN, hNU⟩ := nbhd_zero (t1 ∩ t2) (Filter.inter_mem ht1 ht2)
  obtain ⟨x, hx, y, hy, hxy⟩ := key_pair N hN
  have zc : ∀ u ∈ N, ∀ w ∈ N, z (iota u) (iota w) = z 0 0 := by
    intro u hu w hw
    exact hsub (Set.mk_mem_prod (hNU u hu).1 (hNU w hw).2)
  apply hxy
  have h1 := hb x y
  have h2 := hb y x
  simp only at h1 h2
  rw [zc x hx y hy] at h1
  rw [zc y hy x hx, add_comm y x] at h2
  have : c0 x y - z 0 0 = c0 y x - z 0 0 := by rw [h1, h2]; abel
  simpa using this

end OMA.X161149
namespace OMA.X161149

open OMA.S_mo_161149

theorem phiOf_single (s : ℕ → ZMod 2) (i : ℕ) (a : ZMod 2) :
    phiOf s (Finsupp.single i a) = a * s i := by
  show Finsupp.sum (Finsupp.single i a) (fun j xj => xj * s j) = _
  exact Finsupp.sum_single_index (by simp)

theorem phiOf_add_s (s s' : ℕ → ZMod 2) (x : V) :
    phiOf (s + s') x = phiOf s x + phiOf s' x := by
  show Finsupp.sum x (fun j xj => xj * (s + s') j) =
    Finsupp.sum x (fun j xj => xj * s j) + Finsupp.sum x (fun j xj => xj * s' j)
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro i _
  simp only [Pi.add_apply]; ring

theorem evalS_eq (s : ℕ → ZMod 2) (t : Khat) (N : FiniteIndexNormalAddSubgroup V)
    (h : N ≤ NS s) (x : V) (hx : t.1 N = QuotientAddGroup.mk x) : evalS s t = phiOf s x := by
  show QuotientAddGroup.lift (NS s).toAddSubgroup (phiOf s) (fun x hx => hx) (t.1 (NS s)) = _
  rw [← compat t h, hx]
  rfl

theorem evalS_add_s (s s' : ℕ → ZMod 2) (t : Khat) :
    evalS (s + s') t = evalS s t + evalS s' t := by
  let N := NS s ⊓ NS s' ⊓ NS (s + s')
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (t.1 N)
  have h1 : N ≤ NS s := le_trans inf_le_left inf_le_left
  have h2 : N ≤ NS s' := le_trans inf_le_left inf_le_right
  have h3 : N ≤ NS (s + s') := inf_le_right
  rw [evalS_eq s t N h1 x hx.symm, evalS_eq s' t N h2 x hx.symm,
    evalS_eq (s + s') t N h3 x hx.symm, phiOf_add_s]

theorem evalS_mem (s : ℕ → ZMod 2) : (evalS s : Khat → ZMod 2) ∈ Aprime :=
  Submodule.subset_span (Or.inr ⟨s, rfl⟩)

theorem const_mem (a : ZMod 2) : (fun _ : Khat => a) ∈ Aprime := (iA a).2

theorem additive_zero (f : V → ZMod 2) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hs : ∀ i, f (Finsupp.single i 1) = 0) : ∀ x, f x = 0 := by
  have h0 : f 0 = 0 := by
    have := hadd 0 0
    simp only [add_zero] at this
    have h2 : f 0 + f 0 - f 0 = f 0 - f 0 := by rw [← this]
    simpa using h2
  let F : V →+ ZMod 2 := AddMonoidHom.mk' f hadd
  have hF : F = 0 := by
    apply Finsupp.addHom_ext
    intro i a
    fin_cases a
    · show f (Finsupp.single i 0) = 0
      rw [Finsupp.single_zero]; exact h0
    · exact hs i
  intro x
  exact congrArg (fun G : V →+ ZMod 2 => G x) hF

theorem part_f (φ : V → ZMod 2) (hφ : ∀ x y, φ (x + y) = φ x + φ y) :
    ∃ f : ↥Aprime, ∀ x, rhoAprime (iota x) f = f + iA (φ x) := by
  let s : ℕ → ZMod 2 := fun n => φ (Finsupp.single n 1)
  have key : ∀ x, φ x = phiOf s x := by
    have := additive_zero (fun x => φ x - phiOf s x)
      (fun x y => by simp only [hφ, map_add]; ring)
      (fun i => by simp only [phiOf_single, s, one_mul, sub_self])
    intro x
    exact sub_eq_zero.mp (this x)
  refine ⟨⟨evalS s, evalS_mem s⟩, fun x => ?_⟩
  apply Subtype.ext
  funext t
  show evalS s (t + iota x) = evalS s t + φ x
  rw [map_add, evalS_iota, key]

end OMA.X161149
namespace OMA.X161149

open OMA.S_mo_161149

theorem V_add_self (v : V) : v + v = 0 := by
  ext n
  simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply]
  generalize v n = a
  revert a; decide

theorem Z2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

theorem Z2_neg (a : ZMod 2) : -a = a := ZMod.neg_eq_self_mod_two a

/-- Conditions for a cocycle to define an elementary abelian 2-group extension. -/
structure Good (c : V → V → ZMod 2) : Prop where
  coc : ∀ x y z, c y z - c (x + y) z + c x (y + z) - c x y = 0
  symm : ∀ x y, c x y = c y x
  zero : c 0 0 = 0
  diag : ∀ x, c x x = 0

theorem Good.zero_left {c : V → V → ZMod 2} (h : Good c) (y : V) : c 0 y = 0 := by
  have := h.coc 0 0 y
  simp only [zero_add, h.zero] at this
  linear_combination this

theorem Good.zero_right {c : V → V → ZMod 2} (h : Good c) (y : V) : c y 0 = 0 := by
  rw [h.symm]; exact h.zero_left y

structure ExtE (c : V → V → ZMod 2) where
  v : V
  a : ZMod 2

noncomputable instance (c : V → V → ZMod 2) : Add (ExtE c) := ⟨fun p q => ⟨p.v + q.v, p.a + q.a + c p.v q.v⟩⟩
noncomputable instance (c : V → V → ZMod 2) : Zero (ExtE c) := ⟨⟨0, 0⟩⟩
instance (c : V → V → ZMod 2) : Neg (ExtE c) := ⟨fun p => p⟩

theorem ExtE.ext' {c : V → V → ZMod 2} (p q : ExtE c) (h1 : p.v = q.v) (h2 : p.a = q.a) : p = q := by
  cases p; cases q; simp only at h1 h2; subst h1; subst h2; rfl

theorem ExtE.add_v {c : V → V → ZMod 2} (p q : ExtE c) : (p + q).v = p.v + q.v := rfl
theorem ExtE.add_a {c : V → V → ZMod 2} (p q : ExtE c) : (p + q).a = p.a + q.a + c p.v q.v := rfl

noncomputable abbrev extACG (c : V → V → ZMod 2) (h : Good c) : AddCommGroup (ExtE c) where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  add_assoc p q r := by
    apply ExtE.ext'
    · show p.v + q.v + r.v = p.v + (q.v + r.v); rw [add_assoc]
    · show p.a + q.a + c p.v q.v + r.a + c (p.v + q.v) r.v =
        p.a + (q.a + r.a + c q.v r.v) + c p.v (q.v + r.v)
      linear_combination (-1 : ZMod 2) * h.coc p.v q.v r.v
  zero_add p := by
    apply ExtE.ext'
    · show 0 + p.v = p.v; rw [zero_add]
    · show 0 + p.a + c 0 p.v = p.a; rw [h.zero_left]; ring
  add_zero p := by
    apply ExtE.ext'
    · show p.v + 0 = p.v; rw [add_zero]
    · show p.a + 0 + c p.v 0 = p.a; rw [h.zero_right]; ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel p := by
    apply ExtE.ext'
    · show p.v + p.v = 0; exact V_add_self _
    · show p.a + p.a + c p.v p.v = 0; rw [h.diag, Z2_add_self]; ring
  add_comm p q := by
    apply ExtE.ext'
    · show p.v + q.v = q.v + p.v; rw [add_comm]
    · show p.a + q.a + c p.v q.v = q.a + p.a + c q.v p.v; rw [h.symm]; ring

theorem split_good (c : V → V → ZMod 2) (h : Good c) :
    ∃ a : V → ZMod 2, ∀ x y, c x y = a y - a (x + y) + a x := by
  letI := extACG c h
  letI : Module (ZMod 2) (ExtE c) := AddCommGroup.zmodModule (n := 2) (fun p => by
    rw [two_nsmul]
    apply ExtE.ext'
    · show p.v + p.v = 0; exact V_add_self _
    · show p.a + p.a + c p.v p.v = 0; rw [h.diag, Z2_add_self]; ring)
  let π : ExtE c →+ V := { toFun := ExtE.v, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let πl : ExtE c →ₗ[ZMod 2] V := π.toZModLinearMap 2
  have hπ : ∀ p, πl p = p.v := fun _ => rfl
  have hr : LinearMap.range πl = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro x
    exact ⟨⟨x, 0⟩, rfl⟩
  obtain ⟨g, hg⟩ := πl.exists_rightInverse_of_surjective hr
  have hgv : ∀ x, (g x).v = x := by
    intro x
    have := congrArg (fun f : V →ₗ[ZMod 2] V => f x) hg
    simpa [hπ] using this
  refine ⟨fun x => (g x).a, fun x y => ?_⟩
  have h1 : (g (x + y)).a = (g x).a + (g y).a + c x y := by
    rw [map_add]
    show (g x + g y).a = _
    rw [ExtE.add_a, hgv, hgv]
  simp only
  rw [h1]
  generalize (g x).a = p
  generalize (g y).a = q
  generalize c x y = r
  revert p q r; decide

end OMA.X161149
namespace OMA.X161149

open OMA.S_mo_161149

noncomputable def eb (n : ℕ) : V := Finsupp.single n 1

def omg (c : V → V → ZMod 2) (x y : V) : ZMod 2 := c x y - c y x

open Classical in
noncomputable def betaC (c : V → V → ZMod 2) (n j : ℕ) : ZMod 2 :=
  if n < j then omg c (eb n) (eb j) else if n = j then c (eb n) (eb n) - c 0 0 else 0

noncomputable def sB (c : V → V → ZMod 2) (y : V) : ℕ → ZMod 2 :=
  fun n => Finsupp.sum y (fun j yj => yj * betaC c n j)

noncomputable def Bf (c : V → V → ZMod 2) (x y : V) : ZMod 2 := phiOf (sB c y) x

noncomputable def cpr (c : V → V → ZMod 2) (x y : V) : ZMod 2 := c x y - Bf c x y - c 0 0

theorem sB_add (c : V → V → ZMod 2) (y y' : V) : sB c (y + y') = sB c y + sB c y' := by
  funext n
  show Finsupp.sum (y + y') (fun j yj => yj * betaC c n j) =
    Finsupp.sum y (fun j yj => yj * betaC c n j) + Finsupp.sum y' (fun j yj => yj * betaC c n j)
  exact Finsupp.sum_add_index' (fun i => by simp) (fun i a b => by ring)

theorem Bf_add_left (c : V → V → ZMod 2) (x x' y : V) : Bf c (x + x') y = Bf c x y + Bf c x' y :=
  map_add _ _ _

theorem Bf_add_right (c : V → V → ZMod 2) (x y y' : V) : Bf c x (y + y') = Bf c x y + Bf c x y' := by
  unfold Bf; rw [sB_add, phiOf_add_s]

theorem Bf_single (c : V → V → ZMod 2) (i j : ℕ) : Bf c (eb i) (eb j) = betaC c i j := by
  unfold Bf eb
  rw [phiOf_single, one_mul]
  show Finsupp.sum (Finsupp.single j (1 : ZMod 2)) (fun j yj => yj * betaC c i j) = _
  rw [Finsupp.sum_single_index (by simp), one_mul]

theorem Bf_zero_left (c : V → V → ZMod 2) (y : V) : Bf c 0 y = 0 := map_zero _

theorem omg_add_left (c : V → V → ZMod 2) (hc : ∀ x y z, c y z - c (x + y) z + c x (y + z) - c x y = 0)
    (x y z : V) : omg c (x + y) z = omg c x z + omg c y z := by
  unfold omg
  have d1 := hc x y z
  have d2 := hc z x y
  have d3 := hc x z y
  rw [add_comm z x] at d2
  rw [add_comm z y] at d3
  linear_combination -d1 - d2 + d3

theorem omg_add_right (c : V → V → ZMod 2) (hc : ∀ x y z, c y z - c (x + y) z + c x (y + z) - c x y = 0)
    (x y z : V) : omg c x (y + z) = omg c x y + omg c x z := by
  have := omg_add_left c hc y z x
  unfold omg at *
  linear_combination -this

theorem diag_add (c : V → V → ZMod 2) (hc : ∀ x y z, c y z - c (x + y) z + c x (y + z) - c x y = 0)
    (hs : ∀ x y, c x y = c y x) (h0 : ∀ y, c 0 y = 0) (x y : V) :
    c (x + y) (x + y) = c x x + c y y := by
  have e1 := hc x y (x + y)
  have hyS : y + (x + y) = x := by rw [add_comm x y, ← add_assoc, V_add_self, zero_add]
  rw [hyS] at e1
  have e3 := hc y y x
  rw [V_add_self, h0, add_comm y x, hs y x] at e3
  have : c (x + y) (x + y) = c y y + c x x - 2 * c x y := by linear_combination -e1 + e3
  rw [this]
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2]; ring

theorem good_cpr (c : V → V → ZMod 2) (hc : ∀ x y z, c y z - c (x + y) z + c x (y + z) - c x y = 0) :
    Good (cpr c) := by
  have coc : ∀ x y z, cpr c y z - cpr c (x + y) z + cpr c x (y + z) - cpr c x y = 0 := by
    intro x y z
    unfold cpr
    rw [Bf_add_left, Bf_add_right]
    linear_combination hc x y z
  have z0 : cpr c 0 0 = 0 := by unfold cpr; rw [Bf_zero_left]; ring
  -- antisymmetric part
  have Dadd_l : ∀ y x x', cpr c (x + x') y - cpr c y (x + x') =
      (cpr c x y - cpr c y x) + (cpr c x' y - cpr c y x') := by
    intro y x x'
    have := omg_add_left c hc x x' y
    unfold omg at this
    unfold cpr
    rw [Bf_add_left, Bf_add_right]
    linear_combination this
  have Dadd_r : ∀ x y y', cpr c x (y + y') - cpr c (y + y') x =
      (cpr c x y - cpr c y x) + (cpr c x y' - cpr c y' x) := by
    intro x y y'
    have := Dadd_l x y y'
    linear_combination -this
  have Dbasis : ∀ i j, cpr c (eb i) (eb j) - cpr c (eb j) (eb i) = 0 := by
    intro i j
    unfold cpr
    rw [Bf_single, Bf_single]
    unfold betaC
    rcases lt_trichotomy i j with hij | hij | hij
    · have h1 : ¬ j < i := by omega
      have h2 : j ≠ i := by omega
      simp only [hij, h1, h2, if_true, if_false]
      unfold omg; ring
    · subst hij; ring
    · have h1 : ¬ i < j := by omega
      have h2 : i ≠ j := by omega
      simp only [hij, h1, h2, if_true, if_false]
      unfold omg; ring
  have symm : ∀ x y, cpr c x y = cpr c y x := by
    intro x y
    have hx : ∀ y, ∀ x, cpr c x y - cpr c y x = 0 := by
      intro y
      refine additive_zero (fun x => cpr c x y - cpr c y x) (fun x x' => Dadd_l y x x') ?_
      intro i
      exact additive_zero (fun y => cpr c (Finsupp.single i 1) y - cpr c y (Finsupp.single i 1))
        (fun y y' => Dadd_r _ y y') (fun j => Dbasis i j) y
    exact sub_eq_zero.mp (hx y x)
  have h0l : ∀ y, cpr c 0 y = 0 := by
    intro y
    have := coc 0 0 y
    simp only [zero_add, z0] at this
    linear_combination this
  have diag : ∀ x, cpr c x x = 0 := by
    refine additive_zero (fun x => cpr c x x) (fun x y => diag_add (cpr c) coc symm h0l x y) ?_
    intro i
    show cpr c (eb i) (eb i) = 0
    unfold cpr
    rw [Bf_single]
    unfold betaC
    simp only [lt_irrefl, if_false, if_true]
    ring
  exact ⟨coc, symm, z0, diag⟩

theorem part_g (c : V → V → ZMod 2) (hc2 : Cocycle2 (fun _ a => a) c) :
    Coboundary2 (fun x f => rhoAprime (iota x) f) (fun x y => iA (c x y)) := by
  have hc : ∀ x y z, c y z - c (x + y) z + c x (y + z) - c x y = 0 := hc2
  obtain ⟨a, ha⟩ := split_good (cpr c) (good_cpr c hc)
  let b : V → ↥Aprime := fun y =>
    ⟨fun t => a y + c 0 0 + evalS (sB c y) t, Aprime.add_mem (const_mem (a y + c 0 0)) (evalS_mem (sB c y))⟩
  refine ⟨b, fun x y => ?_⟩
  apply Subtype.ext
  funext t
  show c x y = (a y + c 0 0 + evalS (sB c y) (t + iota x)) - (a (x + y) + c 0 0 + evalS (sB c (x + y)) t)
    + (a x + c 0 0 + evalS (sB c x) t)
  rw [map_add, evalS_iota, sB_add, evalS_add_s]
  have h := ha x y
  unfold cpr Bf at h
  linear_combination h

end OMA.X161149

theorem OMA.solution : type_of% @OMA.S_mo_161149.main :=
  ⟨OMA.X161149.dense_iota, OMA.X161149.open_stab, OMA.X161149.cocycle_c0,
   fun B _ _ ρ hρ i hi hfix => OMA.X161149.part_d B ρ hρ i hi hfix,
   fun z hz hc => OMA.X161149.part_e z hz hc,
   fun φ hφ => OMA.X161149.part_f φ hφ,
   fun c hc => OMA.X161149.part_g c hc⟩
