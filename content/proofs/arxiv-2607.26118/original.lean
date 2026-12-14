import OMAStatements.S_arxiv_2607_26118
import Mathlib

/-!
Disproof of Boix and Lima-Pereira, Question 5.1 (local BEH Tor length inequality).

Counterexample: R = Q[x0,x1,x2,x3] localized at (x0,x1,x2,x3), n = k = i = 4,
I = (x0^2, x0x1, x1^2, x2x3, x0x3, x1x2, x0x2 - x3^2, x1x3 - x2^2) (contains the regular
sequence x0^2, x1^2, x2^3, x3^3), J = (x2, x3, x0^2, x1^2).  Then length R/(I+J) >= 3 while
length Tor_4(R/I, R/J) <= length (0 :_{R/I} J) <= 2, computed with the Koszul resolution of R/J.
-/
section KoszulPart
/-!
Koszul complexes as iterated cones, with exactness for weakly regular sequences.
`Cx M` is a chain complex `... → Xs 1 → Xs 0 → M` (degree 0 is `M`).
-/

open CategoryTheory


namespace Koszul26118

variable {T : Type} [CommRing T]

structure Cx (M : ModuleCat.{0} T) where
  Xs : ℕ → ModuleCat.{0} T
  d0 : Xs 0 ⟶ M
  d : ∀ i, Xs (i + 1) ⟶ Xs i
  sq0 : ∀ y, d0.hom ((d 0).hom y) = 0
  sq : ∀ i y, (d i).hom ((d (i + 1)).hom y) = 0

variable {M : ModuleCat.{0} T}

noncomputable def base (M : ModuleCat.{0} T) : Cx M where
  Xs := fun _ => ModuleCat.of T PUnit
  d0 := 0
  d := fun _ => 0
  sq0 := by intro y; rfl
  sq := by intro i y; rfl

def coneXs (K : Cx M) : ℕ → ModuleCat.{0} T
  | 0 => ModuleCat.of T (K.Xs 0 × M)
  | i + 1 => ModuleCat.of T (K.Xs (i + 1) × K.Xs i)

noncomputable def coneD0 (K : Cx M) (f : T) : coneXs K 0 ⟶ M :=
  ModuleCat.ofHom (LinearMap.coprod K.d0.hom (f • LinearMap.id))

noncomputable def coneD (K : Cx M) (f : T) : ∀ i, coneXs K (i + 1) ⟶ coneXs K i
  | 0 => ModuleCat.ofHom (LinearMap.prod
      (LinearMap.coprod (K.d 0).hom (f • LinearMap.id))
      (-(K.d0.hom ∘ₗ LinearMap.snd T _ _)))
  | i + 1 => ModuleCat.ofHom (LinearMap.prod
      (LinearMap.coprod (K.d (i + 1)).hom (f • LinearMap.id))
      (-((K.d i).hom ∘ₗ LinearMap.snd T _ _)))

theorem coneD0_apply (K : Cx M) (f : T) (a : K.Xs 0) (b : M) :
    (coneD0 K f).hom ((a, b) : K.Xs 0 × M) = K.d0.hom a + f • b := rfl

theorem coneD_zero_apply (K : Cx M) (f : T) (a : K.Xs 1) (b : K.Xs 0) :
    (coneD K f 0).hom ((a, b) : K.Xs 1 × K.Xs 0) =
      (((K.d 0).hom a + f • b, -(K.d0.hom b)) : K.Xs 0 × M) := rfl

theorem coneD_succ_apply (K : Cx M) (f : T) (i : ℕ) (a : K.Xs (i + 2)) (b : K.Xs (i + 1)) :
    (coneD K f (i + 1)).hom ((a, b) : K.Xs (i + 2) × K.Xs (i + 1)) =
      (((K.d (i + 1)).hom a + f • b, -((K.d i).hom b)) : K.Xs (i + 1) × K.Xs i) := rfl

noncomputable def cone (K : Cx M) (f : T) : Cx M where
  Xs := coneXs K
  d0 := coneD0 K f
  d := coneD K f
  sq0 := by
    rintro (⟨a, b⟩ : K.Xs 1 × K.Xs 0)
    change (coneD0 K f).hom ((coneD K f 0).hom (a, b)) = 0
    rw [coneD_zero_apply, coneD0_apply]
    simp [K.sq0]
  sq := by
    intro i
    cases i with
    | zero =>
      rintro (⟨a, b⟩ : K.Xs 2 × K.Xs 1)
      change (coneD K f 0).hom ((coneD K f 1).hom (a, b)) = 0
      rw [coneD_succ_apply, coneD_zero_apply]
      simp [K.sq0, K.sq] <;> rfl
    | succ i =>
      rintro (⟨a, b⟩ : K.Xs (i + 3) × K.Xs (i + 2))
      change (coneD K f (i + 1)).hom ((coneD K f (i + 2)).hom (a, b)) = 0
      rw [coneD_succ_apply, coneD_succ_apply]
      simp [K.sq] <;> rfl

/-- Koszul complex: `kos M [f0, ..., fn] = cone (... (cone (base M) f0) ...) fn`. -/
noncomputable def kos (M : ModuleCat.{0} T) (rs : List T) : Cx M :=
  rs.foldl cone (base M)

/-- Exactness in positive degrees. -/
structure ExactPos (K : Cx M) : Prop where
  ex0 : ∀ y : K.Xs 0, K.d0.hom y = 0 → ∃ z : K.Xs 1, (K.d 0).hom z = y
  exS : ∀ i (y : K.Xs (i + 1)), (K.d i).hom y = 0 → ∃ z : K.Xs (i + 2), (K.d (i + 1)).hom z = y

theorem base_exactPos (M : ModuleCat.{0} T) : ExactPos (base M) where
  ex0 := fun _ _ => ⟨0, Subsingleton.elim (α := PUnit.{1}) _ _⟩
  exS := fun _ _ _ => ⟨0, Subsingleton.elim (α := PUnit.{1}) _ _⟩

theorem cone_exactPos (K : Cx M) (f : T) (hK : ExactPos K)
    (hreg : ∀ y : M, f • y ∈ LinearMap.range K.d0.hom → y ∈ LinearMap.range K.d0.hom) :
    ExactPos (cone K f) where
  ex0 := by
    rintro (⟨a, b⟩ : K.Xs 0 × M) h
    change (coneD0 K f).hom (a, b) = 0 at h
    rw [coneD0_apply] at h
    obtain ⟨e', he'⟩ := hreg b ⟨-a, by rw [map_neg]; exact neg_eq_of_add_eq_zero_right h⟩
    obtain ⟨c, hc⟩ := hK.ex0 (a + f • e') (by rw [map_add, map_smul, he', h])
    refine ⟨(show (cone K f).Xs 1 from ((c, -e') : K.Xs 1 × K.Xs 0)), ?_⟩
    change (coneD K f 0).hom (c, -e') = (a, b)
    rw [coneD_zero_apply, hc, map_neg, he', neg_neg, smul_neg, add_neg_cancel_right]
  exS := by
    intro i
    cases i with
    | zero =>
      rintro (⟨a, b⟩ : K.Xs 1 × K.Xs 0) h
      change (coneD K f 0).hom (a, b) = 0 at h
      rw [coneD_zero_apply] at h
      replace h : ((K.d 0).hom a + f • b, -(K.d0.hom b)) = (0 : K.Xs 0 × M) := h
      rw [Prod.mk_eq_zero, neg_eq_zero] at h
      obtain ⟨e', he'⟩ := hK.ex0 b h.2
      obtain ⟨c, hc⟩ := hK.exS 0 (a + f • e') (by rw [map_add, map_smul, he', h.1])
      refine ⟨(show (cone K f).Xs 2 from ((c, -e') : K.Xs 2 × K.Xs 1)), ?_⟩
      change (coneD K f 1).hom (c, -e') = (a, b)
      rw [coneD_succ_apply, hc, map_neg, he', neg_neg, smul_neg, add_neg_cancel_right]
    | succ i =>
      rintro (⟨a, b⟩ : K.Xs (i + 2) × K.Xs (i + 1)) h
      change (coneD K f (i + 1)).hom (a, b) = 0 at h
      rw [coneD_succ_apply] at h
      replace h : ((K.d (i + 1)).hom a + f • b, -((K.d i).hom b)) =
        (0 : K.Xs (i + 1) × K.Xs i) := h
      rw [Prod.mk_eq_zero, neg_eq_zero] at h
      obtain ⟨e', he'⟩ := hK.exS i b h.2
      obtain ⟨c, hc⟩ := hK.exS (i + 1) (a + f • e') (by rw [map_add, map_smul, he', h.1])
      refine ⟨(show (cone K f).Xs (i + 3) from ((c, -e') : K.Xs (i + 3) × K.Xs (i + 2))), ?_⟩
      change (coneD K f (i + 2)).hom (c, -e') = (a, b)
      rw [coneD_succ_apply, hc, map_neg, he', neg_neg, smul_neg, add_neg_cancel_right]

theorem cone_range (K : Cx M) (f : T) :
    LinearMap.range (cone K f).d0.hom =
      LinearMap.range K.d0.hom ⊔ (Ideal.span {f} • ⊤ : Submodule T M) := by
  rw [Submodule.ideal_span_singleton_smul]
  ext y
  constructor
  · rintro ⟨(⟨a, b⟩ : K.Xs 0 × M), rfl⟩
    change (coneD0 K f).hom (a, b) ∈ _
    rw [coneD0_apply]
    exact Submodule.add_mem_sup ⟨a, rfl⟩ (Submodule.smul_mem_pointwise_smul b f ⊤ trivial)
  · intro hy
    obtain ⟨u, ⟨a, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨b, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
    exact ⟨(show (cone K f).Xs 0 from ((a, b) : K.Xs 0 × M)), rfl⟩

theorem foldl_exact (rs : List T) : ∀ (K : Cx M) (N : Submodule T M), ExactPos K →
    LinearMap.range K.d0.hom = N →
    (∀ (i : ℕ) (h : i < rs.length) (y : M),
      rs[i] • y ∈ N ⊔ (Ideal.ofList (rs.take i) • ⊤ : Submodule T M) →
      y ∈ N ⊔ (Ideal.ofList (rs.take i) • ⊤ : Submodule T M)) →
    ExactPos (rs.foldl cone K) ∧
      LinearMap.range (rs.foldl cone K).d0.hom = N ⊔ (Ideal.ofList rs • ⊤ : Submodule T M) := by
  induction rs with
  | nil =>
    intro K N hK hN _
    refine ⟨hK, ?_⟩
    rw [Ideal.ofList_nil, Submodule.bot_smul, sup_bot_eq]
    exact hN
  | cons f rs ih =>
    intro K N hK hN hreg
    have h0 := hreg 0 (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, Ideal.ofList_nil, Submodule.bot_smul,
      sup_bot_eq] at h0
    have hK' : ExactPos (cone K f) := cone_exactPos K f hK (by rw [hN]; exact h0)
    have hN' : LinearMap.range (cone K f).d0.hom =
        N ⊔ (Ideal.span {f} • ⊤ : Submodule T M) := by
      rw [cone_range, hN]
    have key := ih (cone K f) _ hK' hN' (by
      intro i hi y hy
      have := hreg (i + 1) (by simp; omega) y
      simp only [List.getElem_cons_succ, List.take_succ_cons, Ideal.ofList_cons,
        Submodule.sup_smul, ← sup_assoc] at this
      exact this hy)
    rw [List.foldl_cons, Ideal.ofList_cons, Submodule.sup_smul, ← sup_assoc]
    exact key

theorem kos_exact (rs : List T) (hreg : RingTheory.Sequence.IsWeaklyRegular M rs) :
    ExactPos (kos M rs) ∧
      LinearMap.range (kos M rs).d0.hom = (Ideal.ofList rs • ⊤ : Submodule T M) := by
  have hb : LinearMap.range (base M).d0.hom = ⊥ := by
    ext y; simp [base]
  have := foldl_exact rs (base M) ⊥ (base_exactPos M) hb (by
    intro i hi y hy
    rw [RingTheory.Sequence.isWeaklyRegular_iff] at hreg
    have h := hreg i hi
    rw [bot_sup_eq] at hy ⊢
    have h2 : (Submodule.Quotient.mk y : M ⧸ (Ideal.ofList (rs.take i) • ⊤ : Submodule T M)) =
        0 := by
      apply h
      change rs[i] • (Submodule.Quotient.mk y :
        M ⧸ (Ideal.ofList (rs.take i) • ⊤ : Submodule T M)) = rs[i] • 0
      rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact hy
    exact (Submodule.Quotient.mk_eq_zero _).mp h2)
  rw [bot_sup_eq] at this
  exact this

end Koszul26118

end KoszulPart

section KoszulTorPart
/-! Top-degree computation for the Koszul complex on four elements. -/

open CategoryTheory TensorProduct


namespace Koszul26118

variable {T : Type} [CommRing T]

theorem cone_d_two {M : ModuleCat.{0} T} (K : Cx M) (f : T) (z : (cone K f).Xs 3) :
    ((cone K f).d 2).hom z = (((K.d 2).hom z.1 + f • z.2, -((K.d 1).hom z.2)) :
      K.Xs 2 × K.Xs 1) := rfl

theorem cone_d_one {M : ModuleCat.{0} T} (K : Cx M) (f : T) (z : (cone K f).Xs 2) :
    ((cone K f).d 1).hom z = (((K.d 1).hom z.1 + f • z.2, -((K.d 0).hom z.2)) :
      K.Xs 1 × K.Xs 0) := rfl

theorem cone_d_zero {M : ModuleCat.{0} T} (K : Cx M) (f : T) (z : (cone K f).Xs 1) :
    ((cone K f).d 0).hom z = (((K.d 0).hom z.1 + f • z.2, -(K.d0.hom z.2)) :
      K.Xs 0 × M) := rfl

theorem cone_d0' {M : ModuleCat.{0} T} (K : Cx M) (f : T) (z : (cone K f).Xs 0) :
    ((cone K f).d0).hom z = K.d0.hom z.1 + f • z.2 := rfl

theorem coneD_two {M : ModuleCat.{0} T} (K : Cx M) (f : T) (z : K.Xs 3 × K.Xs 2) :
    (coneD K f 2).hom z = (((K.d 2).hom z.1 + f • z.2, -((K.d 1).hom z.2)) :
      K.Xs 2 × K.Xs 1) := rfl

theorem coneD_one {M : ModuleCat.{0} T} (K : Cx M) (f : T) (z : K.Xs 2 × K.Xs 1) :
    (coneD K f 1).hom z = (((K.d 1).hom z.1 + f • z.2, -((K.d 0).hom z.2)) :
      K.Xs 1 × K.Xs 0) := rfl

theorem coneD_zero_apply' {M : ModuleCat.{0} T} (K : Cx M) (f : T) (z : K.Xs 1 × K.Xs 0) :
    (coneD K f 0).hom z = (((K.d 0).hom z.1 + f • z.2, -(K.d0.hom z.2)) : K.Xs 0 × M) := rfl

theorem coneD0_apply' {M : ModuleCat.{0} T} (K : Cx M) (f : T) (z : K.Xs 0 × M) :
    (coneD0 K f).hom z = K.d0.hom z.1 + f • z.2 := rfl

theorem cone_d_apply {M : ModuleCat.{0} T} (K : Cx M) (f : T) (i : ℕ)
    (z : (cone K f).Xs (i + 1)) : ((cone K f).d i).hom z = (coneD K f i).hom z := rfl

theorem cone_d0_apply {M : ModuleCat.{0} T} (K : Cx M) (f : T) (z : (cone K f).Xs 0) :
    ((cone K f).d0).hom z = (coneD0 K f).hom z := rfl

theorem base_d0 (M : ModuleCat.{0} T) : (base M).d0 = 0 := rfl
theorem base_d (M : ModuleCat.{0} T) (i : ℕ) : (base M).d i = 0 := rfl

variable (f0 f1 f2 f3 : T)

noncomputable abbrev L1 : Cx (ModuleCat.of T T) := cone (base (ModuleCat.of T T)) f0
noncomputable abbrev L2 : Cx (ModuleCat.of T T) := cone (L1 f0) f1
noncomputable abbrev L3 : Cx (ModuleCat.of T T) := cone (L2 f0 f1) f2
noncomputable abbrev L4 : Cx (ModuleCat.of T T) := cone (L3 f0 f1 f2) f3

theorem kos_eq_L4 : kos (ModuleCat.of T T) [f0, f1, f2, f3] = L4 f0 f1 f2 f3 := rfl

/-- coordinate of the top module -/
def phi : (L4 f0 f1 f2 f3).Xs 3 →ₗ[T] T where
  toFun z := z.2.2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pi0 : (L4 f0 f1 f2 f3).Xs 2 →ₗ[T] T where
  toFun w := w.2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pi1 : (L4 f0 f1 f2 f3).Xs 2 →ₗ[T] T where
  toFun w := w.2.2.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pi2 : (L4 f0 f1 f2 f3).Xs 2 →ₗ[T] T where
  toFun w := w.2.1.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pi3 : (L4 f0 f1 f2 f3).Xs 2 →ₗ[T] T where
  toFun w := w.1.2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem phi_apply (z : (L4 f0 f1 f2 f3).Xs 3) : phi f0 f1 f2 f3 z = z.2.2.2.2 := rfl

theorem pi3_d (z : (L4 f0 f1 f2 f3).Xs 3) :
    pi3 f0 f1 f2 f3 (((L4 f0 f1 f2 f3).d 2).hom z) = f3 * phi f0 f1 f2 f3 z := by
  show -(-(-(0 : T))) + f3 * z.2.2.2.2 = f3 * z.2.2.2.2
  simp

theorem pi2_d (z : (L4 f0 f1 f2 f3).Xs 3) :
    pi2 f0 f1 f2 f3 (((L4 f0 f1 f2 f3).d 2).hom z) = -(f2 * phi f0 f1 f2 f3 z) := by
  show -(-(-(0 : T)) + f2 * z.2.2.2.2) = -(f2 * z.2.2.2.2)
  simp

theorem pi1_d (z : (L4 f0 f1 f2 f3).Xs 3) :
    pi1 f0 f1 f2 f3 (((L4 f0 f1 f2 f3).d 2).hom z) = f1 * phi f0 f1 f2 f3 z := by
  show -(-(-(0 : T) + f1 * z.2.2.2.2)) = f1 * z.2.2.2.2
  simp

theorem pi0_d (z : (L4 f0 f1 f2 f3).Xs 3) :
    pi0 f0 f1 f2 f3 (((L4 f0 f1 f2 f3).d 2).hom z) = -(f0 * phi f0 f1 f2 f3 z) := by
  show -(-(-((0 : T) + f0 * z.2.2.2.2))) = -(f0 * z.2.2.2.2)
  simp
noncomputable def phiEquiv : (L4 f0 f1 f2 f3).Xs 3 ≃ₗ[T] T :=
  { phi f0 f1 f2 f3 with
    invFun := fun t => (show (L4 f0 f1 f2 f3).Xs 3 from (0, (0, (0, (0, t)))))
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem pi_comp_d (p : (L4 f0 f1 f2 f3).Xs 2 →ₗ[T] T) (c : T)
    (hp : ∀ z, p (((L4 f0 f1 f2 f3).d 2).hom z) = c * phi f0 f1 f2 f3 z) :
    p ∘ₗ ((L4 f0 f1 f2 f3).d 2).hom = c • phi f0 f1 f2 f3 := by
  ext z
  simp [hp]

theorem ker_le_tors (N : Type) [AddCommGroup N] [Module T N] :
    Module.length T (LinearMap.ker (LinearMap.lTensor N ((L4 f0 f1 f2 f3).d 2).hom)) ≤
      Module.length T (Submodule.torsionBySet T N ({f0, f1, f2, f3} : Set T)) := by
  set d := ((L4 f0 f1 f2 f3).d 2).hom with hd
  let Φ : N ⊗[T] (L4 f0 f1 f2 f3).Xs 3 →ₗ[T] N :=
    (TensorProduct.rid T N).toLinearMap ∘ₗ LinearMap.lTensor N (phi f0 f1 f2 f3)
  have hΦinj : Function.Injective Φ := by
    have e : LinearMap.lTensor N (phi f0 f1 f2 f3) =
        (LinearEquiv.lTensor N (phiEquiv f0 f1 f2 f3)).toLinearMap := rfl
    change Function.Injective ((TensorProduct.rid T N).toLinearMap ∘ₗ
      LinearMap.lTensor N (phi f0 f1 f2 f3))
    rw [e, LinearMap.coe_comp]
    exact (TensorProduct.rid T N).injective.comp (LinearEquiv.lTensor N _).injective
  have key : ∀ (p : (L4 f0 f1 f2 f3).Xs 2 →ₗ[T] T) (c : T), p ∘ₗ d = c • phi f0 f1 f2 f3 →
      ∀ z ∈ LinearMap.ker (LinearMap.lTensor N d), c • Φ z = 0 := by
    intro p c hp z hz
    have h1 : (TensorProduct.rid T N).toLinearMap ∘ₗ
        (LinearMap.lTensor N p ∘ₗ LinearMap.lTensor N d) = c • Φ := by
      rw [← LinearMap.lTensor_comp, hp, LinearMap.lTensor_smul, LinearMap.comp_smul]
    have h2 := congrArg (fun g => g z) h1
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h2
    rw [← h2, LinearMap.mem_ker.mp hz, map_zero, map_zero]
  have k3 := key _ _ (pi_comp_d f0 f1 f2 f3 _ _ (pi3_d f0 f1 f2 f3))
  have k2 := key _ _ (pi_comp_d f0 f1 f2 f3 _ (-f2) (fun z => by rw [pi2_d]; ring))
  have k1 := key _ _ (pi_comp_d f0 f1 f2 f3 _ _ (pi1_d f0 f1 f2 f3))
  have k0 := key _ _ (pi_comp_d f0 f1 f2 f3 _ (-f0) (fun z => by rw [pi0_d]; ring))
  let g : LinearMap.ker (LinearMap.lTensor N d) →ₗ[T]
      Submodule.torsionBySet T N ({f0, f1, f2, f3} : Set T) :=
    LinearMap.codRestrict _ (Φ ∘ₗ (LinearMap.ker (LinearMap.lTensor N d)).subtype) (by
      intro z
      rw [Submodule.mem_torsionBySet_iff]
      rintro ⟨a, ha⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      simp only [LinearMap.comp_apply, Submodule.coe_subtype]
      rcases ha with rfl | rfl | rfl | rfl
      · have := k0 z z.2; rwa [neg_smul, neg_eq_zero] at this
      · exact k1 z z.2
      · have := k2 z z.2; rwa [neg_smul, neg_eq_zero] at this
      · exact k3 z z.2)
  refine Module.length_le_of_injective g ?_
  intro a b hab
  apply Subtype.ext
  apply hΦinj
  have := congrArg Subtype.val hab
  simpa [g] using this

end Koszul26118

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory


namespace Koszul26118

variable {T : Type} [CommRing T]

section
variable {M : ModuleCat.{0} T}

def cxX (K : Cx M) : ℕ → ModuleCat.{0} T
  | 0 => M
  | i + 1 => K.Xs i

def cxD (K : Cx M) : ∀ n, cxX K (n + 1) ⟶ cxX K n
  | 0 => K.d0
  | i + 1 => K.d i

lemma cxD_sq (K : Cx M) : ∀ n, cxD K (n + 1) ≫ cxD K n = 0
  | 0 => ModuleCat.hom_ext (LinearMap.ext fun y => K.sq0 y)
  | i + 1 => ModuleCat.hom_ext (LinearMap.ext fun y => K.sq i y)

noncomputable def toCC (K : Cx M) : ChainComplex (ModuleCat.{0} T) ℕ :=
  ChainComplex.of (cxX K) (cxD K) (cxD_sq K)

lemma toCC_d (K : Cx M) (n : ℕ) : (toCC K).d (n + 1) n = cxD K n :=
  ChainComplex.of_d _ _ n

lemma toCC_exactAt (K : Cx M) (hK : ExactPos K) (n : ℕ) : (toCC K).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro y hy
  change ((toCC K).d (n + 1) n).hom y = 0 at hy
  change ∃ x, ((toCC K).d (n + 1 + 1) (n + 1)).hom x = y
  rw [toCC_d] at hy
  rw [toCC_d]
  cases n with
  | zero => exact hK.ex0 y hy
  | succ n => exact hK.exS n y hy

lemma foldl_proj (rs : List T) : ∀ (K : Cx M), Module.Projective T M →
    (∀ i, Module.Projective T (K.Xs i)) → ∀ i, Module.Projective T ((rs.foldl cone K).Xs i) := by
  induction rs with
  | nil => intro K _ hK; exact hK
  | cons f rs ih =>
    intro K hM hK
    apply ih (cone K f) hM
    intro i
    cases i with
    | zero =>
      have := hK 0
      change Module.Projective T (K.Xs 0 × M)
      infer_instance
    | succ i =>
      have := hK (i + 1)
      have := hK i
      change Module.Projective T (K.Xs (i + 1) × K.Xs i)
      infer_instance

end

lemma kos_proj (rs : List T) (i : ℕ) :
    Module.Projective T ((kos (ModuleCat.of T T) rs).Xs i) :=
  foldl_proj rs _ (show Module.Projective T T from inferInstance)
    (fun _ => show Module.Projective T PUnit from inferInstance) i

lemma cx_projective (rs : List T) :
    ∀ n, Projective ((toCC (kos (ModuleCat.of T T) rs)).X n)
  | 0 => by
    change Projective (ModuleCat.of T T)
    infer_instance
  | i + 1 => by
    have := kos_proj rs i
    change Projective ((kos (ModuleCat.of T T) rs).Xs i)
    infer_instance

lemma mem_range_d0_of_mem (rs : List T)
    (hr : LinearMap.range (kos (ModuleCat.of T T) rs).d0.hom =
      (Ideal.ofList rs • ⊤ : Submodule T (ModuleCat.of T T)))
    (y : T) (hy0 : y ∈ Ideal.ofList rs) :
    ∃ z : (kos (ModuleCat.of T T) rs).Xs 0, (kos (ModuleCat.of T T) rs).d0.hom z = y := by
  let yM : ModuleCat.of T T := y
  have hm : yM ∈ LinearMap.range (kos (ModuleCat.of T T) rs).d0.hom := by
    rw [hr]
    have h2 : (Ideal.ofList rs • ⊤ : Submodule T T) = Ideal.ofList rs := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
    change y ∈ (Ideal.ofList rs • ⊤ : Submodule T T)
    rw [h2]
    exact hy0
  exact hm

noncomputable def kosRes (rs : List T) (hex : ExactPos (kos (ModuleCat.of T T) rs))
    (hr : LinearMap.range (kos (ModuleCat.of T T) rs).d0.hom =
      (Ideal.ofList rs • ⊤ : Submodule T (ModuleCat.of T T))) :
    ProjectiveResolution (ModuleCat.of T (T ⧸ Ideal.ofList rs)) where
  complex := toCC (kos (ModuleCat.of T T) rs)
  projective := cx_projective rs
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨ModuleCat.ofHom (Submodule.mkQ (Ideal.ofList rs)), by
    rw [toCC_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    change Submodule.mkQ (Ideal.ofList rs) ((kos (ModuleCat.of T T) rs).d0.hom y) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have h : (kos (ModuleCat.of T T) rs).d0.hom y ∈
        LinearMap.range (kos (ModuleCat.of T T) rs).d0.hom := ⟨y, rfl⟩
    rw [hr] at h
    have h2 : (Ideal.ofList rs • ⊤ : Submodule T T) = Ideal.ofList rs := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
    rw [← h2]
    exact h⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · refine ⟨?_, ?_⟩
        · rw [ShortComplex.moduleCat_exact_iff]
          intro y hy
          change Submodule.mkQ (Ideal.ofList rs) y = 0 at hy
          have hy0 : y ∈ Ideal.ofList rs := (Submodule.Quotient.mk_eq_zero _).mp hy
          obtain ⟨z, hz⟩ := mem_range_d0_of_mem rs hr y hy0
          refine ⟨z, ?_⟩
          change ((toCC (kos (ModuleCat.of T T) rs)).d 1 0).hom z = y
          rw [toCC_d]
          exact hz
        · rw [ModuleCat.epi_iff_surjective]
          exact Submodule.mkQ_surjective _
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · exact toCC_exactAt _ hex n
      · apply ChainComplex.exactAt_succ_single_obj⟩

lemma length_homology_le (S : ShortComplex (ModuleCat.{0} T)) :
    Module.length T S.homology ≤ Module.length T (LinearMap.ker S.g.hom) := by
  rw [S.moduleCatHomologyIso.toLinearEquiv.length_eq]
  exact Module.length_le_of_surjective _ (Submodule.mkQ_surjective _)

lemma length_homology_le_ker (C : ChainComplex (ModuleCat.{0} T) ℕ) (n : ℕ) :
    Module.length T (C.homology (n + 1)) ≤
      Module.length T (LinearMap.ker (C.d (n + 1) n).hom) := by
  rw [(C.homologyIsoSc' (n + 2) (n + 1) n (by simp) (by simp)).toLinearEquiv.length_eq]
  exact length_homology_le (C.sc' (n + 2) (n + 1) n)

theorem tor_le_ker (rs : List T)
    (hreg : RingTheory.Sequence.IsWeaklyRegular T rs) (I : Ideal T) (n : ℕ) :
    Module.length T (((CategoryTheory.Tor (ModuleCat T) (n + 2)).obj (ModuleCat.of T (T ⧸ I))).obj
        (ModuleCat.of T (T ⧸ Ideal.ofList rs))) ≤
      Module.length T (LinearMap.ker (LinearMap.lTensor (T ⧸ I)
        ((Koszul26118.kos (ModuleCat.of T T) rs).d n).hom)) := by
  obtain ⟨hex, hr⟩ := kos_exact (M := ModuleCat.of T T) rs hreg
  let P := kosRes rs hex hr
  let F := (tensoringLeft (ModuleCat T)).obj (ModuleCat.of T (T ⧸ I))
  have e := P.isoLeftDerivedObj F (n + 2)
  change Module.length T ((F.leftDerived (n + 2)).obj (ModuleCat.of T (T ⧸ Ideal.ofList rs))) ≤ _
  rw [e.toLinearEquiv.length_eq]
  refine le_trans (length_homology_le_ker ((F.mapHomologicalComplex _).obj P.complex) (n + 1)) ?_
  have hd : (((F.mapHomologicalComplex _).obj P.complex).d (n + 2) (n + 1)).hom =
      LinearMap.lTensor (T ⧸ I) ((Koszul26118.kos (ModuleCat.of T T) rs).d n).hom := by
    change (F.map (P.complex.d (n + 1 + 1) (n + 1))).hom = _
    change (F.map ((toCC (kos (ModuleCat.of T T) rs)).d (n + 1 + 1) (n + 1))).hom = _
    rw [toCC_d]
    rfl
  rw [hd]
  exact le_rfl

theorem tor4_length_le (f0 f1 f2 f3 : T)
    (hreg : RingTheory.Sequence.IsWeaklyRegular T [f0, f1, f2, f3]) (I : Ideal T) :
    Module.length T (((CategoryTheory.Tor (ModuleCat T) 4).obj (ModuleCat.of T (T ⧸ I))).obj
        (ModuleCat.of T (T ⧸ Ideal.span {f0, f1, f2, f3}))) ≤
      Module.length T (Submodule.torsionBySet T (T ⧸ I) ({f0, f1, f2, f3} : Set T)) := by
  have hspan : Ideal.span {f0, f1, f2, f3} = Ideal.ofList [f0, f1, f2, f3] := by
    rw [Ideal.ofList]
    congr 1
    ext r
    simp
  rw [hspan]
  exact (tor_le_ker [f0, f1, f2, f3] hreg I 2).trans (ker_le_tors f0 f1 f2 f3 (T ⧸ I))

end Koszul26118

end KoszulTorPart

section ExamplePart
open MvPolynomial

namespace Disproof26118

noncomputable section

abbrev S := MvPolynomial (Fin 4) ℚ

def P : Ideal S := RingHom.ker (MvPolynomial.constantCoeff : S →+* ℚ)

instance P_isMaximal : P.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨C c, by simp⟩)

instance P_isPrime : P.IsPrime := P_isMaximal.isPrime

abbrev R := Localization.AtPrime P

def x (i : Fin 4) : R := algebraMap S R (X i)

/-! ### Dimension -/

theorem height_P : P.height = 4 := by
  classical
  let f : ℕ → (S →ₐ[ℚ] S) := fun j => aeval (fun i : Fin 4 => if i.val < j then (0 : S) else X i)
  let Q : ℕ → Ideal S := fun j => RingHom.ker (f j)
  have hQp : ∀ j, (Q j).IsPrime := fun j => RingHom.ker_isPrime (f j)
  have hcomp : ∀ j, (f (j + 1)).comp (f j) = f (j + 1) := by
    intro j
    apply MvPolynomial.algHom_ext
    intro i
    simp only [f, AlgHom.comp_apply, aeval_X]
    by_cases h : i.val < j
    · have h' : i.val < j + 1 := by omega
      simp [h, h']
    · by_cases h' : i.val < j + 1
      · simp [h, h']; omega
      · simp [h, h']; intro hh; exfalso; omega
  have hle : ∀ j, Q j ≤ Q (j + 1) := by
    intro j y hy
    simp only [Q, RingHom.mem_ker] at hy ⊢
    have := congrArg (fun g => g y) (hcomp j)
    simp only [AlgHom.comp_apply] at this
    rw [← this]
    erw [hy]
    simp
  have hlt : ∀ j : Fin 4, Q j.val < Q (j.val + 1) := by
    intro j
    refine lt_of_le_of_ne (hle j.val) ?_
    intro heq
    have hmem : (X j : S) ∈ Q (j.val + 1) := by
      simp [Q, f, RingHom.mem_ker]
    rw [← heq] at hmem
    simp [Q, f, RingHom.mem_ker] at hmem
  have hcc : ∀ j, ∀ y : S, constantCoeff (f j y) = constantCoeff y := by
    intro j
    have : (constantCoeff : S →+* ℚ).comp (f j).toRingHom = constantCoeff := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [f]
      · intro i
        simp only [f, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
          constantCoeff_X]
        split_ifs <;> simp
    intro y
    exact congrArg (fun g => g y) this
  have hQP : Q 4 ≤ P := by
    intro y hy
    simp only [Q, RingHom.mem_ker] at hy
    simp only [P, RingHom.mem_ker]
    rw [← hcc 4 y]
    erw [hy]
    simp
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (hlt 0)
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime (hlt 1)
  have h3 := Ideal.height_add_one_le_of_lt_of_isPrime (hlt 2)
  have h4 := Ideal.height_add_one_le_of_lt_of_isPrime (hlt 3)
  have h5 := Ideal.height_mono hQP
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h1 h2 h3 h4
  have lower : (4 : ℕ∞) ≤ P.height := by
    have : (Q 0).height + 1 + 1 + 1 + 1 ≤ P.height := by
      calc (Q 0).height + 1 + 1 + 1 + 1 ≤ (Q 1).height + 1 + 1 + 1 := by gcongr
        _ ≤ (Q 2).height + 1 + 1 := by gcongr
        _ ≤ (Q 3).height + 1 := by gcongr
        _ ≤ (Q 4).height := h4
        _ ≤ P.height := h5
    refine le_trans ?_ this
    have : (4 : ℕ∞) = 0 + 1 + 1 + 1 + 1 := by norm_num
    rw [this]
    gcongr
    exact zero_le
  have upper : (P.height : WithBot ℕ∞) ≤ 4 := by
    have := Ideal.height_le_ringKrullDim_of_isPrime (I := P)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field] at this
    simpa using this
  have upper' : P.height ≤ 4 := WithBot.coe_le_coe.mp upper
  exact le_antisymm upper' lower

theorem dim_R : ringKrullDim R = ((4 : ℕ) : WithBot ℕ∞) := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P R, height_P]; rfl

/-! ### The ideals -/

def A : Ideal R := Ideal.span {x 0 ^ 2, x 0 * x 1, x 1 ^ 2, x 2 * x 3, x 0 * x 3, x 1 * x 2,
  x 0 * x 2 - x 3 ^ 2, x 1 * x 3 - x 2 ^ 2}

def B : Ideal R := Ideal.span {x 2, x 3, x 0 ^ 2, x 1 ^ 2}

/-! ### Regular sequences -/

theorem regKey {σ K : Type*} [CommRing K] (T : Set (σ →₀ ℕ)) (j : σ) (e : ℕ)
    (hT : ∀ s ∈ T, s j = 0) (g : MvPolynomial σ K)
    (h : X j ^ e * g ∈ Ideal.span ((fun s => monomial s (1 : K)) '' T)) :
    g ∈ Ideal.span ((fun s => monomial s (1 : K)) '' T) := by
  rw [mem_ideal_span_monomial_image] at h ⊢
  intro xi hxi
  have hmem : Finsupp.single j e + xi ∈ (X j ^ e * g).support := by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp hxi
  obtain ⟨si, hsi, hle⟩ := h _ hmem
  refine ⟨si, hsi, fun k => ?_⟩
  have := hle k
  by_cases hk : k = j
  · subst hk; rw [hT si hsi]; exact Nat.zero_le _
  · simpa [Finsupp.single_apply, Ne.symm hk] using this

theorem regGen {σ K : Type*} [CommRing K] (l : List (σ × ℕ))
    (hl : ∀ i (hi : i < l.length), ∀ p ∈ l.take i, p.1 ≠ l[i].1) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ K)
      (l.map (fun p => (X p.1 : MvPolynomial σ K) ^ p.2)) := by
  rw [RingTheory.Sequence.isWeaklyRegular_iff]
  intro i hi
  rw [List.length_map] at hi
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  have hN : (Ideal.ofList ((l.map (fun p => (X p.1 : MvPolynomial σ K) ^ p.2)).take i) •
      (⊤ : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) =
      Ideal.span ((fun s => monomial s (1 : K)) ''
        ((fun p : σ × ℕ => Finsupp.single p.1 p.2) '' {p | p ∈ l.take i})) := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top, ← List.map_take, Set.image_image, Ideal.ofList]
    congr 1
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_image, List.mem_map, X_pow_eq_monomial]
  rw [hN]
  intro g hg
  rw [List.getElem_map, smul_eq_mul] at hg
  refine regKey _ (l[i]).1 (l[i]).2 ?_ g hg
  rintro s ⟨p, hp, rfl⟩
  simp [Finsupp.single_apply, hl i hi p hp]

theorem regA_S : RingTheory.Sequence.IsWeaklyRegular S [(X 0 : S) ^ 2, X 1 ^ 2, X 2 ^ 3, X 3 ^ 3] := by
  have := regGen (K := ℚ) [((0 : Fin 4), 2), (1, 2), (2, 3), (3, 3)] (by decide)
  simpa using this

theorem regB_S : RingTheory.Sequence.IsWeaklyRegular S [(X 2 : S), X 3, X 0 ^ 2, X 1 ^ 2] := by
  have := regGen (K := ℚ) [((2 : Fin 4), 1), (3, 1), (0, 2), (1, 2)] (by decide)
  simpa using this

theorem X_pow_mem_P (i : Fin 4) (k : ℕ) (hk : k ≠ 0) : (X i ^ k : S) ∈ P := by
  simp [P, RingHom.mem_ker, hk]

theorem regA : RingTheory.Sequence.IsRegular R [x 0 ^ 2, x 1 ^ 2, x 2 ^ 3, x 3 ^ 3] := by
  have := regA_S.isRegular_of_isLocalization_of_mem R P (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h <;> subst h <;> exact X_pow_mem_P _ _ (by norm_num))
  simpa [x] using this

theorem regB : RingTheory.Sequence.IsRegular R [x 2, x 3, x 0 ^ 2, x 1 ^ 2] := by
  have := regB_S.isRegular_of_isLocalization_of_mem R P (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h <;> subst h
    · simpa using X_pow_mem_P 2 1 (by norm_num)
    · simpa using X_pow_mem_P 3 1 (by norm_num)
    · exact X_pow_mem_P _ _ (by norm_num)
    · exact X_pow_mem_P _ _ (by norm_num))
  simpa [x] using this

theorem memA : ∀ y ∈ [x 0 ^ 2, x 1 ^ 2, x 2 ^ 3, x 3 ^ 3], y ∈ A := by
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with h | h | h | h <;> subst h
  · exact Ideal.subset_span (by simp)
  · exact Ideal.subset_span (by simp)
  · have e : x 2 ^ 3 = x 3 * (x 1 * x 2) - x 2 * (x 1 * x 3 - x 2 ^ 2) := by ring
    rw [e]
    exact A.sub_mem (A.mul_mem_left _ (Ideal.subset_span (by simp)))
      (A.mul_mem_left _ (Ideal.subset_span (by simp)))
  · have e : x 3 ^ 3 = x 0 * (x 2 * x 3) - x 3 * (x 0 * x 2 - x 3 ^ 2) := by ring
    rw [e]
    exact A.sub_mem (A.mul_mem_left _ (Ideal.subset_span (by simp)))
      (A.mul_mem_left _ (Ideal.subset_span (by simp)))

theorem memB : ∀ y ∈ [x 2, x 3, x 0 ^ 2, x 1 ^ 2], y ∈ B := by
  intro y hy
  exact Ideal.subset_span (by simpa using hy)

/-! ### Primary -/

theorem P_eq_span : P = Ideal.span (Set.range (X : Fin 4 → S)) := by
  ext p
  rw [← Set.image_univ, mem_ideal_span_X_image]
  simp only [P, RingHom.mem_ker, Set.mem_univ, true_and]
  constructor
  · intro hp m hm
    by_contra h
    simp only [not_exists, not_not] at h
    have : m = 0 := by ext i; simp [h i]
    subst this
    rw [mem_support_iff, ← constantCoeff_eq] at hm
    exact hm hp
  · intro h
    by_contra hp
    obtain ⟨i, hi⟩ := h 0 (by rw [mem_support_iff, ← constantCoeff_eq]; exact hp)
    exact hi rfl

theorem maxIdeal_eq : IsLocalRing.maximalIdeal R = Ideal.span (Set.range x) := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal (I := P)]
  have h : Ideal.map (algebraMap S R) P =
      Ideal.map (algebraMap S R) (Ideal.span (Set.range (X : Fin 4 → S))) :=
    congrArg (Ideal.map (algebraMap S R)) P_eq_span
  rw [h, Ideal.map_span, ← Set.range_comp]
  rfl

theorem x_mem_max (i : Fin 4) : x i ∈ IsLocalRing.maximalIdeal R := by
  rw [maxIdeal_eq]; exact Ideal.subset_span ⟨i, rfl⟩

theorem AB_le_max : A ⊔ B ≤ IsLocalRing.maximalIdeal R := by
  have h := x_mem_max
  set m := IsLocalRing.maximalIdeal R
  refine sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m.pow_mem_of_mem (h 0) 2 (by norm_num)
    · exact m.mul_mem_right _ (h 0)
    · exact m.pow_mem_of_mem (h 1) 2 (by norm_num)
    · exact m.mul_mem_right _ (h 2)
    · exact m.mul_mem_right _ (h 0)
    · exact m.mul_mem_right _ (h 1)
    · exact m.sub_mem (m.mul_mem_right _ (h 0)) (m.pow_mem_of_mem (h 3) 2 (by norm_num))
    · exact m.sub_mem (m.mul_mem_right _ (h 1)) (m.pow_mem_of_mem (h 2) 2 (by norm_num))
  · intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact h 2
    · exact h 3
    · exact m.pow_mem_of_mem (h 0) 2 (by norm_num)
    · exact m.pow_mem_of_mem (h 1) 2 (by norm_num)

theorem rad : (A ⊔ B).radical = IsLocalRing.maximalIdeal R := by
  apply le_antisymm
  · exact (Ideal.radical_mono AB_le_max).trans
      (IsLocalRing.maximalIdeal.isMaximal R).isPrime.radical.le
  · rw [maxIdeal_eq, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hB : ∀ y ∈ ({x 2, x 3, x 0 ^ 2, x 1 ^ 2} : Set R), y ∈ A ⊔ B := fun y hy =>
      Ideal.mem_sup_right (Ideal.subset_span hy)
    fin_cases i
    · exact ⟨2, hB _ (by simp)⟩
    · exact ⟨2, hB _ (by simp)⟩
    · exact Ideal.le_radical (hB _ (by simp))
    · exact Ideal.le_radical (hB _ (by simp))

theorem prim : (A ⊔ B).IsPrimary :=
  Ideal.isPrimary_of_isMaximal_radical (by rw [rad]; infer_instance)

/-! ### Lengths -/

/-- Monomial ideals of `S`, localized. -/
def MI (T : Set (Fin 4 →₀ ℕ)) : Ideal S := Ideal.span ((fun s => monomial s (1 : ℚ)) '' T)

theorem not_mem_MI (T : Set (Fin 4 →₀ ℕ)) (d : Fin 4 →₀ ℕ) (hd : ∀ t ∈ T, ¬ t ≤ d) :
    algebraMap S R (monomial d 1) ∉ (MI T).map (algebraMap S R) := by
  intro h
  rw [IsLocalization.mem_map_algebraMap_iff P.primeCompl R] at h
  obtain ⟨⟨⟨a, ha⟩, m⟩, e⟩ := h
  simp only at e
  rw [← map_mul, IsLocalization.eq_iff_exists P.primeCompl R] at e
  obtain ⟨c, hc⟩ := e
  have hmem : ((c : S) * (m : S)) * monomial d 1 ∈ MI T := by
    have : ((c : S) * (m : S)) * monomial d 1 = (c : S) * (monomial d 1 * (m : S)) := by ring
    rw [this, hc]; exact (MI T).mul_mem_left _ ha
  have hcm : (c : S) * (m : S) ∉ P := (P.primeCompl.mul_mem c.2 m.2)
  rw [MI, mem_ideal_span_monomial_image] at hmem
  obtain ⟨t, ht, htd⟩ := hmem d (by
    rw [mem_support_iff, coeff_mul_monomial', if_pos le_rfl, tsub_self, mul_one,
      ← constantCoeff_eq]
    exact hcm)
  exact hd t ht htd

theorem mono_mem_MI {T : Set (Fin 4 →₀ ℕ)} {d : Fin 4 →₀ ℕ} (hd : d ∈ T) :
    algebraMap S R (monomial d 1) ∈ (MI T).map (algebraMap S R) :=
  Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨d, hd, rfl⟩)

theorem x_eq (i : Fin 4) : x i = algebraMap S R (monomial (Finsupp.single i 1) 1) := rfl

theorem x_mul_eq (i j : Fin 4) :
    x i * x j = algebraMap S R (monomial (Finsupp.single i 1 + Finsupp.single j 1) 1) := by
  rw [x_eq, x_eq, ← map_mul, monomial_mul, one_mul]

theorem x_sq_eq (i : Fin 4) : x i ^ 2 = algebraMap S R (monomial (Finsupp.single i 2) 1) := by
  rw [x, ← map_pow, X_pow_eq_monomial]

def T0 : Set (Fin 4 →₀ ℕ) := {Finsupp.single 2 1, Finsupp.single 3 1, Finsupp.single 0 2,
  Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 2}

def T1 : Set (Fin 4 →₀ ℕ) := {Finsupp.single 0 1, Finsupp.single 2 1, Finsupp.single 3 1,
  Finsupp.single 1 2}

theorem AB_le_J (J : Ideal R) (h2 : x 2 ∈ J) (h3 : x 3 ∈ J) (h00 : x 0 ^ 2 ∈ J)
    (h01 : x 0 * x 1 ∈ J) (h11 : x 1 ^ 2 ∈ J) : A ⊔ B ≤ J := by
  refine sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h00
    · exact h01
    · exact h11
    · exact J.mul_mem_right _ h2
    · exact J.mul_mem_left _ h3
    · exact J.mul_mem_left _ h2
    · exact J.sub_mem (J.mul_mem_left _ h2) (J.pow_mem_of_mem h3 2 (by norm_num))
    · exact J.sub_mem (J.mul_mem_left _ h3) (J.pow_mem_of_mem h2 2 (by norm_num))
  · intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact h2
    · exact h3
    · exact h00
    · exact h11

theorem AB_le_T0 : A ⊔ B ≤ (MI T0).map (algebraMap S R) := by
  apply AB_le_J
  · rw [x_eq]; exact mono_mem_MI (by simp [T0])
  · rw [x_eq]; exact mono_mem_MI (by simp [T0])
  · rw [x_sq_eq]; exact mono_mem_MI (by simp [T0])
  · rw [x_mul_eq]; exact mono_mem_MI (by simp [T0])
  · rw [x_sq_eq]; exact mono_mem_MI (by simp [T0])

theorem x0_mem_T1 : x 0 ∈ (MI T1).map (algebraMap S R) := by
  rw [x_eq]; exact mono_mem_MI (by simp [T1])

theorem AB_le_T1 : A ⊔ B ≤ (MI T1).map (algebraMap S R) := by
  apply AB_le_J
  · rw [x_eq]; exact mono_mem_MI (by simp [T1])
  · rw [x_eq]; exact mono_mem_MI (by simp [T1])
  · exact Ideal.pow_mem_of_mem _ x0_mem_T1 2 (by norm_num)
  · exact Ideal.mul_mem_right _ _ x0_mem_T1
  · rw [x_sq_eq]; exact mono_mem_MI (by simp [T1])

theorem x0_not_mem : x 0 ∉ A ⊔ B := by
  intro h
  refine not_mem_MI T0 _ ?_ (x_eq 0 ▸ AB_le_T0 h)
  intro t ht
  simp only [T0, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> intro hle
  · have := hle 2; simp at this
  · have := hle 3; simp at this
  · have := hle 0; simp at this
  · have := hle 1; simp at this
  · have := hle 1; simp at this

theorem x1_not_mem (r : R) : x 1 - r * x 0 ∉ A ⊔ B := by
  intro h
  have h' : x 1 ∈ (MI T1).map (algebraMap S R) := by
    have := Ideal.add_mem _ (AB_le_T1 h) (Ideal.mul_mem_left _ r x0_mem_T1)
    simpa using this
  refine not_mem_MI T1 _ ?_ (x_eq 1 ▸ h')
  intro t ht
  simp only [T1, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> intro hle
  · have := hle 0; simp at this
  · have := hle 2; simp at this
  · have := hle 3; simp at this
  · have := hle 1; simp at this

theorem three_le : (3 : ℕ∞) ≤ Module.length R (R ⧸ (A ⊔ B)) := by
  rw [Module.length_eq_height]
  set q := Ideal.Quotient.mk (A ⊔ B)
  let N1 : Submodule R (R ⧸ (A ⊔ B)) := Submodule.span R {q (x 0)}
  let N2 : Submodule R (R ⧸ (A ⊔ B)) := Submodule.span R {q (x 0), q (x 1)}
  have h1 : ⊥ < N1 := by
    rw [bot_lt_iff_ne_bot, Ne, Submodule.span_singleton_eq_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact x0_not_mem
  have h2 : N1 < N2 := by
    refine lt_of_le_of_ne (Submodule.span_mono (by simp)) ?_
    intro he
    have hx : q (x 1) ∈ N1 := he ▸ Submodule.subset_span (by simp)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hx
    apply x1_not_mem r
    rw [← Ideal.Quotient.eq, map_mul, ← hr]
    rfl
  have h3 : N2 < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro he
    have h1m : q 1 ∈ N2 := he ▸ Submodule.mem_top
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 h1m
    have hm : 1 - (a * x 0 + b * x 1) ∈ IsLocalRing.maximalIdeal R := by
      apply AB_le_max
      rw [← Ideal.Quotient.eq, map_add, map_mul, map_mul, ← hab]
      rfl
    have hm2 : a * x 0 + b * x 1 ∈ IsLocalRing.maximalIdeal R :=
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ (x_mem_max 0)) (Ideal.mul_mem_left _ _ (x_mem_max 1))
    have := Ideal.add_mem _ hm hm2
    simp only [sub_add_cancel] at this
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 this)
  have e1 := Order.height_add_one_le h1
  have e2 := Order.height_add_one_le h2
  have e3 := Order.height_add_one_le h3
  simp only [Order.height_bot, zero_add] at e1
  calc (3 : ℕ∞) = 1 + 1 + 1 := by norm_num
    _ ≤ Order.height N1 + 1 + 1 := by gcongr
    _ ≤ Order.height N2 + 1 := by gcongr
    _ ≤ _ := e3

end

end Disproof26118

open MvPolynomial

namespace Disproof26118

noncomputable section

section TorsLemmas

def AS : Ideal S := Ideal.span {X 0 ^ 2, X 0 * X 1, X 1 ^ 2, X 2 * X 3, X 0 * X 3, X 1 * X 2,
  X 0 * X 2 - X 3 ^ 2, X 1 * X 3 - X 2 ^ 2}

theorem tors_A_eq : A = AS.map (algebraMap S R) := by
  simp [A, AS, Ideal.map_span, Set.image_insert_eq, x]

theorem tors_P_eq : P = idealOfVars (Fin 4) ℚ := by
  ext p
  rw [← pow_one (idealOfVars (Fin 4) ℚ), mem_pow_idealOfVars_iff']
  simp only [P, RingHom.mem_ker, constantCoeff_eq]
  constructor
  · intro h d hd
    have : d = 0 := by
      ext i
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_four] at hd
      fin_cases i <;> simp <;> omega
    subst this; exact h
  · intro h; exact h 0 (by simp)

theorem tors_deg_lt_two (d : Fin 4 →₀ ℕ) (h : d.degree < 2) :
    d = 0 ∨ ∃ k, d = Finsupp.single k 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_four] at h
  have : (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 ∧ d 3 = 0) ∨ (d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 0 ∧ d 3 = 0) ∨
      (d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 0 ∧ d 3 = 0) ∨ (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 1 ∧ d 3 = 0) ∨
      (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 ∧ d 3 = 1) := by omega
  rcases this with ⟨a, b, c, e⟩ | ⟨a, b, c, e⟩ | ⟨a, b, c, e⟩ | ⟨a, b, c, e⟩ | ⟨a, b, c, e⟩
  · left; ext i; fin_cases i <;> simp [*]
  · right; exact ⟨0, by ext i; fin_cases i <;> simp [*]⟩
  · right; exact ⟨1, by ext i; fin_cases i <;> simp [*]⟩
  · right; exact ⟨2, by ext i; fin_cases i <;> simp [*]⟩
  · right; exact ⟨3, by ext i; fin_cases i <;> simp [*]⟩

theorem tors_AS_le : AS ≤ idealOfVars (Fin 4) ℚ ^ 2 := by
  have hX : ∀ i, (X i : S) ∈ idealOfVars (Fin 4) ℚ := fun i => Ideal.subset_span ⟨i, rfl⟩
  have hm : ∀ i j, (X i * X j : S) ∈ idealOfVars (Fin 4) ℚ ^ 2 := fun i j => by
    rw [pow_two]; exact Ideal.mul_mem_mul (hX i) (hX j)
  have hp : ∀ i, (X i ^ 2 : S) ∈ idealOfVars (Fin 4) ℚ ^ 2 := fun i =>
    (pow_two (X i : S)) ▸ hm i i
  rw [AS, Ideal.span_le]
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hp 0
  · exact hm 0 1
  · exact hp 1
  · exact hm 2 3
  · exact hm 0 3
  · exact hm 1 2
  · exact Ideal.sub_mem _ (hm 0 2) (hp 3)
  · exact Ideal.sub_mem _ (hm 1 3) (hp 2)

/-- the two test functionals -/
def phi1 (p : S) : ℚ := coeff (Finsupp.single 2 2) p + coeff (Finsupp.single 1 1 + Finsupp.single 3 1) p
def phi2 (p : S) : ℚ := coeff (Finsupp.single 3 2) p + coeff (Finsupp.single 0 1 + Finsupp.single 2 1) p

theorem tors_phi_cube (p : S) (hp : p ∈ idealOfVars (Fin 4) ℚ ^ 3) : phi1 p = 0 ∧ phi2 p = 0 := by
  rw [mem_pow_idealOfVars_iff'] at hp
  simp only [phi1, phi2]
  refine ⟨?_, ?_⟩ <;>
  rw [hp _ (by simp [Finsupp.degree_eq_sum, Fin.sum_univ_four]),
    hp _ (by simp [Finsupp.degree_eq_sum, Fin.sum_univ_four])] <;> simp

theorem tors_phi_gen (g : S) (hg : g ∈ ({X 0 ^ 2, X 0 * X 1, X 1 ^ 2, X 2 * X 3, X 0 * X 3, X 1 * X 2,
    X 0 * X 2 - X 3 ^ 2, X 1 * X 3 - X 2 ^ 2} : Set S)) : phi1 g = 0 ∧ phi2 g = 0 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp +decide [phi1, phi2, coeff_mul_X', coeff_X', coeff_X_pow,
    Finsupp.mem_support_iff, Finsupp.ext_iff, Fin.forall_fin_succ, Finsupp.single_apply]

theorem tors_phi_vanish (p : S) (hp : p ∈ AS) : phi1 p = 0 ∧ phi2 p = 0 := by
  have key : ∀ a : S, phi1 (a * p) = 0 ∧ phi2 (a * p) = 0 := by
    induction hp using Submodule.span_induction with
    | mem g hg =>
      intro a
      have hgI : g ∈ idealOfVars (Fin 4) ℚ ^ 2 := tors_AS_le (Ideal.subset_span hg)
      have ha : a - C (coeff 0 a) ∈ idealOfVars (Fin 4) ℚ := by
        rw [← tors_P_eq, P, RingHom.mem_ker]; simp [constantCoeff_eq]
      have h3 : (a - C (coeff 0 a)) * g ∈ idealOfVars (Fin 4) ℚ ^ 3 := by
        rw [pow_succ']; exact Ideal.mul_mem_mul ha hgI
      have e : a * g = C (coeff 0 a) * g + (a - C (coeff 0 a)) * g := by ring
      obtain ⟨c1, c2⟩ := tors_phi_cube _ h3
      obtain ⟨g1, g2⟩ := tors_phi_gen g hg
      simp only [phi1, phi2] at c1 c2 g1 g2 ⊢
      rw [e]
      simp only [coeff_add, coeff_C_mul]
      constructor
      · linear_combination (coeff 0 a) * g1 + c1
      · linear_combination (coeff 0 a) * g2 + c2
    | zero => intro a; simp [phi1, phi2]
    | add y z _ _ hy hz =>
      intro a
      obtain ⟨y1, y2⟩ := hy a
      obtain ⟨z1, z2⟩ := hz a
      simp only [phi1, phi2, mul_add, coeff_add] at y1 y2 z1 z2 ⊢
      constructor
      · linear_combination y1 + z1
      · linear_combination y2 + z2
    | smul c y _ hy =>
      intro a
      have := hy (a * c)
      simpa [smul_eq_mul, mul_assoc] using this
  simpa using key 1

theorem tors_poly (b : S) (h2 : b * X 2 ∈ AS) (h3 : b * X 3 ∈ AS) : b ∈ P ^ 2 := by
  have A2 := tors_AS_le h2
  rw [mem_pow_idealOfVars_iff'] at A2
  obtain ⟨p21, p22⟩ := tors_phi_vanish _ h2
  obtain ⟨p31, p32⟩ := tors_phi_vanish _ h3
  simp only [phi1, phi2] at p21 p22 p31 p32
  have dbl : ∀ k : Fin 4, Finsupp.single k 2 = Finsupp.single k 1 + Finsupp.single k 1 := by
    intro k; rw [← Finsupp.single_add]
  have c0 : coeff 0 b = 0 := by
    have := A2 (Finsupp.single 2 1) (by simp)
    rwa [show (Finsupp.single (2 : Fin 4) 1) = 0 + Finsupp.single 2 1 by simp, coeff_mul_X] at this
  have z1 : coeff (Finsupp.single 1 1 + Finsupp.single 3 1) (b * X 2) = 0 := by
    rw [coeff_mul_X', if_neg (by simp [Finsupp.mem_support_iff, Finsupp.single_apply])]
  have z2 : coeff (Finsupp.single 3 2) (b * X 2) = 0 := by
    rw [coeff_mul_X', if_neg (by simp [Finsupp.mem_support_iff, Finsupp.single_apply])]
  have z3 : coeff (Finsupp.single 2 2) (b * X 3) = 0 := by
    rw [coeff_mul_X', if_neg (by simp [Finsupp.mem_support_iff, Finsupp.single_apply])]
  have z4 : coeff (Finsupp.single 0 1 + Finsupp.single 2 1) (b * X 3) = 0 := by
    rw [coeff_mul_X', if_neg (by simp [Finsupp.mem_support_iff, Finsupp.single_apply])]
  have e1 : coeff (Finsupp.single 2 2) (b * X 2) = coeff (Finsupp.single 2 1) b := by
    rw [dbl]; exact coeff_mul_X _ _ _
  have e2 : coeff (Finsupp.single 3 2) (b * X 3) = coeff (Finsupp.single 3 1) b := by
    rw [dbl]; exact coeff_mul_X _ _ _
  have e3 : coeff (Finsupp.single 0 1 + Finsupp.single 2 1) (b * X 2) =
      coeff (Finsupp.single 0 1) b := coeff_mul_X _ _ _
  have e4 : coeff (Finsupp.single 1 1 + Finsupp.single 3 1) (b * X 3) =
      coeff (Finsupp.single 1 1) b := coeff_mul_X _ _ _
  rw [z1, e1] at p21
  rw [z2, e3] at p22
  rw [z3, e4] at p31
  rw [z4, e2] at p32
  rw [tors_P_eq, mem_pow_idealOfVars_iff']
  intro d hd
  rcases tors_deg_lt_two d hd with rfl | ⟨k, rfl⟩
  · exact c0
  · fin_cases k
    · simpa using p22
    · simpa using p31
    · simpa using p21
    · simpa using p32

theorem tors_key1 (r : R) (h2 : r * x 2 ∈ A) (h3 : r * x 3 ∈ A) :
    r ∈ IsLocalRing.maximalIdeal R ^ 2 := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl r
  have e : ∀ i, IsLocalization.mk' R a s * x i = IsLocalization.mk' R (a * X i) s := by
    intro i
    rw [mul_comm, x, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_comm]
  simp only at h2 h3 ⊢
  rw [e, tors_A_eq, IsLocalization.mk'_mem_map_algebraMap_iff P.primeCompl] at h2 h3
  obtain ⟨t2, ht2, h2⟩ := h2
  obtain ⟨t3, ht3, h3⟩ := h3
  have hb := tors_poly (t2 * t3 * a)
    (by rw [show t2 * t3 * a * X 2 = t3 * (t2 * (a * X 2)) by ring]; exact AS.mul_mem_left _ h2)
    (by rw [show t2 * t3 * a * X 3 = t2 * (t3 * (a * X 3)) by ring]; exact AS.mul_mem_left _ h3)
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow,
    IsLocalization.mk'_mem_map_algebraMap_iff P.primeCompl]
  exact ⟨t2 * t3, P.primeCompl.mul_mem ht2 ht3, hb⟩


theorem tors_alg2 {T : Type*} [CommRing T] (f : Fin 4 → T) (h1 : f 0 ^ 2 = 0)
    (h2 : f 0 * f 1 = 0) (h3 : f 1 ^ 2 = 0) (h4 : f 2 * f 3 = 0) (h5 : f 0 * f 3 = 0)
    (h6 : f 1 * f 2 = 0) (h7 : f 0 * f 2 - f 3 ^ 2 = 0) (h8 : f 1 * f 3 - f 2 ^ 2 = 0)
    (h9 : f 2 ^ 2 = 0) (h10 : f 3 ^ 2 = 0) : ∀ i j : Fin 4, f i * f j = 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> (try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.isValue])
  all_goals first
    | linear_combination h1 | linear_combination h2 | linear_combination h3
    | linear_combination h4 | linear_combination h5 | linear_combination h6
    | linear_combination h7 + h10 | linear_combination h8 + h9
    | linear_combination h9 | linear_combination h10

theorem tors_alg3 {T : Type*} [CommRing T] (f : Fin 4 → T) (_h1 : f 0 ^ 2 = 0)
    (_h2 : f 0 * f 1 = 0) (_h3 : f 1 ^ 2 = 0) (h4 : f 2 * f 3 = 0) (h5 : f 0 * f 3 = 0)
    (h6 : f 1 * f 2 = 0) (h7 : f 0 * f 2 - f 3 ^ 2 = 0) (h8 : f 1 * f 3 - f 2 ^ 2 = 0) :
    ∀ i : Fin 4, f i * f 2 ^ 2 = 0 ∧ f i * f 3 ^ 2 = 0 := by
  intro i
  fin_cases i <;> (try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]) <;>
    refine ⟨?_, ?_⟩
  all_goals first
    | linear_combination f 2 * h7 + f 3 * h4
    | linear_combination f 2 * h6
    | linear_combination f 3 * h6 - f 2 * h8
    | linear_combination f 2 * h4
    | linear_combination f 3 * h5
    | linear_combination f 3 * h8 + f 2 * h4
    | linear_combination f 3 * h4
    | linear_combination f 0 * h4 - f 3 * h7

theorem tors_alg2_ideal {T : Type*} [CommRing T] (f : Fin 4 → T) (K : Ideal T)
    (h1 : f 0 ^ 2 ∈ K) (h2 : f 0 * f 1 ∈ K) (h3 : f 1 ^ 2 ∈ K) (h4 : f 2 * f 3 ∈ K)
    (h5 : f 0 * f 3 ∈ K) (h6 : f 1 * f 2 ∈ K) (h7 : f 0 * f 2 - f 3 ^ 2 ∈ K)
    (h8 : f 1 * f 3 - f 2 ^ 2 ∈ K) (h9 : f 2 ^ 2 ∈ K) (h10 : f 3 ^ 2 ∈ K)
    (i j : Fin 4) : f i * f j ∈ K := by
  have q : ∀ z ∈ K, Ideal.Quotient.mk K z = 0 := fun _ hz => Ideal.Quotient.eq_zero_iff_mem.mpr hz
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
  refine tors_alg2 (fun k => Ideal.Quotient.mk K (f k)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j
  · rw [← map_pow]; exact q _ h1
  · rw [← map_mul]; exact q _ h2
  · rw [← map_pow]; exact q _ h3
  · rw [← map_mul]; exact q _ h4
  · rw [← map_mul]; exact q _ h5
  · rw [← map_mul]; exact q _ h6
  · rw [← map_mul, ← map_pow, ← map_sub]; exact q _ h7
  · rw [← map_mul, ← map_pow, ← map_sub]; exact q _ h8
  · rw [← map_pow]; exact q _ h9
  · rw [← map_pow]; exact q _ h10

theorem tors_alg3_ideal {T : Type*} [CommRing T] (f : Fin 4 → T) (K : Ideal T)
    (h1 : f 0 ^ 2 ∈ K) (h2 : f 0 * f 1 ∈ K) (h3 : f 1 ^ 2 ∈ K) (h4 : f 2 * f 3 ∈ K)
    (h5 : f 0 * f 3 ∈ K) (h6 : f 1 * f 2 ∈ K) (h7 : f 0 * f 2 - f 3 ^ 2 ∈ K)
    (h8 : f 1 * f 3 - f 2 ^ 2 ∈ K) (i : Fin 4) :
    f i * f 2 ^ 2 ∈ K ∧ f i * f 3 ^ 2 ∈ K := by
  have q : ∀ z ∈ K, Ideal.Quotient.mk K z = 0 := fun _ hz => Ideal.Quotient.eq_zero_iff_mem.mpr hz
  have h := tors_alg3 (fun k => Ideal.Quotient.mk K (f k))
    (by rw [← map_pow]; exact q _ h1)
    (by rw [← map_mul]; exact q _ h2)
    (by rw [← map_pow]; exact q _ h3)
    (by rw [← map_mul]; exact q _ h4)
    (by rw [← map_mul]; exact q _ h5)
    (by rw [← map_mul]; exact q _ h6)
    (by rw [← map_mul, ← map_pow, ← map_sub]; exact q _ h7)
    (by rw [← map_mul, ← map_pow, ← map_sub]; exact q _ h8) i
  refine ⟨?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]; exact h.1
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]; exact h.2

theorem tors_rels (K : Ideal R) (hK : A ≤ K) :
    x 0 ^ 2 ∈ K ∧ x 0 * x 1 ∈ K ∧ x 1 ^ 2 ∈ K ∧ x 2 * x 3 ∈ K ∧
    x 0 * x 3 ∈ K ∧ x 1 * x 2 ∈ K ∧ x 0 * x 2 - x 3 ^ 2 ∈ K ∧
    x 1 * x 3 - x 2 ^ 2 ∈ K := by
  have hA : ∀ g ∈ ({x 0 ^ 2, x 0 * x 1, x 1 ^ 2, x 2 * x 3, x 0 * x 3, x 1 * x 2,
      x 0 * x 2 - x 3 ^ 2, x 1 * x 3 - x 2 ^ 2} : Set R), g ∈ K :=
    fun g hg => hK (Ideal.subset_span hg)
  refine ⟨hA _ ?_, hA _ ?_, hA _ ?_, hA _ ?_, hA _ ?_, hA _ ?_, hA _ ?_, hA _ ?_⟩ <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]

theorem tors_key2_aux (K : Ideal R) (hA : A ≤ K) (hx2 : x 2 ^ 2 ∈ K) (hx3 : x 3 ^ 2 ∈ K)
    (i j : Fin 4) : x i * x j ∈ K := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := tors_rels K hA
  exact tors_alg2_ideal x K h1 h2 h3 h4 h5 h6 h7 h8 hx2 hx3 i j

theorem tors_key2 : IsLocalRing.maximalIdeal R ^ 2 ≤ A ⊔ Ideal.span {x 2 ^ 2, x 3 ^ 2} := by
  have hij := tors_key2_aux (A ⊔ Ideal.span {x 2 ^ 2, x 3 ^ 2}) le_sup_left
    (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert _ _)))
    (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  rw [maxIdeal_eq, pow_two, Ideal.span_mul_span', Ideal.span_le]
  intro z hz
  obtain ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩ := Set.mem_mul.mp hz
  exact hij i j

theorem tors_key3 (y : R) (hy : y = x 2 ^ 2 ∨ y = x 3 ^ 2) (a : R)
    (ha : a ∈ IsLocalRing.maximalIdeal R) : a * y ∈ A := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := tors_rels A le_rfl
  have hgen : ∀ i, x i * y ∈ A := by
    intro i
    have := tors_alg3_ideal x A h1 h2 h3 h4 h5 h6 h7 h8 i
    rcases hy with rfl | rfl
    · exact this.1
    · exact this.2
  rw [maxIdeal_eq] at ha
  induction ha using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    exact hgen i
  | zero => simp
  | add u v _ _ hu hv => rw [add_mul]; exact A.add_mem hu hv
  | smul r u _ hu => rw [smul_eq_mul, mul_assoc]; exact A.mul_mem_left r hu

end TorsLemmas

theorem tors_le :
    Module.length R (Submodule.torsionBySet R (R ⧸ A) ({x 2, x 3, x 0 ^ 2, x 1 ^ 2} : Set R)) ≤ 2 := by
  let m := IsLocalRing.maximalIdeal R
  let f1 : R →ₗ[R] R ⧸ A := LinearMap.toSpanSingleton R (R ⧸ A) (Ideal.Quotient.mk A (x 2 ^ 2))
  let f2 : R →ₗ[R] R ⧸ A := LinearMap.toSpanSingleton R (R ⧸ A) (Ideal.Quotient.mk A (x 3 ^ 2))
  have hf1 : m ≤ LinearMap.ker f1 := by
    intro a ha
    have h := tors_key3 _ (Or.inl rfl) a ha
    rw [LinearMap.mem_ker]
    show a • (Submodule.Quotient.mk (x 2 ^ 2) : R ⧸ A) = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact h
  have hf2 : m ≤ LinearMap.ker f2 := by
    intro a ha
    have h := tors_key3 _ (Or.inr rfl) a ha
    rw [LinearMap.mem_ker]
    show a • (Submodule.Quotient.mk (x 3 ^ 2) : R ⧸ A) = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact h
  let g : (R ⧸ m) × (R ⧸ m) →ₗ[R] R ⧸ A := (m.liftQ f1 hf1).coprod (m.liftQ f2 hf2)
  have hT : Submodule.torsionBySet R (R ⧸ A) ({x 2, x 3, x 0 ^ 2, x 1 ^ 2} : Set R) ≤
      LinearMap.range g := by
    intro c hc
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective A c
    rw [Submodule.mem_torsionBySet_iff] at hc
    have hx : ∀ y ∈ ({x 2, x 3, x 0 ^ 2, x 1 ^ 2} : Set R), r * y ∈ A := by
      intro y hy
      have h0 : y • (Submodule.Quotient.mk r : R ⧸ A) = 0 := hc ⟨y, hy⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul] at h0
      rwa [mul_comm]
    have hr := tors_key2 (tors_key1 r (hx _ (by simp)) (hx _ (by simp)))
    obtain ⟨a0, ha0, j, hj, hsum⟩ := Submodule.mem_sup.mp hr
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hj
    refine ⟨(Submodule.Quotient.mk a, Submodule.Quotient.mk b), ?_⟩
    show m.liftQ f1 hf1 (Submodule.Quotient.mk a) + m.liftQ f2 hf2 (Submodule.Quotient.mk b) = _
    rw [Submodule.liftQ_apply, Submodule.liftQ_apply]
    show a • (Submodule.Quotient.mk (x 2 ^ 2) : R ⧸ A) + b • Submodule.Quotient.mk (x 3 ^ 2) =
      Submodule.Quotient.mk r
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
      Submodule.Quotient.eq]
    have e : a • x 2 ^ 2 + b • x 3 ^ 2 - r = -a0 := by
      rw [← hsum, ← hab]; simp only [smul_eq_mul]; ring
    rw [e]
    exact A.neg_mem ha0
  haveI : IsSimpleModule R (R ⧸ m) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp inferInstance)
  calc Module.length R (Submodule.torsionBySet R (R ⧸ A) ({x 2, x 3, x 0 ^ 2, x 1 ^ 2} : Set R))
      ≤ Module.length R (LinearMap.range g) :=
        Module.length_le_of_injective (hf := Submodule.inclusion_injective hT)
    _ ≤ Module.length R ((R ⧸ m) × (R ⧸ m)) :=
        Module.length_le_of_surjective (hg := g.surjective_rangeRestrict)
    _ = 2 := by
        rw [Module.length_prod, Module.length_eq_one]
        rfl

end

end Disproof26118

end ExamplePart

open Disproof26118 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2607_26118.main) := by
  intro hmain
  have h := hmain R 4 4 dim_R le_rfl A B ⟨_, rfl, memA, regA⟩ ⟨_, rfl, memB, regB⟩ prim rad 4
    le_rfl
  simp only [Nat.choose_self, Nat.cast_one, one_mul] at h
  have h1 := Koszul26118.tor4_length_le (x 2) (x 3) (x 0 ^ 2) (x 1 ^ 2) regB.1 A
  have h2 := (three_le.trans h).trans (h1.trans tors_le)
  exact absurd h2 (by decide)