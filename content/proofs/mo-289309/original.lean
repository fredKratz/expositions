import OMAStatements.S_mo_289309
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_289309

namespace OMA.P289309

section General

variable {A : Type} [Ring A] [IsLocalRing A]

lemma mem_J {a : A} : a ∈ nonunitsIdeal A ↔ ¬ IsUnit a := Iff.rfl

lemma mem_Jr {a : A} : a ∈ nonunitsRightIdeal A ↔ ¬ IsUnit a := Iff.rfl

def dualEquiv : LeftDual A (SimpleLeftModule A) ≃ₗ[Aᵐᵒᵖ]
    rightAnnihilator A (nonunitsIdeal A : Set A) where
  toFun f := ⟨f (Submodule.Quotient.mk 1), fun a ha => by
      have h0 : (a • Submodule.Quotient.mk (1:A) : SimpleLeftModule A) = 0 := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
        exact ha
      rw [← smul_eq_mul, ← f.map_smul, h0, map_zero]⟩
  map_add' f g := rfl
  map_smul' c f := rfl
  invFun x := (nonunitsIdeal A).liftQ (LinearMap.toSpanSingleton A A x.1) (fun a ha => by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]; exact x.2 a ha)
  left_inv f := by
    apply Submodule.linearMap_qext
    apply LinearMap.ext_ring
    simp
  right_inv x := by
    apply Subtype.ext
    simp

def ddEquiv : DoubleDual A (SimpleLeftModule A) ≃ₗ[A]
    (rightAnnihilator A (nonunitsIdeal A : Set A) →ₗ[Aᵐᵒᵖ] A) :=
  LinearEquiv.congrLeft A A dualEquiv

lemma cyc_mem {y w : A} (hw : w ∈ cyclicRightIdeal A y) : ∃ a : A, y * a = w := by
  rcases Submodule.mem_span_singleton.mp hw with ⟨r, rfl⟩
  exact ⟨r.unop, rfl⟩

lemma y_mem (y : A) : y ∈ cyclicRightIdeal A y := Submodule.mem_span_singleton_self y

def cycEval (y : A) : (cyclicRightIdeal A y →ₗ[Aᵐᵒᵖ] A) →ₗ[A] doubleAnnihilatorIdeal A y where
  toFun f := ⟨f ⟨y, y_mem y⟩, fun b hb => by
      have h1 : (MulOpposite.op b • (⟨y, y_mem y⟩ : cyclicRightIdeal A y)) = 0 := by
        apply Subtype.ext; exact hb
      have h2 := f.map_smul (MulOpposite.op b) ⟨y, y_mem y⟩
      rw [h1, map_zero] at h2
      exact h2.symm⟩
  map_add' f g := rfl
  map_smul' c f := rfl

lemma key {y c : A} (hc : c ∈ doubleAnnihilatorIdeal A y) {a a' : A} (h : y * a = y * a') :
    c * a = c * a' := by
  have : y * (a - a') = 0 := by rw [mul_sub, h, sub_self]
  have := hc _ this
  rw [mul_sub, sub_eq_zero] at this; exact this

noncomputable def cycInv (y : A) (c : doubleAnnihilatorIdeal A y) :
    cyclicRightIdeal A y →ₗ[Aᵐᵒᵖ] A where
  toFun w := c.1 * Classical.choose (cyc_mem w.2)
  map_add' w1 w2 := by
    have h1 := Classical.choose_spec (cyc_mem w1.2)
    have h2 := Classical.choose_spec (cyc_mem w2.2)
    have h3 := Classical.choose_spec (cyc_mem (w1 + w2).2)
    rw [← mul_add]
    apply key c.2
    rw [h3, mul_add, h1, h2]; rfl
  map_smul' r w := by
    have h1 := Classical.choose_spec (cyc_mem w.2)
    have h3 := Classical.choose_spec (cyc_mem (r • w).2)
    change _ = c.1 * Classical.choose (cyc_mem w.2) * r.unop
    rw [mul_assoc]
    apply key c.2
    rw [h3, ← mul_assoc, h1]; rfl

noncomputable def cycEquiv (y : A) :
    (cyclicRightIdeal A y →ₗ[Aᵐᵒᵖ] A) ≃ₗ[A] doubleAnnihilatorIdeal A y :=
  LinearEquiv.ofBijective (cycEval y) ⟨by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have hf' : f ⟨y, y_mem y⟩ = 0 := congrArg Subtype.val hf
    ext ⟨w, hw⟩
    obtain ⟨a, rfl⟩ := cyc_mem hw
    have : (⟨y * a, hw⟩ : cyclicRightIdeal A y) = MulOpposite.op a • ⟨y, y_mem y⟩ := rfl
    rw [this, f.map_smul, hf']
    simp, by
    intro c
    refine ⟨cycInv y c, ?_⟩
    apply Subtype.ext
    change c.1 * _ = c.1
    have h1 := Classical.choose_spec (cyc_mem (y_mem y))
    conv_rhs => rw [← mul_one c.1]
    apply key c.2
    rw [h1, mul_one]⟩


noncomputable def quotEquiv : (A ⧸ nonunitsRightIdeal A →ₗ[Aᵐᵒᵖ] A) ≃ₗ[A]
    leftAnnihilator A (nonunitsIdeal A : Set A) where
  toFun f := ⟨f (Submodule.Quotient.mk 1), fun a ha => by
      have h0 : (MulOpposite.op a • Submodule.Quotient.mk (1:A) : A ⧸ nonunitsRightIdeal A) = 0 := by
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        change 1 * a ∈ _
        rw [one_mul]; exact ha
      have := f.map_smul (MulOpposite.op a) (Submodule.Quotient.mk 1)
      rw [h0, map_zero] at this; exact this.symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := (nonunitsRightIdeal A).liftQ (LinearMap.mulLeft Aᵐᵒᵖ c.1) (fun a ha => by
      rw [LinearMap.mem_ker, LinearMap.mulLeft_apply]; exact c.2 a ha)
  left_inv f := by
    apply Submodule.linearMap_qext
    refine LinearMap.ext fun a => ?_
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
      LinearMap.mulLeft_apply]
    have : (Submodule.Quotient.mk a : A ⧸ nonunitsRightIdeal A) =
        MulOpposite.op a • Submodule.Quotient.mk 1 := by
      rw [← Submodule.Quotient.mk_smul]; congr 1; change a = 1 * a; rw [one_mul]
    rw [this, f.map_smul]; rfl
  right_inv c := Subtype.ext (by simp)

lemma indec_of_equiv {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) (h : IsIndecomposableModule A M) : IsIndecomposableModule A N := by
  haveI := h.1
  refine ⟨e.injective.nontrivial, ?_⟩
  intro N1 N2 hc
  let o := Submodule.orderIsoMapComap e
  rcases h.2 (o.symm N1) (o.symm N2) (o.symm.isCompl hc) with h1 | h1
  · left; rw [← o.apply_symm_apply N1, h1, map_bot]
  · right; rw [← o.apply_symm_apply N2, h1, map_bot]

lemma indec_of_cyclic {M : Type*} [AddCommGroup M] [Module A M] (g : M) (hg : g ≠ 0)
    (hgen : ∀ m : M, ∃ a : A, m = a • g) : IsIndecomposableModule A M := by
  refine ⟨⟨⟨g, 0, hg⟩⟩, ?_⟩
  intro M1 M2 hc
  have hg' : g ∈ M1 ⊔ M2 := by rw [hc.sup_eq_top]; trivial
  obtain ⟨m1, hm1, m2, hm2, hsum⟩ := Submodule.mem_sup.mp hg'
  obtain ⟨a, rfl⟩ := hgen m1
  obtain ⟨b, rfl⟩ := hgen m2
  by_cases ha : IsUnit a
  · right
    have hgm : g ∈ M1 := by
      obtain ⟨u, rfl⟩ := ha
      have := M1.smul_mem (↑u⁻¹ : A) hm1
      rwa [smul_smul, Units.inv_mul, one_smul] at this
    have htop : M1 = ⊤ := eq_top_iff.mpr (fun m _ => by
      obtain ⟨c, rfl⟩ := hgen m; exact M1.smul_mem c hgm)
    rw [htop] at hc; exact top_disjoint.mp hc.disjoint
  by_cases hb : IsUnit b
  · left
    have hgm : g ∈ M2 := by
      obtain ⟨u, rfl⟩ := hb
      have := M2.smul_mem (↑u⁻¹ : A) hm2
      rwa [smul_smul, Units.inv_mul, one_smul] at this
    have htop : M2 = ⊤ := eq_top_iff.mpr (fun m _ => by
      obtain ⟨c, rfl⟩ := hgen m; exact M2.smul_mem c hgm)
    rw [htop] at hc; exact disjoint_top.mp hc.disjoint
  exfalso
  have hab : ¬ IsUnit (a + b) := IsLocalRing.nonunits_add ha hb
  have hu : IsUnit (1 - (a + b)) := by
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (a := a + b) (b := 1 - (a + b))
      (by abel) with h | h
    · exact absurd h hab
    · exact h
  have h0 : (1 - (a + b)) • g = 0 := by
    rw [sub_smul, one_smul, add_smul, hsum, sub_self]
  obtain ⟨u, hu'⟩ := hu
  apply hg
  have := congrArg (fun m => (↑u⁻¹ : A) • m) h0
  simp only [smul_zero] at this
  rw [← hu', smul_smul, Units.inv_mul, one_smul] at this
  exact this

lemma not_indec_pi {L : Type*} [AddCommGroup L] [Module A L] [Nontrivial L] (t : ℕ)
    (ht : 2 ≤ t) : ¬ IsIndecomposableModule A (Fin t → L) := by
  rintro ⟨_, h⟩
  obtain ⟨l, hl⟩ := exists_ne (0 : L)
  let i0 : Fin t := ⟨0, by omega⟩
  let i1 : Fin t := ⟨1, by omega⟩
  have h01 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  let M1 := LinearMap.ker (LinearMap.proj (R := A) (φ := fun _ : Fin t => L) i0)
  let M2 := LinearMap.range (LinearMap.single A (fun _ : Fin t => L) i0)
  have hc : IsCompl M1 M2 := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x h1 h2
      obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp h2
      have : v = 0 := by simpa [M1] using h1
      simp [this]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      rw [Submodule.mem_sup]
      refine ⟨x - Pi.single i0 (x i0), ?_, Pi.single i0 (x i0), ⟨x i0, rfl⟩, by abel⟩
      simp [M1]
  rcases h M1 M2 hc with h1 | h1
  · have hm : (Pi.single i1 l : Fin t → L) ∈ M1 := by
      simp [M1, Pi.single_apply, h01.symm]
    rw [h1, Submodule.mem_bot] at hm
    exact hl (by simpa using congrFun hm i1)
  · have hm : (Pi.single i0 l : Fin t → L) ∈ M2 := ⟨l, rfl⟩
    rw [h1, Submodule.mem_bot] at hm
    exact hl (by simpa using congrFun hm i0)

end General

theorem part2 : ∀ (A : Type) [Ring A] [IsLocalRing A],
      Nonempty (LeftDual A (SimpleLeftModule A) ≃ₗ[Aᵐᵒᵖ]
        rightAnnihilator A (nonunitsIdeal A : Set A)) ∧
      Nonempty (DoubleDual A (SimpleLeftModule A) ≃ₗ[A]
        (rightAnnihilator A (nonunitsIdeal A : Set A) →ₗ[Aᵐᵒᵖ] A)) :=
  fun _ _ _ => ⟨⟨dualEquiv⟩, ⟨ddEquiv⟩⟩

theorem part3 : ∀ (A : Type) [Ring A] [IsLocalRing A] (n : ℕ) (y : Fin n → A),
      Nonempty (rightAnnihilator A (nonunitsIdeal A : Set A) ≃ₗ[Aᵐᵒᵖ]
        ((i : Fin n) → cyclicRightIdeal A (y i))) →
      Nonempty (DoubleDual A (SimpleLeftModule A) ≃ₗ[A]
        ((i : Fin n) → doubleAnnihilatorIdeal A (y i))) := by
  intro A _ _ n y ⟨e⟩
  exact ⟨ddEquiv.trans ((LinearEquiv.congrLeft A A e).trans
    ((LinearMap.lsum Aᵐᵒᵖ (fun i => cyclicRightIdeal A (y i)) A).symm.trans
      (LinearEquiv.piCongrRight fun i => cycEquiv (y i))))⟩

theorem part4 : ∀ (A : Type) [Ring A] [IsLocalRing A] (t : ℕ),
      Nonempty (rightAnnihilator A (nonunitsIdeal A : Set A) ≃ₗ[Aᵐᵒᵖ]
        (Fin t → (A ⧸ nonunitsRightIdeal A))) →
      Nonempty (DoubleDual A (SimpleLeftModule A) ≃ₗ[A]
        (Fin t → leftAnnihilator A (nonunitsIdeal A : Set A))) ∧
      (2 ≤ t → Nontrivial (leftAnnihilator A (nonunitsIdeal A : Set A)) →
        ¬ IsIndecomposableModule A (DoubleDual A (SimpleLeftModule A))) := by
  intro A _ _ t ⟨e⟩
  let E : DoubleDual A (SimpleLeftModule A) ≃ₗ[A]
      (Fin t → leftAnnihilator A (nonunitsIdeal A : Set A)) :=
    ddEquiv.trans ((LinearEquiv.congrLeft A A e).trans
      ((LinearMap.lsum Aᵐᵒᵖ (fun _ : Fin t => A ⧸ nonunitsRightIdeal A) A).symm.trans
        (LinearEquiv.piCongrRight fun _ => quotEquiv)))
  refine ⟨⟨E⟩, fun ht hn hi => ?_⟩
  exact not_indec_pi t ht (indec_of_equiv E hi)


end OMA.P289309

namespace OMA.P289309

lemma not_inj {R : Type} [Ring R] (u1 u2 : R) (h : ∀ a, a * u2 = 0 → a * u1 = 0)
    (hn : ∀ c, u2 * c ≠ u1) : ¬ Module.Injective R R := by
  intro hI
  let K := LinearMap.ker (LinearMap.toSpanSingleton R R u2)
  let f := K.liftQ (LinearMap.toSpanSingleton R R u2) le_rfl
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]; exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  let g := K.liftQ (LinearMap.toSpanSingleton R R u1) (fun a ha => by
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul] at ha ⊢; exact h a ha)
  obtain ⟨h', hh'⟩ := hI.out f hf g
  have := hh' (Submodule.Quotient.mk 1)
  simp only [f, g, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul] at this
  apply hn (h' 1)
  rw [← this, ← smul_eq_mul, ← h'.map_smul, smul_eq_mul, mul_one]

def Lm (a : Fin 6 → ℚ) : Matrix (Fin 6) (Fin 6) ℚ :=
  !![a 0, 0, 0, 0, 0, 0; a 1, a 0, 0, 0, 0, 0; a 2, 0, a 0, 0, 0, 0;
     a 3, 0, a 1, a 0, 0, 0; a 4, a 2, a 2, 0, a 0, 0; a 5, a 3, a 3, 0, a 1, a 0]

def mulc (a b : Fin 6 → ℚ) : Fin 6 → ℚ :=
  ![a 0 * b 0, a 1 * b 0 + a 0 * b 1, a 2 * b 0 + a 0 * b 2, a 3 * b 0 + a 1 * b 2 + a 0 * b 3,
    a 4 * b 0 + a 2 * b 1 + a 2 * b 2 + a 0 * b 4,
    a 5 * b 0 + a 3 * b 1 + a 3 * b 2 + a 1 * b 4 + a 0 * b 5]

lemma Lm_mul (a b : Fin 6 → ℚ) : Lm a * Lm b = Lm (mulc a b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Lm, mulc, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

lemma Lm_col (a : Fin 6 → ℚ) (i : Fin 6) : Lm a i 0 = a i := by
  fin_cases i <;> simp [Lm]

def Asub : Subalgebra ℚ (Matrix (Fin 6) (Fin 6) ℚ) where
  carrier := {M | ∃ a, M = Lm a}
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨mulc a b, Lm_mul a b⟩
  one_mem' := ⟨![1, 0, 0, 0, 0, 0], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Lm, Matrix.one_apply]⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by ext i j; fin_cases i <;> fin_cases j <;> simp [Lm]⟩
  zero_mem' := ⟨0, by ext i j; fin_cases i <;> fin_cases j <;> simp [Lm]⟩
  algebraMap_mem' r := ⟨![r, 0, 0, 0, 0, 0], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Lm, Algebra.algebraMap_eq_smul_one,
      Matrix.one_apply]⟩

abbrev AA := ↥Asub

def co (m : AA) : Fin 6 → ℚ := fun i => m.1 i 0

lemma val_eq (m : AA) : m.1 = Lm (co m) := by
  obtain ⟨a, ha⟩ := m.2
  have : co m = a := by funext i; simp only [co]; rw [ha, Lm_col]
  rw [this]; exact ha

lemma co_ext {m n : AA} (h : co m = co n) : m = n :=
  Subtype.ext (by rw [val_eq m, val_eq n, h])

lemma co_mul (m n : AA) : co (m * n) = mulc (co m) (co n) := by
  funext i
  change (m.1 * n.1) i 0 = _
  rw [val_eq m, val_eq n, Lm_mul, Lm_col]

lemma co_one : co 1 = ![1, 0, 0, 0, 0, 0] := by
  funext i; fin_cases i <;> simp [co, Matrix.one_apply]

lemma co_zero : co 0 = 0 := by
  funext i; simp [co]

lemma co_add (m n : AA) : co (m + n) = co m + co n := by
  funext i; simp [co]

lemma co_sub (m n : AA) : co (m - n) = co m - co n := by
  funext i; simp [co]

def mk (a : Fin 6 → ℚ) : AA := ⟨Lm a, a, rfl⟩

lemma co_mk (a : Fin 6 → ℚ) : co (mk a) = a := by
  funext i; exact Lm_col a i


def invc (a : Fin 6 → ℚ) : Fin 6 → ℚ :=
  let b0 := (a 0)⁻¹
  let b1 := -(a 1 * b0) / a 0
  let b2 := -(a 2 * b0) / a 0
  let b3 := -(a 3 * b0 + a 1 * b2) / a 0
  let b4 := -(a 4 * b0 + a 2 * b1 + a 2 * b2) / a 0
  let b5 := -(a 5 * b0 + a 3 * b1 + a 3 * b2 + a 1 * b4) / a 0
  ![b0, b1, b2, b3, b4, b5]

lemma isUnit_iff' (m : AA) : IsUnit m ↔ co m 0 ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h
    have := congrFun (congrArg co u.mul_inv) 0
    rw [co_mul, co_one] at this
    simp [mulc, h] at this
  · intro h
    refine ⟨⟨m, mk (invc (co m)), ?_, ?_⟩, rfl⟩ <;> apply co_ext <;>
      rw [co_mul, co_mk, co_one] <;> funext i <;> fin_cases i <;>
      simp [mulc, invc] <;> field_simp <;> ring

instance : Nontrivial AA := ⟨⟨0, 1, fun h => by
  have := congrFun (congrArg co h) 0; simp [co_zero, co_one] at this⟩⟩

instance instLocalAA : IsLocalRing AA :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun a => by
    rw [isUnit_iff', isUnit_iff', co_sub, co_one]
    by_cases h : co a 0 = 0
    · right; simp [h]
    · left; exact h)

lemma memJ' {a : AA} : a ∈ nonunitsIdeal AA ↔ co a 0 = 0 := by
  rw [mem_J, isUnit_iff', not_not]

lemma memJs {a : AA} : a ∈ (nonunitsIdeal AA : Set AA) ↔ co a 0 = 0 := memJ'

lemma F2 : rightAnnihilator AA (nonunitsIdeal AA : Set AA) =
    cyclicRightIdeal AA (mk ![0, 0, 0, 1, 0, 0]) := by
  apply le_antisymm
  · intro v hv
    have h1 : mk ![0, 1, 0, 0, 0, 0] * v = 0 := hv _ (by rw [memJs, co_mk]; simp)
    have h2 : mk ![0, 0, 1, 0, 0, 0] * v = 0 := hv _ (by rw [memJs, co_mk]; simp)
    have c1 := congrArg co h1
    have c2 := congrArg co h2
    rw [co_mul, co_mk, co_zero] at c1 c2
    have e1 := congrFun c1 1
    have e3 := congrFun c1 3
    have e5 := congrFun c1 5
    have e4 := congrFun c2 4
    simp [mulc] at e1 e3 e5 e4
    rw [cyclicRightIdeal, Submodule.mem_span_singleton]
    refine ⟨MulOpposite.op (mk ![co v 3, co v 5, 0, 0, 0, 0]), co_ext ?_⟩
    change co (mk _ * mk _) = co v
    rw [co_mul, co_mk, co_mk]
    funext i; fin_cases i <;> simp [mulc] <;> linarith
  · rw [cyclicRightIdeal, Submodule.span_le, Set.singleton_subset_iff]
    intro a ha
    rw [memJs] at ha
    apply co_ext; rw [co_mul, co_mk, co_zero]
    funext i; fin_cases i <;> simp [mulc, ha]

lemma hz : mk ![0, 0, 1, 0, 0, 0] ∈ doubleAnnihilatorIdeal AA (mk ![0, 0, 0, 1, 0, 0]) := by
  intro b hb
  have c := congrArg co hb
  rw [co_mul, co_mk, co_zero] at c
  have e3 := congrFun c 3
  have e5 := congrFun c 5
  simp [mulc] at e3 e5
  apply co_ext; rw [co_mul, co_mk, co_zero]
  funext i; fin_cases i <;> simp [mulc, e3] <;> linarith

lemma hgen (m : AA) (hm : m ∈ doubleAnnihilatorIdeal AA (mk ![0, 0, 0, 1, 0, 0])) :
    ∃ a : AA, m = a * mk ![0, 0, 1, 0, 0, 0] := by
  have h1 : m * mk ![0, 0, 0, 1, 0, 0] = 0 := hm _ (by
    apply co_ext; rw [co_mul, co_mk, co_zero]; funext i; fin_cases i <;> simp [mulc])
  have h2 : m * mk ![0, 1, -1, 0, 0, 0] = 0 := hm _ (by
    apply co_ext; rw [co_mul, co_mk, co_mk, co_zero]; funext i; fin_cases i <;> simp [mulc])
  have c1 := congrArg co h1
  have c2 := congrArg co h2
  rw [co_mul, co_mk, co_zero] at c1 c2
  have e3 := congrFun c1 3
  have e3' := congrFun c2 3
  simp [mulc] at e3 e3'
  refine ⟨mk ![co m 2, co m 3, co m 4, co m 5, 0, 0], co_ext ?_⟩
  rw [co_mul, co_mk, co_mk]
  funext i; fin_cases i <;> simp [mulc, e3, e3'] <;> linarith

lemma simpleS (A : Type) [Ring A] [IsLocalRing A] : IsSimpleModule A (SimpleLeftModule A) := by
  show IsSimpleModule A (A ⧸ nonunitsIdeal A)
  rw [isSimpleModule_iff_isCoatom]
  constructor
  · intro h
    have : (1:A) ∈ nonunitsIdeal A := h ▸ Submodule.mem_top
    exact this isUnit_one
  · intro I hI
    obtain ⟨a, haI, haJ⟩ := SetLike.exists_of_lt hI
    rw [mem_J, not_not] at haJ
    exact Ideal.eq_top_of_isUnit_mem I haI haJ

instance finAA : Module.Finite ℚ AA :=
  Module.Finite.of_injective (Asub.val.toLinearMap) Subtype.val_injective

instance finAAop : Module.Finite ℚ AAᵐᵒᵖ :=
  Module.Finite.equiv (MulOpposite.opLinearEquiv ℚ)

lemma artAA : IsArtinianRing AA := IsArtinianRing.of_finite ℚ AA
lemma artAAop : IsArtinianRing AAᵐᵒᵖ := IsArtinianRing.of_finite ℚ AAᵐᵒᵖ

lemma ninjAA : ¬ Module.Injective AA AA := by
  apply not_inj (mk ![0, 0, 0, 1, 0, 0]) (mk ![0, 0, 0, 0, 0, 1])
  · intro a ha
    have c := congrArg co ha
    rw [co_mul, co_mk, co_zero] at c
    have e5 := congrFun c 5
    simp [mulc] at e5
    apply co_ext; rw [co_mul, co_mk, co_zero]; funext i; fin_cases i <;> simp [mulc, e5]
  · intro c hc
    have := congrFun (congrArg co hc) 3
    rw [co_mul, co_mk, co_mk] at this
    simp [mulc] at this

lemma ninjAAop : ¬ Module.Injective AAᵐᵒᵖ AAᵐᵒᵖ := by
  apply not_inj (MulOpposite.op (mk ![0, 0, 0, 0, 1, 0])) (MulOpposite.op (mk ![0, 0, 0, 0, 0, 1]))
  · intro a ha
    have ha' : mk ![0, 0, 0, 0, 0, 1] * a.unop = 0 := by
      have := congrArg MulOpposite.unop ha; simpa using this
    have c := congrArg co ha'
    rw [co_mul, co_mk, co_zero] at c
    have e5 := congrFun c 5
    simp [mulc] at e5
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero]
    apply co_ext; rw [co_mul, co_mk, co_zero]; funext i; fin_cases i <;> simp [mulc, e5]
  · intro c hc
    have hc' : c.unop * mk ![0, 0, 0, 0, 0, 1] = mk ![0, 0, 0, 0, 1, 0] := by
      have := congrArg MulOpposite.unop hc; simpa using this
    have := congrFun (congrArg co hc') 4
    rw [co_mul, co_mk, co_mk] at this
    simp [mulc] at this

end OMA.P289309


namespace OMA.P289309

noncomputable def EAA : DoubleDual AA (SimpleLeftModule AA) ≃ₗ[AA]
    doubleAnnihilatorIdeal AA (mk ![0, 0, 0, 1, 0, 0]) :=
  let y := mk ![0, 0, 0, 1, 0, 0]
  let e0 : rightAnnihilator AA (nonunitsIdeal AA : Set AA) ≃ₗ[AAᵐᵒᵖ]
      (Fin 1 → cyclicRightIdeal AA y) :=
    (LinearEquiv.ofEq _ _ F2).trans (LinearEquiv.funUnique (Fin 1) AAᵐᵒᵖ _).symm
  (ddEquiv.trans ((LinearEquiv.congrLeft AA AA e0).trans
    ((LinearMap.lsum AAᵐᵒᵖ (fun _ : Fin 1 => cyclicRightIdeal AA y) AA).symm.trans
      (LinearEquiv.piCongrRight fun _ => cycEquiv y)))).trans
    (LinearEquiv.funUnique (Fin 1) AA _)

lemma indecAA : IsIndecomposableModule AA (DoubleDual AA (SimpleLeftModule AA)) := by
  apply indec_of_equiv EAA.symm
  apply indec_of_cyclic ⟨_, hz⟩
  · intro h
    have := congrFun (congrArg co (congrArg Subtype.val h)) 2
    rw [co_mk] at this
    simp [co_zero] at this
  · rintro ⟨m, hm⟩
    obtain ⟨a, rfl⟩ := hgen m hm
    exact ⟨a, rfl⟩

theorem part1 : ∃ A : LocalQAlgebra,
      Module.Finite ℚ A.carrier ∧
      IsArtinianRing A.carrier ∧
      IsArtinianRing A.carrierᵐᵒᵖ ∧
      ¬ Module.Injective A.carrier A.carrier ∧
      ¬ Module.Injective A.carrierᵐᵒᵖ A.carrierᵐᵒᵖ ∧
      IsSimpleModule A.carrier (SimpleLeftModule A.carrier) ∧
      IsIndecomposableModule A.carrier (DoubleDual A.carrier (SimpleLeftModule A.carrier)) :=
  ⟨⟨AA, inferInstance, inferInstance, inferInstance⟩, finAA, artAA, artAAop, ninjAA, ninjAAop,
    simpleS AA, indecAA⟩

end OMA.P289309

theorem OMA.solution : type_of% @OMA.S_mo_289309.main :=
  ⟨OMA.P289309.part1, OMA.P289309.part2, OMA.P289309.part3, OMA.P289309.part4⟩
